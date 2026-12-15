//! Python binding of the Dogwood authorizer, as used by the event_platform
//! Dogwood baseline.
//!
//! One `Authorizer` holds the whole event history (Dogwood's in-memory
//! temporal engine).  All events use the `input` group of the event schema in
//! `src/dogwood/event_platform.dwschema`, with string arguments:
//!
//!  * `observe(action, fields)` records a history-only `state` event;
//!  * `is_authorized(action, fields)` records a decision `request` event and
//!    returns whether it is permitted.

use std::sync::Mutex;

use dogwood_language::{
    Authorizer as DwAuthorizer, Decision, Event, InMemoryTemporalEngine, LoweredPolicySet,
    PolicySchema, ServiceSchema, Validator, Value,
};
use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;

const NS: &str = "EP::Action::";
const SCOPE: &str = "EP::User::\"app\"";

#[pyclass]
struct Authorizer {
    inner: Mutex<DwAuthorizer>,
}

fn err<E: std::fmt::Display>(e: E) -> PyErr {
    PyValueError::new_err(e.to_string())
}

fn event(action: &str, kind: &str, fields: &[(String, String)], ts: i64, decision: bool) -> Event {
    let mut b = Event::builder(&format!("{NS}{action}"), kind).timestamp(ts);
    if decision {
        b = b.principal(SCOPE).resource(SCOPE);
    }
    for (k, v) in fields {
        b = b.field("input", k, Value::String(v.clone()));
        if decision {
            b = b.request_context("input", k, Value::String(v.clone()));
        }
    }
    b.build()
}

#[pymethods]
impl Authorizer {
    /// Lower and validate `policy` against the action and event schemas.
    #[new]
    fn new(policy: &str, action_schema: &str, event_schema: &str) -> PyResult<Self> {
        let service = ServiceSchema::builder().event_schema_str(event_schema).build().map_err(err)?;
        let schema = PolicySchema::from_cedarschema_str(action_schema).map_err(err)?;
        let policies = LoweredPolicySet::from_str(policy, &service, &schema).map_err(err)?;
        let result = Validator::new().validate(&policies);
        if !result.validation_passed() {
            return Err(PyValueError::new_err(format!("{result:?}")));
        }
        let auth = DwAuthorizer::builder(policies)
            .temporal_engine(InMemoryTemporalEngine::new().slice_leaves())
            .build()
            .map_err(err)?;
        Ok(Authorizer { inner: Mutex::new(auth) })
    }

    /// Record the state event `action(fields)` at time `ts` (seconds).
    fn observe(&self, action: &str, fields: Vec<(String, String)>, ts: i64) {
        let ev = event(action, "state", &fields, ts, false);
        self.inner.lock().unwrap().is_authorized(&ev);
    }

    /// Record the request `action(fields)` at time `ts` and decide it.
    fn is_authorized(&self, action: &str, fields: Vec<(String, String)>, ts: i64) -> bool {
        let ev = event(action, "request", &fields, ts, true);
        match self.inner.lock().unwrap().is_authorized(&ev) {
            Some(r) => r.decision() == Decision::Allow,
            None => false,
        }
    }
}

#[pymodule]
fn dogwood_py(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<Authorizer>()
}
