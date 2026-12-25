/* Access to the Lean objects that the compiler (lean/compiler, `efc_compile`) returns, for
   src/lean_ffi.rs: lean.h defines its accessors as inline functions. */
#include <lean/lean.h>
#include <string.h>

extern lean_object *initialize_efc_Efc(uint8_t builtin, lean_object *w);
extern lean_object *efc_compile(lean_object *formula, lean_object *sig, lean_object *py,
                                uint8_t has_py, uint8_t fix_since, uint8_t unverified, lean_object *w);

static int initialized = 0;

void efc_init(void) {
    if (initialized) return;
    initialized = 1;
    lean_initialize_runtime_module();
    lean_object *res = initialize_efc_Efc(1, lean_io_mk_world());
    lean_dec_ref(res);
    lean_io_mark_end_initialization();
}

/* The result of `efc_compile`: an `Except String Export`, or NULL if the IO action failed. */
lean_object *efc_compile_c(const char *formula, const char *sig, const char *py,
                           uint8_t has_py, uint8_t fix_since, uint8_t unverified) {
    lean_object *res = efc_compile(lean_mk_string(formula), lean_mk_string(sig), lean_mk_string(py),
                                   has_py, fix_since, unverified, lean_io_mk_world());
    if (!lean_io_result_is_ok(res)) { lean_dec_ref(res); return NULL; }
    lean_object *v = lean_io_result_get_value(res);
    lean_inc(v);
    lean_dec_ref(res);
    return v;
}

void efc_dec(lean_object *o) { lean_dec(o); }
unsigned efc_tag(lean_object *o) { return lean_obj_tag(o); }
lean_object *efc_field(lean_object *o, unsigned i) { return lean_ctor_get(o, i); }
/* The `k`-th byte of the scalar fields of a constructor. */
uint8_t efc_u8(lean_object *o, unsigned k) {
    return lean_ctor_get_uint8(o, lean_ctor_num_objs(o) * sizeof(void *) + k);
}
double efc_f64(lean_object *o, unsigned k) {
    return lean_ctor_get_float(o, lean_ctor_num_objs(o) * sizeof(void *) + k);
}
/* A `Nat`; `ok` is 0 if it does not fit. */
size_t efc_nat(lean_object *o, int *ok) {
    if (lean_is_scalar(o)) { *ok = 1; return lean_unbox(o); }
    *ok = 0; return 0;
}
/* An `Int`; `ok` is 0 if it does not fit in 64 bits. A large one (not a scalar) is checked against
   the bounds, then read in four pieces of 16 bits (Euclidean division: the pieces are non-negative,
   so they are the two's complement of the number). */
int64_t efc_int(lean_object *o, int *ok) {
    if (lean_is_scalar(o)) { *ok = 1; return lean_scalar_to_int64(o); }
    lean_object *lo = lean_int64_to_int(INT64_MIN), *hi = lean_int64_to_int(INT64_MAX);
    int in = lean_int_le(lo, o) && lean_int_le(o, hi);
    lean_dec(lo); lean_dec(hi);
    if (!in) { *ok = 0; return 0; }
    lean_object *b = lean_int64_to_int(65536), *x = o;
    uint64_t r = 0;
    lean_inc(x);
    for (int k = 0; k < 4; k++) {
        lean_object *m = lean_int_emod(x, b), *q = lean_int_ediv(x, b);
        r |= (uint64_t)lean_scalar_to_int64(m) << (16 * k);
        lean_dec(m); lean_dec(x); x = q;
    }
    lean_dec(x); lean_dec(b);
    *ok = 1; return (int64_t)r;
}
const char *efc_str(lean_object *o, size_t *len) {
    *len = lean_string_size(o) - 1;
    return lean_string_cstr(o);
}
