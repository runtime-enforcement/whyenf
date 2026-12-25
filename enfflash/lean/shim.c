/* The compiler in Lean (lean/compiler, `Efc.compileBytes`) for src/lean_ffi.rs: start it, compile, and
   give the block of bytes of the result. */
#include <lean/lean.h>

extern lean_object *initialize_efc_Efc(uint8_t builtin, lean_object *w);
extern lean_object *efc_compile_bytes(lean_object *formula, lean_object *sig, lean_object *py,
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

/* The `ByteArray` of `compileBytes`, or NULL if the IO action failed. */
lean_object *efc_compile_c(const char *formula, const char *sig, const char *py,
                           uint8_t has_py, uint8_t fix_since, uint8_t unverified) {
    lean_object *res = efc_compile_bytes(lean_mk_string(formula), lean_mk_string(sig), lean_mk_string(py),
                                         has_py, fix_since, unverified, lean_io_mk_world());
    if (!lean_io_result_is_ok(res)) { lean_dec_ref(res); return NULL; }
    lean_object *v = lean_io_result_get_value(res);
    lean_inc(v);
    lean_dec_ref(res);
    return v;
}

size_t efc_size(lean_object *o) { return lean_sarray_size(o); }
const uint8_t *efc_bytes(lean_object *o) { return lean_sarray_cptr(o); }
void efc_dec(lean_object *o) { lean_dec(o); }
