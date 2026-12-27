/* The compiler in Lean (lean/trusted/Program/Compiler/FFI.lean, `compileBytes`) for lean_ffi.rs: start it, compile,
   and give the block of bytes of the result (or of `complexityBytes`, for --complexity). */
#include <lean/lean.h>

/* Starting the module of FFI.lean starts all it imports, the rest of the compiler included. */
extern lean_object *initialize_efc_trusted_Program_Compiler_FFI(uint8_t builtin, lean_object *w);
extern lean_object *efc_compile_bytes(lean_object *formula, lean_object *sig, lean_object *py,
                                      uint8_t has_py, uint8_t fix_since, uint8_t unverified, lean_object *w);
extern lean_object *efc_complexity_bytes(lean_object *formula, lean_object *sig, lean_object *py,
                                         uint8_t has_py, uint8_t fix_since, lean_object *w);
extern lean_object *efc_load_ef_bytes(lean_object *text, lean_object *py, uint8_t has_py, uint8_t label,
                                      lean_object *w);

static int initialized = 0;

void efc_init(void) {
    if (initialized) return;
    initialized = 1;
    lean_initialize_runtime_module();
    lean_object *res = initialize_efc_trusted_Program_Compiler_FFI(1, lean_io_mk_world());
    lean_dec_ref(res);
    lean_io_mark_end_initialization();
}

/* The `ByteArray` of `compileBytes`; with `mode` 1, of `complexityBytes`; with `mode` 2, of `loadEfBytes` for the
   text of a .ef file in `formula`, and with `mode` 3 the same with the labels of its rules. NULL if the IO action failed. */
lean_object *efc_compile_c(const char *formula, const char *sig, const char *py,
                           uint8_t has_py, uint8_t fix_since, uint8_t unverified, uint8_t mode) {
    lean_object *f = lean_mk_string(formula), *s = lean_mk_string(sig), *p = lean_mk_string(py);
    lean_object *res;
    if (mode >= 2) { lean_dec(s); res = efc_load_ef_bytes(f, p, has_py, mode == 3, lean_io_mk_world()); }
    else if (mode == 1) res = efc_complexity_bytes(f, s, p, has_py, fix_since, lean_io_mk_world());
    else res = efc_compile_bytes(f, s, p, has_py, fix_since, unverified, lean_io_mk_world());
    if (!lean_io_result_is_ok(res)) { lean_dec_ref(res); return NULL; }
    lean_object *v = lean_io_result_get_value(res);
    lean_inc(v);
    lean_dec_ref(res);
    return v;
}

size_t efc_size(lean_object *o) { return lean_sarray_size(o); }
const uint8_t *efc_bytes(lean_object *o) { return lean_sarray_cptr(o); }
void efc_dec(lean_object *o) { lean_dec(o); }
