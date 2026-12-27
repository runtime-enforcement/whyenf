fn main() {
    // The log parser (log_parser.lalrpop -> log_parser.rs, next to it). Cargo runs this in enfflash/.
    lalrpop::Configuration::new()
        .generate_in_source_tree()
        .process_file("../lean/trusted/Program/Rust/log_parser.lalrpop")
        .unwrap();
    // Link the compiler in Lean, the only way to give the engine a program: EFC_LEAN is the
    // lean/compiler directory, after `lake build TrustedProgram:static Efc:static TrustedSyntax:static` there.
    // TrustedProgram is the trusted Lean code of the compiler (lean/trusted/Program/Compiler, with FFI.lean);
    // TrustedSyntax holds the types that both sides use (lean/trusted/Ef/Signature.lean, Program.lean and others).
    println!("cargo:rerun-if-env-changed=EFC_LEAN");
    println!("cargo:rerun-if-changed=../lean/trusted/Program/Rust/shim.c");
    println!("cargo:rerun-if-changed=../lean/trusted/Program/Rust/log_parser.lalrpop");
    let dir = std::env::var("EFC_LEAN")
        .expect("set EFC_LEAN to the lean/compiler directory (after `lake build TrustedProgram:static Efc:static TrustedSyntax:static` there)");
    let prefix = String::from_utf8(std::process::Command::new("lean").arg("--print-prefix")
        .current_dir(&dir).output().expect("lean --print-prefix").stdout).unwrap().trim().to_string();
    let out = std::env::var("OUT_DIR").unwrap();
    // shim.c: the accessors of the Lean objects
    let status = std::process::Command::new("cc")
        .args(["-c", "-O2", "-fPIC", "../lean/trusted/Program/Rust/shim.c", "-o", &format!("{out}/shim.o"),
               &format!("-I{prefix}/include")]).status().expect("cc");
    assert!(status.success());
    let status = std::process::Command::new("ar")
        .args(["crs", &format!("{out}/libefcshim.a"), &format!("{out}/shim.o")]).status().expect("ar");
    assert!(status.success());
    println!("cargo:rustc-link-search=native={out}");
    println!("cargo:rustc-link-lib=static=efcshim");
    println!("cargo:rustc-link-search=native={dir}/.lake/build/lib");
    // static libraries are searched in order: each one before those it uses
    println!("cargo:rustc-link-lib=static=efc_TrustedProgram");
    println!("cargo:rustc-link-lib=static=efc_Efc");
    println!("cargo:rustc-link-lib=static=efc_TrustedSyntax");
    println!("cargo:rustc-link-search=native={prefix}/lib/lean");
    println!("cargo:rustc-link-lib=dylib=leanshared");
    println!("cargo:rustc-link-arg=-Wl,-rpath,{prefix}/lib/lean");
    println!("cargo:rerun-if-changed={dir}/.lake/build/lib/libefc_TrustedProgram.a");
    println!("cargo:rerun-if-changed={dir}/.lake/build/lib/libefc_Efc.a");
    println!("cargo:rerun-if-changed={dir}/.lake/build/lib/libefc_TrustedSyntax.a");
}
