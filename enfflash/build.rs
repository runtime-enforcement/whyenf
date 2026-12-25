fn main() {
    lalrpop::Configuration::new()
        .generate_in_source_tree()
        .process_current_dir()
        .unwrap();
    // With EFC_LEAN=<lean-compiler directory>, link the compiler in Lean (after
    // `lake build Efc:static` there), for `--core --formula`.
    println!("cargo::rustc-check-cfg=cfg(lean_compiler)");
    println!("cargo:rerun-if-env-changed=EFC_LEAN");
    println!("cargo:rerun-if-changed=lean/shim.c");
    // The compiler in Lean is the only way to give the engine a program.
    let dir = std::env::var("EFC_LEAN")
        .expect("set EFC_LEAN to the lean-compiler directory (after `lake build Efc:static` there)");
    {
        let prefix = String::from_utf8(std::process::Command::new("lean").arg("--print-prefix")
            .current_dir(&dir).output().expect("lean --print-prefix").stdout).unwrap().trim().to_string();
        let out = std::env::var("OUT_DIR").unwrap();
        let status = std::process::Command::new("cc")
            .args(["-c", "-O2", "-fPIC", "lean/shim.c", "-o", &format!("{out}/shim.o"),
                   &format!("-I{prefix}/include")]).status().expect("cc");
        assert!(status.success());
        let status = std::process::Command::new("ar")
            .args(["crs", &format!("{out}/libefcshim.a"), &format!("{out}/shim.o")]).status().expect("ar");
        assert!(status.success());
        println!("cargo:rustc-link-search=native={out}");
        println!("cargo:rustc-link-lib=static=efcshim");
        println!("cargo:rustc-link-search=native={dir}/.lake/build/lib");
        println!("cargo:rustc-link-lib=static=efc_Efc");
        println!("cargo:rustc-link-search=native={prefix}/lib/lean");
        println!("cargo:rustc-link-lib=dylib=leanshared");
        println!("cargo:rustc-link-arg=-Wl,-rpath,{prefix}/lib/lean");
        println!("cargo:rerun-if-changed={dir}/.lake/build/lib/libefc_Efc.a");
        println!("cargo:rustc-cfg=lean_compiler");
    }
}
