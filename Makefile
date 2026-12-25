.PHONY: all build compiler rust proofs clean test

all: build

build: compiler rust

# The compiler in Lean, as a program (efc) and as the library that enfflash links.
compiler:
	cd lean/compiler && lake build && lake build Efc:static

# The engine (enfflash/core, verified) and its driver, with the compiler linked in.
rust: compiler
	cd enfflash && EFC_LEAN=$(CURDIR)/lean/compiler cargo build --release

# The proofs (long: Mathlib and Aeneas; build lean/engine first).
proofs:
	cd lean/engine && lake build
	cd lean/proofs && lake build

clean:
	cd lean/compiler && lake clean
	cd enfflash && cargo clean

test:
	python3 tests/suite.py
	python3 tests/fragment_refusal.py
	python3 tests/log_errors.py
	python3 tests/core_state.py
	python3 tests/reference.py check
