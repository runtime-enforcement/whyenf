.PHONY: all build compiler rust proofs clean test

all: build

build: compiler rust

# The compiler in Lean, as a program (efc) and as the library that enfflash links.
compiler:
	cd lean/compiler && lake build && lake build TrustedProgram:static Efc:static TrustedSyntax:static

# The engine (enfflash/core, verified) and its driver, with the compiler linked in.
rust: compiler
	cd enfflash && EFC_LEAN=$(CURDIR)/lean/compiler cargo build --release

# The proofs (long: Mathlib and Aeneas; build lean/engine first), lean/Theorems.lean (the root
# project), then the check that the statement depends on nothing outside lean/trusted, the
# translated engine and the libraries, and the example (lean/check-example.sh).
proofs:
	cd lean/engine && lake build
	cd lean/proofs && lake build
	lake build
	bash lean/check-trusted.sh
	bash lean/check-example.sh

clean:
	cd lean/compiler && lake clean
	cd enfflash && cargo clean

test:
	python3 tests/suite.py
	python3 tests/fragment_refusal.py
	python3 tests/log_errors.py
	python3 tests/data_errors.py
	python3 tests/python_helpers.py
	python3 tests/latency_markers.py
	python3 tests/policy_errors.py
	python3 tests/complexity.py
	python3 tests/core_state.py
	python3 tests/label.py
	python3 tests/ef_input.py
	python3 tests/table_guards.py
	python3 tests/unreadable_files.py
	python3 tests/interrupt_state.py enfflash/target/release/enfflash
	python3 tests/reference.py check
	cd enfflash && EFC_LEAN=$(CURDIR)/lean/compiler cargo test --release --bin enfflash -- agg_order cmp_order crow_as_row text_escape agg_min_strings text_shared
