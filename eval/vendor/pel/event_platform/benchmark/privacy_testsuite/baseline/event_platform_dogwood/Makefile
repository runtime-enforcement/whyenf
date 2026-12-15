# Build the Python binding of Dogwood (src/dogwood_py.abi3.so) and check the policy.
CARGO_TARGET_DIR ?= dogwood_py/target
DOGWOOD_CLI      ?= dogwood

.PHONY: all binding validate

all: binding validate

binding:
	cd dogwood_py && CARGO_TARGET_DIR=$(abspath $(CARGO_TARGET_DIR)) cargo build --release
	cp $(CARGO_TARGET_DIR)/release/libdogwood_py.so src/dogwood_py.abi3.so

# Requires the `dogwood` CLI (cargo install --git https://github.com/dogwood-policy/dogwood dogwood-cli).
validate:
	cd src/dogwood && $(DOGWOOD_CLI) validate event_platform.dw \
	  --policy-schema event_platform.cedarschema --event-schema event_platform.dwschema
