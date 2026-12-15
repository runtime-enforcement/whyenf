PYTHON   ?= python3
ENFGUARD ?= ~/Git/whyenf/enfguard
LOG      ?= log
STATE    ?= enfflash.state
SIG      ?= policies/event_platform.sig
FORMULA  ?= policies/event_platform.mfotl
FUNC     ?= policies/gdpr.py

.PHONY: clean run replay replay_v all

# Remove log and state, then start the server fresh
clean:
	rm -f $(LOG) $(STATE)
	cd src && INSTRLIB_EXE=$(ENFGUARD) INSTRLIB_LOG=../$(LOG) INSTRLIB_STATE=../$(STATE) \
	  INSTRLIB_SIG=../$(SIG) INSTRLIB_FORMULA=../$(FORMULA) INSTRLIB_FUNC=../$(FUNC) \
	  $(PYTHON) app.py

# Replay the current log using the enforcement monitor (run in a separate terminal)
replay:
	clear
	$(ENFGUARD) -formula $(FORMULA) -sig $(SIG) -func $(FUNC) -log $(LOG) -label

replay_v:
	clear
	$(ENFGUARD) -formula $(FORMULA) -sig $(SIG) -func $(FUNC) -log $(LOG) -label -verbose 1

# Start the Flask server (without cleaning log/state)
run:
	cd src && INSTRLIB_EXE=$(ENFGUARD) INSTRLIB_LOG=../$(LOG) INSTRLIB_STATE=../$(STATE) \
	  INSTRLIB_SIG=../$(SIG) INSTRLIB_FORMULA=../$(FORMULA) INSTRLIB_FUNC=../$(FUNC) \
	  $(PYTHON) app.py

# Convenience: clean + run in one step
all: clean
