.PHONY: verify

verify:
	python3 scripts/check_pins.py --skip-lean-eval
	mkdir -p .lake/solidity-import
	install -m 755 .solc-cache/solc-0.8.33 .lake/solidity-import/solc-0.8.33
	lake build
	lake env lean Bridge/AxiomsCheck.lean
	python3 scripts/check_pins.py
	git diff --exit-code HEAD -- lake-manifest.json vendor
