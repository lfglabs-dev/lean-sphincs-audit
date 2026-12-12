.PHONY: verify foundry

verify:
	python3 scripts/check_pins.py --skip-lean-eval
	python3 scripts/check_generated.py
	mkdir -p .lake/solidity-import
	install -m 755 .solc-cache/solc-0.8.33 .lake/solidity-import/solc-0.8.33
	lake build
	lake env lean Bridge/AxiomsCheck.lean
	lake env lean Bridge/RuntimeCheck.lean
	python3 scripts/check_pins.py
	git diff --exit-code HEAD -- lake-manifest.json vendor

foundry:
	python3 scripts/check_pins.py --skip-lean-eval
	@set -eu; temp=$$(mktemp -d); trap 'rm -rf "$$temp"' EXIT; \
	git -C vendor/lean-sphincs archive -o "$$temp/source.tar" HEAD evm; \
	tar -xf "$$temp/source.tar" -C "$$temp"; \
	forge test --offline --root "$$temp/evm" --use "$(CURDIR)/.solc-cache/solc-0.8.33"; \
	python3 scripts/check_foundry.py "$$temp/evm/out/LeanSphincs.sol/LeanSphincs.json"
