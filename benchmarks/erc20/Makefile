# check     the build and its theorems, Spec.lean, then the Foundry tests of
#           the export. The root Makefile runs it.
# fetch     the reference implementations at the revisions that README.md
#           names, compared with reference/upstream.sha256. Needs the network
#           once. Also writes reference/src/Solmate.sol, every time.
# compare   the calls of README.md under Osaka and Glamsterdam beside the
#           references from solc 0.8.34 via IR, and random calls against
#           OpenZeppelin. Fails where README.md has another figure.
# audit     check, then `tarn audit` of the runtime.
TARN := ../../target/release/tarn
RAW  := https://raw.githubusercontent.com
OZ   := OpenZeppelin/openzeppelin-contracts/cab19933c33c2ad1d4c7a84864a3601dddfd16f3/contracts
MATE := transmissions11/solmate/89365b880c4f3c786bdd453d4b8e8fe410344a69/src
LADY := Vectorized/solady/ca783f241435e5c4662b0175a1fae58f8cf7e3c5/src
RUNS := 200 2000

# The wrapper that gives Solmate's token the constructor and mint of the
# others. It extends that token and so has its licence, not the one of this
# Makefile: it is written beside the download and never committed.
MATE_LICENCE := AGPL-3.0-only
define SOLMATE
// SPDX-License-Identifier: $(MATE_LICENCE)
pragma solidity ^0.8.20;

// Solmate at 89365b88, AGPL-3.0-only, https://github.com/transmissions11/solmate
// This file extends that library, so it has the library's licence and not the
// one of the repository around it.
import {ERC20} from "solmate/tokens/ERC20.sol";

/// The library's ERC20 with the constructor, the owner and the mint of ../../formal/Main.lean.
contract SolmateToken is ERC20 {
    address public immutable owner;

    error OwnableUnauthorizedAccount(address account);

    constructor(address owner_, uint256 amount) ERC20("Benchmark Token", "BENCH", 18) {
        owner = owner_;
        _mint(owner_, amount);
    }

    function mint(address to, uint256 amount) external {
        if (msg.sender != owner) revert OwnableUnauthorizedAccount(msg.sender);
        _mint(to, amount);
    }
}
endef
export SOLMATE

.PHONY: check fetch reference compare audit

check:
	$(TARN) build
	$(TARN) verify
	cd formal && lake build +Spec
	$(TARN) export --sol
	forge test

fetch:
	@cd reference && mkdir -p upstream && (cd upstream && shasum -a 256 -c --status ../upstream.sha256 2>/dev/null) || { \
	  while read -r _ file; do \
	    case $$file in \
	      openzeppelin/*) from=$(OZ)/$${file#openzeppelin/} ;; \
	      solmate/*) from=$(MATE)/$${file#solmate/} ;; \
	      solady/*) from=$(LADY)/$${file#solady/} ;; \
	    esac; \
	    mkdir -p "upstream/$$(dirname $$file)"; \
	    curl -fsSL -o "upstream/$$file" "$(RAW)/$$from" || exit 1; \
	  done < upstream.sha256; \
	  cd upstream && shasum -a 256 -c ../upstream.sha256; }
	@printf '%s\n' "$$SOLMATE" > reference/src/Solmate.sol

reference: fetch
	for runs in $(RUNS); do forge build -j 1 --root reference --optimizer-runs $$runs --no-cache \
	  --out build-$$runs || exit 1; done

# The runtime that is proved is the one of Tarn.toml, so it is built last.
compare: reference
	mkdir -p out/tarn-200 out/tarn-2000
	$(TARN) build --runs 2000
	$(TARN) verify
	cp out/Witness.hex out/Creation.hex out/tarn-2000/
	$(TARN) build --runs 200
	$(TARN) verify
	cp out/Witness.hex out/Creation.hex out/tarn-200/
	cd ../.. && cargo run --release -p evmrun --example token_bench -- --against benchmarks/erc20/README.md

audit: check
	$(TARN) inspect
	$(TARN) audit
