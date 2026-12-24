<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000065](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000065&version=1).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_stein-cone-multiplier-conjecture-every-dimension/
<!-- LIVE-LINKS-END -->

# Stein's (1979) Cone Multiplier Conjecture Is True in Every Dimension: Lean 4 proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_stein-cone-multiplier-conjecture-every-dimension).

This folder proves the main theorems of the paper in Lean 4: Theorems 1.1 to 1.4, Proposition 5.2, Theorem 6.1 and Propositions A.1 and A.2. The main result is Stein's conjecture of 1979: for `1 < p < ∞` and in every dimension `n ≥ 2` the cone multiplier of order `λ` is bounded on `L^p` for `λ > max{0, n|1/p - 1/2| - 1/2}`.

No result of another author is assumed. The two deep theorems that the paper takes from the literature are proved here too: local smoothing for the wave equation, in files of the public library [openai/math](https://github.com/openai/math) (folder `OAI/`), and C. Fefferman's theorem on the multiplier of the ball (folder `ConeMultiplier/Fefferman/`).

The library consists of 121 files written for this paper, in `lean/ConeMultiplier`, and of 2,049 files of two public libraries, in `lean/OAI` and `lean/TauCeti`.

[WHAT_TO_READ.md](WHAT_TO_READ.md) explains the statements, the definitions and the places where a proof takes another route than the paper.

`RegistryChallenge.lean` is the one file with open proofs. It states the 15 compared theorems, with all definitions, for an independent check with `lake comparator`.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 27 distinct declarations across 27 mapped rows (3 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

The library has about 2,170 files, so the first build takes about half an hour on 16 processors.

Every statement uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. To print them for the 15 statements, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE. For the folders `OAI/` and `TauCeti/` see `NOTICE` in the main folder.
