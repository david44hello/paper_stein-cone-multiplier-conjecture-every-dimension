# Stein's (1979) Cone Multiplier Conjecture Is True in Every Dimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/MTAOG.HRBRW  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25567882  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25188787  
**Hexagon Math:** https://hexagonmath.org/2612.02023

## Abstract

Stein conjectured in 1979 that the cone multiplier of order lambda is bounded on L^p(R^{n+1}) whenever 1 < p < infinity and lambda > max{0, n|1/p - 1/2| - 1/2}. We prove this for every n >= 2; the case n = 2 is due to Guth, Wang, and Zhang. We also let the aperture of the cone vary over a nonempty set E. If lambda is above the sharp threshold for maximal bounds, then the maximal operator over E has norm comparable to sqrt(log(1 + D)), both on L^p and into weak L^p, uniformly in E. Here D is the number of dyadic octaves [2^j, 2^{j+1}) that E meets. If the temporal frequencies stay in a band away from zero, then the maximal operator over all apertures is bounded in the same range. For these results we use local smoothing for the wave equation. Independently of it, we construct a continuous, rapidly decreasing function whose cone means diverge almost everywhere for all lambda > 0 simultaneously. This disproves a conjecture of Chen, He, Li, and Yan.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_stein-cone-multiplier-conjecture-every-dimension/tree/main/lean (Theorems 1.1–1.4, Proposition 5.2, and the two statements on measurability in Section 1.2, stated as 15 theorems and checked with lake comparator and with nanoda 0.4.32). They are proved under their stated hypotheses using only Lean's three standard axioms, and no result from the literature is assumed. The two deep theorems that the paper cites are proved as well: local smoothing for the wave equation [OAI079], in files of the public Lean library that belongs to that paper, and Fefferman's ball multiplier theorem [Fef71]. The Lean files of this paper also prove Theorem 6.1, Lemma 3.2 (for Schwartz functions), and Propositions A.1 and A.2, and they prove Lemmas 2.1, 2.2, and 5.1 in another and partly weaker form: Lemma 2.2 for the shells of the cone symbol only and without the logarithmic bound at p = 2, and Lemma 5.1 with a larger constant and without the compact Fourier support. Not formalized are Lemmas 2.3 and 3.1, because the Lean proof uses other forms of these bounds, and also Table 1, the figures, and the discussion in Section 7. In several places the Lean proof takes another way than the text. The file lean/CLAIM_MAP.tsv lists every compared theorem with its conditions. Names and numbers in square brackets are those of the paper's reference list.

Theorem numbers as in version 4 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000065&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_stein-cone-multiplier-conjecture-every-dimension/

## Contents

- `paper/stein_cone_multiplier_conjecture_every_dimension_v4.pdf`: the paper (v4, 30 pages).
- `paper/stein_cone_multiplier_conjecture_every_dimension_v4.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_stein-cone-multiplier-conjecture-every-dimension/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_stein-cone-multiplier-conjecture-every-dimension/blob/main/timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-22 23:45:46 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981247** (`2026-12-23 00:14:22 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_stein-cone-multiplier-conjecture-every-dimension/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_stein-cone-multiplier-conjecture-every-dimension/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 03:42:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981388** (`2026-12-24 04:19:06 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
