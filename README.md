# Stein's (1979) Cone Multiplier Conjecture Is True in Every Dimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** Version 3 (`2026-12-22, 23:45 UTC`)  
**Zenodo DOI (v3):** https://doi.org/10.5281/zenodo.25546900 (latest version concept DOI: https://doi.org/10.5281/zenodo.25188787)  
**MathPreprints:** https://mathpreprints.org/MTAOG.HRBRW  
**Hexagon:** https://hexagonmath.org/2612.02023  

## Abstract

Stein conjectured in 1979 that the cone multiplier of order lambda is bounded on L^p(R^{n+1}) whenever 1 < p < infinity and lambda > max{0, n|1/p - 1/2| - 1/2}. We prove this for every n >= 2; the case n = 2 is due to Guth, Wang, and Zhang. We also let the aperture of the cone vary over a nonempty set E. If lambda is above the sharp threshold for maximal bounds, then the maximal operator over E has norm comparable to sqrt(log(1 + D)), both on L^p and into weak L^p, uniformly in E. Here D is the number of dyadic octaves [2^j, 2^{j+1}) that E meets. If the temporal frequencies stay in a band away from zero, then the maximal operator over all apertures is bounded in the same range. For these results we use local smoothing for the wave equation. Independently of it, we construct a continuous, rapidly decreasing function whose cone means diverge almost everywhere for all lambda > 0 simultaneously. This disproves a conjecture of Chen, He, Li, and Yan.

## Files

- `stein_cone_multiplier_conjecture_every_dimension_v3.pdf` — Version 3 preprint PDF (30 pages)
- `stein_cone_multiplier_conjecture_every_dimension_v3.tex` — LaTeX source
- `CITATION.cff` — citation metadata
- `SHA256SUMS` — SHA-256 checksums

## Lean 4 formalization

Lean 4 source is archived at immutable tag [`v2.01/lean`](https://github.com/david44hello/paper_stein-cone-multiplier-conjecture-every-dimension/tree/v2.01/lean) (checked with `lake comparator` using `nanoda` 0.4.32; combines three intermediate steps from Lemmas 2.1, 3.2, and 5.1; Theorems 1.1–1.4 are not formalized as stated).

## License

Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-22 23:45:46 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981247** (`2026-12-23 00:14:22 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
