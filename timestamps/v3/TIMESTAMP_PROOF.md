# Cryptographic Timestamp Proof — paper_stein-cone-multiplier-conjecture-every-dimension (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_stein-cone-multiplier-conjecture-every-dimension (v3)`
- **Proof Package Generated:** `2026-12-22 23:45:52 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `403b9ec7e13adc834d680650e73e8a318f5f438343f730a7085070df60a9a794`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 23:45:46 UTC** (signed by DigiCert, serial `0x19BE2B71EABF11E240865E125449CABB`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 23:45 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `stein_cone_multiplier_conjecture_every_dimension_v3.pdf` | 763,897 | `570f71bd09b68b2cc12a11e976564c4916d0a51147eadaf08713abd95463dcde` |
| `stein_cone_multiplier_conjecture_every_dimension_v3_source.zip` | 39,770 | `dd34e04a75b5ea09588531ee04bd4d782938690e7ed73fc1435a112b0e4d5452` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `403b9ec7e13adc834d680650e73e8a318f5f438343f730a7085070df60a9a794`) at **`2026-12-22 23:45:46 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `stein_cone_multiplier_conjecture_every_dimension_v3.pdf.tsr` certifies `stein_cone_multiplier_conjecture_every_dimension_v3.pdf` (SHA-256 `570f71bd09b68b2cc12a11e976564c4916d0a51147eadaf08713abd95463dcde`) at **`2026-12-22 23:45:46 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `403b9ec7e13adc834d680650e73e8a318f5f438343f730a7085070df60a9a794`) — **Pending Bitcoin confirmation — submitted 2026-12-22 23:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `stein_cone_multiplier_conjecture_every_dimension_v3.pdf.ots` certifies `stein_cone_multiplier_conjecture_every_dimension_v3.pdf` (SHA-256 `570f71bd09b68b2cc12a11e976564c4916d0a51147eadaf08713abd95463dcde`) — **Pending Bitcoin confirmation — submitted 2026-12-22 23:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25546900
- **GitHub:** https://github.com/david44hello/paper_stein-cone-multiplier-conjecture-every-dimension/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25546900`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_stein-cone-multiplier-conjecture-every-dimension/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_stein-cone-multiplier-conjecture-every-dimension`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_stein-cone-multiplier-conjecture-every-dimension (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `stein_cone_multiplier_conjecture_every_dimension_v3.pdf` and `stein_cone_multiplier_conjecture_every_dimension_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
