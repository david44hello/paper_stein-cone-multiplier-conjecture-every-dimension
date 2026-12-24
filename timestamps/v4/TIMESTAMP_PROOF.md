# Cryptographic Timestamp Proof — paper_stein-cone-multiplier-conjecture-every-dimension (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_stein-cone-multiplier-conjecture-every-dimension (v4)`
- **Proof Package Generated:** `2026-12-24 03:42:24 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `a73b54de657a965cdc102212946e182312e7119492a4b7256be0ebeb211f1dca`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 03:42:18 UTC** (signed by DigiCert, serial `0x22A50B05B0D9A4E9AE1DC716C73B03A4`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 03:42 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `stein_cone_multiplier_conjecture_every_dimension_v4.pdf` | 760,312 | `42bbe2454754c7be4e7ac6e1e35a5ebafbf88967d7be219c50832a1fd1d175b6` |
| `stein_cone_multiplier_conjecture_every_dimension_v4.tex` | 125,735 | `77f78b03ff80b59f7dc505ae59dfd5c5bc53e4f49f30863d7b12743e9f45bda5` |
| `stein_cone_multiplier_conjecture_every_dimension_v4_source.zip` | 39,610 | `cad1435d401546582419f100ee0153fa90e02bc70ee3ea06bd4adb3d80c7a081` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `a73b54de657a965cdc102212946e182312e7119492a4b7256be0ebeb211f1dca`) at **`2026-12-24 03:42:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `stein_cone_multiplier_conjecture_every_dimension_v4.pdf.tsr` certifies `stein_cone_multiplier_conjecture_every_dimension_v4.pdf` (SHA-256 `42bbe2454754c7be4e7ac6e1e35a5ebafbf88967d7be219c50832a1fd1d175b6`) at **`2026-12-24 03:42:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `a73b54de657a965cdc102212946e182312e7119492a4b7256be0ebeb211f1dca`) — **Pending Bitcoin confirmation — submitted 2026-12-24 03:42 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `stein_cone_multiplier_conjecture_every_dimension_v4.pdf.ots` certifies `stein_cone_multiplier_conjecture_every_dimension_v4.pdf` (SHA-256 `42bbe2454754c7be4e7ac6e1e35a5ebafbf88967d7be219c50832a1fd1d175b6`) — **Pending Bitcoin confirmation — submitted 2026-12-24 03:42 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25567882
- **GitHub:** https://github.com/david44hello/paper_stein-cone-multiplier-conjecture-every-dimension/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25567882`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_stein-cone-multiplier-conjecture-every-dimension/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_stein-cone-multiplier-conjecture-every-dimension`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_stein-cone-multiplier-conjecture-every-dimension (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `stein_cone_multiplier_conjecture_every_dimension_v4.pdf` and `stein_cone_multiplier_conjecture_every_dimension_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
