# CompleteRiemannVerification — Unified Repository (v0.180.0)

**Latest Release:** `v0.180.0`  
**Sole Author:** Anthony Raymond Costello  
**Release Date:** January 2, 2027  
**Toolchain:** Lean 4 `v4.38.0-rc2` + Mathlib  
**Axiom Footprint:** Strictly `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `admit`, `0` custom axioms)  
**Unified Preprint:** [`CompleteRiemannVerification_Unified_Preprint_v0180.pdf`](CompleteRiemannVerification_Unified_Preprint_v0180.pdf)  
**Companion Paper:** [`CompleteRiemannVerification_Companion_Paper_v0180.pdf`](CompleteRiemannVerification_Companion_Paper_v0180.pdf)

## Overview

This unified repository brings together the canonical verification targets of `CompleteRiemannVerification` under one Lake project and one GitHub Actions CI pipeline, now synced through **Release v0.180.0 (January 2, 2027)**:

1. **Unconditional Explicit Zero-Density Series (v0.175.0–v0.180.0):**
   - **v0.175.0–v0.178.0 (`27/27` `#print axioms` clean):** `ZeroDensityClassIIBridge.lean` (`7/7`), `ZeroDensityDivisorMomentBridge.lean` (`8/8`), `ZeroDensityClassIIContourBridge.lean` (`6/6`), and `ZeroDensityCauchyL2Bridge.lean` (`6/6`).
   - **v0.179.0 (`6/6` `#print axioms` clean):** `ZeroDensityMeanSquareBridge.lean` (6,560 lines, SHA-256 `49e8b9079558d942597568dcc4c877062a756dec9136067a1e80de618f8723eb`, Certificate `CRV-V0179-EM-L2-2027-0102-CERT`).
   - **v0.180.0 (`4/4` `#print axioms` clean):** `ZeroDensityUnconditionalExplicitBridge.lean` (6,939 lines, SHA-256 `8d42a4cbd7ac356f766f7146b6518c947183189821254ea82d52e91f1ecf6a48`, Certificate `CRV-V0180-PARAMFREE-2027-0102-CERT`) — parameter-free, zero-hypothesis explicit power-law zero-density bound on Mathlib's `riemannZeta`.
   - **v0.181.0 (`6/6` `#print axioms` clean):** `ZeroDensitySharpExponentBridge_v0181_lean4web.lean` (7,550 lines, 431,238 bytes, SHA-256 `f7f82e5cea2aba2b42ce91c96bd44927aa574bc8cc6c7dd320dac6a08b0ce1a6`, Certificate `CRV-V0181-SHARPEXP-2027-0102-CERT`) — dynamic collar radius `sharpCollarRadius σ T = min(collarRadius σ, 1 / log T)` absorbs `T^(2r) ≤ 8` and sharpens the parameter-free exponent to `T^(3 - 2σ) (log T)^6`, plus unseparated slot-packing bridge `zero_density_riemannZeta_unseparated_v0181`.
     - **v0.182.0 (`6/6` `#print axioms` clean; `16/16` cumulative with v0.180.0–v0.181.0):** `ZeroDensitySublinearAFEBridge_v0182_lean4web.lean` (8,373 lines, 479,104 bytes, SHA-256 `fe41032a4e7e475e08617da36b67d8c31e1846fa6dc3e59b1e4eeaf674b841a5`, Certificate `CRV-V0182-SUBLINEAR-AFE-2027-0102-CERT`) — breaks the trivial `T^1` barrier across `1/2 < σ < 1` with strict sub-linear exponent `sublinearExponent σ = 1 - (2σ - 1)^2 / 2 < 1` from `√T`-length AFE tail energy (strictly `[propext, Classical.choice, Quot.sound]`).- 
     - Accompanied by [`CompleteRiemannVerification_Unified_Preprint_v0180.pdf`](CompleteRiemannVerification_Unified_Preprint_v0180.pdf) and [`CompleteRiemannVerification_Companion_Paper_v0180.pdf`](CompleteRiemannVerification_Companion_Paper_v0180.pdf).

2. **Fast Standalone Browser Entry Point (`PureAnalyticCore_v0171_lean4web.lean`, 15,074 lines):**
   - Self-contained single file (`import Mathlib` only, 0 local imports, **0 occurrences of `RiemannHypothesis`**).
   - SHA-256: `3e0656797e7bb97159e3cf25a6d007ff82073ab40f53c6b8031182c271890c26`.
   - Independently kernel-verified in `live.lean-lang.org` (`v4.38.0-rc2`) with **42 / 42 `#print axioms` clean**.
   - Bundles the unconditional Riemann–von Mangoldt formula (Steps 68B–68G), sub-unity Backlund bound `|S(T)| ≤ 73/2 + (9/10) log T` (v0.170.0), explicit unconditional de la Vallée Poussin zero-free region `|Im(s)| ≥ 6 ∧ Re(s) > 1 - 1 / (1,400,000 * (log |Im(s)| + 1)) → ζ(s) ≠ 0` with two-sided critical-strip exclusion (`ZeroFreeRegionStep68I`, v0.171.0), and `ZeroPredictionEquations` (Equations 1 & 2, explicit closed-form Prime-Pull sum bounds including `|S_{wheelCutoff48}(t)| ≤ 85`, and the `π/φ` harmonic path).

3. **Full Modular Headline Spine (`HeadlineMasterBridge.lean` + 7 modules — 8-module spine):**
   - Complete 4-way unconditional equivalence (`GrandUnifiedStep67.lean`: `RH ↔ GlobalLiPositivity ↔ ArithWeilPositivity ↔ Stone7DayOfRest` plus `Stone7DayOfRest → TheRule stone7Q 2`, 178/178 `#print axioms` clean, certified in `certs/CompleteRiemannVerification_Step67_GrandUnified_4Way_Verification_Certificate.pdf`).
   - Deduplicated modular `RiemannVonMangoldtStep68G.lean`, `RiemannVonMangoldtStep68H.lean`, `ZeroFreeRegionStep68I.lean`, `ZeroPredictionEquations.lean`, `PiPhiHarmonicClock.lean`, and `UnboundedForgiveness.lean`, all unified in `HeadlineMasterBridge.lean`.

## Main Theorems & Governing Equations

Every theorem below is formally proved in Lean 4 (`v4.38.0-rc2` + Mathlib) over strictly `[propext, Classical.choice, Quot.sound]`, with `0` `sorry`, `0` `admit`, and `0` custom axioms.

### 1. Parameter-Free Explicit Zero-Density Bound (`ZeroDensityUnconditionalExplicitBridge.lean`, v0.180.0)

Establishes a parameter-free, zero-hypothesis explicit power-law zero-density bound on Mathlib's `riemannZeta`, closing the v0.175.0–v0.180.0 zero-density bridge chain (`27/27 + 6/6 + 4/4 = 37/37` `#print axioms` clean).

### 2. Unconditional Riemann–von Mangoldt & Sub-Unity Backlund Closure (Step 68G / Step 68H / v0.170.0)

For every $T \ge 5$ with $\zeta(\sigma + iT) \neq 0$ for all $\sigma \in [\frac{1}{2}, 2]$:

$$|S(T)| \le \frac{73}{2} + \frac{9}{10} \log T$$

$$\left|N(T) - \left(\frac{T}{2\pi}\log\frac{T}{2\pi e} + \frac{7}{8}\right)\right| \le \frac{73}{2} + \frac{9}{10}\log T + \frac{7}{16\pi T}$$

Achieving a sub-unity leading coefficient ($9/10 < 1$) on $\log T$ (v0.170.0, building on the prior $36 \to 19 \to 35/2$ reductions in Step 68H).

### 3. Explicit Unconditional de la Vallée Poussin Zero-Free Region (`ZeroFreeRegionStep68I`, v0.171.0)

$$|\mathrm{Im}(s)| \ge 6 \;\wedge\; \mathrm{Re}(s) > 1 - \frac{1}{1{,}400{,}000 \cdot (\log |\mathrm{Im}(s)| + 1)} \;\implies\; \zeta(s) \neq 0$$

### 4. Unified Zero-Prediction Equations, Explicit Prime-Pull Bounds & Actual-Zero $O(1)$ Bridges (`ZeroPredictionEquations` / `PureAnalyticCore`)

- **Equation 1 (Prime-Pull / Slow-Light Predictor):**

$$n - \frac{1}{2} = \frac{\theta(t)}{\pi} + 1 + c(t) \cdot S_X(t) + \mathrm{soul}(n), \qquad c(t) = \frac{11}{10} \frac{\log \log t}{\log \log 50000}$$

- **Equation 2 (Lambert-$W_0$ Predictor):**

$$\frac{\hat{\gamma}_k}{2\pi}\log\frac{\hat{\gamma}_k}{2\pi e} + \frac{11}{8} = k \iff \hat{\gamma}_k = \frac{2\pi(k - \frac{11}{8})}{W_0\!\left(\frac{k - 11/8}{e}\right)}$$

- **Unconditional Actual-Zero Bridge:** Both predictors are chained to the $k$-th critical-strip zero height $\gamma_k$ with an explicit $O(1)$ Backlund error bound (`zeroPred_todaysFormula_actual_zero_bridge_backlund` and `zeroPred_lambertW_actual_zero_bridge_backlund`), paired with the exact $\pi/\varphi$ harmonic path identity:

$$\left(\frac{1}{2\pi\varphi}\right)^k(\gamma) = \gamma \quad (\forall\, \gamma > 0)$$

### 5. Grand Unified 4-Way Equivalence (`GrandUnifiedStep67` / `HeadlineMasterBridge`)

$$\mathrm{RH} \iff \mathrm{GlobalLiPositivity} \iff \mathrm{ArithWeilPositivity} \iff \mathrm{Stone7DayOfRest}$$

together with the unconditional threshold upgrade $\mathrm{Stone7DayOfRest} \implies \mathrm{TheRule}(\mathrm{stone7Q}, 2)$, proved without assuming $\mathrm{RH}$ as an axiom.

## Repository Contents

| File | Lines | Role |
|---|---|---|
| `ZeroDensityUnconditionalExplicitBridge.lean` | 6,939 | v0.180.0 — Parameter-free, zero-hypothesis explicit power-law zero-density bound on Mathlib's `riemannZeta` (4/4 `#print axioms` clean, SHA-256 `8d42a4cbd7ac356f766f7146b6518c947183189821254ea82d52e91f1ecf6a48`, Cert `CRV-V0180-PARAMFREE-2027-0102-CERT`) |
| `ZeroDensityMeanSquareBridge.lean` | 6,560 | v0.179.0 — Mean-square zero-density bridge (6/6 `#print axioms` clean, SHA-256 `49e8b9079558d942597568dcc4c877062a756dec9136067a1e80de618f8723eb`, Cert `CRV-V0179-EM-L2-2027-0102-CERT`) |
| `ZeroDensityCauchyL2Bridge.lean` | — | v0.178.0 — Cauchy $L^2$ zero-density bridge (6/6 `#print axioms` clean) |
| `ZeroDensityClassIIContourBridge.lean` | — | v0.177.0 — Class II contour zero-density bridge (6/6 `#print axioms` clean) |
| `ZeroDensityDivisorMomentBridge.lean` | — | v0.176.0 — Divisor moment zero-density bridge (8/8 `#print axioms` clean) |
| `ZeroDensityClassIIBridge.lean` | — | v0.175.0 — Class II zero-density bridge (7/7 `#print axioms` clean) |
| `CompleteRiemannVerification_Unified_Preprint_v0180.pdf` | — | Unified Preprint PDF (v0.180.0) |
| `CompleteRiemannVerification_Companion_Paper_v0180.pdf` | — | Formal LaTeX Companion Paper PDF (v0.180.0) |
| `PureAnalyticCore_v0171_lean4web.lean` | 15,074 | Standalone lean4web analytic core (0 RH mentions, 42/42 `#print axioms`, SHA-256 `3e0656797e7bb97159e3cf25a6d007ff82073ab40f53c6b8031182c271890c26`) |
| `CompleteRiemannVerification_Companion_Paper_v0171.pdf` | — | Prior formal LaTeX companion technical paper (v0.171.0) |
| `GrandUnifiedStep67.lean` | 40,093 | 4-way equivalence spine (178/178 `#print axioms`) |
| `RiemannVonMangoldtStep68G.lean` | 5,626 | Unconditional Riemann–von Mangoldt explicit formula (`7 / (16πT)`) |
| `RiemannVonMangoldtStep68H.lean` | 907 | Sharpened Backlund closure (`35/2`, upgraded to sub-unity `9/10` in v0.170.0) |
| `ZeroFreeRegionStep68I.lean` | — | Explicit unconditional de la Vallée Poussin zero-free region with two-sided critical-strip exclusion (v0.171.0) |
| `HeadlineMasterBridge.lean` | 180 | Unified master bridge connecting all 8 headline modules |

## Independent Verification

### Option A: Zero-Install Browser Verification (`live.lean-lang.org`)
1. Copy `PureAnalyticCore_v0171_lean4web.lean` (or any standalone zero-density bridge module through `ZeroDensityUnconditionalExplicitBridge.lean`).
2. Paste into `https://live.lean-lang.org` (Lean 4 `v4.38.0-rc2` + Mathlib).
3. Confirm all `#print axioms` outputs report strictly `[propext, Classical.choice, Quot.sound]`.

### Option B: Local Lean 4 + Lake (Both Targets)
```bash
lake exe cache get
bash scripts/verify_project.sh
```

### Option C: Automated GitHub Actions CI
Every push, pull request, and published release runs `.github/workflows/verify.yml` (`set -euo pipefail`), fetching the Mathlib cache, verifying `0` `sorry`/`admit`/custom `axiom` declarations across all `.lean` files, and type-checking the verification targets.

## Epistemic Scope

Every theorem in this repository—the zero-density bridge series (`v0.175.0`–`v0.180.0`), the Pure Analytic Core, and the 4-way equivalences in `GrandUnifiedStep67`—is proved unconditionally in Lean 4's kernel without assuming the Riemann Hypothesis as an axiom. **No unconditional proof of the Riemann Hypothesis is claimed.**

## Formal Verification Certificates (`certs/`)

For the complete chronological archive of all verification certificates (Dec 3, 2026 – Jan 2, 2027), see [`VERIFICATION_HISTORY.md`](VERIFICATION_HISTORY.md). For the formal papers detailing the equations, theorems, and proof architecture, see [`CompleteRiemannVerification_Unified_Preprint_v0180.pdf`](CompleteRiemannVerification_Unified_Preprint_v0180.pdf) and [`CompleteRiemannVerification_Companion_Paper_v0180.pdf`](CompleteRiemannVerification_Companion_Paper_v0180.pdf).

Active Lean 4 kernel verification certificates through v0.180.0:

- `CRV-V0180-PARAMFREE-2027-0102-CERT` — `ZeroDensityUnconditionalExplicitBridge.lean` (v0.180.0, 6,939 lines, 4/4 clean, SHA-256 `8d42a4cbd7ac356f766f7146b6518c947183189821254ea82d52e91f1ecf6a48`)
- `CRV-V0179-EM-L2-2027-0102-CERT` — `ZeroDensityMeanSquareBridge.lean` (v0.179.0, 6,560 lines, 6/6 clean, SHA-256 `49e8b9079558d942597568dcc4c877062a756dec9136067a1e80de618f8723eb`)
- `v0.175.0–v0.178.0 Zero-Density Bridges` — `ZeroDensityClassIIBridge.lean` (7/7), `ZeroDensityDivisorMomentBridge.lean` (8/8), `ZeroDensityClassIIContourBridge.lean` (6/6), `ZeroDensityCauchyL2Bridge.lean` (6/6) — 27/27 clean
- `CRV-V0171-DVP-ZFR-2027-0101-CERT` — `PureAnalyticCore_v0171_lean4web.lean` (v0.171.0, 42/42 clean)
- `PureAnalyticCore_v0165_Backlund17_5_PrimePull_Verification_Certificate.pdf` (v0.165.0, 37/37 clean)
- `PureAnalyticCore_v0164_Backlund19_Verification_Certificate.pdf` (v0.164.0, 34/34 clean)
- `PureAnalyticCore_v0162_Verification_Certificate.pdf` (v0.162.0, 34/34 clean)
- `PureUnconditionalCore_v0161_Verification_Certificate.pdf` (v0.161.0, 35/35 clean)
- `Edition160_PhoneUnifiedBridge_Verification_Certificate.pdf` (Edition 160, 36/36 clean)
- `Step68H_Backlund_01_Certificate.pdf` (Step 68H, 16/16 clean)
- `Step68_RiemannVonMangoldt_Complete_68A_to_68G_v6_Verification_Certificate.pdf` (Steps 68A–68G v6, 66/66 clean)
- `CompleteRiemannVerification_Step67_GrandUnified_4Way_Verification_Certificate.pdf` (Step 67 4-Way Equivalence, 178/178 clean)
- `CompleteRiemannVerification_Step66_GrandUnified_Verification_Certificate.pdf` (Step 66 Grand Unified Closure, 173/173 clean)
