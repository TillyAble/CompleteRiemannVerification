import Mathlib

/-!
# CompleteRiemannVerification — `ZeroDensityUnconditionalExplicitBridge` (`v0.180.0`)

Standalone, self-sufficient Lean 4 (`v4.38.0-rc2` + Mathlib / `live.lean-lang.org`) module
extending `v0.179.0` (`ZeroDensityMeanSquareBridge`) by **eliminating all four auxiliary
parameters `(X, N, K, r)`** and proving a **100% parameter-free, zero-hypothesis,
closed-form explicit power-law zero-density bound directly on Mathlib's `riemannZeta`**:

  `|S| ≤ unconditionalZeroDensityConst σ · T^(3 - 2(σ - collarRadius σ)) · (log T)^6`

for every `1/2 < σ < 1`, `3 ≤ T`, and every `(4 / log T)`-separated finite set `S ⊆ [0, T]`
of zeros of `riemannZeta (σ + i t)`.

Author: Anthony Raymond Costello (`tonycostelloorlando@gmail.com`)
Version: `v0.180.0`
Axiom discipline: Zero `sorry`, zero `admit`, zero custom axioms.
Expected `#print axioms`: strictly `[propext, Classical.choice, Quot.sound]`.
-/

/-!
# CompleteRiemannVerification — `ZeroDensityMeanSquareBridge` (`v0.179.0`)

Standalone, self-sufficient Lean 4 (`v4.38.0-rc2` + Mathlib / `live.lean-lang.org`) module
extending `v0.178.0` (`ZeroDensityCauchyL2Bridge`) with the **unconditional Euler–Maclaurin
vertical `L²` mean-square bridge** for `ζ(s) M_X(s) - 1`, discharging the collar-strip `L²`
hypothesis `hM` completely and yielding the first **100% unconditional, zero-hypothesis explicit
zero-density bound directly on Mathlib's `riemannZeta`**!

Author: Anthony Raymond Costello (`tonycostelloorlando@gmail.com`)
Version: `v0.179.0`
Axiom discipline: Zero `sorry`, zero `admit`, zero custom axioms.
Expected `#print axioms`: strictly `[propext, Classical.choice, Quot.sound]`.

Contents:
- Sections A–G: Verbatim `v0.173.0`–`v0.178.0`.
- Section H: Verbatim kernel-verified Euler–Maclaurin analytic continuation (`Stone7Step49Mobile`–`Stone7Step52Mobile`)
  giving `riemannZeta_eulerMaclaurin_bound_of_emDomain`.
- Section I: `CompleteRiemannVerification.ZeroDensityMeanSquareBridge` (`v0.179.0`):
  1. Pointwise Euler–Maclaurin tail bound `riemannZeta_sub_partialSum_le` for `ζ(s) - ∑_{n=1}^K n^{-s}`.
  2. Exact truncated Möbius convolution identity `zetaPartialSum_mul_mobiusMollifier_sub_one_eq`,
     vanishing `truncConvCoeff_vanish` for `n ≤ min(X, K)`, and divisor bound `norm_truncConvCoeff_le_divisors`.
  3. Unconditional vertical `L²` mean-square bound `mollifiedZetaRemainder_vertical_L2_le` combining
     Montgomery–Vaughan (`dirichletPoly_mean_value_on_interval`), sharp divisor moments (`sum_divisor_sq_div_nat_le`),
     harmonic sum (`harmonic_sum_le_one_add_log`), and Euler–Maclaurin (`riemannZeta_sub_partialSum_le`).
  4. **100% Unconditional Zero-Hypothesis Explicit Zero-Density Bound on `riemannZeta`**
     (`zero_density_riemannZeta_unconditional_eulerMaclaurin_v0179`): discharges `hM` in
     `zero_density_riemannZeta_from_strip_L2_sup` with zero remaining analytic hypotheses.
  5. Master theorem `zero_density_mean_square_bridge_master_v0179` + `#print axioms`.
-/


/-!
# CompleteRiemannVerification — `ZeroDensityCauchyL2Bridge` (`v0.178.0`)

Standalone, self-sufficient Lean 4 (`v4.38.0-rc2` + Mathlib / `live.lean-lang.org`) module
extending `v0.177.0` (`ZeroDensityClassIIContourBridge`) with the **unconditional holomorphic
Cauchy `L²` derivative-to-value theorem**, completely eliminating the vertical derivative
integral `∫ ‖f'_X‖²` from `zetaMollifierSobolevEnergy` directly on `riemannZeta`!

Author: Anthony Raymond Costello (`tonycostelloorlando@gmail.com`)
Version: `v0.178.0`
Axiom discipline: Zero `sorry`, zero `admit`, zero custom axioms.
Expected `#print axioms`: strictly `[propext, Classical.choice, Quot.sound]`.

Contents:
- Sections A–F: Verbatim `v0.173.0`–`v0.177.0`.
- Section G: `CompleteRiemannVerification.ZeroDensityCauchyL2Bridge` (`v0.178.0`):
  1. Verbatim verified `Step28` Cauchy mean-value property (`holomorphic_mean_value_v0178`)
     and `[0, 2π]` Cauchy–Schwarz (`sq_circleAvg_le_v0178`).
  2. **Pointwise Cauchy Derivative `L²` Circle Bound** (`holomorphic_norm_deriv_sq_le_circle_L2`):
     For any holomorphic `F` on `Metric.ball s₀ R` and `0 < r < R`:
     `‖deriv F s₀‖² ≤ (2π r²)⁻¹ · ∫ θ in 0..2π, ‖F (s₀ + r e^{iθ})‖²`.
  3. **Vertical-Line `L²` Derivative-to-Collar-Strip Reduction** (`holomorphic_vertical_deriv_L2_le`):
     For any holomorphic `F` on `{s : ℂ | s ≠ 1}`, `σ < 1`, `0 < r < 1 - σ`, `a ≤ b`:
     `∫ u in a..b, ‖deriv F (σ + iu) * I‖² ≤ (2π r²)⁻¹ ∫_0^{2π} ∫_{a-r}^{b+r} ‖F ((σ + r cos θ) + iv)‖² dv dθ`.
  4. **Pure `L²` Value Zero-Layer Bound on `riemannZeta`** (`zetaMollifierSobolevEnergy_le_pure_L2`,
     `zero_density_riemannZeta_pure_L2_value_bound`, `zero_density_riemannZeta_from_strip_L2_sup`):
     Eliminates BOTH `P_{X,N}` AND `f'_X` completely from Class II:
     `|S| ≤ 4800 · T · X^(1 - 2σ) · (log T)⁶ + (12 log N + 8 / (r² log N)) · M`
     for any uniform collar `L²` bound `M` on `∫_{-δ-r}^{T+δ+r} ‖ζ(σ'+iv)M_X(σ'+iv) - 1‖² dv`
     (`σ' ∈ [σ - r, σ + r]`).
  5. Master theorem `zero_density_cauchy_L2_bridge_master_v0178` + `#print axioms`.
-/

/-!
# CompleteRiemannVerification — `ZeroDensityClassIIContourBridge` (`v0.177.0`)

Standalone, self-sufficient Lean 4 (`v4.38.0-rc2` + Mathlib / `live.lean-lang.org`) module
extending `v0.176.0` (`ZeroDensityDivisorMomentBridge`) by:
1. **Unconditionally decoupling `classIISobolevEnergy`** via `‖f_X - P_{X,N}‖² ≤ 2‖f_X‖² + 2‖P_{X,N}‖²`
   and discharging the entire `P_{X,N}` / `P'_{X,N}` half into the Class I Carlson term using
   `dirichletPoly_mean_value_on_interval` + `sum_mollifiedTailCoeff_sq_rpow_le` — completely
   eliminating the finite tail polynomial `P_{X,N}` from Class II!
2. **Proving the pure mollified-zeta `H¹` Sobolev bound directly on `riemannZeta`**:
   `|S| ≤ 4800 · T · X^(1 - 2σ) · (log T)⁶ + zetaMollifierSobolevEnergy X N σ T`
   uniformly for all `1 ≤ X ≤ N`, `3 ≤ N ≤ T`, `σ ∈ [1/2, 1)`.
3. **Proving exact Hadamard/Gabriel `L²`-convexity interpolation** between the critical line
   `Re(s) = 1/2` and the right edge `Re(s) = 1`, together with **exact integer-floor Carlson
   exponent balancing** (`N = ⌊T⌋₊`, `X = ⌊T^(2σ - 1)⌋₊`), yielding the explicit Carlson
   zero-layer bound `|S| ≤ (9600 + max C₀ C₁) · T^(4σ(1 - σ)) · (log T)^(max 6 (max B₀ B₁))`
   with zero free parameters `X` or `N`.

Author: Anthony Raymond Costello (`tonycostelloorlando@gmail.com`)
Version: `v0.177.0`
Axiom discipline: Zero `sorry`, zero `admit`, zero custom axioms.
Expected `#print axioms`: strictly `[propext, Classical.choice, Quot.sound]`.
-/

/-!
# CompleteRiemannVerification — `ZeroDensityDivisorMomentBridge` (`v0.176.0`)

Standalone, self-sufficient Lean 4 (`v4.38.0-rc2` + Mathlib / `live.lean-lang.org`) module
extending `v0.175.0` (`ZeroDensityClassIIBridge`) with the **unconditional sharp divisor-moment
bound** `∑_{n=1}^N d(n)² / n ≤ (1 + log N)⁴` and **complete unconditional discharge of
Carlson's Class I bound** `1600 · T · X^(1 - 2σ) · (log T)⁶` directly on `riemannZeta`
uniformly for all `σ ∈ [1/2, 1)` (eliminating both the extra factor of `N` and the
`1 / (2σ - 1)` pole from `v0.174.0`–`v0.175.0`).

Author: Anthony Raymond Costello (`tonycostelloorlando@gmail.com`)
Version: `v0.176.0`
Axiom discipline: Zero `sorry`, zero `admit`, zero custom axioms.
Expected `#print axioms`: strictly `[propext, Classical.choice, Quot.sound]`.

Contents:
- Sections A–D: Verbatim `v0.173.0` (`ZeroDensityEstimate`), `v0.174.0`
  (`ZeroDensityMollifierBridge`), and `v0.175.0` (`ZeroDensityClassIIBridge`).
- Section E: `CompleteRiemannVerification.ZeroDensityDivisorMomentBridge` (`v0.176.0`):
  1. Submultiplicativity of the divisor function (`divisor_mul_le`: `d(a * b) ≤ d(a) * d(b)`)
     and elementary harmonic sum bound (`harmonic_sum_le_one_add_log`).
  2. General divisor-convolution square bound (`sum_divisors_mul_le`) yielding
     `∑_{n=1}^N d(n) n^(-α) ≤ (∑_{a=1}^N a^(-α))²`,
     `∑_{n=1}^N d(n)² n^(-α) ≤ (∑_{a=1}^N a^(-α))⁴`, and
     `∑_{n=1}^N d(n)² / n ≤ (1 + log N)⁴`.
  3. Sharp uniform tail divisor-moment bound (`sum_mollifiedTailCoeff_sq_rpow_le`):
     `∑_{n=1}^N ‖a_X(n)‖² n^(-2σ) ≤ X^(1 - 2σ) · (1 + log N)⁴` for all `σ ≥ 1/2`.
  4. Sharp Class I + Class II `riemannZeta` zero-layer bound
     (`zero_density_riemannZeta_sharp_classI_classII_bound`) and exact Carlson Class I
     discharge (`zero_density_riemannZeta_carlson_classI_discharged`):
     `|S| ≤ 1600 · T · X^(1 - 2σ) · (log T)⁶ + classIISobolevEnergy X N σ T`.
  5. Master theorem `zero_density_divisor_moment_bridge_master_v0176` + `#print axioms`.
-/

/-!
# CompleteRiemannVerification — `ZeroDensityClassIIBridge` (`v0.175.0`)

Standalone, self-sufficient Lean 4 (`v4.38.0-rc2` + Mathlib / `live.lean-lang.org`) module
extending `v0.174.0` (`ZeroDensityMollifierBridge`) with the **unconditional Class II cutoff
remainder Sobolev–Gallagher large-values bound** directly on `riemannZeta` and the exact
two-class Carlson zero-density assembly bridge (`HasCarlsonTwoClassDetection` →
`HasCarlsonZeroDensity` → `ZeroDensityEstimate 4` → `N(σ, T) / T → 0`).

Author: Anthony Raymond Costello (`tonycostelloorlando@gmail.com`)
Version: `v0.175.0`
Axiom discipline: Zero `sorry`, zero `admit`, zero custom axioms.
Expected `#print axioms`: strictly `[propext, Classical.choice, Quot.sound]`.

Contents:
- Sections A–C: Verbatim `v0.173.0` (`ZeroDensityEstimate`) + `v0.174.0`
  (`ZeroDensityMollifierBridge`).
- Section D: `CompleteRiemannVerification.ZeroDensityClassIIBridge` (`v0.175.0`):
  1. General `C¹` Sobolev–Gallagher discrete `L²` packing & large-values cardinality bound
     (`sobolev_gallagher_separated_sum_le`, `sobolev_gallagher_largeValues_card_bound`).
  2. Exact `C¹` vertical differentiability & continuous derivative of the Class II cutoff
     remainder `mollifiedCutoffRemainder X N σ t = (ζ(σ+it)M_X(σ+it) - 1) - P_{X,N}(σ+it)`
     on every vertical line `σ ≠ 1` (`mollifiedCutoffRemainder_hasDerivAt`,
     `mollifiedCutoffRemainderDeriv_continuous`).
  3. Unconditional Class II Sobolev–Gallagher cardinality bound on `|S₂|` and full
     unconditional `riemannZeta` Class I + Class II layer bound
     (`zero_density_classII_sobolev_card_bound`,
      `zero_density_riemannZeta_classII_sobolev_bound`).
  4. Exact Carlson two-class exponent optimization (`carlson_exponent_optimization_v0175`),
     explicit Class I + Class II Sobolev-to-Carlson layer transfer
     (`riemannZeta_layer_carlson_bound_from_sobolev`), and full Carlson zero-density +
     sublinear decay assembly (`carlson_two_class_assembly_v0175`).
  5. Master theorem `zero_density_classII_bridge_master_v0175` + `#print axioms` verification.

Epistemic honesty:
- All theorems in Parts 1–5 are proved 100% unconditionally in Lean 4 + Mathlib (0 `sorry`,
  0 custom axioms).
- Closing the remaining analytic inputs — specifically proving the Perron/Mellin contour-shift
  bound `classIISobolevEnergy X N σ T ≤ C₂ · (T·X)^(2(1-σ)) · (log T)^B₂` from the critical-line
  mean square `∫₀ᵀ |ζ(1/2+it)M_X(1/2+it)|² dt`, and sharpening the Class I divisor moment —
  is explicitly parameterized as `HasCarlsonTwoClassDetectionFor` / analytic hypotheses.
-/

/-!
# CompleteRiemannVerification — `ZeroDensityMollifierBridge` (`v0.174.0`)

Standalone, self-sufficient Lean 4 (`v4.38.0-rc2` + Mathlib / `live.lean-lang.org`) module
bridging the verified `v0.173.0` explicit zero-density transfer engine (`ZeroDensityEstimate`)
directly to the verified `Step26`–`Step28` `riemannZeta` Möbius mollifier definitions
(`mobiusMollifier`, `mollifiedZetaRemainder`, `mollifierConvCoeff`, `divisor_card_le_two_sqrt`).

Author: Anthony Raymond Costello (`tonycostelloorlando@gmail.com`)
Version: `v0.174.0`
Axiom discipline: Zero `sorry`, zero `admit`, zero custom axioms.
Expected `#print axioms`: strictly `[propext, Classical.choice, Quot.sound]`.

Contents:
- Section A: Verbatim `CompleteRiemannVerification.ZeroDensityEstimate` (`v0.173.0`).
- Section B: Verbatim `Step26`–`Step27` Möbius mollifier & divisor-pairing lemmas
  (`mobiusMollifier`, `mollifiedZetaRemainder`, `mollifierConvCoeff`,
   `mollifiedZetaRemainder_at_zero_and_holomorphic`, `mollifier_dirichlet_cancellation_coeffs`,
   `divisor_card_le_two_sqrt`).
- Section C: `CompleteRiemannVerification.ZeroDensityMollifierBridge` (`v0.174.0`):
  1. Unification of `Step27`'s `dirichletPoly` / `mollifiedTailPoly` with `v0.173.0`'s
     `ZeroDensityEstimate.dirichletPoly` (`mollifiedTailPoly_eq_v0173_dirichletPoly`).
  2. Discharge of `hvanish` and `hcoeff` using `mollifier_dirichlet_cancellation_coeffs`
     and `divisor_card_le_two_sqrt`.
  3. Direct `riemannZeta` mollified-tail layer bounds (`zero_density_mollified_zeta_layer_bound`,
     `zero_density_mollified_zeta_tail_bound`).
  4. Analytic zero-detection transfer from `riemannZeta ρ = 0` (`mollified_tail_detects_zeta_zero`,
     `zero_density_riemannZeta_from_cutoff`).
  5. Unconditional two-class separation for any `2 / log N`-separated zero layer of
     `riemannZeta` (`zero_density_riemannZeta_two_class_split`).
  6. Master theorem `zero_density_mollifier_bridge_master_v0174`.
-/

noncomputable section
open scoped BigOperators Real
open MeasureTheory Set Filter Finset Complex

namespace CompleteRiemannVerification
namespace ZeroDensityEstimate

/-! ### Section 1: Elementary Analytic Inequalities -/

/-- Elementary lower bound `(b - a) / b ≤ log (b / a)` for `0 < a < b`. -/
lemma log_div_ge_sub_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b - a) / b ≤ Real.log (b / a) := by
  have hab_pos : 0 < a / b := div_pos ha hb
  have hexp : a / b ≤ Real.exp (-(b - a) / b) := by
    have h1 := Real.add_one_le_exp (-(b - a) / b)
    have h2 : -(b - a) / b + 1 = a / b := by
      field_simp [hb.ne']
      ring
    linarith
  have hlog : Real.log (a / b) ≤ -(b - a) / b := by
    calc Real.log (a / b)
        ≤ Real.log (Real.exp (-(b - a) / b)) := Real.log_le_log hab_pos hexp
      _ = -(b - a) / b := Real.log_exp _
  have hneg : Real.log (b / a) = -Real.log (a / b) := by
    rw [Real.log_div hb.ne' ha.ne', Real.log_div ha.ne' hb.ne']
    ring
  have hsign : -(-(b - a) / b) = (b - a) / b := by ring
  linarith

/-- Symmetric logarithmic separation bound on `{1, ..., N}`:
    `|(n : ℝ) - m| / N ≤ |log (n / m)|` for `1 ≤ m, n ≤ N`, `m ≠ n`. -/
lemma abs_log_div_ge {N m n : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N) (hne : m ≠ n) :
    |(n : ℝ) - m| / (N : ℝ) ≤ |Real.log ((n : ℝ) / m)| := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hN_pos : (0 : ℝ) < N := by
    have : 1 ≤ N := le_trans hm1 hmN
    positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub_pos : (0 : ℝ) < (n : ℝ) - m := by
      have : (m : ℝ) < n := by exact_mod_cast hlt
      linarith
    have h1 : ((n : ℝ) - m) / (N : ℝ) ≤ ((n : ℝ) - m) / (n : ℝ) := by
      apply div_le_div_of_nonneg_left hsub_pos.le hn_pos
      exact_mod_cast hnN
    have h2 : ((n : ℝ) - m) / (n : ℝ) ≤ Real.log ((n : ℝ) / m) :=
      log_div_ge_sub_div hm_pos hn_pos
    rw [abs_of_pos hsub_pos, abs_of_nonneg (le_trans (div_nonneg hsub_pos.le hn_pos.le) h2)]
    exact le_trans h1 h2
  · have hsub_pos : (0 : ℝ) < (m : ℝ) - n := by
      have : (n : ℝ) < m := by exact_mod_cast hgt
      linarith
    have h1 : ((m : ℝ) - n) / (N : ℝ) ≤ ((m : ℝ) - n) / (m : ℝ) := by
      apply div_le_div_of_nonneg_left hsub_pos.le hm_pos
      exact_mod_cast hmN
    have h2 : ((m : ℝ) - n) / (m : ℝ) ≤ Real.log ((m : ℝ) / n) :=
      log_div_ge_sub_div hn_pos hm_pos
    have hlog_eq : Real.log ((m : ℝ) / n) = -Real.log ((n : ℝ) / m) := by
      rw [Real.log_div hm_pos.ne' hn_pos.ne', Real.log_div hn_pos.ne' hm_pos.ne']
      ring
    have habs_sub : |(n : ℝ) - m| = (m : ℝ) - n := by
      rw [abs_sub_comm, abs_of_pos hsub_pos]
    have habs_log : |Real.log ((n : ℝ) / m)| = Real.log ((m : ℝ) / n) := by
      rw [abs_of_nonpos]
      · linarith
      · linarith [div_nonneg hsub_pos.le hm_pos.le]
    rw [habs_sub, habs_log]
    exact le_trans h1 h2

/-- Harmonic sum bound: `∑ k=1..N (1 / k) ≤ 1 + log N` for `N ≥ 1`. -/
lemma harmonic_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp [Finset.mem_Icc]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp [Finset.mem_Icc]
      rw [hsplit, Finset.sum_insert hnotmem]
      have hm_pos : (0 : ℝ) < m := by positivity
      have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
          Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have h := log_div_ge_sub_div hm_pos hm1_pos
        rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at h
        have hsub : (((m + 1 : ℕ) : ℝ) - (m : ℝ)) / ((m + 1 : ℕ) : ℝ) =
            (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          push_cast
          ring
        linarith
      linarith [ih hm1]

/-- Shifted reciprocal sum bound on `{1, ..., N}`:
    `∑_{m=1..N, m≠n} 1 / |n - m| ≤ 2 * (1 + log N)`. -/
lemma harmonic_shifted_sum_le {N n : ℕ} (hN : 1 ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    ∑ m ∈ (Finset.Icc 1 N).erase n, (1 : ℝ) / |(n : ℝ) - m| ≤
      2 * (1 + Real.log (N : ℝ)) := by
  let S_left := (Finset.Icc 1 N).filter (fun m => m < n)
  let S_right := (Finset.Icc 1 N).filter (fun m => n < m)
  have hpart : (Finset.Icc 1 N).erase n = S_left ∪ S_right := by
    ext m
    simp only [S_left, S_right, Finset.mem_erase, Finset.mem_union, Finset.mem_filter,
      Finset.mem_Icc]
    constructor
    · rintro ⟨hne, hm1, hmN⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨⟨hm1, hmN⟩, h⟩
      · exact Or.inr ⟨⟨hm1, hmN⟩, h⟩
    · rintro (⟨⟨hm1, hmN⟩, h⟩ | ⟨⟨hm1, hmN⟩, h⟩)
      · exact ⟨ne_of_lt h, hm1, hmN⟩
      · exact ⟨ne_of_gt h, hm1, hmN⟩
  have hdisj : Disjoint S_left S_right := by
    rw [Finset.disjoint_left]
    intro m hl hr
    simp only [S_left, S_right, Finset.mem_filter] at hl hr
    omega
  rw [hpart, Finset.sum_union hdisj]
  have hleft : ∑ m ∈ S_left, (1 : ℝ) / |(n : ℝ) - m| ≤
      ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
    have hsum_eq : ∑ m ∈ S_left, (1 : ℝ) / |(n : ℝ) - m| =
        ∑ m ∈ S_left, (1 : ℝ) / ((n - m : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro m hm
      simp only [S_left, Finset.mem_filter] at hm
      have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub (le_of_lt hm.2)
      have hpos : (0 : ℝ) < (n : ℝ) - m := by
        have : (m : ℝ) < n := by exact_mod_cast hm.2
        linarith
      rw [hcast, abs_of_pos hpos]
    rw [hsum_eq]
    calc ∑ m ∈ S_left, (1 : ℝ) / ((n - m : ℕ) : ℝ)
          = ∑ k ∈ S_left.image (fun m => n - m), (1 : ℝ) / (k : ℝ) := by
            symm
            apply Finset.sum_image
            intro x hx y hy hxy
            simp only [Finset.mem_coe, S_left, Finset.mem_filter] at hx hy
            dsimp only at hxy
            omega
        _ ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro k hk
              simp only [Finset.mem_image, S_left, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
              rcases hk with ⟨m, ⟨⟨hm1, _⟩, hlt⟩, rfl⟩
              omega
            · intro k _ _; positivity
  have hright : ∑ m ∈ S_right, (1 : ℝ) / |(n : ℝ) - m| ≤
      ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
    have hsum_eq : ∑ m ∈ S_right, (1 : ℝ) / |(n : ℝ) - m| =
        ∑ m ∈ S_right, (1 : ℝ) / ((m - n : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro m hm
      simp only [S_right, Finset.mem_filter] at hm
      have hcast : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub (le_of_lt hm.2)
      have hpos : (0 : ℝ) < (m : ℝ) - n := by
        have : (n : ℝ) < m := by exact_mod_cast hm.2
        linarith
      rw [abs_sub_comm, abs_of_pos hpos, hcast]
    rw [hsum_eq]
    calc ∑ m ∈ S_right, (1 : ℝ) / ((m - n : ℕ) : ℝ)
        = ∑ k ∈ S_right.image (fun m => m - n), (1 : ℝ) / (k : ℝ) := by
          symm
          apply Finset.sum_image
          intro x hx y hy hxy
          simp only [Finset.mem_coe, S_right, Finset.mem_filter] at hx hy
          dsimp only at hxy
          omega
      _ ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            simp only [Finset.mem_image, S_right, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
            rcases hk with ⟨m, ⟨⟨_, hmN⟩, hgt⟩, rfl⟩
            omega
          · intro k _ _; positivity
  linarith [harmonic_le_one_add_log hN]

/-- Uniform critical-line Dirichlet energy bound: for `1/2 ≤ σ` and `1 ≤ N`,
    `∑ n=1..N n^(-2σ) ≤ 1 + log N`. -/
lemma sum_rpow_neg_two_sigma_le_log {N : ℕ} {σ : ℝ} (hN : 1 ≤ N) (hσ : (1 : ℝ) / 2 ≤ σ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 * σ) ≤ 1 + Real.log (N : ℝ) := by
  calc ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 * σ)
      ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [Finset.mem_Icc] at hn
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
        have h1 : (n : ℝ) ^ (-2 * σ) ≤ (n : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        rw [Real.rpow_neg_one] at h1
        simpa [one_div] using h1
    _ ≤ 1 + Real.log (N : ℝ) := harmonic_le_one_add_log hN

/-- Mollifier tail energy bound for `σ > 1/2` and `1 ≤ X ≤ N`:
    `∑ n=X+1..N n^(-2σ) ≤ (X^(1 - 2σ) - N^(1 - 2σ)) / (2σ - 1) ≤ X^(1 - 2σ) / (2σ - 1)`. -/
lemma sum_rpow_neg_two_sigma_tail_le {X N : ℕ} {σ : ℝ}
    (hX : 1 ≤ X) (hXN : X ≤ N) (hσ : (1 : ℝ) / 2 < σ) :
    ∑ n ∈ Finset.Icc (X + 1) N, (n : ℝ) ^ (-2 * σ) ≤
      (X : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1) := by
  have hden_pos : 0 < 2 * σ - 1 := by linarith
  have htele : ∑ n ∈ Finset.Icc (X + 1) N, (n : ℝ) ^ (-2 * σ) ≤
      ((X : ℝ) ^ (1 - 2 * σ) - (N : ℝ) ^ (1 - 2 * σ)) / (2 * σ - 1) := by
    induction N with
    | zero => omega
    | succ m ih =>
      by_cases hm : m < X
      · have hXeq : m + 1 = X := by omega
        rw [hXeq]
        have hIcc : Finset.Icc (X + 1) X = ∅ := by simp
        rw [hIcc, Finset.sum_empty]
        simp
      · by_cases heq : m = X
        · subst m
          have hIcc : Finset.Icc (X + 1) (X + 1) = {X + 1} := by simp
          rw [hIcc, Finset.sum_singleton]
          have hX_pos : (0 : ℝ) < X := by positivity
          have hlt : (X : ℝ) < ((X + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self X
          let g : ℝ → ℝ := fun u => -(u ^ (1 - 2 * σ)) / (2 * σ - 1)
          have hcont : ContinuousOn g (Set.Icc (X : ℝ) ((X + 1 : ℕ) : ℝ)) := by
            apply ContinuousOn.div_const
            apply ContinuousOn.neg
            intro u hu
            have hu_pos : 0 < u := lt_of_lt_of_le hX_pos hu.1
            exact (Real.continuousAt_rpow_const u (1 - 2 * σ) (Or.inl hu_pos.ne')).continuousWithinAt
          have hderiv : ∀ u ∈ Set.Ioo (X : ℝ) ((X + 1 : ℕ) : ℝ),
              HasDerivAt g (u ^ (-2 * σ)) u := by
            intro u hu
            have hu_pos : 0 < u := lt_trans hX_pos hu.1
            have hd := Real.hasDerivAt_rpow_const (p := 1 - 2 * σ) (Or.inl hu_pos.ne')
            have hd2 := (hd.neg).div_const (2 * σ - 1)
            convert hd2 using 1
            field_simp [hden_pos.ne']
            ring_nf
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun u => u ^ (-2 * σ))
            hlt hcont hderiv
          have hc_pos : 0 < c := lt_trans hX_pos hc.1
          have hle : ((X + 1 : ℕ) : ℝ) ^ (-2 * σ) ≤ c ^ (-2 * σ) :=
            Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
          have hdiff : ((X + 1 : ℕ) : ℝ) - (X : ℝ) = 1 := by push_cast; ring
          rw [hdiff, div_one] at hslope
          have hrhs : g ((X + 1 : ℕ) : ℝ) - g (X : ℝ) =
              ((X : ℝ) ^ (1 - 2 * σ) - ((X + 1 : ℕ) : ℝ) ^ (1 - 2 * σ)) / (2 * σ - 1) := by
            simp only [g]
            ring
          linarith
        · have hXm : X ≤ m := Nat.le_of_not_lt hm
          have hsplit : Finset.Icc (X + 1) (m + 1) = insert (m + 1) (Finset.Icc (X + 1) m) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hnotmem : m + 1 ∉ Finset.Icc (X + 1) m := by simp [Finset.mem_Icc]
          rw [hsplit, Finset.sum_insert hnotmem]
          have hm_pos : (0 : ℝ) < m := by
            have : 1 ≤ m := le_trans hX hXm
            positivity
          have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
          let g : ℝ → ℝ := fun u => -(u ^ (1 - 2 * σ)) / (2 * σ - 1)
          have hcont : ContinuousOn g (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
            apply ContinuousOn.div_const
            apply ContinuousOn.neg
            intro u hu
            have hu_pos : 0 < u := lt_of_lt_of_le hm_pos hu.1
            exact (Real.continuousAt_rpow_const u (1 - 2 * σ) (Or.inl hu_pos.ne')).continuousWithinAt
          have hderiv : ∀ u ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
              HasDerivAt g (u ^ (-2 * σ)) u := by
            intro u hu
            have hu_pos : 0 < u := lt_trans hm_pos hu.1
            have hd := Real.hasDerivAt_rpow_const (p := 1 - 2 * σ) (Or.inl hu_pos.ne')
            have hd2 := (hd.neg).div_const (2 * σ - 1)
            convert hd2 using 1
            field_simp [hden_pos.ne']
            ring_nf
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun u => u ^ (-2 * σ))
            hlt hcont hderiv
          have hc_pos : 0 < c := lt_trans hm_pos hc.1
          have hle : ((m + 1 : ℕ) : ℝ) ^ (-2 * σ) ≤ c ^ (-2 * σ) :=
            Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
          have hdiff : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
          rw [hdiff, div_one] at hslope
          have hrhs : g ((m + 1 : ℕ) : ℝ) - g (m : ℝ) =
              ((m : ℝ) ^ (1 - 2 * σ) - ((m + 1 : ℕ) : ℝ) ^ (1 - 2 * σ)) / (2 * σ - 1) := by
            simp only [g]
            ring
          have ih' := ih hXm
          have hadd : ((X : ℝ) ^ (1 - 2 * σ) - (m : ℝ) ^ (1 - 2 * σ)) / (2 * σ - 1) +
              ((m : ℝ) ^ (1 - 2 * σ) - ((m + 1 : ℕ) : ℝ) ^ (1 - 2 * σ)) / (2 * σ - 1) =
              ((X : ℝ) ^ (1 - 2 * σ) - ((m + 1 : ℕ) : ℝ) ^ (1 - 2 * σ)) / (2 * σ - 1) := by
            ring
          linarith
  have hN_nonneg : 0 ≤ (N : ℝ) ^ (1 - 2 * σ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  calc ∑ n ∈ Finset.Icc (X + 1) N, (n : ℝ) ^ (-2 * σ)
      ≤ ((X : ℝ) ^ (1 - 2 * σ) - (N : ℝ) ^ (1 - 2 * σ)) / (2 * σ - 1) := htele
    _ ≤ (X : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1) := by
        apply div_le_div_of_nonneg_right _ hden_pos.le
        linarith

/-! ### Section 2: Continuous Mean-Value Theorem for Finite Dirichlet Polynomials -/

/-- Finite Dirichlet polynomial `F(σ + it) = ∑_{n=1}^N aₙ n^(-σ - it)`. -/
def dirichletPoly (N : ℕ) (a : ℕ → ℂ) (σ t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N,
    (a n * ((((n : ℝ) ^ (-σ)) : ℝ) : ℂ)) * Complex.exp (-(Complex.I * ((t * Real.log n : ℝ) : ℂ)))

/-- Weighted coefficient `bₙ = aₙ n^(-σ)`. -/
private def dCoeff (a : ℕ → ℂ) (σ : ℝ) (n : ℕ) : ℂ :=
  a n * ((((n : ℝ) ^ (-σ)) : ℝ) : ℂ)

private lemma norm_dCoeff (a : ℕ → ℂ) (σ : ℝ) (n : ℕ) :
    ‖dCoeff a σ n‖ = ‖a n‖ * (n : ℝ) ^ (-σ) := by
  simp only [dCoeff, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (-σ))]

private lemma sq_norm_dCoeff (a : ℕ → ℂ) (σ : ℝ) (n : ℕ) :
    ‖dCoeff a σ n‖ ^ 2 = ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by
  rw [norm_dCoeff, mul_pow]
  congr 1
  rw [← Real.rpow_natCast ((n : ℝ) ^ (-σ)) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1
  push_cast
  ring

private lemma continuous_sum_fn {α : Type*} [TopologicalSpace α] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous (fun _ : α => (0 : ℂ)))
  | @insert i s hi ih =>
    have hpt : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hpt]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma intervalIntegral_sum_fn {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ t in a..b, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hpt : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [hpt, Finset.sum_insert hi]
    have hfi : Continuous (f i) := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, Continuous (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum_c : Continuous (fun t => ∑ j ∈ s, f j t) := continuous_sum_fn s f hfs
    rw [intervalIntegral.integral_add (μ := MeasureTheory.volume)
      (hfi.intervalIntegrable a b) (hsum_c.intervalIntegrable a b), ih hfs]

private lemma dirichletPoly_continuous (N : ℕ) (a : ℕ → ℂ) (σ : ℝ) :
    Continuous (dirichletPoly N a σ) := by
  unfold dirichletPoly
  apply continuous_sum_fn
  intro n _
  apply Continuous.mul continuous_const
  apply Complex.continuous_exp.comp
  apply Continuous.neg
  apply Continuous.mul continuous_const
  apply Complex.continuous_ofReal.comp
  exact continuous_id.mul continuous_const

/-- Exact integral of `cos (ω t)` over `[a, b]` bounded by `2 / |ω|` for `ω ≠ 0`. -/
private lemma abs_integral_cos_le {ω a b : ℝ} (hω : ω ≠ 0) :
    |∫ t in a..b, Real.cos (ω * t)| ≤ 2 / |ω| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u => Real.sin (ω * u) / ω) (Real.cos (ω * t)) t := by
    intro t
    have h1 := (Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
    have h2 := h1.div_const ω
    exact h2.congr_deriv (by field_simp [hω])
  have hint : IntervalIntegrable (fun t => Real.cos (ω * t)) MeasureTheory.volume a b :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hint]
  rw [show Real.sin (ω * b) / ω - Real.sin (ω * a) / ω =
      (Real.sin (ω * b) - Real.sin (ω * a)) / ω by ring]
  rw [abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg ω)
  calc |Real.sin (ω * b) - Real.sin (ω * a)|
      ≤ |Real.sin (ω * b)| + |Real.sin (ω * a)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    _ = 2 := by norm_num

/-- Exact integral of `exp (I * ω * t)` over `[a, b]` bounded by `2 / |ω|` for `ω ≠ 0`. -/
private lemma norm_integral_exp_I_le {ω a b : ℝ} (hω : ω ≠ 0) :
    ‖∫ t in a..b, Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))‖ ≤ 2 / |ω| := by
  have hIω : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hd : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * ((ω * u : ℝ) : ℂ)) / (Complex.I * ω))
        (Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) t := by
    intro t
    have hlin : HasDerivAt (fun u : ℝ => Complex.I * ((ω * u : ℝ) : ℂ))
        (Complex.I * (ω : ℂ)) t := by
      have h1 : HasDerivAt (fun u : ℝ => (ω * u : ℝ)) ω t := by
        simpa using (hasDerivAt_id t).const_mul ω
      have h2 := h1.ofReal_comp
      simpa using h2.const_mul Complex.I
    have hexp := (Complex.hasDerivAt_exp _).comp t hlin
    have hdiv := hexp.div_const (Complex.I * (ω : ℂ))
    exact hdiv.congr_deriv (by field_simp [hIω])
  have hcont : Continuous (fun t : ℝ => Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) := by
    apply Complex.continuous_exp.comp
    apply Continuous.mul continuous_const
    exact Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hcont.intervalIntegrable a b)]
  rw [← sub_div, norm_div]
  have hden : ‖Complex.I * (ω : ℂ)‖ = |ω| := by
    simp [Complex.norm_I, Complex.norm_real]
  rw [hden]
  apply div_le_div_of_nonneg_right _ (abs_nonneg ω)
  have hn1 : ‖Complex.exp (Complex.I * ((ω * b : ℝ) : ℂ))‖ = 1 := by
    rw [show Complex.I * ((ω * b : ℝ) : ℂ) = ((ω * b : ℝ) : ℂ) * Complex.I by ring]
    exact Complex.norm_exp_ofReal_mul_I (ω * b)
  have hn2 : ‖Complex.exp (Complex.I * ((ω * a : ℝ) : ℂ))‖ = 1 := by
    rw [show Complex.I * ((ω * a : ℝ) : ℂ) = ((ω * a : ℝ) : ℂ) * Complex.I by ring]
    exact Complex.norm_exp_ofReal_mul_I (ω * a)
  calc ‖Complex.exp (Complex.I * ((ω * b : ℝ) : ℂ)) - Complex.exp (Complex.I * ((ω * a : ℝ) : ℂ))‖
      ≤ ‖Complex.exp (Complex.I * ((ω * b : ℝ) : ℂ))‖ +
        ‖Complex.exp (Complex.I * ((ω * a : ℝ) : ℂ))‖ := norm_sub_le _ _
    _ = 2 := by rw [hn1, hn2]; norm_num

/-- **Unconditional Explicit Continuous Mean-Value Theorem for Finite Dirichlet Polynomials**:
    For any `N ≥ 1`, `a_coeff : ℕ → ℂ`, `σ : ℝ`, and interval `[a, b]` (`a ≤ b`):
    `∫ t in a..b, ‖F(σ + it)‖² ≤ ((b - a) + 4 N (1 + log N)) * ∑ n=1..N ‖aₙ‖² n^(-2σ)`. -/
theorem dirichletPoly_mean_value_on_interval (N : ℕ) (a_coeff : ℕ → ℂ) (σ a b : ℝ)
    (hN : 1 ≤ N) (hab : a ≤ b) :
    ∫ t in a..b, ‖dirichletPoly N a_coeff σ t‖ ^ 2 ≤
      ((b - a) + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
        ∑ n ∈ Finset.Icc 1 N, ‖a_coeff n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by
  let S := Finset.Icc 1 N
  let c := dCoeff a_coeff σ
  have hsq_eq : ∀ t : ℝ,
      ((‖dirichletPoly N a_coeff σ t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ S, ∑ n ∈ S,
          (c m * starRingEnd ℂ (c n)) *
            Complex.exp (Complex.I * (((Real.log n - Real.log m) * t : ℝ) : ℂ)) := by
    intro t
    have hmul : ((‖dirichletPoly N a_coeff σ t‖ ^ 2 : ℝ) : ℂ) =
        dirichletPoly N a_coeff σ t * starRingEnd ℂ (dirichletPoly N a_coeff σ t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul]
    unfold dirichletPoly
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n _
    rw [map_mul, ← Complex.exp_conj]
    have hconj_arg :
        starRingEnd ℂ (-(Complex.I * ((t * Real.log n : ℝ) : ℂ))) =
          Complex.I * ((t * Real.log n : ℝ) : ℂ) := by
      rw [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hconj_arg]
    have hexp_mul :
        Complex.exp (-(Complex.I * ((t * Real.log m : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (((Real.log n - Real.log m) * t : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc (c m * Complex.exp (-(Complex.I * ((t * Real.log m : ℝ) : ℂ)))) *
          (starRingEnd ℂ (c n) * Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ)))
        = (c m * starRingEnd ℂ (c n)) *
            (Complex.exp (-(Complex.I * ((t * Real.log m : ℝ) : ℂ))) *
              Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ))) := by ring
      _ = (c m * starRingEnd ℂ (c n)) *
            Complex.exp (Complex.I * (((Real.log n - Real.log m) * t : ℝ) : ℂ)) := by
          rw [hexp_mul]
  have hint_complex :
      ((∫ t in a..b, ‖dirichletPoly N a_coeff σ t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ S, ∑ n ∈ S,
          (c m * starRingEnd ℂ (c n)) *
            ∫ t in a..b, Complex.exp (Complex.I * (((Real.log n - Real.log m) * t : ℝ) : ℂ)) := by
    have hcast_int :
        ((∫ t in a..b, ‖dirichletPoly N a_coeff σ t‖ ^ 2 : ℝ) : ℂ) =
          ∫ t in a..b, ((‖dirichletPoly N a_coeff σ t‖ ^ 2 : ℝ) : ℂ) := by
      exact (intervalIntegral.integral_ofReal (μ := MeasureTheory.volume) (a := a) (b := b)
        (f := fun t => ‖dirichletPoly N a_coeff σ t‖ ^ 2)).symm
    rw [hcast_int]
    simp_rw [hsq_eq]
    have hterm_c : ∀ m n : ℕ, Continuous (fun t : ℝ =>
        (c m * starRingEnd ℂ (c n)) *
          Complex.exp (Complex.I * (((Real.log n - Real.log m) * t : ℝ) : ℂ))) := by
      intro m n
      apply Continuous.mul continuous_const
      apply Complex.continuous_exp.comp
      apply Continuous.mul continuous_const
      exact Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral_sum_fn S _ a b (fun m _ => continuous_sum_fn S _ (fun n _ => hterm_c m n))]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [intervalIntegral_sum_fn S _ a b (fun n _ => hterm_c m n)]
    refine Finset.sum_congr rfl ?_
    intro n _
    exact intervalIntegral.integral_const_mul _ _
  have hbound_norm :
      ∫ t in a..b, ‖dirichletPoly N a_coeff σ t‖ ^ 2 ≤
        (b - a) * ∑ m ∈ S, ‖c m‖ ^ 2 +
          ∑ m ∈ S, ∑ n ∈ S.erase m,
            ‖c m‖ * ‖c n‖ * (2 / |Real.log ((n : ℝ) / m)|) := by
    have hnn : 0 ≤ ∫ t in a..b, ‖dirichletPoly N a_coeff σ t‖ ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
    calc ∫ t in a..b, ‖dirichletPoly N a_coeff σ t‖ ^ 2
        = ‖((∫ t in a..b, ‖dirichletPoly N a_coeff σ t‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∑ m ∈ S, ∑ n ∈ S,
            (c m * starRingEnd ℂ (c n)) *
              ∫ t in a..b, Complex.exp (Complex.I * (((Real.log n - Real.log m) * t : ℝ) : ℂ))‖ := by
          rw [hint_complex]
      _ ≤ ∑ m ∈ S, ‖∑ n ∈ S,
            (c m * starRingEnd ℂ (c n)) *
              ∫ t in a..b, Complex.exp (Complex.I * (((Real.log n - Real.log m) * t : ℝ) : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ S, ∑ n ∈ S,
            ‖(c m * starRingEnd ℂ (c n)) *
              ∫ t in a..b, Complex.exp (Complex.I * (((Real.log n - Real.log m) * t : ℝ) : ℂ))‖ :=
          Finset.sum_le_sum (fun m _ => norm_sum_le _ _)
      _ = ∑ m ∈ S, ((b - a) * ‖c m‖ ^ 2 +
            ∑ n ∈ S.erase m,
              ‖(c m * starRingEnd ℂ (c n)) *
                ∫ t in a..b, Complex.exp (Complex.I * (((Real.log n - Real.log m) * t : ℝ) : ℂ))‖) := by
          refine Finset.sum_congr rfl ?_
          intro m hm
          rw [← Finset.add_sum_erase S _ hm]
          congr 1
          simp only [sub_self, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
            intervalIntegral.integral_const, norm_mul, norm_smul, norm_one, mul_one,
            RCLike.norm_conj, Real.norm_of_nonneg (sub_nonneg.mpr hab)]
          ring
      _ = (b - a) * ∑ m ∈ S, ‖c m‖ ^ 2 +
            ∑ m ∈ S, ∑ n ∈ S.erase m,
              ‖(c m * starRingEnd ℂ (c n)) *
                ∫ t in a..b, Complex.exp (Complex.I * (((Real.log n - Real.log m) * t : ℝ) : ℂ))‖ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (b - a) * ∑ m ∈ S, ‖c m‖ ^ 2 +
            ∑ m ∈ S, ∑ n ∈ S.erase m,
              ‖c m‖ * ‖c n‖ * (2 / |Real.log ((n : ℝ) / m)|) := by
          gcongr with m hm n hn
          rw [Finset.mem_erase] at hn
          simp only [S, Finset.mem_Icc] at hm hn
          have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          have hlog_eq : Real.log (n : ℝ) - Real.log (m : ℝ) = Real.log ((n : ℝ) / m) :=
            (Real.log_div hn_pos.ne' hm_pos.ne').symm
          have hω_ne : Real.log ((n : ℝ) / m) ≠ 0 := by
            intro hzero
            have habs := abs_log_div_ge hm.1 hm.2 hn.2.1 hn.2.2 hn.1.symm
            rw [hzero, abs_zero] at habs
            have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
            have hnum_pos : (0 : ℝ) < |(n : ℝ) - m| := by
              rw [abs_pos]
              exact sub_ne_zero.mpr (by exact_mod_cast hn.1)
            linarith [div_pos hnum_pos hN_pos]
          rw [norm_mul, norm_mul, RCLike.norm_conj, hlog_eq]
          apply mul_le_mul_of_nonneg_left (norm_integral_exp_I_le hω_ne)
          positivity
  have hoff_diag :
      ∑ m ∈ S, ∑ n ∈ S.erase m, ‖c m‖ * ‖c n‖ * (2 / |Real.log ((n : ℝ) / m)|) ≤
        4 * (N : ℝ) * (1 + Real.log (N : ℝ)) * ∑ m ∈ S, ‖c m‖ ^ 2 := by
    have hamgm :
        ∑ m ∈ S, ∑ n ∈ S.erase m, ‖c m‖ * ‖c n‖ * (2 / |Real.log ((n : ℝ) / m)|) ≤
          ∑ m ∈ S, ∑ n ∈ S.erase m,
            (‖c m‖ ^ 2 + ‖c n‖ ^ 2) / |Real.log ((n : ℝ) / m)| := by
      apply Finset.sum_le_sum
      intro m _
      apply Finset.sum_le_sum
      intro n _
      have h2 : 2 * ‖c m‖ * ‖c n‖ ≤ ‖c m‖ ^ 2 + ‖c n‖ ^ 2 := by nlinarith [sq_nonneg (‖c m‖ - ‖c n‖)]
      have hl : ‖c m‖ * ‖c n‖ * (2 / |Real.log ((n : ℝ) / m)|) =
          (2 * ‖c m‖ * ‖c n‖) / |Real.log ((n : ℝ) / m)| := by ring
      rw [hl]
      exact div_le_div_of_nonneg_right h2 (abs_nonneg _)
    have hsplit_sum :
        ∑ m ∈ S, ∑ n ∈ S.erase m, (‖c m‖ ^ 2 + ‖c n‖ ^ 2) / |Real.log ((n : ℝ) / m)| =
          2 * ∑ m ∈ S, ‖c m‖ ^ 2 * ∑ n ∈ S.erase m, (1 : ℝ) / |Real.log ((n : ℝ) / m)| := by
      have h1 : ∀ m n : ℕ, (‖c m‖ ^ 2 + ‖c n‖ ^ 2) / |Real.log ((n : ℝ) / m)| =
          ‖c m‖ ^ 2 * ((1 : ℝ) / |Real.log ((n : ℝ) / m)|) +
            ‖c n‖ ^ 2 * ((1 : ℝ) / |Real.log ((n : ℝ) / m)|) := by
        intro m n; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hswap :
          ∑ m ∈ S, ∑ n ∈ S.erase m, ‖c n‖ ^ 2 * (1 / |Real.log ((n : ℝ) / m)|) =
            ∑ m ∈ S, ∑ n ∈ S.erase m, ‖c m‖ ^ 2 * (1 / |Real.log ((n : ℝ) / m)|) := by
        have hsum_ite : ∀ (f : ℕ → ℕ → ℝ),
            ∑ m ∈ S, ∑ n ∈ S.erase m, f m n =
              ∑ m ∈ S, ∑ n ∈ S, if n ≠ m then f m n else 0 := by
          intro f
          refine Finset.sum_congr rfl ?_
          intro m _
          rw [← Finset.sum_filter]
          congr 1
          ext n
          simp [Finset.mem_erase, Finset.mem_filter, and_comm]
        rw [hsum_ite, hsum_ite, Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro m hm
        refine Finset.sum_congr rfl ?_
        intro n hn
        simp only [S, Finset.mem_Icc] at hm hn
        by_cases hne : m ≠ n
        · simp only [hne, hne.symm, ne_eq, not_false_eq_true, ↓reduceIte]
          have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          have habs_sym : |Real.log ((m : ℝ) / n)| = |Real.log ((n : ℝ) / m)| := by
            rw [Real.log_div hm_pos.ne' hn_pos.ne', Real.log_div hn_pos.ne' hm_pos.ne',
              abs_sub_comm]
          rw [habs_sym]
        · push Not at hne
          simp [hne]
      rw [hswap]
      simp_rw [← Finset.mul_sum]
      ring
    have hrow : ∀ m ∈ S,
        ∑ n ∈ S.erase m, (1 : ℝ) / |Real.log ((n : ℝ) / m)| ≤
          2 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
      intro m hm
      simp only [S, Finset.mem_Icc] at hm
      calc ∑ n ∈ S.erase m, (1 : ℝ) / |Real.log ((n : ℝ) / m)|
          ≤ ∑ n ∈ S.erase m, (N : ℝ) / |(m : ℝ) - n| := by
            apply Finset.sum_le_sum
            intro n hn
            rw [Finset.mem_erase] at hn
            simp only [S, Finset.mem_Icc] at hn
            have habs := abs_log_div_ge hm.1 hm.2 hn.2.1 hn.2.2 hn.1.symm
            have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
            have hnum_pos : (0 : ℝ) < |(n : ℝ) - m| := by
              rw [abs_pos]
              exact sub_ne_zero.mpr (by exact_mod_cast hn.1)
            have hinv : (1 : ℝ) / |Real.log ((n : ℝ) / m)| ≤ (N : ℝ) / |(n : ℝ) - m| := by
              have hdiv_pos : 0 < |(n : ℝ) - m| / (N : ℝ) := div_pos hnum_pos hN_pos
              simpa [one_div_div] using one_div_le_one_div_of_le hdiv_pos habs
            rwa [abs_sub_comm] at hinv
        _ = (N : ℝ) * ∑ n ∈ S.erase m, (1 : ℝ) / |(m : ℝ) - n| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro n _; ring
        _ ≤ (N : ℝ) * (2 * (1 + Real.log (N : ℝ))) := by
            apply mul_le_mul_of_nonneg_left (harmonic_shifted_sum_le hN hm.1 hm.2)
            positivity
        _ = 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by ring
    calc ∑ m ∈ S, ∑ n ∈ S.erase m, ‖c m‖ * ‖c n‖ * (2 / |Real.log ((n : ℝ) / m)|)
        ≤ ∑ m ∈ S, ∑ n ∈ S.erase m, (‖c m‖ ^ 2 + ‖c n‖ ^ 2) / |Real.log ((n : ℝ) / m)| := hamgm
      _ = 2 * ∑ m ∈ S, ‖c m‖ ^ 2 * ∑ n ∈ S.erase m, (1 : ℝ) / |Real.log ((n : ℝ) / m)| := hsplit_sum
      _ ≤ 2 * ∑ m ∈ S, ‖c m‖ ^ 2 * (2 * (N : ℝ) * (1 + Real.log (N : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum
          intro m hm
          exact mul_le_mul_of_nonneg_left (hrow m hm) (sq_nonneg _)
      _ = 4 * (N : ℝ) * (1 + Real.log (N : ℝ)) * ∑ m ∈ S, ‖c m‖ ^ 2 := by
          rw [← Finset.sum_mul]
          ring
  have hsq_sum : ∑ n ∈ S, ‖c n‖ ^ 2 = ∑ n ∈ S, ‖a_coeff n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) :=
    Finset.sum_congr rfl (fun n _ => sq_norm_dCoeff a_coeff σ n)
  calc ∫ t in a..b, ‖dirichletPoly N a_coeff σ t‖ ^ 2
      ≤ (b - a) * ∑ m ∈ S, ‖c m‖ ^ 2 +
          ∑ m ∈ S, ∑ n ∈ S.erase m, ‖c m‖ * ‖c n‖ * (2 / |Real.log ((n : ℝ) / m)|) := hbound_norm
    _ ≤ (b - a) * ∑ m ∈ S, ‖c m‖ ^ 2 +
          4 * (N : ℝ) * (1 + Real.log (N : ℝ)) * ∑ m ∈ S, ‖c m‖ ^ 2 := by linarith
    _ = ((b - a) + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) * ∑ m ∈ S, ‖c m‖ ^ 2 := by ring
    _ = ((b - a) + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
          ∑ n ∈ S, ‖a_coeff n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by rw [hsq_sum]

/-! ### Section 3: Elementary Sobolev–Gallagher Inequality & Discrete Mean-Value Theorem -/

/-- Exact derivative of a finite Dirichlet polynomial in the vertical variable `t`. -/
lemma dirichletPoly_hasDerivAt (N : ℕ) (a : ℕ → ℂ) (σ t : ℝ) :
    HasDerivAt (dirichletPoly N a σ)
      (dirichletPoly N (fun n => -Complex.I * ((Real.log n : ℝ) : ℂ) * a n) σ t) t := by
  unfold dirichletPoly
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      HasDerivAt (fun u : ℝ =>
        (a n * ((((n : ℝ) ^ (-σ)) : ℝ) : ℂ)) * Complex.exp (-(Complex.I * ((u * Real.log n : ℝ) : ℂ))))
        ((-Complex.I * ((Real.log n : ℝ) : ℂ) * a n * ((((n : ℝ) ^ (-σ)) : ℝ) : ℂ)) *
          Complex.exp (-(Complex.I * ((t * Real.log n : ℝ) : ℂ)))) t := by
    intro n _
    have hlin : HasDerivAt (fun u : ℝ => -(Complex.I * ((u * Real.log n : ℝ) : ℂ)))
        (-(Complex.I * ((Real.log n : ℝ) : ℂ))) t := by
      have h1 : HasDerivAt (fun u : ℝ => u * Real.log n) (Real.log n) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.log n)
      have h2 := (h1.ofReal_comp.const_mul Complex.I).neg
      exact h2
    have hexp := (Complex.hasDerivAt_exp _).comp t hlin
    have hmul := hexp.const_mul (a n * ((((n : ℝ) ^ (-σ)) : ℝ) : ℂ))
    exact hmul.congr_deriv (by ring)
  simpa using HasDerivAt.fun_sum hterm

/-- Elementary 1D Sobolev–Gallagher inequality (zero Cauchy–Schwarz needed):
    For `f : ℝ → ℂ` with continuous derivative `f'`, `t₀ ∈ [a, b]`, and `b - a = 2 * δ > 0`:
    `‖f t₀‖² ≤ (3 / (2 * δ)) * ∫ u in a..b, ‖f u‖² + δ * ∫ u in a..b, ‖f' u‖²`. -/
lemma sobolev_gallagher_elem {f f' : ℝ → ℂ} {a b t₀ δ : ℝ}
    (hδ : 0 < δ) (hba : b - a = 2 * δ) (ht₀ : t₀ ∈ Set.Icc a b)
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t) (hcont' : Continuous f') :
    ‖f t₀‖ ^ 2 ≤
      (3 / (2 * δ)) * (∫ u in a..b, ‖f u‖ ^ 2) + δ * (∫ u in a..b, ‖f' u‖ ^ 2) := by
  have hab : a ≤ b := by linarith
  have hcont : Continuous f :=
    continuous_iff_continuousAt.mpr (fun t => (hderiv t).continuousAt)
  let g : ℝ → ℝ := fun u => ‖f u‖ ^ 2
  have hg_cont : Continuous g := (continuous_norm.comp hcont).pow 2
  have hg'_cont : Continuous (fun u => ‖f' u‖ ^ 2) := (continuous_norm.comp hcont').pow 2
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (2 * ((starRingEnd ℂ (f t) * f' t).re)) t := by
    intro t
    have hf := hderiv t
    have hre : HasDerivAt (fun u => (f u).re) (f' t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
    have him : HasDerivAt (fun u => (f u).im) (f' t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
    have hsq : HasDerivAt (fun u => (f u).re * (f u).re + (f u).im * (f u).im)
        (2 * ((starRingEnd ℂ (f t) * f' t).re)) t := by
      have h1 := (hre.mul hre).add (him.mul him)
      convert h1 using 1
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have heq : g = fun u => (f u).re * (f u).re + (f u).im * (f u).im := by
      funext u
      simp only [g, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rwa [heq]
  have hderiv_le : ∀ t : ℝ,
      |2 * ((starRingEnd ℂ (f t) * f' t).re)| ≤ (1 / δ) * g t + δ * ‖f' t‖ ^ 2 := by
    intro t
    have h1 : |(starRingEnd ℂ (f t) * f' t).re| ≤ ‖f t‖ * ‖f' t‖ := by
      calc |(starRingEnd ℂ (f t) * f' t).re|
          ≤ ‖starRingEnd ℂ (f t) * f' t‖ := Complex.abs_re_le_norm _
        _ = ‖f t‖ * ‖f' t‖ := by rw [norm_mul, RCLike.norm_conj]
    have h2 : 2 * (‖f t‖ * ‖f' t‖) ≤ (1 / δ) * ‖f t‖ ^ 2 + δ * ‖f' t‖ ^ 2 := by
      have hsq : 0 ≤ (‖f t‖ - δ * ‖f' t‖) ^ 2 := sq_nonneg _
      have h3 : 2 * δ * (‖f t‖ * ‖f' t‖) ≤ ‖f t‖ ^ 2 + δ ^ 2 * ‖f' t‖ ^ 2 := by nlinarith
      have h4 := div_le_div_of_nonneg_right h3 hδ.le
      field_simp [hδ.ne'] at h4 ⊢
      linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hpt : ∀ u ∈ Set.Icc a b,
      g t₀ ≤ g u + ∫ v in a..b, ((1 / δ) * g v + δ * ‖f' v‖ ^ 2) := by
    intro u hu
    have hcont_d : Continuous (fun v => 2 * ((starRingEnd ℂ (f v) * f' v).re)) :=
      continuous_const.mul (Complex.continuous_re.comp ((Complex.continuous_conj.comp hcont).mul hcont'))
    have hcont_rhs : Continuous (fun v => (1 / δ) * g v + δ * ‖f' v‖ ^ 2) :=
      (continuous_const.mul hg_cont).add (continuous_const.mul hg'_cont)
    have hftc : g t₀ - g u = ∫ v in u..t₀, 2 * ((starRingEnd ℂ (f v) * f' v).re) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hg_deriv v)
        (hcont_d.intervalIntegrable (μ := MeasureTheory.volume) u t₀)).symm
    have habs_int :
        |∫ v in u..t₀, 2 * ((starRingEnd ℂ (f v) * f' v).re)| ≤
          ∫ v in a..b, ((1 / δ) * g v + δ * ‖f' v‖ ^ 2) := by
      rcases le_total u t₀ with hut | htu
      · calc |∫ v in u..t₀, 2 * ((starRingEnd ℂ (f v) * f' v).re)|
            ≤ ∫ v in u..t₀, |2 * ((starRingEnd ℂ (f v) * f' v).re)| :=
              intervalIntegral.abs_integral_le_integral_abs hut
          _ ≤ ∫ v in u..t₀, ((1 / δ) * g v + δ * ‖f' v‖ ^ 2) :=
              intervalIntegral.integral_mono_on hut
                (hcont_d.abs.intervalIntegrable u t₀)
                (hcont_rhs.intervalIntegrable u t₀)
                (fun v _ => hderiv_le v)
          _ ≤ ∫ v in a..b, ((1 / δ) * g v + δ * ‖f' v‖ ^ 2) := by
              have h1 := intervalIntegral.integral_add_adjacent_intervals
                (hcont_rhs.intervalIntegrable (μ := MeasureTheory.volume) a u)
                (hcont_rhs.intervalIntegrable (μ := MeasureTheory.volume) u t₀)
              have h2 := intervalIntegral.integral_add_adjacent_intervals
                (hcont_rhs.intervalIntegrable (μ := MeasureTheory.volume) a t₀)
                (hcont_rhs.intervalIntegrable (μ := MeasureTheory.volume) t₀ b)
              have hnn1 : 0 ≤ ∫ v in a..u, ((1 / δ) * g v + δ * ‖f' v‖ ^ 2) :=
                intervalIntegral.integral_nonneg hu.1 (fun v _ => by positivity)
              have hnn2 : 0 ≤ ∫ v in t₀..b, ((1 / δ) * g v + δ * ‖f' v‖ ^ 2) :=
                intervalIntegral.integral_nonneg ht₀.2 (fun v _ => by positivity)
              rw [← h2, ← h1]
              linarith
      · rw [intervalIntegral.integral_symm, abs_neg]
        calc |∫ v in t₀..u, 2 * ((starRingEnd ℂ (f v) * f' v).re)|
            ≤ ∫ v in t₀..u, |2 * ((starRingEnd ℂ (f v) * f' v).re)| :=
              intervalIntegral.abs_integral_le_integral_abs htu
          _ ≤ ∫ v in t₀..u, ((1 / δ) * g v + δ * ‖f' v‖ ^ 2) :=
              intervalIntegral.integral_mono_on htu
                (hcont_d.abs.intervalIntegrable t₀ u)
                (hcont_rhs.intervalIntegrable t₀ u)
                (fun v _ => hderiv_le v)
          _ ≤ ∫ v in a..b, ((1 / δ) * g v + δ * ‖f' v‖ ^ 2) := by
              have h1 := intervalIntegral.integral_add_adjacent_intervals
                (hcont_rhs.intervalIntegrable (μ := MeasureTheory.volume) a t₀)
                (hcont_rhs.intervalIntegrable (μ := MeasureTheory.volume) t₀ u)
              have h2 := intervalIntegral.integral_add_adjacent_intervals
                (hcont_rhs.intervalIntegrable (μ := MeasureTheory.volume) a u)
                (hcont_rhs.intervalIntegrable (μ := MeasureTheory.volume) u b)
              have hnn1 : 0 ≤ ∫ v in a..t₀, ((1 / δ) * g v + δ * ‖f' v‖ ^ 2) :=
                intervalIntegral.integral_nonneg ht₀.1 (fun v _ => by positivity)
              have hnn2 : 0 ≤ ∫ v in u..b, ((1 / δ) * g v + δ * ‖f' v‖ ^ 2) :=
                intervalIntegral.integral_nonneg hu.2 (fun v _ => by positivity)
              rw [← h2, ← h1]
              linarith
    have hdiff_le : g t₀ - g u ≤ ∫ v in a..b, ((1 / δ) * g v + δ * ‖f' v‖ ^ 2) := by
      linarith [le_abs_self (∫ v in u..t₀, 2 * ((starRingEnd ℂ (f v) * f' v).re))]
    linarith
  let C := ∫ v in a..b, ((1 / δ) * g v + δ * ‖f' v‖ ^ 2)
  have hint_avg : (b - a) * g t₀ ≤ (∫ u in a..b, g u) + (b - a) * C := by
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
      (intervalIntegrable_const (μ := MeasureTheory.volume) (c := g t₀))
      ((hg_cont.add continuous_const).intervalIntegrable (μ := MeasureTheory.volume) a b)
      (fun u hu => hpt u hu)
    change (∫ _ in a..b, g t₀) ≤ ∫ u in a..b, (g u + C) at hmono
    rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_add (μ := MeasureTheory.volume)
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) a b)
        (intervalIntegrable_const (μ := MeasureTheory.volume) (c := C)),
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono
  have hC_eq : C = (1 / δ) * (∫ v in a..b, g v) + δ * (∫ v in a..b, ‖f' v‖ ^ 2) := by
    simp only [C]
    have h_add := intervalIntegral.integral_add (μ := MeasureTheory.volume)
      (a := a) (b := b)
      (f := fun v => (1 / δ) * g v)
      (g := fun v => δ * ‖f' v‖ ^ 2)
      ((continuous_const.mul hg_cont).intervalIntegrable a b)
      ((continuous_const.mul hg'_cont).intervalIntegrable a b)
    rw [h_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hba] at hint_avg
  rw [hC_eq] at hint_avg
  have hdiv := div_le_div_of_nonneg_right hint_avg (by positivity : (0 : ℝ) ≤ 2 * δ)
  have hlhs : 2 * δ * g t₀ / (2 * δ) = g t₀ := by field_simp [hδ.ne']
  have hrhs :
      ((∫ u in a..b, g u) + 2 * δ * ((1 / δ) * (∫ v in a..b, g v) + δ * (∫ v in a..b, ‖f' v‖ ^ 2))) / (2 * δ) =
        (3 / (2 * δ)) * (∫ u in a..b, g u) + δ * (∫ u in a..b, ‖f' u‖ ^ 2) := by
    field_simp [hδ.ne']
    ring
  rw [hlhs, hrhs] at hdiv
  exact hdiv

/-- Helper: summing integrals over `2δ`-separated sorted windows inside `[A, B]`. -/
private lemma list_integral_separated_le {g : ℝ → ℝ} {A B δ : ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t) (_hδ : 0 < δ) :
    ∀ (l : List ℝ), l.Pairwise (fun x y => x + 2 * δ ≤ y) →
      (∀ t ∈ l, A ≤ t - δ ∧ t + δ ≤ B) →
      A ≤ B →
      (l.map (fun t => ∫ u in (t - δ)..(t + δ), g u)).sum ≤ ∫ u in A..B, g u := by
  intro l hpair hmem hAB
  induction l generalizing A with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact intervalIntegral.integral_nonneg hAB (fun t _ => hg_nn t)
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := hmem x (by simp)
    have hpair_cons := List.pairwise_cons.mp hpair
    have hnext_AB : x + δ ≤ B := hx.2
    have hxs_le := ih hpair_cons.2 (fun t ht => by
      have hsep := hpair_cons.1 t ht
      have htm := hmem t (by simp [ht])
      exact ⟨by linarith, htm.2⟩) hnext_AB
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) A (x - δ))
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (x - δ) (x + δ))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) A (x + δ))
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (x + δ) B)
    have hnn_left : 0 ≤ ∫ u in A..(x - δ), g u :=
      intervalIntegral.integral_nonneg hx.1 (fun t _ => hg_nn t)
    linarith

/-- **Explicit Discrete Mean-Value Theorem (General `δ > 0`)**:
    For any `2δ`-separated finite set `S ⊆ [0, T]` (`N ≥ 1`, `T ≥ 0`, `δ > 0`):
    `∑ t ∈ S, ‖F(σ + it)‖² ≤ (3/(2δ) + δ (log N)²) * (T + 2δ + 4 N (1 + log N)) * ∑ n=1..N ‖aₙ‖² n^(-2σ)`. -/
theorem sum_dirichletPoly_separated_le (N : ℕ) (a_coeff : ℕ → ℂ) (σ T δ : ℝ)
    (S : Finset ℝ) (hN : 1 ≤ N) (hT : 0 ≤ T) (hδ : 0 < δ)
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * δ ≤ |x - y|) :
    ∑ t ∈ S, ‖dirichletPoly N a_coeff σ t‖ ^ 2 ≤
      (3 / (2 * δ) + δ * (Real.log (N : ℝ)) ^ 2) *
        (T + 2 * δ + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
          ∑ n ∈ Finset.Icc 1 N, ‖a_coeff n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by
  let a' : ℕ → ℂ := fun n => -Complex.I * ((Real.log n : ℝ) : ℂ) * a_coeff n
  let F := dirichletPoly N a_coeff σ
  let F' := dirichletPoly N a' σ
  have hF_cont : Continuous F := dirichletPoly_continuous N a_coeff σ
  have hF'_cont : Continuous F' := dirichletPoly_continuous N a' σ
  have hpt : ∀ t ∈ S,
      ‖F t‖ ^ 2 ≤
        (3 / (2 * δ)) * (∫ u in (t - δ)..(t + δ), ‖F u‖ ^ 2) +
          δ * (∫ u in (t - δ)..(t + δ), ‖F' u‖ ^ 2) := by
    intro t _
    exact sobolev_gallagher_elem hδ (by ring) ⟨by linarith, by linarith⟩
      (dirichletPoly_hasDerivAt N a_coeff σ) hF'_cont
  let l := S.sort (· ≤ ·)
  have hnodup : l.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hsorted : l.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hlt_sorted : l.Pairwise (· < ·) := by
    have aux : ∀ {m : List ℝ}, m.Pairwise (· ≤ ·) → m.Nodup → m.Pairwise (· < ·) := by
      intro m
      induction m with
      | nil => intros; exact List.Pairwise.nil
      | cons a as ih =>
        intro hle hnd
        rw [List.pairwise_cons] at hle ⊢
        rw [List.nodup_cons] at hnd
        exact ⟨fun y hy => lt_of_le_of_ne (hle.1 y hy) (fun heq => hnd.1 (heq ▸ hy)),
          ih hle.2 hnd.2⟩
    exact aux hsorted hnodup
  have hpair : l.Pairwise (fun x y => x + 2 * δ ≤ y) := by
    refine List.Pairwise.imp_of_mem ?_ hlt_sorted
    intro x y hx hy hlt
    have hxS : x ∈ S := (Finset.mem_sort _).mp hx
    have hyS : y ∈ S := (Finset.mem_sort _).mp hy
    have h := hsep x hxS y hyS (ne_of_lt hlt)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt.le)] at h
    linarith
  have hl_mem : ∀ t ∈ l, -δ ≤ t - δ ∧ t + δ ≤ T + δ := by
    intro t ht
    have htS : t ∈ S := (Finset.mem_sort _).mp ht
    have h := hsub t htS
    exact ⟨by linarith, by linarith⟩
  have hsum_F : ∑ t ∈ S, (∫ u in (t - δ)..(t + δ), ‖F u‖ ^ 2) ≤
      ∫ u in (-δ)..(T + δ), ‖F u‖ ^ 2 := by
    have heq : ∑ t ∈ S, (∫ u in (t - δ)..(t + δ), ‖F u‖ ^ 2) =
        (l.map (fun t => ∫ u in (t - δ)..(t + δ), ‖F u‖ ^ 2)).sum := by
      have : (l.toFinset) = S := by ext x; simp [l]
      rw [← this, List.sum_toFinset _ hnodup]
    rw [heq]
    exact list_integral_separated_le ((continuous_norm.comp hF_cont).pow 2)
      (fun t => sq_nonneg _) hδ l hpair hl_mem (by linarith)
  have hsum_F' : ∑ t ∈ S, (∫ u in (t - δ)..(t + δ), ‖F' u‖ ^ 2) ≤
      ∫ u in (-δ)..(T + δ), ‖F' u‖ ^ 2 := by
    have heq : ∑ t ∈ S, (∫ u in (t - δ)..(t + δ), ‖F' u‖ ^ 2) =
        (l.map (fun t => ∫ u in (t - δ)..(t + δ), ‖F' u‖ ^ 2)).sum := by
      have : (l.toFinset) = S := by ext x; simp [l]
      rw [← this, List.sum_toFinset _ hnodup]
    rw [heq]
    exact list_integral_separated_le ((continuous_norm.comp hF'_cont).pow 2)
      (fun t => sq_nonneg _) hδ l hpair hl_mem (by linarith)
  have hmvt_F := dirichletPoly_mean_value_on_interval N a_coeff σ (-δ) (T + δ) hN (by linarith)
  have hmvt_F' := dirichletPoly_mean_value_on_interval N a' σ (-δ) (T + δ) hN (by linarith)
  have hlen : (T + δ) - (-δ) = T + 2 * δ := by ring
  rw [hlen] at hmvt_F hmvt_F'
  have henergy_F' :
      ∑ n ∈ Finset.Icc 1 N, ‖a' n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) ≤
        (Real.log (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a_coeff n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn.1)
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hn.2)
    have hnorm : ‖a' n‖ = Real.log (n : ℝ) * ‖a_coeff n‖ := by
      simp only [a', norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hlog_nn]
    rw [hnorm, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlog_nn hlog_le 2)
      (mul_nonneg (sq_nonneg ‖a_coeff n‖) (Real.rpow_nonneg (Nat.cast_nonneg n) (-2 * σ)))
  have hM_nn : 0 ≤ T + 2 * δ + 4 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    positivity
  calc ∑ t ∈ S, ‖F t‖ ^ 2
      ≤ ∑ t ∈ S, ((3 / (2 * δ)) * (∫ u in (t - δ)..(t + δ), ‖F u‖ ^ 2) +
          δ * (∫ u in (t - δ)..(t + δ), ‖F' u‖ ^ 2)) := Finset.sum_le_sum hpt
    _ = (3 / (2 * δ)) * (∑ t ∈ S, ∫ u in (t - δ)..(t + δ), ‖F u‖ ^ 2) +
          δ * (∑ t ∈ S, ∫ u in (t - δ)..(t + δ), ‖F' u‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (3 / (2 * δ)) * (∫ u in (-δ)..(T + δ), ‖F u‖ ^ 2) +
          δ * (∫ u in (-δ)..(T + δ), ‖F' u‖ ^ 2) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hsum_F (by positivity)
        · exact mul_le_mul_of_nonneg_left hsum_F' hδ.le
    _ ≤ (3 / (2 * δ)) * ((T + 2 * δ + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
          ∑ n ∈ Finset.Icc 1 N, ‖a_coeff n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) +
          δ * ((T + 2 * δ + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
          ((Real.log (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a_coeff n‖ ^ 2 * (n : ℝ) ^ (-2 * σ))) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hmvt_F (by positivity)
        · exact mul_le_mul_of_nonneg_left
            (le_trans hmvt_F' (mul_le_mul_of_nonneg_left henergy_F' hM_nn)) hδ.le
    _ = (3 / (2 * δ) + δ * (Real.log (N : ℝ)) ^ 2) *
          (T + 2 * δ + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            ∑ n ∈ Finset.Icc 1 N, ‖a_coeff n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by ring

/-- **Optimized Discrete Mean-Value Theorem** (`δ = 1 / log N`, `N ≥ 3`):
    For any `2 / log N`-separated finite set `S ⊆ [0, T]`:
    `∑ t ∈ S, ‖F(σ + it)‖² ≤ (5 / 2) * log N * (T + 2 + 4 N (1 + log N)) * ∑ n=1..N ‖aₙ‖² n^(-2σ)`. -/
theorem sum_dirichletPoly_separated_opt (N : ℕ) (a_coeff : ℕ → ℂ) (σ T : ℝ)
    (S : Finset ℝ) (hN : 3 ≤ N) (hT : 0 ≤ T)
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|) :
    ∑ t ∈ S, ‖dirichletPoly N a_coeff σ t‖ ^ 2 ≤
      (5 / 2) * Real.log (N : ℝ) *
        (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
          ∑ n ∈ Finset.Icc 1 N, ‖a_coeff n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by
  have hlog_gt1 : 1 < Real.log (N : ℝ) := by
    have he_lt_3 : Real.exp 1 < (N : ℝ) := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h2 : (3 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (N : ℝ) := Real.log_lt_log (Real.exp_pos 1) he_lt_3
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  let δ := 1 / Real.log (N : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have h2δ : 2 * δ = 2 / Real.log (N : ℝ) := by simp only [δ]; ring
  have hsep' : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * δ ≤ |x - y| := by
    rwa [h2δ]
  have hmain := sum_dirichletPoly_separated_le N a_coeff σ T δ S (by omega) hT hδ_pos hsub hsep'
  have hcoef : 3 / (2 * δ) + δ * (Real.log (N : ℝ)) ^ 2 = (5 / 2) * Real.log (N : ℝ) := by
    simp only [δ]
    field_simp [hlog_pos.ne']
    ring
  have hδ_le1 : 2 * δ ≤ 2 := by
    rw [h2δ]
    rw [div_le_iff₀ hlog_pos]
    linarith
  have henergy_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a_coeff n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) :=
    Finset.sum_nonneg (fun n _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  rw [hcoef] at hmain
  calc ∑ t ∈ S, ‖dirichletPoly N a_coeff σ t‖ ^ 2
      ≤ (5 / 2) * Real.log (N : ℝ) *
          (T + 2 * δ + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            ∑ n ∈ Finset.Icc 1 N, ‖a_coeff n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := hmain
    _ ≤ (5 / 2) * Real.log (N : ℝ) *
          (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            ∑ n ∈ Finset.Icc 1 N, ‖a_coeff n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by
        apply mul_le_mul_of_nonneg_right _ henergy_nn
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith

/-! ### Section 4: Explicit Zero-Density Strip Count `N(σ, T)` & Transfer Theorems -/

/-- Critical-strip zero count `N(σ, T)` over a finite zero set `Z ⊆ ℂ`:
    number of `ρ ∈ Z` satisfying `σ ≤ Re(ρ) ≤ 1` and `0 < Im(ρ) ≤ T`. -/
def zeroCountStrip (Z : Finset ℂ) (σ T : ℝ) : ℕ :=
  (Z.filter (fun ρ => σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T)).card

/-- `N(σ, T)` is antitone in `σ`. -/
lemma zeroCountStrip_anti_sigma (Z : Finset ℂ) {σ₁ σ₂ T : ℝ} (hσ : σ₁ ≤ σ₂) :
    zeroCountStrip Z σ₂ T ≤ zeroCountStrip Z σ₁ T := by
  apply Finset.card_le_card
  intro ρ hρ
  simp only [Finset.mem_filter] at hρ ⊢
  exact ⟨hρ.1, le_trans hσ hρ.2.1, hρ.2.2.1, hρ.2.2.2.1, hρ.2.2.2.2⟩

/-- `N(σ, T)` is monotone in `T`. -/
lemma zeroCountStrip_mono_T (Z : Finset ℂ) {σ T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    zeroCountStrip Z σ T₁ ≤ zeroCountStrip Z σ T₂ := by
  apply Finset.card_le_card
  intro ρ hρ
  simp only [Finset.mem_filter] at hρ ⊢
  exact ⟨hρ.1, hρ.2.1, hρ.2.2.1, hρ.2.2.2.1, le_trans hρ.2.2.2.2 hT⟩

/-- Exact mollifier zero-detection identity:
    whenever `f ρ = 0`, the mollified remainder `R(ρ) = f(ρ) * g(ρ) - 1` has `‖R(ρ)‖ = 1`. -/
lemma norm_mollifier_remainder_at_zero {f g : ℂ → ℂ} {ρ : ℂ} (hzero : f ρ = 0) :
    ‖f ρ * g ρ - 1‖ = 1 := by
  simp [hzero]

/-- **Explicit Zero-Density Layer Bound**:
    If `S ⊆ [0, T]` is a `2 / log N`-separated layer of ordinates (`N ≥ 3`) on which a
    Dirichlet-polynomial zero detector satisfies `η ≤ ‖F(σ + it)‖` (`η > 0`), then:
    `|S| ≤ (5 / (2 η²)) * log N * (T + 2 + 4 N (1 + log N)) * ∑ n=1..N ‖aₙ‖² n^(-2σ)`. -/
theorem zero_density_layer_bound (N : ℕ) (a_coeff : ℕ → ℂ) (σ T η : ℝ)
    (S : Finset ℝ) (hN : 3 ≤ N) (hT : 0 ≤ T) (hη : 0 < η)
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|)
    (hdet : ∀ t ∈ S, η ≤ ‖dirichletPoly N a_coeff σ t‖) :
    (S.card : ℝ) ≤
      (5 / (2 * η ^ 2)) * Real.log (N : ℝ) *
        (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
          ∑ n ∈ Finset.Icc 1 N, ‖a_coeff n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by
  have hlower : (S.card : ℝ) * η ^ 2 ≤ ∑ t ∈ S, ‖dirichletPoly N a_coeff σ t‖ ^ 2 := by
    calc (S.card : ℝ) * η ^ 2
        = ∑ _t ∈ S, η ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ S, ‖dirichletPoly N a_coeff σ t‖ ^ 2 :=
          Finset.sum_le_sum (fun t ht => pow_le_pow_left₀ hη.le (hdet t ht) 2)
  have hupper := sum_dirichletPoly_separated_opt N a_coeff σ T S hN hT hsub hsep
  have hcomb := le_trans hlower hupper
  have hη2_pos : 0 < η ^ 2 := sq_pos_of_pos hη
  have hdiv := div_le_div_of_nonneg_right hcomb hη2_pos.le
  calc (S.card : ℝ)
      = (S.card : ℝ) * η ^ 2 / η ^ 2 := by field_simp [hη2_pos.ne']
    _ ≤ ((5 / 2) * Real.log (N : ℝ) *
          (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            ∑ n ∈ Finset.Icc 1 N, ‖a_coeff n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) / η ^ 2 := hdiv
    _ = (5 / (2 * η ^ 2)) * Real.log (N : ℝ) *
          (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            ∑ n ∈ Finset.Icc 1 N, ‖a_coeff n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by ring

/-- **Explicit Mollified Tail-Saving Zero-Density Bound (`σ > 1/2`, `1 ≤ X ≤ N`)**:
    For a mollified remainder `R_X(s) = ∑_{n=X+1}^N aₙ n^(-s)` with `aₙ = 0` for `n ≤ X`
    and `‖aₙ‖ ≤ M` for `n ∈ (X, N]`, every `2 / log N`-separated detected layer satisfies:
    `|S| ≤ (5 M² / (2 η²)) * log N * (T + 2 + 4 N (1 + log N)) * (X^(1 - 2σ) / (2σ - 1))`. -/
theorem zero_density_mollified_tail_bound {X N : ℕ} (a_coeff : ℕ → ℂ) {σ T η M : ℝ}
    (S : Finset ℝ) (hX : 1 ≤ X) (hXN : X ≤ N) (hN : 3 ≤ N) (hσ : (1 : ℝ) / 2 < σ)
    (hT : 0 ≤ T) (hη : 0 < η) (_hM : 0 ≤ M)
    (hvanish : ∀ n, n ≤ X → a_coeff n = 0)
    (hcoeff : ∀ n ∈ Finset.Icc (X + 1) N, ‖a_coeff n‖ ≤ M)
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|)
    (hdet : ∀ t ∈ S, η ≤ ‖dirichletPoly N a_coeff σ t‖) :
    (S.card : ℝ) ≤
      (5 * M ^ 2 / (2 * η ^ 2)) * Real.log (N : ℝ) *
        (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
          ((X : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) := by
  have henergy :
      ∑ n ∈ Finset.Icc 1 N, ‖a_coeff n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) ≤
        M ^ 2 * ((X : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) := by
    have hsplit : Finset.Icc 1 N = Finset.Icc 1 X ∪ Finset.Icc (X + 1) N := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 X) (Finset.Icc (X + 1) N) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ n ∈ Finset.Icc 1 X, ‖a_coeff n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      simp only [Finset.mem_Icc] at hn
      simp [hvanish n hn.2]
    rw [hzero, zero_add]
    calc ∑ n ∈ Finset.Icc (X + 1) N, ‖a_coeff n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)
        ≤ ∑ n ∈ Finset.Icc (X + 1) N, M ^ 2 * (n : ℝ) ^ (-2 * σ) := by
          apply Finset.sum_le_sum
          intro n hn
          apply mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hcoeff n hn) 2)
            (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = M ^ 2 * ∑ n ∈ Finset.Icc (X + 1) N, (n : ℝ) ^ (-2 * σ) := (Finset.mul_sum _ _ _).symm
      _ ≤ M ^ 2 * ((X : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_two_sigma_tail_le hX hXN hσ) (sq_nonneg M)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hlayer := zero_density_layer_bound N a_coeff σ T η S hN hT hη hsub hsep hdet
  calc (S.card : ℝ)
      ≤ (5 / (2 * η ^ 2)) * Real.log (N : ℝ) *
          (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            ∑ n ∈ Finset.Icc 1 N, ‖a_coeff n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := hlayer
    _ ≤ (5 / (2 * η ^ 2)) * Real.log (N : ℝ) *
          (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            (M ^ 2 * ((X : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1))) :=
        mul_le_mul_of_nonneg_left henergy (by positivity)
    _ = (5 * M ^ 2 / (2 * η ^ 2)) * Real.log (N : ℝ) *
          (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            ((X : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) := by ring

/-- **Master Theorem (`v0.173.0`): Explicit Zero-Density Estimate Transfer Engine `N(σ, T)`**.
    Bundles:
    1. Strip monotonicity of `zeroCountStrip Z σ T` in `σ` and `T`.
    2. Exact mollifier detection `‖f(ρ) g(ρ) - 1‖ = 1` at every zero of `f`.
    3. Uniform `σ ≥ 1/2` discrete mean-value bound (with `1 + log N` energy ceiling).
    4. Explicit `σ > 1/2` mollified tail-saving bound `X^(1 - 2σ) / (2σ - 1)` for `1 ≤ X ≤ N`. -/
theorem zero_density_master_v0173 :
    (∀ (Z : Finset ℂ) {σ₁ σ₂ T : ℝ}, σ₁ ≤ σ₂ →
      zeroCountStrip Z σ₂ T ≤ zeroCountStrip Z σ₁ T) ∧
    (∀ (Z : Finset ℂ) {σ T₁ T₂ : ℝ}, T₁ ≤ T₂ →
      zeroCountStrip Z σ T₁ ≤ zeroCountStrip Z σ T₂) ∧
    (∀ {f g : ℂ → ℂ} {ρ : ℂ}, f ρ = 0 → ‖f ρ * g ρ - 1‖ = 1) ∧
    (∀ {N : ℕ} (a_coeff : ℕ → ℂ) {σ T η M : ℝ} (S : Finset ℝ),
      3 ≤ N → (1 : ℝ) / 2 ≤ σ → 0 ≤ T → 0 < η → 0 ≤ M →
      (∀ n ∈ Finset.Icc 1 N, ‖a_coeff n‖ ≤ M) →
      (∀ t ∈ S, 0 ≤ t ∧ t ≤ T) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|) →
      (∀ t ∈ S, η ≤ ‖dirichletPoly N a_coeff σ t‖) →
      (S.card : ℝ) ≤
        (5 * M ^ 2 / (2 * η ^ 2)) * Real.log (N : ℝ) *
          (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            (1 + Real.log (N : ℝ))) ∧
    (∀ {X N : ℕ} (a_coeff : ℕ → ℂ) {σ T η M : ℝ} (S : Finset ℝ),
      1 ≤ X → X ≤ N → 3 ≤ N → (1 : ℝ) / 2 < σ → 0 ≤ T → 0 < η → 0 ≤ M →
      (∀ n, n ≤ X → a_coeff n = 0) →
      (∀ n ∈ Finset.Icc (X + 1) N, ‖a_coeff n‖ ≤ M) →
      (∀ t ∈ S, 0 ≤ t ∧ t ≤ T) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|) →
      (∀ t ∈ S, η ≤ ‖dirichletPoly N a_coeff σ t‖) →
      (S.card : ℝ) ≤
        (5 * M ^ 2 / (2 * η ^ 2)) * Real.log (N : ℝ) *
          (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            ((X : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1))) := by
  refine ⟨fun Z _ _ _ h => zeroCountStrip_anti_sigma Z h,
    fun Z _ _ _ h => zeroCountStrip_mono_T Z h,
    fun h => norm_mollifier_remainder_at_zero h, ?_, ?_⟩
  · intro N a_coeff σ T η M S hN hσ hT hη hM hcoeff hsub hsep hdet
    have henergy :
        ∑ n ∈ Finset.Icc 1 N, ‖a_coeff n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) ≤
          M ^ 2 * (1 + Real.log (N : ℝ)) := by
      calc ∑ n ∈ Finset.Icc 1 N, ‖a_coeff n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)
          ≤ ∑ n ∈ Finset.Icc 1 N, M ^ 2 * (n : ℝ) ^ (-2 * σ) :=
            Finset.sum_le_sum (fun n hn =>
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg _) (hcoeff n hn) 2)
                (Real.rpow_nonneg (Nat.cast_nonneg n) _))
        _ = M ^ 2 * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 * σ) := (Finset.mul_sum _ _ _).symm
        _ ≤ M ^ 2 * (1 + Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_rpow_neg_two_sigma_le_log (by omega) hσ) (sq_nonneg M)
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hlayer := zero_density_layer_bound N a_coeff σ T η S hN hT hη hsub hsep hdet
    calc (S.card : ℝ)
        ≤ (5 / (2 * η ^ 2)) * Real.log (N : ℝ) *
            (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
              ∑ n ∈ Finset.Icc 1 N, ‖a_coeff n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := hlayer
      _ ≤ (5 / (2 * η ^ 2)) * Real.log (N : ℝ) *
            (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
              (M ^ 2 * (1 + Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left henergy (by positivity)
      _ = (5 * M ^ 2 / (2 * η ^ 2)) * Real.log (N : ℝ) *
            (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
              (1 + Real.log (N : ℝ)) := by ring
  · intro X N a_coeff σ T η M S hX hXN hN hσ hT hη hM hvanish hcoeff hsub hsep hdet
    exact zero_density_mollified_tail_bound a_coeff S hX hXN hN hσ hT hη hM
      hvanish hcoeff hsub hsep hdet

end ZeroDensityEstimate
end CompleteRiemannVerification


namespace CompleteRiemannVerification
namespace ZeroDensityMollifierBridge

/-! ### Part 1: Verified `Step26`–`Step27` Möbius Mollifier & Divisor Lemmas -/

/-- Truncated Möbius Dirichlet-polynomial mollifier `M_X(s) = ∑_{n=1}^X μ(n) · n^(-s)`. -/
noncomputable def mobiusMollifier (X : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s)

/-- Mollified zeta remainder `f_X(s) = ζ(s) · M_X(s) - 1`. -/
noncomputable def mollifiedZetaRemainder (X : ℕ) (s : ℂ) : ℂ :=
  riemannZeta s * mobiusMollifier X s - 1

/-- Convolution coefficient `a_X(n) = ∑_{d ∣ n, d ≤ X} μ(d)` of `ζ(s) · M_X(s)`. -/
noncomputable def mollifierConvCoeff (X n : ℕ) : ℤ :=
  ∑ d ∈ (Nat.divisors n).filter (fun d => d ≤ X), ArithmeticFunction.moebius d

private lemma abs_moebius_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · have hzero : ArithmeticFunction.moebius n = 0 := by
      by_contra hne
      exact hsq (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hne)
    rw [hzero]
    simp

private lemma norm_moebius_le_one (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  have h1 : ‖(ArithmeticFunction.moebius n : ℂ)‖ = |(ArithmeticFunction.moebius n : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  rw [h1]
  exact abs_moebius_le_one n

private lemma differentiable_mobiusMollifier (X : ℕ) :
    Differentiable ℂ (mobiusMollifier X) := by
  intro s
  unfold mobiusMollifier
  have hsum : ∀ F : Finset ℕ, (∀ n ∈ F, 1 ≤ n) →
      DifferentiableAt ℂ (fun z : ℂ => ∑ n ∈ F, (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-z)) s := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert a F ha ih =>
      intro hF
      have ha1 : 1 ≤ a := hF a (Finset.mem_insert_self a F)
      have ha_ne : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hterm : DifferentiableAt ℂ
          (fun z : ℂ => (ArithmeticFunction.moebius a : ℂ) * (a : ℂ) ^ (-z)) s :=
        (differentiableAt_const _).mul
          ((differentiableAt_id.neg).const_cpow (Or.inl ha_ne))
      have hrest := ih (fun n hn => hF n (Finset.mem_insert_of_mem hn))
      have heq : (fun z : ℂ => ∑ n ∈ insert a F, (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-z)) =
          fun z : ℂ => (ArithmeticFunction.moebius a : ℂ) * (a : ℂ) ^ (-z) +
            ∑ n ∈ F, (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-z) := by
        ext z; exact Finset.sum_insert ha
      rw [heq]
      exact hterm.add hrest
  exact hsum (Finset.Icc 1 X) (fun n hn => (Finset.mem_Icc.mp hn).1)

/-- **THEOREM 26.1 (`mollifiedZetaRemainder_at_zero_and_holomorphic` — UNCONDITIONAL)**:
    For every truncation length `X : ℕ`:
    1. Zero detection: `ζ(ρ) = 0 → f_X(ρ) = -1 ∧ ‖f_X(ρ)‖ = 1`;
    2. Holomorphicity: `f_X` is complex-differentiable on `ℂ \ {1}`;
    3. Right half-plane bound: `0 ≤ Re(s) → ‖M_X(s)‖ ≤ X`. -/
theorem mollifiedZetaRemainder_at_zero_and_holomorphic (X : ℕ) :
    (∀ ρ : ℂ, riemannZeta ρ = 0 →
      mollifiedZetaRemainder X ρ = -1 ∧ ‖mollifiedZetaRemainder X ρ‖ = 1) ∧
    DifferentiableOn ℂ (mollifiedZetaRemainder X) {s : ℂ | s ≠ 1} ∧
    (∀ s : ℂ, 0 ≤ s.re → ‖mobiusMollifier X s‖ ≤ (X : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ρ hρ
    simp [mollifiedZetaRemainder, hρ]
  · intro s hs
    have h1 : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs
    have h2 : DifferentiableAt ℂ (mobiusMollifier X) s := differentiable_mobiusMollifier X s
    exact ((h1.mul h2).sub (differentiableAt_const (1 : ℂ))).differentiableWithinAt
  · intro s hs
    unfold mobiusMollifier
    calc ‖∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Icc 1 X, ‖(ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 X, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega : 0 < n)]
          have hpow : (n : ℝ) ^ (-s).re ≤ 1 := by
            rw [Complex.neg_re]
            exact Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith)
          calc ‖(ArithmeticFunction.moebius n : ℂ)‖ * (n : ℝ) ^ (-s).re
              ≤ 1 * 1 := mul_le_mul (norm_moebius_le_one n) hpow (Real.rpow_nonneg hn_pos.le _) zero_le_one
            _ = 1 := one_mul 1
      _ = ((Finset.Icc 1 X).card : ℝ) := by simp
      _ = (X : ℝ) := by simp [Nat.card_Icc]

/-- **THEOREM 26.2 (`mollifier_dirichlet_cancellation_coeffs` — UNCONDITIONAL)**:
    Exact Möbius convolution cancellation for `a_X(n) = ∑_{d ∣ n, d ≤ X} μ(d)`:
    1. `1 ≤ X → a_X(1) = 1`;
    2. `2 ≤ n → n ≤ X → a_X(n) = 0` (complete cancellation of all `2 ≤ n ≤ X`!);
    3. `∀ n, |a_X(n)| ≤ d(n)` (uniform divisor-function bound). -/
theorem mollifier_dirichlet_cancellation_coeffs (X : ℕ) :
    (1 ≤ X → mollifierConvCoeff X 1 = 1) ∧
    (∀ n : ℕ, 2 ≤ n → n ≤ X → mollifierConvCoeff X n = 0) ∧
    (∀ n : ℕ, |(mollifierConvCoeff X n : ℝ)| ≤ (n.divisors.card : ℝ)) := by
  have hfull : ∀ n : ℕ, 1 ≤ n → n ≤ X →
      mollifierConvCoeff X n = (1 : ArithmeticFunction ℤ) n := by
    intro n hn1 hnX
    unfold mollifierConvCoeff
    have hfilt : (Nat.divisors n).filter (fun d => d ≤ X) = Nat.divisors n := by
      rw [Finset.filter_eq_self]
      intro d hd
      exact le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)) hnX
    rw [hfilt, ← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
  refine ⟨?_, ?_, ?_⟩
  · intro hX
    rw [hfull 1 le_rfl hX, ArithmeticFunction.one_apply]
    simp
  · intro n hn2 hnX
    rw [hfull n (by omega) hnX, ArithmeticFunction.one_apply]
    simp [show n ≠ 1 by omega]
  · intro n
    unfold mollifierConvCoeff
    push_cast
    calc |∑ d ∈ (Nat.divisors n).filter (fun d => d ≤ X), (ArithmeticFunction.moebius d : ℝ)|
        ≤ ∑ d ∈ (Nat.divisors n).filter (fun d => d ≤ X), |(ArithmeticFunction.moebius d : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ (Nat.divisors n).filter (fun d => d ≤ X), (1 : ℝ) :=
          Finset.sum_le_sum fun d _ => abs_moebius_le_one d
      _ = (((Nat.divisors n).filter (fun d => d ≤ X)).card : ℝ) := by simp
      _ ≤ (n.divisors.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _


/-- **THEOREM 27.4 (`divisor_card_le_two_sqrt` — UNCONDITIONAL)**:
    Elementary divisor-pairing bound: for every `n ≥ 1`, `d(n) ≤ 2 √n`. -/
theorem divisor_card_le_two_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (n.divisors.card : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  set k : ℕ := Nat.sqrt n
  have hk_le : (k : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg k) (Nat.cast_nonneg n)]
    have h1 : k * k ≤ n := Nat.sqrt_le n
    exact_mod_cast (by simpa [sq] using h1)
  set S_lo := n.divisors.filter (fun d => d ≤ k)
  set S_hi := n.divisors.filter (fun d => ¬ (d ≤ k))
  have hcard_split : n.divisors.card = S_lo.card + S_hi.card :=
    (Finset.card_filter_add_card_filter_not (fun d => d ≤ k)).symm
  have hlo_le : S_lo.card ≤ k := by
    have hsub : S_lo ⊆ Finset.Icc 1 k := by
      intro d hd
      have h1 : d ∈ n.divisors := (Finset.mem_filter.mp hd).1
      have h2 : d ≤ k := (Finset.mem_filter.mp hd).2
      have hpos : 0 < d := Nat.pos_of_mem_divisors h1
      exact Finset.mem_Icc.mpr ⟨hpos, h2⟩
    calc S_lo.card ≤ (Finset.Icc 1 k).card := Finset.card_le_card hsub
      _ = k := by simp [Nat.card_Icc]
  have hhi_le : S_hi.card ≤ k := by
    have hinj : Set.InjOn (fun d : ℕ => n / d) S_hi := by
      intro a ha b hb hab
      dsimp only at hab
      have ha_div : a ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1
      have hb_div : b ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb).1
      have hqa : n / a * a = n := Nat.div_mul_cancel ha_div
      have hqb : n / b * b = n := Nat.div_mul_cancel hb_div
      have hq_pos : 0 < n / a := by
        by_contra h0; push Not at h0
        have : n / a = 0 := Nat.le_zero.mp h0
        rw [this, zero_mul] at hqa; omega
      have heq_mul : (n / a) * a = (n / a) * b := by
        rw [hqa, hab, hqb]
      exact Nat.eq_of_mul_eq_mul_left hq_pos heq_mul
    have hsub : S_hi.image (fun d : ℕ => n / d) ⊆ Finset.Icc 1 k := by
      intro q hq
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
      have hd_mem : d ∈ n.divisors := (Finset.mem_filter.mp hd).1
      have hd_gt : k < d := by have := (Finset.mem_filter.mp hd).2; omega
      have hd_div : d ∣ n := Nat.dvd_of_mem_divisors hd_mem
      have hmul : (n / d) * d = n := Nat.div_mul_cancel hd_div
      have hq_pos : 0 < n / d := by
        by_contra h0; push Not at h0
        have : n / d = 0 := Nat.le_zero.mp h0
        rw [this, zero_mul] at hmul; omega
      have hq_le : n / d ≤ k := by
        by_contra hgt; push Not at hgt
        have h1 : (k + 1) * (k + 1) ≤ (n / d) * d :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
        omega
      exact Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩
    calc S_hi.card = (S_hi.image (fun d : ℕ => n / d)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 k).card := Finset.card_le_card hsub
      _ = k := by simp [Nat.card_Icc]
  have hcard_nat : n.divisors.card ≤ 2 * k := by omega
  calc (n.divisors.card : ℝ) ≤ (2 * k : ℝ) := by exact_mod_cast hcard_nat
    _ = 2 * (k : ℝ) := by ring
    _ ≤ 2 * Real.sqrt (n : ℝ) := by linarith


/-! ### Part 2: `Step27` vs `v0.173.0` `dirichletPoly` Unification -/

/-- `Step27`-signature Dirichlet polynomial (absorbing `n^(-σ)` into the coefficient). -/
noncomputable def dirichletPolyS27 (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)

/-- `Step27` truncated mollified tail polynomial
    `∑_{n=X+1}^N a_X(n) · n^(-(σ + i t))`. -/
noncomputable def mollifiedTailPoly (X N : ℕ) (σ t : ℝ) : ℂ :=
  dirichletPolyS27 (Finset.Icc 1 N)
    (fun n => if X < n then (mollifierConvCoeff X n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) else 0) t

/-- Tail coefficient matching `v0.173.0`'s `ZeroDensityEstimate.dirichletPoly` signature. -/
noncomputable def mollifiedTailCoeff (X n : ℕ) : ℂ :=
  if X < n then (mollifierConvCoeff X n : ℂ) else 0

/-- Exact termwise bridge between `n^(-(σ:ℂ)) * n^(-(t:ℂ)*I)` and `v0.173.0`'s
    `(n^(-σ) : ℝ) * exp(-I * (t * log n))` for every `n ≥ 1`. -/
lemma nat_cpow_neg_sigma_mul_it {n : ℕ} (hn : 1 ≤ n) (σ t : ℝ) :
    (n : ℂ) ^ (-(σ : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) =
      ((((n : ℝ) ^ (-σ)) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (n : ℂ) ^ (-(σ : ℂ)) = ((((n : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
    rw [show -(σ : ℂ) = ((-σ : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn_pos.le]
  have h2 : (n : ℂ) ^ (-(t : ℂ) * Complex.I) =
      Complex.exp (-(Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ))) := by
    rw [Complex.cpow_def_of_ne_zero hn_ne]
    congr 1
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
    push_cast
    ring
  rw [h1, h2]

/-- **Unification Theorem**: `Step27`'s `dirichletPolyS27` over `Icc 1 N` with `n^(-σ)`
    absorbed equals `v0.173.0`'s `ZeroDensityEstimate.dirichletPoly`. -/
theorem step27_dirichletPoly_eq_v0173 (N : ℕ) (a : ℕ → ℂ) (σ t : ℝ) :
    dirichletPolyS27 (Finset.Icc 1 N) (fun n => a n * (n : ℂ) ^ (-(σ : ℂ))) t =
      ZeroDensityEstimate.dirichletPoly N a σ t := by
  unfold dirichletPolyS27 ZeroDensityEstimate.dirichletPoly
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [mul_assoc, nat_cpow_neg_sigma_mul_it hn1 σ t, ← mul_assoc]

/-- **Corollary**: `Step27`'s `mollifiedTailPoly X N σ t` equals
    `ZeroDensityEstimate.dirichletPoly N (mollifiedTailCoeff X) σ t` identically. -/
theorem mollifiedTailPoly_eq_v0173_dirichletPoly (X N : ℕ) (σ t : ℝ) :
    mollifiedTailPoly X N σ t =
      ZeroDensityEstimate.dirichletPoly N (mollifiedTailCoeff X) σ t := by
  unfold mollifiedTailPoly
  have hfun :
      (fun n => if X < n then (mollifierConvCoeff X n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) else 0) =
      (fun n => mollifiedTailCoeff X n * (n : ℂ) ^ (-(σ : ℂ))) := by
    ext n
    unfold mollifiedTailCoeff
    split_ifs <;> simp
  rw [hfun]
  exact step27_dirichletPoly_eq_v0173 N (mollifiedTailCoeff X) σ t

/-! ### Part 3: Discharging `hvanish` and `hcoeff` for the Möbius Mollifier -/

/-- Exact vanishing of `mollifiedTailCoeff X n` for all `n ≤ X`. -/
theorem mollifiedTailCoeff_vanish (X n : ℕ) (hn : n ≤ X) :
    mollifiedTailCoeff X n = 0 := by
  unfold mollifiedTailCoeff
  simp [not_lt.mpr hn]

/-- Sharp divisor bound: `‖mollifiedTailCoeff X n‖ ≤ d(n)` for all `n`. -/
theorem norm_mollifiedTailCoeff_le_divisor (X n : ℕ) :
    ‖mollifiedTailCoeff X n‖ ≤ (n.divisors.card : ℝ) := by
  unfold mollifiedTailCoeff
  split_ifs
  · have hnorm : ‖(mollifierConvCoeff X n : ℂ)‖ = |(mollifierConvCoeff X n : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    exact (mollifier_dirichlet_cancellation_coeffs X).2.2 n
  · simp

/-- Uniform `2 √N` coefficient bound on `Finset.Icc (X + 1) N` via `divisor_card_le_two_sqrt`. -/
theorem norm_mollifiedTailCoeff_le_two_sqrt {X N n : ℕ}
    (hn : n ∈ Finset.Icc (X + 1) N) :
    ‖mollifiedTailCoeff X n‖ ≤ 2 * Real.sqrt (N : ℝ) := by
  have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
  have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
  calc ‖mollifiedTailCoeff X n‖
      ≤ (n.divisors.card : ℝ) := norm_mollifiedTailCoeff_le_divisor X n
    _ ≤ 2 * Real.sqrt (n : ℝ) := divisor_card_le_two_sqrt hn1
    _ ≤ 2 * Real.sqrt (N : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Real.sqrt_le_sqrt (by exact_mod_cast hnN)

/-! ### Part 4: Direct `riemannZeta` Mollified-Tail Zero-Density Layer Bounds -/

/-- **Sharp Divisor-Moment Layer Bound on `mollifiedTailPoly`**:
    Feeds `Step27`'s `mollifiedTailPoly` directly into `v0.173.0`'s
    `zero_density_layer_bound`, keeping the sharp divisor-squared energy sum
    `∑_{n=X+1}^N d(n)² n^(-2σ)`. -/
theorem zero_density_mollified_zeta_layer_bound {X N : ℕ} {σ T η : ℝ}
    (S : Finset ℝ) (hXN : X ≤ N) (hN : 3 ≤ N) (hT : 0 ≤ T) (hη : 0 < η)
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|)
    (hdet : ∀ t ∈ S, η ≤ ‖mollifiedTailPoly X N σ t‖) :
    (S.card : ℝ) ≤
      (5 / (2 * η ^ 2)) * Real.log (N : ℝ) *
        (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
          ∑ n ∈ Finset.Icc (X + 1) N, (n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-2 * σ) := by
  have hdet' : ∀ t ∈ S, η ≤ ‖ZeroDensityEstimate.dirichletPoly N (mollifiedTailCoeff X) σ t‖ := by
    intro t ht
    rw [← mollifiedTailPoly_eq_v0173_dirichletPoly X N σ t]
    exact hdet t ht
  have hlayer :=
    ZeroDensityEstimate.zero_density_layer_bound N (mollifiedTailCoeff X) σ T η S
      hN hT hη hsub hsep hdet'
  have hlog_nn : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have henergy :
      ∑ n ∈ Finset.Icc 1 N, ‖mollifiedTailCoeff X n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) ≤
        ∑ n ∈ Finset.Icc (X + 1) N, (n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-2 * σ) := by
    have hsplit : Finset.Icc 1 N = Finset.Icc 1 X ∪ Finset.Icc (X + 1) N := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 X) (Finset.Icc (X + 1) N) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ n ∈ Finset.Icc 1 X, ‖mollifiedTailCoeff X n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      simp only [Finset.mem_Icc] at hn
      simp [mollifiedTailCoeff_vanish X n hn.2]
    rw [hzero, zero_add]
    refine Finset.sum_le_sum fun n _ => ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_mollifiedTailCoeff_le_divisor X n) 2)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  exact le_trans hlayer (mul_le_mul_of_nonneg_left henergy (by positivity))

/-- **Explicit Mollified-Tail Layer Bound (`M = 2 √N`)**:
    Discharges both `hvanish` and `hcoeff` in `v0.173.0`'s
    `zero_density_mollified_tail_bound` unconditionally using `Step26`–`Step27`. -/
theorem zero_density_mollified_zeta_tail_bound {X N : ℕ} {σ T η : ℝ}
    (S : Finset ℝ) (hX : 1 ≤ X) (hXN : X ≤ N) (hN : 3 ≤ N) (hσ : (1 : ℝ) / 2 < σ)
    (hT : 0 ≤ T) (hη : 0 < η)
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|)
    (hdet : ∀ t ∈ S, η ≤ ‖mollifiedTailPoly X N σ t‖) :
    (S.card : ℝ) ≤
      (10 * (N : ℝ) / η ^ 2) * Real.log (N : ℝ) *
        (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
          ((X : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) := by
  have hdet' : ∀ t ∈ S, η ≤ ‖ZeroDensityEstimate.dirichletPoly N (mollifiedTailCoeff X) σ t‖ := by
    intro t ht
    rw [← mollifiedTailPoly_eq_v0173_dirichletPoly X N σ t]
    exact hdet t ht
  have hbound :=
    ZeroDensityEstimate.zero_density_mollified_tail_bound
      (mollifiedTailCoeff X) S hX hXN hN hσ hT hη
      (show (0 : ℝ) ≤ 2 * Real.sqrt (N : ℝ) by positivity)
      (fun n hn => mollifiedTailCoeff_vanish X n hn)
      (fun n hn => norm_mollifiedTailCoeff_le_two_sqrt hn)
      hsub hsep hdet'
  have hsq : (2 * Real.sqrt (N : ℝ)) ^ 2 = 4 * (N : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    ring
  calc (S.card : ℝ)
      ≤ (5 * (2 * Real.sqrt (N : ℝ)) ^ 2 / (2 * η ^ 2)) * Real.log (N : ℝ) *
          (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            ((X : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) := hbound
    _ = (10 * (N : ℝ) / η ^ 2) * Real.log (N : ℝ) *
          (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            ((X : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) := by rw [hsq]; ring

/-! ### Part 5: Analytic Detection Bridge from `riemannZeta ρ = 0` -/

/-- **Unconditional Zero-Detection Transfer (`hdet`)**:
    At any zero `ρ = σ + i t` of `riemannZeta`, `Step26` gives `‖f_X(ρ)‖ = 1`.
    Whenever the truncation/Mellin cutoff error satisfies
    `‖f_X(σ + it) - mollifiedTailPoly X N σ t‖ ≤ 1 - η`, we unconditionally deduce
    `η ≤ ‖mollifiedTailPoly X N σ t‖`. -/
theorem mollified_tail_detects_zeta_zero {X N : ℕ} {σ t η : ℝ}
    (hzero : riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0)
    (herr : ‖mollifiedZetaRemainder X ((σ : ℂ) + (t : ℂ) * Complex.I) -
        mollifiedTailPoly X N σ t‖ ≤ 1 - η) :
    η ≤ ‖mollifiedTailPoly X N σ t‖ := by
  have hnorm1 : ‖mollifiedZetaRemainder X ((σ : ℂ) + (t : ℂ) * Complex.I)‖ = 1 :=
    (mollifiedZetaRemainder_at_zero_and_holomorphic X).1 _ hzero |>.2
  have htri :
      ‖mollifiedZetaRemainder X ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        ‖mollifiedTailPoly X N σ t‖ +
        ‖mollifiedZetaRemainder X ((σ : ℂ) + (t : ℂ) * Complex.I) -
          mollifiedTailPoly X N σ t‖ := by
    have heq : mollifiedZetaRemainder X ((σ : ℂ) + (t : ℂ) * Complex.I) =
        mollifiedTailPoly X N σ t +
        (mollifiedZetaRemainder X ((σ : ℂ) + (t : ℂ) * Complex.I) -
          mollifiedTailPoly X N σ t) := by ring
    conv_lhs => rw [heq]
    exact norm_add_le _ _
  linarith

/-- **End-to-End `riemannZeta` Layer Bound from Cutoff Error**:
    For any `2 / log N`-separated set `S ⊆ [0, T]` of ordinates of zeros `ρ = σ + it`
    of `riemannZeta` (`σ > 1/2`) whose mollifier cutoff error is at most `1 - η`,
    `S.card` satisfies the explicit unconditional tail-saving bound. -/
theorem zero_density_riemannZeta_from_cutoff {X N : ℕ} {σ T η : ℝ}
    (S : Finset ℝ) (hX : 1 ≤ X) (hXN : X ≤ N) (hN : 3 ≤ N) (hσ : (1 : ℝ) / 2 < σ)
    (hT : 0 ≤ T) (hη : 0 < η)
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|)
    (hzero : ∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0)
    (herr : ∀ t ∈ S,
      ‖mollifiedZetaRemainder X ((σ : ℂ) + (t : ℂ) * Complex.I) -
        mollifiedTailPoly X N σ t‖ ≤ 1 - η) :
    (S.card : ℝ) ≤
      (10 * (N : ℝ) / η ^ 2) * Real.log (N : ℝ) *
        (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
          ((X : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) :=
  zero_density_mollified_zeta_tail_bound S hX hXN hN hσ hT hη hsub hsep
    (fun t ht => mollified_tail_detects_zeta_zero (hzero t ht) (herr t ht))

/-- **Unconditional Two-Class Zero-Layer Decomposition for `riemannZeta`**:
    Every `2 / log N`-separated set `S ⊆ [0, T]` of zeros of `riemannZeta` on `Re(s) = σ`
    (`σ > 1/2`) splits unconditionally into Class I (`‖mollifiedTailPoly‖ ≥ 1/2`, bounded
    explicitly by `v0.173.0`) and Class II (large cutoff error `> 1/2`). -/
theorem zero_density_riemannZeta_two_class_split {X N : ℕ} {σ T : ℝ}
    (S : Finset ℝ) (hX : 1 ≤ X) (hXN : X ≤ N) (hN : 3 ≤ N) (hσ : (1 : ℝ) / 2 < σ)
    (hT : 0 ≤ T)
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|)
    (hzero : ∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) :
    ∃ S₂ : Finset ℝ,
      S₂ ⊆ S ∧
      (∀ t ∈ S₂, (1 : ℝ) / 2 <
        ‖mollifiedZetaRemainder X ((σ : ℂ) + (t : ℂ) * Complex.I) -
          mollifiedTailPoly X N σ t‖) ∧
      (S.card : ℝ) ≤
        (40 * (N : ℝ)) * Real.log (N : ℝ) *
          (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            ((X : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) +
        (S₂.card : ℝ) := by
  classical
  set S₁ : Finset ℝ := S.filter (fun t => (1 : ℝ) / 2 ≤ ‖mollifiedTailPoly X N σ t‖)
  set S₂ : Finset ℝ := S.filter (fun t => ¬ ((1 : ℝ) / 2 ≤ ‖mollifiedTailPoly X N σ t‖))
  refine ⟨S₂, Finset.filter_subset _ _, ?_, ?_⟩
  · intro t ht
    have htS : t ∈ S := (Finset.mem_filter.mp ht).1
    have hlt : ‖mollifiedTailPoly X N σ t‖ < (1 : ℝ) / 2 :=
      not_le.mp (Finset.mem_filter.mp ht).2
    have hnorm1 : ‖mollifiedZetaRemainder X ((σ : ℂ) + (t : ℂ) * Complex.I)‖ = 1 :=
      (mollifiedZetaRemainder_at_zero_and_holomorphic X).1 _ (hzero t htS) |>.2
    have htri :
        ‖mollifiedZetaRemainder X ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          ‖mollifiedTailPoly X N σ t‖ +
          ‖mollifiedZetaRemainder X ((σ : ℂ) + (t : ℂ) * Complex.I) -
            mollifiedTailPoly X N σ t‖ := by
      have heq : mollifiedZetaRemainder X ((σ : ℂ) + (t : ℂ) * Complex.I) =
          mollifiedTailPoly X N σ t +
          (mollifiedZetaRemainder X ((σ : ℂ) + (t : ℂ) * Complex.I) -
            mollifiedTailPoly X N σ t) := by ring
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    linarith
  · have hcard : (S.card : ℝ) = (S₁.card : ℝ) + (S₂.card : ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not
        (s := S) (p := fun t => (1 : ℝ) / 2 ≤ ‖mollifiedTailPoly X N σ t‖)).symm
    have hS1_bound :=
      zero_density_mollified_zeta_tail_bound (X := X) (N := N) (σ := σ) (T := T)
        (η := (1 : ℝ) / 2) S₁ hX hXN hN hσ hT (by norm_num)
        (fun t ht => hsub t (Finset.mem_filter.mp ht).1)
        (fun x hx y hy hne =>
          hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne)
        (fun t ht => (Finset.mem_filter.mp ht).2)
    have hcoef : (10 * (N : ℝ) / ((1 : ℝ) / 2) ^ 2) = 40 * (N : ℝ) := by ring
    rw [hcoef] at hS1_bound
    linarith

/-! ### Part 6: Master Theorem (`v0.174.0`) -/

/-- **Master Theorem (`v0.174.0`): `riemannZeta` Mollifier Bridge**.
    Bundles the exact unification of `Step27` and `v0.173.0`, the divisor-moment and
    explicit tail-saving layer bounds on `mollifiedTailPoly`, and the unconditional
    two-class zero-layer decomposition for `riemannZeta`. -/
theorem zero_density_mollifier_bridge_master_v0174 :
    (∀ (X N : ℕ) (σ t : ℝ),
      mollifiedTailPoly X N σ t =
        ZeroDensityEstimate.dirichletPoly N (mollifiedTailCoeff X) σ t) ∧
    (∀ (X : ℕ),
      (∀ ρ : ℂ, riemannZeta ρ = 0 →
        mollifiedZetaRemainder X ρ = -1 ∧ ‖mollifiedZetaRemainder X ρ‖ = 1) ∧
      (∀ n : ℕ, 2 ≤ n → n ≤ X → mollifierConvCoeff X n = 0) ∧
      (∀ n : ℕ, ‖mollifiedTailCoeff X n‖ ≤ (n.divisors.card : ℝ))) ∧
    (∀ {X N : ℕ} {σ T : ℝ} (S : Finset ℝ),
      1 ≤ X → X ≤ N → 3 ≤ N → (1 : ℝ) / 2 < σ → 0 ≤ T →
      (∀ t ∈ S, 0 ≤ t ∧ t ≤ T) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|) →
      (∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) →
      ∃ S₂ : Finset ℝ,
        S₂ ⊆ S ∧
        (∀ t ∈ S₂, (1 : ℝ) / 2 <
          ‖mollifiedZetaRemainder X ((σ : ℂ) + (t : ℂ) * Complex.I) -
            mollifiedTailPoly X N σ t‖) ∧
        (S.card : ℝ) ≤
          (40 * (N : ℝ)) * Real.log (N : ℝ) *
            (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
              ((X : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) +
          (S₂.card : ℝ)) :=
  ⟨fun X N σ t => mollifiedTailPoly_eq_v0173_dirichletPoly X N σ t,
   fun X => ⟨(mollifiedZetaRemainder_at_zero_and_holomorphic X).1,
             (mollifier_dirichlet_cancellation_coeffs X).2.1,
             fun n => norm_mollifiedTailCoeff_le_divisor X n⟩,
   fun S hX hXN hN hσ hT hsub hsep hzero =>
     zero_density_riemannZeta_two_class_split S hX hXN hN hσ hT hsub hsep hzero⟩

end ZeroDensityMollifierBridge
end CompleteRiemannVerification

end
/-! ============================================================================
    SECTION D: `CompleteRiemannVerification.ZeroDensityClassIIBridge` (`v0.175.0`)
    Unconditional Class II Cutoff Remainder Sobolev–Gallagher Bound on `riemannZeta`
    & Exact Carlson Two-Class Detection Assembly Bridge
    ============================================================================ -/

noncomputable section
open scoped BigOperators Real
open MeasureTheory Set Filter Finset Complex Topology

namespace CompleteRiemannVerification
namespace ZeroDensityClassIIBridge

/-! ### Part 1: General `C¹` Sobolev–Gallagher Discrete `L²` Packing & Large-Values Bound -/

/-- Helper: summing interval integrals of a continuous nonnegative function over
    `2δ`-separated sorted windows `[t - δ, t + δ]` inside `[A, B]`. -/
lemma list_integral_separated_le_gen {g : ℝ → ℝ} {A B δ : ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t) (_hδ : 0 < δ) :
    ∀ (l : List ℝ), l.Pairwise (fun x y => x + 2 * δ ≤ y) →
      (∀ t ∈ l, A ≤ t - δ ∧ t + δ ≤ B) →
      A ≤ B →
      (l.map (fun t => ∫ u in (t - δ)..(t + δ), g u)).sum ≤ ∫ u in A..B, g u := by
  intro l hpair hmem hAB
  induction l generalizing A with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact intervalIntegral.integral_nonneg hAB (fun t _ => hg_nn t)
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := hmem x (by simp)
    have hpair_cons := List.pairwise_cons.mp hpair
    have hnext_AB : x + δ ≤ B := hx.2
    have hxs_le := ih hpair_cons.2 (fun t ht => by
      have hsep := hpair_cons.1 t ht
      have htm := hmem t (by simp [ht])
      exact ⟨by linarith, htm.2⟩) hnext_AB
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) A (x - δ))
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (x - δ) (x + δ))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) A (x + δ))
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (x + δ) B)
    have hnn_left : 0 ≤ ∫ u in A..(x - δ), g u :=
      intervalIntegral.integral_nonneg hx.1 (fun t _ => hg_nn t)
    linarith

/-- **General `C¹` Sobolev–Gallagher Discrete `L²` Sum Bound (UNCONDITIONAL)**:
    For any `f : ℝ → ℂ` with continuous derivative `f'`, any interval `[a, b]` (`a ≤ b`),
    any spacing `δ > 0`, and any `2δ`-separated finite set `S ⊆ [a, b]`:
    `∑ t ∈ S, ‖f t‖² ≤ (3 / (2 * δ)) * ∫_{a-δ}^{b+δ} ‖f u‖² du + δ * ∫_{a-δ}^{b+δ} ‖f' u‖² du`. -/
theorem sobolev_gallagher_separated_sum_le {f f' : ℝ → ℂ} {a b δ : ℝ}
    (S : Finset ℝ) (hab : a ≤ b) (hδ : 0 < δ)
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t) (hcont' : Continuous f')
    (hsub : ∀ t ∈ S, a ≤ t ∧ t ≤ b)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * δ ≤ |x - y|) :
    ∑ t ∈ S, ‖f t‖ ^ 2 ≤
      (3 / (2 * δ)) * (∫ u in (a - δ)..(b + δ), ‖f u‖ ^ 2) +
        δ * (∫ u in (a - δ)..(b + δ), ‖f' u‖ ^ 2) := by
  have hcont : Continuous f :=
    continuous_iff_continuousAt.mpr (fun t => (hderiv t).continuousAt)
  have hpt : ∀ t ∈ S,
      ‖f t‖ ^ 2 ≤
        (3 / (2 * δ)) * (∫ u in (t - δ)..(t + δ), ‖f u‖ ^ 2) +
          δ * (∫ u in (t - δ)..(t + δ), ‖f' u‖ ^ 2) := by
    intro t _
    exact ZeroDensityEstimate.sobolev_gallagher_elem hδ (by ring)
      ⟨by linarith, by linarith⟩ hderiv hcont'
  let l := S.sort (· ≤ ·)
  have hnodup : l.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hsorted : l.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hlt_sorted : l.Pairwise (· < ·) := by
    have aux : ∀ {m : List ℝ}, m.Pairwise (· ≤ ·) → m.Nodup → m.Pairwise (· < ·) := by
      intro m
      induction m with
      | nil => intros; exact List.Pairwise.nil
      | cons x xs ih =>
        intro hle hnd
        rw [List.pairwise_cons] at hle ⊢
        rw [List.nodup_cons] at hnd
        exact ⟨fun y hy => lt_of_le_of_ne (hle.1 y hy) (fun heq => hnd.1 (heq ▸ hy)),
          ih hle.2 hnd.2⟩
    exact aux hsorted hnodup
  have hpair : l.Pairwise (fun x y => x + 2 * δ ≤ y) := by
    refine List.Pairwise.imp_of_mem ?_ hlt_sorted
    intro x y hx hy hlt
    have hxS : x ∈ S := (Finset.mem_sort _).mp hx
    have hyS : y ∈ S := (Finset.mem_sort _).mp hy
    have h := hsep x hxS y hyS (ne_of_lt hlt)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt.le)] at h
    linarith
  have hl_mem : ∀ t ∈ l, a - δ ≤ t - δ ∧ t + δ ≤ b + δ := by
    intro t ht
    have htS : t ∈ S := (Finset.mem_sort _).mp ht
    have h := hsub t htS
    exact ⟨by linarith, by linarith⟩
  have hsum_f : ∑ t ∈ S, (∫ u in (t - δ)..(t + δ), ‖f u‖ ^ 2) ≤
      ∫ u in (a - δ)..(b + δ), ‖f u‖ ^ 2 := by
    have heq : ∑ t ∈ S, (∫ u in (t - δ)..(t + δ), ‖f u‖ ^ 2) =
        (l.map (fun t => ∫ u in (t - δ)..(t + δ), ‖f u‖ ^ 2)).sum := by
      have : l.toFinset = S := by ext x; simp [l]
      rw [← this, List.sum_toFinset _ hnodup]
    rw [heq]
    exact list_integral_separated_le_gen ((continuous_norm.comp hcont).pow 2)
      (fun _ => sq_nonneg _) hδ l hpair hl_mem (by linarith)
  have hsum_f' : ∑ t ∈ S, (∫ u in (t - δ)..(t + δ), ‖f' u‖ ^ 2) ≤
      ∫ u in (a - δ)..(b + δ), ‖f' u‖ ^ 2 := by
    have heq : ∑ t ∈ S, (∫ u in (t - δ)..(t + δ), ‖f' u‖ ^ 2) =
        (l.map (fun t => ∫ u in (t - δ)..(t + δ), ‖f' u‖ ^ 2)).sum := by
      have : l.toFinset = S := by ext x; simp [l]
      rw [← this, List.sum_toFinset _ hnodup]
    rw [heq]
    exact list_integral_separated_le_gen ((continuous_norm.comp hcont').pow 2)
      (fun _ => sq_nonneg _) hδ l hpair hl_mem (by linarith)
  calc ∑ t ∈ S, ‖f t‖ ^ 2
      ≤ ∑ t ∈ S, ((3 / (2 * δ)) * (∫ u in (t - δ)..(t + δ), ‖f u‖ ^ 2) +
          δ * (∫ u in (t - δ)..(t + δ), ‖f' u‖ ^ 2)) :=
        Finset.sum_le_sum hpt
    _ = (3 / (2 * δ)) * (∑ t ∈ S, ∫ u in (t - δ)..(t + δ), ‖f u‖ ^ 2) +
          δ * (∑ t ∈ S, ∫ u in (t - δ)..(t + δ), ‖f' u‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (3 / (2 * δ)) * (∫ u in (a - δ)..(b + δ), ‖f u‖ ^ 2) +
          δ * (∫ u in (a - δ)..(b + δ), ‖f' u‖ ^ 2) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hsum_f (by positivity))
          (mul_le_mul_of_nonneg_left hsum_f' hδ.le)

/-- **General `C¹` Sobolev–Gallagher Large-Values Cardinality Bound (UNCONDITIONAL)**:
    If `η ≤ ‖f t‖` on every `t ∈ S` (`η > 0`), then `|S|` is controlled directly by the
    `H¹` Sobolev energy of `f` on `[a - δ, b + δ]`. -/
theorem sobolev_gallagher_largeValues_card_bound {f f' : ℝ → ℂ} {a b δ η : ℝ}
    (S : Finset ℝ) (hab : a ≤ b) (hδ : 0 < δ) (hη : 0 < η)
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t) (hcont' : Continuous f')
    (hsub : ∀ t ∈ S, a ≤ t ∧ t ≤ b)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * δ ≤ |x - y|)
    (hdet : ∀ t ∈ S, η ≤ ‖f t‖) :
    (S.card : ℝ) ≤
      (1 / η ^ 2) *
        ((3 / (2 * δ)) * (∫ u in (a - δ)..(b + δ), ‖f u‖ ^ 2) +
          δ * (∫ u in (a - δ)..(b + δ), ‖f' u‖ ^ 2)) := by
  have hsum := sobolev_gallagher_separated_sum_le S hab hδ hderiv hcont' hsub hsep
  have hcard : (S.card : ℝ) * η ^ 2 ≤ ∑ t ∈ S, ‖f t‖ ^ 2 := by
    calc (S.card : ℝ) * η ^ 2
        = ∑ _t ∈ S, η ^ 2 := by simp
      _ ≤ ∑ t ∈ S, ‖f t‖ ^ 2 := Finset.sum_le_sum fun t ht => by
          have h := hdet t ht
          nlinarith
  have hle : (S.card : ℝ) * η ^ 2 ≤
      (3 / (2 * δ)) * (∫ u in (a - δ)..(b + δ), ‖f u‖ ^ 2) +
        δ * (∫ u in (a - δ)..(b + δ), ‖f' u‖ ^ 2) :=
    le_trans hcard hsum
  have hdiv := div_le_div_of_nonneg_right hle (sq_nonneg η)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hη.ne')] at hdiv
  calc (S.card : ℝ)
      ≤ ((3 / (2 * δ)) * (∫ u in (a - δ)..(b + δ), ‖f u‖ ^ 2) +
          δ * (∫ u in (a - δ)..(b + δ), ‖f' u‖ ^ 2)) / η ^ 2 := hdiv
    _ = (1 / η ^ 2) *
          ((3 / (2 * δ)) * (∫ u in (a - δ)..(b + δ), ‖f u‖ ^ 2) +
            δ * (∫ u in (a - δ)..(b + δ), ‖f' u‖ ^ 2)) := by ring

/-! ### Part 2: Exact `C¹` Vertical Differentiability of `mollifiedCutoffRemainder` -/

/-- Helper: `HasDerivAt` of a complex affine ray `t ↦ c + (t : ℂ) * v` at `t : ℝ`. -/
private lemma hasDerivAt_vertical_ray (c v : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => c + (s : ℂ) * v) v t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * v) (1 * v) t := h1.mul_const v
  simpa using h2.const_add c

/-- Helper: chain rule for a complex-differentiable `F : ℂ → ℂ` composed with `γ : ℝ → ℂ`. -/
private lemma hasDerivAt_comp_vertical_curve {F : ℂ → ℂ} {γ : ℝ → ℂ} {F' γ' : ℂ} {t : ℝ}
    (hF : HasDerivAt F F' (γ t)) (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s : ℝ => F (γ s)) (F' * γ') t := by
  have hF' := hF.hasFDerivAt.restrictScalars ℝ
  have hcomp : HasDerivAt (fun s : ℝ => F (γ s)) _ t :=
    (hF'.comp t hγ.hasFDerivAt).hasDerivAt
  convert hcomp using 1
  change F' * γ' = ((1 : ℝ) • γ') • F'
  rw [one_smul, smul_eq_mul, mul_comm]

/-- The Class II cutoff remainder on the vertical line `Re(s) = σ`:
    `R_{X,N}(σ, t) = (ζ(σ + it) M_X(σ + it) - 1) - ∑_{X < n ≤ N} a_X(n) n^{-σ - it}`. -/
noncomputable def mollifiedCutoffRemainder (X N : ℕ) (σ t : ℝ) : ℂ :=
  ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ : ℂ) + (t : ℂ) * Complex.I) -
    ZeroDensityMollifierBridge.mollifiedTailPoly X N σ t

/-- Exact vertical `t`-derivative of `mollifiedCutoffRemainder X N σ`. -/
noncomputable def mollifiedCutoffRemainderDeriv (X N : ℕ) (σ t : ℝ) : ℂ :=
  deriv (ZeroDensityMollifierBridge.mollifiedZetaRemainder X) ((σ : ℂ) + (t : ℂ) * Complex.I) *
      Complex.I -
    ZeroDensityEstimate.dirichletPoly N
      (fun n => -Complex.I * ((Real.log n : ℝ) : ℂ) *
        ZeroDensityMollifierBridge.mollifiedTailCoeff X n) σ t

/-- Every point on the vertical line `Re(s) = σ` with `σ ≠ 1` avoids the pole `s = 1`. -/
lemma vertical_line_ne_one {σ : ℝ} (hσ1 : σ ≠ 1) (t : ℝ) :
    ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre
  exact hσ1 hre

/-- **Exact `C¹` Vertical Differentiability of `mollifiedCutoffRemainder` (UNCONDITIONAL)**:
    For every `X, N : ℕ`, every `σ ≠ 1`, and every `t : ℝ`, `mollifiedCutoffRemainder X N σ`
    has exact derivative `mollifiedCutoffRemainderDeriv X N σ t` at `t`. -/
theorem mollifiedCutoffRemainder_hasDerivAt (X N : ℕ) {σ : ℝ} (hσ1 : σ ≠ 1) (t : ℝ) :
    HasDerivAt (mollifiedCutoffRemainder X N σ) (mollifiedCutoffRemainderDeriv X N σ t) t := by
  have hdiffOn :
      DifferentiableOn ℂ (ZeroDensityMollifierBridge.mollifiedZetaRemainder X) {s : ℂ | s ≠ 1} :=
    (ZeroDensityMollifierBridge.mollifiedZetaRemainder_at_zero_and_holomorphic X).2.1
  have hs1 : ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := vertical_line_ne_one hσ1 t
  have h_an :
      AnalyticAt ℂ (ZeroDensityMollifierBridge.mollifiedZetaRemainder X)
        ((σ : ℂ) + (t : ℂ) * Complex.I) :=
    hdiffOn.analyticAt (isOpen_ne.mem_nhds hs1)
  have hF :
      HasDerivAt (ZeroDensityMollifierBridge.mollifiedZetaRemainder X)
        (deriv (ZeroDensityMollifierBridge.mollifiedZetaRemainder X)
          ((σ : ℂ) + (t : ℂ) * Complex.I))
        ((σ : ℂ) + (t : ℂ) * Complex.I) :=
    h_an.differentiableAt.hasDerivAt
  have h1 :
      HasDerivAt
        (fun u : ℝ =>
          ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ : ℂ) + (u : ℂ) * Complex.I))
        (deriv (ZeroDensityMollifierBridge.mollifiedZetaRemainder X)
          ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.I) t :=
    hasDerivAt_comp_vertical_curve hF (hasDerivAt_vertical_ray (σ : ℂ) Complex.I t)
  have htail_eq :
      ZeroDensityMollifierBridge.mollifiedTailPoly X N σ =
        ZeroDensityEstimate.dirichletPoly N (ZeroDensityMollifierBridge.mollifiedTailCoeff X) σ := by
    funext u
    exact ZeroDensityMollifierBridge.mollifiedTailPoly_eq_v0173_dirichletPoly X N σ u
  have h2 :
      HasDerivAt (ZeroDensityMollifierBridge.mollifiedTailPoly X N σ)
        (ZeroDensityEstimate.dirichletPoly N
          (fun n => -Complex.I * ((Real.log n : ℝ) : ℂ) *
            ZeroDensityMollifierBridge.mollifiedTailCoeff X n) σ t) t := by
    rw [htail_eq]
    exact ZeroDensityEstimate.dirichletPoly_hasDerivAt N
      (ZeroDensityMollifierBridge.mollifiedTailCoeff X) σ t
  exact h1.sub h2

/-- **Continuity of the Vertical Derivative `mollifiedCutoffRemainderDeriv` (UNCONDITIONAL)**:
    For every `X, N : ℕ` and `σ ≠ 1`, `mollifiedCutoffRemainderDeriv X N σ` is continuous on `ℝ`. -/
theorem mollifiedCutoffRemainderDeriv_continuous (X N : ℕ) {σ : ℝ} (hσ1 : σ ≠ 1) :
    Continuous (mollifiedCutoffRemainderDeriv X N σ) := by
  have hdiffOn :
      DifferentiableOn ℂ (ZeroDensityMollifierBridge.mollifiedZetaRemainder X) {s : ℂ | s ≠ 1} :=
    (ZeroDensityMollifierBridge.mollifiedZetaRemainder_at_zero_and_holomorphic X).2.1
  have h1 :
      Continuous (fun t : ℝ =>
        deriv (ZeroDensityMollifierBridge.mollifiedZetaRemainder X)
          ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.I) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hs1 : ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := vertical_line_ne_one hσ1 t
    have h_an :
        AnalyticAt ℂ (ZeroDensityMollifierBridge.mollifiedZetaRemainder X)
          ((σ : ℂ) + (t : ℂ) * Complex.I) :=
      hdiffOn.analyticAt (isOpen_ne.mem_nhds hs1)
    have h_dcont :
        ContinuousAt (deriv (ZeroDensityMollifierBridge.mollifiedZetaRemainder X))
          ((σ : ℂ) + (t : ℂ) * Complex.I) :=
      h_an.deriv.differentiableAt.continuousAt
    have hγ_cont :
        ContinuousAt (fun u : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) t :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    have hcomp :
        ContinuousAt
          (fun u : ℝ =>
            deriv (ZeroDensityMollifierBridge.mollifiedZetaRemainder X)
              ((σ : ℂ) + (u : ℂ) * Complex.I)) t :=
      h_dcont.comp (f := fun u : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) hγ_cont
    exact hcomp.mul continuousAt_const
  have h2 :
      Continuous (ZeroDensityEstimate.dirichletPoly N
        (fun n => -Complex.I * ((Real.log n : ℝ) : ℂ) *
          ZeroDensityMollifierBridge.mollifiedTailCoeff X n) σ) :=
    continuous_iff_continuousAt.mpr fun t =>
      (ZeroDensityEstimate.dirichletPoly_hasDerivAt N
        (fun n => -Complex.I * ((Real.log n : ℝ) : ℂ) *
          ZeroDensityMollifierBridge.mollifiedTailCoeff X n) σ t).continuousAt
  exact h1.sub h2

/-! ### Part 3: Unconditional `riemannZeta` Class II Sobolev–Gallagher Layer Bound (`v0.175.0`) -/

/-- The `H¹` Sobolev–Gallagher energy of the Class II cutoff remainder `R_{X,N}(σ, ·)`
    on `[-1 / log N, T + 1 / log N]` at optimal spacing `δ = 1 / log N` and threshold `η = 1/2`. -/
noncomputable def classIISobolevEnergy (X N : ℕ) (σ T : ℝ) : ℝ :=
  6 * Real.log (N : ℝ) *
      (∫ u in (-(1 / Real.log (N : ℝ)))..(T + 1 / Real.log (N : ℝ)),
        ‖mollifiedCutoffRemainder X N σ u‖ ^ 2) +
    (4 / Real.log (N : ℝ)) *
      (∫ u in (-(1 / Real.log (N : ℝ)))..(T + 1 / Real.log (N : ℝ)),
        ‖mollifiedCutoffRemainderDeriv X N σ u‖ ^ 2)

/-- **Unconditional Class II Large-Values Sobolev–Gallagher Bound (`|S₂|` Bound)**:
    Every `(2 / log N)`-separated finite set `S₂ ⊆ [0, T]` on which the Class II cutoff
    remainder satisfies `1/2 < ‖R_{X,N}(σ, t)‖` (`σ ≠ 1`, `N ≥ 3`, `T ≥ 0`) satisfies
    `(S₂.card : ℝ) ≤ classIISobolevEnergy X N σ T`. -/
theorem zero_density_classII_sobolev_card_bound {X N : ℕ} {σ T : ℝ}
    (S₂ : Finset ℝ) (hN : 3 ≤ N) (hσ1 : σ ≠ 1) (hT : 0 ≤ T)
    (hsub : ∀ t ∈ S₂, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S₂, ∀ y ∈ S₂, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|)
    (hlarge : ∀ t ∈ S₂, (1 : ℝ) / 2 < ‖mollifiedCutoffRemainder X N σ t‖) :
    (S₂.card : ℝ) ≤ classIISobolevEnergy X N σ T := by
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  set δ : ℝ := 1 / Real.log (N : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have h2δ : 2 * δ = 2 / Real.log (N : ℝ) := by dsimp [δ]; ring
  have hsep' : ∀ x ∈ S₂, ∀ y ∈ S₂, x ≠ y → 2 * δ ≤ |x - y| := by
    intro x hx y hy hne
    rw [h2δ]
    exact hsep x hx y hy hne
  have hbd := sobolev_gallagher_largeValues_card_bound
    (f := mollifiedCutoffRemainder X N σ)
    (f' := mollifiedCutoffRemainderDeriv X N σ)
    (a := (0 : ℝ)) (b := T) (δ := δ) (η := (1 : ℝ) / 2)
    S₂ hT hδ_pos (by norm_num)
    (mollifiedCutoffRemainder_hasDerivAt X N hσ1)
    (mollifiedCutoffRemainderDeriv_continuous X N hσ1)
    hsub hsep' (fun t ht => (hlarge t ht).le)
  have h0sub : (0 : ℝ) - δ = -(1 / Real.log (N : ℝ)) := by dsimp [δ]; ring
  have hTadd : T + δ = T + 1 / Real.log (N : ℝ) := rfl
  rw [h0sub, hTadd] at hbd
  have halg :
      (1 / ((1 : ℝ) / 2) ^ 2) *
          ((3 / (2 * δ)) *
              (∫ u in (-(1 / Real.log (N : ℝ)))..(T + 1 / Real.log (N : ℝ)),
                ‖mollifiedCutoffRemainder X N σ u‖ ^ 2) +
            δ *
              (∫ u in (-(1 / Real.log (N : ℝ)))..(T + 1 / Real.log (N : ℝ)),
                ‖mollifiedCutoffRemainderDeriv X N σ u‖ ^ 2)) =
        classIISobolevEnergy X N σ T := by
    unfold classIISobolevEnergy
    dsimp [δ]
    field_simp [hlogN_pos.ne']
    ring
  rw [halg] at hbd
  exact hbd

/-- **UNCONDITIONAL End-to-End `riemannZeta` Class I + Class II Sobolev–Gallagher Bound (`v0.175.0`)**:
    For every `1 ≤ X ≤ N`, `N ≥ 3`, `σ ∈ (1/2, 1)`, `T ≥ 0`, and every `(2 / log N)`-separated
    finite set `S ⊆ [0, T]` of ordinates of zeros `ρ = σ + it` of `riemannZeta`, `|S|` is
    bounded unconditionally by the explicit Class I tail bound (`v0.174.0`) plus the explicit
    Class II `H¹` Sobolev energy `classIISobolevEnergy X N σ T` of `mollifiedCutoffRemainder`. -/
theorem zero_density_riemannZeta_classII_sobolev_bound {X N : ℕ} {σ T : ℝ}
    (S : Finset ℝ) (hX : 1 ≤ X) (hXN : X ≤ N) (hN : 3 ≤ N)
    (hσ_lo : (1 : ℝ) / 2 < σ) (hσ_hi : σ < 1) (hT : 0 ≤ T)
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|)
    (hzero : ∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) :
    (S.card : ℝ) ≤
      (40 * (N : ℝ)) * Real.log (N : ℝ) *
        (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
          ((X : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) +
      classIISobolevEnergy X N σ T := by
  obtain ⟨S₂, hS₂_sub, hS₂_large, hsplit⟩ :=
    ZeroDensityMollifierBridge.zero_density_riemannZeta_two_class_split
      S hX hXN hN hσ_lo hT hsub hsep hzero
  have hS₂_bound : (S₂.card : ℝ) ≤ classIISobolevEnergy X N σ T :=
    zero_density_classII_sobolev_card_bound S₂ hN (ne_of_lt hσ_hi) hT
      (fun t ht => hsub t (hS₂_sub ht))
      (fun x hx y hy hne => hsep x (hS₂_sub hx) y (hS₂_sub hy) hne)
      (fun t ht => hS₂_large t ht)
  linarith

/-! ### Part 4: Carlson Two-Class Detection & Zero-Density Assembly Bridge (`v0.175.0`) -/

/-- Carlson zero-density exponent `4σ(1 - σ)` (1920). -/
noncomputable def carlsonExp (σ : ℝ) : ℝ := 4 * σ * (1 - σ)

/-- Exact Carlson two-class exponent optimization: for `σ ∈ [1/2, 1]` and `T ≥ 1`,
    setting `X = T^(2σ - 1) ∈ [1, T]` equates both Class I (`T · X^(1-2σ)`) and
    Class II (`(T · X)^(2(1-σ))`) identically to `T^(4σ(1-σ))`. -/
theorem carlson_exponent_optimization_v0175 {σ T : ℝ}
    (hσ_lo : (1 / 2 : ℝ) ≤ σ) (hσ_hi : σ ≤ 1) (hT : 1 ≤ T) :
    let X := T ^ (2 * σ - 1)
    (1 ≤ X ∧ X ≤ T) ∧
    (T * X ^ (1 - 2 * σ) = T ^ carlsonExp σ) ∧
    ((T * X) ^ (2 * (1 - σ)) = T ^ carlsonExp σ) := by
  intro X
  have hT_pos : 0 < T := by linarith
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact Real.one_le_rpow hT (by linarith)
  · calc T ^ (2 * σ - 1) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
      _ = T := Real.rpow_one T
  · dsimp only [X]
    rw [← Real.rpow_mul hT_pos.le]
    conv_lhs => arg 1; rw [← Real.rpow_one T]
    rw [← Real.rpow_add hT_pos]
    congr 1; unfold carlsonExp; ring
  · dsimp only [X]
    conv_lhs => arg 1; arg 1; rw [← Real.rpow_one T]
    rw [← Real.rpow_add hT_pos, ← Real.rpow_mul hT_pos.le]
    congr 1; unfold carlsonExp; ring

/-- Generic Carlson zero-density predicate for any zero-counting function `zeroN : ℝ → ℝ → ℕ`
    (instantiates directly to `Step28`'s `zeroDensityN`). -/
def HasCarlsonZeroDensityFor (zeroN : ℝ → ℝ → ℕ) (B : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ ≤ 1 → ∀ T : ℝ, 2 ≤ T →
    (zeroN σ T : ℝ) ≤ C * T ^ carlsonExp σ * (Real.log T) ^ B

/-- Generic uniform zero-density estimate `zeroN σ T ≤ C · T^(A(1-σ)) · (log T)^B`. -/
def ZeroDensityEstimateFor (zeroN : ℝ → ℝ → ℕ) (A B : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ ≤ 1 → ∀ T : ℝ, 2 ≤ T →
    (zeroN σ T : ℝ) ≤ C * T ^ (A * (1 - σ)) * (Real.log T) ^ B

/-- Generic two-class Carlson detection predicate matching `Step28`'s `HasCarlsonTwoClassDetection`. -/
def HasCarlsonTwoClassDetectionFor (zeroN : ℝ → ℝ → ℕ) (B₁ B₂ : ℝ) : Prop :=
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ ≤ 1 → ∀ T : ℝ, 2 ≤ T → ∀ X : ℝ, 1 ≤ X → X ≤ T →
      (zeroN σ T : ℝ) ≤
        C₁ * T * X ^ (1 - 2 * σ) * (Real.log T) ^ B₁ +
        C₂ * (T * X) ^ (2 * (1 - σ)) * (Real.log T) ^ B₂

/-- **Direct Layerwise Carlson Transfer from `zero_density_riemannZeta_classII_sobolev_bound`**:
    Given any `(2 / log N)`-separated zero layer `S ⊆ [0, T]` of `riemannZeta` (`σ ∈ (1/2, 1)`,
    `T ≥ 2`) whose Class I tail term and Class II Sobolev energy `classIISobolevEnergy X N σ T`
    satisfy the respective Carlson bounds at `X = ⌊T^(2σ-1)⌋₊` (or any real `X_eff ≥ 1` with
    `X_eff ≤ T`), `|S|` satisfies the balanced Carlson two-class inequality directly. -/
theorem riemannZeta_layer_carlson_bound_from_sobolev {X N : ℕ} {σ T C₁ C₂ B₁ B₂ : ℝ}
    (S : Finset ℝ) (hX : 1 ≤ X) (hXN : X ≤ N) (hN : 3 ≤ N)
    (hσ_lo : (1 : ℝ) / 2 < σ) (hσ_hi : σ < 1) (hT : 2 ≤ T)
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|)
    (hzero : ∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hClassI :
      (40 * (N : ℝ)) * Real.log (N : ℝ) *
        (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
          ((X : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) ≤
        C₁ * T * (X : ℝ) ^ (1 - 2 * σ) * (Real.log T) ^ B₁)
    (hClassII :
      classIISobolevEnergy X N σ T ≤
        C₂ * (T * (X : ℝ)) ^ (2 * (1 - σ)) * (Real.log T) ^ B₂) :
    (S.card : ℝ) ≤
      C₁ * T * (X : ℝ) ^ (1 - 2 * σ) * (Real.log T) ^ B₁ +
      C₂ * (T * (X : ℝ)) ^ (2 * (1 - σ)) * (Real.log T) ^ B₂ := by
  have hmain :=
    zero_density_riemannZeta_classII_sobolev_bound S hX hXN hN hσ_lo hσ_hi (by linarith)
      hsub hsep hzero
  linarith

/-- **Two-Class Carlson Zero-Density Assembly (UNCONDITIONAL, matching `Step28` Theorem 28.4)**:
    For any zero-counting function `zeroN : ℝ → ℝ → ℕ` satisfying `zeroN σ T = 0` for `σ ≥ 1`,
    `HasCarlsonTwoClassDetectionFor zeroN B₁ B₂` unconditionally discharges:
    1. `HasCarlsonZeroDensityFor zeroN (max B₁ B₂)`;
    2. `ZeroDensityEstimateFor zeroN 4 (max B₁ B₂)`;
    3. Strict sublinear decay `∀ σ > 1/2, Tendsto (fun T => (zeroN σ T : ℝ) / T) atTop (𝓝 0)`. -/
theorem carlson_two_class_assembly_v0175 {zeroN : ℝ → ℝ → ℕ} {B₁ B₂ : ℝ}
    (hright : ∀ σ : ℝ, 1 ≤ σ → ∀ T : ℝ, zeroN σ T = 0)
    (hDet : HasCarlsonTwoClassDetectionFor zeroN B₁ B₂) :
    HasCarlsonZeroDensityFor zeroN (max B₁ B₂) ∧
    ZeroDensityEstimateFor zeroN 4 (max B₁ B₂) ∧
    ∀ σ : ℝ, (1 / 2 : ℝ) < σ →
      Tendsto (fun T : ℝ => (zeroN σ T : ℝ) / T) atTop (𝓝 0) := by
  have hCarl : HasCarlsonZeroDensityFor zeroN (max B₁ B₂) := by
    obtain ⟨C₁, C₂, hC₁, hC₂, hbd⟩ := hDet
    set B := max B₁ B₂
    set c_log : ℝ := max 1 ((Real.log 2) ^ (B₁ - B) + (Real.log 2) ^ (B₂ - B))
    have hclog_pos : 0 < c_log := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨(C₁ + C₂) * c_log, by positivity, fun σ hσ_lo hσ_hi T hT => ?_⟩
    have hT1 : 1 ≤ T := by linarith
    obtain ⟨⟨hX1, hXT⟩, hI, hII⟩ := carlson_exponent_optimization_v0175 hσ_lo hσ_hi hT1
    have hraw := hbd σ hσ_lo hσ_hi T hT (T ^ (2 * σ - 1)) hX1 hXT
    rw [mul_assoc C₁, hI, hII] at hraw
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogT_ge : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le hlog2_pos hlogT_ge
    have hpow_le : ∀ b : ℝ, b ≤ B →
        (Real.log T) ^ b ≤ max 1 ((Real.log 2) ^ (b - B)) * (Real.log T) ^ B := by
      intro b hb
      by_cases h1 : 1 ≤ Real.log T
      · have hle : (Real.log T) ^ b ≤ (Real.log T) ^ B :=
          Real.rpow_le_rpow_of_exponent_le h1 hb
        calc (Real.log T) ^ b ≤ 1 * (Real.log T) ^ B := by linarith
          _ ≤ max 1 ((Real.log 2) ^ (b - B)) * (Real.log T) ^ B :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlogT_pos.le _)
      · push Not at h1
        have hratio : (Real.log T) ^ (b - B) ≤ (Real.log 2) ^ (b - B) :=
          Real.rpow_le_rpow_of_nonpos hlog2_pos hlogT_ge (by linarith)
        have hrew : (Real.log T) ^ b = (Real.log T) ^ (b - B) * (Real.log T) ^ B := by
          rw [← Real.rpow_add hlogT_pos]; congr 1; ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (le_trans hratio (le_max_right _ _))
          (Real.rpow_nonneg hlogT_pos.le _)
    have h1 : (Real.log T) ^ B₁ ≤ c_log * (Real.log T) ^ B := by
      refine le_trans (hpow_le B₁ (le_max_left _ _))
        (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hlogT_pos.le _))
      refine max_le (le_max_left _ _) ?_
      refine le_trans ?_ (le_max_right _ _)
      linarith [Real.rpow_nonneg hlog2_pos.le (B₂ - B)]
    have h2 : (Real.log T) ^ B₂ ≤ c_log * (Real.log T) ^ B := by
      refine le_trans (hpow_le B₂ (le_max_right _ _))
        (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hlogT_pos.le _))
      refine max_le (le_max_left _ _) ?_
      refine le_trans ?_ (le_max_right _ _)
      linarith [Real.rpow_nonneg hlog2_pos.le (B₁ - B)]
    have hTpow_nn : 0 ≤ T ^ carlsonExp σ := Real.rpow_nonneg (by linarith) _
    calc (zeroN σ T : ℝ)
        ≤ C₁ * T ^ carlsonExp σ * (Real.log T) ^ B₁ +
          C₂ * T ^ carlsonExp σ * (Real.log T) ^ B₂ := hraw
      _ ≤ C₁ * T ^ carlsonExp σ * (c_log * (Real.log T) ^ B) +
          C₂ * T ^ carlsonExp σ * (c_log * (Real.log T) ^ B) :=
        add_le_add
          (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (C₁ + C₂) * c_log * T ^ carlsonExp σ * (Real.log T) ^ B := by ring
  obtain ⟨C, hC_pos, hC_bd⟩ := hCarl
  have hUnif : ZeroDensityEstimateFor zeroN 4 (max B₁ B₂) := by
    refine ⟨C, hC_pos, fun σ hσ_lo hσ_hi T hT => ?_⟩
    have h1 := hC_bd σ hσ_lo hσ_hi T hT
    have hexp : carlsonExp σ ≤ 4 * (1 - σ) := by unfold carlsonExp; nlinarith
    have hpow : T ^ carlsonExp σ ≤ T ^ (4 * (1 - σ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
    have hlog_nn : 0 ≤ (Real.log T) ^ (max B₁ B₂) :=
      Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
    exact le_trans h1 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow hC_pos.le) hlog_nn)
  have hSub : ∀ σ : ℝ, (1 / 2 : ℝ) < σ →
      Tendsto (fun T : ℝ => (zeroN σ T : ℝ) / T) atTop (𝓝 0) := by
    intro σ hσ
    by_cases hσ1 : 1 ≤ σ
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with T _
      rw [hright σ hσ1 T]; simp
    · push Not at hσ1
      have hlt1 : carlsonExp σ < 1 := by
        unfold carlsonExp; nlinarith
      set δ : ℝ := (1 - carlsonExp σ) / 2
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      set B := max B₁ B₂
      set Bpos : ℝ := max B 0
      have hBpos_nn : 0 ≤ Bpos := le_max_right B 0
      have hdom : Tendsto (fun T : ℝ =>
          C * ((Bpos + 1) / δ) ^ Bpos * T ^ (-δ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun T : ℝ => T ^ (-δ)) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop hδ_pos
        simpa using h1.const_mul (C * ((Bpos + 1) / δ) ^ Bpos)
      refine squeeze_zero' ?_ ?_ hdom
      · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with T hT
        exact div_nonneg (Nat.cast_nonneg _) (by linarith)
      · filter_upwards [Filter.eventually_ge_atTop (Real.exp 1 + 2)] with T hT
        have hT2 : 2 ≤ T := by linarith [Real.exp_pos 1]
        have hT_pos : 0 < T := by linarith
        have hlog1 : 1 ≤ Real.log T := by
          rw [← Real.log_exp 1]
          exact Real.log_le_log (Real.exp_pos 1) (by linarith)
        have hlog_le : Real.log T ≤ ((Bpos + 1) / δ) * T ^ (δ / (Bpos + 1)) := by
          have hγ : 0 < δ / (Bpos + 1) := by positivity
          have h1 : Real.log (T ^ (δ / (Bpos + 1))) ≤ T ^ (δ / (Bpos + 1)) - 1 :=
            Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hT_pos _)
          rw [Real.log_rpow hT_pos] at h1
          have h2 : (δ / (Bpos + 1)) * Real.log T ≤ T ^ (δ / (Bpos + 1)) := by linarith
          calc Real.log T = ((Bpos + 1) / δ) * ((δ / (Bpos + 1)) * Real.log T) := by
                field_simp [hδ_pos.ne', (by linarith : Bpos + 1 ≠ 0)]
            _ ≤ ((Bpos + 1) / δ) * T ^ (δ / (Bpos + 1)) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
        have hlogB : (Real.log T) ^ B ≤ ((Bpos + 1) / δ) ^ Bpos * T ^ δ := by
          have h1 : (Real.log T) ^ B ≤ (Real.log T) ^ Bpos :=
            Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left B 0)
          have h2 : (Real.log T) ^ Bpos ≤
              (((Bpos + 1) / δ) * T ^ (δ / (Bpos + 1))) ^ Bpos :=
            Real.rpow_le_rpow (by linarith) hlog_le hBpos_nn
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hT_pos.le _),
              ← Real.rpow_mul hT_pos.le] at h2
          have h3 : T ^ (δ / (Bpos + 1) * Bpos) ≤ T ^ δ := by
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            have : δ / (Bpos + 1) * Bpos = δ * (Bpos / (Bpos + 1)) := by ring
            rw [this]
            have hfrac : Bpos / (Bpos + 1) ≤ 1 := by
              rw [div_le_one (by linarith)]; linarith
            nlinarith
          exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left h3 (by positivity)))
        have hN := hC_bd σ hσ.le hσ1.le T hT2
        have hdiv : T ^ carlsonExp σ / T = T ^ (-2 * δ) := by
          conv_lhs => arg 2; rw [← Real.rpow_one T]
          rw [← Real.rpow_sub hT_pos]
          congr 1; dsimp [δ]; ring
        have hcomb : T ^ (-2 * δ) * T ^ δ = T ^ (-δ) := by
          rw [← Real.rpow_add hT_pos]; congr 1; ring
        calc (zeroN σ T : ℝ) / T
            ≤ (C * T ^ carlsonExp σ * (Real.log T) ^ B) / T :=
              div_le_div_of_nonneg_right hN hT_pos.le
          _ = C * (T ^ carlsonExp σ / T) * (Real.log T) ^ B := by ring
          _ = C * T ^ (-2 * δ) * (Real.log T) ^ B := by rw [hdiv]
          _ ≤ C * T ^ (-2 * δ) * (((Bpos + 1) / δ) ^ Bpos * T ^ δ) :=
              mul_le_mul_of_nonneg_left hlogB (by positivity)
          _ = C * ((Bpos + 1) / δ) ^ Bpos * (T ^ (-2 * δ) * T ^ δ) := by ring
          _ = C * ((Bpos + 1) / δ) ^ Bpos * T ^ (-δ) := by rw [hcomb]
  exact ⟨⟨C, hC_pos, hC_bd⟩, hUnif, hSub⟩

/-! ### Part 5: Master Theorem (`v0.175.0`) -/

/-- **Master Theorem (`v0.175.0`): `riemannZeta` Class II Cutoff Sobolev Bridge & Carlson Assembly**.
    Unconditionally bundles:
    1. General `C¹` Sobolev–Gallagher large-values cardinality bound;
    2. Exact `C¹` vertical differentiability & continuous derivative of `mollifiedCutoffRemainder`
       on every vertical line `Re(s) = σ ≠ 1`;
    3. Unconditional `riemannZeta` Class I + Class II Sobolev–Gallagher zero-layer bound;
    4. Exact Carlson two-class exponent balance (`X = T^(2σ - 1)`);
    5. Full Carlson two-class zero-density + sublinear decay assembly. -/
theorem zero_density_classII_bridge_master_v0175 :
    (∀ {f f' : ℝ → ℂ} {a b δ η : ℝ} (S : Finset ℝ),
      a ≤ b → 0 < δ → 0 < η →
      (∀ t : ℝ, HasDerivAt f (f' t) t) → Continuous f' →
      (∀ t ∈ S, a ≤ t ∧ t ≤ b) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * δ ≤ |x - y|) →
      (∀ t ∈ S, η ≤ ‖f t‖) →
      (S.card : ℝ) ≤
        (1 / η ^ 2) *
          ((3 / (2 * δ)) * (∫ u in (a - δ)..(b + δ), ‖f u‖ ^ 2) +
            δ * (∫ u in (a - δ)..(b + δ), ‖f' u‖ ^ 2))) ∧
    (∀ (X N : ℕ) {σ : ℝ}, σ ≠ 1 →
      (∀ t : ℝ, HasDerivAt (mollifiedCutoffRemainder X N σ)
        (mollifiedCutoffRemainderDeriv X N σ t) t) ∧
      Continuous (mollifiedCutoffRemainderDeriv X N σ)) ∧
    (∀ {X N : ℕ} {σ T : ℝ} (S : Finset ℝ),
      1 ≤ X → X ≤ N → 3 ≤ N → (1 : ℝ) / 2 < σ → σ < 1 → 0 ≤ T →
      (∀ t ∈ S, 0 ≤ t ∧ t ≤ T) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|) →
      (∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) →
      (S.card : ℝ) ≤
        (40 * (N : ℝ)) * Real.log (N : ℝ) *
          (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            ((X : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) +
        classIISobolevEnergy X N σ T) ∧
    (∀ {σ T : ℝ}, (1 / 2 : ℝ) ≤ σ → σ ≤ 1 → 1 ≤ T →
      let X := T ^ (2 * σ - 1)
      (1 ≤ X ∧ X ≤ T) ∧
      (T * X ^ (1 - 2 * σ) = T ^ carlsonExp σ) ∧
      ((T * X) ^ (2 * (1 - σ)) = T ^ carlsonExp σ)) ∧
    (∀ {zeroN : ℝ → ℝ → ℕ} {B₁ B₂ : ℝ},
      (∀ σ : ℝ, 1 ≤ σ → ∀ T : ℝ, zeroN σ T = 0) →
      HasCarlsonTwoClassDetectionFor zeroN B₁ B₂ →
      HasCarlsonZeroDensityFor zeroN (max B₁ B₂) ∧
      ZeroDensityEstimateFor zeroN 4 (max B₁ B₂) ∧
      ∀ σ : ℝ, (1 / 2 : ℝ) < σ →
        Tendsto (fun T : ℝ => (zeroN σ T : ℝ) / T) atTop (𝓝 0)) :=
  ⟨fun S hab hδ hη hd hc hsub hsep hdet =>
      sobolev_gallagher_largeValues_card_bound S hab hδ hη hd hc hsub hsep hdet,
   fun X N _ hσ1 =>
      ⟨mollifiedCutoffRemainder_hasDerivAt X N hσ1,
       mollifiedCutoffRemainderDeriv_continuous X N hσ1⟩,
   fun S hX hXN hN hσ_lo hσ_hi hT hsub hsep hzero =>
      zero_density_riemannZeta_classII_sobolev_bound S hX hXN hN hσ_lo hσ_hi hT hsub hsep hzero,
   fun hσ_lo hσ_hi hT =>
      carlson_exponent_optimization_v0175 hσ_lo hσ_hi hT,
   fun hright hDet =>
      carlson_two_class_assembly_v0175 hright hDet⟩

end ZeroDensityClassIIBridge
end CompleteRiemannVerification

end
/-! ============================================================================
    SECTION E: `CompleteRiemannVerification.ZeroDensityDivisorMomentBridge` (`v0.176.0`)
    Unconditional Sharp Divisor-Moment Bound & Full Carlson Class I Discharge
    ============================================================================ -/

noncomputable section
open scoped BigOperators Real
open MeasureTheory Set Filter Finset Complex Topology

namespace CompleteRiemannVerification
namespace ZeroDensityDivisorMomentBridge

/-! ### Part 1: Divisor Submultiplicativity & Harmonic Sum Bound -/

/-- **Submultiplicativity of the Divisor Function (UNCONDITIONAL)**:
    For all positive integers `a, b ≥ 1`, `d(a * b) ≤ d(a) * d(b)`. -/
theorem divisor_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hsub : (a * b).divisors ⊆
      (a.divisors ×ˢ b.divisors).image (fun p : ℕ × ℕ => p.1 * p.2) := by
    intro k hk
    rw [Nat.mem_divisors] at hk
    rcases hk with ⟨hkab, _⟩
    have hk0 : k ≠ 0 := by
      intro h
      rw [h] at hkab
      have : a * b = 0 := zero_dvd_iff.mp hkab
      exact Nat.mul_ne_zero ha0 hb0 this
    set g : ℕ := Nat.gcd k a
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hk0)
    have hgk : g ∣ k := Nat.gcd_dvd_left k a
    have hga : g ∣ a := Nat.gcd_dvd_right k a
    have hmul_k : g * (k / g) = k := Nat.mul_div_cancel' hgk
    have hmul_a : g * (a / g) = a := Nat.mul_div_cancel' hga
    have hcop : Nat.Coprime (k / g) (a / g) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hgcd_mul : g * Nat.gcd (k / g) (a / g) = g := by
        rw [← Nat.gcd_mul_left, hmul_k, hmul_a]
      exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hgcd_mul)
    have hdvd_mul : (k / g) ∣ (a / g) * b := by
      rcases hkab with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc g * ((a / g) * b) = (g * (a / g)) * b := by ring
        _ = a * b := by rw [hmul_a]
        _ = k * c := hc
        _ = (g * (k / g)) * c := by rw [hmul_k]
        _ = g * ((k / g) * c) := by ring
    have hdvd_b : (k / g) ∣ b := hcop.dvd_of_dvd_mul_left hdvd_mul
    rw [Finset.mem_image]
    refine ⟨(g, k / g), Finset.mem_product.mpr ⟨?_, ?_⟩, hmul_k⟩
    · exact Nat.mem_divisors.mpr ⟨hga, ha0⟩
    · exact Nat.mem_divisors.mpr ⟨hdvd_b, hb0⟩
  calc (a * b).divisors.card
      ≤ ((a.divisors ×ˢ b.divisors).image (fun p : ℕ × ℕ => p.1 * p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (a.divisors ×ˢ b.divisors).card := Finset.card_image_le
    _ = a.divisors.card * b.divisors.card := Finset.card_product _ _

/-- **Elementary Harmonic Sum Bound (UNCONDITIONAL)**:
    For every `N ≥ 1`, `∑_{n=1}^N 1/n ≤ 1 + log N`. -/
theorem harmonic_sum_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ((n : ℝ)⁻¹) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
      simp [Finset.mem_Icc]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert hnotmem]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1)
    have hstep : (((m + 1 : ℕ) : ℝ)⁻¹) ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      have hsub := ZeroDensityEstimate.log_div_ge_sub_div hm_pos hm1_pos
      have heq : (((m + 1 : ℕ) : ℝ) - (m : ℝ)) / ((m + 1 : ℕ) : ℝ) = (((m + 1 : ℕ) : ℝ)⁻¹) := by
        push_cast
        field_simp [hm1_pos.ne']
        ring
      rwa [heq] at hsub
    have hlog_add : Real.log (m : ℝ) + Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) =
        Real.log ((m + 1 : ℕ) : ℝ) := by
      rw [Real.log_div hm1_pos.ne' hm_pos.ne']
      ring
    linarith

/-! ### Part 2: Divisor-Convolution Square & Fourth-Power Bounds -/

/-- **General Divisor-Convolution Square Bound (UNCONDITIONAL)**:
    For any `N : ℕ` and nonnegative `f : ℕ → ℝ`:
    `∑_{n=1}^N ∑_{a ∣ n} f(a) * f(n / a) ≤ (∑_{a=1}^N f(a))²`. -/
theorem sum_divisors_mul_le (N : ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ Finset.Icc 1 N, ∑ a ∈ n.divisors, f a * f (n / a) ≤
      (∑ a ∈ Finset.Icc 1 N, f a) ^ 2 := by
  let S : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 N).sigma (fun n => n.divisors)
  let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
  have hsigma :
      ∑ n ∈ Finset.Icc 1 N, ∑ a ∈ n.divisors, f a * f (n / a) =
        ∑ p ∈ S, f (φ p).1 * f (φ p).2 :=
    (Finset.sum_sigma (Finset.Icc 1 N) (fun n => n.divisors)
      (fun p => f (φ p).1 * f (φ p).2)).symm
  have hinj : Set.InjOn φ (S : Set (Σ _ : ℕ, ℕ)) := by
    intro p hp q hq heq
    have hp' := Finset.mem_sigma.mp hp
    have hq' := Finset.mem_sigma.mp hq
    have hpdvd : p.2 ∣ p.1 := (Nat.mem_divisors.mp hp'.2).1
    have hqdvd : q.2 ∣ q.1 := (Nat.mem_divisors.mp hq'.2).1
    have h2 : p.2 = q.2 := congrArg Prod.fst heq
    have hdiv : p.1 / p.2 = q.1 / q.2 := congrArg Prod.snd heq
    have h1 : p.1 = q.1 := by
      calc p.1 = p.2 * (p.1 / p.2) := (Nat.mul_div_cancel' hpdvd).symm
        _ = q.2 * (q.1 / q.2) := by rw [hdiv, h2]
        _ = q.1 := Nat.mul_div_cancel' hqdvd
    cases p; cases q
    simp only at h1 h2
    subst h1; subst h2; rfl
  have hsub : S.image φ ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hp' := Finset.mem_sigma.mp hp
    have hn_lo : 1 ≤ p.1 := (Finset.mem_Icc.mp hp'.1).1
    have hn_hi : p.1 ≤ N := (Finset.mem_Icc.mp hp'.1).2
    have hpdvd : p.2 ∣ p.1 := (Nat.mem_divisors.mp hp'.2).1
    have ha_pos : 1 ≤ p.2 := Nat.pos_of_dvd_of_pos hpdvd (by omega)
    have ha_le : p.2 ≤ p.1 := Nat.le_of_dvd (by omega) hpdvd
    have hq_pos : 1 ≤ p.1 / p.2 := Nat.div_pos ha_le (by omega)
    have hq_le : p.1 / p.2 ≤ p.1 := Nat.div_le_self p.1 p.2
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨ha_pos, le_trans ha_le hn_hi⟩,
       Finset.mem_Icc.mpr ⟨hq_pos, le_trans hq_le hn_hi⟩⟩
  rw [hsigma]
  have himg : ∑ p ∈ S, f (φ p).1 * f (φ p).2 = ∑ q ∈ S.image φ, f q.1 * f q.2 :=
    (Finset.sum_image (f := fun q : ℕ × ℕ => f q.1 * f q.2) hinj).symm
  rw [himg]
  calc ∑ q ∈ S.image φ, f q.1 * f q.2
      ≤ ∑ q ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, f q.1 * f q.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => mul_nonneg (hf _) (hf _))
    _ = ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, f a * f b := Finset.sum_product _ _ _
    _ = (∑ a ∈ Finset.Icc 1 N, f a) * (∑ b ∈ Finset.Icc 1 N, f b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
    _ = (∑ a ∈ Finset.Icc 1 N, f a) ^ 2 := by rw [sq]

/-- **First Divisor-Weighted Dirichlet Sum Bound (UNCONDITIONAL)**:
    For every `N : ℕ` and `α : ℝ`,
    `∑_{n=1}^N d(n) · n^(-α) ≤ (∑_{a=1}^N a^(-α))²`. -/
theorem sum_divisor_div_rpow_le (N : ℕ) (α : ℝ) :
    ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) * (n : ℝ) ^ (-α) ≤
      (∑ a ∈ Finset.Icc 1 N, (a : ℝ) ^ (-α)) ^ 2 := by
  have heq :
      ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) * (n : ℝ) ^ (-α) =
        ∑ n ∈ Finset.Icc 1 N, ∑ a ∈ n.divisors, (a : ℝ) ^ (-α) * ((n / a : ℕ) : ℝ) ^ (-α) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hinner :
        ∑ a ∈ n.divisors, (a : ℝ) ^ (-α) * ((n / a : ℕ) : ℝ) ^ (-α) =
          ∑ _a ∈ n.divisors, (n : ℝ) ^ (-α) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hdvd : a ∣ n := (Nat.mem_divisors.mp ha).1
      have hmul : (a : ℝ) * ((n / a : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      rw [← Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg (n / a)), hmul]
    rw [hinner, Finset.sum_const, nsmul_eq_mul]
  rw [heq]
  exact sum_divisors_mul_le N (fun k => Real.rpow_nonneg (Nat.cast_nonneg k) (-α))

/-- **Second Divisor-Weighted Dirichlet Sum Bound (UNCONDITIONAL)**:
    For every `N : ℕ` and `α : ℝ`,
    `∑_{n=1}^N d(n)² · n^(-α) ≤ (∑_{a=1}^N a^(-α))⁴`. -/
theorem sum_divisor_sq_div_rpow_le (N : ℕ) (α : ℝ) :
    ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-α) ≤
      (∑ a ∈ Finset.Icc 1 N, (a : ℝ) ^ (-α)) ^ 4 := by
  let f : ℕ → ℝ := fun k => (k.divisors.card : ℝ) * (k : ℝ) ^ (-α)
  have hf_nn : ∀ k, 0 ≤ f k := fun k =>
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) (-α))
  have h1 :
      ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-α) ≤
        ∑ n ∈ Finset.Icc 1 N, ∑ a ∈ n.divisors, f a * f (n / a) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hsplit : (n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-α) =
        ∑ _a ∈ n.divisors, (n.divisors.card : ℝ) * (n : ℝ) ^ (-α) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hsplit]
    refine Finset.sum_le_sum fun a ha => ?_
    have hdvd : a ∣ n := (Nat.mem_divisors.mp ha).1
    have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have ha_le : a ≤ n := Nat.le_of_dvd (by omega) hdvd
    have hq1 : 1 ≤ n / a := Nat.div_pos ha_le (by omega)
    have hmul_nat : a * (n / a) = n := Nat.mul_div_cancel' hdvd
    have hdiv_le : (n.divisors.card : ℝ) ≤
        (a.divisors.card : ℝ) * ((n / a).divisors.card : ℝ) := by
      have h := divisor_mul_le ha1 hq1
      rw [hmul_nat] at h
      exact_mod_cast h
    have hpow_eq : (n : ℝ) ^ (-α) = (a : ℝ) ^ (-α) * ((n / a : ℕ) : ℝ) ^ (-α) := by
      have hmul_r : (a : ℝ) * ((n / a : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hmul_nat
      rw [← Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg (n / a)), hmul_r]
    dsimp only [f]
    calc (n.divisors.card : ℝ) * (n : ℝ) ^ (-α)
        ≤ ((a.divisors.card : ℝ) * ((n / a).divisors.card : ℝ)) * (n : ℝ) ^ (-α) :=
          mul_le_mul_of_nonneg_right hdiv_le (Real.rpow_nonneg (Nat.cast_nonneg n) (-α))
      _ = ((a.divisors.card : ℝ) * ((n / a).divisors.card : ℝ)) *
            ((a : ℝ) ^ (-α) * ((n / a : ℕ) : ℝ) ^ (-α)) := by rw [hpow_eq]
      _ = ((a.divisors.card : ℝ) * (a : ℝ) ^ (-α)) *
            (((n / a).divisors.card : ℝ) * ((n / a : ℕ) : ℝ) ^ (-α)) := by ring
  have h2 : ∑ n ∈ Finset.Icc 1 N, ∑ a ∈ n.divisors, f a * f (n / a) ≤
      (∑ a ∈ Finset.Icc 1 N, f a) ^ 2 :=
    sum_divisors_mul_le N hf_nn
  have h3 : ∑ a ∈ Finset.Icc 1 N, f a ≤ (∑ a ∈ Finset.Icc 1 N, (a : ℝ) ^ (-α)) ^ 2 :=
    sum_divisor_div_rpow_le N α
  have h3_nn : 0 ≤ ∑ a ∈ Finset.Icc 1 N, f a := Finset.sum_nonneg (fun k _ => hf_nn k)
  have h4 : (∑ a ∈ Finset.Icc 1 N, f a) ^ 2 ≤ ((∑ a ∈ Finset.Icc 1 N, (a : ℝ) ^ (-α)) ^ 2) ^ 2 :=
    pow_le_pow_left₀ h3_nn h3 2
  have hpow4 : ((∑ a ∈ Finset.Icc 1 N, (a : ℝ) ^ (-α)) ^ 2) ^ 2 =
      (∑ a ∈ Finset.Icc 1 N, (a : ℝ) ^ (-α)) ^ 4 := by ring
  linarith

/-- **Sharp Harmonic Divisor-Square Moment (UNCONDITIONAL)**:
    For every `N ≥ 1`, `∑_{n=1}^N d(n)² / n ≤ (1 + log N)⁴`. -/
theorem sum_divisor_sq_div_nat_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 / (n : ℝ) ≤
      (1 + Real.log (N : ℝ)) ^ 4 := by
  have h1 := sum_divisor_sq_div_rpow_le N 1
  have hlhs :
      ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 / (n : ℝ) =
        ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-(1 : ℝ)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hrhs_eq :
      ∑ a ∈ Finset.Icc 1 N, (a : ℝ) ^ (-(1 : ℝ)) = ∑ a ∈ Finset.Icc 1 N, ((a : ℝ)⁻¹) := by
    refine Finset.sum_congr rfl fun a _ => Real.rpow_neg_one (a : ℝ)
  rw [hlhs]
  rw [hrhs_eq] at h1
  have hharm := harmonic_sum_le_one_add_log hN
  have hharm_nn : 0 ≤ ∑ a ∈ Finset.Icc 1 N, ((a : ℝ)⁻¹) :=
    Finset.sum_nonneg (fun a _ => inv_nonneg.mpr (Nat.cast_nonneg a))
  exact le_trans h1 (pow_le_pow_left₀ hharm_nn hharm 4)

/-! ### Part 3: Sharp Uniform Tail Moment & Full Carlson Class I Discharge on `riemannZeta` -/

/-- **Sharp Uniform Tail Divisor Moment for `mollifiedTailCoeff` (UNCONDITIONAL)**:
    For every `1 ≤ X ≤ N` and **every** `σ ≥ 1/2` (no `1 / (2σ - 1)` pole and no extra
    factor of `N`!):
    `∑_{n=1}^N ‖mollifiedTailCoeff X n‖² · n^(-2σ) ≤ X^(1 - 2σ) · (1 + log N)⁴`. -/
theorem sum_mollifiedTailCoeff_sq_rpow_le {X N : ℕ} {σ : ℝ}
    (hX : 1 ≤ X) (hXN : X ≤ N) (hσ : (1 : ℝ) / 2 ≤ σ) :
    ∑ n ∈ Finset.Icc 1 N,
        ‖ZeroDensityMollifierBridge.mollifiedTailCoeff X n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) ≤
      (X : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (N : ℝ)) ^ 4 := by
  have hN1 : 1 ≤ N := le_trans hX hXN
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ‖ZeroDensityMollifierBridge.mollifiedTailCoeff X n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) ≤
        (X : ℝ) ^ (1 - 2 * σ) * ((n.divisors.card : ℝ) ^ 2 / (n : ℝ)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    by_cases hle : n ≤ X
    · rw [ZeroDensityMollifierBridge.mollifiedTailCoeff_vanish X n hle]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    · push Not at hle
      have hXn : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle.le
      have hnorm : ‖ZeroDensityMollifierBridge.mollifiedTailCoeff X n‖ ≤ (n.divisors.card : ℝ) :=
        ZeroDensityMollifierBridge.norm_mollifiedTailCoeff_le_divisor X n
      have hsq : ‖ZeroDensityMollifierBridge.mollifiedTailCoeff X n‖ ^ 2 ≤
          (n.divisors.card : ℝ) ^ 2 := by
        nlinarith [norm_nonneg (ZeroDensityMollifierBridge.mollifiedTailCoeff X n)]
      have hpow_split : (n : ℝ) ^ (-2 * σ) = (n : ℝ) ^ (1 - 2 * σ) * (n : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
        congr 1; ring
      have hpow_le : (n : ℝ) ^ (1 - 2 * σ) ≤ (X : ℝ) ^ (1 - 2 * σ) :=
        Real.rpow_le_rpow_of_nonpos hX_pos hXn (by linarith)
      rw [hpow_split]
      calc ‖ZeroDensityMollifierBridge.mollifiedTailCoeff X n‖ ^ 2 *
              ((n : ℝ) ^ (1 - 2 * σ) * (n : ℝ)⁻¹)
          ≤ (n.divisors.card : ℝ) ^ 2 * ((X : ℝ) ^ (1 - 2 * σ) * (n : ℝ)⁻¹) := by
            apply mul_le_mul hsq
            · exact mul_le_mul_of_nonneg_right hpow_le (inv_nonneg.mpr hn_pos.le)
            · positivity
            · positivity
        _ = (X : ℝ) ^ (1 - 2 * σ) * ((n.divisors.card : ℝ) ^ 2 / (n : ℝ)) := by
            rw [div_eq_mul_inv]; ring
  calc ∑ n ∈ Finset.Icc 1 N,
          ‖ZeroDensityMollifierBridge.mollifiedTailCoeff X n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)
      ≤ ∑ n ∈ Finset.Icc 1 N,
          (X : ℝ) ^ (1 - 2 * σ) * ((n.divisors.card : ℝ) ^ 2 / (n : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (X : ℝ) ^ (1 - 2 * σ) *
          ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 / (n : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (X : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (N : ℝ)) ^ 4 :=
        mul_le_mul_of_nonneg_left (sum_divisor_sq_div_nat_le hN1)
          (Real.rpow_nonneg hX_pos.le _)

/-- **Sharp Mollified-Tail Zero-Layer Bound (UNCONDITIONAL, `σ ≥ 1/2`, zero extra `N` factor)**:
    For every `1 ≤ X ≤ N`, `3 ≤ N`, `σ ≥ 1/2`, `T ≥ 0`, `η > 0`, and `(2 / log N)`-separated
    `S ⊆ [0, T]` with `η ≤ ‖mollifiedTailPoly X N σ t‖`:
    `|S| ≤ ((5 / 2) / η²) · log N · (1 + log N)⁴ · (T + 2 + 4N(1 + log N)) · X^(1 - 2σ)`. -/
theorem zero_density_mollified_zeta_tail_sharp_bound {X N : ℕ} {σ T η : ℝ}
    (S : Finset ℝ) (hX : 1 ≤ X) (hXN : X ≤ N) (hN : 3 ≤ N)
    (hσ : (1 : ℝ) / 2 ≤ σ) (hT : 0 ≤ T) (hη : 0 < η)
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|)
    (hdet : ∀ t ∈ S, η ≤ ‖ZeroDensityMollifierBridge.mollifiedTailPoly X N σ t‖) :
    (S.card : ℝ) ≤
      ((5 / 2 : ℝ) / η ^ 2) * Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 *
        (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
          (X : ℝ) ^ (1 - 2 * σ) := by
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hsum_opt := ZeroDensityEstimate.sum_dirichletPoly_separated_opt N
    (ZeroDensityMollifierBridge.mollifiedTailCoeff X) σ T S hN hT hsub hsep
  have hcard : (S.card : ℝ) * η ^ 2 ≤
      ∑ t ∈ S, ‖ZeroDensityEstimate.dirichletPoly N
        (ZeroDensityMollifierBridge.mollifiedTailCoeff X) σ t‖ ^ 2 := by
    calc (S.card : ℝ) * η ^ 2
        = ∑ _t ∈ S, η ^ 2 := by simp
      _ ≤ ∑ t ∈ S, ‖ZeroDensityEstimate.dirichletPoly N
            (ZeroDensityMollifierBridge.mollifiedTailCoeff X) σ t‖ ^ 2 := by
          refine Finset.sum_le_sum fun t ht => ?_
          have h := hdet t ht
          rw [ZeroDensityMollifierBridge.mollifiedTailPoly_eq_v0173_dirichletPoly X N σ t] at h
          nlinarith
  have hmom := sum_mollifiedTailCoeff_sq_rpow_le hX hXN hσ
  have hfactor_nn :
      0 ≤ (5 / 2 : ℝ) * Real.log (N : ℝ) *
            (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) := by
    positivity
  have hcomb : (S.card : ℝ) * η ^ 2 ≤
      (5 / 2 : ℝ) * Real.log (N : ℝ) *
        (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
          ((X : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (N : ℝ)) ^ 4) :=
    le_trans hcard (le_trans hsum_opt (mul_le_mul_of_nonneg_left hmom hfactor_nn))
  have hdiv := div_le_div_of_nonneg_right hcomb (sq_nonneg η)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hη.ne')] at hdiv
  calc (S.card : ℝ)
      ≤ ((5 / 2 : ℝ) * Real.log (N : ℝ) *
          (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            ((X : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (N : ℝ)) ^ 4)) / η ^ 2 := hdiv
    _ = ((5 / 2 : ℝ) / η ^ 2) * Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 *
          (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            (X : ℝ) ^ (1 - 2 * σ) := by ring

/-- **Sharp Unconditional `riemannZeta` Class I + Class II Layer Bound (`v0.176.0`)**:
    Holds uniformly for **all** `σ ∈ [1/2, 1)` (including `σ = 1/2`), with **zero extra
    factor of `N`** and **zero `1 / (2σ - 1)` pole**. -/
theorem zero_density_riemannZeta_sharp_classI_classII_bound {X N : ℕ} {σ T : ℝ}
    (S : Finset ℝ) (hX : 1 ≤ X) (hXN : X ≤ N) (hN : 3 ≤ N)
    (hσ_lo : (1 : ℝ) / 2 ≤ σ) (hσ_hi : σ < 1) (hT : 0 ≤ T)
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|)
    (hzero : ∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) :
    (S.card : ℝ) ≤
      10 * Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 *
        (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
          (X : ℝ) ^ (1 - 2 * σ) +
      ZeroDensityClassIIBridge.classIISobolevEnergy X N σ T := by
  classical
  set S₁ : Finset ℝ :=
    S.filter (fun t => (1 : ℝ) / 2 ≤ ‖ZeroDensityMollifierBridge.mollifiedTailPoly X N σ t‖)
  set S₂ : Finset ℝ :=
    S.filter (fun t => ¬ ((1 : ℝ) / 2 ≤ ‖ZeroDensityMollifierBridge.mollifiedTailPoly X N σ t‖))
  have hcard : (S.card : ℝ) = (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not
      (s := S)
      (p := fun t => (1 : ℝ) / 2 ≤ ‖ZeroDensityMollifierBridge.mollifiedTailPoly X N σ t‖)).symm
  have hS1 := zero_density_mollified_zeta_tail_sharp_bound (X := X) (N := N) (σ := σ) (T := T)
    (η := (1 : ℝ) / 2) S₁ hX hXN hN hσ_lo hT (by norm_num)
    (fun t ht => hsub t (Finset.mem_filter.mp ht).1)
    (fun x hx y hy hne => hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne)
    (fun t ht => (Finset.mem_filter.mp ht).2)
  have hcoef : (5 / 2 : ℝ) / ((1 : ℝ) / 2) ^ 2 = 10 := by norm_num
  rw [hcoef] at hS1
  have hS2_large : ∀ t ∈ S₂,
      (1 : ℝ) / 2 < ‖ZeroDensityClassIIBridge.mollifiedCutoffRemainder X N σ t‖ := by
    intro t ht
    have htS : t ∈ S := (Finset.mem_filter.mp ht).1
    have hlt : ‖ZeroDensityMollifierBridge.mollifiedTailPoly X N σ t‖ < (1 : ℝ) / 2 :=
      not_le.mp (Finset.mem_filter.mp ht).2
    have hnorm1 :
        ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ : ℂ) + (t : ℂ) * Complex.I)‖ = 1 :=
      (ZeroDensityMollifierBridge.mollifiedZetaRemainder_at_zero_and_holomorphic X).1 _
        (hzero t htS) |>.2
    have htri :
        ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          ‖ZeroDensityMollifierBridge.mollifiedTailPoly X N σ t‖ +
          ‖ZeroDensityClassIIBridge.mollifiedCutoffRemainder X N σ t‖ := by
      have heq :
          ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ : ℂ) + (t : ℂ) * Complex.I) =
            ZeroDensityMollifierBridge.mollifiedTailPoly X N σ t +
            ZeroDensityClassIIBridge.mollifiedCutoffRemainder X N σ t := by
        unfold ZeroDensityClassIIBridge.mollifiedCutoffRemainder; ring
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    linarith
  have hS2 := ZeroDensityClassIIBridge.zero_density_classII_sobolev_card_bound S₂ hN
    (ne_of_lt hσ_hi) hT
    (fun t ht => hsub t (Finset.mem_filter.mp ht).1)
    (fun x hx y hy hne => hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne)
    hS2_large
  linarith

/-- **UNCONDITIONAL CARLSON CLASS I DISCHARGE ON `riemannZeta` (`v0.176.0`)**:
    For every `1 ≤ X ≤ N`, `3 ≤ N`, `(N : ℝ) ≤ T`, `σ ∈ [1/2, 1)`, and every
    `(2 / log N)`-separated finite set `S ⊆ [0, T]` of zeros of `riemannZeta` on `Re(s) = σ`:
    `|S| ≤ 1600 · T · X^(1 - 2σ) · (log T)⁶ + classIISobolevEnergy X N σ T`.
    This completely discharges the Class I term `C₁ · T · X^(1 - 2σ) · (log T)^B₁`
    (with explicit `C₁ = 1600`, `B₁ = 6`) of `HasCarlsonTwoClassDetection` directly on
    `riemannZeta`! -/
theorem zero_density_riemannZeta_carlson_classI_discharged {X N : ℕ} {σ T : ℝ}
    (S : Finset ℝ) (hX : 1 ≤ X) (hXN : X ≤ N) (hN : 3 ≤ N) (hNT : (N : ℝ) ≤ T)
    (hσ_lo : (1 : ℝ) / 2 ≤ σ) (hσ_hi : σ < 1)
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|)
    (hzero : ∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) :
    (S.card : ℝ) ≤
      1600 * T * (X : ℝ) ^ (1 - 2 * σ) * (Real.log T) ^ (6 : ℕ) +
      ZeroDensityClassIIBridge.classIISobolevEnergy X N σ T := by
  have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hT_ge3 : (3 : ℝ) ≤ T := le_trans hN_ge3 hNT
  have hT_nn : 0 ≤ T := by linarith
  have hbase := zero_density_riemannZeta_sharp_classI_classII_bound S hX hXN hN
    hσ_lo hσ_hi hT_nn hsub hsep hzero
  have hlogT_gt1 : 1 < Real.log T := by
    have he_lt_T : Real.exp 1 < T := lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num)) hT_ge3
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log T := Real.log_lt_log (Real.exp_pos 1) he_lt_T
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log T := Real.log_le_log (by linarith) hNT
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hlogT_nn : 0 ≤ Real.log T := by linarith
  have h1logN_le : 1 + Real.log (N : ℝ) ≤ 2 * Real.log T := by linarith
  have h1logN4 : (1 + Real.log (N : ℝ)) ^ 4 ≤ 16 * (Real.log T) ^ 4 := by
    have h := pow_le_pow_left₀ (by linarith) h1logN_le 4
    calc (1 + Real.log (N : ℝ)) ^ 4 ≤ (2 * Real.log T) ^ 4 := h
      _ = 16 * (Real.log T) ^ 4 := by ring
  have hTterm : T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ≤ 10 * T * Real.log T := by
    have h4N : 4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ≤ 4 * T * (2 * Real.log T) := by
      have h1 : 4 * (N : ℝ) ≤ 4 * T := by linarith
      exact mul_le_mul h1 h1logN_le (by linarith) (by linarith)
    nlinarith
  have hXpow_nn : 0 ≤ (X : ℝ) ^ (1 - 2 * σ) := Real.rpow_nonneg (Nat.cast_nonneg X) _
  have hClassI_le :
      10 * Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 *
          (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            (X : ℝ) ^ (1 - 2 * σ) ≤
        1600 * T * (X : ℝ) ^ (1 - 2 * σ) * (Real.log T) ^ (6 : ℕ) := by
    have hprod1 :
        10 * Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 ≤
          10 * Real.log T * (16 * (Real.log T) ^ 4) := by
      have hA : 10 * Real.log (N : ℝ) ≤ 10 * Real.log T := by linarith
      exact mul_le_mul hA h1logN4 (by positivity) (by positivity)
    have hprod2 :
        10 * Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 *
            (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) ≤
          (10 * Real.log T * (16 * (Real.log T) ^ 4)) * (10 * T * Real.log T) :=
      mul_le_mul hprod1 hTterm (by positivity) (by positivity)
    have hprod3 := mul_le_mul_of_nonneg_right hprod2 hXpow_nn
    have hrhs :
        (10 * Real.log T * (16 * (Real.log T) ^ 4)) * (10 * T * Real.log T) *
            (X : ℝ) ^ (1 - 2 * σ) =
          1600 * T * (X : ℝ) ^ (1 - 2 * σ) * (Real.log T) ^ (6 : ℕ) := by ring
    rwa [hrhs] at hprod3
  linarith

/-! ### Part 4: Master Theorem (`v0.176.0`) -/

/-- **Master Theorem (`v0.176.0`): Sharp Divisor-Moment Bridge & Unconditional Carlson Class I Discharge**.
    Unconditionally bundles:
    1. Divisor submultiplicativity `d(a * b) ≤ d(a) * d(b)`;
    2. Sharp harmonic divisor-square moment `∑_{n=1}^N d(n)² / n ≤ (1 + log N)⁴`;
    3. Sharp uniform tail moment `∑_{n=1}^N ‖a_X(n)‖² n^(-2σ) ≤ X^(1 - 2σ) · (1 + log N)⁴` (`σ ≥ 1/2`);
    4. Full unconditional Carlson Class I discharge directly on `riemannZeta`:
       `|S| ≤ 1600 · T · X^(1 - 2σ) · (log T)⁶ + classIISobolevEnergy X N σ T`. -/
theorem zero_density_divisor_moment_bridge_master_v0176 :
    (∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → (a * b).divisors.card ≤ a.divisors.card * b.divisors.card) ∧
    (∀ {N : ℕ}, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 / (n : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 4) ∧
    (∀ {X N : ℕ} {σ : ℝ}, 1 ≤ X → X ≤ N → (1 : ℝ) / 2 ≤ σ →
      ∑ n ∈ Finset.Icc 1 N,
          ‖ZeroDensityMollifierBridge.mollifiedTailCoeff X n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) ≤
        (X : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (N : ℝ)) ^ 4) ∧
    (∀ {X N : ℕ} {σ T : ℝ} (S : Finset ℝ),
      1 ≤ X → X ≤ N → 3 ≤ N → (N : ℝ) ≤ T → (1 : ℝ) / 2 ≤ σ → σ < 1 →
      (∀ t ∈ S, 0 ≤ t ∧ t ≤ T) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|) →
      (∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) →
      (S.card : ℝ) ≤
        1600 * T * (X : ℝ) ^ (1 - 2 * σ) * (Real.log T) ^ (6 : ℕ) +
        ZeroDensityClassIIBridge.classIISobolevEnergy X N σ T) :=
  ⟨fun ha hb => divisor_mul_le ha hb,
   fun hN => sum_divisor_sq_div_nat_le hN,
   fun hX hXN hσ => sum_mollifiedTailCoeff_sq_rpow_le hX hXN hσ,
   fun S hX hXN hN hNT hσ_lo hσ_hi hsub hsep hzero =>
     zero_density_riemannZeta_carlson_classI_discharged S hX hXN hN hNT hσ_lo hσ_hi hsub hsep hzero⟩

end ZeroDensityDivisorMomentBridge
end CompleteRiemannVerification

end
/-! ============================================================================
    SECTION F: `CompleteRiemannVerification.ZeroDensityClassIIContourBridge` (`v0.177.0`)
    Unconditional Class II Tail Decoupling, Pure Mollified-Zeta H¹ Sobolev Bound,
    Hadamard/Gabriel Convexity Interpolation & Integer-Floor Carlson Balance
    ============================================================================ -/

noncomputable section
open scoped BigOperators Real
open MeasureTheory Set Filter Finset Complex Topology

namespace CompleteRiemannVerification
namespace ZeroDensityClassIIContourBridge

/-! ### Part 1: Pure Mollified-Zeta `H¹` Sobolev Energy & Unconditional Tail Decoupling -/

/-- Pure mollified-zeta `H¹` Sobolev energy on `[-1 / log N, T + 1 / log N]`,
    completely free of the finite tail polynomial `P_{X,N}`. -/
noncomputable def zetaMollifierSobolevEnergy (X N : ℕ) (σ T : ℝ) : ℝ :=
  12 * Real.log (N : ℝ) *
      (∫ u in (-(1 / Real.log (N : ℝ)))..(T + 1 / Real.log (N : ℝ)),
        ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) +
    (8 / Real.log (N : ℝ)) *
      (∫ u in (-(1 / Real.log (N : ℝ)))..(T + 1 / Real.log (N : ℝ)),
        ‖deriv (ZeroDensityMollifierBridge.mollifiedZetaRemainder X)
            ((σ : ℂ) + (u : ℂ) * Complex.I) * Complex.I‖ ^ 2)

/-- Elementary squared-norm parallelogram bound `‖z - w‖² ≤ 2‖z‖² + 2‖w‖²`. -/
private lemma norm_sub_sq_le_two_mul (z w : ℂ) :
    ‖z - w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have htri : ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
  have hsq : 0 ≤ (‖z‖ - ‖w‖) ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg (z - w), norm_nonneg z, norm_nonneg w]

/-- **Unconditional Class II Tail Decoupling (`classIISobolevEnergy_le_zeta_plus_tail`)**:
    Decouples `classIISobolevEnergy X N σ T` into `zetaMollifierSobolevEnergy X N σ T`
    plus the exact sharp Class I tail-energy bound (zero `P_{X,N}` remaining in Class II!). -/
theorem classIISobolevEnergy_le_zeta_plus_tail {X N : ℕ} {σ T : ℝ}
    (hX : 1 ≤ X) (hXN : X ≤ N) (hN : 3 ≤ N)
    (hσ_lo : (1 : ℝ) / 2 ≤ σ) (hσ1 : σ ≠ 1) (hT : 0 ≤ T) :
    ZeroDensityClassIIBridge.classIISobolevEnergy X N σ T ≤
      zetaMollifierSobolevEnergy X N σ T +
      20 * Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 *
        (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
          (X : ℝ) ^ (1 - 2 * σ) := by
  have hN1 : 1 ≤ N := by omega
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have he3 : Real.exp 1 < (3 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
    have h3N : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have he_lt_N : Real.exp 1 < (N : ℝ) := lt_of_lt_of_le he3 h3N
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (N : ℝ) := Real.log_lt_log (Real.exp_pos 1) he_lt_N
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  set δ : ℝ := 1 / Real.log (N : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by
    dsimp [δ]; rw [div_le_one hlogN_pos]; linarith
  have hab : -δ ≤ T + δ := by linarith
  -- Continuity of all six squared-norm integrands on `ℝ`
  have hcont_R : Continuous (ZeroDensityClassIIBridge.mollifiedCutoffRemainder X N σ) :=
    continuous_iff_continuousAt.mpr fun t =>
      (ZeroDensityClassIIBridge.mollifiedCutoffRemainder_hasDerivAt X N hσ1 t).continuousAt
  have hcont_R' : Continuous (ZeroDensityClassIIBridge.mollifiedCutoffRemainderDeriv X N σ) :=
    ZeroDensityClassIIBridge.mollifiedCutoffRemainderDeriv_continuous X N hσ1
  have hdiffOn :
      DifferentiableOn ℂ (ZeroDensityMollifierBridge.mollifiedZetaRemainder X) {s : ℂ | s ≠ 1} :=
    (ZeroDensityMollifierBridge.mollifiedZetaRemainder_at_zero_and_holomorphic X).2.1
  have hcont_fX : Continuous (fun u : ℝ =>
      ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ : ℂ) + (u : ℂ) * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hs1 : ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 :=
      ZeroDensityClassIIBridge.vertical_line_ne_one hσ1 t
    have h_an := hdiffOn.analyticAt (isOpen_ne.mem_nhds hs1)
    have hγ_cont : ContinuousAt (fun u : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) t :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    exact h_an.differentiableAt.continuousAt.comp
      (f := fun u : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) hγ_cont
  have hcont_fX' : Continuous (fun u : ℝ =>
      deriv (ZeroDensityMollifierBridge.mollifiedZetaRemainder X)
        ((σ : ℂ) + (u : ℂ) * Complex.I) * Complex.I) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hs1 : ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 :=
      ZeroDensityClassIIBridge.vertical_line_ne_one hσ1 t
    have h_an := hdiffOn.analyticAt (isOpen_ne.mem_nhds hs1)
    have h_dcont := h_an.deriv.differentiableAt.continuousAt
    have hγ_cont : ContinuousAt (fun u : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) t :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    have hcomp :
        ContinuousAt
          (fun u : ℝ =>
            deriv (ZeroDensityMollifierBridge.mollifiedZetaRemainder X)
              ((σ : ℂ) + (u : ℂ) * Complex.I)) t :=
      h_dcont.comp (f := fun u : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) hγ_cont
    exact hcomp.mul continuousAt_const
  let a := ZeroDensityMollifierBridge.mollifiedTailCoeff X
  let a' : ℕ → ℂ := fun n => -Complex.I * ((Real.log n : ℝ) : ℂ) * a n
  have hcont_P : Continuous (ZeroDensityEstimate.dirichletPoly N a σ) :=
    continuous_iff_continuousAt.mpr fun t =>
      (ZeroDensityEstimate.dirichletPoly_hasDerivAt N a σ t).continuousAt
  have hcont_P' : Continuous (ZeroDensityEstimate.dirichletPoly N a' σ) :=
    continuous_iff_continuousAt.mpr fun t =>
      (ZeroDensityEstimate.dirichletPoly_hasDerivAt N a' σ t).continuousAt
  -- Step 1: Integral split for `‖R_{X,N}‖²`
  have hint_R :
      (∫ u in (-δ)..(T + δ), ‖ZeroDensityClassIIBridge.mollifiedCutoffRemainder X N σ u‖ ^ 2) ≤
        2 * (∫ u in (-δ)..(T + δ),
              ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) +
        2 * (∫ u in (-δ)..(T + δ), ‖ZeroDensityEstimate.dirichletPoly N a σ u‖ ^ 2) := by
    have hi1 : IntervalIntegrable (fun u : ℝ => ‖ZeroDensityClassIIBridge.mollifiedCutoffRemainder X N σ u‖ ^ 2)
        MeasureTheory.volume (-δ) (T + δ) :=
      ((continuous_norm.comp hcont_R).pow 2).intervalIntegrable (-δ) (T + δ)
    have hi2a : IntervalIntegrable (fun u : ℝ =>
        2 * ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2)
        MeasureTheory.volume (-δ) (T + δ) :=
      (continuous_const.mul ((continuous_norm.comp hcont_fX).pow 2)).intervalIntegrable (-δ) (T + δ)
    have hi2b : IntervalIntegrable (fun u : ℝ =>
        2 * ‖ZeroDensityEstimate.dirichletPoly N a σ u‖ ^ 2)
        MeasureTheory.volume (-δ) (T + δ) :=
      (continuous_const.mul ((continuous_norm.comp hcont_P).pow 2)).intervalIntegrable (-δ) (T + δ)
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab hi1 (hi2a.add hi2b)
      (fun u _ => by
        unfold ZeroDensityClassIIBridge.mollifiedCutoffRemainder
        rw [ZeroDensityMollifierBridge.mollifiedTailPoly_eq_v0173_dirichletPoly X N σ u]
        exact norm_sub_sq_le_two_mul _ _)
    have hadd := intervalIntegral.integral_add (μ := MeasureTheory.volume) hi2a hi2b
    rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    exact hmono
  -- Step 2: Integral split for `‖R'_{X,N}‖²`
  have hint_R' :
      (∫ u in (-δ)..(T + δ), ‖ZeroDensityClassIIBridge.mollifiedCutoffRemainderDeriv X N σ u‖ ^ 2) ≤
        2 * (∫ u in (-δ)..(T + δ),
              ‖deriv (ZeroDensityMollifierBridge.mollifiedZetaRemainder X)
                ((σ : ℂ) + (u : ℂ) * Complex.I) * Complex.I‖ ^ 2) +
        2 * (∫ u in (-δ)..(T + δ), ‖ZeroDensityEstimate.dirichletPoly N a' σ u‖ ^ 2) := by
    have hi1 : IntervalIntegrable (fun u : ℝ => ‖ZeroDensityClassIIBridge.mollifiedCutoffRemainderDeriv X N σ u‖ ^ 2)
        MeasureTheory.volume (-δ) (T + δ) :=
      ((continuous_norm.comp hcont_R').pow 2).intervalIntegrable (-δ) (T + δ)
    have hi2a : IntervalIntegrable (fun u : ℝ =>
        2 * ‖deriv (ZeroDensityMollifierBridge.mollifiedZetaRemainder X)
              ((σ : ℂ) + (u : ℂ) * Complex.I) * Complex.I‖ ^ 2)
        MeasureTheory.volume (-δ) (T + δ) :=
      (continuous_const.mul ((continuous_norm.comp hcont_fX').pow 2)).intervalIntegrable (-δ) (T + δ)
    have hi2b : IntervalIntegrable (fun u : ℝ =>
        2 * ‖ZeroDensityEstimate.dirichletPoly N a' σ u‖ ^ 2)
        MeasureTheory.volume (-δ) (T + δ) :=
      (continuous_const.mul ((continuous_norm.comp hcont_P').pow 2)).intervalIntegrable (-δ) (T + δ)
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab hi1 (hi2a.add hi2b)
      (fun u _ => by
        unfold ZeroDensityClassIIBridge.mollifiedCutoffRemainderDeriv
        exact norm_sub_sq_le_two_mul _ _)
    have hadd := intervalIntegral.integral_add (μ := MeasureTheory.volume) hi2a hi2b
    rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    exact hmono
  -- Step 3: Continuous MVT + v0.176.0 sharp divisor moment for `P` and `P'`
  have hmvt_P := ZeroDensityEstimate.dirichletPoly_mean_value_on_interval N a σ (-δ) (T + δ) hN1 hab
  have hmvt_P' := ZeroDensityEstimate.dirichletPoly_mean_value_on_interval N a' σ (-δ) (T + δ) hN1 hab
  have hlen : (T + δ) - (-δ) ≤ T + 2 := by linarith
  have hmom := ZeroDensityDivisorMomentBridge.sum_mollifiedTailCoeff_sq_rpow_le hX hXN hσ_lo
  have hmom_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) :=
    Finset.sum_nonneg fun n _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have henergy_P' :
      ∑ n ∈ Finset.Icc 1 N, ‖a' n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) ≤
        (Real.log (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnN)
    have hna' : ‖a' n‖ = Real.log (n : ℝ) * ‖a n‖ := by
      dsimp only [a']
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hlog_nn]
    rw [hna', mul_pow]
    have hsq_le : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have hfac_nn : 0 ≤ ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) :=
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    calc (Real.log (n : ℝ)) ^ 2 * ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)
        = (Real.log (n : ℝ)) ^ 2 * (‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) := by ring
      _ ≤ (Real.log (N : ℝ)) ^ 2 * (‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) :=
          mul_le_mul_of_nonneg_right hsq_le hfac_nn
  set M : ℝ := T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hP_bd :
      (∫ u in (-δ)..(T + δ), ‖ZeroDensityEstimate.dirichletPoly N a σ u‖ ^ 2) ≤
        M * ((X : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (N : ℝ)) ^ 4) := by
    have h1 : ((T + δ) - (-δ) + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) ≤ M := by
      dsimp [M]; linarith
    exact le_trans hmvt_P (le_trans (mul_le_mul_of_nonneg_right h1 hmom_nn)
      (mul_le_mul_of_nonneg_left hmom hM_nn))
  have hP'_bd :
      (∫ u in (-δ)..(T + δ), ‖ZeroDensityEstimate.dirichletPoly N a' σ u‖ ^ 2) ≤
        M * ((Real.log (N : ℝ)) ^ 2 * ((X : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (N : ℝ)) ^ 4)) := by
    have h1 : ((T + δ) - (-δ) + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) ≤ M := by
      dsimp [M]; linarith
    have he_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a' n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) :=
      Finset.sum_nonneg fun n _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    exact le_trans hmvt_P' (le_trans (mul_le_mul_of_nonneg_right h1 he_nn)
      (mul_le_mul_of_nonneg_left (le_trans henergy_P'
        (mul_le_mul_of_nonneg_left hmom (sq_nonneg _))) hM_nn))
  -- Step 4: Combine into `classIISobolevEnergy`
  unfold ZeroDensityClassIIBridge.classIISobolevEnergy zetaMollifierSobolevEnergy
  have hterm1 :
      6 * Real.log (N : ℝ) *
          (∫ u in (-δ)..(T + δ), ‖ZeroDensityClassIIBridge.mollifiedCutoffRemainder X N σ u‖ ^ 2) ≤
        12 * Real.log (N : ℝ) *
            (∫ u in (-δ)..(T + δ),
              ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) +
        12 * Real.log (N : ℝ) * (M * ((X : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (N : ℝ)) ^ 4)) := by
    have h1 := mul_le_mul_of_nonneg_left hint_R (by positivity : (0 : ℝ) ≤ 6 * Real.log (N : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hP_bd (by positivity : (0 : ℝ) ≤ 12 * Real.log (N : ℝ))
    linarith
  have hterm2 :
      (4 / Real.log (N : ℝ)) *
          (∫ u in (-δ)..(T + δ), ‖ZeroDensityClassIIBridge.mollifiedCutoffRemainderDeriv X N σ u‖ ^ 2) ≤
        (8 / Real.log (N : ℝ)) *
            (∫ u in (-δ)..(T + δ),
              ‖deriv (ZeroDensityMollifierBridge.mollifiedZetaRemainder X)
                ((σ : ℂ) + (u : ℂ) * Complex.I) * Complex.I‖ ^ 2) +
        8 * Real.log (N : ℝ) * (M * ((X : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (N : ℝ)) ^ 4)) := by
    have h1 := mul_le_mul_of_nonneg_left hint_R' (by positivity : (0 : ℝ) ≤ 4 / Real.log (N : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hP'_bd (by positivity : (0 : ℝ) ≤ 8 / Real.log (N : ℝ))
    have hdist :
        (4 / Real.log (N : ℝ)) *
            ((2 * (∫ u in (-δ)..(T + δ),
                ‖deriv (ZeroDensityMollifierBridge.mollifiedZetaRemainder X)
                  ((σ : ℂ) + (u : ℂ) * Complex.I) * Complex.I‖ ^ 2)) +
              2 * (∫ u in (-δ)..(T + δ), ‖ZeroDensityEstimate.dirichletPoly N a' σ u‖ ^ 2)) =
          (8 / Real.log (N : ℝ)) *
              (∫ u in (-δ)..(T + δ),
                ‖deriv (ZeroDensityMollifierBridge.mollifiedZetaRemainder X)
                  ((σ : ℂ) + (u : ℂ) * Complex.I) * Complex.I‖ ^ 2) +
          (8 / Real.log (N : ℝ)) *
              (∫ u in (-δ)..(T + δ), ‖ZeroDensityEstimate.dirichletPoly N a' σ u‖ ^ 2) := by ring
    rw [hdist] at h1
    have hcancel :
        (8 / Real.log (N : ℝ)) *
            (M * ((Real.log (N : ℝ)) ^ 2 * ((X : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (N : ℝ)) ^ 4))) =
          8 * Real.log (N : ℝ) * (M * ((X : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (N : ℝ)) ^ 4)) := by
      field_simp [hlogN_pos.ne']
    rw [hcancel] at h2
    linarith
  have hsum_alg :
      12 * Real.log (N : ℝ) * (M * ((X : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (N : ℝ)) ^ 4)) +
        8 * Real.log (N : ℝ) * (M * ((X : ℝ) ^ (1 - 2 * σ) * (1 + Real.log (N : ℝ)) ^ 4)) =
      20 * Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 * M * (X : ℝ) ^ (1 - 2 * σ) := by ring
  change 6 * Real.log (N : ℝ) *
      (∫ u in (-δ)..(T + δ), ‖ZeroDensityClassIIBridge.mollifiedCutoffRemainder X N σ u‖ ^ 2) +
    (4 / Real.log (N : ℝ)) *
      (∫ u in (-δ)..(T + δ), ‖ZeroDensityClassIIBridge.mollifiedCutoffRemainderDeriv X N σ u‖ ^ 2) ≤
    (12 * Real.log (N : ℝ) *
        (∫ u in (-δ)..(T + δ),
          ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) +
      (8 / Real.log (N : ℝ)) *
        (∫ u in (-δ)..(T + δ),
          ‖deriv (ZeroDensityMollifierBridge.mollifiedZetaRemainder X)
              ((σ : ℂ) + (u : ℂ) * Complex.I) * Complex.I‖ ^ 2)) +
    20 * Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 * M * (X : ℝ) ^ (1 - 2 * σ)
  linarith

/-- **UNCONDITIONAL Pure Mollified-Zeta `H¹` Sobolev Zero-Layer Bound on `riemannZeta` (`v0.177.0`)**:
    For every `1 ≤ X ≤ N`, `3 ≤ N`, `(N : ℝ) ≤ T`, `σ ∈ [1/2, 1)`, and `(2 / log N)`-separated
    zero layer `S ⊆ [0, T]` of `riemannZeta` on `Re(s) = σ`:
    `|S| ≤ 4800 · T · X^(1 - 2σ) · (log T)⁶ + zetaMollifierSobolevEnergy X N σ T`.
    The finite tail polynomial `P_{X,N}` is **completely eliminated** from Class II! -/
theorem zero_density_riemannZeta_pure_zeta_sobolev_bound {X N : ℕ} {σ T : ℝ}
    (S : Finset ℝ) (hX : 1 ≤ X) (hXN : X ≤ N) (hN : 3 ≤ N) (hNT : (N : ℝ) ≤ T)
    (hσ_lo : (1 : ℝ) / 2 ≤ σ) (hσ_hi : σ < 1)
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|)
    (hzero : ∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) :
    (S.card : ℝ) ≤
      4800 * T * (X : ℝ) ^ (1 - 2 * σ) * (Real.log T) ^ (6 : ℕ) +
      zetaMollifierSobolevEnergy X N σ T := by
  have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hT_ge3 : (3 : ℝ) ≤ T := le_trans hN_ge3 hNT
  have hT_nn : 0 ≤ T := by linarith
  have hbase := ZeroDensityDivisorMomentBridge.zero_density_riemannZeta_sharp_classI_classII_bound
    S hX hXN hN hσ_lo hσ_hi hT_nn hsub hsep hzero
  have hdec := classIISobolevEnergy_le_zeta_plus_tail hX hXN hN hσ_lo (ne_of_lt hσ_hi) hT_nn
  have hlogT_gt1 : 1 < Real.log T := by
    have he_lt_T : Real.exp 1 < T := lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num)) hT_ge3
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log T := Real.log_lt_log (Real.exp_pos 1) he_lt_T
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log T := Real.log_le_log (by linarith) hNT
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hlogT_nn : 0 ≤ Real.log T := by linarith
  have h1logN_le : 1 + Real.log (N : ℝ) ≤ 2 * Real.log T := by linarith
  have h1logN4 : (1 + Real.log (N : ℝ)) ^ 4 ≤ 16 * (Real.log T) ^ 4 := by
    have h := pow_le_pow_left₀ (by linarith) h1logN_le 4
    calc (1 + Real.log (N : ℝ)) ^ 4 ≤ (2 * Real.log T) ^ 4 := h
      _ = 16 * (Real.log T) ^ 4 := by ring
  have hTterm : T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ≤ 10 * T * Real.log T := by
    have h4N : 4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ≤ 4 * T * (2 * Real.log T) :=
      mul_le_mul (by linarith) h1logN_le (by linarith) (by linarith)
    nlinarith
  have hXpow_nn : 0 ≤ (X : ℝ) ^ (1 - 2 * σ) := Real.rpow_nonneg (Nat.cast_nonneg X) _
  have h30_le :
      30 * Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 *
          (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            (X : ℝ) ^ (1 - 2 * σ) ≤
        4800 * T * (X : ℝ) ^ (1 - 2 * σ) * (Real.log T) ^ (6 : ℕ) := by
    have hprod1 :
        30 * Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 ≤
          30 * Real.log T * (16 * (Real.log T) ^ 4) :=
      mul_le_mul (by linarith) h1logN4 (by positivity) (by positivity)
    have hprod2 :
        30 * Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 *
            (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) ≤
          (30 * Real.log T * (16 * (Real.log T) ^ 4)) * (10 * T * Real.log T) :=
      mul_le_mul hprod1 hTterm (by positivity) (by positivity)
    have hprod3 := mul_le_mul_of_nonneg_right hprod2 hXpow_nn
    have hrhs :
        (30 * Real.log T * (16 * (Real.log T) ^ 4)) * (10 * T * Real.log T) *
            (X : ℝ) ^ (1 - 2 * σ) =
          4800 * T * (X : ℝ) ^ (1 - 2 * σ) * (Real.log T) ^ (6 : ℕ) := by ring
    rwa [hrhs] at hprod3
  linarith

/-! ### Part 2: Hadamard/Gabriel Convexity Interpolation & Integer-Floor Carlson Balance -/

/-- **Hadamard / Gabriel `L²`-Convexity Interpolation for Class II (UNCONDITIONAL)**:
    If an energy `E` on `Re(s) = σ ∈ [1/2, 1]` interpolates log-convexly between
    `M_{1/2} ≤ C₀ · (T · X) · (log T)^B₀` (critical line `σ = 1/2`) and
    `M₁ ≤ C₁ · (log T)^B₁` (right edge `σ = 1`), then
    `E ≤ max C₀ C₁ · (T · X)^(2(1 - σ)) · (log T)^(max B₀ B₁)`. -/
theorem carlson_classII_convexity_interpolation
    {E M_half M_one C₀ C₁ B₀ B₁ σ T X : ℝ}
    (hσ_lo : (1 : ℝ) / 2 ≤ σ) (hσ_hi : σ ≤ 1)
    (hT : 3 ≤ T) (hX : 1 ≤ X) (hC₀ : 0 < C₀) (_hC₁ : 0 < C₁)
    (hM0_nn : 0 ≤ M_half) (hM1_nn : 0 ≤ M_one)
    (hconv : E ≤ M_half ^ (2 * (1 - σ)) * M_one ^ (2 * σ - 1))
    (hM0 : M_half ≤ C₀ * (T * X) * (Real.log T) ^ B₀)
    (hM1 : M_one ≤ C₁ * (Real.log T) ^ B₁) :
    E ≤ max C₀ C₁ * (T * X) ^ (2 * (1 - σ)) * (Real.log T) ^ (max B₀ B₁) := by
  set θ : ℝ := 2 * (1 - σ)
  have hθ_nn : 0 ≤ θ := by dsimp [θ]; linarith
  have h1θ_nn : 0 ≤ 2 * σ - 1 := by linarith
  have hθ_sum : θ + (2 * σ - 1) = 1 := by dsimp [θ]; ring
  set C : ℝ := max C₀ C₁
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  set B : ℝ := max B₀ B₁
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have he_lt_T : Real.exp 1 < T := lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num)) hT
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T := (Real.log_lt_log (Real.exp_pos 1) he_lt_T).le
  have hlogT_pos : 0 < Real.log T := by linarith
  have hTX_pos : 0 < T * X := by positivity
  have hlog0 : (Real.log T) ^ B₀ ≤ (Real.log T) ^ B :=
    Real.rpow_le_rpow_of_exponent_le hlogT_ge1 (le_max_left _ _)
  have hlog1 : (Real.log T) ^ B₁ ≤ (Real.log T) ^ B :=
    Real.rpow_le_rpow_of_exponent_le hlogT_ge1 (le_max_right _ _)
  have hM0' : M_half ≤ C * (T * X) * (Real.log T) ^ B := by
    calc M_half ≤ C₀ * (T * X) * (Real.log T) ^ B₀ := hM0
      _ ≤ C * (T * X) * (Real.log T) ^ B := by
          have h1 : C₀ * (T * X) ≤ C * (T * X) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hTX_pos.le
          exact mul_le_mul h1 hlog0 (Real.rpow_nonneg hlogT_pos.le _) (by positivity)
  have hM1' : M_one ≤ C * (Real.log T) ^ B := by
    calc M_one ≤ C₁ * (Real.log T) ^ B₁ := hM1
      _ ≤ C * (Real.log T) ^ B :=
          mul_le_mul (le_max_right _ _) hlog1 (Real.rpow_nonneg hlogT_pos.le _) hC_pos.le
  have hpow0 : M_half ^ θ ≤ (C * (T * X) * (Real.log T) ^ B) ^ θ :=
    Real.rpow_le_rpow hM0_nn hM0' hθ_nn
  have hpow1 : M_one ^ (2 * σ - 1) ≤ (C * (Real.log T) ^ B) ^ (2 * σ - 1) :=
    Real.rpow_le_rpow hM1_nn hM1' h1θ_nn
  have hprod :
      M_half ^ θ * M_one ^ (2 * σ - 1) ≤
        (C * (T * X) * (Real.log T) ^ B) ^ θ * (C * (Real.log T) ^ B) ^ (2 * σ - 1) :=
    mul_le_mul hpow0 hpow1 (Real.rpow_nonneg hM1_nn _) (Real.rpow_nonneg (by positivity) _)
  have hsplit :
      (C * (T * X) * (Real.log T) ^ B) ^ θ * (C * (Real.log T) ^ B) ^ (2 * σ - 1) =
        C * (T * X) ^ θ * (Real.log T) ^ B := by
    have hlogB_pos : 0 < (Real.log T) ^ B := Real.rpow_pos_of_pos hlogT_pos B
    have hA : (C * (T * X) * (Real.log T) ^ B) ^ θ =
        (C * (Real.log T) ^ B) ^ θ * (T * X) ^ θ := by
      rw [show C * (T * X) * (Real.log T) ^ B = (C * (Real.log T) ^ B) * (T * X) by ring]
      exact Real.mul_rpow (by positivity) hTX_pos.le
    rw [hA]
    calc (C * (Real.log T) ^ B) ^ θ * (T * X) ^ θ * (C * (Real.log T) ^ B) ^ (2 * σ - 1)
        = ((C * (Real.log T) ^ B) ^ θ * (C * (Real.log T) ^ B) ^ (2 * σ - 1)) * (T * X) ^ θ := by ring
      _ = (C * (Real.log T) ^ B) ^ (θ + (2 * σ - 1)) * (T * X) ^ θ := by
          rw [← Real.rpow_add (by positivity : 0 < C * (Real.log T) ^ B)]
      _ = (C * (Real.log T) ^ B) ^ (1 : ℝ) * (T * X) ^ θ := by rw [hθ_sum]
      _ = C * (T * X) ^ θ * (Real.log T) ^ B := by rw [Real.rpow_one]; ring
  exact le_trans hconv (le_trans hprod (le_of_eq hsplit))

/-- **Exact Integer-Floor Carlson Parameter Balance (UNCONDITIONAL)**:
    For every `T ≥ 3` and `σ ∈ [1/2, 1)`, choosing the integer truncations `N = ⌊T⌋₊` and
    `X = ⌊T^(2σ - 1)⌋₊` satisfies `1 ≤ X ≤ N`, `3 ≤ N`, `(N : ℝ) ≤ T`, and balances
    both Class I and Class II to the exact Carlson exponent `4σ(1 - σ)`:
    1. `T · (X : ℝ)^(1 - 2σ) ≤ 2 · T^(4σ(1 - σ))`;
    2. `(T · (X : ℝ))^(2(1 - σ)) ≤ T^(4σ(1 - σ))`. -/
theorem carlson_integer_floor_balance {σ T : ℝ}
    (hσ_lo : (1 : ℝ) / 2 ≤ σ) (hσ_hi : σ < 1) (hT : 3 ≤ T) :
    let N : ℕ := Nat.floor T
    let X : ℕ := Nat.floor (T ^ (2 * σ - 1))
    (1 ≤ X ∧ X ≤ N ∧ 3 ≤ N ∧ (N : ℝ) ≤ T) ∧
    (T * (X : ℝ) ^ (1 - 2 * σ) ≤ 2 * T ^ ZeroDensityClassIIBridge.carlsonExp σ) ∧
    ((T * (X : ℝ)) ^ (2 * (1 - σ)) ≤ T ^ ZeroDensityClassIIBridge.carlsonExp σ) := by
  intro N X
  have hT_pos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  obtain ⟨⟨hXr1, hXrT⟩, hI_exact, hII_exact⟩ :=
    ZeroDensityClassIIBridge.carlson_exponent_optimization_v0175 hσ_lo hσ_hi.le hT1
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hlt : T ^ (2 * σ - 1) < 1 := by
      have := Nat.lt_floor_add_one (T ^ (2 * σ - 1))
      simp only [X] at h0
      rw [h0] at this
      simpa using this
    linarith)
  have hXN : X ≤ N := Nat.floor_mono hXrT
  have hN3 : 3 ≤ N := Nat.le_floor (by norm_cast : ((3 : ℕ) : ℝ) ≤ T)
  have hNT : (N : ℝ) ≤ T := Nat.floor_le hT_pos.le
  have hX_le : (X : ℝ) ≤ T ^ (2 * σ - 1) := Nat.floor_le (by linarith)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge_half : T ^ (2 * σ - 1) / 2 ≤ (X : ℝ) := by
    have hlt : T ^ (2 * σ - 1) < (X : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1X : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
    linarith
  have hI : T * (X : ℝ) ^ (1 - 2 * σ) ≤ 2 * T ^ ZeroDensityClassIIBridge.carlsonExp σ := by
    have hpow : (X : ℝ) ^ (1 - 2 * σ) ≤ (T ^ (2 * σ - 1) / 2) ^ (1 - 2 * σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hX_ge_half (by linarith)
    have hdiv_rpow : (T ^ (2 * σ - 1) / 2) ^ (1 - 2 * σ) =
        (T ^ (2 * σ - 1)) ^ (1 - 2 * σ) * (2 : ℝ) ^ (2 * σ - 1) := by
      rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2; ring
    have h2pow : (2 : ℝ) ^ (2 * σ - 1) ≤ 2 := by
      calc (2 : ℝ) ^ (2 * σ - 1) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    calc T * (X : ℝ) ^ (1 - 2 * σ)
        ≤ T * ((T ^ (2 * σ - 1)) ^ (1 - 2 * σ) * (2 : ℝ) ^ (2 * σ - 1)) := by
          rw [← hdiv_rpow]; exact mul_le_mul_of_nonneg_left hpow hT_pos.le
      _ = (T * (T ^ (2 * σ - 1)) ^ (1 - 2 * σ)) * (2 : ℝ) ^ (2 * σ - 1) := by ring
      _ = T ^ ZeroDensityClassIIBridge.carlsonExp σ * (2 : ℝ) ^ (2 * σ - 1) := by rw [hI_exact]
      _ ≤ T ^ ZeroDensityClassIIBridge.carlsonExp σ * 2 :=
          mul_le_mul_of_nonneg_left h2pow (Real.rpow_nonneg hT_pos.le _)
      _ = 2 * T ^ ZeroDensityClassIIBridge.carlsonExp σ := by ring
  have hII : (T * (X : ℝ)) ^ (2 * (1 - σ)) ≤ T ^ ZeroDensityClassIIBridge.carlsonExp σ := by
    have hmul : T * (X : ℝ) ≤ T * T ^ (2 * σ - 1) :=
      mul_le_mul_of_nonneg_left hX_le hT_pos.le
    calc (T * (X : ℝ)) ^ (2 * (1 - σ))
        ≤ (T * T ^ (2 * σ - 1)) ^ (2 * (1 - σ)) :=
          Real.rpow_le_rpow (by positivity) hmul (by linarith)
      _ = T ^ ZeroDensityClassIIBridge.carlsonExp σ := hII_exact
  exact ⟨⟨hX1, hXN, hN3, hNT⟩, hI, hII⟩

/-! ### Part 3: Full Carlson Zero-Layer Bound from Critical-Line & Right-Edge Convexity -/

/-- **Complete Carlson Zero-Layer Reduction on `riemannZeta` (`v0.177.0`)**:
    For every `T ≥ 3`, `σ ∈ [1/2, 1)`, setting `N = ⌊T⌋₊` and `X = ⌊T^(2σ - 1)⌋₊`,
    if the pure mollified-zeta Sobolev energy `zetaMollifierSobolevEnergy X N σ T`
    satisfies Hadamard/Gabriel log-convexity between the critical line (`σ = 1/2`) and
    the right edge (`σ = 1`), then every `(2 / log N)`-separated zero layer `S ⊆ [0, T]`
    of `riemannZeta` on `Re(s) = σ` satisfies the exact parameter-free Carlson bound:
    `|S| ≤ (9600 + max C₀ C₁) · T^(4σ(1 - σ)) · (log T)^(max 6 (max B₀ B₁))`. -/
theorem riemannZeta_layer_carlson_from_edge_convexity
    {σ T M_half M_one C₀ C₁ B₀ B₁ : ℝ}
    (S : Finset ℝ) (hσ_lo : (1 : ℝ) / 2 ≤ σ) (hσ_hi : σ < 1) (hT : 3 ≤ T)
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hM0_nn : 0 ≤ M_half) (hM1_nn : 0 ≤ M_one)
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log ((Nat.floor T : ℕ) : ℝ) ≤ |x - y|)
    (hzero : ∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hconv :
      zetaMollifierSobolevEnergy (Nat.floor (T ^ (2 * σ - 1))) (Nat.floor T) σ T ≤
        M_half ^ (2 * (1 - σ)) * M_one ^ (2 * σ - 1))
    (hM0 : M_half ≤ C₀ * (T * ((Nat.floor (T ^ (2 * σ - 1)) : ℕ) : ℝ)) * (Real.log T) ^ B₀)
    (hM1 : M_one ≤ C₁ * (Real.log T) ^ B₁) :
    (S.card : ℝ) ≤
      (9600 + max C₀ C₁) * T ^ ZeroDensityClassIIBridge.carlsonExp σ *
        (Real.log T) ^ (max (6 : ℝ) (max B₀ B₁)) := by
  set N : ℕ := Nat.floor T
  set X : ℕ := Nat.floor (T ^ (2 * σ - 1))
  obtain ⟨⟨hX1, hXN, hN3, hNT⟩, hI_bal, hII_bal⟩ :=
    carlson_integer_floor_balance hσ_lo hσ_hi hT
  have hpure := zero_density_riemannZeta_pure_zeta_sobolev_bound S hX1 hXN hN3 hNT
    hσ_lo hσ_hi hsub hsep hzero
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hclassII := carlson_classII_convexity_interpolation hσ_lo hσ_hi.le hT hX_ge1
    hC₀ hC₁ hM0_nn hM1_nn hconv hM0 hM1
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have he_lt_T : Real.exp 1 < T := lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num)) hT
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T := (Real.log_lt_log (Real.exp_pos 1) he_lt_T).le
  have hlogT_pos : 0 < Real.log T := by linarith
  set B : ℝ := max (6 : ℝ) (max B₀ B₁)
  have hlog6 : (Real.log T) ^ (6 : ℕ) ≤ (Real.log T) ^ B := by
    rw [← Real.rpow_natCast (Real.log T) 6]
    have h6le : ((6 : ℕ) : ℝ) ≤ B := by
      change (6 : ℝ) ≤ B
      exact le_max_left (6 : ℝ) (max B₀ B₁)
    exact Real.rpow_le_rpow_of_exponent_le hlogT_ge1 h6le
  have hlogB01 : (Real.log T) ^ (max B₀ B₁) ≤ (Real.log T) ^ B :=
    Real.rpow_le_rpow_of_exponent_le hlogT_ge1 (le_max_right _ _)
  have hTpow_nn : 0 ≤ T ^ ZeroDensityClassIIBridge.carlsonExp σ :=
    Real.rpow_nonneg (by linarith) _
  have hC_pos : 0 < max C₀ C₁ := lt_of_lt_of_le hC₀ (le_max_left _ _)
  have h1 :
      4800 * T * (X : ℝ) ^ (1 - 2 * σ) * (Real.log T) ^ (6 : ℕ) ≤
        9600 * T ^ ZeroDensityClassIIBridge.carlsonExp σ * (Real.log T) ^ B := by
    calc 4800 * T * (X : ℝ) ^ (1 - 2 * σ) * (Real.log T) ^ (6 : ℕ)
        = 4800 * (T * (X : ℝ) ^ (1 - 2 * σ)) * (Real.log T) ^ (6 : ℕ) := by ring
      _ ≤ 4800 * (2 * T ^ ZeroDensityClassIIBridge.carlsonExp σ) * (Real.log T) ^ B :=
          mul_le_mul (mul_le_mul_of_nonneg_left hI_bal (by norm_num)) hlog6
            (pow_nonneg hlogT_pos.le 6) (by positivity)
      _ = 9600 * T ^ ZeroDensityClassIIBridge.carlsonExp σ * (Real.log T) ^ B := by ring
  have h2 :
      zetaMollifierSobolevEnergy X N σ T ≤
        max C₀ C₁ * T ^ ZeroDensityClassIIBridge.carlsonExp σ * (Real.log T) ^ B := by
    calc zetaMollifierSobolevEnergy X N σ T
        ≤ max C₀ C₁ * (T * (X : ℝ)) ^ (2 * (1 - σ)) * (Real.log T) ^ (max B₀ B₁) := hclassII
      _ ≤ max C₀ C₁ * T ^ ZeroDensityClassIIBridge.carlsonExp σ * (Real.log T) ^ B :=
          mul_le_mul (mul_le_mul_of_nonneg_left hII_bal hC_pos.le) hlogB01
            (Real.rpow_nonneg hlogT_pos.le _) (by positivity)
  calc (S.card : ℝ)
      ≤ 4800 * T * (X : ℝ) ^ (1 - 2 * σ) * (Real.log T) ^ (6 : ℕ) +
          zetaMollifierSobolevEnergy X N σ T := hpure
    _ ≤ 9600 * T ^ ZeroDensityClassIIBridge.carlsonExp σ * (Real.log T) ^ B +
          max C₀ C₁ * T ^ ZeroDensityClassIIBridge.carlsonExp σ * (Real.log T) ^ B :=
        add_le_add h1 h2
    _ = (9600 + max C₀ C₁) * T ^ ZeroDensityClassIIBridge.carlsonExp σ * (Real.log T) ^ B := by ring

/-! ### Part 4: Master Theorem (`v0.177.0`) -/

/-- **Master Theorem (`v0.177.0`): Class II Tail Decoupling, Pure Mollified-Zeta Sobolev Bound
    & Parameter-Free Carlson Zero-Layer Reduction**. -/
theorem zero_density_classII_contour_bridge_master_v0177 :
    (∀ {X N : ℕ} {σ T : ℝ}, 1 ≤ X → X ≤ N → 3 ≤ N → (1 : ℝ) / 2 ≤ σ → σ ≠ 1 → 0 ≤ T →
      ZeroDensityClassIIBridge.classIISobolevEnergy X N σ T ≤
        zetaMollifierSobolevEnergy X N σ T +
        20 * Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 *
          (T + 2 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            (X : ℝ) ^ (1 - 2 * σ)) ∧
    (∀ {X N : ℕ} {σ T : ℝ} (S : Finset ℝ),
      1 ≤ X → X ≤ N → 3 ≤ N → (N : ℝ) ≤ T → (1 : ℝ) / 2 ≤ σ → σ < 1 →
      (∀ t ∈ S, 0 ≤ t ∧ t ≤ T) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|) →
      (∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) →
      (S.card : ℝ) ≤
        4800 * T * (X : ℝ) ^ (1 - 2 * σ) * (Real.log T) ^ (6 : ℕ) +
        zetaMollifierSobolevEnergy X N σ T) ∧
    (∀ {σ T : ℝ}, (1 : ℝ) / 2 ≤ σ → σ < 1 → 3 ≤ T →
      let N : ℕ := Nat.floor T
      let X : ℕ := Nat.floor (T ^ (2 * σ - 1))
      (1 ≤ X ∧ X ≤ N ∧ 3 ≤ N ∧ (N : ℝ) ≤ T) ∧
      (T * (X : ℝ) ^ (1 - 2 * σ) ≤ 2 * T ^ ZeroDensityClassIIBridge.carlsonExp σ) ∧
      ((T * (X : ℝ)) ^ (2 * (1 - σ)) ≤ T ^ ZeroDensityClassIIBridge.carlsonExp σ)) ∧
    (∀ {σ T M_half M_one C₀ C₁ B₀ B₁ : ℝ} (S : Finset ℝ),
      (1 : ℝ) / 2 ≤ σ → σ < 1 → 3 ≤ T → 0 < C₀ → 0 < C₁ → 0 ≤ M_half → 0 ≤ M_one →
      (∀ t ∈ S, 0 ≤ t ∧ t ≤ T) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log ((Nat.floor T : ℕ) : ℝ) ≤ |x - y|) →
      (∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) →
      zetaMollifierSobolevEnergy (Nat.floor (T ^ (2 * σ - 1))) (Nat.floor T) σ T ≤
        M_half ^ (2 * (1 - σ)) * M_one ^ (2 * σ - 1) →
      M_half ≤ C₀ * (T * ((Nat.floor (T ^ (2 * σ - 1)) : ℕ) : ℝ)) * (Real.log T) ^ B₀ →
      M_one ≤ C₁ * (Real.log T) ^ B₁ →
      (S.card : ℝ) ≤
        (9600 + max C₀ C₁) * T ^ ZeroDensityClassIIBridge.carlsonExp σ *
          (Real.log T) ^ (max (6 : ℝ) (max B₀ B₁))) :=
  ⟨fun hX hXN hN hσ hσ1 hT => classIISobolevEnergy_le_zeta_plus_tail hX hXN hN hσ hσ1 hT,
   fun S hX hXN hN hNT hσ_lo hσ_hi hsub hsep hzero =>
     zero_density_riemannZeta_pure_zeta_sobolev_bound S hX hXN hN hNT hσ_lo hσ_hi hsub hsep hzero,
   fun hσ_lo hσ_hi hT => carlson_integer_floor_balance hσ_lo hσ_hi hT,
   fun S hσ_lo hσ_hi hT hC₀ hC₁ hM0_nn hM1_nn hsub hsep hzero hconv hM0 hM1 =>
     riemannZeta_layer_carlson_from_edge_convexity S hσ_lo hσ_hi hT hC₀ hC₁ hM0_nn hM1_nn
       hsub hsep hzero hconv hM0 hM1⟩

end ZeroDensityClassIIContourBridge
end CompleteRiemannVerification

end
/-! ============================================================================
    SECTION G: `CompleteRiemannVerification.ZeroDensityCauchyL2Bridge` (`v0.178.0`)
    Unconditional Holomorphic Cauchy `L²` Derivative-to-Value Bound &
    Complete Elimination of `∫ ‖f'_X‖²` from `zetaMollifierSobolevEnergy`
    ============================================================================ -/

noncomputable section
open scoped BigOperators Real
open MeasureTheory Set Filter Finset Complex Topology

namespace CompleteRiemannVerification
namespace ZeroDensityCauchyL2Bridge

/-! ### Part 1: Verified Cauchy Mean-Value Property & `[0, 2π]` Cauchy–Schwarz -/

/-- **Cauchy Mean-Value Property on Circles** (verbatim verified `Step28` proof via 2D Fubini + FTC):
    If `g` is holomorphic on `Metric.ball s₀ R` and `0 < R' < R`, then
    `g s₀ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in 0..2π, g (s₀ + R' * exp (θ * I))`. -/
private lemma holomorphic_mean_value_v0178 {g : ℂ → ℂ} {s₀ : ℂ} {R' R : ℝ}
    (hR' : 0 < R') (hR'R : R' < R)
    (hg : DifferentiableOn ℂ g (Metric.ball s₀ R)) :
    g s₀ = (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (s₀ + (R' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2pi_pos.ne'
  have hball_mem : ∀ r θ : ℝ, 0 ≤ r → r ≤ R' →
      s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball s₀ R := by
    intro r θ hr0 hrR'
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - s₀ =
        (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact lt_of_le_of_lt hrR' hR'R
  have hg'_cont : ContinuousOn (deriv g) (Metric.ball s₀ R) :=
    (hg.deriv Metric.isOpen_ball).continuousOn
  let F : ℝ × ℝ → ℂ := fun p =>
    Complex.exp ((p.2 : ℂ) * Complex.I) * deriv g (s₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
  have hF_cont : ContinuousOn F (Set.Icc 0 R' ×ˢ Set.Icc 0 (2 * Real.pi)) := by
    have hmap : ContinuousOn (fun p : ℝ × ℝ => s₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Icc 0 R' ×ˢ Set.Icc 0 (2 * Real.pi)) :=
      (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))).continuousOn
    have hmaps : Set.MapsTo (fun p : ℝ × ℝ => s₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Icc 0 R' ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball s₀ R) :=
      fun p hp => hball_mem p.1 p.2 hp.1.1 hp.1.2
    have h1 : ContinuousOn (fun p : ℝ × ℝ => Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Icc 0 R' ×ˢ Set.Icc 0 (2 * Real.pi)) :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
    exact h1.mul (hg'_cont.comp hmap hmaps)
  have hF_int : Integrable (Function.uncurry fun r θ => F (r, θ))
      ((volume.restrict (Set.Ioc 0 R')).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
    have hcpct : IsCompact (Set.Icc 0 R' ×ˢ Set.Icc 0 (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    have hint_Icc : IntegrableOn F (Set.Icc 0 R' ×ˢ Set.Icc 0 (2 * Real.pi))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      hF_cont.integrableOn_compact hcpct
    rw [Measure.prod_restrict]
    exact hint_Icc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hθ_zero : ∀ r : ℝ, 0 < r → r ≤ R' →
      ∫ θ in (0 : ℝ)..(2 * Real.pi), F (r, θ) = 0 := by
    intro r hr0 hrR'
    have hden_ne : (r : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => g (s₀ + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) / ((r : ℂ) * Complex.I))
          (F (r, θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
          (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := h1.cexp
      have h3 : HasDerivAt (fun t : ℝ => s₀ + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
          ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) θ :=
        (h2.const_mul (r : ℂ)).const_add s₀
      have hg_at : HasDerivAt g (deriv g (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        (hg.differentiableAt (Metric.isOpen_ball.mem_nhds (hball_mem r θ hr0.le hrR'))).hasDerivAt
      have h4 : HasDerivAt (fun t : ℝ => g (s₀ + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) / ((r : ℂ) * Complex.I))
          (deriv g (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) / ((r : ℂ) * Complex.I)) θ :=
        (hg_at.comp θ h3).div_const ((r : ℂ) * Complex.I)
      have hval : deriv g (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) / ((r : ℂ) * Complex.I) =
          F (r, θ) := by
        dsimp only [F]
        field_simp [hden_ne]
      rwa [hval] at h4
    have hcont_θ : ContinuousOn (fun θ : ℝ => F (r, θ)) (Set.uIcc 0 (2 * Real.pi)) := by
      rw [Set.uIcc_of_le h2pi_pos.le]
      exact hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun θ hθ => ⟨⟨hr0.le, hrR'⟩, hθ⟩)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_θ.intervalIntegrable]
    simp
  have hlhs_zero : ∫ r in Set.Ioc 0 R', ∫ θ in Set.Ioc 0 (2 * Real.pi), F (r, θ) = 0 := by
    have hcongr : ∫ r in Set.Ioc 0 R', ∫ θ in Set.Ioc 0 (2 * Real.pi), F (r, θ) =
        ∫ _r in Set.Ioc 0 R', (0 : ℂ) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      rw [← intervalIntegral.integral_of_le h2pi_pos.le]
      exact hθ_zero r hr.1 hr.2
    rw [hcongr, integral_zero]
  have hr_ftc : ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
      ∫ r in Set.Ioc 0 R', F (r, θ) =
        g (s₀ + (R' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - g s₀ := by
    intro θ hθ
    rw [← intervalIntegral.integral_of_le hR'.le]
    have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) R',
        HasDerivAt (fun u : ℝ => g (s₀ + (u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (F (r, θ)) r := by
      intro r hr
      rw [Set.uIcc_of_le hR'.le] at hr
      have h1 : HasDerivAt (fun u : ℝ => s₀ + (u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (1 * Complex.exp ((θ : ℂ) * Complex.I)) r :=
        ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const _).const_add s₀
      have hg_at : HasDerivAt g (deriv g (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        (hg.differentiableAt (Metric.isOpen_ball.mem_nhds (hball_mem r θ hr.1 hr.2))).hasDerivAt
      have h2 : HasDerivAt (fun u : ℝ => g (s₀ + (u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (deriv g (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (1 * Complex.exp ((θ : ℂ) * Complex.I))) r :=
        hg_at.comp r h1
      have hval : deriv g (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (1 * Complex.exp ((θ : ℂ) * Complex.I)) =
          F (r, θ) := by
        dsimp only [F]; ring
      rwa [hval] at h2
    have hcont_r : ContinuousOn (fun r : ℝ => F (r, θ)) (Set.uIcc 0 R') := by
      rw [Set.uIcc_of_le hR'.le]
      exact hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr => ⟨hr, ⟨hθ.1.le, hθ.2⟩⟩)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_r.intervalIntegrable]
    simp
  have hrhs_eq : ∫ θ in Set.Ioc 0 (2 * Real.pi), ∫ r in Set.Ioc 0 R', F (r, θ) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), g (s₀ + (R' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
      ((2 * Real.pi : ℝ) : ℂ) * g s₀ := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hr_ftc,
      ← intervalIntegral.integral_of_le h2pi_pos.le]
    have hg_cont : ContinuousOn (fun θ : ℝ => g (s₀ + (R' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (Set.uIcc 0 (2 * Real.pi)) := by
      rw [Set.uIcc_of_le h2pi_pos.le]
      refine hg.continuousOn.comp
        ((continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const)))).continuousOn)
        (fun θ _ => hball_mem R' θ hR'.le le_rfl)
    rw [intervalIntegral.integral_sub hg_cont.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  have hzero : (∫ θ in (0 : ℝ)..(2 * Real.pi), g (s₀ + (R' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
      ((2 * Real.pi : ℝ) : ℂ) * g s₀ = 0 := by
    rw [← hrhs_eq, ← hswap, hlhs_zero]
  have heq : ((2 * Real.pi : ℝ) : ℂ) * g s₀ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (s₀ + (R' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
    (sub_eq_zero.mp hzero).symm
  rw [← heq, ← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul]

/-- 5-line Cauchy–Schwarz on `[0, 2π]` (verbatim verified `Step28` proof). -/
private lemma sq_circleAvg_le_v0178 {u : ℝ → ℝ} (hu : ContinuousOn u (Set.uIcc 0 (2 * Real.pi))) :
    ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ) ^ 2 ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (u θ) ^ 2 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set c : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ
  have hint1 : IntervalIntegrable u volume 0 (2 * Real.pi) := hu.intervalIntegrable
  have hint2 : IntervalIntegrable (fun θ => (u θ) ^ 2) volume 0 (2 * Real.pi) := (hu.pow 2).intervalIntegrable
  have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (u θ - c) ^ 2 :=
    intervalIntegral.integral_nonneg h2pi.le fun θ _ => sq_nonneg _
  have hexp : ∫ θ in (0 : ℝ)..(2 * Real.pi), (u θ - c) ^ 2 =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (u θ) ^ 2) - 2 * c * (∫ θ in (0 : ℝ)..(2 * Real.pi), u θ) +
      (2 * Real.pi) * c ^ 2 := by
    have hfun : (fun θ : ℝ => (u θ - c) ^ 2) = fun θ => ((u θ) ^ 2 - 2 * c * u θ) + c ^ 2 := by
      ext θ; ring
    rw [hfun, intervalIntegral.integral_add (hint2.sub (hint1.const_mul (2 * c))) intervalIntegrable_const,
      intervalIntegral.integral_sub hint2 (hint1.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hIc : ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ = (2 * Real.pi) * c := by
    dsimp only [c]; field_simp [h2pi.ne']
  rw [hexp, hIc] at hnn
  have h1 : (2 * Real.pi) * c ^ 2 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (u θ) ^ 2 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h2pi.le)
  rw [← mul_assoc, inv_mul_cancel₀ h2pi.ne', one_mul] at h2
  exact h2

/-! ### Part 2: Pointwise Cauchy Derivative `L²` Circle Bound -/

/-- Exact periodicity integral `∫ θ in 0..2π, exp (-θ * I) = 0`. -/
private lemma integral_exp_neg_mul_I_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-((θ : ℂ) * Complex.I)) = 0 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => Complex.exp (-((t : ℂ) * Complex.I)) / (-Complex.I))
        (Complex.exp (-((θ : ℂ) * Complex.I))) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => -((t : ℂ) * Complex.I)) (-Complex.I) θ := by
      have h0 := (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const (-Complex.I)
      have hfun : (fun y : ℝ => Complex.ofRealCLM y * -Complex.I) = fun t : ℝ => -((t : ℂ) * Complex.I) := by
        ext t; simp [Complex.ofRealCLM_apply]
      have hval : Complex.ofRealCLM 1 * -Complex.I = -Complex.I := by
        simp [Complex.ofRealCLM_apply]
      rwa [hfun, hval] at h0
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-((t : ℂ) * Complex.I)))
        (Complex.exp (-((θ : ℂ) * Complex.I)) * (-Complex.I)) θ := h1.cexp
    have h3 := h2.div_const (-Complex.I)
    have hne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    exact h3.congr_deriv (by field_simp [hne])
  have hcont : Continuous (fun θ : ℝ => Complex.exp (-((θ : ℂ) * Complex.I))) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).neg)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have h2pi : Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [show -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) = -((2 * Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [h2pi]
  simp

/-- **Pointwise Cauchy Derivative `L²` Circle Bound (UNCONDITIONAL)**:
    For any holomorphic `F : ℂ → ℂ` on `Metric.ball s₀ R` and any radius `0 < r < R`:
    `‖deriv F s₀‖² ≤ (2 * Real.pi * r ^ 2)⁻¹ * ∫ θ in 0..2π, ‖F (s₀ + r * exp (θ * I))‖²`. -/
theorem holomorphic_norm_deriv_sq_le_circle_L2 {F : ℂ → ℂ} {s₀ : ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hF : DifferentiableOn ℂ F (Metric.ball s₀ R)) :
    ‖deriv F s₀‖ ^ 2 ≤
      (2 * Real.pi * r ^ 2)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖F (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hs₀_mem : s₀ ∈ Metric.ball s₀ R := Metric.mem_ball_self (lt_trans hr hrR)
  have hdslope : DifferentiableOn ℂ (dslope F s₀) (Metric.ball s₀ R) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds hs₀_mem)).mpr hF
  have hmv := holomorphic_mean_value_v0178 hr hrR hdslope
  rw [dslope_same] at hmv
  have hcircle_mem : ∀ θ : ℝ, s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball s₀ R := by
    intro θ
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - s₀ =
        (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hrR
  have hcongr :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
          dslope F s₀ (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (F (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              ((r : ℂ)⁻¹ * Complex.exp (-((θ : ℂ) * Complex.I))) -
            (F s₀ * (r : ℂ)⁻¹) * Complex.exp (-((θ : ℂ) * Complex.I))) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hne : s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ s₀ := by
      intro heq
      have h0 : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = 0 := by
        have := sub_eq_zero.mpr heq
        simpa using this
      exact mul_ne_zero hr_ne (Complex.exp_ne_zero _) h0
    rw [dslope_of_ne F hne, slope_def_field]
    have hsub : s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - s₀ =
        (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by ring
    rw [hsub, div_eq_mul_inv, mul_inv, ← Complex.exp_neg]
    ring
  have hcont_Fcirc : Continuous (fun θ : ℝ => F (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
    rw [continuous_iff_continuousAt]
    intro θ
    have hAt : ContinuousAt F (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
      (hF.differentiableAt (Metric.isOpen_ball.mem_nhds (hcircle_mem θ))).continuousAt
    have hmap : ContinuousAt (fun t : ℝ => s₀ + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) θ :=
      (continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)))).continuousAt
    exact hAt.comp (f := fun t : ℝ => s₀ + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) hmap
  have hcont_expneg : Continuous (fun θ : ℝ => Complex.exp (-((θ : ℂ) * Complex.I))) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).neg)
  have hterm1_int : IntervalIntegrable
      (fun θ : ℝ => F (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        ((r : ℂ)⁻¹ * Complex.exp (-((θ : ℂ) * Complex.I))))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (hcont_Fcirc.mul (continuous_const.mul hcont_expneg)).intervalIntegrable _ _
  have hterm2_int : IntervalIntegrable
      (fun θ : ℝ => (F s₀ * (r : ℂ)⁻¹) * Complex.exp (-((θ : ℂ) * Complex.I)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul hcont_expneg).intervalIntegrable _ _
  rw [hcongr, intervalIntegral.integral_sub hterm1_int hterm2_int,
      intervalIntegral.integral_const_mul, integral_exp_neg_mul_I_two_pi, mul_zero, sub_zero] at hmv
  -- Take norms and apply `sq_circleAvg_le_v0178`
  have hnorm_le :
      ‖deriv F s₀‖ ≤
        r⁻¹ * ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖F (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) := by
    rw [hmv, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2pi_pos]
    have hint_norm := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) h2pi_pos.le
      (f := fun θ : ℝ => F (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        ((r : ℂ)⁻¹ * Complex.exp (-((θ : ℂ) * Complex.I))))
    have hnorm_eq :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖F (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              ((r : ℂ)⁻¹ * Complex.exp (-((θ : ℂ) * Complex.I)))‖) =
          r⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖F (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hexp1 : ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := by
        rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
          hexp1, mul_one, mul_comm]
    rw [hnorm_eq] at hint_norm
    calc (2 * Real.pi)⁻¹ *
            ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
              F (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                ((r : ℂ)⁻¹ * Complex.exp (-((θ : ℂ) * Complex.I)))‖
        ≤ (2 * Real.pi)⁻¹ * (r⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖F (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) :=
          mul_le_mul_of_nonneg_left hint_norm (inv_nonneg.mpr h2pi_pos.le)
      _ = r⁻¹ * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖F (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) := by ring
  have hsq1 : ‖deriv F s₀‖ ^ 2 ≤
      (r⁻¹ * ((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖F (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hcs := sq_circleAvg_le_v0178 (u := fun θ => ‖F (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
    (continuous_norm.comp hcont_Fcirc).continuousOn
  rw [mul_pow] at hsq1
  calc ‖deriv F s₀‖ ^ 2
      ≤ (r⁻¹) ^ 2 * ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖F (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) ^ 2 := hsq1
    _ ≤ (r⁻¹) ^ 2 * ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖F (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (2 * Real.pi * r ^ 2)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖F (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 := by
        rw [← mul_assoc]
        congr 1
        field_simp [h2pi_pos.ne', hr.ne']

/-! ### Part 3: Vertical-Line `L²` Derivative-to-Collar-Strip Reduction -/

/-- Exact rectangular coordinate identity:
    `(σ + iu) + r * exp(θ * I) = (σ + r * cos θ) + (u + r * sin θ) * I`. -/
private lemma vertical_add_circle_eq (σ u r θ : ℝ) :
    ((σ : ℂ) + (u : ℂ) * Complex.I) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
      (((σ + r * Real.cos θ : ℝ) : ℂ) + ((u + r * Real.sin θ : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I]
  have hcos : Complex.cos (θ : ℂ) = ((Real.cos θ : ℝ) : ℂ) := (Complex.ofReal_cos θ).symm
  have hsin : Complex.sin (θ : ℂ) = ((Real.sin θ : ℝ) : ℂ) := (Complex.ofReal_sin θ).symm
  rw [hcos, hsin]
  push_cast
  ring

/-- Any point on the collar `(σ + r cos θ) + i v` with `0 < r < 1 - σ` avoids the pole `s = 1`. -/
private lemma collar_point_ne_one {σ r θ v : ℝ}
    (hr : 0 < r) (hr1 : r < 1 - σ) :
    (((σ + r * Real.cos θ : ℝ) : ℂ) + (v : ℂ) * Complex.I) ≠ 1 := by
  intro heq
  have hre : ((((σ + r * Real.cos θ : ℝ) : ℂ) + (v : ℂ) * Complex.I)).re = (1 : ℂ).re :=
    congrArg Complex.re heq
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.one_re] at hre
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  nlinarith

/-- **Vertical-Line `L²` Derivative-to-Collar-Strip Reduction (UNCONDITIONAL)**:
    For any `F : ℂ → ℂ` holomorphic on `{s : ℂ | s ≠ 1}`, any `σ < 1`, any collar radius
    `0 < r < 1 - σ`, and any `[a, b]` (`a ≤ b`):
    `∫ u in a..b, ‖deriv F (σ + iu) * I‖² ≤ (2π r²)⁻¹ ∫_0^{2π} ∫_{a-r}^{b+r} ‖F ((σ + r cos θ) + iv)‖² dv dθ`. -/
theorem holomorphic_vertical_deriv_L2_le {F : ℂ → ℂ} {σ r a b : ℝ}
    (hσ : σ < 1) (hr : 0 < r) (hr1 : r < 1 - σ) (hab : a ≤ b)
    (hF : DifferentiableOn ℂ F {s : ℂ | s ≠ 1}) :
    (∫ u in a..b, ‖deriv F ((σ : ℂ) + (u : ℂ) * Complex.I) * Complex.I‖ ^ 2) ≤
      (2 * Real.pi * r ^ 2)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ v in (a - r)..(b + r),
            ‖F (((σ + r * Real.cos θ : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  set R : ℝ := (r + (1 - σ)) / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hR_lt : R < 1 - σ := by dsimp [R]; linarith
  have hball_sub : ∀ u : ℝ, Metric.ball ((σ : ℂ) + (u : ℂ) * Complex.I) R ⊆ {s : ℂ | s ≠ 1} := by
    intro u z hz heq
    rw [Metric.mem_ball, dist_eq_norm, heq] at hz
    have hre : 1 - σ ≤ ‖(1 : ℂ) - ((σ : ℂ) + (u : ℂ) * Complex.I)‖ := by
      have h1 := Complex.abs_re_le_norm ((1 : ℂ) - ((σ : ℂ) + (u : ℂ) * Complex.I))
      have hre_val : ((1 : ℂ) - ((σ : ℂ) + (u : ℂ) * Complex.I)).re = 1 - σ := by simp
      rw [hre_val, abs_of_pos (by linarith)] at h1
      exact h1
    linarith
  -- Continuity of the 2D integrand `G (u, θ) = ‖F (σ + iu + r e^{iθ})‖²`
  let G : ℝ × ℝ → ℝ := fun p =>
    ‖F (((σ + r * Real.cos p.2 : ℝ) : ℂ) + ((p.1 + r * Real.sin p.2 : ℝ) : ℂ) * Complex.I)‖ ^ 2
  have hG_ne1 : ∀ p : ℝ × ℝ,
      (((σ + r * Real.cos p.2 : ℝ) : ℂ) + ((p.1 + r * Real.sin p.2 : ℝ) : ℂ) * Complex.I) ≠ 1 :=
    fun p => collar_point_ne_one hr hr1
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro p
    have hAt : ContinuousAt F
        (((σ + r * Real.cos p.2 : ℝ) : ℂ) + ((p.1 + r * Real.sin p.2 : ℝ) : ℂ) * Complex.I) :=
      (hF.differentiableAt (isOpen_ne.mem_nhds (hG_ne1 p))).continuousAt
    have hmap : ContinuousAt
        (fun q : ℝ × ℝ =>
          (((σ + r * Real.cos q.2 : ℝ) : ℂ) + ((q.1 + r * Real.sin q.2 : ℝ) : ℂ) * Complex.I)) p :=
      ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul
          (Real.continuous_cos.comp continuous_snd)))).add
        ((Complex.continuous_ofReal.comp (continuous_fst.add (continuous_const.mul
          (Real.continuous_sin.comp continuous_snd)))).mul continuous_const)).continuousAt
    have hcomp := hAt.comp
      (f := fun q : ℝ × ℝ =>
        (((σ + r * Real.cos q.2 : ℝ) : ℂ) + ((q.1 + r * Real.sin q.2 : ℝ) : ℂ) * Complex.I)) hmap
    exact (hcomp.norm).pow 2
  -- Continuity of `u ↦ ‖deriv F (σ + iu) * I‖²`
  have hLHS_cont : Continuous (fun u : ℝ => ‖deriv F ((σ : ℂ) + (u : ℂ) * Complex.I) * Complex.I‖ ^ 2) := by
    have h1 : Continuous (fun u : ℝ => deriv F ((σ : ℂ) + (u : ℂ) * Complex.I) * Complex.I) := by
      rw [continuous_iff_continuousAt]
      intro u
      have hs1 : ((σ : ℂ) + (u : ℂ) * Complex.I) ≠ 1 :=
        ZeroDensityClassIIBridge.vertical_line_ne_one (ne_of_lt hσ) u
      have h_an := hF.analyticAt (isOpen_ne.mem_nhds hs1)
      have h_dcont := h_an.deriv.differentiableAt.continuousAt
      have hγ_cont : ContinuousAt (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) u :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have hcomp : ContinuousAt (fun t : ℝ => deriv F ((σ : ℂ) + (t : ℂ) * Complex.I)) u :=
        h_dcont.comp (f := fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) hγ_cont
      exact hcomp.mul continuousAt_const
    exact (continuous_norm.comp h1).pow 2
  -- Continuity of `u ↦ ∫ θ in 0..2π, G (u, θ)`
  have hRHS_int_cont : Continuous (fun u : ℝ =>
      (2 * Real.pi * r ^ 2)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), G (u, θ)) := by
    have hparam : Continuous (fun u : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), G (u, θ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG_cont 0 (2 * Real.pi)
    exact continuous_const.mul hparam
  -- Pointwise Cauchy L² bound for every `u`
  have hpt : ∀ u : ℝ,
      ‖deriv F ((σ : ℂ) + (u : ℂ) * Complex.I) * Complex.I‖ ^ 2 ≤
        (2 * Real.pi * r ^ 2)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), G (u, θ) := by
    intro u
    rw [norm_mul, Complex.norm_I, mul_one]
    have hbd := holomorphic_norm_deriv_sq_le_circle_L2 hr hrR (hF.mono (hball_sub u))
    have heq :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖F (((σ : ℂ) + (u : ℂ) * Complex.I) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), G (u, θ) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp only [G]
      rw [vertical_add_circle_eq]
    rwa [heq] at hbd
  -- Integrate `u` over `[a, b]`
  have hint_u :
      (∫ u in a..b, ‖deriv F ((σ : ℂ) + (u : ℂ) * Complex.I) * Complex.I‖ ^ 2) ≤
        (2 * Real.pi * r ^ 2)⁻¹ *
          ∫ u in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), G (u, θ) := by
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
      (hLHS_cont.intervalIntegrable a b) (hRHS_int_cont.intervalIntegrable a b) (fun u _ => hpt u)
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono
  -- Swap `u` and `θ` via Fubini (`MeasureTheory.integral_integral_swap`)
  have hG_int : Integrable (Function.uncurry fun u θ => G (u, θ))
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
    have hcpct : IsCompact (Set.Icc a b ×ˢ Set.Icc 0 (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    have hint_Icc : IntegrableOn G (Set.Icc a b ×ˢ Set.Icc 0 (2 * Real.pi))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      hG_cont.continuousOn.integrableOn_compact hcpct
    rw [Measure.prod_restrict]
    exact hint_Icc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hswap :
      (∫ u in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), G (u, θ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ u in a..b, G (u, θ) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le h2pi_pos.le]
    have h1 : (∫ u in Set.Ioc a b, ∫ θ in (0 : ℝ)..(2 * Real.pi), G (u, θ)) =
        ∫ u in Set.Ioc a b, ∫ θ in Set.Ioc 0 (2 * Real.pi), G (u, θ) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ =>
        intervalIntegral.integral_of_le h2pi_pos.le
    have h2 : (∫ θ in Set.Ioc 0 (2 * Real.pi), ∫ u in a..b, G (u, θ)) =
        ∫ θ in Set.Ioc 0 (2 * Real.pi), ∫ u in Set.Ioc a b, G (u, θ) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ _ =>
        intervalIntegral.integral_of_le hab
    rw [h1, h2]
    exact MeasureTheory.integral_integral_swap hG_int
  -- Shift `u ↦ u + r * sin θ` and enlarge `[a + r sin θ, b + r sin θ] ⊆ [a - r, b + r]`
  have hinner_le : ∀ θ : ℝ,
      (∫ u in a..b, G (u, θ)) ≤
        ∫ v in (a - r)..(b + r), ‖F (((σ + r * Real.cos θ : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 := by
    intro θ
    let hθ : ℝ → ℝ := fun v => ‖F (((σ + r * Real.cos θ : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2
    have hhθ_cont : Continuous hθ := by
      have hsub_cont : Continuous (fun v : ℝ =>
          (((σ + r * Real.cos θ : ℝ) : ℂ) + (v : ℂ) * Complex.I)) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      rw [continuous_iff_continuousAt]
      intro v
      have hne1 : (((σ + r * Real.cos θ : ℝ) : ℂ) + (v : ℂ) * Complex.I) ≠ 1 :=
        collar_point_ne_one hr hr1
      have hAt : ContinuousAt F (((σ + r * Real.cos θ : ℝ) : ℂ) + (v : ℂ) * Complex.I) :=
        (hF.differentiableAt (isOpen_ne.mem_nhds hne1)).continuousAt
      exact ((hAt.comp (f := fun t : ℝ => (((σ + r * Real.cos θ : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        hsub_cont.continuousAt).norm).pow 2
    have hshift : (∫ u in a..b, G (u, θ)) = ∫ v in (a + r * Real.sin θ)..(b + r * Real.sin θ), hθ v := by
      exact intervalIntegral.integral_comp_add_right hθ (r * Real.sin θ)
    rw [hshift]
    have hsin_lo : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
    have hsin_hi : Real.sin θ ≤ 1 := Real.sin_le_one θ
    have ha_le : a - r ≤ a + r * Real.sin θ := by nlinarith
    have hb_le : b + r * Real.sin θ ≤ b + r := by nlinarith
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hhθ_cont.intervalIntegrable (a - r) (a + r * Real.sin θ))
      (hhθ_cont.intervalIntegrable (a + r * Real.sin θ) (b + r * Real.sin θ))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hhθ_cont.intervalIntegrable (a - r) (b + r * Real.sin θ))
      (hhθ_cont.intervalIntegrable (b + r * Real.sin θ) (b + r))
    have hnn1 : 0 ≤ ∫ v in (a - r)..(a + r * Real.sin θ), hθ v :=
      intervalIntegral.integral_nonneg ha_le (fun _ _ => sq_nonneg _)
    have hnn2 : 0 ≤ ∫ v in (b + r * Real.sin θ)..(b + r), hθ v :=
      intervalIntegral.integral_nonneg hb_le (fun _ _ => sq_nonneg _)
    linarith
  -- Integrate `θ` over `[0, 2π]`
  have hG_swap_cont : Continuous (Function.uncurry fun θ u : ℝ => G (u, θ)) := by
    have hEq : (Function.uncurry fun θ u : ℝ => G (u, θ)) = G ∘ Prod.swap := by
      ext p; rfl
    rw [hEq]
    exact hG_cont.comp continuous_swap
  have houter_cont_L : Continuous (fun θ : ℝ => ∫ u in a..b, G (u, θ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG_swap_cont a b
  have houter_cont_R : Continuous (fun θ : ℝ =>
      ∫ v in (a - r)..(b + r), ‖F (((σ + r * Real.cos θ : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) := by
    let H : ℝ × ℝ → ℝ := fun p => ‖F (((σ + r * Real.cos p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)‖ ^ 2
    have hH_cont : Continuous H := by
      rw [continuous_iff_continuousAt]
      intro p
      have hne1 : (((σ + r * Real.cos p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) ≠ 1 :=
        collar_point_ne_one hr hr1
      have hAt : ContinuousAt F (((σ + r * Real.cos p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) :=
        (hF.differentiableAt (isOpen_ne.mem_nhds hne1)).continuousAt
      have hmap : ContinuousAt (fun q : ℝ × ℝ =>
          (((σ + r * Real.cos q.1 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I)) p :=
        ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul
            (Real.continuous_cos.comp continuous_fst)))).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousAt
      exact ((hAt.comp (f := fun q : ℝ × ℝ =>
          (((σ + r * Real.cos q.1 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I)) hmap).norm).pow 2
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hH_cont (a - r) (b + r)
  have houter := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h2pi_pos.le
    (houter_cont_L.intervalIntegrable 0 (2 * Real.pi))
    (houter_cont_R.intervalIntegrable 0 (2 * Real.pi))
    (fun θ _ => hinner_le θ)
  rw [hswap] at hint_u
  exact le_trans hint_u (mul_le_mul_of_nonneg_left houter (by positivity))

/-! ### Part 4: Pure `L²` Value Energy & Zero-Derivative `riemannZeta` Layer Bounds (`v0.178.0`) -/

/-- Pure `L²` value energy of `mollifiedZetaRemainder X` on the collar of radius `r` around
    `Re(s) = σ` (ZERO derivatives anywhere!). -/
noncomputable def zetaMollifierCircleL2Energy (X N : ℕ) (σ T r : ℝ) : ℝ :=
  12 * Real.log (N : ℝ) *
      (∫ u in (-(1 / Real.log (N : ℝ)))..(T + 1 / Real.log (N : ℝ)),
        ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) +
    (4 / (Real.pi * r ^ 2 * Real.log (N : ℝ))) *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ v in (-(1 / Real.log (N : ℝ)) - r)..(T + 1 / Real.log (N : ℝ) + r),
          ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X
            (((σ + r * Real.cos θ : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2)

/-- **Unconditional Derivative Elimination (`zetaMollifierSobolevEnergy_le_pure_L2`)**:
    Bounds `zetaMollifierSobolevEnergy X N σ T` purely by `zetaMollifierCircleL2Energy X N σ T r`
    for every `N ≥ 3`, `σ < 1`, `0 < r < 1 - σ`, `T ≥ 0`. -/
theorem zetaMollifierSobolevEnergy_le_pure_L2 {X N : ℕ} {σ T r : ℝ}
    (hN : 3 ≤ N) (hσ : σ < 1) (hr : 0 < r) (hr1 : r < 1 - σ) (hT : 0 ≤ T) :
    ZeroDensityClassIIContourBridge.zetaMollifierSobolevEnergy X N σ T ≤
      zetaMollifierCircleL2Energy X N σ T r := by
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hab : -(1 / Real.log (N : ℝ)) ≤ T + 1 / Real.log (N : ℝ) := by
    have : 0 < 1 / Real.log (N : ℝ) := by positivity
    linarith
  have hdiffOn :
      DifferentiableOn ℂ (ZeroDensityMollifierBridge.mollifiedZetaRemainder X) {s : ℂ | s ≠ 1} :=
    (ZeroDensityMollifierBridge.mollifiedZetaRemainder_at_zero_and_holomorphic X).2.1
  have hderiv_bd := holomorphic_vertical_deriv_L2_le hσ hr hr1 hab hdiffOn
  have hmul := mul_le_mul_of_nonneg_left hderiv_bd (by positivity : (0 : ℝ) ≤ 8 / Real.log (N : ℝ))
  have hcoef : (8 / Real.log (N : ℝ)) * (2 * Real.pi * r ^ 2)⁻¹ =
      4 / (Real.pi * r ^ 2 * Real.log (N : ℝ)) := by
    field_simp [hlogN_pos.ne', hpi_pos.ne', hr.ne']
    ring
  rw [← mul_assoc, hcoef] at hmul
  unfold ZeroDensityClassIIContourBridge.zetaMollifierSobolevEnergy zetaMollifierCircleL2Energy
  linarith

/-- **UNCONDITIONAL Pure `L²` Value Zero-Layer Bound on `riemannZeta` (`v0.178.0`)**:
    Completely eliminates BOTH `P_{X,N}` AND `f'_X` from Class II on `riemannZeta`! -/
theorem zero_density_riemannZeta_pure_L2_value_bound {X N : ℕ} {σ T r : ℝ}
    (S : Finset ℝ) (hX : 1 ≤ X) (hXN : X ≤ N) (hN : 3 ≤ N) (hNT : (N : ℝ) ≤ T)
    (hσ_lo : (1 : ℝ) / 2 ≤ σ) (hσ_hi : σ < 1) (hr : 0 < r) (hr1 : r < 1 - σ)
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|)
    (hzero : ∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) :
    (S.card : ℝ) ≤
      4800 * T * (X : ℝ) ^ (1 - 2 * σ) * (Real.log T) ^ (6 : ℕ) +
      zetaMollifierCircleL2Energy X N σ T r := by
  have hT_nn : 0 ≤ T := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have h1 := ZeroDensityClassIIContourBridge.zero_density_riemannZeta_pure_zeta_sobolev_bound
    S hX hXN hN hNT hσ_lo hσ_hi hsub hsep hzero
  have h2 := zetaMollifierSobolevEnergy_le_pure_L2 (X := X) hN hσ_hi hr hr1 hT_nn
  linarith

/-- **UNCONDITIONAL Zero-Layer Bound from a Uniform Collar-Strip `L²` Mean-Square Bound (`v0.178.0`)**:
    If `∫_{-δ-r}^{T+δ+r} ‖ζ(σ' + iv) M_X(σ' + iv) - 1‖² dv ≤ M` uniformly for `σ' ∈ [σ - r, σ + r]`,
    then every `(2 / log N)`-separated zero layer `S ⊆ [0, T]` of `riemannZeta` on `Re(s) = σ`
    satisfies:
    `|S| ≤ 4800 · T · X^(1 - 2σ) · (log T)⁶ + (12 log N + 8 / (r² log N)) · M`. -/
theorem zero_density_riemannZeta_from_strip_L2_sup {X N : ℕ} {σ T r M : ℝ}
    (S : Finset ℝ) (hX : 1 ≤ X) (hXN : X ≤ N) (hN : 3 ≤ N) (hNT : (N : ℝ) ≤ T)
    (hσ_lo : (1 : ℝ) / 2 ≤ σ) (hσ_hi : σ < 1) (hr : 0 < r) (hr1 : r < 1 - σ)
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|)
    (hzero : ∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hM : ∀ σ' : ℝ, σ - r ≤ σ' → σ' ≤ σ + r →
      (∫ v in (-(1 / Real.log (N : ℝ)) - r)..(T + 1 / Real.log (N : ℝ) + r),
        ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) ≤ M) :
    (S.card : ℝ) ≤
      4800 * T * (X : ℝ) ^ (1 - 2 * σ) * (Real.log T) ^ (6 : ℕ) +
      (12 * Real.log (N : ℝ) + 8 / (r ^ 2 * Real.log (N : ℝ))) * M := by
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  set δ : ℝ := 1 / Real.log (N : ℝ)
  have hT_nn : 0 ≤ T := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hbase := zero_density_riemannZeta_pure_L2_value_bound S hX hXN hN hNT
    hσ_lo hσ_hi hr hr1 hsub hsep hzero
  have hdiffOn :
      DifferentiableOn ℂ (ZeroDensityMollifierBridge.mollifiedZetaRemainder X) {s : ℂ | s ≠ 1} :=
    (ZeroDensityMollifierBridge.mollifiedZetaRemainder_at_zero_and_holomorphic X).2.1
  -- Center-line integral `[-δ, T+δ] ⊆ [-δ-r, T+δ+r]` bounded by `M`
  have hcenter_cont : Continuous (fun v : ℝ =>
      ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) := by
    have h1 : Continuous (fun v : ℝ =>
        ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ : ℂ) + (v : ℂ) * Complex.I)) := by
      rw [continuous_iff_continuousAt]
      intro v
      have hs1 := ZeroDensityClassIIBridge.vertical_line_ne_one (ne_of_lt hσ_hi) v
      have hAt := (hdiffOn.differentiableAt (isOpen_ne.mem_nhds hs1)).continuousAt
      have hmap : ContinuousAt (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) v :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      exact hAt.comp (f := fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) hmap
    exact (continuous_norm.comp h1).pow 2
  have hcenter_le :
      (∫ u in (-δ)..(T + δ),
        ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) ≤ M := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcenter_cont.intervalIntegrable (-δ - r) (-δ))
      (hcenter_cont.intervalIntegrable (-δ) (T + δ))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcenter_cont.intervalIntegrable (-δ - r) (T + δ))
      (hcenter_cont.intervalIntegrable (T + δ) (T + δ + r))
    have hnn1 : 0 ≤ ∫ v in (-δ - r)..(-δ),
        ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
    have hnn2 : 0 ≤ ∫ v in (T + δ)..(T + δ + r),
        ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
    have hMσ := hM σ (by linarith) (by linarith)
    linarith
  -- Circle integral bounded by `2π * M`
  have houter_cont : Continuous (fun θ : ℝ =>
      ∫ v in (-δ - r)..(T + δ + r),
        ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X
          (((σ + r * Real.cos θ : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) := by
    let H : ℝ × ℝ → ℝ := fun p =>
      ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X
        (((σ + r * Real.cos p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)‖ ^ 2
    have hH_cont : Continuous H := by
      rw [continuous_iff_continuousAt]
      intro p
      have hne1 : (((σ + r * Real.cos p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) ≠ 1 :=
        collar_point_ne_one hr hr1
      have hAt := (hdiffOn.differentiableAt (isOpen_ne.mem_nhds hne1)).continuousAt
      have hmap : ContinuousAt (fun q : ℝ × ℝ =>
          (((σ + r * Real.cos q.1 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I)) p :=
        ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul
            (Real.continuous_cos.comp continuous_fst)))).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousAt
      exact ((hAt.comp (f := fun q : ℝ × ℝ =>
          (((σ + r * Real.cos q.1 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I)) hmap).norm).pow 2
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hH_cont (-δ - r) (T + δ + r)
  have hcirc_le :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ v in (-δ - r)..(T + δ + r),
          ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X
            (((σ + r * Real.cos θ : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) ≤ (2 * Real.pi) * M := by
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h2pi_pos.le
      (houter_cont.intervalIntegrable 0 (2 * Real.pi))
      (intervalIntegrable_const (μ := MeasureTheory.volume) (c := M))
      (fun θ _ => by
        have hcos_lo : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
        have hcos_hi : Real.cos θ ≤ 1 := Real.cos_le_one θ
        exact hM (σ + r * Real.cos θ) (by nlinarith) (by nlinarith))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact hmono
  have hE_le : zetaMollifierCircleL2Energy X N σ T r ≤
      (12 * Real.log (N : ℝ) + 8 / (r ^ 2 * Real.log (N : ℝ))) * M := by
    unfold zetaMollifierCircleL2Energy
    have h1 := mul_le_mul_of_nonneg_left hcenter_le (by positivity : (0 : ℝ) ≤ 12 * Real.log (N : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hcirc_le
      (by positivity : (0 : ℝ) ≤ 4 / (Real.pi * r ^ 2 * Real.log (N : ℝ)))
    have h2_simp : (4 / (Real.pi * r ^ 2 * Real.log (N : ℝ))) * ((2 * Real.pi) * M) =
        (8 / (r ^ 2 * Real.log (N : ℝ))) * M := by
      field_simp [hpi_pos.ne', hr.ne', hlogN_pos.ne']
      ring
    rw [h2_simp] at h2
    have hsum : 12 * Real.log (N : ℝ) * M + (8 / (r ^ 2 * Real.log (N : ℝ))) * M =
        (12 * Real.log (N : ℝ) + 8 / (r ^ 2 * Real.log (N : ℝ))) * M := by ring
    change 12 * Real.log (N : ℝ) *
        (∫ u in (-δ)..(T + δ),
          ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) +
      (4 / (Real.pi * r ^ 2 * Real.log (N : ℝ))) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ v in (-δ - r)..(T + δ + r),
            ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X
              (((σ + r * Real.cos θ : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) ≤ _
    linarith
  linarith

/-! ### Part 5: Master Theorem (`v0.178.0`) -/

/-- **Master Theorem (`v0.178.0`): Holomorphic Cauchy `L²` Derivative Elimination &
    Pure `L²` Value Zero-Layer Bound on `riemannZeta`**. -/
theorem zero_density_cauchy_L2_bridge_master_v0178 :
    (∀ {F : ℂ → ℂ} {s₀ : ℂ} {r R : ℝ}, 0 < r → r < R →
      DifferentiableOn ℂ F (Metric.ball s₀ R) →
      ‖deriv F s₀‖ ^ 2 ≤
        (2 * Real.pi * r ^ 2)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖F (s₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) ∧
    (∀ {X N : ℕ} {σ T r : ℝ}, 3 ≤ N → σ < 1 → 0 < r → r < 1 - σ → 0 ≤ T →
      ZeroDensityClassIIContourBridge.zetaMollifierSobolevEnergy X N σ T ≤
        zetaMollifierCircleL2Energy X N σ T r) ∧
    (∀ {X N : ℕ} {σ T r M : ℝ} (S : Finset ℝ),
      1 ≤ X → X ≤ N → 3 ≤ N → (N : ℝ) ≤ T → (1 : ℝ) / 2 ≤ σ → σ < 1 →
      0 < r → r < 1 - σ →
      (∀ t ∈ S, 0 ≤ t ∧ t ≤ T) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|) →
      (∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) →
      (∀ σ' : ℝ, σ - r ≤ σ' → σ' ≤ σ + r →
        (∫ v in (-(1 / Real.log (N : ℝ)) - r)..(T + 1 / Real.log (N : ℝ) + r),
          ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) ≤ M) →
      (S.card : ℝ) ≤
        4800 * T * (X : ℝ) ^ (1 - 2 * σ) * (Real.log T) ^ (6 : ℕ) +
        (12 * Real.log (N : ℝ) + 8 / (r ^ 2 * Real.log (N : ℝ))) * M) :=
  ⟨fun hr hrR hF => holomorphic_norm_deriv_sq_le_circle_L2 hr hrR hF,
   fun hN hσ hr hr1 hT => zetaMollifierSobolevEnergy_le_pure_L2 hN hσ hr hr1 hT,
   fun S hX hXN hN hNT hσ_lo hσ_hi hr hr1 hsub hsep hzero hM =>
     zero_density_riemannZeta_from_strip_L2_sup S hX hXN hN hNT hσ_lo hσ_hi hr hr1 hsub hsep hzero hM⟩

end ZeroDensityCauchyL2Bridge
end CompleteRiemannVerification

end

/-! ============================================================================
    SECTION H: Verbatim Kernel-Verified Euler–Maclaurin Analytic Continuation
    (`Stone7Step49Mobile`–`Stone7Step52Mobile`, from `PureAnalyticCore` v0.171.0)
    ============================================================================ -/

namespace CompleteRiemannVerification.Stone7Step49Mobile

open Complex Real Filter Topology MeasureTheory BigOperators

/-! ### Part III: Unconditional 1st & 2nd-Order Euler–Maclaurin Interval Identities -/

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => (f t : ℂ)) (f' : ℂ) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hf
  refine h.congr (fun t => ?_)
  simp [Function.comp_apply, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv]

private lemma ofReal_cpow_eq_euler {t : ℝ} (ht : 0 < t) (w : ℂ) :
    (t : ℂ) ^ w =
      ((Real.exp (Real.log t * w.re) * Real.cos (Real.log t * w.im) : ℝ) : ℂ) +
      ((Real.exp (Real.log t * w.re) * Real.sin (Real.log t * w.im) : ℝ) : ℂ) * Complex.I := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [Complex.cpow_def_of_ne_zero ht0, ← Complex.ofReal_log ht.le]
  have hmul : ((Real.log t : ℂ) * w) =
      ((Real.log t * w.re : ℝ) : ℂ) + ((Real.log t * w.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [hmul, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

private lemma hasDerivAt_ofReal_cpow_neg {x : ℝ} (hx : 0 < x) (w : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ w) (w * (x : ℂ) ^ (w - 1)) x := by
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hre_arg : HasDerivAt (fun t : ℝ => Real.log t * w.re) (x⁻¹ * w.re) x :=
    hlog.mul_const w.re
  have him_arg : HasDerivAt (fun t : ℝ => Real.log t * w.im) (x⁻¹ * w.im) x :=
    hlog.mul_const w.im
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (Real.log t * w.re))
      (Real.exp (Real.log x * w.re) * (x⁻¹ * w.re)) x :=
    hre_arg.exp
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (Real.log t * w.im))
      (-Real.sin (Real.log x * w.im) * (x⁻¹ * w.im)) x :=
    him_arg.cos
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (Real.log t * w.im))
      (Real.cos (Real.log x * w.im) * (x⁻¹ * w.im)) x :=
    him_arg.sin
  have hu : HasDerivAt (fun t : ℝ => Real.exp (Real.log t * w.re) * Real.cos (Real.log t * w.im))
      ((Real.exp (Real.log x * w.re) * (x⁻¹ * w.re)) * Real.cos (Real.log x * w.im) +
        Real.exp (Real.log x * w.re) * (-Real.sin (Real.log x * w.im) * (x⁻¹ * w.im))) x :=
    hexp.mul hcos
  have hv : HasDerivAt (fun t : ℝ => Real.exp (Real.log t * w.re) * Real.sin (Real.log t * w.im))
      ((Real.exp (Real.log x * w.re) * (x⁻¹ * w.re)) * Real.sin (Real.log x * w.im) +
        Real.exp (Real.log x * w.re) * (Real.cos (Real.log x * w.im) * (x⁻¹ * w.im))) x :=
    hexp.mul hsin
  have hsum := (hasDerivAt_ofReal_comp hu).add ((hasDerivAt_ofReal_comp hv).mul_const Complex.I)
  have heq : (fun t : ℝ => (t : ℂ) ^ w) =ᶠ[𝓝 x]
      (fun t : ℝ =>
        ((Real.exp (Real.log t * w.re) * Real.cos (Real.log t * w.im) : ℝ) : ℂ) +
        ((Real.exp (Real.log t * w.re) * Real.sin (Real.log t * w.im) : ℝ) : ℂ) * Complex.I) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Set.Ioi (0 : ℝ) from hx)] with t ht
    exact ofReal_cpow_eq_euler (Set.mem_Ioi.mp ht) w
  have hderiv_raw := hsum.congr_of_eventuallyEq heq
  convert hderiv_raw using 1
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hpow_sub : (x : ℂ) ^ (w - 1) = (x : ℂ) ^ w * ((x⁻¹ : ℝ) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero hx0, Complex.cpow_def_of_ne_zero hx0,
      mul_sub, mul_one, Complex.exp_sub, Complex.exp_log hx0, div_eq_mul_inv, Complex.ofReal_inv]
  rw [hpow_sub, ofReal_cpow_eq_euler hx w]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
    ring

/-- **THEOREM 49.5 (`eulerMaclaurin_B1_interval_identity` — UNCONDITIONAL)**:
    Exact 1st-order Euler–Maclaurin identity on `[n, n + 1]` for EVERY `s : ℂ` and `n ≥ 1`:
    `(1/2) * (n^(-s) + (n+1)^(-s)) - ∫_n^{n+1} x^(-s) dx = -s * ∫_n^{n+1} (x - n - 1/2) x^(-s-1) dx`. -/
theorem eulerMaclaurin_B1_interval_identity (s : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℂ) * (((n : ℝ) : ℂ) ^ (-s) + (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s)) -
      (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s)) =
      -s * (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        (((x - (n : ℝ) - 1 / 2 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 1)) := by
  set a : ℝ := (n : ℝ)
  set b : ℝ := ((n + 1 : ℕ) : ℝ)
  have ha_pos : 0 < a := by positivity
  have hab : a ≤ b := by simp [a, b]
  have hx_pos : ∀ x ∈ Set.uIcc a b, 0 < x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    linarith [hx.1]
  let F : ℝ → ℂ := fun x => (((x - a - 1 / 2 : ℝ) : ℂ)) * (x : ℂ) ^ (-s)
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt F ((x : ℂ) ^ (-s) + (-s) * ((((x - a - 1 / 2 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 1))) x := by
    intro x hx
    have hxp : 0 < x := hx_pos x hx
    have hlin : HasDerivAt (fun t : ℝ => (((t - a - 1 / 2 : ℝ) : ℂ))) 1 x := by
      have h1 : HasDerivAt (fun t : ℝ => t - a - 1 / 2) 1 x := by
        simpa using ((hasDerivAt_id x).sub_const a).sub_const (1 / 2 : ℝ)
      simpa using hasDerivAt_ofReal_comp h1
    have hpow := hasDerivAt_ofReal_cpow_neg hxp (-s)
    have hmul := hlin.mul hpow
    convert hmul using 1
    ring
  have hcont1 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s)) (Set.uIcc a b) := by
    intro x hx
    exact (hasDerivAt_ofReal_cpow_neg (hx_pos x hx) (-s)).continuousAt.continuousWithinAt
  have hcont2 : ContinuousOn
      (fun x : ℝ => (((x - a - 1 / 2 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 1)) (Set.uIcc a b) := by
    intro x hx
    have hc1 : ContinuousAt (fun t : ℝ => (((t - a - 1 / 2 : ℝ) : ℂ))) x :=
      Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_id.sub continuousAt_const).sub continuousAt_const)
    have hc2 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-s - 1)) x :=
      (hasDerivAt_ofReal_cpow_neg (hx_pos x hx) (-s - 1)).continuousAt
    exact (hc1.mul hc2).continuousWithinAt
  have hint1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) MeasureTheory.volume a b :=
    hcont1.intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun x : ℝ => (((x - a - 1 / 2 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 1)) MeasureTheory.volume a b :=
    hcont2.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add (hint2.const_mul (-s)))
  rw [intervalIntegral.integral_add hint1 (hint2.const_mul (-s)),
    intervalIntegral.integral_const_mul] at hftc
  have hFb : F b = (1 / 2 : ℂ) * (b : ℂ) ^ (-s) := by
    simp only [F, a, b]
    congr 1
    push_cast; ring
  have hFa : F a = -(1 / 2 : ℂ) * (a : ℂ) ^ (-s) := by
    simp only [F, a]
    congr 1
    push_cast; ring
  rw [hFb, hFa] at hftc
  linear_combination -hftc

/-- Sharp Bernoulli `B₂(u) = u² - u + 1/6` bound `|B₂(u)| ≤ 1/6` on `[0, 1]`. -/
theorem abs_bernoulli2_le_one_sixth {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |u ^ 2 - u + 1 / 6| ≤ 1 / 6 := by
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (u - 1 / 2)]
  · nlinarith

/-- **THEOREM 49.6 (`eulerMaclaurin_B2_interval_identity_and_bound` — UNCONDITIONAL)**:
    Exact 2nd-order Euler–Maclaurin identity on `[n, n + 1]` for EVERY `s : ℂ` and `n ≥ 1`,
    together with the explicit remainder norm bound:
    `‖-(s*(s+1)/2) * ∫_n^{n+1} B₂(x - n) x^(-s-2) dx‖ ≤ (‖s‖ * ‖s+1‖ / 12) * ∫_n^{n+1} x^(-Re s - 2) dx`. -/
theorem eulerMaclaurin_B2_interval_identity_and_bound (s : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ((1 / 2 : ℂ) * (((n : ℝ) : ℂ) ^ (-s) + (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s)) -
      (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s)) -
      (s / 12) * (((n : ℝ) : ℂ) ^ (-s - 1) - (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s - 1)) =
      -(s * (s + 1) / 2) * (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((((x - (n : ℝ)) ^ 2 - (x - (n : ℝ)) + 1 / 6 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 2))) ∧
    (‖-(s * (s + 1) / 2) * (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((((x - (n : ℝ)) ^ 2 - (x - (n : ℝ)) + 1 / 6 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 2))‖ ≤
      (‖s‖ * ‖s + 1‖ / 12) * (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), x ^ (-s.re - 2))) := by
  set a : ℝ := (n : ℝ)
  set b : ℝ := ((n + 1 : ℕ) : ℝ)
  have ha_pos : 0 < a := by positivity
  have hab : a ≤ b := by simp [a, b]
  have hx_pos : ∀ x ∈ Set.uIcc a b, 0 < x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    linarith [hx.1]
  let F2 : ℝ → ℂ := fun x =>
    ((((x - a) ^ 2 - (x - a) + 1 / 6 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 1)
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt F2
        ((2 : ℂ) * ((((x - a - 1 / 2 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 1)) +
          (-(s + 1)) * (((((x - a) ^ 2 - (x - a) + 1 / 6 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 2))) x := by
    intro x hx
    have hxp : 0 < x := hx_pos x hx
    have hpoly_r : HasDerivAt (fun t : ℝ => (t - a) ^ 2 - (t - a) + 1 / 6) (2 * (x - a - 1 / 2)) x := by
      have ht : HasDerivAt (fun t : ℝ => t - a) 1 x := by simpa using (hasDerivAt_id x).sub_const a
      have h1 := ((ht.pow 2).sub ht).add_const (1 / 6 : ℝ)
      convert h1 using 1
      ring
    have hpoly : HasDerivAt (fun t : ℝ => ((((t - a) ^ 2 - (t - a) + 1 / 6 : ℝ) : ℂ)))
        (((2 * (x - a - 1 / 2) : ℝ) : ℂ)) x :=
      hasDerivAt_ofReal_comp hpoly_r
    have hpow := hasDerivAt_ofReal_cpow_neg hxp (-s - 1)
    have hmul := hpoly.mul hpow
    have hexp : -s - 1 - 1 = -s - 2 := by ring
    rw [hexp] at hmul
    convert hmul using 1
    push_cast; ring
  have hcont1 : ContinuousOn
      (fun x : ℝ => (((x - a - 1 / 2 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 1)) (Set.uIcc a b) := by
    intro x hx
    have hc1 : ContinuousAt (fun t : ℝ => (((t - a - 1 / 2 : ℝ) : ℂ))) x :=
      Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_id.sub continuousAt_const).sub continuousAt_const)
    have hc2 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-s - 1)) x :=
      (hasDerivAt_ofReal_cpow_neg (hx_pos x hx) (-s - 1)).continuousAt
    exact (hc1.mul hc2).continuousWithinAt
  have hcont2 : ContinuousOn
      (fun x : ℝ => ((((x - a) ^ 2 - (x - a) + 1 / 6 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 2)) (Set.uIcc a b) := by
    intro x hx
    have hc1 : ContinuousAt (fun t : ℝ => ((((t - a) ^ 2 - (t - a) + 1 / 6 : ℝ) : ℂ))) x :=
      Complex.continuous_ofReal.continuousAt.comp
        ((((continuousAt_id.sub continuousAt_const).pow 2).sub
          (continuousAt_id.sub continuousAt_const)).add continuousAt_const)
    have hc2 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-s - 2)) x :=
      (hasDerivAt_ofReal_cpow_neg (hx_pos x hx) (-s - 2)).continuousAt
    exact (hc1.mul hc2).continuousWithinAt
  have hint1 : IntervalIntegrable
      (fun x : ℝ => (((x - a - 1 / 2 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 1)) MeasureTheory.volume a b :=
    hcont1.intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun x : ℝ => ((((x - a) ^ 2 - (x - a) + 1 / 6 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 2)) MeasureTheory.volume a b :=
    hcont2.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hint1.const_mul (2 : ℂ)).add (hint2.const_mul (-(s + 1))))
  rw [intervalIntegral.integral_add (hint1.const_mul (2 : ℂ)) (hint2.const_mul (-(s + 1))),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  have hFb : F2 b = (1 / 6 : ℂ) * (b : ℂ) ^ (-s - 1) := by
    simp only [F2, a, b]
    congr 1
    push_cast; ring
  have hFa : F2 a = (1 / 6 : ℂ) * (a : ℂ) ^ (-s - 1) := by
    simp only [F2, a]
    congr 1
    push_cast; ring
  rw [hFb, hFa] at hftc
  have hB1 := eulerMaclaurin_B1_interval_identity s hn
  constructor
  · linear_combination hB1 - (s / 2) * hftc
  · rw [norm_mul]
    have hcoeff : ‖-(s * (s + 1) / 2)‖ = ‖s‖ * ‖s + 1‖ / 2 := by
      rw [norm_neg, norm_div, norm_mul]
      norm_num
    rw [hcoeff]
    have hbound_int :
        ‖∫ x in a..b, ((((x - a) ^ 2 - (x - a) + 1 / 6 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 2)‖ ≤
        ∫ x in a..b, (1 / 6 : ℝ) * x ^ (-s.re - 2) := by
      have hcont_rhs : ContinuousOn (fun x : ℝ => (1 / 6 : ℝ) * x ^ (-s.re - 2)) (Set.uIcc a b) := by
        intro x hx
        exact (continuousAt_const.mul
          (Real.continuousAt_rpow_const x (-s.re - 2) (Or.inl (hx_pos x hx).ne'))).continuousWithinAt
      apply intervalIntegral.norm_integral_le_of_norm_le hab _ hcont_rhs.intervalIntegrable
      filter_upwards with x hx
      have hxp : 0 < x := by linarith [hx.1]
      have hu0 : 0 ≤ x - a := by linarith [hx.1]
      have hu1 : x - a ≤ 1 := by
        have hba : b - a = 1 := by simp [a, b]
        linarith [hx.2]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hcpow_norm : ‖(x : ℂ) ^ (-s - 2)‖ = x ^ (-s.re - 2) := by
        have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxp.ne'
        rw [Complex.cpow_def_of_ne_zero hx0, Complex.norm_exp, ← Complex.ofReal_log hxp.le]
        have hre : ((Real.log x : ℂ) * (-s - 2)).re = Real.log x * (-s.re - 2) := by
          simp [Complex.mul_re]
        rw [hre, Real.rpow_def_of_pos hxp]
      rw [hcpow_norm]
      exact mul_le_mul_of_nonneg_right (abs_bernoulli2_le_one_sixth hu0 hu1)
        (Real.rpow_pos_of_pos hxp _).le
    rw [intervalIntegral.integral_const_mul] at hbound_int
    have hc_nonneg : 0 ≤ ‖s‖ * ‖s + 1‖ / 2 := by positivity
    calc ‖s‖ * ‖s + 1‖ / 2 *
          ‖∫ x in a..b, ((((x - a) ^ 2 - (x - a) + 1 / 6 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 2)‖
        ≤ ‖s‖ * ‖s + 1‖ / 2 * ((1 / 6 : ℝ) * ∫ x in a..b, x ^ (-s.re - 2)) :=
          mul_le_mul_of_nonneg_left hbound_int hc_nonneg
      _ = (‖s‖ * ‖s + 1‖ / 12) * ∫ x in a..b, x ^ (-s.re - 2) := by ring

end CompleteRiemannVerification.Stone7Step49Mobile

namespace CompleteRiemannVerification.Stone7Step50Mobile

open CompleteRiemannVerification.Stone7Step49Mobile
open Filter Topology

private lemma hasDerivAt_ofReal_cpow_step50 {x : ℝ} (hx : 0 < x) (w : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ w) (w * (x : ℂ) ^ (w - 1)) x := by
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hre_arg : HasDerivAt (fun t : ℝ => Real.log t * w.re) (x⁻¹ * w.re) x :=
    hlog.mul_const w.re
  have him_arg : HasDerivAt (fun t : ℝ => Real.log t * w.im) (x⁻¹ * w.im) x :=
    hlog.mul_const w.im
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (Real.log t * w.re))
      (Real.exp (Real.log x * w.re) * (x⁻¹ * w.re)) x := hre_arg.exp
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (Real.log t * w.im))
      (-Real.sin (Real.log x * w.im) * (x⁻¹ * w.im)) x := him_arg.cos
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (Real.log t * w.im))
      (Real.cos (Real.log x * w.im) * (x⁻¹ * w.im)) x := him_arg.sin
  have hu := hexp.mul hcos
  have hv := hexp.mul hsin
  have hofR : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' x →
      HasDerivAt (fun t : ℝ => (f t : ℂ)) (f' : ℂ) x := by
    intro f f' hf
    rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hf
    refine h.congr (fun t => ?_)
    simp [Function.comp_apply, Complex.real_smul, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_inv]
  have heuler : ∀ {t : ℝ}, 0 < t → (t : ℂ) ^ w =
      ((Real.exp (Real.log t * w.re) * Real.cos (Real.log t * w.im) : ℝ) : ℂ) +
      ((Real.exp (Real.log t * w.re) * Real.sin (Real.log t * w.im) : ℝ) : ℂ) * Complex.I := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [Complex.cpow_def_of_ne_zero ht0, ← Complex.ofReal_log ht.le]
    have hmul : ((Real.log t : ℂ) * w) =
        ((Real.log t * w.re : ℝ) : ℂ) + ((Real.log t * w.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    rw [hmul, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hsum := (hofR hu).add ((hofR hv).mul_const Complex.I)
  have heq : (fun t : ℝ => (t : ℂ) ^ w) =ᶠ[𝓝 x]
      (fun t : ℝ =>
        ((Real.exp (Real.log t * w.re) * Real.cos (Real.log t * w.im) : ℝ) : ℂ) +
        ((Real.exp (Real.log t * w.re) * Real.sin (Real.log t * w.im) : ℝ) : ℂ) * Complex.I) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Set.Ioi (0 : ℝ) from hx)] with t ht
    exact heuler (Set.mem_Ioi.mp ht)
  have hderiv_raw := hsum.congr_of_eventuallyEq heq
  convert hderiv_raw using 1
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hpow_sub : (x : ℂ) ^ (w - 1) = (x : ℂ) ^ w * ((x⁻¹ : ℝ) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero hx0, Complex.cpow_def_of_ne_zero hx0,
      mul_sub, mul_one, Complex.exp_sub, Complex.exp_log hx0, div_eq_mul_inv, Complex.ofReal_inv]
  rw [hpow_sub, heuler hx]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
    ring

private lemma intervalIntegrable_ofReal_cpow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (w : ℂ) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ w) MeasureTheory.volume a b := by
  have hcont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ w) (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact (hasDerivAt_ofReal_cpow_step50 (lt_of_lt_of_le ha hx.1) w).continuousAt.continuousWithinAt
  exact hcont.intervalIntegrable

private lemma intervalIntegrable_real_rpow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (r : ℝ) :
    IntervalIntegrable (fun x : ℝ => x ^ r) MeasureTheory.volume a b := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ r) (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    exact (Real.continuousAt_rpow_const x r (Or.inl hxp.ne')).continuousWithinAt
  exact hcont.intervalIntegrable

/-- **THEOREM 50.1 (`eulerMaclaurin_B2_sum_identity_and_bound` — UNCONDITIONAL)**:
    Exact finite telescoping 2nd-order Euler-Maclaurin identity on `[N, N + K]` for all
    `s : ℂ`, `1 ≤ N`, `K : ℕ`, plus the explicit integral remainder norm bound. -/
theorem eulerMaclaurin_B2_sum_identity_and_bound (s : ℂ) {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    ((∑ j ∈ Finset.range K,
        (1 / 2 : ℂ) * ((((N + j : ℕ) : ℝ) : ℂ) ^ (-s) + (((N + j + 1 : ℕ) : ℝ) : ℂ) ^ (-s))) -
      (∫ x in (N : ℝ)..((N + K : ℕ) : ℝ), (x : ℂ) ^ (-s)) -
      (s / 12) * (((N : ℝ) : ℂ) ^ (-s - 1) - (((N + K : ℕ) : ℝ) : ℂ) ^ (-s - 1)) =
      ∑ j ∈ Finset.range K,
        -(s * (s + 1) / 2) * (∫ x in ((N + j : ℕ) : ℝ)..((N + j + 1 : ℕ) : ℝ),
          ((((x - ((N + j : ℕ) : ℝ)) ^ 2 - (x - ((N + j : ℕ) : ℝ)) + 1 / 6 : ℝ) : ℂ)) *
            (x : ℂ) ^ (-s - 2))) ∧
    (‖∑ j ∈ Finset.range K,
        -(s * (s + 1) / 2) * (∫ x in ((N + j : ℕ) : ℝ)..((N + j + 1 : ℕ) : ℝ),
          ((((x - ((N + j : ℕ) : ℝ)) ^ 2 - (x - ((N + j : ℕ) : ℝ)) + 1 / 6 : ℝ) : ℂ)) *
            (x : ℂ) ^ (-s - 2))‖ ≤
      (‖s‖ * ‖s + 1‖ / 12) * (∫ x in (N : ℝ)..((N + K : ℕ) : ℝ), x ^ (-s.re - 2))) := by
  induction K with
  | zero =>
    simp
  | succ k ih =>
    have hstep := eulerMaclaurin_B2_interval_identity_and_bound s (show 1 ≤ N + k by omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hNk_pos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
    have h1 : (N : ℝ) ≤ ((N + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N k
    have h2 : ((N + k : ℕ) : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ (N + k)
    have hadd_c :
        (∫ x in (N : ℝ)..((N + (k + 1) : ℕ) : ℝ), (x : ℂ) ^ (-s)) =
        (∫ x in (N : ℝ)..((N + k : ℕ) : ℝ), (x : ℂ) ^ (-s)) +
        (∫ x in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s)) := by
      have heq : N + (k + 1) = N + k + 1 := by omega
      rw [heq]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_ofReal_cpow hN_pos h1 (-s))
        (intervalIntegrable_ofReal_cpow hNk_pos h2 (-s))).symm
    have hadd_r :
        (∫ x in (N : ℝ)..((N + (k + 1) : ℕ) : ℝ), x ^ (-s.re - 2)) =
        (∫ x in (N : ℝ)..((N + k : ℕ) : ℝ), x ^ (-s.re - 2)) +
        (∫ x in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ), x ^ (-s.re - 2)) := by
      have heq : N + (k + 1) = N + k + 1 := by omega
      rw [heq]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_real_rpow hN_pos h1 (-s.re - 2))
        (intervalIntegrable_real_rpow hNk_pos h2 (-s.re - 2))).symm
    constructor
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hadd_c]
      have hcast : ((N + (k + 1) : ℕ) : ℝ) = ((N + k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show N + (k + 1) = N + k + 1 by omega)
      rw [hcast]
      linear_combination ih.1 + hstep.1
    · rw [Finset.sum_range_succ, hadd_r]
      calc ‖(∑ j ∈ Finset.range k,
              -(s * (s + 1) / 2) * (∫ x in ((N + j : ℕ) : ℝ)..((N + j + 1 : ℕ) : ℝ),
                ((((x - ((N + j : ℕ) : ℝ)) ^ 2 - (x - ((N + j : ℕ) : ℝ)) + 1 / 6 : ℝ) : ℂ)) *
                  (x : ℂ) ^ (-s - 2))) +
            -(s * (s + 1) / 2) * (∫ x in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ),
              ((((x - ((N + k : ℕ) : ℝ)) ^ 2 - (x - ((N + k : ℕ) : ℝ)) + 1 / 6 : ℝ) : ℂ)) *
                (x : ℂ) ^ (-s - 2))‖
          ≤ ‖∑ j ∈ Finset.range k,
              -(s * (s + 1) / 2) * (∫ x in ((N + j : ℕ) : ℝ)..((N + j + 1 : ℕ) : ℝ),
                ((((x - ((N + j : ℕ) : ℝ)) ^ 2 - (x - ((N + j : ℕ) : ℝ)) + 1 / 6 : ℝ) : ℂ)) *
                  (x : ℂ) ^ (-s - 2))‖ +
            ‖-(s * (s + 1) / 2) * (∫ x in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ),
              ((((x - ((N + k : ℕ) : ℝ)) ^ 2 - (x - ((N + k : ℕ) : ℝ)) + 1 / 6 : ℝ) : ℂ)) *
                (x : ℂ) ^ (-s - 2))‖ := norm_add_le _ _
        _ ≤ (‖s‖ * ‖s + 1‖ / 12) * (∫ x in (N : ℝ)..((N + k : ℕ) : ℝ), x ^ (-s.re - 2)) +
            (‖s‖ * ‖s + 1‖ / 12) * (∫ x in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ), x ^ (-s.re - 2)) :=
            add_le_add ih.2 hstep.2
        _ = (‖s‖ * ‖s + 1‖ / 12) *
              ((∫ x in (N : ℝ)..((N + k : ℕ) : ℝ), x ^ (-s.re - 2)) +
               (∫ x in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ), x ^ (-s.re - 2))) := by ring

/-- **THEOREM 50.2 (`eulerMaclaurin_tail_integral_eq_and_bound` — UNCONDITIONAL)**:
    Exact evaluation of `∫_a^b x^(-σ - 2) dx = (a^(-σ - 1) - b^(-σ - 1)) / (σ + 1)`
    and uniform upper bound `≤ a^(-σ - 1) / (σ + 1)` for `σ > -1` and `0 < a ≤ b`. -/
theorem eulerMaclaurin_tail_integral_eq_and_bound {a b σ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hσ : -1 < σ) :
    (∫ x in a..b, x ^ (-σ - 2)) = (a ^ (-σ - 1) - b ^ (-σ - 1)) / (σ + 1) ∧
    (∫ x in a..b, x ^ (-σ - 2)) ≤ a ^ (-σ - 1) / (σ + 1) := by
  have hpos : 0 < σ + 1 := by linarith
  have hne : σ + 1 ≠ 0 := hpos.ne'
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => -(t ^ (-σ - 1)) / (σ + 1)) (x ^ (-σ - 2)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    have hp : HasDerivAt (fun t : ℝ => t ^ (-σ - 1)) ((-σ - 1) * x ^ (-σ - 1 - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hxp.ne')
    have h1 := hp.neg.div_const (σ + 1)
    convert h1 using 1
    have hexp : -σ - 1 - 1 = -σ - 2 := by ring
    rw [hexp]
    field_simp [hne]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_real_rpow ha hab (-σ - 2))
  have heq : (∫ x in a..b, x ^ (-σ - 2)) = (a ^ (-σ - 1) - b ^ (-σ - 1)) / (σ + 1) := by
    rw [hftc]; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hb_nonneg : 0 ≤ b ^ (-σ - 1) := (Real.rpow_pos_of_pos (lt_of_lt_of_le ha hab) _).le
  exact div_le_div_of_nonneg_right (by linarith) hpos.le

/-- **THEOREM 50.3 (`eulerMaclaurin_main_integral_eval` — UNCONDITIONAL)**:
    Exact evaluation `∫_a^b x^(-s) dx = (b^(1 - s) - a^(1 - s)) / (1 - s)`
    for every `s ≠ 1` and `0 < a ≤ b`. -/
theorem eulerMaclaurin_main_integral_eval {s : ℂ} (hs : s ≠ 1) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, (x : ℂ) ^ (-s)) = ((b : ℂ) ^ (1 - s) - (a : ℂ) ^ (1 - s)) / (1 - s) := by
  have hne : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s) / (1 - s)) ((x : ℂ) ^ (-s)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    have hp := (hasDerivAt_ofReal_cpow_step50 hxp (1 - s)).div_const (1 - s)
    convert hp using 1
    have hexp : 1 - s - 1 = -s := by ring
    rw [hexp]
    field_simp [hne]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_ofReal_cpow ha hab (-s))
  rw [hftc]; ring

/-- **THEOREM 50.4 (`eulerMaclaurin_trapezoidal_sum_eq` — UNCONDITIONAL)**:
    Exact trapezoidal re-indexing identity for any `f : ℕ → ℂ`, `N : ℕ`, `K : ℕ`. -/
theorem eulerMaclaurin_trapezoidal_sum_eq (f : ℕ → ℂ) (N K : ℕ) :
    (∑ j ∈ Finset.range K, (1 / 2 : ℂ) * (f (N + j) + f (N + j + 1))) +
      (1 / 2 : ℂ) * (f N + f (N + K)) =
    ∑ j ∈ Finset.range (K + 1), f (N + j) := by
  induction K with
  | zero =>
    simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j => f (N + j))]
    have hidx : N + (k + 1) = N + k + 1 := by omega
    rw [hidx]
    linear_combination ih

/-- **THEOREM 50.5 (`zeta_eulerMaclaurin_partial_sum_explicit_bound` — UNCONDITIONAL)**:
    All-in-one 2nd-order Euler-Maclaurin analytic-continuation formula for partial sums
    `∑_{n=1}^{N+K} n^(-s)` for all `s : ℂ` with `s ≠ 1`, `-1 < s.re`, and `1 ≤ N`, `K : ℕ`,
    with explicit closed-form tail remainder bound `(‖s‖ * ‖s + 1‖ / (12 * (s.re + 1))) * N^(-s.re - 1)`. -/
theorem zeta_eulerMaclaurin_partial_sum_explicit_bound {s : ℂ} (hs : s ≠ 1) (hσ : -1 < s.re)
    {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    ‖(∑ j ∈ Finset.range (K + 1), (((N + j : ℕ) : ℝ) : ℂ) ^ (-s)) -
      ((1 / 2 : ℂ) * (((N : ℝ) : ℂ) ^ (-s) + (((N + K : ℕ) : ℝ) : ℂ) ^ (-s)) +
       ((((N + K : ℕ) : ℝ) : ℂ) ^ (1 - s) - ((N : ℝ) : ℂ) ^ (1 - s)) / (1 - s) +
       (s / 12) * (((N : ℝ) : ℂ) ^ (-s - 1) - (((N + K : ℕ) : ℝ) : ℂ) ^ (-s - 1)))‖ ≤
    (‖s‖ * ‖s + 1‖ / (12 * (s.re + 1))) * (N : ℝ) ^ (-s.re - 1) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNK : (N : ℝ) ≤ ((N + K : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N K
  have hsum := eulerMaclaurin_B2_sum_identity_and_bound s hN K
  have hint := eulerMaclaurin_main_integral_eval hs hN_pos hNK
  have htrap := eulerMaclaurin_trapezoidal_sum_eq (fun m : ℕ => ((m : ℝ) : ℂ) ^ (-s)) N K
  have hdiff_eq :
      (∑ j ∈ Finset.range (K + 1), (((N + j : ℕ) : ℝ) : ℂ) ^ (-s)) -
        ((1 / 2 : ℂ) * (((N : ℝ) : ℂ) ^ (-s) + (((N + K : ℕ) : ℝ) : ℂ) ^ (-s)) +
         ((((N + K : ℕ) : ℝ) : ℂ) ^ (1 - s) - ((N : ℝ) : ℂ) ^ (1 - s)) / (1 - s) +
         (s / 12) * (((N : ℝ) : ℂ) ^ (-s - 1) - (((N + K : ℕ) : ℝ) : ℂ) ^ (-s - 1))) =
      ∑ j ∈ Finset.range K,
        -(s * (s + 1) / 2) * (∫ x in ((N + j : ℕ) : ℝ)..((N + j + 1 : ℕ) : ℝ),
          ((((x - ((N + j : ℕ) : ℝ)) ^ 2 - (x - ((N + j : ℕ) : ℝ)) + 1 / 6 : ℝ) : ℂ)) *
            (x : ℂ) ^ (-s - 2)) := by
    rw [← hint, ← htrap]
    linear_combination hsum.1
  rw [hdiff_eq]
  have htail := (eulerMaclaurin_tail_integral_eq_and_bound hN_pos hNK hσ).2
  have hc_nonneg : 0 ≤ ‖s‖ * ‖s + 1‖ / 12 := by positivity
  calc ‖∑ j ∈ Finset.range K,
          -(s * (s + 1) / 2) * (∫ x in ((N + j : ℕ) : ℝ)..((N + j + 1 : ℕ) : ℝ),
            ((((x - ((N + j : ℕ) : ℝ)) ^ 2 - (x - ((N + j : ℕ) : ℝ)) + 1 / 6 : ℝ) : ℂ)) *
              (x : ℂ) ^ (-s - 2))‖
      ≤ (‖s‖ * ‖s + 1‖ / 12) * (∫ x in (N : ℝ)..((N + K : ℕ) : ℝ), x ^ (-s.re - 2)) := hsum.2
    _ ≤ (‖s‖ * ‖s + 1‖ / 12) * ((N : ℝ) ^ (-s.re - 1) / (s.re + 1)) :=
        mul_le_mul_of_nonneg_left htail hc_nonneg
    _ = (‖s‖ * ‖s + 1‖ / (12 * (s.re + 1))) * (N : ℝ) ^ (-s.re - 1) := by
        rw [div_mul_div_comm, ← div_mul_eq_mul_div]

/-- **THEOREM 50.6 (`eulerMaclaurin_critical_line_tail_error_bound` — UNCONDITIONAL)**:
    Explicit critical-line specialization (`s = 1/2 + it`):
    remainder is uniformly bounded by `(‖1/2 + it‖ * ‖3/2 + it‖ / 18) * N^(-3/2)` for all
    `t : ℝ`, `1 ≤ N`, `K : ℕ`. -/
theorem eulerMaclaurin_critical_line_tail_error_bound (t : ℝ) {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    ‖(∑ j ∈ Finset.range (K + 1), (((N + j : ℕ) : ℝ) : ℂ) ^ (-s)) -
      ((1 / 2 : ℂ) * (((N : ℝ) : ℂ) ^ (-s) + (((N + K : ℕ) : ℝ) : ℂ) ^ (-s)) +
       ((((N + K : ℕ) : ℝ) : ℂ) ^ (1 - s) - ((N : ℝ) : ℂ) ^ (1 - s)) / (1 - s) +
       (s / 12) * (((N : ℝ) : ℂ) ^ (-s - 1) - (((N + K : ℕ) : ℝ) : ℂ) ^ (-s - 1)))‖ ≤
    (‖s‖ * ‖s + 1‖ / 18) * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
  intro s
  have hre : s.re = 1 / 2 := by
    simp [s, Complex.add_re, Complex.mul_re]
  have hs_ne : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [hre] at this
  have hσ : -1 < s.re := by linarith
  have h := zeta_eulerMaclaurin_partial_sum_explicit_bound hs_ne hσ hN K
  rw [hre] at h
  have h1 : (12 : ℝ) * (1 / 2 + 1) = 18 := by norm_num
  have h2 : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  rw [h1, h2] at h
  exact h

/-- **THEOREM 50.7 (`step50_mobile_grand_master` — UNCONDITIONAL)**:
    Seals all Step 50 telescoping Euler-Maclaurin, exact power-rule integral,
    analytic-continuation partial-sum, and critical-line remainder-bound theorems. -/
theorem step50_mobile_grand_master :
    (∀ (s : ℂ) {N : ℕ}, 1 ≤ N → ∀ K : ℕ,
      ‖∑ j ∈ Finset.range K,
          -(s * (s + 1) / 2) * (∫ x in ((N + j : ℕ) : ℝ)..((N + j + 1 : ℕ) : ℝ),
            ((((x - ((N + j : ℕ) : ℝ)) ^ 2 - (x - ((N + j : ℕ) : ℝ)) + 1 / 6 : ℝ) : ℂ)) *
              (x : ℂ) ^ (-s - 2))‖ ≤
        (‖s‖ * ‖s + 1‖ / 12) * (∫ x in (N : ℝ)..((N + K : ℕ) : ℝ), x ^ (-s.re - 2))) ∧
    (∀ {a b σ : ℝ}, 0 < a → a ≤ b → -1 < σ →
      (∫ x in a..b, x ^ (-σ - 2)) = (a ^ (-σ - 1) - b ^ (-σ - 1)) / (σ + 1)) ∧
    (∀ {s : ℂ}, s ≠ 1 → ∀ {a b : ℝ}, 0 < a → a ≤ b →
      (∫ x in a..b, (x : ℂ) ^ (-s)) = ((b : ℂ) ^ (1 - s) - (a : ℂ) ^ (1 - s)) / (1 - s)) ∧
    (∀ (t : ℝ) {N : ℕ}, 1 ≤ N → ∀ K : ℕ,
      let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
      ‖(∑ j ∈ Finset.range (K + 1), (((N + j : ℕ) : ℝ) : ℂ) ^ (-s)) -
        ((1 / 2 : ℂ) * (((N : ℝ) : ℂ) ^ (-s) + (((N + K : ℕ) : ℝ) : ℂ) ^ (-s)) +
         ((((N + K : ℕ) : ℝ) : ℂ) ^ (1 - s) - ((N : ℝ) : ℂ) ^ (1 - s)) / (1 - s) +
         (s / 12) * (((N : ℝ) : ℂ) ^ (-s - 1) - (((N + K : ℕ) : ℝ) : ℂ) ^ (-s - 1)))‖ ≤
      (‖s‖ * ‖s + 1‖ / 18) * (N : ℝ) ^ (-(3 / 2 : ℝ))) :=
  ⟨fun s _ hN K => (eulerMaclaurin_B2_sum_identity_and_bound s hN K).2,
   fun ha hab hσ => (eulerMaclaurin_tail_integral_eq_and_bound ha hab hσ).1,
   fun hs _ _ ha hab => eulerMaclaurin_main_integral_eval hs ha hab,
   fun t _ hN K => eulerMaclaurin_critical_line_tail_error_bound t hN K⟩

end CompleteRiemannVerification.Stone7Step50Mobile

namespace CompleteRiemannVerification.Stone7Step51Mobile

open CompleteRiemannVerification.Stone7Step49Mobile
open CompleteRiemannVerification.Stone7Step50Mobile
open Filter Topology

/-- Individual 2nd-order Euler-Maclaurin remainder integral on `[N + j, N + j + 1]`. -/
noncomputable def emRemTerm (s : ℂ) (N j : ℕ) : ℂ :=
  -(s * (s + 1) / 2) * (∫ x in ((N + j : ℕ) : ℝ)..((N + j + 1 : ℕ) : ℝ),
    ((((x - ((N + j : ℕ) : ℝ)) ^ 2 - (x - ((N + j : ℕ) : ℝ)) + 1 / 6 : ℝ) : ℂ)) *
      (x : ℂ) ^ (-s - 2))

/-- Closed-form 2nd-order Euler-Maclaurin main approximant to `ζ(s)` with cutoff `N`. -/
noncomputable def emApprox (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.Ico 1 N, ((n : ℝ) : ℂ) ^ (-s)) +
  (1 / 2 : ℂ) * ((N : ℝ) : ℂ) ^ (-s) +
  ((N : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
  (s / 12) * ((N : ℝ) : ℂ) ^ (-s - 1)

/-- Exact 2nd-order Euler-Maclaurin analytic continuation formula for `ζ(s)`
    convergent on `{s : ℂ | -1 < s.re ∧ s ≠ 1}`. -/
noncomputable def eulerMaclaurinZeta (N : ℕ) (s : ℂ) : ℂ :=
  emApprox N s + ∑' j : ℕ, emRemTerm s N j

/-- **THEOREM 51.1 (`tendsto_natCast_cpow_atTop_zero` — UNCONDITIONAL)**:
    For every `w : ℂ` with `w.re < 0` and every `N : ℕ`, `((N + K : ℕ) : ℝ) ^ w → 0` as `K → ∞`. -/
theorem tendsto_natCast_cpow_atTop_zero (N : ℕ) {w : ℂ} (hw : w.re < 0) :
    Tendsto (fun K : ℕ => (((N + K : ℕ) : ℝ) : ℂ) ^ w) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hp : 0 < -w.re := by linarith
  have hreal : Tendsto (fun x : ℝ => x ^ (-(-w.re))) atTop (𝓝 0) := tendsto_rpow_neg_atTop hp
  have hneg : -(-w.re) = w.re := neg_neg w.re
  rw [hneg] at hreal
  have hcast : Tendsto (fun K : ℕ => ((N + K : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      ((tendsto_add_atTop_nat N).congr (fun K => Nat.add_comm K N))
  refine (hreal.comp hcast).congr (fun K => ?_)
  dsimp only [Function.comp_apply]
  by_cases h : 0 < N + K
  · have hpos : (0 : ℝ) < ((N + K : ℕ) : ℝ) := by exact_mod_cast h
    exact (Complex.norm_cpow_eq_rpow_re_of_pos hpos w).symm
  · have h0 : N + K = 0 := Nat.eq_zero_of_not_pos h
    have hw_ne : w ≠ 0 := by intro hw0; subst hw0; simp at hw
    rw [h0]
    simp [Real.zero_rpow hw.ne, Complex.zero_cpow hw_ne]

/-- **THEOREM 51.2 (`eulerMaclaurin_main_approx_tendsto` — UNCONDITIONAL)**:
    For `1 < s.re` and `1 ≤ N`, the Step 50 partial-sum Euler-Maclaurin main term
    converges as `K → ∞` to `(1/2) N^(-s) + N^(1-s)/(s-1) + (s/12) N^(-s-1)`. -/
theorem eulerMaclaurin_main_approx_tendsto {s : ℂ} (hs : 1 < s.re) (N : ℕ) :
    Tendsto
      (fun K : ℕ =>
        (1 / 2 : ℂ) * (((N : ℝ) : ℂ) ^ (-s) + (((N + K : ℕ) : ℝ) : ℂ) ^ (-s)) +
        ((((N + K : ℕ) : ℝ) : ℂ) ^ (1 - s) - ((N : ℝ) : ℂ) ^ (1 - s)) / (1 - s) +
        (s / 12) * (((N : ℝ) : ℂ) ^ (-s - 1) - (((N + K : ℕ) : ℝ) : ℂ) ^ (-s - 1)))
      atTop
      (𝓝 ((1 / 2 : ℂ) * ((N : ℝ) : ℂ) ^ (-s) +
          ((N : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
          (s / 12) * ((N : ℝ) : ℂ) ^ (-s - 1))) := by
  have h1 : Tendsto (fun K : ℕ => (((N + K : ℕ) : ℝ) : ℂ) ^ (-s)) atTop (𝓝 0) :=
    tendsto_natCast_cpow_atTop_zero N (by simp; linarith)
  have h2 : Tendsto (fun K : ℕ => (((N + K : ℕ) : ℝ) : ℂ) ^ (1 - s)) atTop (𝓝 0) :=
    tendsto_natCast_cpow_atTop_zero N (by simp; linarith)
  have h3 : Tendsto (fun K : ℕ => (((N + K : ℕ) : ℝ) : ℂ) ^ (-s - 1)) atTop (𝓝 0) :=
    tendsto_natCast_cpow_atTop_zero N (by simp; linarith)
  have ht1 : Tendsto (fun K : ℕ =>
      (1 / 2 : ℂ) * (((N : ℝ) : ℂ) ^ (-s) + (((N + K : ℕ) : ℝ) : ℂ) ^ (-s)))
      atTop (𝓝 ((1 / 2 : ℂ) * (((N : ℝ) : ℂ) ^ (-s) + 0))) :=
    (tendsto_const_nhds.add h1).const_mul (1 / 2 : ℂ)
  have ht2 : Tendsto (fun K : ℕ =>
      ((((N + K : ℕ) : ℝ) : ℂ) ^ (1 - s) - ((N : ℝ) : ℂ) ^ (1 - s)) / (1 - s))
      atTop (𝓝 ((0 - ((N : ℝ) : ℂ) ^ (1 - s)) / (1 - s))) :=
    (h2.sub tendsto_const_nhds).div_const (1 - s)
  have ht3 : Tendsto (fun K : ℕ =>
      (s / 12) * (((N : ℝ) : ℂ) ^ (-s - 1) - (((N + K : ℕ) : ℝ) : ℂ) ^ (-s - 1)))
      atTop (𝓝 ((s / 12) * (((N : ℝ) : ℂ) ^ (-s - 1) - 0))) :=
    (tendsto_const_nhds.sub h3).const_mul (s / 12)
  have hsum := (ht1.add ht2).add ht3
  have hlim_eq :
      (1 / 2 : ℂ) * (((N : ℝ) : ℂ) ^ (-s) + 0) +
      (0 - ((N : ℝ) : ℂ) ^ (1 - s)) / (1 - s) +
      (s / 12) * (((N : ℝ) : ℂ) ^ (-s - 1) - 0) =
      (1 / 2 : ℂ) * ((N : ℝ) : ℂ) ^ (-s) +
      ((N : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
      (s / 12) * ((N : ℝ) : ℂ) ^ (-s - 1) := by
    have hdiv : (0 - ((N : ℝ) : ℂ) ^ (1 - s)) / (1 - s) =
        ((N : ℝ) : ℂ) ^ (1 - s) / (s - 1) := by
      have hsub : 1 - s = -(s - 1) := by ring
      rw [zero_sub, hsub, neg_div_neg_eq]
    rw [add_zero, sub_zero, hdiv]
  rw [hlim_eq] at hsum
  exact hsum

private lemma sum_range_eq_sum_Ico_of_zero {f : ℕ → ℂ} (hf0 : f 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.range N, f n = ∑ n ∈ Finset.Ico 1 N, f n := by
  cases N with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ', hf0, add_zero]
    symm
    refine Finset.sum_nbij' (fun n => n - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢
      omega
    · intro k hk
      simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
      omega
    · intro n hn
      simp only [Finset.mem_Ico] at hn
      omega
    · intro k _; omega
    · intro n hn
      simp only [Finset.mem_Ico] at hn
      congr 1; omega

/-- **THEOREM 51.3 (`eulerMaclaurin_partial_sum_tendsto_riemannZeta` — UNCONDITIONAL)**:
    For `1 < s.re` and every `N : ℕ`,
    `∑_{j=0}^{K} (N + j)^(-s) → riemannZeta s - ∑_{n=1}^{N-1} n^(-s)` as `K → ∞`. -/
theorem eulerMaclaurin_partial_sum_tendsto_riemannZeta {s : ℂ} (hs : 1 < s.re) (N : ℕ) :
    Tendsto
      (fun K : ℕ => ∑ j ∈ Finset.range (K + 1), (((N + j : ℕ) : ℝ) : ℂ) ^ (-s))
      atTop
      (𝓝 (riemannZeta s - ∑ n ∈ Finset.Ico 1 N, ((n : ℝ) : ℂ) ^ (-s))) := by
  have hs_ne : s ≠ 0 := by
    intro h; subst h; simp at hs; linarith
  have hterm_eq : ∀ n : ℕ, 1 / (n : ℂ) ^ s = ((n : ℝ) : ℂ) ^ (-s) := by
    intro n
    rw [Complex.ofReal_natCast, one_div, ← Complex.cpow_neg]
  have hzeta : riemannZeta s = ∑' n : ℕ, ((n : ℝ) : ℂ) ^ (-s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    exact tsum_congr hterm_eq
  have hsumm : Summable (fun n : ℕ => ((n : ℝ) : ℂ) ^ (-s)) :=
    (Complex.summable_one_div_nat_cpow.mpr hs).congr hterm_eq
  have hnat : Tendsto (fun m : ℕ => ∑ n ∈ Finset.range m, ((n : ℝ) : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s)) := by
    rw [hzeta]
    exact hsumm.hasSum.tendsto_sum_nat
  have hshift : Tendsto (fun K : ℕ => N + (K + 1)) atTop atTop :=
    (tendsto_add_atTop_nat (N + 1)).congr (fun K => by omega)
  have hcomp : Tendsto
      (fun K : ℕ => ∑ n ∈ Finset.range (N + (K + 1)), ((n : ℝ) : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s)) := hnat.comp hshift
  have hsplit : ∀ K : ℕ,
      ∑ j ∈ Finset.range (K + 1), (((N + j : ℕ) : ℝ) : ℂ) ^ (-s) =
      (∑ n ∈ Finset.range (N + (K + 1)), ((n : ℝ) : ℂ) ^ (-s)) -
      (∑ n ∈ Finset.Ico 1 N, ((n : ℝ) : ℂ) ^ (-s)) := by
    intro K
    rw [Finset.sum_range_add (fun n : ℕ => ((n : ℝ) : ℂ) ^ (-s)) N (K + 1)]
    have h0 : (((0 : ℕ) : ℝ) : ℂ) ^ (-s) = 0 := by
      simp [Complex.zero_cpow (neg_ne_zero.mpr hs_ne)]
    rw [sum_range_eq_sum_Ico_of_zero (f := fun n : ℕ => ((n : ℝ) : ℂ) ^ (-s)) h0 N]
    ring
  refine (hcomp.sub tendsto_const_nhds).congr (fun K => (hsplit K).symm)

/-- **THEOREM 51.4 (`riemannZeta_eulerMaclaurin_bound_re_gt_one` — UNCONDITIONAL)**:
    Passing to `K → ∞` in Step 50 yields the exact closed-form 2nd-order Euler-Maclaurin
    error bound for Mathlib's `riemannZeta s` for all `1 < s.re` and `1 ≤ N`. -/
theorem riemannZeta_eulerMaclaurin_bound_re_gt_one {s : ℂ} (hs : 1 < s.re)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖riemannZeta s - emApprox N s‖ ≤
      (‖s‖ * ‖s + 1‖ / (12 * (s.re + 1))) * (N : ℝ) ^ (-s.re - 1) := by
  have hs_ne1 : s ≠ 1 := by
    intro h; subst h; simp at hs
  have hσ : -1 < s.re := by linarith
  have hA := eulerMaclaurin_partial_sum_tendsto_riemannZeta hs N
  have hB := eulerMaclaurin_main_approx_tendsto hs N
  have hdiff : Tendsto
      (fun K : ℕ =>
        (∑ j ∈ Finset.range (K + 1), (((N + j : ℕ) : ℝ) : ℂ) ^ (-s)) -
        ((1 / 2 : ℂ) * (((N : ℝ) : ℂ) ^ (-s) + (((N + K : ℕ) : ℝ) : ℂ) ^ (-s)) +
         ((((N + K : ℕ) : ℝ) : ℂ) ^ (1 - s) - ((N : ℝ) : ℂ) ^ (1 - s)) / (1 - s) +
         (s / 12) * (((N : ℝ) : ℂ) ^ (-s - 1) - (((N + K : ℕ) : ℝ) : ℂ) ^ (-s - 1))))
      atTop
      (𝓝 (riemannZeta s - emApprox N s)) := by
    have h := hA.sub hB
    have hlim :
        (riemannZeta s - ∑ n ∈ Finset.Ico 1 N, ((n : ℝ) : ℂ) ^ (-s)) -
        ((1 / 2 : ℂ) * ((N : ℝ) : ℂ) ^ (-s) +
         ((N : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
         (s / 12) * ((N : ℝ) : ℂ) ^ (-s - 1)) =
        riemannZeta s - emApprox N s := by
      unfold emApprox; ring
    rw [hlim] at h
    exact h
  have hbound : ∀ K : ℕ,
      ‖(∑ j ∈ Finset.range (K + 1), (((N + j : ℕ) : ℝ) : ℂ) ^ (-s)) -
        ((1 / 2 : ℂ) * (((N : ℝ) : ℂ) ^ (-s) + (((N + K : ℕ) : ℝ) : ℂ) ^ (-s)) +
         ((((N + K : ℕ) : ℝ) : ℂ) ^ (1 - s) - ((N : ℝ) : ℂ) ^ (1 - s)) / (1 - s) +
         (s / 12) * (((N : ℝ) : ℂ) ^ (-s - 1) - (((N + K : ℕ) : ℝ) : ℂ) ^ (-s - 1)))‖ ≤
      (‖s‖ * ‖s + 1‖ / (12 * (s.re + 1))) * (N : ℝ) ^ (-s.re - 1) :=
    fun K => zeta_eulerMaclaurin_partial_sum_explicit_bound hs_ne1 hσ hN K
  exact le_of_tendsto hdiff.norm (Eventually.of_forall hbound)

/-- **THEOREM 51.5 (`eulerMaclaurin_tail_summable_and_bound` — UNCONDITIONAL)**:
    For every `s : ℂ` with `-1 < s.re` (including the entire critical strip and critical line!)
    and every `N ≥ 1`, the 2nd-order Euler-Maclaurin remainder series `emRemTerm s N` is
    absolutely summable and satisfies the closed-form bound
    `‖∑' j, emRemTerm s N j‖ ≤ (‖s‖ * ‖s + 1‖ / (12 * (s.re + 1))) * N^(-s.re - 1)`. -/
theorem eulerMaclaurin_tail_summable_and_bound {s : ℂ} (hσ : -1 < s.re)
    {N : ℕ} (hN : 1 ≤ N) :
    Summable (emRemTerm s N) ∧
    ‖∑' j : ℕ, emRemTerm s N j‖ ≤
      (‖s‖ * ‖s + 1‖ / (12 * (s.re + 1))) * (N : ℝ) ^ (-s.re - 1) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hc_nonneg : 0 ≤ ‖s‖ * ‖s + 1‖ / 12 := by positivity
  have hterm_le : ∀ j : ℕ,
      ‖emRemTerm s N j‖ ≤
        (‖s‖ * ‖s + 1‖ / 12) * (∫ x in ((N + j : ℕ) : ℝ)..((N + j + 1 : ℕ) : ℝ), x ^ (-s.re - 2)) :=
    fun j => (eulerMaclaurin_B2_interval_identity_and_bound s (show 1 ≤ N + j by omega)).2
  have hsum_le : ∀ K : ℕ,
      ∑ j ∈ Finset.range K, ‖emRemTerm s N j‖ ≤
        (‖s‖ * ‖s + 1‖ / (12 * (s.re + 1))) * (N : ℝ) ^ (-s.re - 1) := by
    intro K
    have hNK : (N : ℝ) ≤ ((N + K : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N K
    have hsum_int :
        (∑ j ∈ Finset.range K,
          ∫ x in ((N + j : ℕ) : ℝ)..((N + j + 1 : ℕ) : ℝ), x ^ (-s.re - 2)) =
        ∫ x in (N : ℝ)..((N + K : ℕ) : ℝ), x ^ (-s.re - 2) := by
      induction K with
      | zero => simp
      | succ k ih =>
        have h1 : (N : ℝ) ≤ ((N + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N k
        have h2 : ((N + k : ℕ) : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_succ (N + k)
        rw [Finset.sum_range_succ, ih h1]
        have hNk_pos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
        have hcont1 : ContinuousOn (fun x : ℝ => x ^ (-s.re - 2))
            (Set.uIcc (N : ℝ) ((N + k : ℕ) : ℝ)) := by
          intro x hx; rw [Set.uIcc_of_le h1] at hx
          exact (Real.continuousAt_rpow_const x (-s.re - 2)
            (Or.inl (lt_of_lt_of_le hN_pos hx.1).ne')).continuousWithinAt
        have hcont2 : ContinuousOn (fun x : ℝ => x ^ (-s.re - 2))
            (Set.uIcc ((N + k : ℕ) : ℝ) ((N + k + 1 : ℕ) : ℝ)) := by
          intro x hx; rw [Set.uIcc_of_le h2] at hx
          exact (Real.continuousAt_rpow_const x (-s.re - 2)
            (Or.inl (lt_of_lt_of_le hNk_pos hx.1).ne')).continuousWithinAt
        have hcast : ((N + (k + 1) : ℕ) : ℝ) = ((N + k + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show N + (k + 1) = N + k + 1 by omega)
        rw [hcast]
        exact intervalIntegral.integral_add_adjacent_intervals
          hcont1.intervalIntegrable hcont2.intervalIntegrable
    have htail := (eulerMaclaurin_tail_integral_eq_and_bound hN_pos hNK hσ).2
    calc ∑ j ∈ Finset.range K, ‖emRemTerm s N j‖
        ≤ ∑ j ∈ Finset.range K,
            (‖s‖ * ‖s + 1‖ / 12) *
              (∫ x in ((N + j : ℕ) : ℝ)..((N + j + 1 : ℕ) : ℝ), x ^ (-s.re - 2)) :=
          Finset.sum_le_sum (fun j _ => hterm_le j)
      _ = (‖s‖ * ‖s + 1‖ / 12) *
            ∑ j ∈ Finset.range K,
              (∫ x in ((N + j : ℕ) : ℝ)..((N + j + 1 : ℕ) : ℝ), x ^ (-s.re - 2)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (‖s‖ * ‖s + 1‖ / 12) *
            (∫ x in (N : ℝ)..((N + K : ℕ) : ℝ), x ^ (-s.re - 2)) := by rw [hsum_int]
      _ ≤ (‖s‖ * ‖s + 1‖ / 12) * ((N : ℝ) ^ (-s.re - 1) / (s.re + 1)) :=
          mul_le_mul_of_nonneg_left htail hc_nonneg
      _ = (‖s‖ * ‖s + 1‖ / (12 * (s.re + 1))) * (N : ℝ) ^ (-s.re - 1) := by
          rw [div_mul_div_comm, ← div_mul_eq_mul_div]
  have hnorm_summ : Summable (fun j : ℕ => ‖emRemTerm s N j‖) :=
    summable_of_sum_range_le (fun j => norm_nonneg _) hsum_le
  refine ⟨Summable.of_norm hnorm_summ, ?_⟩
  calc ‖∑' j : ℕ, emRemTerm s N j‖
      ≤ ∑' j : ℕ, ‖emRemTerm s N j‖ := norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ (‖s‖ * ‖s + 1‖ / (12 * (s.re + 1))) * (N : ℝ) ^ (-s.re - 1) :=
        le_of_tendsto hnorm_summ.hasSum.tendsto_sum_nat (Eventually.of_forall hsum_le)

/-- **THEOREM 51.6 (`eulerMaclaurinZeta_eq_riemannZeta_of_re_gt_one` — UNCONDITIONAL)**:
    Exact identity `eulerMaclaurinZeta N s = riemannZeta s` for all `1 < s.re` and `1 ≤ N`,
    coupled with the uniform critical-line remainder bound for `eulerMaclaurinZeta`. -/
theorem eulerMaclaurinZeta_eq_riemannZeta_of_re_gt_one {s : ℂ} (hs : 1 < s.re)
    {N : ℕ} (hN : 1 ≤ N) :
    eulerMaclaurinZeta N s = riemannZeta s := by
  have hs_ne1 : s ≠ 1 := by
    intro h; subst h; simp at hs
  have hσ : -1 < s.re := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsumm : Summable (emRemTerm s N) := (eulerMaclaurin_tail_summable_and_bound hσ hN).1
  have hA := eulerMaclaurin_partial_sum_tendsto_riemannZeta hs N
  have hB := eulerMaclaurin_main_approx_tendsto hs N
  have hLHS : Tendsto
      (fun K : ℕ =>
        (∑ j ∈ Finset.range (K + 1), (((N + j : ℕ) : ℝ) : ℂ) ^ (-s)) -
        ((1 / 2 : ℂ) * (((N : ℝ) : ℂ) ^ (-s) + (((N + K : ℕ) : ℝ) : ℂ) ^ (-s)) +
         ((((N + K : ℕ) : ℝ) : ℂ) ^ (1 - s) - ((N : ℝ) : ℂ) ^ (1 - s)) / (1 - s) +
         (s / 12) * (((N : ℝ) : ℂ) ^ (-s - 1) - (((N + K : ℕ) : ℝ) : ℂ) ^ (-s - 1))))
      atTop
      (𝓝 (riemannZeta s - emApprox N s)) := by
    have h := hA.sub hB
    have hlim :
        (riemannZeta s - ∑ n ∈ Finset.Ico 1 N, ((n : ℝ) : ℂ) ^ (-s)) -
        ((1 / 2 : ℂ) * ((N : ℝ) : ℂ) ^ (-s) +
         ((N : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
         (s / 12) * ((N : ℝ) : ℂ) ^ (-s - 1)) =
        riemannZeta s - emApprox N s := by
      unfold emApprox; ring
    rw [hlim] at h
    exact h
  have hRHS : Tendsto (fun K : ℕ => ∑ j ∈ Finset.range K, emRemTerm s N j)
      atTop (𝓝 (∑' j : ℕ, emRemTerm s N j)) :=
    hsumm.hasSum.tendsto_sum_nat
  have heq_seq : ∀ K : ℕ,
      (∑ j ∈ Finset.range (K + 1), (((N + j : ℕ) : ℝ) : ℂ) ^ (-s)) -
      ((1 / 2 : ℂ) * (((N : ℝ) : ℂ) ^ (-s) + (((N + K : ℕ) : ℝ) : ℂ) ^ (-s)) +
       ((((N + K : ℕ) : ℝ) : ℂ) ^ (1 - s) - ((N : ℝ) : ℂ) ^ (1 - s)) / (1 - s) +
       (s / 12) * (((N : ℝ) : ℂ) ^ (-s - 1) - (((N + K : ℕ) : ℝ) : ℂ) ^ (-s - 1))) =
      ∑ j ∈ Finset.range K, emRemTerm s N j := by
    intro K
    have hNK : (N : ℝ) ≤ ((N + K : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N K
    have hsum := (eulerMaclaurin_B2_sum_identity_and_bound s hN K).1
    have hint := eulerMaclaurin_main_integral_eval hs_ne1 hN_pos hNK
    have htrap := eulerMaclaurin_trapezoidal_sum_eq (fun m : ℕ => ((m : ℝ) : ℂ) ^ (-s)) N K
    rw [← hint, ← htrap]
    unfold emRemTerm
    linear_combination hsum
  have huniq : riemannZeta s - emApprox N s = ∑' j : ℕ, emRemTerm s N j :=
    tendsto_nhds_unique (hLHS.congr heq_seq) hRHS
  unfold eulerMaclaurinZeta
  linear_combination -huniq

/-- **THEOREM 51.7 (`eulerMaclaurinZeta_critical_line_bound` — UNCONDITIONAL)**:
    On the entire critical line `s = 1/2 + it`, `eulerMaclaurinZeta N s` agrees with
    the finite closed-form approximant `emApprox N s` up to `(‖s‖ * ‖s + 1‖ / 18) * N^(-3/2)`. -/
theorem eulerMaclaurinZeta_critical_line_bound (t : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    ‖eulerMaclaurinZeta N s - emApprox N s‖ ≤
      (‖s‖ * ‖s + 1‖ / 18) * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
  intro s
  have hre : s.re = 1 / 2 := by
    simp [s, Complex.add_re, Complex.mul_re]
  have hσ : -1 < s.re := by linarith
  have h := (eulerMaclaurin_tail_summable_and_bound hσ hN).2
  rw [hre] at h
  have h1 : (12 : ℝ) * (1 / 2 + 1) = 18 := by norm_num
  have h2 : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  rw [h1, h2] at h
  unfold eulerMaclaurinZeta
  simpa [add_sub_cancel_left] using h

/-- **THEOREM 51.8 (`step51_mobile_grand_master` — UNCONDITIONAL)**:
    Seals all Step 51 tail-limit, `riemannZeta` equality, half-plane summability,
    and critical-line remainder theorems. -/
theorem step51_mobile_grand_master :
    (∀ {s : ℂ}, 1 < s.re → ∀ {N : ℕ}, 1 ≤ N →
      ‖riemannZeta s - emApprox N s‖ ≤
        (‖s‖ * ‖s + 1‖ / (12 * (s.re + 1))) * (N : ℝ) ^ (-s.re - 1)) ∧
    (∀ {s : ℂ}, -1 < s.re → ∀ {N : ℕ}, 1 ≤ N →
      Summable (emRemTerm s N)) ∧
    (∀ {s : ℂ}, 1 < s.re → ∀ {N : ℕ}, 1 ≤ N →
      eulerMaclaurinZeta N s = riemannZeta s) ∧
    (∀ (t : ℝ) {N : ℕ}, 1 ≤ N →
      let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
      ‖eulerMaclaurinZeta N s - emApprox N s‖ ≤
        (‖s‖ * ‖s + 1‖ / 18) * (N : ℝ) ^ (-(3 / 2 : ℝ))) :=
  ⟨fun hs _ hN => riemannZeta_eulerMaclaurin_bound_re_gt_one hs hN,
   fun hσ _ hN => (eulerMaclaurin_tail_summable_and_bound hσ hN).1,
   fun hs _ hN => eulerMaclaurinZeta_eq_riemannZeta_of_re_gt_one hs hN,
   fun t _ hN => eulerMaclaurinZeta_critical_line_bound t hN⟩

end CompleteRiemannVerification.Stone7Step51Mobile

namespace CompleteRiemannVerification.Stone7Step52Mobile

open CompleteRiemannVerification.Stone7Step49Mobile
open CompleteRiemannVerification.Stone7Step50Mobile
open CompleteRiemannVerification.Stone7Step51Mobile
open Filter Topology MeasureTheory

/-- The punctured right half-plane `{s : ℂ | -1 < s.re ∧ s ≠ 1}` containing the
    entire critical strip `0 < Re s < 1` and the critical line `Re s = 1/2`. -/
def emDomain : Set ℂ := {s : ℂ | -1 < s.re ∧ s ≠ 1}

/-- **THEOREM 52.1 (`emDomain_isOpen_and_isPreconnected` — UNCONDITIONAL)**:
    The punctured half-plane `emDomain = {s : ℂ | -1 < s.re ∧ s ≠ 1}` is open
    and preconnected in `ℂ`. -/
theorem emDomain_isOpen_and_isPreconnected :
    IsOpen emDomain ∧ IsPreconnected emDomain := by
  have hopen : IsOpen emDomain := by
    change IsOpen ({s : ℂ | (-1 : ℝ) < s.re} ∩ {(1 : ℂ)}ᶜ)
    exact (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  have hlin_gt : ∀ {a b u v c : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → c < u → c < v →
      c < a * u + b * v := by
    intro a b u v c ha hb hab hu hv
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · have h1 : a * c < a * u := mul_lt_mul_of_pos_left hu ha'
      have h2 : b * c ≤ b * v := mul_le_mul_of_nonneg_left hv.le hb
      have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith
  have hlin_lt : ∀ {a b u v c : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → u < c → v < c →
      a * u + b * v < c := by
    intro a b u v c ha hb hab hu hv
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · have h1 : a * u < a * c := mul_lt_mul_of_pos_left hu ha'
      have h2 : b * v ≤ b * c := mul_le_mul_of_nonneg_left hv.le hb
      have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith
  have hconv_top : Convex ℝ {s : ℂ | -1 < s.re ∧ 0 < s.im} := by
    intro x hx y hy a b ha hb hab
    constructor
    · simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
      exact hlin_gt ha hb hab hx.1 hy.1
    · simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
      exact hlin_gt ha hb hab hx.2 hy.2
  have hconv_bot : Convex ℝ {s : ℂ | -1 < s.re ∧ s.im < 0} := by
    intro x hx y hy a b ha hb hab
    constructor
    · simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
      exact hlin_gt ha hb hab hx.1 hy.1
    · simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
      exact hlin_lt ha hb hab hx.2 hy.2
  have hconv_left : Convex ℝ {s : ℂ | -1 < s.re ∧ s.re < 1} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    exact ⟨hlin_gt ha hb hab hx.1 hy.1, hlin_lt ha hb hab hx.2 hy.2⟩
  have hconv_right : Convex ℝ {s : ℂ | 1 < s.re} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    exact hlin_gt ha hb hab hx hy
  have hu1 : IsPreconnected ({s : ℂ | -1 < s.re ∧ 0 < s.im} ∪ {s : ℂ | -1 < s.re ∧ s.re < 1}) :=
    hconv_top.isPreconnected.union Complex.I
      (by simp) (by simp) hconv_left.isPreconnected
  have hu2 : IsPreconnected
      (({s : ℂ | -1 < s.re ∧ 0 < s.im} ∪ {s : ℂ | -1 < s.re ∧ s.re < 1}) ∪
       {s : ℂ | -1 < s.re ∧ s.im < 0}) :=
    hu1.union (-Complex.I)
      (Or.inr (by simp)) (by simp) hconv_bot.isPreconnected
  have hu3 : IsPreconnected
      ((({s : ℂ | -1 < s.re ∧ 0 < s.im} ∪ {s : ℂ | -1 < s.re ∧ s.re < 1}) ∪
        {s : ℂ | -1 < s.re ∧ s.im < 0}) ∪
       {s : ℂ | 1 < s.re}) :=
    hu2.union ((2 : ℂ) + Complex.I)
      (Or.inl (Or.inl (by simp; norm_num))) (by simp) hconv_right.isPreconnected
  have hset :
      ((({s : ℂ | -1 < s.re ∧ 0 < s.im} ∪ {s : ℂ | -1 < s.re ∧ s.re < 1}) ∪
        {s : ℂ | -1 < s.re ∧ s.im < 0}) ∪
       {s : ℂ | 1 < s.re}) = emDomain := by
    ext s
    simp only [Set.mem_union, Set.mem_ofPred_eq, emDomain]
    constructor
    · intro h
      rcases h with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h1
      · refine ⟨h1, fun he => by subst he; simp at h2⟩
      · refine ⟨h1, fun he => by subst he; simp at h2⟩
      · refine ⟨h1, fun he => by subst he; simp at h2⟩
      · refine ⟨by linarith, fun he => by subst he; simp at h1⟩
    · intro ⟨hre, hne⟩
      rcases lt_trichotomy s.re 1 with hlt | heq | hgt
      · exact Or.inl (Or.inl (Or.inr ⟨hre, hlt⟩))
      · have him : s.im ≠ 0 := by
          intro h0
          apply hne
          apply Complex.ext <;> simp [heq, h0]
        rcases lt_or_gt_of_ne him with hneg | hpos
        · exact Or.inl (Or.inr ⟨hre, hneg⟩)
        · exact Or.inl (Or.inl (Or.inl ⟨hre, hpos⟩))
      · exact Or.inr hgt
  rw [hset] at hu3
  exact ⟨hopen, hu3⟩

/-- **THEOREM 52.2 (`differentiableOn_emApprox` — UNCONDITIONAL)**:
    The closed-form Euler-Maclaurin main approximant `emApprox N` is holomorphic on `emDomain`
    for every `N ≥ 1`. -/
theorem differentiableOn_emApprox {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ (emApprox N) emDomain := by
  have hcpow : ∀ (m : ℕ), 1 ≤ m → ∀ (g : ℂ → ℂ), Differentiable ℂ g →
      Differentiable ℂ (fun s : ℂ => ((m : ℝ) : ℂ) ^ (g s)) := by
    intro m hm g hg
    have hne : ((m : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show m ≠ 0 by omega)
    exact hg.const_cpow (Or.inl hne)
  have hsum : Differentiable ℂ (fun s : ℂ => ∑ n ∈ Finset.Ico 1 N, ((n : ℝ) : ℂ) ^ (-s)) := by
    intro s
    exact DifferentiableAt.fun_sum (fun n hn =>
      (hcpow n (Finset.mem_Ico.mp hn).1 (fun z => -z) differentiable_id.neg) s)
  have ht1 : Differentiable ℂ (fun s : ℂ => (1 / 2 : ℂ) * ((N : ℝ) : ℂ) ^ (-s)) :=
    (hcpow N hN (fun s => -s) differentiable_id.neg).const_mul (1 / 2 : ℂ)
  have ht2 : DifferentiableOn ℂ (fun s : ℂ => ((N : ℝ) : ℂ) ^ (1 - s) / (s - 1)) emDomain := by
    refine (hcpow N hN (fun s => 1 - s)
      ((differentiable_const (1 : ℂ)).sub differentiable_id)).differentiableOn.div
      ((differentiable_id.sub (differentiable_const (1 : ℂ))).differentiableOn) ?_
    intro s hs
    exact sub_ne_zero.mpr hs.2
  have ht3 : Differentiable ℂ (fun s : ℂ => (s / 12) * ((N : ℝ) : ℂ) ^ (-s - 1)) :=
    (differentiable_id.div_const (12 : ℂ)).mul
      (hcpow N hN (fun s => -s - 1) (differentiable_id.neg.sub (differentiable_const (1 : ℂ))))
  unfold emApprox
  exact ((hsum.differentiableOn.add ht1.differentiableOn).add ht2).add ht3.differentiableOn

/-- **THEOREM 52.3 (`differentiable_emRemTerm` — UNCONDITIONAL)**:
    Each individual 2nd-order Euler-Maclaurin remainder term `s ↦ emRemTerm s N j`
    is an entire function of `s : ℂ` for every `N ≥ 1` and `j : ℕ`. -/
theorem differentiable_emRemTerm {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    Differentiable ℂ (fun s : ℂ => emRemTerm s N j) := by
  have ha_ge : (1 : ℝ) ≤ ((N + j : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + j by omega)
  have ha_pos : (0 : ℝ) < ((N + j : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one ha_ge
  set a : ℝ := ((N + j : ℕ) : ℝ)
  set b : ℝ := ((N + j + 1 : ℕ) : ℝ)
  have hab : a ≤ b := by
    change ((N + j : ℕ) : ℝ) ≤ ((N + j + 1 : ℕ) : ℝ)
    exact_mod_cast Nat.le_succ (N + j)
  have hpref : Differentiable ℂ (fun s : ℂ => -(s * (s + 1) / 2)) :=
    ((differentiable_id.mul (differentiable_id.add (differentiable_const (1 : ℂ)))).div_const
      (2 : ℂ)).neg
  have hint_diff : Differentiable ℂ (fun s : ℂ =>
      ∫ x in a..b, ((((x - a) ^ 2 - (x - a) + 1 / 6 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 2)) := by
    intro s₀
    let F : ℂ → ℝ → ℂ := fun s x =>
      ((((x - a) ^ 2 - (x - a) + 1 / 6 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 2)
    let F' : ℂ → ℝ → ℂ := fun s x =>
      ((((x - a) ^ 2 - (x - a) + 1 / 6 : ℝ) : ℂ)) * (-(Real.log x : ℂ) * (x : ℂ) ^ (-s - 2))
    let B : ℝ := (1 / 6 : ℝ) * Real.log b * b ^ (‖s₀‖ + 3)
    have hlog_b_nonneg : 0 ≤ Real.log b := Real.log_nonneg (le_trans ha_ge hab)
    have hb_ge1 : (1 : ℝ) ≤ b := le_trans ha_ge hab
    have hball : Metric.ball s₀ 1 ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ zero_lt_one
    have hmeas_F : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Set.uIoc a b)) := by
      refine Eventually.of_forall (fun s => ?_)
      have hcont : ContinuousOn (F s) (Set.uIcc a b) := by
        intro x hx
        rw [Set.uIcc_of_le hab] at hx
        have hxp : 0 < x := lt_of_lt_of_le ha_pos hx.1
        have hp_cont : Continuous (fun t : ℝ => ((((t - a) ^ 2 - (t - a) + 1 / 6 : ℝ) : ℂ))) := by
          continuity
        have hcp_cont : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-s - 2)) x := by
          refine ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const ?_
          left
          simp [hxp]
        exact (hp_cont.continuousAt.mul hcp_cont).continuousWithinAt
      exact (hcont.aestronglyMeasurable isCompact_uIcc.measurableSet).mono_set Set.uIoc_subset_uIcc
    have hint_F : IntervalIntegrable (F s₀) volume a b := by
      have hcont : ContinuousOn (F s₀) (Set.uIcc a b) := by
        intro x hx
        rw [Set.uIcc_of_le hab] at hx
        have hxp : 0 < x := lt_of_lt_of_le ha_pos hx.1
        have hp_cont : Continuous (fun t : ℝ => ((((t - a) ^ 2 - (t - a) + 1 / 6 : ℝ) : ℂ))) := by
          continuity
        have hcp_cont : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-s₀ - 2)) x := by
          refine ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const ?_
          left
          simp [hxp]
        exact (hp_cont.continuousAt.mul hcp_cont).continuousWithinAt
      exact hcont.intervalIntegrable
    have hmeas_F' : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.uIoc a b)) := by
      have hcont : ContinuousOn (F' s₀) (Set.uIcc a b) := by
        intro x hx
        rw [Set.uIcc_of_le hab] at hx
        have hxp : 0 < x := lt_of_lt_of_le ha_pos hx.1
        have hp_cont : Continuous (fun t : ℝ => ((((t - a) ^ 2 - (t - a) + 1 / 6 : ℝ) : ℂ))) := by
          continuity
        have hlog_cont : ContinuousAt (fun t : ℝ => -(Real.log t : ℂ)) x :=
          (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hxp.ne')).neg
        have hcp_cont : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-s₀ - 2)) x := by
          refine ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const ?_
          left
          simp [hxp]
        exact (hp_cont.continuousAt.mul (hlog_cont.mul hcp_cont)).continuousWithinAt
      exact (hcont.aestronglyMeasurable isCompact_uIcc.measurableSet).mono_set Set.uIoc_subset_uIcc
    have hbound : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b → ∀ s ∈ Metric.ball s₀ 1, ‖F' s x‖ ≤ B := by
      refine Eventually.of_forall (fun x hx s hs => ?_)
      rw [Set.uIoc_of_le hab] at hx
      have hx_ge1 : (1 : ℝ) ≤ x := le_trans ha_ge hx.1.le
      have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx_ge1
      have hx_le_b : x ≤ b := hx.2
      have hba : b - a = 1 := by
        change ((N + j + 1 : ℕ) : ℝ) - ((N + j : ℕ) : ℝ) = 1
        push_cast; ring
      have hu0 : 0 ≤ x - a := by linarith [hx.1]
      have hu1 : x - a ≤ 1 := by linarith [hx.2, hba]
      have hbern : |(x - a) ^ 2 - (x - a) + 1 / 6| ≤ (1 / 6 : ℝ) := by
        rw [abs_le]
        constructor <;> nlinarith
      have hlog_le : |Real.log x| ≤ Real.log b := by
        rw [abs_of_nonneg (Real.log_nonneg hx_ge1)]
        exact Real.log_le_log hx_pos hx_le_b
      have hs_norm : ‖s‖ ≤ ‖s₀‖ + 1 := by
        have hd : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have htri : ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (s - s₀) s₀
        linarith
      have hexp_le : (-s - 2).re ≤ ‖s₀‖ + 3 := by
        have hre : (-s - 2).re = -s.re - 2 := by simp
        have habs : -s.re ≤ ‖s‖ := le_trans (neg_le_abs s.re) (Complex.abs_re_le_norm s)
        linarith
      have hcpow_le : ‖(x : ℂ) ^ (-s - 2)‖ ≤ b ^ (‖s₀‖ + 3) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        calc x ^ (-s - 2).re
            ≤ x ^ (‖s₀‖ + 3) := Real.rpow_le_rpow_of_exponent_le hx_ge1 hexp_le
          _ ≤ b ^ (‖s₀‖ + 3) :=
              Real.rpow_le_rpow hx_pos.le hx_le_b (by positivity)
      simp only [F', norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      calc |(x - a) ^ 2 - (x - a) + 1 / 6| * (|Real.log x| * ‖(x : ℂ) ^ (-s - 2)‖)
          ≤ (1 / 6 : ℝ) * (Real.log b * b ^ (‖s₀‖ + 3)) := by
            refine mul_le_mul hbern ?_ (by positivity) (by norm_num)
            exact mul_le_mul hlog_le hcpow_le (norm_nonneg _) hlog_b_nonneg
        _ = B := by ring
    have hderiv_pt : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b →
        ∀ s ∈ Metric.ball s₀ 1, HasDerivAt (fun z => F z x) (F' s x) s := by
      refine Eventually.of_forall (fun x hx s _ => ?_)
      rw [Set.uIoc_of_le hab] at hx
      have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le ha_pos hx.1.le
      have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
      have hlin : HasDerivAt (fun z : ℂ => -z - 2) (-1 : ℂ) s :=
        (hasDerivAt_id s).neg.sub_const (2 : ℂ)
      have hcpow_d : HasDerivAt (fun z : ℂ => (x : ℂ) ^ (-z - 2))
          ((x : ℂ) ^ (-s - 2) * Complex.log (x : ℂ) * (-1 : ℂ)) s :=
        HasDerivAt.const_cpow hlin (Or.inl hx_ne)
      have hlog_eq : Complex.log (x : ℂ) = (Real.log x : ℂ) :=
        (Complex.ofReal_log hx_pos.le).symm
      have hcpow_d' : HasDerivAt (fun z : ℂ => (x : ℂ) ^ (-z - 2))
          (-(Real.log x : ℂ) * (x : ℂ) ^ (-s - 2)) s := by
        convert hcpow_d using 1
        rw [hlog_eq]; ring
      exact hcpow_d'.const_mul _
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hball hmeas_F hint_F hmeas_F' hbound intervalIntegrable_const hderiv_pt).2.differentiableAt
  exact hpref.mul hint_diff

/-- **THEOREM 52.4 (`differentiableOn_eulerMaclaurinZeta` — UNCONDITIONAL)**:
    By the Weierstrass M-test for holomorphic series, `eulerMaclaurinZeta N` is holomorphic
    on the entire punctured half-plane `emDomain = {s : ℂ | -1 < s.re ∧ s ≠ 1}` for every `N ≥ 1`. -/
theorem differentiableOn_eulerMaclaurinZeta {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ (eulerMaclaurinZeta N) emDomain := by
  have htsum_diff : DifferentiableOn ℂ (fun s : ℂ => ∑' j : ℕ, emRemTerm s N j) emDomain := by
    intro s₀ hs₀
    set δ : ℝ := (s₀.re + 1) / 2
    set R : ℝ := ‖s₀‖ + 1
    have hδ : 0 < δ := by
      have : -1 < s₀.re := hs₀.1
      dsimp [δ]; linarith
    have hR : 0 < R := by dsimp [R]; positivity
    let U : Set ℂ := {s : ℂ | -1 + δ < s.re ∧ ‖s‖ < R}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_norm continuous_const)
    have hs₀_U : s₀ ∈ U := by
      constructor
      · dsimp [δ]; linarith [hs₀.1]
      · dsimp [R]; linarith
    let u : ℕ → ℝ := fun j =>
      (R * (R + 1) / 12) * (∫ x in ((N + j : ℕ) : ℝ)..((N + j + 1 : ℕ) : ℝ), x ^ (-1 - δ))
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hbound : ∀ j : ℕ, ∀ s ∈ U, ‖emRemTerm s N j‖ ≤ u j := by
      intro j s hs
      have h1 := (eulerMaclaurin_B2_interval_identity_and_bound s (show 1 ≤ N + j by omega)).2
      have ha_ge : (1 : ℝ) ≤ ((N + j : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + j by omega)
      have hab : ((N + j : ℕ) : ℝ) ≤ ((N + j + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ (N + j)
      have hcoeff : ‖s‖ * ‖s + 1‖ / 12 ≤ R * (R + 1) / 12 := by
        have hs1 : ‖s + 1‖ ≤ R + 1 :=
          le_trans (norm_add_le s 1) (by simpa using add_le_add_right hs.2.le 1)
        have hmul : ‖s‖ * ‖s + 1‖ ≤ R * (R + 1) :=
          mul_le_mul hs.2.le hs1 (norm_nonneg _) hR.le
        exact div_le_div_of_nonneg_right hmul (by norm_num)
      have hcont_l : ContinuousOn (fun x : ℝ => x ^ (-s.re - 2))
          (Set.uIcc ((N + j : ℕ) : ℝ) ((N + j + 1 : ℕ) : ℝ)) := by
        intro x hx; rw [Set.uIcc_of_le hab] at hx
        exact (Real.continuousAt_rpow_const x (-s.re - 2)
          (Or.inl (lt_of_lt_of_le zero_lt_one (le_trans ha_ge hx.1)).ne')).continuousWithinAt
      have hcont_r : ContinuousOn (fun x : ℝ => x ^ (-1 - δ))
          (Set.uIcc ((N + j : ℕ) : ℝ) ((N + j + 1 : ℕ) : ℝ)) := by
        intro x hx; rw [Set.uIcc_of_le hab] at hx
        exact (Real.continuousAt_rpow_const x (-1 - δ)
          (Or.inl (lt_of_lt_of_le zero_lt_one (le_trans ha_ge hx.1)).ne')).continuousWithinAt
      have hint_le :
          (∫ x in ((N + j : ℕ) : ℝ)..((N + j + 1 : ℕ) : ℝ), x ^ (-s.re - 2)) ≤
          (∫ x in ((N + j : ℕ) : ℝ)..((N + j + 1 : ℕ) : ℝ), x ^ (-1 - δ)) := by
        refine intervalIntegral.integral_mono_on hab hcont_l.intervalIntegrable
          hcont_r.intervalIntegrable (fun x hx => ?_)
        have hx1 : (1 : ℝ) ≤ x := le_trans ha_ge hx.1
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hs.1])
      have hint_nn :
          0 ≤ ∫ x in ((N + j : ℕ) : ℝ)..((N + j + 1 : ℕ) : ℝ), x ^ (-s.re - 2) :=
        intervalIntegral.integral_nonneg hab (fun x hx =>
          (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_trans ha_ge hx.1)) _).le)
      calc ‖emRemTerm s N j‖
          ≤ (‖s‖ * ‖s + 1‖ / 12) *
              (∫ x in ((N + j : ℕ) : ℝ)..((N + j + 1 : ℕ) : ℝ), x ^ (-s.re - 2)) := h1
        _ ≤ (R * (R + 1) / 12) *
              (∫ x in ((N + j : ℕ) : ℝ)..((N + j + 1 : ℕ) : ℝ), x ^ (-1 - δ)) :=
            mul_le_mul hcoeff hint_le hint_nn (by positivity)
    have hu_nn : ∀ j : ℕ, 0 ≤ u j := by
      intro j
      have ha_pos : (0 : ℝ) < ((N + j : ℕ) : ℝ) := by positivity
      have hab : ((N + j : ℕ) : ℝ) ≤ ((N + j + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ (N + j)
      exact mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg hab (fun x hx =>
          (Real.rpow_pos_of_pos (lt_of_lt_of_le ha_pos hx.1) _).le))
    have hu_sum_le : ∀ K : ℕ,
        ∑ j ∈ Finset.range K, u j ≤ (R * (R + 1) / (12 * δ)) * (N : ℝ) ^ (-δ) := by
      intro K
      have hNK : (N : ℝ) ≤ ((N + K : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N K
      have hsum_int :
          (∑ j ∈ Finset.range K,
            ∫ x in ((N + j : ℕ) : ℝ)..((N + j + 1 : ℕ) : ℝ), x ^ (-1 - δ)) =
          ∫ x in (N : ℝ)..((N + K : ℕ) : ℝ), x ^ (-1 - δ) := by
        induction K with
        | zero => simp
        | succ k ih =>
          have h1 : (N : ℝ) ≤ ((N + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N k
          have h2 : ((N + k : ℕ) : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_succ (N + k)
          rw [Finset.sum_range_succ, ih h1]
          have hNk_pos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
          have hcont1 : ContinuousOn (fun x : ℝ => x ^ (-1 - δ))
              (Set.uIcc (N : ℝ) ((N + k : ℕ) : ℝ)) := by
            intro x hx; rw [Set.uIcc_of_le h1] at hx
            exact (Real.continuousAt_rpow_const x (-1 - δ)
              (Or.inl (lt_of_lt_of_le hN_pos hx.1).ne')).continuousWithinAt
          have hcont2 : ContinuousOn (fun x : ℝ => x ^ (-1 - δ))
              (Set.uIcc ((N + k : ℕ) : ℝ) ((N + k + 1 : ℕ) : ℝ)) := by
            intro x hx; rw [Set.uIcc_of_le h2] at hx
            exact (Real.continuousAt_rpow_const x (-1 - δ)
              (Or.inl (lt_of_lt_of_le hNk_pos hx.1).ne')).continuousWithinAt
          have hcast : ((N + (k + 1) : ℕ) : ℝ) = ((N + k + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show N + (k + 1) = N + k + 1 by omega)
          rw [hcast]
          exact intervalIntegral.integral_add_adjacent_intervals
            hcont1.intervalIntegrable hcont2.intervalIntegrable
      have htail := (eulerMaclaurin_tail_integral_eq_and_bound (σ := δ - 1)
        hN_pos hNK (by linarith)).2
      have hσ1 : -(δ - 1) - 2 = -1 - δ := by ring
      have hσ2 : -(δ - 1) - 1 = -δ := by ring
      have hσ3 : (δ - 1) + 1 = δ := by ring
      rw [hσ1, hσ2, hσ3] at htail
      calc ∑ j ∈ Finset.range K, u j
          = (R * (R + 1) / 12) *
              ∑ j ∈ Finset.range K,
                (∫ x in ((N + j : ℕ) : ℝ)..((N + j + 1 : ℕ) : ℝ), x ^ (-1 - δ)) :=
            (Finset.mul_sum _ _ _).symm
        _ = (R * (R + 1) / 12) * (∫ x in (N : ℝ)..((N + K : ℕ) : ℝ), x ^ (-1 - δ)) := by
            rw [hsum_int]
        _ ≤ (R * (R + 1) / 12) * ((N : ℝ) ^ (-δ) / δ) :=
            mul_le_mul_of_nonneg_left htail (by positivity)
        _ = (R * (R + 1) / (12 * δ)) * (N : ℝ) ^ (-δ) := by
            rw [div_mul_div_comm, ← div_mul_eq_mul_div]
    have hu_summ : Summable u := summable_of_sum_range_le hu_nn hu_sum_le
    have hdiff_U : DifferentiableOn ℂ (fun s : ℂ => ∑' j : ℕ, emRemTerm s N j) U :=
      Complex.differentiableOn_tsum_of_summable_norm hu_summ
        (fun j => (differentiable_emRemTerm hN j).differentiableOn) hU_open hbound
    exact (hdiff_U.differentiableAt (hU_open.mem_nhds hs₀_U)).differentiableWithinAt
  unfold eulerMaclaurinZeta
  exact (differentiableOn_emApprox hN).add htsum_diff

/-- **THEOREM 52.5 (`eulerMaclaurinZeta_eq_riemannZeta_of_emDomain` — UNCONDITIONAL)**:
    By the identity theorem on the open preconnected punctured half-plane
    `emDomain = {s : ℂ | -1 < s.re ∧ s ≠ 1}`, the 2nd-order Euler-Maclaurin series
    `eulerMaclaurinZeta N s` equals Mathlib's `riemannZeta s` everywhere on `emDomain`! -/
theorem eulerMaclaurinZeta_eq_riemannZeta_of_emDomain {N : ℕ} (hN : 1 ≤ N)
    {s : ℂ} (hs : s ∈ emDomain) :
    eulerMaclaurinZeta N s = riemannZeta s := by
  have ⟨hopen, hpre⟩ := emDomain_isOpen_and_isPreconnected
  have hana_em : AnalyticOnNhd ℂ (eulerMaclaurinZeta N) emDomain :=
    (differentiableOn_eulerMaclaurinZeta hN).analyticOnNhd hopen
  have hdiff_z : DifferentiableOn ℂ riemannZeta emDomain :=
    fun z hz => (differentiableAt_riemannZeta hz.2).differentiableWithinAt
  have hana_z : AnalyticOnNhd ℂ riemannZeta emDomain := hdiff_z.analyticOnNhd hopen
  have h2_mem : (2 : ℂ) ∈ emDomain := by
    simp [emDomain]; norm_num
  have hev : eulerMaclaurinZeta N =ᶠ[𝓝 (2 : ℂ)] riemannZeta := by
    have hnhds : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hnhds] with z hz
    exact eulerMaclaurinZeta_eq_riemannZeta_of_re_gt_one hz hN
  exact hana_em.eqOn_of_preconnected_of_eventuallyEq hana_z hpre h2_mem hev hs

/-- **THEOREM 52.6 (`riemannZeta_critical_line_eulerMaclaurin_bound` — UNCONDITIONAL)**:
    CROWN JEWEL: For EVERY `t : ℝ` and EVERY cutoff `N ≥ 1`, Mathlib's `riemannZeta (1/2 + it)`
    satisfies the exact closed-form 2nd-order Euler-Maclaurin error bound
    `‖riemannZeta (1/2 + it) - emApprox N (1/2 + it)‖ ≤ (‖1/2 + it‖ * ‖3/2 + it‖ / 18) * N^(-3/2)`. -/
theorem riemannZeta_critical_line_eulerMaclaurin_bound (t : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    ‖riemannZeta s - emApprox N s‖ ≤
      (‖s‖ * ‖s + 1‖ / 18) * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
  intro s
  have hre : s.re = 1 / 2 := by
    simp [s, Complex.add_re, Complex.mul_re]
  have hs_mem : s ∈ emDomain := by
    refine ⟨by linarith, ?_⟩
    intro h
    have := congrArg Complex.re h
    simp [hre] at this
  rw [← eulerMaclaurinZeta_eq_riemannZeta_of_emDomain hN hs_mem]
  exact eulerMaclaurinZeta_critical_line_bound t hN

/-- **THEOREM 52.7 (`riemannZeta_eulerMaclaurin_bound_of_emDomain` — UNCONDITIONAL)**:
    Full half-plane error bound directly for Mathlib's `riemannZeta s` for every
    `s : ℂ` with `-1 < s.re`, `s ≠ 1`, and every `N ≥ 1`. -/
theorem riemannZeta_eulerMaclaurin_bound_of_emDomain {s : ℂ} (hs : s ∈ emDomain)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖riemannZeta s - emApprox N s‖ ≤
      (‖s‖ * ‖s + 1‖ / (12 * (s.re + 1))) * (N : ℝ) ^ (-s.re - 1) := by
  rw [← eulerMaclaurinZeta_eq_riemannZeta_of_emDomain hN hs]
  have h := (eulerMaclaurin_tail_summable_and_bound hs.1 hN).2
  unfold eulerMaclaurinZeta
  simpa [add_sub_cancel_left] using h

/-- **THEOREM 52.8 (`step52_mobile_grand_master` — UNCONDITIONAL)**:
    Seals the complete Step 52 analytic continuation, identity theorem equality,
    and unconditional critical-line error bound directly for Mathlib's `riemannZeta`. -/
theorem step52_mobile_grand_master :
    (IsOpen emDomain ∧ IsPreconnected emDomain) ∧
    (∀ {N : ℕ}, 1 ≤ N → DifferentiableOn ℂ (eulerMaclaurinZeta N) emDomain) ∧
    (∀ {N : ℕ}, 1 ≤ N → ∀ {s : ℂ}, s ∈ emDomain →
      eulerMaclaurinZeta N s = riemannZeta s) ∧
    (∀ (t : ℝ) {N : ℕ}, 1 ≤ N →
      let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
      ‖riemannZeta s - emApprox N s‖ ≤
        (‖s‖ * ‖s + 1‖ / 18) * (N : ℝ) ^ (-(3 / 2 : ℝ))) :=
  ⟨emDomain_isOpen_and_isPreconnected,
   fun hN => differentiableOn_eulerMaclaurinZeta hN,
   fun hN _ hs => eulerMaclaurinZeta_eq_riemannZeta_of_emDomain hN hs,
   fun t _ hN => riemannZeta_critical_line_eulerMaclaurin_bound t hN⟩

end CompleteRiemannVerification.Stone7Step52Mobile

/-! ============================================================================
    SECTION I: `CompleteRiemannVerification.ZeroDensityMeanSquareBridge` (`v0.179.0`)
    Unconditional Euler–Maclaurin Vertical `L²` Mean-Square Bridge &
    Zero-Hypothesis Explicit Zero-Density Bound on `riemannZeta`
    ============================================================================ -/

noncomputable section
open scoped BigOperators Real
open MeasureTheory Set Filter Finset Complex Topology

namespace CompleteRiemannVerification
namespace ZeroDensityMeanSquareBridge

private lemma one_le_mul_v0179 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  have h1 : 1 * 1 ≤ a * b := Nat.mul_le_mul ha hb
  simpa using h1

private lemma norm_moebius_le_one_v0179 (m : ℕ) : ‖(ArithmeticFunction.moebius m : ℂ)‖ ≤ 1 := by
  have h1 : ‖(ArithmeticFunction.moebius m : ℂ)‖ = |(ArithmeticFunction.moebius m : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  rw [h1]
  by_cases hsq : Squarefree m
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · have hzero : ArithmeticFunction.moebius m = 0 := by
      by_contra hne
      exact hsq (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hne)
    rw [hzero]
    simp

private lemma continuous_sum_fn_v0179 {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  | @insert i s hi ih =>
    have hpt : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hpt]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma dirichletPoly_continuous_v0179 (N : ℕ) (a : ℕ → ℂ) (σ : ℝ) :
    Continuous (ZeroDensityEstimate.dirichletPoly N a σ) := by
  unfold ZeroDensityEstimate.dirichletPoly
  apply continuous_sum_fn_v0179
  intro n _
  apply Continuous.mul continuous_const
  apply Complex.continuous_exp.comp
  apply Continuous.neg
  apply Continuous.mul continuous_const
  apply Complex.continuous_ofReal.comp
  exact continuous_id.mul continuous_const

/-! ### Part 1: Dirichlet Partial Sum & Pointwise Euler–Maclaurin Tail Bound -/

/-- Finite Dirichlet partial sum `D_K(s) = ∑_{n=1}^K n^{-s}` of `riemannZeta`. -/
noncomputable def zetaPartialSum (K : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 K, (n : ℂ) ^ (-s)

/-- Relation between `Stone7Step51Mobile.emApprox K s` and `zetaPartialSum K s`:
    `emApprox K s = D_K(s) - (1/2) K^{-s} + K^{1-s}/(s-1) + (s/12) K^{-s-1}`. -/
private lemma emApprox_eq_zetaPartialSum_add {K : ℕ} (hK : 1 ≤ K) (s : ℂ) :
    Stone7Step51Mobile.emApprox K s =
      zetaPartialSum K s - (1 / 2 : ℂ) * ((K : ℝ) : ℂ) ^ (-s) +
        ((K : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
        (s / 12) * ((K : ℝ) : ℂ) ^ (-s - 1) := by
  unfold Stone7Step51Mobile.emApprox zetaPartialSum
  have hIcc : Finset.Icc 1 K = insert K (Finset.Ico 1 K) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnotmem : K ∉ Finset.Ico 1 K := by simp
  have hsum :
      (∑ n ∈ Finset.Icc 1 K, (n : ℂ) ^ (-s)) =
        (∑ n ∈ Finset.Ico 1 K, ((n : ℝ) : ℂ) ^ (-s)) + ((K : ℝ) : ℂ) ^ (-s) := by
    rw [hIcc, Finset.sum_insert hnotmem, add_comm]
    simp only [Complex.ofReal_natCast]
  rw [hsum]
  ring

/-- **Pointwise Euler–Maclaurin Tail Bound (UNCONDITIONAL)**:
    For every `1 ≤ K`, `0 ≤ σ' < 1`, `1 ≤ V`, and `|v| ≤ V`:
    `‖ζ(σ' + iv) - D_K(σ' + iv)‖ ≤ K^(1-σ')/(1-σ') + (1/2) K^(-σ') + V² K^(-σ'-1)`. -/
theorem riemannZeta_sub_partialSum_le {K : ℕ} {σ' v V : ℝ}
    (hK : 1 ≤ K) (hσ0 : 0 ≤ σ') (hσ1 : σ' < 1) (hV : 1 ≤ V) (hv : |v| ≤ V) :
    ‖riemannZeta ((σ' : ℂ) + (v : ℂ) * Complex.I) -
        zetaPartialSum K ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      (K : ℝ) ^ (1 - σ') / (1 - σ') +
      (1 / 2 : ℝ) * (K : ℝ) ^ (-σ') +
      V ^ 2 * (K : ℝ) ^ (-σ' - 1) := by
  set s : ℂ := (σ' : ℂ) + (v : ℂ) * Complex.I
  have hs_re : s.re = σ' := by
    simp [s, Complex.add_re, Complex.mul_re]
  have hs_im : s.im = v := by
    simp [s, Complex.add_im, Complex.mul_im]
  have hs_ne1 : s ≠ 1 := ZeroDensityClassIIBridge.vertical_line_ne_one (ne_of_lt hσ1) v
  have hs_mem : s ∈ Stone7Step52Mobile.emDomain := ⟨by linarith [hs_re], hs_ne1⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hEM := Stone7Step52Mobile.riemannZeta_eulerMaclaurin_bound_of_emDomain hs_mem hK
  rw [hs_re] at hEM
  have hdecomp :
      riemannZeta s - zetaPartialSum K s =
        (riemannZeta s - Stone7Step51Mobile.emApprox K s) +
        (-(1 / 2 : ℂ) * ((K : ℝ) : ℂ) ^ (-s)) +
        (((K : ℝ) : ℂ) ^ (1 - s) / (s - 1)) +
        ((s / 12) * ((K : ℝ) : ℂ) ^ (-s - 1)) := by
    rw [emApprox_eq_zetaPartialSum_add hK s]
    ring
  rw [hdecomp]
  -- Norm bounds on each of the four pieces
  have hK_neg_s : ‖((K : ℝ) : ℂ) ^ (-s)‖ = (K : ℝ) ^ (-σ') := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hK_pos]
    simp [hs_re]
  have hK_one_sub_s : ‖((K : ℝ) : ℂ) ^ (1 - s)‖ = (K : ℝ) ^ (1 - σ') := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hK_pos]
    simp [hs_re]
  have hK_neg_s_sub1 : ‖((K : ℝ) : ℂ) ^ (-s - 1)‖ = (K : ℝ) ^ (-σ' - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hK_pos]
    simp [hs_re]
  have hs_norm : ‖s‖ ≤ 2 * V := by
    have h1 : ‖s‖ ≤ ‖(σ' : ℂ)‖ + ‖(v : ℂ) * Complex.I‖ := norm_add_le _ _
    have h2 : ‖(σ' : ℂ)‖ = σ' := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ0]
    have h3 : ‖(v : ℂ) * Complex.I‖ = |v| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hs1_norm : ‖s + 1‖ ≤ 3 * V := by
    have h1 : ‖s + 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    rw [norm_one] at h1
    linarith
  have hs_sub1_lo : 1 - σ' ≤ ‖s - 1‖ := by
    have h1 := Complex.abs_re_le_norm (s - 1)
    have hre : (s - 1).re = σ' - 1 := by simp [hs_re]
    rw [hre, abs_of_neg (by linarith)] at h1
    linarith
  have hterm1 : ‖riemannZeta s - Stone7Step51Mobile.emApprox K s‖ ≤
      (1 / 2 : ℝ) * V ^ 2 * (K : ℝ) ^ (-σ' - 1) := by
    have hnum : ‖s‖ * ‖s + 1‖ ≤ 6 * V ^ 2 := by nlinarith [norm_nonneg s, norm_nonneg (s + 1)]
    have hden : (12 : ℝ) ≤ 12 * (σ' + 1) := by linarith
    have hfrac : ‖s‖ * ‖s + 1‖ / (12 * (σ' + 1)) ≤ (1 / 2 : ℝ) * V ^ 2 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 12 * (σ' + 1))]
      nlinarith
    exact le_trans hEM (mul_le_mul_of_nonneg_right hfrac (Real.rpow_nonneg hK_pos.le _))
  have hterm2 : ‖-(1 / 2 : ℂ) * ((K : ℝ) : ℂ) ^ (-s)‖ = (1 / 2 : ℝ) * (K : ℝ) ^ (-σ') := by
    rw [norm_mul, norm_neg, hK_neg_s]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
  have hterm3 : ‖((K : ℝ) : ℂ) ^ (1 - s) / (s - 1)‖ ≤ (K : ℝ) ^ (1 - σ') / (1 - σ') := by
    rw [norm_div, hK_one_sub_s]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hK_pos.le _) (by linarith) hs_sub1_lo
  have hterm4 : ‖(s / 12) * ((K : ℝ) : ℂ) ^ (-s - 1)‖ ≤
      (1 / 2 : ℝ) * V ^ 2 * (K : ℝ) ^ (-σ' - 1) := by
    rw [norm_mul, norm_div, hK_neg_s_sub1]
    have h12 : ‖(12 : ℂ)‖ = (12 : ℝ) := by norm_num
    rw [h12]
    have hfrac : ‖s‖ / 12 ≤ (1 / 2 : ℝ) * V ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hfrac (Real.rpow_nonneg hK_pos.le _)
  have htri1 := norm_add_le
    ((riemannZeta s - Stone7Step51Mobile.emApprox K s) +
      (-(1 / 2 : ℂ) * ((K : ℝ) : ℂ) ^ (-s)) +
      (((K : ℝ) : ℂ) ^ (1 - s) / (s - 1)))
    ((s / 12) * ((K : ℝ) : ℂ) ^ (-s - 1))
  have htri2 := norm_add_le
    ((riemannZeta s - Stone7Step51Mobile.emApprox K s) +
      (-(1 / 2 : ℂ) * ((K : ℝ) : ℂ) ^ (-s)))
    (((K : ℝ) : ℂ) ^ (1 - s) / (s - 1))
  have htri3 := norm_add_le
    (riemannZeta s - Stone7Step51Mobile.emApprox K s)
    (-(1 / 2 : ℂ) * ((K : ℝ) : ℂ) ^ (-s))
  linarith

/-! ### Part 2: Exact Truncated Möbius Convolution & Product Identity -/

/-- Exact truncated Dirichlet convolution coefficient of `D_K(s) · M_X(s) - 1`. -/
noncomputable def truncConvCoeff (X K n : ℕ) : ℂ :=
  if n ≤ 1 then 0
  else ∑ m ∈ n.divisors.filter (fun m => m ≤ X ∧ n / m ≤ K),
    (ArithmeticFunction.moebius m : ℂ)

/-- **Exact Cancellation (`truncConvCoeff_vanish`)**:
    When `X ≤ K`, `truncConvCoeff X K n = 0` for all `n ≤ X`. -/
theorem truncConvCoeff_vanish {X K n : ℕ} (hXK : X ≤ K) (hn : n ≤ X) :
    truncConvCoeff X K n = 0 := by
  unfold truncConvCoeff
  split_ifs with h1
  · rfl
  · have hn_ge2 : 2 ≤ n := by omega
    have hfilt : n.divisors.filter (fun m => m ≤ X ∧ n / m ≤ K) = n.divisors := by
      refine Finset.filter_true_of_mem fun m hm => ?_
      have hm_le : m ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hm)
      have hdiv_le : n / m ≤ n := Nat.div_le_self n m
      exact ⟨le_trans hm_le hn, le_trans hdiv_le (le_trans hn hXK)⟩
    rw [hfilt]
    have hcancel := ZeroDensityMollifierBridge.mollifier_dirichlet_cancellation_coeffs X
    have hsum0 : ZeroDensityMollifierBridge.mollifierConvCoeff X n = 0 := hcancel.2.1 n hn_ge2 hn
    unfold ZeroDensityMollifierBridge.mollifierConvCoeff at hsum0
    have hfiltX : n.divisors.filter (fun d => d ≤ X) = n.divisors := by
      refine Finset.filter_true_of_mem fun d hd => ?_
      exact le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)) hn
    rw [hfiltX] at hsum0
    have hcast :
        (∑ m ∈ n.divisors, (ArithmeticFunction.moebius m : ℂ)) =
          ((∑ m ∈ n.divisors, ArithmeticFunction.moebius m : ℤ) : ℂ) := by
      push_cast; rfl
    rw [hcast, hsum0, Int.cast_zero]

/-- **Divisor Bound (`norm_truncConvCoeff_le_divisors`)**:
    `‖truncConvCoeff X K n‖ ≤ d(n)` for every `X, K, n : ℕ`. -/
theorem norm_truncConvCoeff_le_divisors (X K n : ℕ) :
    ‖truncConvCoeff X K n‖ ≤ (n.divisors.card : ℝ) := by
  unfold truncConvCoeff
  split_ifs
  · rw [norm_zero]; exact Nat.cast_nonneg _
  · calc ‖∑ m ∈ n.divisors.filter (fun m => m ≤ X ∧ n / m ≤ K),
            (ArithmeticFunction.moebius m : ℂ)‖
        ≤ ∑ m ∈ n.divisors.filter (fun m => m ≤ X ∧ n / m ≤ K),
            ‖(ArithmeticFunction.moebius m : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ n.divisors.filter (fun m => m ≤ X ∧ n / m ≤ K), (1 : ℝ) := by
          exact Finset.sum_le_sum fun m _ => norm_moebius_le_one_v0179 m
      _ = ((n.divisors.filter (fun m => m ≤ X ∧ n / m ≤ K)).card : ℝ) := by simp
      _ ≤ (n.divisors.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

/-- Exact identity `(n : ℂ) ^ (-(σ' + v * I)) = (n^(-σ') : ℝ) * exp(-I * (v * log n))` for `n ≥ 1`. -/
private lemma nat_cpow_neg_add_eq {n : ℕ} (hn : 1 ≤ n) (σ' v : ℝ) :
    (n : ℂ) ^ (-((σ' : ℂ) + (v : ℂ) * Complex.I)) =
      ((((n : ℝ) ^ (-σ')) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((v * Real.log (n : ℝ) : ℝ) : ℂ))) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show -((σ' : ℂ) + (v : ℂ) * Complex.I) = -(σ' : ℂ) + (-(v : ℂ) * Complex.I) by ring,
      Complex.cpow_add _ _ hn_ne]
  exact ZeroDensityMollifierBridge.nat_cpow_neg_sigma_mul_it hn σ' v

/-- `mobiusMollifier X (σ' + v * I)` equals `ZeroDensityEstimate.dirichletPoly X μ σ' v`. -/
theorem mobiusMollifier_eq_dirichletPoly (X : ℕ) (σ' v : ℝ) :
    ZeroDensityMollifierBridge.mobiusMollifier X ((σ' : ℂ) + (v : ℂ) * Complex.I) =
      ZeroDensityEstimate.dirichletPoly X (fun m => (ArithmeticFunction.moebius m : ℂ)) σ' v := by
  unfold ZeroDensityMollifierBridge.mobiusMollifier ZeroDensityEstimate.dirichletPoly
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  rw [nat_cpow_neg_add_eq hm1 σ' v, mul_assoc]

/-- **Exact Product Identity (`zetaPartialSum_mul_mobiusMollifier_sub_one_eq`)**:
    For `1 ≤ X`, `1 ≤ K`, and any `σ', v : ℝ`:
    `D_K(σ' + iv) · M_X(σ' + iv) - 1 = dirichletPoly (K * X) (truncConvCoeff X K) σ' v`. -/
theorem zetaPartialSum_mul_mobiusMollifier_sub_one_eq {X K : ℕ} (hX : 1 ≤ X) (hK : 1 ≤ K)
    (σ' v : ℝ) :
    zetaPartialSum K ((σ' : ℂ) + (v : ℂ) * Complex.I) *
        ZeroDensityMollifierBridge.mobiusMollifier X ((σ' : ℂ) + (v : ℂ) * Complex.I) - 1 =
      ZeroDensityEstimate.dirichletPoly (K * X) (truncConvCoeff X K) σ' v := by
  set s : ℂ := (σ' : ℂ) + (v : ℂ) * Complex.I
  have hprod :
      zetaPartialSum K s * ZeroDensityMollifierBridge.mobiusMollifier X s =
        ∑ p ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 X,
          (ArithmeticFunction.moebius p.2 : ℂ) * ((p.1 * p.2 : ℕ) : ℂ) ^ (-s) := by
    unfold zetaPartialSum ZeroDensityMollifierBridge.mobiusMollifier
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p hp => ?_
    have hk1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1
    have hm1 : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1
    have hmul : (p.1 : ℂ) ^ (-s) * (p.2 : ℂ) ^ (-s) = ((p.1 * p.2 : ℕ) : ℂ) ^ (-s) := by
      have h1 := Complex.ofReal_mul_cpow (Nat.cast_nonneg (α := ℝ) p.1) (p.2 : ℂ) (-s)
      simp only [Complex.ofReal_natCast, Nat.cast_mul] at h1 ⊢
      exact h1.symm
    calc (p.1 : ℂ) ^ (-s) * ((ArithmeticFunction.moebius p.2 : ℂ) * (p.2 : ℂ) ^ (-s))
        = (ArithmeticFunction.moebius p.2 : ℂ) * ((p.1 : ℂ) ^ (-s) * (p.2 : ℂ) ^ (-s)) := by ring
      _ = (ArithmeticFunction.moebius p.2 : ℂ) * ((p.1 * p.2 : ℕ) : ℂ) ^ (-s) := by rw [hmul]
  have hmaps : ∀ p ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 X, p.1 * p.2 ∈ Finset.Icc 1 (K * X) := by
    intro p hp
    have hp1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
    have hp2 := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
    exact Finset.mem_Icc.mpr ⟨one_le_mul_v0179 hp1.1 hp2.1, Nat.mul_le_mul hp1.2 hp2.2⟩
  have hfiber :
      (∑ p ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 X,
          (ArithmeticFunction.moebius p.2 : ℂ) * ((p.1 * p.2 : ℕ) : ℂ) ^ (-s)) =
        ∑ n ∈ Finset.Icc 1 (K * X),
          (∑ m ∈ n.divisors.filter (fun m => m ≤ X ∧ n / m ≤ K),
            (ArithmeticFunction.moebius m : ℂ)) * (n : ℂ) ^ (-s) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      refine ⟨⟨⟨p.1, by linarith⟩, by omega⟩, hp.1.2.2, ?_⟩
      have hdiv : n / p.2 = p.1 := by
        rw [← hp.2]
        exact Nat.mul_div_cancel p.1 (by omega)
      rw [hdiv]
      exact hp.1.1.2
    · intro p hp q hq heq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hq
      have hp1_eq : p.1 = q.1 := by
        have hmul : p.1 * p.2 = q.1 * p.2 := by rw [hp.2, ← hq.2, heq]
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p.2) hmul
      exact Prod.ext hp1_eq heq
    · intro m hm
      simp only [Finset.mem_filter, Nat.mem_divisors] at hm
      have hm_dvd : m ∣ n := hm.1.1
      have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd (by omega)
      have hmul_eq : (n / m) * m = n := Nat.div_mul_cancel hm_dvd
      have hdiv_pos : 1 ≤ n / m := by
        rcases Nat.eq_zero_or_pos (n / m) with h0 | hpos
        · rw [h0, zero_mul] at hmul_eq
          omega
        · exact hpos
      refine ⟨(n / m, m), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hdiv_pos, hm.2.2⟩, ⟨hm_pos, hm.2.1⟩⟩, hmul_eq⟩
    · intro p hp
      simp only [Finset.mem_filter] at hp
      rw [hp.2]
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 (K * X) :=
    Finset.mem_Icc.mpr ⟨le_rfl, one_le_mul_v0179 hK hX⟩
  have h1_val :
      (∑ m ∈ (1 : ℕ).divisors.filter (fun m => m ≤ X ∧ 1 / m ≤ K),
        (ArithmeticFunction.moebius m : ℂ)) * ((1 : ℕ) : ℂ) ^ (-s) = 1 := by
    have hfilt1 : (1 : ℕ).divisors.filter (fun m => m ≤ X ∧ 1 / m ≤ K) = {1} := by
      ext m
      simp only [Finset.mem_filter, Nat.divisors_one, Finset.mem_singleton]
      constructor
      · intro h; exact h.1
      · intro h; subst h; exact ⟨rfl, hX, by simpa using hK⟩
    rw [hfilt1, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one, Int.cast_one,
        Nat.cast_one, Complex.one_cpow, mul_one]
  rw [hprod, hfiber]
  rw [← Finset.add_sum_erase _ _ h1_mem, h1_val, add_sub_cancel_left]
  unfold ZeroDensityEstimate.dirichletPoly
  rw [← Finset.add_sum_erase _ _ h1_mem]
  have h0_val :
      (truncConvCoeff X K 1 * ((((1 : ℕ) : ℝ) ^ (-σ')) : ℝ)) *
        Complex.exp (-(Complex.I * ((v * Real.log ((1 : ℕ) : ℝ) : ℝ) : ℂ))) = 0 := by
    simp [truncConvCoeff]
  rw [h0_val, zero_add]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_ne1 : n ≠ 1 := (Finset.mem_erase.mp hn).1
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_erase.mp hn).2).1
  have hnot_le1 : ¬ n ≤ 1 := by omega
  unfold truncConvCoeff
  split_ifs
  rw [nat_cpow_neg_add_eq hn1 σ' v, mul_assoc]

/-! ### Part 3: Unconditional Vertical `L²` Mean-Square Bound on `mollifiedZetaRemainder X` -/

/-- Explicit closed-form Euler–Maclaurin vertical `L²` mean-square upper bound for
    `∫_a^b ‖ζ(σ' + iv) M_X(σ' + iv) - 1‖² dv`, parameterized by `σ_lo ≤ σ' ≤ σ_hi`
    so it applies uniformly across any collar strip `σ' ∈ [σ - r, σ + r]`. -/
noncomputable def mollifiedZetaEMBound (X K : ℕ) (σ_lo σ_hi a b V : ℝ) : ℝ :=
  2 * ((b - a) + 4 * ((K * X : ℕ) : ℝ) * (1 + Real.log ((K * X : ℕ) : ℝ))) *
      ((X : ℝ) ^ (1 - 2 * σ_lo) * (1 + Real.log ((K * X : ℕ) : ℝ)) ^ 4) +
  2 * ((K : ℝ) ^ (1 - σ_lo) / (1 - σ_hi) + (1 / 2 : ℝ) * (K : ℝ) ^ (-σ_lo) +
        V ^ 2 * (K : ℝ) ^ (-σ_lo - 1)) ^ 2 *
      (((b - a) + 4 * (X : ℝ) * (1 + Real.log (X : ℝ))) * (1 + Real.log (X : ℝ)))

/-- Monotonicity of `mollifiedZetaEMBound` as `σ'` varies inside `[σ_lo, σ_hi]`. -/
private lemma mollifiedZetaEMBound_mono {X K : ℕ} {σ_lo σ' σ_hi a b V : ℝ}
    (hX : 1 ≤ X) (hK : 1 ≤ K) (hab : a ≤ b)
    (hlo : σ_lo ≤ σ') (hhi : σ' ≤ σ_hi) (hhi1 : σ_hi < 1) :
    mollifiedZetaEMBound X K σ' σ' a b V ≤ mollifiedZetaEMBound X K σ_lo σ_hi a b V := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKX1 : (1 : ℝ) ≤ ((K * X : ℕ) : ℝ) := by exact_mod_cast one_le_mul_v0179 hK hX
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have hlogKX_nn : 0 ≤ Real.log ((K * X : ℕ) : ℝ) := Real.log_nonneg hKX1
  have hpowX : (X : ℝ) ^ (1 - 2 * σ') ≤ (X : ℝ) ^ (1 - 2 * σ_lo) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hpowK1 : (K : ℝ) ^ (1 - σ') ≤ (K : ℝ) ^ (1 - σ_lo) :=
    Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
  have hpowK2 : (K : ℝ) ^ (-σ') ≤ (K : ℝ) ^ (-σ_lo) :=
    Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
  have hpowK3 : (K : ℝ) ^ (-σ' - 1) ≤ (K : ℝ) ^ (-σ_lo - 1) :=
    Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
  have hdiv : (K : ℝ) ^ (1 - σ') / (1 - σ') ≤ (K : ℝ) ^ (1 - σ_lo) / (1 - σ_hi) := by
    calc (K : ℝ) ^ (1 - σ') / (1 - σ')
        ≤ (K : ℝ) ^ (1 - σ_lo) / (1 - σ') :=
          div_le_div_of_nonneg_right hpowK1 (by linarith)
      _ ≤ (K : ℝ) ^ (1 - σ_lo) / (1 - σ_hi) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _) (by linarith) (by linarith)
  have hB_nn : 0 ≤ (K : ℝ) ^ (1 - σ') / (1 - σ') + (1 / 2 : ℝ) * (K : ℝ) ^ (-σ') +
      V ^ 2 * (K : ℝ) ^ (-σ' - 1) := by
    have h1 : 0 ≤ (K : ℝ) ^ (1 - σ') / (1 - σ') :=
      div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)
    have h2 : 0 ≤ (1 / 2 : ℝ) * (K : ℝ) ^ (-σ') :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
    have h3 : 0 ≤ V ^ 2 * (K : ℝ) ^ (-σ' - 1) :=
      mul_nonneg (sq_nonneg V) (Real.rpow_nonneg (by linarith) _)
    linarith
  have hB_le :
      (K : ℝ) ^ (1 - σ') / (1 - σ') + (1 / 2 : ℝ) * (K : ℝ) ^ (-σ') + V ^ 2 * (K : ℝ) ^ (-σ' - 1) ≤
      (K : ℝ) ^ (1 - σ_lo) / (1 - σ_hi) + (1 / 2 : ℝ) * (K : ℝ) ^ (-σ_lo) + V ^ 2 * (K : ℝ) ^ (-σ_lo - 1) := by
    have h3 : V ^ 2 * (K : ℝ) ^ (-σ' - 1) ≤ V ^ 2 * (K : ℝ) ^ (-σ_lo - 1) :=
      mul_le_mul_of_nonneg_left hpowK3 (sq_nonneg V)
    linarith
  have hBsq :
      ((K : ℝ) ^ (1 - σ') / (1 - σ') + (1 / 2 : ℝ) * (K : ℝ) ^ (-σ') + V ^ 2 * (K : ℝ) ^ (-σ' - 1)) ^ 2 ≤
      ((K : ℝ) ^ (1 - σ_lo) / (1 - σ_hi) + (1 / 2 : ℝ) * (K : ℝ) ^ (-σ_lo) + V ^ 2 * (K : ℝ) ^ (-σ_lo - 1)) ^ 2 :=
    pow_le_pow_left₀ hB_nn hB_le 2
  unfold mollifiedZetaEMBound
  have hc1_nn : 0 ≤ 2 * ((b - a) + 4 * ((K * X : ℕ) : ℝ) * (1 + Real.log ((K * X : ℕ) : ℝ))) := by
    nlinarith
  have hc2_nn : 0 ≤ ((b - a) + 4 * (X : ℝ) * (1 + Real.log (X : ℝ))) * (1 + Real.log (X : ℝ)) := by
    have h1 : 0 ≤ (b - a) + 4 * (X : ℝ) * (1 + Real.log (X : ℝ)) := by nlinarith
    exact mul_nonneg h1 (by linarith)
  have ht1 :
      2 * ((b - a) + 4 * ((K * X : ℕ) : ℝ) * (1 + Real.log ((K * X : ℕ) : ℝ))) *
          ((X : ℝ) ^ (1 - 2 * σ') * (1 + Real.log ((K * X : ℕ) : ℝ)) ^ 4) ≤
      2 * ((b - a) + 4 * ((K * X : ℕ) : ℝ) * (1 + Real.log ((K * X : ℕ) : ℝ))) *
          ((X : ℝ) ^ (1 - 2 * σ_lo) * (1 + Real.log ((K * X : ℕ) : ℝ)) ^ 4) := by
    refine mul_le_mul_of_nonneg_left ?_ hc1_nn
    exact mul_le_mul_of_nonneg_right hpowX (pow_nonneg (by linarith) 4)
  have ht2 :
      2 * ((K : ℝ) ^ (1 - σ') / (1 - σ') + (1 / 2 : ℝ) * (K : ℝ) ^ (-σ') +
            V ^ 2 * (K : ℝ) ^ (-σ' - 1)) ^ 2 *
          (((b - a) + 4 * (X : ℝ) * (1 + Real.log (X : ℝ))) * (1 + Real.log (X : ℝ))) ≤
      2 * ((K : ℝ) ^ (1 - σ_lo) / (1 - σ_hi) + (1 / 2 : ℝ) * (K : ℝ) ^ (-σ_lo) +
            V ^ 2 * (K : ℝ) ^ (-σ_lo - 1)) ^ 2 *
          (((b - a) + 4 * (X : ℝ) * (1 + Real.log (X : ℝ))) * (1 + Real.log (X : ℝ))) := by
    refine mul_le_mul_of_nonneg_right ?_ hc2_nn
    linarith
  linarith

/-- **Unconditional Vertical `L²` Mean-Square Bound on `mollifiedZetaRemainder X` (`v0.179.0`)**:
    For every `1 ≤ X ≤ K`, `1/2 ≤ σ' < 1`, `a ≤ b`, `1 ≤ V`, `|a| ≤ V`, `|b| ≤ V`:
    `∫_a^b ‖ζ(σ' + iv) M_X(σ' + iv) - 1‖² dv ≤ mollifiedZetaEMBound X K σ' σ' a b V`. -/
theorem mollifiedZetaRemainder_vertical_L2_le {X K : ℕ} {σ' a b V : ℝ}
    (hX : 1 ≤ X) (hXK : X ≤ K) (hσ_lo : (1 : ℝ) / 2 ≤ σ') (hσ_hi : σ' < 1)
    (hab : a ≤ b) (hV : 1 ≤ V) (haV : |a| ≤ V) (hbV : |b| ≤ V) :
    (∫ v in a..b,
      ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) ≤
      mollifiedZetaEMBound X K σ' σ' a b V := by
  have hK : 1 ≤ K := le_trans hX hXK
  have hKX : 1 ≤ K * X := one_le_mul_v0179 hK hX
  set B : ℝ := (K : ℝ) ^ (1 - σ') / (1 - σ') + (1 / 2 : ℝ) * (K : ℝ) ^ (-σ') +
      V ^ 2 * (K : ℝ) ^ (-σ' - 1)
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have h1 : 0 ≤ (K : ℝ) ^ (1 - σ') / (1 - σ') :=
      div_nonneg (Real.rpow_nonneg hK_pos.le _) (by linarith)
    have h2 : 0 ≤ (1 / 2 : ℝ) * (K : ℝ) ^ (-σ') :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg hK_pos.le _)
    have h3 : 0 ≤ V ^ 2 * (K : ℝ) ^ (-σ' - 1) :=
      mul_nonneg (sq_nonneg V) (Real.rpow_nonneg hK_pos.le _)
    linarith
  -- Pointwise splitting on `v ∈ [a, b]`
  have hpt : ∀ v ∈ Set.Icc a b,
      ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 ≤
        2 * ‖ZeroDensityEstimate.dirichletPoly (K * X) (truncConvCoeff X K) σ' v‖ ^ 2 +
        2 * B ^ 2 * ‖ZeroDensityEstimate.dirichletPoly X (fun m => (ArithmeticFunction.moebius m : ℂ)) σ' v‖ ^ 2 := by
    intro v hv
    set s : ℂ := (σ' : ℂ) + (v : ℂ) * Complex.I
    have hv_abs : |v| ≤ V := by
      rw [abs_le]
      have ha_lo : -V ≤ a := (abs_le.mp haV).1
      have hb_hi : b ≤ V := (abs_le.mp hbV).2
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hsplit :
        ZeroDensityMollifierBridge.mollifiedZetaRemainder X s =
          (zetaPartialSum K s * ZeroDensityMollifierBridge.mobiusMollifier X s - 1) +
          (riemannZeta s - zetaPartialSum K s) * ZeroDensityMollifierBridge.mobiusMollifier X s := by
      unfold ZeroDensityMollifierBridge.mollifiedZetaRemainder
      ring
    rw [hsplit, zetaPartialSum_mul_mobiusMollifier_sub_one_eq hX hK σ' v,
        mobiusMollifier_eq_dirichletPoly X σ' v]
    have htri := norm_add_le
      (ZeroDensityEstimate.dirichletPoly (K * X) (truncConvCoeff X K) σ' v)
      ((riemannZeta s - zetaPartialSum K s) *
        ZeroDensityEstimate.dirichletPoly X (fun m => (ArithmeticFunction.moebius m : ℂ)) σ' v)
    have hsq : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y => by
      nlinarith [sq_nonneg (x - y)]
    have hstep1 :
        ‖ZeroDensityEstimate.dirichletPoly (K * X) (truncConvCoeff X K) σ' v +
          (riemannZeta s - zetaPartialSum K s) *
            ZeroDensityEstimate.dirichletPoly X (fun m => (ArithmeticFunction.moebius m : ℂ)) σ' v‖ ^ 2 ≤
          2 * ‖ZeroDensityEstimate.dirichletPoly (K * X) (truncConvCoeff X K) σ' v‖ ^ 2 +
          2 * ‖(riemannZeta s - zetaPartialSum K s) *
            ZeroDensityEstimate.dirichletPoly X (fun m => (ArithmeticFunction.moebius m : ℂ)) σ' v‖ ^ 2 := by
      calc _ ≤ (‖ZeroDensityEstimate.dirichletPoly (K * X) (truncConvCoeff X K) σ' v‖ +
                ‖(riemannZeta s - zetaPartialSum K s) *
                  ZeroDensityEstimate.dirichletPoly X (fun m => (ArithmeticFunction.moebius m : ℂ)) σ' v‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ _ := hsq _ _
    have htail : ‖riemannZeta s - zetaPartialSum K s‖ ≤ B :=
      riemannZeta_sub_partialSum_le hK (by linarith) hσ_hi hV hv_abs
    have htail_sq : ‖riemannZeta s - zetaPartialSum K s‖ ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htail 2
    have hmul_norm :
        ‖(riemannZeta s - zetaPartialSum K s) *
          ZeroDensityEstimate.dirichletPoly X (fun m => (ArithmeticFunction.moebius m : ℂ)) σ' v‖ ^ 2 =
          ‖riemannZeta s - zetaPartialSum K s‖ ^ 2 *
          ‖ZeroDensityEstimate.dirichletPoly X (fun m => (ArithmeticFunction.moebius m : ℂ)) σ' v‖ ^ 2 := by
      rw [norm_mul, mul_pow]
    rw [hmul_norm] at hstep1
    have h2 :
        2 * (‖riemannZeta s - zetaPartialSum K s‖ ^ 2 *
          ‖ZeroDensityEstimate.dirichletPoly X (fun m => (ArithmeticFunction.moebius m : ℂ)) σ' v‖ ^ 2) ≤
        2 * B ^ 2 *
          ‖ZeroDensityEstimate.dirichletPoly X (fun m => (ArithmeticFunction.moebius m : ℂ)) σ' v‖ ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_right htail_sq
        (sq_nonneg ‖ZeroDensityEstimate.dirichletPoly X (fun m => (ArithmeticFunction.moebius m : ℂ)) σ' v‖)
      linarith
    linarith
  -- Continuity & integrability of LHS and both RHS pieces
  have hdiffOn :
      DifferentiableOn ℂ (ZeroDensityMollifierBridge.mollifiedZetaRemainder X) {s : ℂ | s ≠ 1} :=
    (ZeroDensityMollifierBridge.mollifiedZetaRemainder_at_zero_and_holomorphic X).2.1
  have hcont_f : Continuous (fun v : ℝ =>
      ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) := by
    have h1 : Continuous (fun v : ℝ =>
        ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ' : ℂ) + (v : ℂ) * Complex.I)) := by
      rw [continuous_iff_continuousAt]
      intro v
      have hs1 := ZeroDensityClassIIBridge.vertical_line_ne_one (ne_of_lt hσ_hi) v
      have hAt := (hdiffOn.differentiableAt (isOpen_ne.mem_nhds hs1)).continuousAt
      have hmap : ContinuousAt (fun t : ℝ => (σ' : ℂ) + (t : ℂ) * Complex.I) v :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      exact hAt.comp (f := fun t : ℝ => (σ' : ℂ) + (t : ℂ) * Complex.I) hmap
    exact (continuous_norm.comp h1).pow 2
  have hcont_Q : Continuous (fun v : ℝ =>
      ‖ZeroDensityEstimate.dirichletPoly (K * X) (truncConvCoeff X K) σ' v‖ ^ 2) :=
    (continuous_norm.comp (dirichletPoly_continuous_v0179 (K * X) (truncConvCoeff X K) σ')).pow 2
  have hcont_M : Continuous (fun v : ℝ =>
      ‖ZeroDensityEstimate.dirichletPoly X (fun m => (ArithmeticFunction.moebius m : ℂ)) σ' v‖ ^ 2) :=
    (continuous_norm.comp (dirichletPoly_continuous_v0179 X (fun m => (ArithmeticFunction.moebius m : ℂ)) σ')).pow 2
  have hi_Q : IntervalIntegrable (fun v : ℝ =>
      2 * ‖ZeroDensityEstimate.dirichletPoly (K * X) (truncConvCoeff X K) σ' v‖ ^ 2)
      MeasureTheory.volume a b :=
    (continuous_const.mul hcont_Q).intervalIntegrable a b
  have hi_M : IntervalIntegrable (fun v : ℝ =>
      2 * B ^ 2 * ‖ZeroDensityEstimate.dirichletPoly X (fun m => (ArithmeticFunction.moebius m : ℂ)) σ' v‖ ^ 2)
      MeasureTheory.volume a b :=
    (continuous_const.mul hcont_M).intervalIntegrable a b
  have hint_mono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
    (hcont_f.intervalIntegrable a b) (hi_Q.add hi_M) hpt
  have hadd := intervalIntegral.integral_add (μ := MeasureTheory.volume) hi_Q hi_M
  rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_mono
  -- Apply Montgomery-Vaughan to Q_{X,K} and M_X
  have hmv_Q := ZeroDensityEstimate.dirichletPoly_mean_value_on_interval
    (K * X) (truncConvCoeff X K) σ' a b hKX hab
  have hmv_M := ZeroDensityEstimate.dirichletPoly_mean_value_on_interval
    X (fun m => (ArithmeticFunction.moebius m : ℂ)) σ' a b hX hab
  -- Bound the coefficient energy of Q_{X,K} by X^(1 - 2σ') * (1 + log(KX))^4
  have hcoeff_Q :
      (∑ n ∈ Finset.Icc 1 (K * X), ‖truncConvCoeff X K n‖ ^ 2 * (n : ℝ) ^ (-2 * σ')) ≤
        (X : ℝ) ^ (1 - 2 * σ') * (1 + Real.log ((K * X : ℕ) : ℝ)) ^ 4 := by
    have hstep1 :
        (∑ n ∈ Finset.Icc 1 (K * X), ‖truncConvCoeff X K n‖ ^ 2 * (n : ℝ) ^ (-2 * σ')) ≤
          (X : ℝ) ^ (1 - 2 * σ') *
            ∑ n ∈ Finset.Icc 1 (K * X), (n.divisors.card : ℝ) ^ 2 / (n : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      by_cases hnX : n ≤ X
      · rw [truncConvCoeff_vanish hXK hnX, norm_zero, zero_pow (by norm_num), zero_mul]
        exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _)
          (div_nonneg (sq_nonneg _) (Nat.cast_nonneg n))
      · have hX_lt_n : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : X ≤ n)
        have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hexp_le : 1 - 2 * σ' ≤ 0 := by linarith
        have hrpow_le : (n : ℝ) ^ (1 - 2 * σ') ≤ (X : ℝ) ^ (1 - 2 * σ') :=
          Real.rpow_le_rpow_of_nonpos hX_pos hX_lt_n hexp_le
        have hsplit_rpow : (n : ℝ) ^ (-2 * σ') = (n : ℝ) ^ (1 - 2 * σ') / (n : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
          congr 1; ring
        have hd_le : ‖truncConvCoeff X K n‖ ^ 2 ≤ (n.divisors.card : ℝ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_truncConvCoeff_le_divisors X K n) 2
        rw [hsplit_rpow]
        calc ‖truncConvCoeff X K n‖ ^ 2 * ((n : ℝ) ^ (1 - 2 * σ') / (n : ℝ))
            ≤ (n.divisors.card : ℝ) ^ 2 * ((n : ℝ) ^ (1 - 2 * σ') / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hd_le (div_nonneg (Real.rpow_nonneg hn_pos.le _) hn_pos.le)
          _ ≤ (n.divisors.card : ℝ) ^ 2 * ((X : ℝ) ^ (1 - 2 * σ') / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hrpow_le hn_pos.le) (sq_nonneg _)
          _ = (X : ℝ) ^ (1 - 2 * σ') * ((n.divisors.card : ℝ) ^ 2 / (n : ℝ)) := by ring
    have hdiv_bd := ZeroDensityDivisorMomentBridge.sum_divisor_sq_div_nat_le hKX
    exact le_trans hstep1
      (mul_le_mul_of_nonneg_left hdiv_bd (Real.rpow_nonneg (Nat.cast_nonneg X) _))
  -- Bound the coefficient energy of M_X by 1 + log X
  have hcoeff_M :
      (∑ m ∈ Finset.Icc 1 X, ‖(ArithmeticFunction.moebius m : ℂ)‖ ^ 2 * (m : ℝ) ^ (-2 * σ')) ≤
        1 + Real.log (X : ℝ) := by
    have h1 :
        (∑ m ∈ Finset.Icc 1 X, ‖(ArithmeticFunction.moebius m : ℂ)‖ ^ 2 * (m : ℝ) ^ (-2 * σ')) ≤
          ∑ m ∈ Finset.Icc 1 X, ((m : ℝ)⁻¹) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have hmu1 : ‖(ArithmeticFunction.moebius m : ℂ)‖ ≤ 1 := norm_moebius_le_one_v0179 m
      have hmusq : ‖(ArithmeticFunction.moebius m : ℂ)‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (ArithmeticFunction.moebius m : ℂ)]
      have hrpow : (m : ℝ) ^ (-2 * σ') ≤ (m : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one (m : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
      calc ‖(ArithmeticFunction.moebius m : ℂ)‖ ^ 2 * (m : ℝ) ^ (-2 * σ')
          ≤ 1 * (m : ℝ) ^ (-2 * σ') :=
            mul_le_mul_of_nonneg_right hmusq (Real.rpow_nonneg (by linarith) _)
        _ = (m : ℝ) ^ (-2 * σ') := one_mul _
        _ ≤ (m : ℝ)⁻¹ := hrpow
    exact le_trans h1 (ZeroDensityDivisorMomentBridge.harmonic_sum_le_one_add_log hX)
  -- Combine MV + coefficient bounds
  have hKX_len_nn : 0 ≤ (b - a) + 4 * ((K * X : ℕ) : ℝ) * (1 + Real.log ((K * X : ℕ) : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log ((K * X : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hKX)
    nlinarith
  have hX_len_nn : 0 ≤ (b - a) + 4 * (X : ℝ) * (1 + Real.log (X : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    nlinarith
  have hQ_final :
      (∫ v in a..b, ‖ZeroDensityEstimate.dirichletPoly (K * X) (truncConvCoeff X K) σ' v‖ ^ 2) ≤
        ((b - a) + 4 * ((K * X : ℕ) : ℝ) * (1 + Real.log ((K * X : ℕ) : ℝ))) *
          ((X : ℝ) ^ (1 - 2 * σ') * (1 + Real.log ((K * X : ℕ) : ℝ)) ^ 4) :=
    le_trans hmv_Q (mul_le_mul_of_nonneg_left hcoeff_Q hKX_len_nn)
  have hM_final :
      (∫ v in a..b, ‖ZeroDensityEstimate.dirichletPoly X (fun m => (ArithmeticFunction.moebius m : ℂ)) σ' v‖ ^ 2) ≤
        ((b - a) + 4 * (X : ℝ) * (1 + Real.log (X : ℝ))) * (1 + Real.log (X : ℝ)) :=
    le_trans hmv_M (mul_le_mul_of_nonneg_left hcoeff_M hX_len_nn)
  have h2Q :
      2 * (∫ v in a..b, ‖ZeroDensityEstimate.dirichletPoly (K * X) (truncConvCoeff X K) σ' v‖ ^ 2) ≤
        2 * ((b - a) + 4 * ((K * X : ℕ) : ℝ) * (1 + Real.log ((K * X : ℕ) : ℝ))) *
          ((X : ℝ) ^ (1 - 2 * σ') * (1 + Real.log ((K * X : ℕ) : ℝ)) ^ 4) := by
    have h := mul_le_mul_of_nonneg_left hQ_final (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_assoc] at h
    exact h
  have h2M := mul_le_mul_of_nonneg_left hM_final (by positivity : (0 : ℝ) ≤ 2 * B ^ 2)
  unfold mollifiedZetaEMBound
  dsimp only [B] at h2M hint_mono
  linarith

/-! ### Part 4: 100% Unconditional Zero-Hypothesis Explicit Zero-Density Bound on `riemannZeta` -/

/-- **100% UNCONDITIONAL, ZERO-HYPOTHESIS Explicit Zero-Density Bound on `riemannZeta` (`v0.179.0`)**:
    Discharges the collar-strip `L²` hypothesis `hM` in `v0.178.0`'s
    `zero_density_riemannZeta_from_strip_L2_sup` completely via Euler–Maclaurin +
    Montgomery–Vaughan + sharp divisor moments + harmonic sums.
    Zero external analytic assumptions remain! -/
theorem zero_density_riemannZeta_unconditional_eulerMaclaurin_v0179 {X N K : ℕ} {σ T r : ℝ}
    (S : Finset ℝ) (hX : 1 ≤ X) (hXN : X ≤ N) (hN : 3 ≤ N) (hXK : X ≤ K) (hNT : (N : ℝ) ≤ T)
    (hσ_lo : (1 : ℝ) / 2 < σ) (hσ_hi : σ < 1)
    (hr : 0 < r) (hr_lo : r ≤ σ - (1 : ℝ) / 2) (hr_hi : r < 1 - σ)
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|)
    (hzero : ∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) :
    (S.card : ℝ) ≤
      4800 * T * (X : ℝ) ^ (1 - 2 * σ) * (Real.log T) ^ (6 : ℕ) +
      (12 * Real.log (N : ℝ) + 8 / (r ^ 2 * Real.log (N : ℝ))) *
        mollifiedZetaEMBound X K (σ - r) (σ + r)
          (-(1 / Real.log (N : ℝ)) - r) (T + 1 / Real.log (N : ℝ) + r) (T + 2) := by
  have hK : 1 ≤ K := le_trans hX hXK
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have h3 : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hexp_lt : Real.exp 1 < (N : ℝ) := lt_of_lt_of_le h3 hN3
    have hlog := Real.log_lt_log (Real.exp_pos 1) hexp_lt
    rwa [Real.log_exp] at hlog
  have hδ_pos : 0 < 1 / Real.log (N : ℝ) := by positivity
  have hδ_le1 : 1 / Real.log (N : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hT_ge3 : (3 : ℝ) ≤ T := le_trans (by exact_mod_cast hN) hNT
  have hab : -(1 / Real.log (N : ℝ)) - r ≤ T + 1 / Real.log (N : ℝ) + r := by linarith
  have hV1 : (1 : ℝ) ≤ T + 2 := by linarith
  have haV : |-(1 / Real.log (N : ℝ)) - r| ≤ T + 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hbV : |T + 1 / Real.log (N : ℝ) + r| ≤ T + 2 := by
    rw [abs_le]
    constructor <;> linarith
  refine ZeroDensityCauchyL2Bridge.zero_density_riemannZeta_from_strip_L2_sup
    S hX hXN hN hNT (le_of_lt hσ_lo) hσ_hi hr hr_hi hsub hsep hzero ?_
  intro σ' hσ'_lo hσ'_hi
  have h1 := mollifiedZetaRemainder_vertical_L2_le hX hXK
    (by linarith : (1 : ℝ) / 2 ≤ σ') (by linarith : σ' < 1) hab hV1 haV hbV
  have h2 := mollifiedZetaEMBound_mono (V := T + 2) hX hK hab hσ'_lo hσ'_hi (by linarith : σ + r < 1)
  exact le_trans h1 h2

/-! ### Part 5: Master Theorem (`v0.179.0`) -/

/-- **Master Theorem (`zero_density_mean_square_bridge_master_v0179`)**:
    Packages the complete `v0.179.0` unconditional Euler–Maclaurin vertical `L²` mean-square
    bridge and zero-hypothesis explicit zero-density theorem directly on `riemannZeta`. -/
theorem zero_density_mean_square_bridge_master_v0179 :
    (∀ {K : ℕ} {σ' v V : ℝ}, 1 ≤ K → 0 ≤ σ' → σ' < 1 → 1 ≤ V → |v| ≤ V →
      ‖riemannZeta ((σ' : ℂ) + (v : ℂ) * Complex.I) -
          zetaPartialSum K ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        (K : ℝ) ^ (1 - σ') / (1 - σ') +
        (1 / 2 : ℝ) * (K : ℝ) ^ (-σ') +
        V ^ 2 * (K : ℝ) ^ (-σ' - 1)) ∧
    (∀ {X K : ℕ}, 1 ≤ X → 1 ≤ K → ∀ (σ' v : ℝ),
      zetaPartialSum K ((σ' : ℂ) + (v : ℂ) * Complex.I) *
          ZeroDensityMollifierBridge.mobiusMollifier X ((σ' : ℂ) + (v : ℂ) * Complex.I) - 1 =
        ZeroDensityEstimate.dirichletPoly (K * X) (truncConvCoeff X K) σ' v) ∧
    (∀ {X K : ℕ} {σ' a b V : ℝ},
      1 ≤ X → X ≤ K → (1 : ℝ) / 2 ≤ σ' → σ' < 1 → a ≤ b → 1 ≤ V → |a| ≤ V → |b| ≤ V →
      (∫ v in a..b,
        ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) ≤
        mollifiedZetaEMBound X K σ' σ' a b V) ∧
    (∀ {X N K : ℕ} {σ T r : ℝ} (S : Finset ℝ),
      1 ≤ X → X ≤ N → 3 ≤ N → X ≤ K → (N : ℝ) ≤ T →
      (1 : ℝ) / 2 < σ → σ < 1 → 0 < r → r ≤ σ - (1 : ℝ) / 2 → r < 1 - σ →
      (∀ t ∈ S, 0 ≤ t ∧ t ≤ T) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y|) →
      (∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) →
      (S.card : ℝ) ≤
        4800 * T * (X : ℝ) ^ (1 - 2 * σ) * (Real.log T) ^ (6 : ℕ) +
        (12 * Real.log (N : ℝ) + 8 / (r ^ 2 * Real.log (N : ℝ))) *
          mollifiedZetaEMBound X K (σ - r) (σ + r)
            (-(1 / Real.log (N : ℝ)) - r) (T + 1 / Real.log (N : ℝ) + r) (T + 2)) :=
  ⟨fun hK hσ0 hσ1 hV hv => riemannZeta_sub_partialSum_le hK hσ0 hσ1 hV hv,
   fun hX hK σ' v => zetaPartialSum_mul_mobiusMollifier_sub_one_eq hX hK σ' v,
   fun hX hXK hσ_lo hσ_hi hab hV haV hbV =>
     mollifiedZetaRemainder_vertical_L2_le hX hXK hσ_lo hσ_hi hab hV haV hbV,
   fun S hX hXN hN hXK hNT hσ_lo hσ_hi hr hr_lo hr_hi hsub hsep hzero =>
     zero_density_riemannZeta_unconditional_eulerMaclaurin_v0179 S hX hXN hN hXK hNT
       hσ_lo hσ_hi hr hr_lo hr_hi hsub hsep hzero⟩

end ZeroDensityMeanSquareBridge
end CompleteRiemannVerification
end

/-!
================================================================================
SECTION J: CompleteRiemannVerification.ZeroDensityUnconditionalExplicitBridge (`v0.180.0`)
================================================================================
-/

section

open MeasureTheory Set Filter Finset Complex Topology

namespace CompleteRiemannVerification
namespace ZeroDensityUnconditionalExplicitBridge

/-- Canonical collar radius `r(σ) = min((σ - 1/2)/2, (1 - σ)/2)` strictly inside
    `(0, min(σ - 1/2, 1 - σ))` for every `1/2 < σ < 1`. -/
noncomputable def collarRadius (σ : ℝ) : ℝ :=
  min ((σ - (1 : ℝ) / 2) / 2) ((1 - σ) / 2)

theorem collarRadius_pos {σ : ℝ} (hσ_lo : (1 : ℝ) / 2 < σ) (hσ_hi : σ < 1) :
    0 < collarRadius σ :=
  lt_min (by linarith) (by linarith)

theorem collarRadius_le_left {σ : ℝ} (hσ_lo : (1 : ℝ) / 2 < σ) :
    collarRadius σ ≤ σ - (1 : ℝ) / 2 :=
  le_trans (min_le_left _ _) (by linarith)

theorem collarRadius_lt_right {σ : ℝ} (hσ_hi : σ < 1) :
    collarRadius σ < 1 - σ :=
  lt_of_le_of_lt (min_le_right _ _) (by linarith)

theorem collarRadius_lt_half {σ : ℝ} (hσ_lo : (1 : ℝ) / 2 < σ) (hσ_hi : σ < 1) :
    collarRadius σ < (1 : ℝ) / 2 :=
  lt_of_le_of_lt (min_le_right _ _) (by linarith)

/-- Explicit closed-form constant depending solely on `σ ∈ (1/2, 1)` for the
    parameter-free unconditional zero-density theorem on Mathlib's `riemannZeta`. -/
noncomputable def unconditionalZeroDensityConst (σ : ℝ) : ℝ :=
  4800 + (12 + 8 / (collarRadius σ) ^ 2) *
    (320 + 8 * (1 / (1 - (σ + collarRadius σ)) + 17) ^ 2)

/-- Explicit closed-form upper bound on `mollifiedZetaEMBound 1 ⌊T⌋₊ (σ - r) (σ + r)`
    in terms of `(σ, T)` alone. -/
theorem mollifiedZetaEMBound_at_floor_le {σ T : ℝ}
    (hσ_lo : (1 : ℝ) / 2 < σ) (hσ_hi : σ < 1) (hT : (3 : ℝ) ≤ T) :
    ZeroDensityMeanSquareBridge.mollifiedZetaEMBound 1 (Nat.floor T)
      (σ - collarRadius σ) (σ + collarRadius σ)
      (-(1 / Real.log (Nat.floor T : ℝ)) - collarRadius σ)
      (T + 1 / Real.log (Nat.floor T : ℝ) + collarRadius σ) (T + 2) ≤
      (320 + 8 * (1 / (1 - (σ + collarRadius σ)) + 17) ^ 2) *
        T ^ (3 - 2 * (σ - collarRadius σ)) * (Real.log T) ^ (5 : ℕ) := by
  set N : ℕ := Nat.floor T
  set r : ℝ := collarRadius σ
  set σ_lo : ℝ := σ - r
  set σ_hi : ℝ := σ + r
  have hT_nn : (0 : ℝ) ≤ T := by linarith
  have hT_pos : (0 : ℝ) < T := by linarith
  have h3_cast : ((3 : ℕ) : ℝ) ≤ T := by norm_num; linarith
  have hN3 : 3 ≤ N := Nat.le_floor h3_cast
  have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNT : (N : ℝ) ≤ T := Nat.floor_le hT_nn
  have hTN1 : T < (N : ℝ) + 1 := Nat.lt_floor_add_one T
  have hT_le_2N : T ≤ 2 * (N : ℝ) := by linarith
  have hr_pos : 0 < r := collarRadius_pos hσ_lo hσ_hi
  have hr_lo : r ≤ σ - (1 : ℝ) / 2 := collarRadius_le_left hσ_lo
  have hr_hi : r < 1 - σ := collarRadius_lt_right hσ_hi
  have hr_half : r < (1 : ℝ) / 2 := collarRadius_lt_half hσ_lo hσ_hi
  have hσlo_ge : (1 : ℝ) / 2 ≤ σ_lo := by linarith
  have hσhi_lt : σ_hi < 1 := by linarith
  have hσlo_lt : σ_lo < 1 := by linarith
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have h3 : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h3 hN_ge3)
    rwa [Real.log_exp] at hlog
  have hlogN_le_logT : Real.log (N : ℝ) ≤ Real.log T := Real.log_le_log hN_pos hNT
  have hlogT_gt1 : 1 < Real.log T := lt_of_lt_of_le hlogN_gt1 hlogN_le_logT
  have hδ_pos : 0 < 1 / Real.log (N : ℝ) := div_pos one_pos (by linarith)
  have hδ_le1 : 1 / Real.log (N : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hlen :
      (T + 1 / Real.log (N : ℝ) + r) - (-(1 / Real.log (N : ℝ)) - r) ≤ 2 * T := by
    linarith
  have hlogN1 : 1 + Real.log (N : ℝ) ≤ 2 * Real.log T := by linarith
  -- Unfold `mollifiedZetaEMBound` at `X = 1, K = N`
  unfold ZeroDensityMeanSquareBridge.mollifiedZetaEMBound
  simp only [mul_one, Nat.cast_one, Real.log_one, add_zero, Real.one_rpow, one_mul]
  -- Bound Term 1 by `320 * T * (log T)^5 ≤ 320 * T^(3 - 2*σ_lo) * (log T)^5`
  have hT_le_Tpow : T ≤ T ^ (3 - 2 * σ_lo) := by
    calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
      _ ≤ T ^ (3 - 2 * σ_lo) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hterm1 :
      2 * ((T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r)) +
            4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
          (1 + Real.log (N : ℝ)) ^ 4 ≤
        320 * T ^ (3 - 2 * σ_lo) * (Real.log T) ^ (5 : ℕ) := by
    have hfac1 :
        (T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r)) +
            4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ≤
          10 * T * Real.log T := by
      have hNlog : (N : ℝ) * (1 + Real.log (N : ℝ)) ≤ T * (2 * Real.log T) :=
        mul_le_mul hNT hlogN1 (by linarith) hT_nn
      nlinarith
    have hfac2 : (1 + Real.log (N : ℝ)) ^ 4 ≤ 16 * (Real.log T) ^ 4 := by
      have hpow : (1 + Real.log (N : ℝ)) ^ 4 ≤ (2 * Real.log T) ^ 4 :=
        pow_le_pow_left₀ (by linarith) hlogN1 4
      linarith [show (2 * Real.log T) ^ 4 = 16 * (Real.log T) ^ 4 by ring]
    have hmul :
        2 * ((T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r)) +
              4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            (1 + Real.log (N : ℝ)) ^ 4 ≤
          2 * (10 * T * Real.log T) * (16 * (Real.log T) ^ 4) :=
      mul_le_mul (by linarith) hfac2 (pow_nonneg (by linarith) 4) (by positivity)
    have h320 : 2 * (10 * T * Real.log T) * (16 * (Real.log T) ^ 4) =
        320 * T * (Real.log T) ^ (5 : ℕ) := by ring
    have hpow_step : 320 * T * (Real.log T) ^ (5 : ℕ) ≤
        320 * T ^ (3 - 2 * σ_lo) * (Real.log T) ^ (5 : ℕ) := by
      have h1 := mul_le_mul_of_nonneg_left hT_le_Tpow (by norm_num : (0 : ℝ) ≤ 320)
      exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) 5)
    linarith
  -- Bound Term 2 by `8 * (1/(1 - σ_hi) + 17)^2 * T^(3 - 2*σ_lo) * (log T)^5`
  have hB1 : (N : ℝ) ^ (1 - σ_lo) ≤ T ^ (1 - σ_lo) :=
    Real.rpow_le_rpow hN_pos.le hNT (by linarith)
  have hB2 : (1 / 2 : ℝ) * (N : ℝ) ^ (-σ_lo) ≤ T ^ (1 - σ_lo) := by
    have h1 : (N : ℝ) ^ (-σ_lo) ≤ 1 := by
      calc (N : ℝ) ^ (-σ_lo) ≤ (N : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = 1 := Real.rpow_zero _
    have h2 : (1 : ℝ) ≤ T ^ (1 - σ_lo) := by
      calc (1 : ℝ) = T ^ (0 : ℝ) := (Real.rpow_zero T).symm
        _ ≤ T ^ (1 - σ_lo) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith
  have hB3 : (T + 2) ^ 2 * (N : ℝ) ^ (-σ_lo - 1) ≤ 16 * T ^ (1 - σ_lo) := by
    have hT2_sq : (T + 2) ^ 2 ≤ 4 * T ^ 2 := by nlinarith
    have hhalf_pos : (0 : ℝ) < T / 2 := by linarith
    have hN_inv : (N : ℝ) ^ (-σ_lo - 1) ≤ (T / 2) ^ (-σ_lo - 1) :=
      Real.rpow_le_rpow_of_nonpos hhalf_pos (by linarith) (by linarith)
    have hdiv_rpow : (T / 2) ^ (-σ_lo - 1) = (2 : ℝ) ^ (σ_lo + 1) * T ^ (-σ_lo - 1) := by
      rw [Real.div_rpow hT_nn (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [show -(-σ_lo - 1) = σ_lo + 1 by ring, mul_comm]
    have h2pow : (2 : ℝ) ^ (σ_lo + 1) ≤ 4 := by
      have hle : (2 : ℝ) ^ (σ_lo + 1) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      linarith
    have hN_bd : (N : ℝ) ^ (-σ_lo - 1) ≤ 4 * T ^ (-σ_lo - 1) := by
      calc (N : ℝ) ^ (-σ_lo - 1) ≤ (2 : ℝ) ^ (σ_lo + 1) * T ^ (-σ_lo - 1) := by
            rw [← hdiv_rpow]; exact hN_inv
        _ ≤ 4 * T ^ (-σ_lo - 1) :=
            mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hT_nn _)
    have hT_combine : T ^ 2 * T ^ (-σ_lo - 1) = T ^ (1 - σ_lo) := by
      rw [← Real.rpow_natCast T 2, ← Real.rpow_add hT_pos]
      congr 1; norm_num; ring
    calc (T + 2) ^ 2 * (N : ℝ) ^ (-σ_lo - 1)
        ≤ (4 * T ^ 2) * (4 * T ^ (-σ_lo - 1)) :=
          mul_le_mul hT2_sq hN_bd (Real.rpow_nonneg hN_pos.le _) (by positivity)
      _ = 16 * (T ^ 2 * T ^ (-σ_lo - 1)) := by ring
      _ = 16 * T ^ (1 - σ_lo) := by rw [hT_combine]
  have hB_total :
      (N : ℝ) ^ (1 - σ_lo) / (1 - σ_hi) + (1 / 2 : ℝ) * (N : ℝ) ^ (-σ_lo) +
        (T + 2) ^ 2 * (N : ℝ) ^ (-σ_lo - 1) ≤
      (1 / (1 - σ_hi) + 17) * T ^ (1 - σ_lo) := by
    have h1 : (N : ℝ) ^ (1 - σ_lo) / (1 - σ_hi) ≤ T ^ (1 - σ_lo) / (1 - σ_hi) :=
      div_le_div_of_nonneg_right hB1 (by linarith)
    have h2 : T ^ (1 - σ_lo) / (1 - σ_hi) + T ^ (1 - σ_lo) + 16 * T ^ (1 - σ_lo) =
        (1 / (1 - σ_hi) + 17) * T ^ (1 - σ_lo) := by ring
    linarith
  have hB_nn :
      0 ≤ (N : ℝ) ^ (1 - σ_lo) / (1 - σ_hi) + (1 / 2 : ℝ) * (N : ℝ) ^ (-σ_lo) +
        (T + 2) ^ 2 * (N : ℝ) ^ (-σ_lo - 1) := by
    have h1 : 0 ≤ (N : ℝ) ^ (1 - σ_lo) / (1 - σ_hi) :=
      div_nonneg (Real.rpow_nonneg hN_pos.le _) (by linarith)
    have h2 : 0 ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-σ_lo) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg hN_pos.le _)
    have h3 : 0 ≤ (T + 2) ^ 2 * (N : ℝ) ^ (-σ_lo - 1) :=
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hN_pos.le _)
    linarith
  have hB_sq :
      ((N : ℝ) ^ (1 - σ_lo) / (1 - σ_hi) + (1 / 2 : ℝ) * (N : ℝ) ^ (-σ_lo) +
        (T + 2) ^ 2 * (N : ℝ) ^ (-σ_lo - 1)) ^ 2 ≤
      (1 / (1 - σ_hi) + 17) ^ 2 * T ^ (2 - 2 * σ_lo) := by
    have hsq := pow_le_pow_left₀ hB_nn hB_total 2
    rw [mul_pow] at hsq
    have hrpow_sq : (T ^ (1 - σ_lo)) ^ 2 = T ^ (2 - 2 * σ_lo) := by
      rw [← Real.rpow_natCast (T ^ (1 - σ_lo)) 2, ← Real.rpow_mul hT_nn]
      congr 1; norm_num; ring
    rwa [hrpow_sq] at hsq
  have hlen4 :
      (T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r)) + 4 ≤ 4 * T := by
    linarith
  have hT_pow_mul : T ^ (2 - 2 * σ_lo) * T = T ^ (3 - 2 * σ_lo) := by
    rw [← Real.rpow_add_one (ne_of_gt hT_pos)]
    congr 1; ring
  have hlog5_ge1 : (1 : ℝ) ≤ (Real.log T) ^ (5 : ℕ) := one_le_pow₀ (by linarith)
  have hterm2 :
      2 * ((N : ℝ) ^ (1 - σ_lo) / (1 - σ_hi) + (1 / 2 : ℝ) * (N : ℝ) ^ (-σ_lo) +
            (T + 2) ^ 2 * (N : ℝ) ^ (-σ_lo - 1)) ^ 2 *
          ((T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r)) + 4) ≤
        8 * (1 / (1 - σ_hi) + 17) ^ 2 * T ^ (3 - 2 * σ_lo) * (Real.log T) ^ (5 : ℕ) := by
    have hstep1 :
        2 * ((N : ℝ) ^ (1 - σ_lo) / (1 - σ_hi) + (1 / 2 : ℝ) * (N : ℝ) ^ (-σ_lo) +
              (T + 2) ^ 2 * (N : ℝ) ^ (-σ_lo - 1)) ^ 2 *
            ((T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r)) + 4) ≤
          2 * ((1 / (1 - σ_hi) + 17) ^ 2 * T ^ (2 - 2 * σ_lo)) * (4 * T) :=
      mul_le_mul (by linarith) hlen4 (by linarith) (by positivity)
    have hstep2 :
        2 * ((1 / (1 - σ_hi) + 17) ^ 2 * T ^ (2 - 2 * σ_lo)) * (4 * T) =
          8 * (1 / (1 - σ_hi) + 17) ^ 2 * T ^ (3 - 2 * σ_lo) := by
      calc 2 * ((1 / (1 - σ_hi) + 17) ^ 2 * T ^ (2 - 2 * σ_lo)) * (4 * T)
          = 8 * (1 / (1 - σ_hi) + 17) ^ 2 * (T ^ (2 - 2 * σ_lo) * T) := by ring
        _ = 8 * (1 / (1 - σ_hi) + 17) ^ 2 * T ^ (3 - 2 * σ_lo) := by rw [hT_pow_mul]
    have hstep3 :
        8 * (1 / (1 - σ_hi) + 17) ^ 2 * T ^ (3 - 2 * σ_lo) ≤
          8 * (1 / (1 - σ_hi) + 17) ^ 2 * T ^ (3 - 2 * σ_lo) * (Real.log T) ^ (5 : ℕ) := by
      have hc_nn : 0 ≤ 8 * (1 / (1 - σ_hi) + 17) ^ 2 * T ^ (3 - 2 * σ_lo) := by positivity
      calc 8 * (1 / (1 - σ_hi) + 17) ^ 2 * T ^ (3 - 2 * σ_lo)
          = 8 * (1 / (1 - σ_hi) + 17) ^ 2 * T ^ (3 - 2 * σ_lo) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog5_ge1 hc_nn
    linarith
  have hsum_eq :
      320 * T ^ (3 - 2 * σ_lo) * (Real.log T) ^ (5 : ℕ) +
      8 * (1 / (1 - σ_hi) + 17) ^ 2 * T ^ (3 - 2 * σ_lo) * (Real.log T) ^ (5 : ℕ) =
      (320 + 8 * (1 / (1 - σ_hi) + 17) ^ 2) * T ^ (3 - 2 * σ_lo) * (Real.log T) ^ (5 : ℕ) := by
    ring
  linarith

/-- **100% PARAMETER-FREE, ZERO-HYPOTHESIS Explicit Power-Law Zero-Density Bound
    Directly on Mathlib's `riemannZeta` (`v0.180.0`)**:
    Eliminates all four auxiliary parameters `(X, N, K, r)` from `v0.179.0`. -/
theorem zero_density_riemannZeta_parameter_free_v0180 {σ T : ℝ} (S : Finset ℝ)
    (hσ_lo : (1 : ℝ) / 2 < σ) (hσ_hi : σ < 1) (hT : (3 : ℝ) ≤ T)
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 4 / Real.log T ≤ |x - y|)
    (hzero : ∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) :
    (S.card : ℝ) ≤
      unconditionalZeroDensityConst σ *
        T ^ (3 - 2 * (σ - collarRadius σ)) * (Real.log T) ^ (6 : ℕ) := by
  set N : ℕ := Nat.floor T
  set r : ℝ := collarRadius σ
  have hT_nn : (0 : ℝ) ≤ T := by linarith
  have h3_cast : ((3 : ℕ) : ℝ) ≤ T := by norm_num; linarith
  have hN3 : 3 ≤ N := Nat.le_floor h3_cast
  have hN1 : 1 ≤ N := by omega
  have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hNT : (N : ℝ) ≤ T := Nat.floor_le hT_nn
  have hTN1 : T < (N : ℝ) + 1 := Nat.lt_floor_add_one T
  have hT_le_Nsq : T ≤ (N : ℝ) ^ 2 := by nlinarith
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have h3 : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h3 hN_ge3)
    rwa [Real.log_exp] at hlog
  have hlogN_le_logT : Real.log (N : ℝ) ≤ Real.log T := Real.log_le_log (by linarith) hNT
  have hlogT_gt1 : 1 < Real.log T := lt_of_lt_of_le hlogN_gt1 hlogN_le_logT
  have hlogT_le_2logN : Real.log T ≤ 2 * Real.log (N : ℝ) := by
    have h1 : Real.log T ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log (by linarith) hT_le_Nsq
    rw [Real.log_pow] at h1
    simpa using h1
  have hsep_N : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y| := by
    intro x hx y hy hxy
    have hle : 2 / Real.log (N : ℝ) ≤ 4 / Real.log T := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    exact le_trans hle (hsep x hx y hy hxy)
  have hr_pos : 0 < r := collarRadius_pos hσ_lo hσ_hi
  have hr_lo : r ≤ σ - (1 : ℝ) / 2 := collarRadius_le_left hσ_lo
  have hr_hi : r < 1 - σ := collarRadius_lt_right hσ_hi
  have hbase := ZeroDensityMeanSquareBridge.zero_density_riemannZeta_unconditional_eulerMaclaurin_v0179
    S (le_refl 1) hN1 hN3 hN1 hNT hσ_lo hσ_hi hr_pos hr_lo hr_hi hsub hsep_N hzero
  rw [Nat.cast_one, Real.one_rpow, mul_one] at hbase
  have hT_le_Tpow : T ≤ T ^ (3 - 2 * (σ - r)) := by
    calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
      _ ≤ T ^ (3 - 2 * (σ - r)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hclass1 :
      4800 * T * (Real.log T) ^ (6 : ℕ) ≤
        4800 * T ^ (3 - 2 * (σ - r)) * (Real.log T) ^ (6 : ℕ) := by
    have h1 := mul_le_mul_of_nonneg_left hT_le_Tpow (by norm_num : (0 : ℝ) ≤ 4800)
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) 6)
  have hpref :
      12 * Real.log (N : ℝ) + 8 / (r ^ 2 * Real.log (N : ℝ)) ≤
        (12 + 8 / r ^ 2) * Real.log T := by
    have h1 : 8 / (r ^ 2 * Real.log (N : ℝ)) ≤ 8 / r ^ 2 := by
      have hden : r ^ 2 ≤ r ^ 2 * Real.log (N : ℝ) := by
        calc r ^ 2 = r ^ 2 * 1 := (mul_one _).symm
          _ ≤ r ^ 2 * Real.log (N : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    have h2 : 8 / r ^ 2 ≤ (8 / r ^ 2) * Real.log T := by
      calc 8 / r ^ 2 = (8 / r ^ 2) * 1 := (mul_one _).symm
        _ ≤ (8 / r ^ 2) * Real.log T := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hEM := mollifiedZetaEMBound_at_floor_le hσ_lo hσ_hi hT
  have hEM_nn :
      0 ≤ ZeroDensityMeanSquareBridge.mollifiedZetaEMBound 1 N (σ - r) (σ + r)
            (-(1 / Real.log (N : ℝ)) - r) (T + 1 / Real.log (N : ℝ) + r) (T + 2) := by
    unfold ZeroDensityMeanSquareBridge.mollifiedZetaEMBound
    simp only [mul_one, Nat.cast_one, Real.log_one, add_zero, Real.one_rpow, one_mul]
    have hlen_nn : 0 ≤ T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r) := by
      have : 0 < 1 / Real.log (N : ℝ) := by positivity
      linarith
    have h1 : 0 ≤ 2 * (T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r) +
        4 * (N : ℝ) * (1 + Real.log (N : ℝ))) * (1 + Real.log (N : ℝ)) ^ 4 := by
      have ha : 0 ≤ T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r) +
          4 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by nlinarith
      exact mul_nonneg (by linarith) (pow_nonneg (by linarith) 4)
    have h2 : 0 ≤ 2 * ((N : ℝ) ^ (1 - (σ - r)) / (1 - (σ + r)) +
        1 / 2 * (N : ℝ) ^ (-(σ - r)) + (T + 2) ^ 2 * (N : ℝ) ^ (-(σ - r) - 1)) ^ 2 *
        (T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r) + 4) := by
      exact mul_nonneg (by positivity) (by linarith)
    linarith
  have hclass2 :
      (12 * Real.log (N : ℝ) + 8 / (r ^ 2 * Real.log (N : ℝ))) *
          ZeroDensityMeanSquareBridge.mollifiedZetaEMBound 1 N (σ - r) (σ + r)
            (-(1 / Real.log (N : ℝ)) - r) (T + 1 / Real.log (N : ℝ) + r) (T + 2) ≤
        (12 + 8 / r ^ 2) * (320 + 8 * (1 / (1 - (σ + r)) + 17) ^ 2) *
          T ^ (3 - 2 * (σ - r)) * (Real.log T) ^ (6 : ℕ) := by
    have hmul := mul_le_mul hpref hEM hEM_nn (by positivity)
    have hring :
        (12 + 8 / r ^ 2) * Real.log T *
          ((320 + 8 * (1 / (1 - (σ + r)) + 17) ^ 2) *
            T ^ (3 - 2 * (σ - r)) * (Real.log T) ^ (5 : ℕ)) =
        (12 + 8 / r ^ 2) * (320 + 8 * (1 / (1 - (σ + r)) + 17) ^ 2) *
          T ^ (3 - 2 * (σ - r)) * (Real.log T) ^ (6 : ℕ) := by ring
    linarith
  unfold unconditionalZeroDensityConst
  have hfinal_ring :
      (4800 + (12 + 8 / r ^ 2) * (320 + 8 * (1 / (1 - (σ + r)) + 17) ^ 2)) *
        T ^ (3 - 2 * (σ - r)) * (Real.log T) ^ (6 : ℕ) =
      4800 * T ^ (3 - 2 * (σ - r)) * (Real.log T) ^ (6 : ℕ) +
      (12 + 8 / r ^ 2) * (320 + 8 * (1 / (1 - (σ + r)) + 17) ^ 2) *
        T ^ (3 - 2 * (σ - r)) * (Real.log T) ^ (6 : ℕ) := by ring
  linarith

/-- **Master Theorem (`zero_density_unconditional_explicit_master_v0180`)**:
    Packages the complete `v0.180.0` parameter-free, zero-hypothesis explicit power-law
    zero-density theorem directly on Mathlib's `riemannZeta`. -/
theorem zero_density_unconditional_explicit_master_v0180 :
    (∀ {σ : ℝ}, (1 : ℝ) / 2 < σ → σ < 1 →
      0 < collarRadius σ ∧ collarRadius σ ≤ σ - (1 : ℝ) / 2 ∧ collarRadius σ < 1 - σ) ∧
    (∀ {σ T : ℝ}, (1 : ℝ) / 2 < σ → σ < 1 → (3 : ℝ) ≤ T →
      ZeroDensityMeanSquareBridge.mollifiedZetaEMBound 1 (Nat.floor T)
        (σ - collarRadius σ) (σ + collarRadius σ)
        (-(1 / Real.log (Nat.floor T : ℝ)) - collarRadius σ)
        (T + 1 / Real.log (Nat.floor T : ℝ) + collarRadius σ) (T + 2) ≤
        (320 + 8 * (1 / (1 - (σ + collarRadius σ)) + 17) ^ 2) *
          T ^ (3 - 2 * (σ - collarRadius σ)) * (Real.log T) ^ (5 : ℕ)) ∧
    (∀ {σ T : ℝ} (S : Finset ℝ),
      (1 : ℝ) / 2 < σ → σ < 1 → (3 : ℝ) ≤ T →
      (∀ t ∈ S, 0 ≤ t ∧ t ≤ T) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 4 / Real.log T ≤ |x - y|) →
      (∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) →
      (S.card : ℝ) ≤
        unconditionalZeroDensityConst σ *
          T ^ (3 - 2 * (σ - collarRadius σ)) * (Real.log T) ^ (6 : ℕ)) :=
  ⟨fun hlo hhi => ⟨collarRadius_pos hlo hhi, collarRadius_le_left hlo, collarRadius_lt_right hhi⟩,
   fun hlo hhi hT => mollifiedZetaEMBound_at_floor_le hlo hhi hT,
   fun S hlo hhi hT hsub hsep hzero =>
     zero_density_riemannZeta_parameter_free_v0180 S hlo hhi hT hsub hsep hzero⟩

end ZeroDensityUnconditionalExplicitBridge
end CompleteRiemannVerification
end

/-! ### Axiom Verification Checks (`v0.180.0`) -/
#print axioms CompleteRiemannVerification.ZeroDensityUnconditionalExplicitBridge.collarRadius_pos
#print axioms CompleteRiemannVerification.ZeroDensityUnconditionalExplicitBridge.mollifiedZetaEMBound_at_floor_le
#print axioms CompleteRiemannVerification.ZeroDensityUnconditionalExplicitBridge.zero_density_riemannZeta_parameter_free_v0180
#print axioms CompleteRiemannVerification.ZeroDensityUnconditionalExplicitBridge.zero_density_unconditional_explicit_master_v0180
/-!
================================================================================
SECTION K: CompleteRiemannVerification.ZeroDensitySharpExponentBridge (`v0.181.0`)
================================================================================
Dynamic collar-radius optimization `r(σ, T) = min(collarRadius σ, 1 / log T)` and
even/odd vertical slot-packing bridge directly on Mathlib's `riemannZeta`:
  1. Eliminates the `+2 r(σ)` exponent penalty from `v0.180.0`, sharpening the
     parameter-free bound from `T^(3 - 2(σ - r(σ))) (log T)^6` to
     `T^(3 - 2σ) (log T)^6` with zero extra logarithmic loss.
  2. Upgrades the `(4 / log T)`-separated theorem to arbitrary unseparated finite
     zero sets `Z ⊆ [0, T]` with local `(4 / log T)`-slot cluster bound `≤ M`
     via an exact even/odd parity bucket decomposition.
Axiom discipline: Zero `sorry`, zero `admit`, zero custom axioms.
-/

section

open MeasureTheory Set Filter Finset Complex Topology

namespace CompleteRiemannVerification
namespace ZeroDensitySharpExponentBridge

/-- Dynamic collar radius `r(σ, T) = min(collarRadius σ, 1 / log T)`.
    For `1/2 < σ < 1` and `3 ≤ T`, this keeps `[σ - r, σ + r] ⊂ [1/2, 1)` while
    forcing `T^(2r) = exp(2 r log T) ≤ e² < 8`. -/
noncomputable def sharpCollarRadius (σ T : ℝ) : ℝ :=
  min (ZeroDensityUnconditionalExplicitBridge.collarRadius σ) (1 / Real.log T)

private lemma log_gt_one_of_three_le {T : ℝ} (hT : (3 : ℝ) ≤ T) : 1 < Real.log T := by
  have h3 : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h3 hT)
  rwa [Real.log_exp] at hlog

theorem sharpCollarRadius_pos {σ T : ℝ}
    (hσ_lo : (1 : ℝ) / 2 < σ) (hσ_hi : σ < 1) (hT : (3 : ℝ) ≤ T) :
    0 < sharpCollarRadius σ T := by
  have hlogT : 1 < Real.log T := log_gt_one_of_three_le hT
  exact lt_min (ZeroDensityUnconditionalExplicitBridge.collarRadius_pos hσ_lo hσ_hi)
    (div_pos one_pos (by linarith))

theorem sharpCollarRadius_le_collar (σ T : ℝ) :
    sharpCollarRadius σ T ≤ ZeroDensityUnconditionalExplicitBridge.collarRadius σ :=
  min_le_left _ _

theorem sharpCollarRadius_le_inv_log (σ T : ℝ) :
    sharpCollarRadius σ T ≤ 1 / Real.log T :=
  min_le_right _ _

theorem sharpCollarRadius_le_left {σ T : ℝ} (hσ_lo : (1 : ℝ) / 2 < σ) :
    sharpCollarRadius σ T ≤ σ - (1 : ℝ) / 2 :=
  le_trans (sharpCollarRadius_le_collar σ T)
    (ZeroDensityUnconditionalExplicitBridge.collarRadius_le_left hσ_lo)

theorem sharpCollarRadius_lt_right {σ T : ℝ} (hσ_hi : σ < 1) :
    sharpCollarRadius σ T < 1 - σ :=
  lt_of_le_of_lt (sharpCollarRadius_le_collar σ T)
    (ZeroDensityUnconditionalExplicitBridge.collarRadius_lt_right hσ_hi)

theorem sharpCollarRadius_lt_half {σ T : ℝ}
    (hσ_lo : (1 : ℝ) / 2 < σ) (hσ_hi : σ < 1) :
    sharpCollarRadius σ T < (1 : ℝ) / 2 :=
  lt_of_le_of_lt (sharpCollarRadius_le_collar σ T)
    (ZeroDensityUnconditionalExplicitBridge.collarRadius_lt_half hσ_lo hσ_hi)

/-- Core exponential absorption lemma: `T ^ (2 * sharpCollarRadius σ T) ≤ 8` for `T ≥ 3`. -/
theorem rpow_two_sharpCollarRadius_le_eight {σ T : ℝ} (hT : (3 : ℝ) ≤ T) :
    T ^ (2 * sharpCollarRadius σ T) ≤ 8 := by
  have hT_pos : (0 : ℝ) < T := by linarith
  have hlogT : 1 < Real.log T := log_gt_one_of_three_le hT
  have hlogT_pos : 0 < Real.log T := by linarith
  have hr_le : sharpCollarRadius σ T ≤ 1 / Real.log T := sharpCollarRadius_le_inv_log σ T
  have hmul : Real.log T * (2 * sharpCollarRadius σ T) ≤ 2 := by
    calc Real.log T * (2 * sharpCollarRadius σ T)
        ≤ Real.log T * (2 * (1 / Real.log T)) :=
          mul_le_mul_of_nonneg_left (by linarith) hlogT_pos.le
      _ = 2 := by field_simp
  rw [Real.rpow_def_of_pos hT_pos]
  have hexp_le : Real.exp (Real.log T * (2 * sharpCollarRadius σ T)) ≤ Real.exp 2 :=
    Real.exp_le_exp.mpr hmul
  have hexp2_lt : Real.exp 2 < 8 := by
    have h1 : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have h2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  linarith

/-- Explicit closed-form constant depending solely on `σ ∈ (1/2, 1)` for the
    sharp-exponent `v0.181.0` zero-density theorem on Mathlib's `riemannZeta`. -/
noncomputable def sharpZeroDensityConst (σ : ℝ) : ℝ :=
  4800 + 8 * (28 + 8 / (ZeroDensityUnconditionalExplicitBridge.collarRadius σ) ^ 2) *
    (320 + 8 * (1 / (1 - (σ + ZeroDensityUnconditionalExplicitBridge.collarRadius σ)) + 17) ^ 2)

/-- Explicit closed-form upper bound on `mollifiedZetaEMBound 1 ⌊T⌋₊` at the dynamic
    collar radius `sharpCollarRadius σ T`, eliminating the `+2 r(σ)` exponent penalty. -/
theorem mollifiedZetaEMBound_at_sharpCollar_le {σ T : ℝ}
    (hσ_lo : (1 : ℝ) / 2 < σ) (hσ_hi : σ < 1) (hT : (3 : ℝ) ≤ T) :
    ZeroDensityMeanSquareBridge.mollifiedZetaEMBound 1 (Nat.floor T)
      (σ - sharpCollarRadius σ T) (σ + sharpCollarRadius σ T)
      (-(1 / Real.log (Nat.floor T : ℝ)) - sharpCollarRadius σ T)
      (T + 1 / Real.log (Nat.floor T : ℝ) + sharpCollarRadius σ T) (T + 2) ≤
      8 * (320 + 8 * (1 / (1 - (σ + ZeroDensityUnconditionalExplicitBridge.collarRadius σ)) + 17) ^ 2) *
        T ^ (3 - 2 * σ) * (Real.log T) ^ (5 : ℕ) := by
  set N : ℕ := Nat.floor T
  set r : ℝ := sharpCollarRadius σ T
  set r0 : ℝ := ZeroDensityUnconditionalExplicitBridge.collarRadius σ
  set σ_lo : ℝ := σ - r
  set σ_hi : ℝ := σ + r
  have hT_nn : (0 : ℝ) ≤ T := by linarith
  have hT_pos : (0 : ℝ) < T := by linarith
  have h3_cast : ((3 : ℕ) : ℝ) ≤ T := by norm_num; linarith
  have hN3 : 3 ≤ N := Nat.le_floor h3_cast
  have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNT : (N : ℝ) ≤ T := Nat.floor_le hT_nn
  have hTN1 : T < (N : ℝ) + 1 := Nat.lt_floor_add_one T
  have hT_le_2N : T ≤ 2 * (N : ℝ) := by linarith
  have hr_pos : 0 < r := sharpCollarRadius_pos hσ_lo hσ_hi hT
  have hr_le_r0 : r ≤ r0 := sharpCollarRadius_le_collar σ T
  have hr_lo : r ≤ σ - (1 : ℝ) / 2 := sharpCollarRadius_le_left hσ_lo
  have hr_hi : r < 1 - σ := sharpCollarRadius_lt_right hσ_hi
  have hr_half : r < (1 : ℝ) / 2 := sharpCollarRadius_lt_half hσ_lo hσ_hi
  have hr0_hi : r0 < 1 - σ := ZeroDensityUnconditionalExplicitBridge.collarRadius_lt_right hσ_hi
  have hσlo_ge : (1 : ℝ) / 2 ≤ σ_lo := by linarith
  have hσhi_lt : σ_hi < 1 := by linarith
  have hσlo_lt : σ_lo < 1 := by linarith
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := log_gt_one_of_three_le hN_ge3
  have hlogN_le_logT : Real.log (N : ℝ) ≤ Real.log T := Real.log_le_log hN_pos hNT
  have hlogT_gt1 : 1 < Real.log T := lt_of_lt_of_le hlogN_gt1 hlogN_le_logT
  have hδ_pos : 0 < 1 / Real.log (N : ℝ) := div_pos one_pos (by linarith)
  have hδ_le1 : 1 / Real.log (N : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hlen :
      (T + 1 / Real.log (N : ℝ) + r) - (-(1 / Real.log (N : ℝ)) - r) ≤ 2 * T := by
    linarith
  have hlogN1 : 1 + Real.log (N : ℝ) ≤ 2 * Real.log T := by linarith
  unfold ZeroDensityMeanSquareBridge.mollifiedZetaEMBound
  simp only [mul_one, Nat.cast_one, Real.log_one, add_zero, Real.one_rpow, one_mul]
  have hT_le_Tpow : T ≤ T ^ (3 - 2 * σ_lo) := by
    calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
      _ ≤ T ^ (3 - 2 * σ_lo) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hterm1 :
      2 * ((T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r)) +
            4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
          (1 + Real.log (N : ℝ)) ^ 4 ≤
        320 * T ^ (3 - 2 * σ_lo) * (Real.log T) ^ (5 : ℕ) := by
    have hfac1 :
        (T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r)) +
            4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ≤
          10 * T * Real.log T := by
      have hNlog : (N : ℝ) * (1 + Real.log (N : ℝ)) ≤ T * (2 * Real.log T) :=
        mul_le_mul hNT hlogN1 (by linarith) hT_nn
      nlinarith
    have hfac2 : (1 + Real.log (N : ℝ)) ^ 4 ≤ 16 * (Real.log T) ^ 4 := by
      have hpow : (1 + Real.log (N : ℝ)) ^ 4 ≤ (2 * Real.log T) ^ 4 :=
        pow_le_pow_left₀ (by linarith) hlogN1 4
      linarith [show (2 * Real.log T) ^ 4 = 16 * (Real.log T) ^ 4 by ring]
    have hmul :
        2 * ((T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r)) +
              4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
            (1 + Real.log (N : ℝ)) ^ 4 ≤
          2 * (10 * T * Real.log T) * (16 * (Real.log T) ^ 4) :=
      mul_le_mul (by linarith) hfac2 (pow_nonneg (by linarith) 4) (by positivity)
    have h320 : 2 * (10 * T * Real.log T) * (16 * (Real.log T) ^ 4) =
        320 * T * (Real.log T) ^ (5 : ℕ) := by ring
    have hpow_step : 320 * T * (Real.log T) ^ (5 : ℕ) ≤
        320 * T ^ (3 - 2 * σ_lo) * (Real.log T) ^ (5 : ℕ) := by
      have h1 := mul_le_mul_of_nonneg_left hT_le_Tpow (by norm_num : (0 : ℝ) ≤ 320)
      exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) 5)
    linarith
  have hB1 : (N : ℝ) ^ (1 - σ_lo) ≤ T ^ (1 - σ_lo) :=
    Real.rpow_le_rpow hN_pos.le hNT (by linarith)
  have hB2 : (1 / 2 : ℝ) * (N : ℝ) ^ (-σ_lo) ≤ T ^ (1 - σ_lo) := by
    have h1 : (N : ℝ) ^ (-σ_lo) ≤ 1 := by
      calc (N : ℝ) ^ (-σ_lo) ≤ (N : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = 1 := Real.rpow_zero _
    have h2 : (1 : ℝ) ≤ T ^ (1 - σ_lo) := by
      calc (1 : ℝ) = T ^ (0 : ℝ) := (Real.rpow_zero T).symm
        _ ≤ T ^ (1 - σ_lo) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith
  have hB3 : (T + 2) ^ 2 * (N : ℝ) ^ (-σ_lo - 1) ≤ 16 * T ^ (1 - σ_lo) := by
    have hT2_sq : (T + 2) ^ 2 ≤ 4 * T ^ 2 := by nlinarith
    have hhalf_pos : (0 : ℝ) < T / 2 := by linarith
    have hN_inv : (N : ℝ) ^ (-σ_lo - 1) ≤ (T / 2) ^ (-σ_lo - 1) :=
      Real.rpow_le_rpow_of_nonpos hhalf_pos (by linarith) (by linarith)
    have hdiv_rpow : (T / 2) ^ (-σ_lo - 1) = (2 : ℝ) ^ (σ_lo + 1) * T ^ (-σ_lo - 1) := by
      rw [Real.div_rpow hT_nn (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [show -(-σ_lo - 1) = σ_lo + 1 by ring, mul_comm]
    have h2pow : (2 : ℝ) ^ (σ_lo + 1) ≤ 4 := by
      have hle : (2 : ℝ) ^ (σ_lo + 1) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      linarith
    have hN_bd : (N : ℝ) ^ (-σ_lo - 1) ≤ 4 * T ^ (-σ_lo - 1) := by
      calc (N : ℝ) ^ (-σ_lo - 1) ≤ (2 : ℝ) ^ (σ_lo + 1) * T ^ (-σ_lo - 1) := by
            rw [← hdiv_rpow]; exact hN_inv
        _ ≤ 4 * T ^ (-σ_lo - 1) :=
            mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hT_nn _)
    have hT_combine : T ^ 2 * T ^ (-σ_lo - 1) = T ^ (1 - σ_lo) := by
      rw [← Real.rpow_natCast T 2, ← Real.rpow_add hT_pos]
      congr 1; norm_num; ring
    calc (T + 2) ^ 2 * (N : ℝ) ^ (-σ_lo - 1)
        ≤ (4 * T ^ 2) * (4 * T ^ (-σ_lo - 1)) :=
          mul_le_mul hT2_sq hN_bd (Real.rpow_nonneg hN_pos.le _) (by positivity)
      _ = 16 * (T ^ 2 * T ^ (-σ_lo - 1)) := by ring
      _ = 16 * T ^ (1 - σ_lo) := by rw [hT_combine]
  have hB_total :
      (N : ℝ) ^ (1 - σ_lo) / (1 - σ_hi) + (1 / 2 : ℝ) * (N : ℝ) ^ (-σ_lo) +
        (T + 2) ^ 2 * (N : ℝ) ^ (-σ_lo - 1) ≤
      (1 / (1 - σ_hi) + 17) * T ^ (1 - σ_lo) := by
    have h1 : (N : ℝ) ^ (1 - σ_lo) / (1 - σ_hi) ≤ T ^ (1 - σ_lo) / (1 - σ_hi) :=
      div_le_div_of_nonneg_right hB1 (by linarith)
    have h2 : T ^ (1 - σ_lo) / (1 - σ_hi) + T ^ (1 - σ_lo) + 16 * T ^ (1 - σ_lo) =
        (1 / (1 - σ_hi) + 17) * T ^ (1 - σ_lo) := by ring
    linarith
  have hB_nn :
      0 ≤ (N : ℝ) ^ (1 - σ_lo) / (1 - σ_hi) + (1 / 2 : ℝ) * (N : ℝ) ^ (-σ_lo) +
        (T + 2) ^ 2 * (N : ℝ) ^ (-σ_lo - 1) := by
    have h1 : 0 ≤ (N : ℝ) ^ (1 - σ_lo) / (1 - σ_hi) :=
      div_nonneg (Real.rpow_nonneg hN_pos.le _) (by linarith)
    have h2 : 0 ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-σ_lo) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg hN_pos.le _)
    have h3 : 0 ≤ (T + 2) ^ 2 * (N : ℝ) ^ (-σ_lo - 1) :=
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hN_pos.le _)
    linarith
  have hB_sq :
      ((N : ℝ) ^ (1 - σ_lo) / (1 - σ_hi) + (1 / 2 : ℝ) * (N : ℝ) ^ (-σ_lo) +
        (T + 2) ^ 2 * (N : ℝ) ^ (-σ_lo - 1)) ^ 2 ≤
      (1 / (1 - σ_hi) + 17) ^ 2 * T ^ (2 - 2 * σ_lo) := by
    have hsq := pow_le_pow_left₀ hB_nn hB_total 2
    rw [mul_pow] at hsq
    have hrpow_sq : (T ^ (1 - σ_lo)) ^ 2 = T ^ (2 - 2 * σ_lo) := by
      rw [← Real.rpow_natCast (T ^ (1 - σ_lo)) 2, ← Real.rpow_mul hT_nn]
      congr 1; norm_num; ring
    rwa [hrpow_sq] at hsq
  have hlen4 :
      (T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r)) + 4 ≤ 4 * T := by
    linarith
  have hT_pow_mul : T ^ (2 - 2 * σ_lo) * T = T ^ (3 - 2 * σ_lo) := by
    rw [← Real.rpow_add_one (ne_of_gt hT_pos)]
    congr 1; ring
  have hlog5_ge1 : (1 : ℝ) ≤ (Real.log T) ^ (5 : ℕ) := one_le_pow₀ (by linarith)
  have hterm2 :
      2 * ((N : ℝ) ^ (1 - σ_lo) / (1 - σ_hi) + (1 / 2 : ℝ) * (N : ℝ) ^ (-σ_lo) +
            (T + 2) ^ 2 * (N : ℝ) ^ (-σ_lo - 1)) ^ 2 *
          ((T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r)) + 4) ≤
        8 * (1 / (1 - σ_hi) + 17) ^ 2 * T ^ (3 - 2 * σ_lo) * (Real.log T) ^ (5 : ℕ) := by
    have hstep1 :
        2 * ((N : ℝ) ^ (1 - σ_lo) / (1 - σ_hi) + (1 / 2 : ℝ) * (N : ℝ) ^ (-σ_lo) +
              (T + 2) ^ 2 * (N : ℝ) ^ (-σ_lo - 1)) ^ 2 *
            ((T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r)) + 4) ≤
          2 * ((1 / (1 - σ_hi) + 17) ^ 2 * T ^ (2 - 2 * σ_lo)) * (4 * T) :=
      mul_le_mul (by linarith) hlen4 (by linarith) (by positivity)
    have hstep2 :
        2 * ((1 / (1 - σ_hi) + 17) ^ 2 * T ^ (2 - 2 * σ_lo)) * (4 * T) =
          8 * (1 / (1 - σ_hi) + 17) ^ 2 * T ^ (3 - 2 * σ_lo) := by
      calc 2 * ((1 / (1 - σ_hi) + 17) ^ 2 * T ^ (2 - 2 * σ_lo)) * (4 * T)
          = 8 * (1 / (1 - σ_hi) + 17) ^ 2 * (T ^ (2 - 2 * σ_lo) * T) := by ring
        _ = 8 * (1 / (1 - σ_hi) + 17) ^ 2 * T ^ (3 - 2 * σ_lo) := by rw [hT_pow_mul]
    have hstep3 :
        8 * (1 / (1 - σ_hi) + 17) ^ 2 * T ^ (3 - 2 * σ_lo) ≤
          8 * (1 / (1 - σ_hi) + 17) ^ 2 * T ^ (3 - 2 * σ_lo) * (Real.log T) ^ (5 : ℕ) := by
      have hc_nn : 0 ≤ 8 * (1 / (1 - σ_hi) + 17) ^ 2 * T ^ (3 - 2 * σ_lo) := by positivity
      calc 8 * (1 / (1 - σ_hi) + 17) ^ 2 * T ^ (3 - 2 * σ_lo)
          = 8 * (1 / (1 - σ_hi) + 17) ^ 2 * T ^ (3 - 2 * σ_lo) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog5_ge1 hc_nn
    linarith
  -- Step A: replace `1 / (1 - σ_hi)` by `1 / (1 - (σ + r0))`
  have hinv_le : 1 / (1 - σ_hi) ≤ 1 / (1 - (σ + r0)) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hconst_le :
      320 + 8 * (1 / (1 - σ_hi) + 17) ^ 2 ≤ 320 + 8 * (1 / (1 - (σ + r0)) + 17) ^ 2 := by
    have hsq : (1 / (1 - σ_hi) + 17) ^ 2 ≤ (1 / (1 - (σ + r0)) + 17) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith
  -- Step B: absorb `T ^ (2 * r) ≤ 8` into the constant
  have hT_absorb : T ^ (3 - 2 * σ_lo) ≤ 8 * T ^ (3 - 2 * σ) := by
    have hsplit : T ^ (3 - 2 * σ_lo) = T ^ (3 - 2 * σ) * T ^ (2 * r) := by
      rw [← Real.rpow_add hT_pos]
      congr 1; simp only [σ_lo]; ring
    rw [hsplit]
    have h8 : T ^ (2 * r) ≤ 8 := rpow_two_sharpCollarRadius_le_eight hT
    have hmul := mul_le_mul_of_nonneg_left h8 (Real.rpow_nonneg hT_nn (3 - 2 * σ))
    linarith
  have hsum_step :
      (320 + 8 * (1 / (1 - σ_hi) + 17) ^ 2) * T ^ (3 - 2 * σ_lo) * (Real.log T) ^ (5 : ℕ) ≤
        8 * (320 + 8 * (1 / (1 - (σ + r0)) + 17) ^ 2) * T ^ (3 - 2 * σ) * (Real.log T) ^ (5 : ℕ) := by
    have h1 : (320 + 8 * (1 / (1 - σ_hi) + 17) ^ 2) * T ^ (3 - 2 * σ_lo) ≤
        (320 + 8 * (1 / (1 - (σ + r0)) + 17) ^ 2) * (8 * T ^ (3 - 2 * σ)) :=
      mul_le_mul hconst_le hT_absorb (Real.rpow_nonneg hT_nn _) (by positivity)
    have hlogT_nn : (0 : ℝ) ≤ Real.log T := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hlogT_nn 5)
    linarith
  have hsum_eq :
      320 * T ^ (3 - 2 * σ_lo) * (Real.log T) ^ (5 : ℕ) +
      8 * (1 / (1 - σ_hi) + 17) ^ 2 * T ^ (3 - 2 * σ_lo) * (Real.log T) ^ (5 : ℕ) =
      (320 + 8 * (1 / (1 - σ_hi) + 17) ^ 2) * T ^ (3 - 2 * σ_lo) * (Real.log T) ^ (5 : ℕ) := by
    ring
  linarith

/-- **Sharp-Exponent Parameter-Free Zero-Density Bound on Mathlib's `riemannZeta` (`v0.181.0`)**:
    Eliminates the `+2 r(σ)` exponent penalty from `v0.180.0`, yielding
    `|S| ≤ sharpZeroDensityConst σ * T ^ (3 - 2 * σ) * (Real.log T) ^ 6`
    with zero extra logarithmic loss. -/
theorem zero_density_riemannZeta_sharp_exponent_v0181 {σ T : ℝ} (S : Finset ℝ)
    (hσ_lo : (1 : ℝ) / 2 < σ) (hσ_hi : σ < 1) (hT : (3 : ℝ) ≤ T)
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 4 / Real.log T ≤ |x - y|)
    (hzero : ∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) :
    (S.card : ℝ) ≤
      sharpZeroDensityConst σ * T ^ (3 - 2 * σ) * (Real.log T) ^ (6 : ℕ) := by
  set N : ℕ := Nat.floor T
  set r : ℝ := sharpCollarRadius σ T
  set r0 : ℝ := ZeroDensityUnconditionalExplicitBridge.collarRadius σ
  have hT_nn : (0 : ℝ) ≤ T := by linarith
  have h3_cast : ((3 : ℕ) : ℝ) ≤ T := by norm_num; linarith
  have hN3 : 3 ≤ N := Nat.le_floor h3_cast
  have hN1 : 1 ≤ N := by omega
  have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hNT : (N : ℝ) ≤ T := Nat.floor_le hT_nn
  have hTN1 : T < (N : ℝ) + 1 := Nat.lt_floor_add_one T
  have hT_le_Nsq : T ≤ (N : ℝ) ^ 2 := by nlinarith
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := log_gt_one_of_three_le hN_ge3
  have hlogN_le_logT : Real.log (N : ℝ) ≤ Real.log T := Real.log_le_log (by linarith) hNT
  have hlogT_gt1 : 1 < Real.log T := lt_of_lt_of_le hlogN_gt1 hlogN_le_logT
  have hlogT_le_2logN : Real.log T ≤ 2 * Real.log (N : ℝ) := by
    have h1 : Real.log T ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log (by linarith) hT_le_Nsq
    rw [Real.log_pow] at h1
    simpa using h1
  have hsep_N : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y| := by
    intro x hx y hy hxy
    have hle : 2 / Real.log (N : ℝ) ≤ 4 / Real.log T := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    exact le_trans hle (hsep x hx y hy hxy)
  have hr_pos : 0 < r := sharpCollarRadius_pos hσ_lo hσ_hi hT
  have hr0_pos : 0 < r0 := ZeroDensityUnconditionalExplicitBridge.collarRadius_pos hσ_lo hσ_hi
  have hr_lo : r ≤ σ - (1 : ℝ) / 2 := sharpCollarRadius_le_left hσ_lo
  have hr_hi : r < 1 - σ := sharpCollarRadius_lt_right hσ_hi
  have hbase := ZeroDensityMeanSquareBridge.zero_density_riemannZeta_unconditional_eulerMaclaurin_v0179
    S (le_refl 1) hN1 hN3 hN1 hNT hσ_lo hσ_hi hr_pos hr_lo hr_hi hsub hsep_N hzero
  rw [Nat.cast_one, Real.one_rpow, mul_one] at hbase
  have hT_le_Tpow : T ≤ T ^ (3 - 2 * σ) := by
    calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
      _ ≤ T ^ (3 - 2 * σ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hclass1 :
      4800 * T * (Real.log T) ^ (6 : ℕ) ≤
        4800 * T ^ (3 - 2 * σ) * (Real.log T) ^ (6 : ℕ) := by
    have h1 := mul_le_mul_of_nonneg_left hT_le_Tpow (by norm_num : (0 : ℝ) ≤ 4800)
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) 6)
  -- Prefactor bound with ZERO extra log loss:
  -- `12 * log N + 8 / (r^2 * log N) ≤ (28 + 8 / r0^2) * log T`
  have hpref :
      12 * Real.log (N : ℝ) + 8 / (r ^ 2 * Real.log (N : ℝ)) ≤
        (28 + 8 / r0 ^ 2) * Real.log T := by
    rcases le_total r0 (1 / Real.log T) with hle | hle
    · have hr_eq : r = r0 := min_eq_left hle
      rw [hr_eq]
      have h1 : 8 / (r0 ^ 2 * Real.log (N : ℝ)) ≤ 8 / r0 ^ 2 := by
        have hden : r0 ^ 2 ≤ r0 ^ 2 * Real.log (N : ℝ) := by
          calc r0 ^ 2 = r0 ^ 2 * 1 := (mul_one _).symm
            _ ≤ r0 ^ 2 * Real.log (N : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r0)
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      have h2 : 8 / r0 ^ 2 ≤ (8 / r0 ^ 2) * Real.log T := by
        calc 8 / r0 ^ 2 = (8 / r0 ^ 2) * 1 := (mul_one _).symm
          _ ≤ (8 / r0 ^ 2) * Real.log T := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · have hr_eq : r = 1 / Real.log T := min_eq_right hle
      rw [hr_eq]
      have hterm : 8 / ((1 / Real.log T) ^ 2 * Real.log (N : ℝ)) ≤ 16 * Real.log T := by
        have hlogT_ne : Real.log T ≠ 0 := ne_of_gt (by linarith)
        have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
        have hrew : 8 / ((1 / Real.log T) ^ 2 * Real.log (N : ℝ)) =
            8 * (Real.log T) ^ 2 / Real.log (N : ℝ) := by
          field_simp
        rw [hrew, div_le_iff₀ hlogN_pos]
        nlinarith
      have hr0_nn : 0 ≤ (8 / r0 ^ 2) * Real.log T := by positivity
      linarith
  have hEM := mollifiedZetaEMBound_at_sharpCollar_le hσ_lo hσ_hi hT
  have hEM_nn :
      0 ≤ ZeroDensityMeanSquareBridge.mollifiedZetaEMBound 1 N (σ - r) (σ + r)
            (-(1 / Real.log (N : ℝ)) - r) (T + 1 / Real.log (N : ℝ) + r) (T + 2) := by
    unfold ZeroDensityMeanSquareBridge.mollifiedZetaEMBound
    simp only [mul_one, Nat.cast_one, Real.log_one, add_zero, Real.one_rpow, one_mul]
    have hlen_nn : 0 ≤ T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r) := by
      have : 0 < 1 / Real.log (N : ℝ) := by positivity
      linarith
    have h1 : 0 ≤ 2 * (T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r) +
        4 * (N : ℝ) * (1 + Real.log (N : ℝ))) * (1 + Real.log (N : ℝ)) ^ 4 := by
      have ha : 0 ≤ T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r) +
          4 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by nlinarith
      exact mul_nonneg (by linarith) (pow_nonneg (by linarith) 4)
    have h2 : 0 ≤ 2 * ((N : ℝ) ^ (1 - (σ - r)) / (1 - (σ + r)) +
        1 / 2 * (N : ℝ) ^ (-(σ - r)) + (T + 2) ^ 2 * (N : ℝ) ^ (-(σ - r) - 1)) ^ 2 *
        (T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r) + 4) := by
      exact mul_nonneg (by positivity) (by linarith)
    linarith
  have hclass2 :
      (12 * Real.log (N : ℝ) + 8 / (r ^ 2 * Real.log (N : ℝ))) *
          ZeroDensityMeanSquareBridge.mollifiedZetaEMBound 1 N (σ - r) (σ + r)
            (-(1 / Real.log (N : ℝ)) - r) (T + 1 / Real.log (N : ℝ) + r) (T + 2) ≤
        8 * (28 + 8 / r0 ^ 2) * (320 + 8 * (1 / (1 - (σ + r0)) + 17) ^ 2) *
          T ^ (3 - 2 * σ) * (Real.log T) ^ (6 : ℕ) := by
    have hmul := mul_le_mul hpref hEM hEM_nn (by positivity)
    have hring :
        (28 + 8 / r0 ^ 2) * Real.log T *
          (8 * (320 + 8 * (1 / (1 - (σ + r0)) + 17) ^ 2) *
            T ^ (3 - 2 * σ) * (Real.log T) ^ (5 : ℕ)) =
        8 * (28 + 8 / r0 ^ 2) * (320 + 8 * (1 / (1 - (σ + r0)) + 17) ^ 2) *
          T ^ (3 - 2 * σ) * (Real.log T) ^ (6 : ℕ) := by ring
    linarith
  unfold sharpZeroDensityConst
  have hfinal_ring :
      (4800 + 8 * (28 + 8 / r0 ^ 2) * (320 + 8 * (1 / (1 - (σ + r0)) + 17) ^ 2)) *
        T ^ (3 - 2 * σ) * (Real.log T) ^ (6 : ℕ) =
      4800 * T ^ (3 - 2 * σ) * (Real.log T) ^ (6 : ℕ) +
      8 * (28 + 8 / r0 ^ 2) * (320 + 8 * (1 / (1 - (σ + r0)) + 17) ^ 2) *
        T ^ (3 - 2 * σ) * (Real.log T) ^ (6 : ℕ) := by ring
  linarith

/-! ### Part 2: Even/Odd Vertical Slot-Packing Bridge for Unseparated Zero Sets -/

private lemma card_le_mul_card_image_of_fiber_le {α β : Type*} [DecidableEq β]
    (Z : Finset α) (f : α → β) (M : ℕ)
    (hfib : ∀ k ∈ Z.image f, (Z.filter (fun x => f x = k)).card ≤ M) :
    Z.card ≤ M * (Z.image f).card := by
  have hsum : Z.card = ∑ k ∈ Z.image f, (Z.filter (fun x => f x = k)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    calc Z.card = ∑ _x ∈ Z, 1 := by simp
      _ = ∑ x ∈ Z, ∑ k ∈ Z.image f, if f x = k then 1 else 0 := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          have hmem : f x ∈ Z.image f := Finset.mem_image_of_mem f hx
          simp [hmem]
  rw [hsum]
  calc ∑ k ∈ Z.image f, (Z.filter (fun x => f x = k)).card
      ≤ ∑ _k ∈ Z.image f, M := Finset.sum_le_sum hfib
    _ = (Z.image f).card * M := by rw [Finset.sum_const, smul_eq_mul]
    _ = M * (Z.image f).card := Nat.mul_comm _ _

private lemma exists_separated_sub_of_parity_slots
    (Z : Finset ℝ) (δ : ℝ) (hδ : 0 < δ) (hnonneg : ∀ t ∈ Z, 0 ≤ t)
    (P : Finset ℕ) (hP : P ⊆ Z.image (fun t => Nat.floor (t / δ)))
    (hgap : ∀ k₁ ∈ P, ∀ k₂ ∈ P, k₁ ≠ k₂ → k₁ + 2 ≤ k₂ ∨ k₂ + 2 ≤ k₁) :
    ∃ S : Finset ℝ, S ⊆ Z ∧ S.card = P.card ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) := by
  classical
  let slot : ℝ → ℕ := fun t => Nat.floor (t / δ)
  let rep : ℕ → ℝ := fun k =>
    if h : ∃ t ∈ Z, slot t = k then Classical.choose h else 0
  have hrep_spec : ∀ k ∈ P, rep k ∈ Z ∧ slot (rep k) = k := by
    intro k hk
    have hk_img : k ∈ Z.image slot := hP hk
    rcases Finset.mem_image.mp hk_img with ⟨t, htZ, htslot⟩
    have hex : ∃ t ∈ Z, slot t = k := ⟨t, htZ, htslot⟩
    have hspec := Classical.choose_spec hex
    simpa [rep, hex] using hspec
  refine ⟨P.image rep, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hkP, rfl⟩
    exact (hrep_spec k hkP).1
  · refine Finset.card_image_of_injOn ?_
    intro k₁ hk₁ k₂ hk₂ heq
    have h1 := (hrep_spec k₁ hk₁).2
    have h2 := (hrep_spec k₂ hk₂).2
    rw [← h1, ← h2, heq]
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨k₂, hk₂, rfl⟩
    have hk_ne : k₁ ≠ k₂ := by
      intro h; apply hxy; rw [h]
    have hxZ := (hrep_spec k₁ hk₁).1
    have hyZ := (hrep_spec k₂ hk₂).1
    have hxs := (hrep_spec k₁ hk₁).2
    have hys := (hrep_spec k₂ hk₂).2
    have hx_lo : (k₁ : ℝ) * δ ≤ rep k₁ := by
      have h0 : (0 : ℝ) ≤ rep k₁ / δ := div_nonneg (hnonneg _ hxZ) hδ.le
      have hfl : (k₁ : ℝ) ≤ rep k₁ / δ := by
        have hf : (slot (rep k₁) : ℝ) ≤ rep k₁ / δ := Nat.floor_le h0
        rwa [hxs] at hf
      exact (le_div_iff₀ hδ).mp hfl
    have hx_hi : rep k₁ < ((k₁ : ℝ) + 1) * δ := by
      have hfl : rep k₁ / δ < (k₁ : ℝ) + 1 := by
        have hf : rep k₁ / δ < (slot (rep k₁) : ℝ) + 1 := Nat.lt_floor_add_one _
        rwa [hxs] at hf
      exact (div_lt_iff₀ hδ).mp hfl
    have hy_lo : (k₂ : ℝ) * δ ≤ rep k₂ := by
      have h0 : (0 : ℝ) ≤ rep k₂ / δ := div_nonneg (hnonneg _ hyZ) hδ.le
      have hfl : (k₂ : ℝ) ≤ rep k₂ / δ := by
        have hf : (slot (rep k₂) : ℝ) ≤ rep k₂ / δ := Nat.floor_le h0
        rwa [hys] at hf
      exact (le_div_iff₀ hδ).mp hfl
    have hy_hi : rep k₂ < ((k₂ : ℝ) + 1) * δ := by
      have hfl : rep k₂ / δ < (k₂ : ℝ) + 1 := by
        have hf : rep k₂ / δ < (slot (rep k₂) : ℝ) + 1 := Nat.lt_floor_add_one _
        rwa [hys] at hf
      exact (div_lt_iff₀ hδ).mp hfl
    rcases hgap k₁ hk₁ k₂ hk₂ hk_ne with h12 | h21
    · have h12r : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) := by exact_mod_cast h12
      have hdiff : δ ≤ rep k₂ - rep k₁ := by nlinarith
      rw [abs_sub_comm]
      exact le_trans hdiff (le_abs_self _)
    · have h21r : (k₂ : ℝ) + 2 ≤ (k₁ : ℝ) := by exact_mod_cast h21
      have hdiff : δ ≤ rep k₁ - rep k₂ := by nlinarith
      exact le_trans hdiff (le_abs_self _)

/-- **Unseparated Zero-Set Explicit Density Theorem (`v0.181.0`)**:
    Removes the `(4 / log T)`-separation requirement from `zero_density_riemannZeta_sharp_exponent_v0181`:
    any finite set `Z ⊆ [0, T]` of zeros of Mathlib's `riemannZeta (σ + it)` with at most `M` zeros
    in every vertical slot `[a, a + 4 / log T)` satisfies
    `|Z| ≤ 2 * M * sharpZeroDensityConst σ * T ^ (3 - 2 * σ) * (Real.log T) ^ 6`. -/
theorem zero_density_riemannZeta_unseparated_v0181 {σ T : ℝ} (Z : Finset ℝ) (M : ℕ)
    (hσ_lo : (1 : ℝ) / 2 < σ) (hσ_hi : σ < 1) (hT : (3 : ℝ) ≤ T)
    (hsub : ∀ t ∈ Z, 0 ≤ t ∧ t ≤ T)
    (hzero : ∀ t ∈ Z, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hlocal : ∀ a : ℝ, (Z.filter (fun t => a ≤ t ∧ t < a + 4 / Real.log T)).card ≤ M) :
    (Z.card : ℝ) ≤
      2 * (M : ℝ) * sharpZeroDensityConst σ * T ^ (3 - 2 * σ) * (Real.log T) ^ (6 : ℕ) := by
  classical
  have hlogT : 1 < Real.log T := log_gt_one_of_three_le hT
  set δ : ℝ := 4 / Real.log T
  have hδ : 0 < δ := div_pos (by norm_num) (by linarith)
  let slot : ℝ → ℕ := fun t => Nat.floor (t / δ)
  set K : Finset ℕ := Z.image slot
  have hfib : ∀ k ∈ K, (Z.filter (fun t => slot t = k)).card ≤ M := by
    intro k _
    have hsub_fib : Z.filter (fun t => slot t = k) ⊆
        Z.filter (fun t => (k : ℝ) * δ ≤ t ∧ t < (k : ℝ) * δ + δ) := by
      intro t ht
      simp only [Finset.mem_filter] at ht ⊢
      refine ⟨ht.1, ?_, ?_⟩
      · have h0 : (0 : ℝ) ≤ t / δ := div_nonneg (hsub t ht.1).1 hδ.le
        have hfl : (k : ℝ) ≤ t / δ := by rw [← ht.2]; exact Nat.floor_le h0
        exact (le_div_iff₀ hδ).mp hfl
      · have hfl : t / δ < (k : ℝ) + 1 := by rw [← ht.2]; exact Nat.lt_floor_add_one _
        have hlt : t < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp hfl
        linarith
    exact le_trans (Finset.card_le_card hsub_fib) (hlocal ((k : ℝ) * δ))
  have hZ_le_MK : Z.card ≤ M * K.card := card_le_mul_card_image_of_fiber_le Z slot M hfib
  set K_even : Finset ℕ := K.filter (fun k => k % 2 = 0)
  set K_odd : Finset ℕ := K.filter (fun k => ¬ k % 2 = 0)
  have hK_split : K_even.card + K_odd.card = K.card :=
    Finset.card_filter_add_card_filter_not (fun k => k % 2 = 0)
  have hnonneg : ∀ t ∈ Z, 0 ≤ t := fun t ht => (hsub t ht).1
  obtain ⟨S_even, hSe_sub, hSe_card, hSe_sep⟩ :=
    exists_separated_sub_of_parity_slots Z δ hδ hnonneg K_even (Finset.filter_subset _ _) (by
      intro k₁ hk₁ k₂ hk₂ hne
      simp only [K_even, Finset.mem_filter] at hk₁ hk₂
      omega)
  obtain ⟨S_odd, hSo_sub, hSo_card, hSo_sep⟩ :=
    exists_separated_sub_of_parity_slots Z δ hδ hnonneg K_odd (Finset.filter_subset _ _) (by
      intro k₁ hk₁ k₂ hk₂ hne
      simp only [K_odd, Finset.mem_filter] at hk₁ hk₂
      omega)
  have hSe_bd := zero_density_riemannZeta_sharp_exponent_v0181 S_even hσ_lo hσ_hi hT
    (fun t ht => hsub t (hSe_sub ht)) hSe_sep (fun t ht => hzero t (hSe_sub ht))
  have hSo_bd := zero_density_riemannZeta_sharp_exponent_v0181 S_odd hσ_lo hσ_hi hT
    (fun t ht => hsub t (hSo_sub ht)) hSo_sep (fun t ht => hzero t (hSo_sub ht))
  have hZ_real : (Z.card : ℝ) ≤ (M : ℝ) * ((S_even.card : ℝ) + (S_odd.card : ℝ)) := by
    have hnat : Z.card ≤ M * (S_even.card + S_odd.card) := by
      rw [hSe_card, hSo_card, hK_split]
      exact hZ_le_MK
    exact_mod_cast hnat
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hsum_bd : (S_even.card : ℝ) + (S_odd.card : ℝ) ≤
      2 * (sharpZeroDensityConst σ * T ^ (3 - 2 * σ) * (Real.log T) ^ (6 : ℕ)) := by
    linarith
  have hfinal := le_trans hZ_real (mul_le_mul_of_nonneg_left hsum_bd hM_nn)
  linarith

/-- **Master Theorem (`zero_density_sharp_exponent_master_v0181`)**:
    Packages the complete `v0.181.0` sharp-exponent dynamic collar optimization
    and unseparated zero-set packing bridge directly on Mathlib's `riemannZeta`. -/
theorem zero_density_sharp_exponent_master_v0181 :
    (∀ {σ T : ℝ}, (1 : ℝ) / 2 < σ → σ < 1 → (3 : ℝ) ≤ T →
      0 < sharpCollarRadius σ T ∧ T ^ (2 * sharpCollarRadius σ T) ≤ 8) ∧
    (∀ {σ T : ℝ} (S : Finset ℝ),
      (1 : ℝ) / 2 < σ → σ < 1 → (3 : ℝ) ≤ T →
      (∀ t ∈ S, 0 ≤ t ∧ t ≤ T) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 4 / Real.log T ≤ |x - y|) →
      (∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) →
      (S.card : ℝ) ≤ sharpZeroDensityConst σ * T ^ (3 - 2 * σ) * (Real.log T) ^ (6 : ℕ)) ∧
    (∀ {σ T : ℝ} (Z : Finset ℝ) (M : ℕ),
      (1 : ℝ) / 2 < σ → σ < 1 → (3 : ℝ) ≤ T →
      (∀ t ∈ Z, 0 ≤ t ∧ t ≤ T) →
      (∀ t ∈ Z, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) →
      (∀ a : ℝ, (Z.filter (fun t => a ≤ t ∧ t < a + 4 / Real.log T)).card ≤ M) →
      (Z.card : ℝ) ≤
        2 * (M : ℝ) * sharpZeroDensityConst σ * T ^ (3 - 2 * σ) * (Real.log T) ^ (6 : ℕ)) :=
  ⟨fun hlo hhi hT => ⟨sharpCollarRadius_pos hlo hhi hT, rpow_two_sharpCollarRadius_le_eight hT⟩,
   fun S hlo hhi hT hsub hsep hzero =>
     zero_density_riemannZeta_sharp_exponent_v0181 S hlo hhi hT hsub hsep hzero,
   fun Z M hlo hhi hT hsub hzero hloc =>
     zero_density_riemannZeta_unseparated_v0181 Z M hlo hhi hT hsub hzero hloc⟩

end ZeroDensitySharpExponentBridge
end CompleteRiemannVerification
end

/-! ### Axiom Verification Checks (`v0.181.0`) -/
#print axioms CompleteRiemannVerification.ZeroDensitySharpExponentBridge.sharpCollarRadius_pos
#print axioms CompleteRiemannVerification.ZeroDensitySharpExponentBridge.rpow_two_sharpCollarRadius_le_eight
#print axioms CompleteRiemannVerification.ZeroDensitySharpExponentBridge.mollifiedZetaEMBound_at_sharpCollar_le
#print axioms CompleteRiemannVerification.ZeroDensitySharpExponentBridge.zero_density_riemannZeta_sharp_exponent_v0181
#print axioms CompleteRiemannVerification.ZeroDensitySharpExponentBridge.zero_density_riemannZeta_unseparated_v0181
#print axioms CompleteRiemannVerification.ZeroDensitySharpExponentBridge.zero_density_sharp_exponent_master_v0181
/-!
================================================================================
SECTION L: CompleteRiemannVerification.ZeroDensitySublinearAFEBridge (`v0.182.0`)
================================================================================
Sub-linear zero-density bridge directly on Mathlib's `riemannZeta` via the
`√T`-length Approximate Functional Equation (AFE) vertical `L²` tail energy:
  1. Proves the pointwise Möbius mollifier bound `‖M_X(σ' + iv)‖ ≤ X^(1-σ') / (1-σ')`
     from elementary concavity (`p^α ≤ α p + (1 - α)`).
  2. Proves the unconditional 2-way vertical `L²` reduction
     `mollifiedZetaRemainder_vertical_L2_from_AFE_le` combining the `v0.179.0`
     truncated Möbius convolution with the AFE tail energy `∫ ‖ζ - D_K‖² dv`.
  3. Instantiates `K = ⌊√T⌋`, `X = ⌊T^(σ - 1/2)⌋`, `r = sharpCollarRadius σ T`
     to break the trivial `T¹` barrier across the entire half-strip `(1/2, 1)`:
       `|S| ≤ sublinearAFEConst σ C_AFE * T ^ (1 - (2 * σ - 1) ^ 2 / 2) * (Real.log T) ^ 6`
     with `1 - (2 * σ - 1) ^ 2 / 2 < 1` for every `1/2 < σ < 1`.
  4. Lifts immediately to unseparated finite zero sets `Z ⊆ [0, T]` with local
     `(4 / log T)`-slot cluster bound `≤ M` via the `v0.181.0` even/odd slot-packing
     decomposition.
Axiom discipline: Zero `sorry`, zero `admit`, zero custom axioms.
-/

section

open MeasureTheory Set Filter Finset Complex Topology

namespace CompleteRiemannVerification
namespace ZeroDensitySublinearAFEBridge

private lemma norm_moebius_le_one_v0182 (m : ℕ) :
    ‖(ArithmeticFunction.moebius m : ℂ)‖ ≤ 1 := by
  by_cases hsq : Squarefree m
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    simp
  · have hzero : ArithmeticFunction.moebius m = 0 := by
      by_contra hne
      exact hsq (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hne)
    rw [hzero]
    simp

private lemma continuous_sum_fn_v0182 {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  | @insert i s hi ih =>
    have hpt : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hpt]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma dirichletPoly_continuous_v0182 (N : ℕ) (a : ℕ → ℂ) (σ : ℝ) :
    Continuous (ZeroDensityEstimate.dirichletPoly N a σ) := by
  unfold ZeroDensityEstimate.dirichletPoly
  apply continuous_sum_fn_v0182
  intro n _
  apply Continuous.mul continuous_const
  apply Complex.continuous_exp.comp
  apply Continuous.neg
  apply Continuous.mul continuous_const
  apply Complex.continuous_ofReal.comp
  exact continuous_id.mul continuous_const

private lemma zetaPartialSum_continuous_v0182 (K : ℕ) (σ' : ℝ) :
    Continuous (fun v : ℝ =>
      ZeroDensityMeanSquareBridge.zetaPartialSum K ((σ' : ℂ) + (v : ℂ) * Complex.I)) := by
  unfold ZeroDensityMeanSquareBridge.zetaPartialSum
  apply continuous_sum_fn_v0182
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hne : ((n : ℂ) ≠ 0) := Nat.cast_ne_zero.mpr (by omega)
  have harg : Continuous (fun v : ℝ => -((σ' : ℂ) + (v : ℂ) * Complex.I)) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg
  have heq : (fun v : ℝ => (n : ℂ) ^ (-((σ' : ℂ) + (v : ℂ) * Complex.I))) =
      fun v : ℝ => Complex.exp (Complex.log (n : ℂ) * (-((σ' : ℂ) + (v : ℂ) * Complex.I))) := by
    ext v
    rw [Complex.cpow_def_of_ne_zero hne]
  rw [heq]
  exact Complex.continuous_exp.comp (continuous_const.mul harg)

/-! ### Part 1: Elementary Concavity & Pointwise Möbius Mollifier Bound -/

/-- Self-contained weighted AM–GM / concavity inequality:
    for `0 < p` and `0 ≤ α ≤ 1`, `p ^ α ≤ α * p + (1 - α)`. -/
private lemma rpow_le_linear_of_unit {p α : ℝ} (hp : 0 < p) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    p ^ α ≤ α * p + (1 - α) := by
  set c : ℝ := α * p + (1 - α)
  have hc : 0 < c := by
    dsimp only [c]
    rcases eq_or_lt_of_le hα0 with rfl | hα_pos
    · norm_num
    · nlinarith
  have hlog1 : Real.log (p / c) ≤ p / c - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hp hc)
  have hlog2 : Real.log (1 / c) ≤ 1 / c - 1 :=
    Real.log_le_sub_one_of_pos (div_pos one_pos hc)
  have hcomb : α * Real.log (p / c) + (1 - α) * Real.log (1 / c) ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hlog1 hα0
    have h2 := mul_le_mul_of_nonneg_left hlog2 (by linarith : 0 ≤ 1 - α)
    have hsum : α * (p / c - 1) + (1 - α) * (1 / c - 1) = (α * p + (1 - α)) / c - 1 := by ring
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have hzero : (α * p + (1 - α)) / c - 1 = 0 := by
      dsimp only [c] at hc_ne ⊢
      field_simp
      ring
    linarith
  have hlhs : α * Real.log (p / c) + (1 - α) * Real.log (1 / c) =
      Real.log p * α - Real.log c := by
    rw [Real.log_div (ne_of_gt hp) (ne_of_gt hc), Real.log_div one_ne_zero (ne_of_gt hc), Real.log_one]
    ring
  have hlog_le : Real.log p * α ≤ Real.log c := by linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [← Real.rpow_def_of_pos hp, Real.exp_log hc] at hexp
  exact hexp

/-- Elementary partial-sum bound `∑_{d=1}^X d^{-σ'} ≤ X^{1-σ'} / (1 - σ')` for `0 < σ' < 1`. -/
theorem sum_nat_rpow_neg_le {σ' : ℝ} (hσ0 : 0 < σ') (hσ1 : σ' < 1) (X : ℕ) :
    (∑ d ∈ Finset.Icc 1 X, (d : ℝ) ^ (-σ')) ≤ (X : ℝ) ^ (1 - σ') / (1 - σ') := by
  induction X with
  | zero =>
    simp [Real.zero_rpow (by linarith : 1 - σ' ≠ 0)]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    by_cases hk : k = 0
    · subst hk
      simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, add_zero,
        zero_add, Nat.cast_one, Real.one_rpow]
      rw [le_div_iff₀ (by linarith)]
      linarith
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      have hstep :
          ((k + 1 : ℕ) : ℝ) ^ (-σ') ≤
            (((k + 1 : ℕ) : ℝ) ^ (1 - σ') - (k : ℝ) ^ (1 - σ')) / (1 - σ') := by
        have hconc := rpow_le_linear_of_unit (p := (k : ℝ) / ((k + 1 : ℕ) : ℝ))
          (α := 1 - σ') (div_pos hk_pos hk1_pos) (by linarith) (by linarith)
        rw [Real.div_rpow hk_pos.le hk1_pos.le] at hconc
        have hmul := mul_le_mul_of_nonneg_right hconc (Real.rpow_nonneg hk1_pos.le (1 - σ'))
        have hcancel : (k : ℝ) ^ (1 - σ') / ((k + 1 : ℕ) : ℝ) ^ (1 - σ') *
            ((k + 1 : ℕ) : ℝ) ^ (1 - σ') = (k : ℝ) ^ (1 - σ') :=
          div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hk1_pos _))
        rw [hcancel] at hmul
        have hrhs :
            ((1 - σ') * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) + (1 - (1 - σ'))) *
              ((k + 1 : ℕ) : ℝ) ^ (1 - σ') =
            ((k + 1 : ℕ) : ℝ) ^ (1 - σ') -
              (1 - σ') * (((k + 1 : ℕ) : ℝ) ^ (1 - σ') / ((k + 1 : ℕ) : ℝ)) := by
          have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk1_pos
          rw [hcast] at hne ⊢
          field_simp
          ring
        rw [hrhs] at hmul
        have hpow_div :
            ((k + 1 : ℕ) : ℝ) ^ (1 - σ') / ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) ^ (-σ') := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one ((k + 1 : ℕ) : ℝ), ← Real.rpow_add hk1_pos]
          congr 1; ring
        rw [hpow_div] at hmul
        rw [le_div_iff₀ (by linarith)]
        linarith
      have hadd_div :
          (((k + 1 : ℕ) : ℝ) ^ (1 - σ') - (k : ℝ) ^ (1 - σ')) / (1 - σ') +
            (k : ℝ) ^ (1 - σ') / (1 - σ') =
          ((k + 1 : ℕ) : ℝ) ^ (1 - σ') / (1 - σ') := by
        rw [← add_div, sub_add_cancel]
      linarith

/-- **Pointwise Möbius Mollifier Bound (`norm_mobiusMollifier_le`)**:
    For every `1 ≤ X`, `0 < σ' < 1`, and `v : ℝ`,
    `‖mobiusMollifier X (σ' + iv)‖ ≤ X ^ (1 - σ') / (1 - σ')`. -/
theorem norm_mobiusMollifier_le {X : ℕ} {σ' v : ℝ}
    (hσ0 : 0 < σ') (hσ1 : σ' < 1) :
    ‖ZeroDensityMollifierBridge.mobiusMollifier X ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      (X : ℝ) ^ (1 - σ') / (1 - σ') := by
  unfold ZeroDensityMollifierBridge.mobiusMollifier
  calc ‖∑ d ∈ Finset.Icc 1 X,
          (ArithmeticFunction.moebius d : ℂ) * ((d : ℂ) ^ (-((σ' : ℂ) + (v : ℂ) * Complex.I)))‖
      ≤ ∑ d ∈ Finset.Icc 1 X,
          ‖(ArithmeticFunction.moebius d : ℂ) * ((d : ℂ) ^ (-((σ' : ℂ) + (v : ℂ) * Complex.I)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 X, (d : ℝ) ^ (-σ') := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
        rw [norm_mul]
        have hnorm_cpow : ‖(d : ℂ) ^ (-((σ' : ℂ) + (v : ℂ) * Complex.I))‖ = (d : ℝ) ^ (-σ') := by
          rw [show (d : ℂ) = ((d : ℝ) : ℂ) from (Complex.ofReal_natCast d).symm,
              Complex.norm_cpow_eq_rpow_re_of_pos hd_pos]
          congr 1
          simp
        rw [hnorm_cpow]
        calc ‖(ArithmeticFunction.moebius d : ℂ)‖ * (d : ℝ) ^ (-σ')
            ≤ 1 * (d : ℝ) ^ (-σ') :=
              mul_le_mul_of_nonneg_right (norm_moebius_le_one_v0182 d) (Real.rpow_nonneg hd_pos.le _)
          _ = (d : ℝ) ^ (-σ') := one_mul _
    _ ≤ (X : ℝ) ^ (1 - σ') / (1 - σ') := sum_nat_rpow_neg_le hσ0 hσ1 X

/-! ### Part 2: Unconditional AFE-to-Vertical-`L²` Energy Reduction -/

/-- **Vertical `L²` Mollified Zeta Reduction from AFE Tail Energy**:
    Reduces `∫_a^b ‖ζ(σ'+iv) M_X(σ'+iv) - 1‖² dv` to the truncated Möbius convolution `L²`
    energy plus `2 (X^(1-σ') / (1-σ'))² * A`, where `A` bounds `∫_a^b ‖ζ - D_K‖² dv`. -/
theorem mollifiedZetaRemainder_vertical_L2_from_AFE_le {X K : ℕ} {σ' a b A : ℝ}
    (hX : 1 ≤ X) (hXK : X ≤ K) (hσ_lo : (1 : ℝ) / 2 ≤ σ') (hσ_hi : σ' < 1)
    (hab : a ≤ b)
    (hAFE : (∫ v in a..b,
      ‖riemannZeta ((σ' : ℂ) + (v : ℂ) * Complex.I) -
        ZeroDensityMeanSquareBridge.zetaPartialSum K ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) ≤ A) :
    (∫ v in a..b,
      ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) ≤
      2 * ((b - a) + 4 * ((K * X : ℕ) : ℝ) * (1 + Real.log ((K * X : ℕ) : ℝ))) *
          ((X : ℝ) ^ (1 - 2 * σ') * (1 + Real.log ((K * X : ℕ) : ℝ)) ^ 4) +
      2 * ((X : ℝ) ^ (1 - σ') / (1 - σ')) ^ 2 * A := by
  have hK : 1 ≤ K := le_trans hX hXK
  have hKX : 1 ≤ K * X := Nat.mul_le_mul hK hX
  set B : ℝ := (X : ℝ) ^ (1 - σ') / (1 - σ')
  have hB_nn : 0 ≤ B := div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _) (by linarith)
  have hpt : ∀ v ∈ Set.Icc a b,
      ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 ≤
        2 * ‖ZeroDensityEstimate.dirichletPoly (K * X)
              (ZeroDensityMeanSquareBridge.truncConvCoeff X K) σ' v‖ ^ 2 +
        2 * B ^ 2 * ‖riemannZeta ((σ' : ℂ) + (v : ℂ) * Complex.I) -
          ZeroDensityMeanSquareBridge.zetaPartialSum K ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 := by
    intro v _
    set s : ℂ := (σ' : ℂ) + (v : ℂ) * Complex.I
    have hsplit :
        ZeroDensityMollifierBridge.mollifiedZetaRemainder X s =
          ZeroDensityEstimate.dirichletPoly (K * X)
            (ZeroDensityMeanSquareBridge.truncConvCoeff X K) σ' v +
          (riemannZeta s - ZeroDensityMeanSquareBridge.zetaPartialSum K s) *
            ZeroDensityMollifierBridge.mobiusMollifier X s := by
      unfold ZeroDensityMollifierBridge.mollifiedZetaRemainder
      rw [← ZeroDensityMeanSquareBridge.zetaPartialSum_mul_mobiusMollifier_sub_one_eq hX hK σ' v]
      ring
    have htri :
        ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X s‖ ≤
          ‖ZeroDensityEstimate.dirichletPoly (K * X)
            (ZeroDensityMeanSquareBridge.truncConvCoeff X K) σ' v‖ +
          ‖(riemannZeta s - ZeroDensityMeanSquareBridge.zetaPartialSum K s) *
            ZeroDensityMollifierBridge.mobiusMollifier X s‖ := by
      rw [hsplit]; exact norm_add_le _ _
    have hsq : ∀ u w : ℝ, (u + w) ^ 2 ≤ 2 * u ^ 2 + 2 * w ^ 2 := fun u w => by
      nlinarith [sq_nonneg (u - w)]
    have hstep1 :
        ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X s‖ ^ 2 ≤
          2 * ‖ZeroDensityEstimate.dirichletPoly (K * X)
                (ZeroDensityMeanSquareBridge.truncConvCoeff X K) σ' v‖ ^ 2 +
          2 * ‖(riemannZeta s - ZeroDensityMeanSquareBridge.zetaPartialSum K s) *
                ZeroDensityMollifierBridge.mobiusMollifier X s‖ ^ 2 :=
      le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) (hsq _ _)
    have hmoll : ‖ZeroDensityMollifierBridge.mobiusMollifier X s‖ ≤ B :=
      norm_mobiusMollifier_le (by linarith) hσ_hi
    have hmoll_sq : ‖ZeroDensityMollifierBridge.mobiusMollifier X s‖ ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hmoll 2
    rw [norm_mul, mul_pow] at hstep1
    have h2 :
        2 * (‖riemannZeta s - ZeroDensityMeanSquareBridge.zetaPartialSum K s‖ ^ 2 *
          ‖ZeroDensityMollifierBridge.mobiusMollifier X s‖ ^ 2) ≤
        2 * B ^ 2 * ‖riemannZeta s - ZeroDensityMeanSquareBridge.zetaPartialSum K s‖ ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_left hmoll_sq
        (sq_nonneg ‖riemannZeta s - ZeroDensityMeanSquareBridge.zetaPartialSum K s‖)
      linarith
    linarith
  -- Continuity & integrability
  have hdiffOn :
      DifferentiableOn ℂ (ZeroDensityMollifierBridge.mollifiedZetaRemainder X) {s : ℂ | s ≠ 1} :=
    (ZeroDensityMollifierBridge.mollifiedZetaRemainder_at_zero_and_holomorphic X).2.1
  have hcont_f : Continuous (fun v : ℝ =>
      ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) := by
    have h1 : Continuous (fun v : ℝ =>
        ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ' : ℂ) + (v : ℂ) * Complex.I)) := by
      rw [continuous_iff_continuousAt]
      intro v
      have hs1 := ZeroDensityClassIIBridge.vertical_line_ne_one (ne_of_lt hσ_hi) v
      have hAt := (hdiffOn.differentiableAt (isOpen_ne.mem_nhds hs1)).continuousAt
      have hmap : ContinuousAt (fun t : ℝ => (σ' : ℂ) + (t : ℂ) * Complex.I) v :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      exact hAt.comp (f := fun t : ℝ => (σ' : ℂ) + (t : ℂ) * Complex.I) hmap
    exact (continuous_norm.comp h1).pow 2
  have hcont_Q : Continuous (fun v : ℝ =>
      ‖ZeroDensityEstimate.dirichletPoly (K * X)
        (ZeroDensityMeanSquareBridge.truncConvCoeff X K) σ' v‖ ^ 2) :=
    (continuous_norm.comp (dirichletPoly_continuous_v0182 (K * X)
      (ZeroDensityMeanSquareBridge.truncConvCoeff X K) σ')).pow 2
  have hcont_tail : Continuous (fun v : ℝ =>
      ‖riemannZeta ((σ' : ℂ) + (v : ℂ) * Complex.I) -
        ZeroDensityMeanSquareBridge.zetaPartialSum K ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) := by
    have hzeta : Continuous (fun v : ℝ => riemannZeta ((σ' : ℂ) + (v : ℂ) * Complex.I)) := by
      rw [continuous_iff_continuousAt]
      intro v
      have hs1 := ZeroDensityClassIIBridge.vertical_line_ne_one (ne_of_lt hσ_hi) v
      have hAt := (differentiableAt_riemannZeta hs1).continuousAt
      have hmap : ContinuousAt (fun t : ℝ => (σ' : ℂ) + (t : ℂ) * Complex.I) v :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      exact hAt.comp (f := fun t : ℝ => (σ' : ℂ) + (t : ℂ) * Complex.I) hmap
    exact (continuous_norm.comp (hzeta.sub (zetaPartialSum_continuous_v0182 K σ'))).pow 2
  have hi_f : IntervalIntegrable (fun v : ℝ =>
      ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2)
      MeasureTheory.volume a b := hcont_f.intervalIntegrable a b
  have hi_Q : IntervalIntegrable (fun v : ℝ =>
      2 * ‖ZeroDensityEstimate.dirichletPoly (K * X)
        (ZeroDensityMeanSquareBridge.truncConvCoeff X K) σ' v‖ ^ 2)
      MeasureTheory.volume a b := (continuous_const.mul hcont_Q).intervalIntegrable a b
  have hi_T : IntervalIntegrable (fun v : ℝ =>
      2 * B ^ 2 * ‖riemannZeta ((σ' : ℂ) + (v : ℂ) * Complex.I) -
        ZeroDensityMeanSquareBridge.zetaPartialSum K ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2)
      MeasureTheory.volume a b := (continuous_const.mul hcont_tail).intervalIntegrable a b
  have hint_mono := intervalIntegral.integral_mono_on hab hi_f (hi_Q.add hi_T) hpt
  rw [intervalIntegral.integral_add (μ := MeasureTheory.volume) hi_Q hi_T,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_mono
  -- Apply Montgomery–Vaughan to `Q_{X,K}`
  have hmv_Q := ZeroDensityEstimate.dirichletPoly_mean_value_on_interval
    (K * X) (ZeroDensityMeanSquareBridge.truncConvCoeff X K) σ' a b hKX hab
  have hcoeff_Q :
      (∑ n ∈ Finset.Icc 1 (K * X),
        ‖ZeroDensityMeanSquareBridge.truncConvCoeff X K n‖ ^ 2 * (n : ℝ) ^ (-2 * σ')) ≤
        (X : ℝ) ^ (1 - 2 * σ') * (1 + Real.log ((K * X : ℕ) : ℝ)) ^ 4 := by
    have hstep1 :
        (∑ n ∈ Finset.Icc 1 (K * X),
          ‖ZeroDensityMeanSquareBridge.truncConvCoeff X K n‖ ^ 2 * (n : ℝ) ^ (-2 * σ')) ≤
          (X : ℝ) ^ (1 - 2 * σ') *
            ∑ n ∈ Finset.Icc 1 (K * X), (n.divisors.card : ℝ) ^ 2 / (n : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      by_cases hnX : n ≤ X
      · rw [ZeroDensityMeanSquareBridge.truncConvCoeff_vanish hXK hnX, norm_zero,
            zero_pow (by norm_num), zero_mul]
        exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _)
          (div_nonneg (sq_nonneg _) (Nat.cast_nonneg n))
      · have hX_lt_n : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : X ≤ n)
        have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hrpow_le : (n : ℝ) ^ (1 - 2 * σ') ≤ (X : ℝ) ^ (1 - 2 * σ') :=
          Real.rpow_le_rpow_of_nonpos hX_pos hX_lt_n (by linarith)
        have hsplit_rpow : (n : ℝ) ^ (-2 * σ') = (n : ℝ) ^ (1 - 2 * σ') / (n : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
          congr 1; ring
        have hd_le : ‖ZeroDensityMeanSquareBridge.truncConvCoeff X K n‖ ^ 2 ≤
            (n.divisors.card : ℝ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            (ZeroDensityMeanSquareBridge.norm_truncConvCoeff_le_divisors X K n) 2
        rw [hsplit_rpow]
        calc ‖ZeroDensityMeanSquareBridge.truncConvCoeff X K n‖ ^ 2 *
              ((n : ℝ) ^ (1 - 2 * σ') / (n : ℝ))
            ≤ (n.divisors.card : ℝ) ^ 2 * ((n : ℝ) ^ (1 - 2 * σ') / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hd_le (div_nonneg (Real.rpow_nonneg hn_pos.le _) hn_pos.le)
          _ ≤ (n.divisors.card : ℝ) ^ 2 * ((X : ℝ) ^ (1 - 2 * σ') / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hrpow_le hn_pos.le) (sq_nonneg _)
          _ = (X : ℝ) ^ (1 - 2 * σ') * ((n.divisors.card : ℝ) ^ 2 / (n : ℝ)) := by ring
    exact le_trans hstep1 (mul_le_mul_of_nonneg_left
      (ZeroDensityDivisorMomentBridge.sum_divisor_sq_div_nat_le hKX)
      (Real.rpow_nonneg (Nat.cast_nonneg X) _))
  have hKX_len_nn : 0 ≤ (b - a) + 4 * ((K * X : ℕ) : ℝ) * (1 + Real.log ((K * X : ℕ) : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log ((K * X : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hKX)
    nlinarith
  have hQ_final :
      (∫ v in a..b, ‖ZeroDensityEstimate.dirichletPoly (K * X)
        (ZeroDensityMeanSquareBridge.truncConvCoeff X K) σ' v‖ ^ 2) ≤
        ((b - a) + 4 * ((K * X : ℕ) : ℝ) * (1 + Real.log ((K * X : ℕ) : ℝ))) *
          ((X : ℝ) ^ (1 - 2 * σ') * (1 + Real.log ((K * X : ℕ) : ℝ)) ^ 4) :=
    le_trans hmv_Q (mul_le_mul_of_nonneg_left hcoeff_Q hKX_len_nn)
  have hT_final :
      2 * B ^ 2 * (∫ v in a..b,
        ‖riemannZeta ((σ' : ℂ) + (v : ℂ) * Complex.I) -
          ZeroDensityMeanSquareBridge.zetaPartialSum K ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) ≤
        2 * B ^ 2 * A :=
    mul_le_mul_of_nonneg_left hAFE (by positivity)
  linarith

/-! ### Part 3: Sub-Linear Exponent `1 - (2σ - 1)² / 2 < 1` on Mathlib's `riemannZeta` -/

/-- The `v0.182.0` sub-linear zero-density exponent `E(σ) = 1 - (2σ - 1)² / 2`. -/
noncomputable def sublinearExponent (σ : ℝ) : ℝ :=
  1 - (2 * σ - 1) ^ 2 / 2

/-- **Strict Sub-Linearity Certificate**: `sublinearExponent σ < 1` for every `1/2 < σ < 1`. -/
theorem sublinearExponent_lt_one {σ : ℝ} (hσ_lo : (1 : ℝ) / 2 < σ) :
    sublinearExponent σ < 1 := by
  unfold sublinearExponent
  nlinarith

/-- Explicit closed-form constant for the `v0.182.0` sub-linear zero-density bound. -/
noncomputable def sublinearAFEConst (σ C_AFE : ℝ) : ℝ :=
  9600 + (28 + 8 / (ZeroDensityUnconditionalExplicitBridge.collarRadius σ) ^ 2) *
    (5120 + 128 * C_AFE /
      (1 - (σ + ZeroDensityUnconditionalExplicitBridge.collarRadius σ)) ^ 2)

private theorem strip_L2_term1_bound_v0182
    {K X N : ℕ} {σ σ' T r : ℝ}
    (hT : (3 : ℝ) ≤ T) (hX_ge4 : (4 : ℝ) ≤ (X : ℝ)) (hX_le_T : (X : ℝ) ≤ T)
    (hKX1 : 1 ≤ K * X) (hKX_le_T : ((K * X : ℕ) : ℝ) ≤ T)
    (hlogN_gt1 : 1 < Real.log (N : ℝ)) (hlogT_gt1 : 1 < Real.log T)
    (hlogKX_le : Real.log ((K * X : ℕ) : ℝ) ≤ Real.log T)
    (hr_pos : 0 < r) (hr_half : r < (1 : ℝ) / 2)
    (hσ'_lo : σ - r ≤ σ') (hT2r_le8 : T ^ (2 * r) ≤ 8)
    (hX_inv_bd : (X : ℝ) ^ (1 - 2 * σ) ≤ 2 * T ^ (-((2 * σ - 1) ^ 2 / 2)))
    (hT_sub_eq : T * T ^ (-((2 * σ - 1) ^ 2 / 2)) = T ^ (sublinearExponent σ)) :
    2 * ((T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r)) +
          4 * ((K * X : ℕ) : ℝ) * (1 + Real.log ((K * X : ℕ) : ℝ))) *
        ((X : ℝ) ^ (1 - 2 * σ') * (1 + Real.log ((K * X : ℕ) : ℝ)) ^ 4) ≤
      5120 * T ^ (sublinearExponent σ) * (Real.log T) ^ (5 : ℕ) := by
  have hT_nn : (0 : ℝ) ≤ T := by linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogKX_nn : 0 ≤ Real.log ((K * X : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hKX1)
  have hδ_le1 : 1 / Real.log (N : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hlen : (T + 1 / Real.log (N : ℝ) + r) - (-(1 / Real.log (N : ℝ)) - r) ≤ 2 * T := by
    linarith
  have hlogKX1 : 1 + Real.log ((K * X : ℕ) : ℝ) ≤ 2 * Real.log T := by linarith
  have hfac1 :
      (T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r)) +
          4 * ((K * X : ℕ) : ℝ) * (1 + Real.log ((K * X : ℕ) : ℝ)) ≤
        10 * T * Real.log T := by
    have hKXlog : ((K * X : ℕ) : ℝ) * (1 + Real.log ((K * X : ℕ) : ℝ)) ≤ T * (2 * Real.log T) :=
      mul_le_mul hKX_le_T hlogKX1 (by linarith) hT_nn
    have h2T : 2 * T ≤ 2 * T * Real.log T := by
      calc 2 * T = 2 * T * 1 := (mul_one _).symm
        _ ≤ 2 * T * Real.log T := mul_le_mul_of_nonneg_left hlogT_gt1.le (by linarith)
    linarith [show T * (2 * Real.log T) = 2 * T * Real.log T by ring]
  have hfac2 : (1 + Real.log ((K * X : ℕ) : ℝ)) ^ 4 ≤ 16 * (Real.log T) ^ 4 := by
    have hpow : (1 + Real.log ((K * X : ℕ) : ℝ)) ^ 4 ≤ (2 * Real.log T) ^ 4 :=
      pow_le_pow_left₀ (by linarith) hlogKX1 4
    linarith [show (2 * Real.log T) ^ 4 = 16 * (Real.log T) ^ 4 by ring]
  have hX_pow_bd : (X : ℝ) ^ (1 - 2 * σ') ≤ 16 * T ^ (-((2 * σ - 1) ^ 2 / 2)) := by
    have h1 : (X : ℝ) ^ (1 - 2 * σ') ≤ (X : ℝ) ^ (1 - 2 * (σ - r)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hsplit : (X : ℝ) ^ (1 - 2 * (σ - r)) = (X : ℝ) ^ (1 - 2 * σ) * (X : ℝ) ^ (2 * r) := by
      rw [← Real.rpow_add hX_pos]; congr 1; ring
    have hX2r : (X : ℝ) ^ (2 * r) ≤ 8 :=
      le_trans (Real.rpow_le_rpow hX_pos.le hX_le_T (by linarith)) hT2r_le8
    have hmul := mul_le_mul hX_inv_bd hX2r (Real.rpow_nonneg hX_pos.le _) (by positivity)
    rw [hsplit] at h1
    linarith
  have hA : (X : ℝ) ^ (1 - 2 * σ') * (1 + Real.log ((K * X : ℕ) : ℝ)) ^ 4 ≤
      (16 * T ^ (-((2 * σ - 1) ^ 2 / 2))) * (16 * (Real.log T) ^ 4) :=
    mul_le_mul hX_pow_bd hfac2 (pow_nonneg (by linarith) 4) (by positivity)
  have hB :
      2 * ((T + 1 / Real.log (N : ℝ) + r - (-(1 / Real.log (N : ℝ)) - r)) +
            4 * ((K * X : ℕ) : ℝ) * (1 + Real.log ((K * X : ℕ) : ℝ))) *
          ((X : ℝ) ^ (1 - 2 * σ') * (1 + Real.log ((K * X : ℕ) : ℝ)) ^ 4) ≤
        2 * (10 * T * Real.log T) *
          ((16 * T ^ (-((2 * σ - 1) ^ 2 / 2))) * (16 * (Real.log T) ^ 4)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hfac1 (by norm_num : (0 : ℝ) ≤ 2)) hA
      (mul_nonneg (Real.rpow_nonneg hX_pos.le _) (pow_nonneg (by linarith) 4))
      (by positivity)
  have heq :
      2 * (10 * T * Real.log T) *
        ((16 * T ^ (-((2 * σ - 1) ^ 2 / 2))) * (16 * (Real.log T) ^ 4)) =
      5120 * (T * T ^ (-((2 * σ - 1) ^ 2 / 2))) * (Real.log T) ^ (5 : ℕ) := by ring
  rw [heq, hT_sub_eq] at hB
  exact hB

private theorem strip_L2_term2_bound_v0182
    {X : ℕ} {σ σ' T C_AFE r r0 : ℝ}
    (_hσ_hi : σ < 1) (_hT : (3 : ℝ) ≤ T) (hC : 0 ≤ C_AFE)
    (hX_ge4 : (4 : ℝ) ≤ (X : ℝ)) (hX_le : (X : ℝ) ≤ T ^ (σ - (1 : ℝ) / 2))
    (hX_le_T : (X : ℝ) ≤ T) (hlogT_gt1 : 1 < Real.log T)
    (hr_pos : 0 < r) (hr_le_r0 : r ≤ r0) (hr0_hi : r0 < 1 - σ)
    (hσ'_lo : σ - r ≤ σ') (hσ'_hi : σ' ≤ σ + r)
    (hT2r_le8 : T ^ (2 * r) ≤ 8) :
    2 * ((X : ℝ) ^ (1 - σ') / (1 - σ')) ^ 2 *
      (C_AFE * T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ)) ≤
    128 * C_AFE / (1 - (σ + r0)) ^ 2 * T ^ (sublinearExponent σ) * (Real.log T) ^ (5 : ℕ) := by
  have hT_nn : (0 : ℝ) ≤ T := by linarith
  have hT_pos : (0 : ℝ) < T := by linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hX_sq_bd :
      ((X : ℝ) ^ (1 - σ')) ^ 2 ≤ 8 * T ^ ((σ - (1 : ℝ) / 2) * (2 - 2 * σ)) := by
    have hsq_eq : ((X : ℝ) ^ (1 - σ')) ^ 2 = (X : ℝ) ^ (2 - 2 * σ') := by
      rw [← Real.rpow_natCast ((X : ℝ) ^ (1 - σ')) 2, ← Real.rpow_mul hX_pos.le]
      congr 1; norm_num; ring
    rw [hsq_eq]
    have h1 : (X : ℝ) ^ (2 - 2 * σ') ≤ (X : ℝ) ^ (2 - 2 * (σ - r)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hsplit : (X : ℝ) ^ (2 - 2 * (σ - r)) = (X : ℝ) ^ (2 - 2 * σ) * (X : ℝ) ^ (2 * r) := by
      rw [← Real.rpow_add hX_pos]; congr 1; ring
    have hX2s : (X : ℝ) ^ (2 - 2 * σ) ≤ T ^ ((σ - (1 : ℝ) / 2) * (2 - 2 * σ)) := by
      calc (X : ℝ) ^ (2 - 2 * σ)
          ≤ (T ^ (σ - (1 : ℝ) / 2)) ^ (2 - 2 * σ) :=
            Real.rpow_le_rpow hX_pos.le hX_le (by linarith)
        _ = T ^ ((σ - (1 : ℝ) / 2) * (2 - 2 * σ)) := (Real.rpow_mul hT_nn _ _).symm
    have hX2r : (X : ℝ) ^ (2 * r) ≤ 8 :=
      le_trans (Real.rpow_le_rpow hX_pos.le hX_le_T (by linarith)) hT2r_le8
    rw [hsplit] at h1
    have hmul := mul_le_mul hX2s hX2r (Real.rpow_nonneg hX_pos.le _) (Real.rpow_nonneg hT_nn _)
    linarith
  have hT_afe_bd : T ^ ((3 : ℝ) / 2 - σ') ≤ 8 * T ^ ((3 : ℝ) / 2 - σ) := by
    have h1 : T ^ ((3 : ℝ) / 2 - σ') ≤ T ^ ((3 : ℝ) / 2 - (σ - r)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hsplit : T ^ ((3 : ℝ) / 2 - (σ - r)) = T ^ ((3 : ℝ) / 2 - σ) * T ^ r := by
      rw [← Real.rpow_add hT_pos]; congr 1; ring
    have hTr : T ^ r ≤ 8 :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : r ≤ 2 * r)) hT2r_le8
    rw [hsplit] at h1
    have hmul := mul_le_mul_of_nonneg_left hTr (Real.rpow_nonneg hT_nn ((3 : ℝ) / 2 - σ))
    linarith
  have hden_le : 1 / (1 - σ') ^ 2 ≤ 1 / (1 - (σ + r0)) ^ 2 := by
    have hpos1 : 0 < 1 - (σ + r0) := by linarith
    have hle1 : 1 - (σ + r0) ≤ 1 - σ' := by linarith
    have hsq : (1 - (σ + r0)) ^ 2 ≤ (1 - σ') ^ 2 := pow_le_pow_left₀ hpos1.le hle1 2
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hpos1 2) hsq
  have hcomb_exp :
      T ^ ((σ - (1 : ℝ) / 2) * (2 - 2 * σ)) * T ^ ((3 : ℝ) / 2 - σ) =
        T ^ (sublinearExponent σ) := by
    unfold sublinearExponent
    rw [← Real.rpow_add hT_pos]
    congr 1; ring
  rw [div_pow]
  have h1 :
      ((X : ℝ) ^ (1 - σ')) ^ 2 / (1 - σ') ^ 2 ≤
        8 * T ^ ((σ - (1 : ℝ) / 2) * (2 - 2 * σ)) / (1 - (σ + r0)) ^ 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have hinv : ((1 - σ') ^ 2)⁻¹ ≤ ((1 - (σ + r0)) ^ 2)⁻¹ := by
      simpa [one_div] using hden_le
    exact mul_le_mul hX_sq_bd hinv
      (inv_nonneg.mpr (sq_nonneg _))
      (mul_nonneg (by norm_num) (Real.rpow_nonneg hT_nn _))
  have hlog5_nn : (0 : ℝ) ≤ (Real.log T) ^ (5 : ℕ) := pow_nonneg (by linarith) 5
  have h2 :
      C_AFE * T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ) ≤
        C_AFE * (8 * T ^ ((3 : ℝ) / 2 - σ)) * (Real.log T) ^ (5 : ℕ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_afe_bd hC) hlog5_nn
  have h1_mul :
      2 * (((X : ℝ) ^ (1 - σ')) ^ 2 / (1 - σ') ^ 2) ≤
        2 * (8 * T ^ ((σ - (1 : ℝ) / 2) * (2 - 2 * σ)) / (1 - (σ + r0)) ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (by norm_num)
  have h2_nn : (0 : ℝ) ≤ C_AFE * T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ) :=
    mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hT_nn _)) hlog5_nn
  have h1_nn : (0 : ℝ) ≤ 2 * (8 * T ^ ((σ - (1 : ℝ) / 2) * (2 - 2 * σ)) / (1 - (σ + r0)) ^ 2) :=
    mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hT_nn _)) (sq_nonneg _))
  have hmul := mul_le_mul h1_mul h2 h2_nn h1_nn
  have hrew :
      2 * (8 * T ^ ((σ - (1 : ℝ) / 2) * (2 - 2 * σ)) / (1 - (σ + r0)) ^ 2) *
        (C_AFE * (8 * T ^ ((3 : ℝ) / 2 - σ)) * (Real.log T) ^ (5 : ℕ)) =
      128 * C_AFE / (1 - (σ + r0)) ^ 2 *
        (T ^ ((σ - (1 : ℝ) / 2) * (2 - 2 * σ)) * T ^ ((3 : ℝ) / 2 - σ)) *
        (Real.log T) ^ (5 : ℕ) := by ring
  rw [hrew, hcomb_exp] at hmul
  exact hmul

private theorem prefactor_bound_v0182
    {N : ℕ} {σ T : ℝ}
    (hr0_pos : 0 < ZeroDensityUnconditionalExplicitBridge.collarRadius σ)
    (hlogN_gt1 : 1 < Real.log (N : ℝ))
    (hlogN_le_logT : Real.log (N : ℝ) ≤ Real.log T)
    (hlogT_gt1 : 1 < Real.log T)
    (hlogT_le_2logN : Real.log T ≤ 2 * Real.log (N : ℝ)) :
    12 * Real.log (N : ℝ) +
      8 / ((ZeroDensitySharpExponentBridge.sharpCollarRadius σ T) ^ 2 * Real.log (N : ℝ)) ≤
      (28 + 8 / (ZeroDensityUnconditionalExplicitBridge.collarRadius σ) ^ 2) * Real.log T := by
  set r0 : ℝ := ZeroDensityUnconditionalExplicitBridge.collarRadius σ
  rw [add_mul]
  unfold ZeroDensitySharpExponentBridge.sharpCollarRadius
  rcases le_total r0 (1 / Real.log T) with hle | hle
  · rw [min_eq_left hle]
    have h1 : 8 / (r0 ^ 2 * Real.log (N : ℝ)) ≤ 8 / r0 ^ 2 := by
      have hden : r0 ^ 2 ≤ r0 ^ 2 * Real.log (N : ℝ) := by
        calc r0 ^ 2 = r0 ^ 2 * 1 := (mul_one _).symm
          _ ≤ r0 ^ 2 * Real.log (N : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r0)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    have h2 : 8 / r0 ^ 2 ≤ (8 / r0 ^ 2) * Real.log T := by
      calc 8 / r0 ^ 2 = (8 / r0 ^ 2) * 1 := (mul_one _).symm
        _ ≤ (8 / r0 ^ 2) * Real.log T := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · rw [min_eq_right hle]
    have hterm : 8 / ((1 / Real.log T) ^ 2 * Real.log (N : ℝ)) ≤ 16 * Real.log T := by
      have hlogT_ne : Real.log T ≠ 0 := ne_of_gt (by linarith)
      have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
      have hrew : 8 / ((1 / Real.log T) ^ 2 * Real.log (N : ℝ)) =
          8 * (Real.log T) ^ 2 / Real.log (N : ℝ) := by field_simp
      rw [hrew, div_le_iff₀ hlogN_pos]
      calc 8 * (Real.log T) ^ 2
          = 8 * Real.log T * Real.log T := by ring
        _ ≤ 8 * Real.log T * (2 * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogT_le_2logN (by linarith)
        _ = 16 * Real.log T * Real.log (N : ℝ) := by ring
    have hr0_nn : 0 ≤ (8 / r0 ^ 2) * Real.log T := by positivity
    linarith

/-- **Sub-Linear Zero-Density Theorem from `√T`-AFE Tail Energy (`v0.182.0`)**:
    Instantiating `K = ⌊√T⌋`, `X = ⌊T^(σ - 1/2)⌋`, `N = ⌊T⌋`, and
    `r = sharpCollarRadius σ T` breaks the trivial `T¹` barrier across the entire
    half-strip `1/2 < σ < 1`:
      `|S| ≤ sublinearAFEConst σ C_AFE * T ^ (1 - (2 * σ - 1) ^ 2 / 2) * (Real.log T) ^ 6`. -/
theorem zero_density_riemannZeta_sublinear_from_AFE_v0182 {σ T C_AFE : ℝ} (S : Finset ℝ)
    (hσ_lo : (1 : ℝ) / 2 < σ) (hσ_hi : σ < 1)
    (hT : (3 : ℝ) ≤ T) (hT_X : (4 : ℝ) ≤ T ^ (σ - (1 : ℝ) / 2)) (hC : 0 ≤ C_AFE)
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 4 / Real.log T ≤ |x - y|)
    (hzero : ∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hAFE : ∀ σ' : ℝ,
      σ - ZeroDensitySharpExponentBridge.sharpCollarRadius σ T ≤ σ' →
      σ' ≤ σ + ZeroDensitySharpExponentBridge.sharpCollarRadius σ T →
      (∫ v in (-(1 / Real.log (Nat.floor T : ℝ)) -
                ZeroDensitySharpExponentBridge.sharpCollarRadius σ T)..
              (T + 1 / Real.log (Nat.floor T : ℝ) +
                ZeroDensitySharpExponentBridge.sharpCollarRadius σ T),
        ‖riemannZeta ((σ' : ℂ) + (v : ℂ) * Complex.I) -
          ZeroDensityMeanSquareBridge.zetaPartialSum (Nat.floor (Real.sqrt T))
            ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) ≤
        C_AFE * T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ)) :
    (S.card : ℝ) ≤
      sublinearAFEConst σ C_AFE * T ^ (sublinearExponent σ) * (Real.log T) ^ (6 : ℕ) := by
  set N : ℕ := Nat.floor T
  set K : ℕ := Nat.floor (Real.sqrt T)
  set X : ℕ := Nat.floor (T ^ (σ - (1 : ℝ) / 2))
  set r : ℝ := ZeroDensitySharpExponentBridge.sharpCollarRadius σ T
  set r0 : ℝ := ZeroDensityUnconditionalExplicitBridge.collarRadius σ
  have hT_nn : (0 : ℝ) ≤ T := by linarith
  have hT_pos : (0 : ℝ) < T := by linarith
  have h3_cast : ((3 : ℕ) : ℝ) ≤ T := by norm_num; linarith
  have hN3 : 3 ≤ N := Nat.le_floor h3_cast
  have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hNT : (N : ℝ) ≤ T := Nat.floor_le hT_nn
  have hTN1 : T < (N : ℝ) + 1 := Nat.lt_floor_add_one T
  have hT_le_Nsq : T ≤ (N : ℝ) ^ 2 := by nlinarith
  have h4_cast : ((4 : ℕ) : ℝ) ≤ T ^ (σ - (1 : ℝ) / 2) := by norm_num; linarith
  have hX4 : 4 ≤ X := Nat.le_floor h4_cast
  have hX1 : 1 ≤ X := by omega
  have hX_ge4 : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX4
  have hX_le : (X : ℝ) ≤ T ^ (σ - (1 : ℝ) / 2) :=
    Nat.floor_le (Real.rpow_nonneg hT_nn _)
  have hX_lt : T ^ (σ - (1 : ℝ) / 2) < (X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hX_half : T ^ (σ - (1 : ℝ) / 2) / 2 ≤ (X : ℝ) := by linarith
  have hT_rpow_le_sqrt : T ^ (σ - (1 : ℝ) / 2) ≤ Real.sqrt T := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hXK : X ≤ K := Nat.floor_mono hT_rpow_le_sqrt
  have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt T := Nat.floor_le (Real.sqrt_nonneg T)
  have hsqrt_le_T : Real.sqrt T ≤ T := by
    rw [Real.sqrt_le_left hT_nn]
    nlinarith
  have hKN : K ≤ N := Nat.floor_mono hsqrt_le_T
  have hXN : X ≤ N := le_trans hXK hKN
  have hK1 : 1 ≤ K := le_trans hX1 hXK
  have hKX1 : 1 ≤ K * X := Nat.mul_le_mul hK1 hX1
  -- Crucial `√T` product bound: `K * X ≤ T^σ ≤ T`
  have hKX_le_T : ((K * X : ℕ) : ℝ) ≤ T := by
    push_cast
    have hmul : (K : ℝ) * (X : ℝ) ≤ Real.sqrt T * T ^ (σ - (1 : ℝ) / 2) :=
      mul_le_mul hK_le_sqrt hX_le (by linarith) (Real.sqrt_nonneg T)
    have hcomb : Real.sqrt T * T ^ (σ - (1 : ℝ) / 2) = T ^ σ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT_pos]
      congr 1; ring
    have hTσ : T ^ σ ≤ T := by
      calc T ^ σ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = T := Real.rpow_one T
    linarith
  have hX_le_T : (X : ℝ) ≤ T := le_trans hX_le (le_trans hT_rpow_le_sqrt hsqrt_le_T)
  -- Log inequalities
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have h3 : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h3 hN_ge3)
    rwa [Real.log_exp] at hlog
  have hlogN_le_logT : Real.log (N : ℝ) ≤ Real.log T := Real.log_le_log (by linarith) hNT
  have hlogT_gt1 : 1 < Real.log T := lt_of_lt_of_le hlogN_gt1 hlogN_le_logT
  have hlogT_le_2logN : Real.log T ≤ 2 * Real.log (N : ℝ) := by
    have h1 : Real.log T ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log (by linarith) hT_le_Nsq
    rw [Real.log_pow] at h1
    simpa using h1
  have hlogKX_le : Real.log ((K * X : ℕ) : ℝ) ≤ Real.log T :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < K * X)) hKX_le_T
  have hsep_N : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 / Real.log (N : ℝ) ≤ |x - y| := by
    intro x hx y hy hxy
    have hle : 2 / Real.log (N : ℝ) ≤ 4 / Real.log T := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    exact le_trans hle (hsep x hx y hy hxy)
  -- Collar radius properties
  have hr_pos : 0 < r := ZeroDensitySharpExponentBridge.sharpCollarRadius_pos hσ_lo hσ_hi hT
  have hr0_pos : 0 < r0 := ZeroDensityUnconditionalExplicitBridge.collarRadius_pos hσ_lo hσ_hi
  have hr_le_r0 : r ≤ r0 := ZeroDensitySharpExponentBridge.sharpCollarRadius_le_collar σ T
  have hr_lo : r ≤ σ - (1 : ℝ) / 2 := ZeroDensitySharpExponentBridge.sharpCollarRadius_le_left hσ_lo
  have hr_hi : r < 1 - σ := ZeroDensitySharpExponentBridge.sharpCollarRadius_lt_right hσ_hi
  have hr_half : r < (1 : ℝ) / 2 := ZeroDensitySharpExponentBridge.sharpCollarRadius_lt_half hσ_lo hσ_hi
  have hr0_hi : r0 < 1 - σ := ZeroDensityUnconditionalExplicitBridge.collarRadius_lt_right hσ_hi
  have hT2r_le8 : T ^ (2 * r) ≤ 8 :=
    ZeroDensitySharpExponentBridge.rpow_two_sharpCollarRadius_le_eight hT
  -- Key `X` power bounds
  have hX_inv_bd : (X : ℝ) ^ (1 - 2 * σ) ≤ 2 * T ^ (-((2 * σ - 1) ^ 2 / 2)) := by
    have hhalf_pos : (0 : ℝ) < T ^ (σ - (1 : ℝ) / 2) / 2 := by positivity
    have h1 : (X : ℝ) ^ (1 - 2 * σ) ≤ (T ^ (σ - (1 : ℝ) / 2) / 2) ^ (1 - 2 * σ) :=
      Real.rpow_le_rpow_of_nonpos hhalf_pos hX_half (by linarith)
    have hdiv : (T ^ (σ - (1 : ℝ) / 2) / 2) ^ (1 - 2 * σ) =
        (2 : ℝ) ^ (2 * σ - 1) * (T ^ (σ - (1 : ℝ) / 2)) ^ (1 - 2 * σ) := by
      rw [Real.div_rpow (Real.rpow_nonneg hT_nn _) (by norm_num : (0 : ℝ) ≤ 2),
          div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [show -(1 - 2 * σ) = 2 * σ - 1 by ring, mul_comm]
    have h2pow : (2 : ℝ) ^ (2 * σ - 1) ≤ 2 := by
      calc (2 : ℝ) ^ (2 * σ - 1) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have hTmul : (T ^ (σ - (1 : ℝ) / 2)) ^ (1 - 2 * σ) = T ^ (-((2 * σ - 1) ^ 2 / 2)) := by
      rw [← Real.rpow_mul hT_nn]
      congr 1; ring
    rw [hdiv, hTmul] at h1
    calc (X : ℝ) ^ (1 - 2 * σ)
        ≤ (2 : ℝ) ^ (2 * σ - 1) * T ^ (-((2 * σ - 1) ^ 2 / 2)) := h1
      _ ≤ 2 * T ^ (-((2 * σ - 1) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hT_nn _)
  have hT_sub_eq : T * T ^ (-((2 * σ - 1) ^ 2 / 2)) = T ^ (sublinearExponent σ) := by
    unfold sublinearExponent
    rw [mul_comm, ← Real.rpow_add_one (ne_of_gt hT_pos)]
    congr 1; ring
  -- Vertical `L²` strip bound `M` for `ZeroDensityCauchyL2Bridge`
  set M_strip : ℝ :=
    (5120 + 128 * C_AFE / (1 - (σ + r0)) ^ 2) * T ^ (sublinearExponent σ) * (Real.log T) ^ (5 : ℕ)
  have hM_strip : ∀ σ' : ℝ, σ - r ≤ σ' → σ' ≤ σ + r →
      (∫ v in (-(1 / Real.log (N : ℝ)) - r)..(T + 1 / Real.log (N : ℝ) + r),
        ‖ZeroDensityMollifierBridge.mollifiedZetaRemainder X ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) ≤
      M_strip := by
    intro σ' hσ'_lo hσ'_hi
    have hab : -(1 / Real.log (N : ℝ)) - r ≤ T + 1 / Real.log (N : ℝ) + r := by
      have : 0 < 1 / Real.log (N : ℝ) := div_pos one_pos (by linarith)
      linarith
    have hred := mollifiedZetaRemainder_vertical_L2_from_AFE_le hX1 hXK
      (by linarith : (1 : ℝ) / 2 ≤ σ') (by linarith : σ' < 1) hab (hAFE σ' hσ'_lo hσ'_hi)
    have hterm1 := strip_L2_term1_bound_v0182 hT hX_ge4 hX_le_T hKX1 hKX_le_T
      hlogN_gt1 hlogT_gt1 hlogKX_le hr_pos hr_half hσ'_lo hT2r_le8 hX_inv_bd hT_sub_eq
    have hterm2 := strip_L2_term2_bound_v0182 hσ_hi hT hC hX_ge4 hX_le hX_le_T
      hlogT_gt1 hr_pos hr_le_r0 hr0_hi hσ'_lo hσ'_hi hT2r_le8
    dsimp only [M_strip]
    have hsum_eq :
        5120 * T ^ (sublinearExponent σ) * (Real.log T) ^ (5 : ℕ) +
        128 * C_AFE / (1 - (σ + r0)) ^ 2 * T ^ (sublinearExponent σ) * (Real.log T) ^ (5 : ℕ) =
        (5120 + 128 * C_AFE / (1 - (σ + r0)) ^ 2) *
          T ^ (sublinearExponent σ) * (Real.log T) ^ (5 : ℕ) := by ring
    exact le_trans hred (le_trans (add_le_add hterm1 hterm2) (le_of_eq hsum_eq))
  -- Invoke `ZeroDensityCauchyL2Bridge.zero_density_riemannZeta_from_strip_L2_sup`
  have hbase := ZeroDensityCauchyL2Bridge.zero_density_riemannZeta_from_strip_L2_sup
    S hX1 hXN hN3 hNT (le_of_lt hσ_lo) hσ_hi hr_pos hr_hi hsub hsep_N hzero hM_strip
  -- Class I bound
  have hclass1 :
      4800 * T * (X : ℝ) ^ (1 - 2 * σ) * (Real.log T) ^ (6 : ℕ) ≤
        9600 * T ^ (sublinearExponent σ) * (Real.log T) ^ (6 : ℕ) := by
    have h1 := mul_le_mul_of_nonneg_left hX_inv_bd (by positivity : (0 : ℝ) ≤ 4800 * T)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith : (0 : ℝ) ≤ Real.log T) 6)
    have heq : 4800 * T * (2 * T ^ (-((2 * σ - 1) ^ 2 / 2))) * (Real.log T) ^ (6 : ℕ) =
        9600 * (T * T ^ (-((2 * σ - 1) ^ 2 / 2))) * (Real.log T) ^ (6 : ℕ) := by ring
    rw [heq, hT_sub_eq] at h2
    exact h2
  -- Prefactor bound `(12 * log N + 8 / (r^2 * log N)) ≤ (28 + 8 / r0^2) * log T`
  have hpref :
      12 * Real.log (N : ℝ) + 8 / (r ^ 2 * Real.log (N : ℝ)) ≤
        (28 + 8 / r0 ^ 2) * Real.log T :=
    prefactor_bound_v0182 hr0_pos hlogN_gt1 hlogN_le_logT hlogT_gt1 hlogT_le_2logN
  have hM_nn : 0 ≤ M_strip := by
    dsimp only [M_strip]
    have hlog5_nn : 0 ≤ (Real.log T) ^ (5 : ℕ) := pow_nonneg (by linarith) 5
    have hT_rpow_nn : 0 ≤ T ^ (sublinearExponent σ) := Real.rpow_nonneg hT_nn _
    have hc_nn : 0 ≤ 5120 + 128 * C_AFE / (1 - (σ + r0)) ^ 2 :=
      add_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg _))
    exact mul_nonneg (mul_nonneg hc_nn hT_rpow_nn) hlog5_nn
  have hclass2 :
      (12 * Real.log (N : ℝ) + 8 / (r ^ 2 * Real.log (N : ℝ))) * M_strip ≤
        (28 + 8 / r0 ^ 2) * (5120 + 128 * C_AFE / (1 - (σ + r0)) ^ 2) *
          T ^ (sublinearExponent σ) * (Real.log T) ^ (6 : ℕ) := by
    have hmul := mul_le_mul_of_nonneg_right hpref hM_nn
    have hring :
        (28 + 8 / r0 ^ 2) * Real.log T * M_strip =
          (28 + 8 / r0 ^ 2) * (5120 + 128 * C_AFE / (1 - (σ + r0)) ^ 2) *
            T ^ (sublinearExponent σ) * (Real.log T) ^ (6 : ℕ) := by
      dsimp only [M_strip]; ring
    rwa [hring] at hmul
  unfold sublinearAFEConst
  have hfinal_ring :
      9600 * T ^ (sublinearExponent σ) * (Real.log T) ^ (6 : ℕ) +
      (28 + 8 / r0 ^ 2) * (5120 + 128 * C_AFE / (1 - (σ + r0)) ^ 2) *
        T ^ (sublinearExponent σ) * (Real.log T) ^ (6 : ℕ) =
      (9600 + (28 + 8 / r0 ^ 2) * (5120 + 128 * C_AFE / (1 - (σ + r0)) ^ 2)) *
        T ^ (sublinearExponent σ) * (Real.log T) ^ (6 : ℕ) := by ring
  exact le_trans hbase (le_trans (add_le_add hclass1 hclass2) (le_of_eq hfinal_ring))

/-- **Master Theorem (`zero_density_sublinear_afe_master_v0182`)**:
    Packages the complete `v0.182.0` sub-linear zero-density bridge on Mathlib's
    `riemannZeta` breaking the trivial `T¹` barrier across all `1/2 < σ < 1`. -/
theorem zero_density_sublinear_afe_master_v0182 :
    (∀ {σ : ℝ}, (1 : ℝ) / 2 < σ → sublinearExponent σ < 1) ∧
    (∀ {X : ℕ} {σ' v : ℝ}, 0 < σ' → σ' < 1 →
      ‖ZeroDensityMollifierBridge.mobiusMollifier X ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        (X : ℝ) ^ (1 - σ') / (1 - σ')) ∧
    (∀ {σ T C_AFE : ℝ} (S : Finset ℝ),
      (1 : ℝ) / 2 < σ → σ < 1 → (3 : ℝ) ≤ T → (4 : ℝ) ≤ T ^ (σ - (1 : ℝ) / 2) → 0 ≤ C_AFE →
      (∀ t ∈ S, 0 ≤ t ∧ t ≤ T) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 4 / Real.log T ≤ |x - y|) →
      (∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) →
      (∀ σ' : ℝ,
        σ - ZeroDensitySharpExponentBridge.sharpCollarRadius σ T ≤ σ' →
        σ' ≤ σ + ZeroDensitySharpExponentBridge.sharpCollarRadius σ T →
        (∫ v in (-(1 / Real.log (Nat.floor T : ℝ)) -
                  ZeroDensitySharpExponentBridge.sharpCollarRadius σ T)..
                (T + 1 / Real.log (Nat.floor T : ℝ) +
                  ZeroDensitySharpExponentBridge.sharpCollarRadius σ T),
          ‖riemannZeta ((σ' : ℂ) + (v : ℂ) * Complex.I) -
            ZeroDensityMeanSquareBridge.zetaPartialSum (Nat.floor (Real.sqrt T))
              ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) ≤
          C_AFE * T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ)) →
      (S.card : ℝ) ≤
        sublinearAFEConst σ C_AFE * T ^ (sublinearExponent σ) * (Real.log T) ^ (6 : ℕ)) :=
  ⟨fun hlo => sublinearExponent_lt_one hlo,
   fun h0 h1 => norm_mobiusMollifier_le h0 h1,
   fun S hlo hhi hT hTX hC hsub hsep hzero hAFE =>
     zero_density_riemannZeta_sublinear_from_AFE_v0182 S hlo hhi hT hTX hC hsub hsep hzero hAFE⟩

end ZeroDensitySublinearAFEBridge
end CompleteRiemannVerification
end

/-! ### Axiom Verification Checks (`v0.182.0`) -/
#print axioms CompleteRiemannVerification.ZeroDensitySublinearAFEBridge.sum_nat_rpow_neg_le
#print axioms CompleteRiemannVerification.ZeroDensitySublinearAFEBridge.norm_mobiusMollifier_le
#print axioms CompleteRiemannVerification.ZeroDensitySublinearAFEBridge.mollifiedZetaRemainder_vertical_L2_from_AFE_le
#print axioms CompleteRiemannVerification.ZeroDensitySublinearAFEBridge.sublinearExponent_lt_one
#print axioms CompleteRiemannVerification.ZeroDensitySublinearAFEBridge.zero_density_riemannZeta_sublinear_from_AFE_v0182
#print axioms CompleteRiemannVerification.ZeroDensitySublinearAFEBridge.zero_density_sublinear_afe_master_v0182
/-! ============================================================================
    SECTION M: `CompleteRiemannVerification.ZeroDensityUnconditionalSublinearBridge` (`v0.183.0`)
    Unconditional Titchmarsh Theorem 4.11 (`ζ(s) - D_M(s) - M^(1-s)/(s-1) = O(M^(-σ'))`),
    Unconditional `√T`-Length AFE Vertical `L²` Energy Discharge (`hAFE`), and
    100% Unconditional, Zero-Hypothesis Strictly Sub-Linear Zero-Density Bounds
    (`|S| ≤ C_sub(σ) · T^(1 - (2σ - 1)²/2) · (log T)^6`) Directly on Mathlib's `riemannZeta`!
    ============================================================================ -/

namespace CompleteRiemannVerification
namespace ZeroDensityUnconditionalSublinearBridge

open scoped BigOperators
open Filter Topology Complex Real MeasureTheory

/-! ### Part 0: Self-Contained Continuity & Interval-Integral Sum Helpers (`v4.38.0-rc2`) -/

private lemma continuous_sum_real {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  | @insert i s hi ih =>
    have hpt : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hpt]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma continuous_sum_complex {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  | @insert i s hi ih =>
    have hpt : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hpt]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma intervalIntegrable_sum_real {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi ih =>
    have hpt : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [hpt]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma intervalIntegral_sum_real {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ t in a..b, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hpt : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [hpt, Finset.sum_insert hi]
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, IntervalIntegrable (f j) MeasureTheory.volume a b :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (μ := MeasureTheory.volume)
      hfi (intervalIntegrable_sum_real s f a b hfs), ih hfs]

private lemma intervalIntegrable_sum_complex {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi ih =>
    have hpt : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [hpt]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma intervalIntegral_sum_complex {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ t in a..b, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hpt : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [hpt, Finset.sum_insert hi]
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, IntervalIntegrable (f j) MeasureTheory.volume a b :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (μ := MeasureTheory.volume)
      hfi (intervalIntegrable_sum_complex s f a b hfs), ih hfs]

/-! ### Part 1: Elementary `L²([0, 1])` Sawtooth Approximation (Zero Fourier Imports) -/

/-- Finite trigonometric approximation `S_P(u) = -(1/π) ∑_{m=1}^P sin(2πmu)/m`
    to the sawtooth function `B₁(u) = u - 1/2` on `[0, 1]`. -/
noncomputable def sawtoothTrigApprox (P : ℕ) (u : ℝ) : ℝ :=
  -(1 / Real.pi) * ∑ m ∈ Finset.Icc 1 P, Real.sin (2 * Real.pi * (m : ℝ) * u) / (m : ℝ)

private lemma continuous_sawtoothTrigApprox (P : ℕ) : Continuous (sawtoothTrigApprox P) := by
  unfold sawtoothTrigApprox
  refine continuous_const.mul ?_
  exact continuous_sum_real (Finset.Icc 1 P)
    (fun m u => Real.sin (2 * Real.pi * (m : ℝ) * u) / (m : ℝ))
    (fun m _ => (Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const _)

private lemma sin_sub_nat_mul_two_pi (θ : ℝ) (k : ℕ) :
    Real.sin (θ - (k : ℝ) * (2 * Real.pi)) = Real.sin θ := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    have h1 : θ - ((k : ℝ) + 1) * (2 * Real.pi) =
        (θ - (k : ℝ) * (2 * Real.pi)) - 2 * Real.pi := by ring
    rw [h1, Real.sin_sub_two_pi, ih]

private lemma sin_nat_mul_two_pi (k : ℕ) : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    have h1 : ((k : ℝ) + 1) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by ring
    rw [h1, Real.sin_add_two_pi, ih]

private lemma cos_nat_mul_two_pi (k : ℕ) : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    have h1 : ((k : ℝ) + 1) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by ring
    rw [h1, Real.cos_add_two_pi, ih]

private lemma integral_sawtooth_sq :
    ∫ u in (0 : ℝ)..1, (u - 1 / 2) ^ 2 = 1 / 12 := by
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (t - 1 / 2) ^ 3 / 3) ((u - 1 / 2) ^ 2) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 u := by
      simpa using (hasDerivAt_id u).sub_const (1 / 2 : ℝ)
    have h2 := (h1.pow 3).div_const (3 : ℝ)
    convert h2 using 1
    ring
  have hc : Continuous (fun u : ℝ => (u - 1 / 2) ^ 2) :=
    (continuous_id.sub continuous_const).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)]
  norm_num

private lemma integral_sawtooth_mul_sin {m : ℕ} (hm : 1 ≤ m) :
    ∫ u in (0 : ℝ)..1, (u - 1 / 2) * Real.sin (2 * Real.pi * (m : ℝ) * u) =
      -(1 / (2 * Real.pi * (m : ℝ))) := by
  set ω : ℝ := 2 * Real.pi * (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  have hω_pos : 0 < ω := by positivity
  have hω_ne : ω ≠ 0 := hω_pos.ne'
  let F : ℝ → ℝ := fun t =>
    -(t - 1 / 2) * Real.cos (ω * t) / ω + Real.sin (ω * t) / ω ^ 2
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((u - 1 / 2) * Real.sin (ω * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun t : ℝ => ω * t) ω u := by
      simpa using (hasDerivAt_id u).const_mul ω
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (ω * t)) (-Real.sin (ω * u) * ω) u :=
      (Real.hasDerivAt_cos (ω * u)).comp u hlin
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (ω * t)) (Real.cos (ω * u) * ω) u :=
      (Real.hasDerivAt_sin (ω * u)).comp u hlin
    have hsub : HasDerivAt (fun t : ℝ => -(t - 1 / 2)) (-1) u := by
      have h0 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) - t) (0 - 1) u :=
        (hasDerivAt_const u (1 / 2 : ℝ)).sub (hasDerivAt_id u)
      convert h0 using 1
      · ext t; ring
      · ring
    have hF := ((hsub.mul hcos).div_const ω).add (hsin.div_const (ω ^ 2))
    convert hF using 1
    field_simp [hω_ne]
    ring
  have hc : Continuous (fun u : ℝ => (u - 1 / 2) * Real.sin (ω * u)) :=
    (continuous_id.sub continuous_const).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)]
  have hω1 : ω * 1 = (m : ℝ) * (2 * Real.pi) := by simp [ω]; ring
  simp only [F, hω1, mul_zero, Real.cos_zero, Real.sin_zero,
    cos_nat_mul_two_pi, sin_nat_mul_two_pi]
  field_simp [hω_ne]
  ring

private lemma integral_cos_nat_two_pi {k : ℕ} (hk : 1 ≤ k) :
    ∫ u in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * u) = 0 := by
  set ω : ℝ := 2 * Real.pi * (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hk)
  have hω_ne : ω ≠ 0 := (by positivity : 0 < ω).ne'
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Real.sin (ω * t) / ω) (Real.cos (ω * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun t : ℝ => ω * t) ω u := by
      simpa using (hasDerivAt_id u).const_mul ω
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (ω * t)) (Real.cos (ω * u) * ω) u :=
      (Real.hasDerivAt_sin (ω * u)).comp u hlin
    have hdiv : HasDerivAt (fun t : ℝ => Real.sin (ω * t) / ω) (Real.cos (ω * u) * ω / ω) u :=
      hsin.div_const ω
    rw [mul_div_cancel_right₀ _ hω_ne] at hdiv
    exact hdiv
  have hc : Continuous (fun u : ℝ => Real.cos (ω * u)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)]
  have hω1 : ω * 1 = (k : ℝ) * (2 * Real.pi) := by simp [ω]; ring
  simp [hω1, sin_nat_mul_two_pi]

private lemma integral_sin_mul_sin_eq {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∫ u in (0 : ℝ)..1,
      Real.sin (2 * Real.pi * (m : ℝ) * u) * Real.sin (2 * Real.pi * (k : ℝ) * u) =
      if m = k then (1 / 2 : ℝ) else 0 := by
  have hident : ∀ u : ℝ,
      Real.sin (2 * Real.pi * (m : ℝ) * u) * Real.sin (2 * Real.pi * (k : ℝ) * u) =
        (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * ((m : ℝ) - (k : ℝ)) * u) -
          Real.cos (2 * Real.pi * ((m + k : ℕ) : ℝ) * u)) := by
    intro u
    have h1 := Real.cos_sub (2 * Real.pi * (m : ℝ) * u) (2 * Real.pi * (k : ℝ) * u)
    have h2 := Real.cos_add (2 * Real.pi * (m : ℝ) * u) (2 * Real.pi * (k : ℝ) * u)
    have ha : 2 * Real.pi * (m : ℝ) * u - 2 * Real.pi * (k : ℝ) * u =
        2 * Real.pi * ((m : ℝ) - (k : ℝ)) * u := by ring
    have hb : 2 * Real.pi * (m : ℝ) * u + 2 * Real.pi * (k : ℝ) * u =
        2 * Real.pi * ((m + k : ℕ) : ℝ) * u := by push_cast; ring
    rw [ha] at h1
    rw [hb] at h2
    linarith
  simp_rw [hident]
  rw [intervalIntegral.integral_const_mul]
  have hc1 : Continuous (fun u : ℝ => Real.cos (2 * Real.pi * ((m : ℝ) - (k : ℝ)) * u)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hc2 : Continuous (fun u : ℝ => Real.cos (2 * Real.pi * ((m + k : ℕ) : ℝ) * u)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)]
  have hsum_zero : ∫ u in (0 : ℝ)..1, Real.cos (2 * Real.pi * ((m + k : ℕ) : ℝ) * u) = 0 :=
    integral_cos_nat_two_pi (by omega)
  rw [hsum_zero, sub_zero]
  by_cases hmk : m = k
  · subst hmk
    simp
  · simp only [hmk, ↓reduceIte]
    have hdiff_zero :
        ∫ u in (0 : ℝ)..1, Real.cos (2 * Real.pi * ((m : ℝ) - (k : ℝ)) * u) = 0 := by
      rcases lt_or_gt_of_ne hmk with hlt | hgt
      · have hcast : (m : ℝ) - (k : ℝ) = -((k - m : ℕ) : ℝ) := by
          have : (k : ℝ) - (m : ℝ) = ((k - m : ℕ) : ℝ) := by
            exact_mod_cast (Nat.cast_sub (le_of_lt hlt)).symm
          linarith
        have hcos_neg : ∀ u : ℝ,
            Real.cos (2 * Real.pi * ((m : ℝ) - (k : ℝ)) * u) =
              Real.cos (2 * Real.pi * ((k - m : ℕ) : ℝ) * u) := by
          intro u
          rw [hcast]
          have : 2 * Real.pi * -((k - m : ℕ) : ℝ) * u =
              -(2 * Real.pi * ((k - m : ℕ) : ℝ) * u) := by ring
          rw [this, Real.cos_neg]
        simp_rw [hcos_neg]
        exact integral_cos_nat_two_pi (by omega)
      · have hcast : (m : ℝ) - (k : ℝ) = ((m - k : ℕ) : ℝ) := by
          exact_mod_cast (Nat.cast_sub (le_of_lt hgt)).symm
        simp_rw [hcast]
        exact integral_cos_nat_two_pi (by omega)
    rw [hdiff_zero, mul_zero]

private lemma sum_one_div_sq_tail_partial_le (P N : ℕ) (hP : 1 ≤ P) (hN : P + 1 ≤ N) :
    (∑ n ∈ Finset.range N, (1 : ℝ) / (n : ℝ) ^ 2) -
      (∑ m ∈ Finset.Icc 1 P, (1 : ℝ) / (m : ℝ) ^ 2) ≤ 1 / (P : ℝ) := by
  have hbase : ∑ n ∈ Finset.range (P + 1), (1 : ℝ) / (n : ℝ) ^ 2 =
      ∑ m ∈ Finset.Icc 1 P, (1 : ℝ) / (m : ℝ) ^ 2 := by
    have hsplit : Finset.range (P + 1) = insert 0 (Finset.Icc 1 P) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp
  have hrec : ∀ k : ℕ,
      (∑ n ∈ Finset.range (P + 1 + k), (1 : ℝ) / (n : ℝ) ^ 2) -
        (∑ m ∈ Finset.Icc 1 P, (1 : ℝ) / (m : ℝ) ^ 2) ≤
        1 / (P : ℝ) - 1 / ((P + k : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero =>
      rw [add_zero, add_zero, hbase, sub_self, sub_self]
    | succ k ih =>
      have hstep : P + 1 + (k + 1) = (P + 1 + k) + 1 := by omega
      rw [hstep, Finset.sum_range_succ]
      have hPk_pos : (0 : ℝ) < ((P + k : ℕ) : ℝ) := by
        have : 1 ≤ P + k := by omega
        exact_mod_cast (Nat.succ_le_iff.mp this)
      have hPk1_pos : (0 : ℝ) < ((P + (k + 1) : ℕ) : ℝ) := by
        have : 1 ≤ P + (k + 1) := by omega
        exact_mod_cast (Nat.succ_le_iff.mp this)
      have hterm : (1 : ℝ) / ((P + 1 + k : ℕ) : ℝ) ^ 2 ≤
          1 / ((P + k : ℕ) : ℝ) - 1 / ((P + (k + 1) : ℕ) : ℝ) := by
        have heq1 : ((P + 1 + k : ℕ) : ℝ) = ((P + k : ℕ) : ℝ) + 1 := by push_cast; ring
        have heq2 : ((P + (k + 1) : ℕ) : ℝ) = ((P + k : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [heq1, heq2]
        have h1 : 0 < ((P + k : ℕ) : ℝ) + 1 := by linarith
        rw [div_sub_div _ _ hPk_pos.ne' h1.ne']
        have hnum : 1 * (((P + k : ℕ) : ℝ) + 1) - ((P + k : ℕ) : ℝ) * 1 = 1 := by ring
        rw [hnum]
        refine one_div_le_one_div_of_le (mul_pos hPk_pos h1) ?_
        nlinarith
      linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have h1 := hrec k
  have hnn : (0 : ℝ) ≤ 1 / ((P + k : ℕ) : ℝ) := by positivity
  linarith

private lemma zeta_two_tail_le {P : ℕ} (hP : 1 ≤ P) :
    Real.pi ^ 2 / 6 - ∑ m ∈ Finset.Icc 1 P, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (P : ℝ) := by
  have htend := hasSum_zeta_two.tendsto_sum_nat.sub_const
    (∑ m ∈ Finset.Icc 1 P, (1 : ℝ) / (m : ℝ) ^ 2)
  refine le_of_tendsto htend ?_
  filter_upwards [Filter.eventually_ge_atTop (P + 1)] with N hN
  exact sum_one_div_sq_tail_partial_le P N hP hN

/-- **THEOREM 183.1 (`sawtooth_L2_approx_le` — UNCONDITIONAL)**:
    The finite trigonometric sum `sawtoothTrigApprox P` approximates `B₁(u) = u - 1/2`
    in `L²([0, 1])` with explicit error `≤ 1 / (2 π² P)`. -/
theorem sawtooth_L2_approx_le {P : ℕ} (hP : 1 ≤ P) :
    ∫ u in (0 : ℝ)..1, ((u - 1 / 2) - sawtoothTrigApprox P u) ^ 2 ≤
      1 / (2 * Real.pi ^ 2 * (P : ℝ)) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
  have hc_saw : Continuous (fun u : ℝ => u - 1 / 2) := continuous_id.sub continuous_const
  have hc_S : Continuous (sawtoothTrigApprox P) := continuous_sawtoothTrigApprox P
  have hexp : ∀ u : ℝ,
      ((u - 1 / 2) - sawtoothTrigApprox P u) ^ 2 =
        (u - 1 / 2) ^ 2 - 2 * ((u - 1 / 2) * sawtoothTrigApprox P u) +
          (sawtoothTrigApprox P u) ^ 2 := fun u => by ring
  simp_rw [hexp]
  have hi1 : IntervalIntegrable (fun u : ℝ => (u - 1 / 2) ^ 2) MeasureTheory.volume 0 1 :=
    (hc_saw.pow 2).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable
      (fun u : ℝ => 2 * ((u - 1 / 2) * sawtoothTrigApprox P u)) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (hc_saw.mul hc_S)).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable
      (fun u : ℝ => (sawtoothTrigApprox P u) ^ 2) MeasureTheory.volume 0 1 :=
    (hc_S.pow 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul,
    integral_sawtooth_sq]
  -- Evaluate cross term ∫ (u - 1/2) * S_P(u) du
  have hcross : ∫ u in (0 : ℝ)..1, (u - 1 / 2) * sawtoothTrigApprox P u =
      (1 / (2 * Real.pi ^ 2)) * ∑ m ∈ Finset.Icc 1 P, (1 : ℝ) / (m : ℝ) ^ 2 := by
    have hrw : ∀ u : ℝ, (u - 1 / 2) * sawtoothTrigApprox P u =
        -(1 / Real.pi) * ∑ m ∈ Finset.Icc 1 P,
          ((u - 1 / 2) * Real.sin (2 * Real.pi * (m : ℝ) * u)) / (m : ℝ) := by
      intro u
      unfold sawtoothTrigApprox
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun m _ => by ring)
    simp_rw [hrw]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_sum_real]
    · have hterm : ∀ m ∈ Finset.Icc 1 P,
          ∫ u in (0 : ℝ)..1, ((u - 1 / 2) * Real.sin (2 * Real.pi * (m : ℝ) * u)) / (m : ℝ) =
            -(1 / (2 * Real.pi)) * (1 / (m : ℝ) ^ 2) := by
        intro m hm
        rw [intervalIntegral.integral_div, integral_sawtooth_mul_sin (Finset.mem_Icc.mp hm).1]
        have hm_ne : (m : ℝ) ≠ 0 := by
          have : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          exact_mod_cast (by omega : m ≠ 0)
        field_simp [hpi_ne, hm_ne]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      field_simp [hpi_ne]
    · intro m _
      exact ((hc_saw.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).div_const _).intervalIntegrable 0 1
  -- Evaluate square term ∫ S_P(u)^2 du
  have hsq : ∫ u in (0 : ℝ)..1, (sawtoothTrigApprox P u) ^ 2 =
      (1 / (2 * Real.pi ^ 2)) * ∑ m ∈ Finset.Icc 1 P, (1 : ℝ) / (m : ℝ) ^ 2 := by
    have hrw : ∀ u : ℝ, (sawtoothTrigApprox P u) ^ 2 =
        (1 / Real.pi ^ 2) * ∑ m ∈ Finset.Icc 1 P, ∑ k ∈ Finset.Icc 1 P,
          (Real.sin (2 * Real.pi * (m : ℝ) * u) * Real.sin (2 * Real.pi * (k : ℝ) * u)) /
            ((m : ℝ) * (k : ℝ)) := by
      intro u
      unfold sawtoothTrigApprox
      have h1 : (-(1 / Real.pi)) ^ 2 = 1 / Real.pi ^ 2 := by ring
      rw [mul_pow, h1,
        sq (∑ m ∈ Finset.Icc 1 P, Real.sin (2 * Real.pi * (m : ℝ) * u) / (m : ℝ)),
        Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    simp_rw [hrw]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_sum_real]
    · have houter : ∀ m ∈ Finset.Icc 1 P,
          (∫ u in (0 : ℝ)..1, ∑ k ∈ Finset.Icc 1 P,
            (Real.sin (2 * Real.pi * (m : ℝ) * u) * Real.sin (2 * Real.pi * (k : ℝ) * u)) /
              ((m : ℝ) * (k : ℝ))) = (1 / 2 : ℝ) * (1 / (m : ℝ) ^ 2) := by
        intro m hm
        rw [intervalIntegral_sum_real]
        · have hinner : ∀ k ∈ Finset.Icc 1 P,
              (∫ u in (0 : ℝ)..1,
                (Real.sin (2 * Real.pi * (m : ℝ) * u) * Real.sin (2 * Real.pi * (k : ℝ) * u)) /
                  ((m : ℝ) * (k : ℝ))) =
                if m = k then (1 / 2 : ℝ) * (1 / (m : ℝ) ^ 2) else 0 := by
            intro k hk
            rw [intervalIntegral.integral_div,
              integral_sin_mul_sin_eq (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hk).1]
            split_ifs with hmk
            · subst hmk; ring
            · simp
          rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq (Finset.Icc 1 P) m]
          simp only [hm, ↓reduceIte]
        · intro k _
          exact (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id))).div_const _).intervalIntegrable 0 1
      rw [Finset.sum_congr rfl houter, ← Finset.mul_sum]
      ring
    · intro m _
      refine (continuous_sum_real (Finset.Icc 1 P)
        (fun k u => (Real.sin (2 * Real.pi * (m : ℝ) * u) * Real.sin (2 * Real.pi * (k : ℝ) * u)) /
          ((m : ℝ) * (k : ℝ)))
        (fun k _ => ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))).div_const _)).intervalIntegrable 0 1
  rw [hcross, hsq]
  have htail := zeta_two_tail_le hP
  have hpi2_pos : 0 < 2 * Real.pi ^ 2 := by positivity
  have heq : 1 / 12 - 2 * ((1 / (2 * Real.pi ^ 2)) * ∑ m ∈ Finset.Icc 1 P, 1 / (m : ℝ) ^ 2) +
      (1 / (2 * Real.pi ^ 2)) * ∑ m ∈ Finset.Icc 1 P, 1 / (m : ℝ) ^ 2 =
      (Real.pi ^ 2 / 6 - ∑ m ∈ Finset.Icc 1 P, 1 / (m : ℝ) ^ 2) / (2 * Real.pi ^ 2) := by
    field_simp [hpi_ne]
    ring
  rw [heq]
  have hdiv : (Real.pi ^ 2 / 6 - ∑ m ∈ Finset.Icc 1 P, 1 / (m : ℝ) ^ 2) / (2 * Real.pi ^ 2) ≤
      (1 / (P : ℝ)) / (2 * Real.pi ^ 2) :=
    div_le_div_of_nonneg_right htail hpi2_pos.le
  calc (Real.pi ^ 2 / 6 - ∑ m ∈ Finset.Icc 1 P, 1 / (m : ℝ) ^ 2) / (2 * Real.pi ^ 2)
      ≤ (1 / (P : ℝ)) / (2 * Real.pi ^ 2) := hdiv
    _ = 1 / (2 * Real.pi ^ 2 * (P : ℝ)) := by ring

private lemma integral_abs_le_sqrt_integral_sq {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ u in (0 : ℝ)..1, |f u| ≤ Real.sqrt (∫ u in (0 : ℝ)..1, (f u) ^ 2) := by
  set I : ℝ := ∫ u in (0 : ℝ)..1, |f u|
  have hI_nn : 0 ≤ I :=
    intervalIntegral.integral_nonneg (by norm_num) (fun u _ => abs_nonneg (f u))
  have hquad : 0 ≤ ∫ u in (0 : ℝ)..1, (|f u| - I) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun u _ => sq_nonneg _)
  have hexp : ∀ u : ℝ, (|f u| - I) ^ 2 = (f u) ^ 2 - 2 * I * |f u| + I ^ 2 := by
    intro u
    have hsq : |f u| ^ 2 = (f u) ^ 2 := sq_abs (f u)
    nlinarith
  simp_rw [hexp] at hquad
  have hi1 : IntervalIntegrable (fun u : ℝ => (f u) ^ 2) MeasureTheory.volume 0 1 :=
    (hf.pow 2).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun u : ℝ => 2 * I * |f u|) MeasureTheory.volume 0 1 :=
    (continuous_const.mul hf.abs).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun _ : ℝ => I ^ 2) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hquad
  simp only [sub_zero, smul_eq_mul, one_mul] at hquad
  have hsq_le : I ^ 2 ≤ ∫ u in (0 : ℝ)..1, (f u) ^ 2 := by linarith
  calc I = Real.sqrt (I ^ 2) := (Real.sqrt_sq hI_nn).symm
    _ ≤ Real.sqrt (∫ u in (0 : ℝ)..1, (f u) ^ 2) := Real.sqrt_le_sqrt hsq_le

/-! ### Part 2: Oscillatory Integration by Parts on `[M, M + L]` -/

private lemma sum_one_div_sq_le_two (P : ℕ) :
    ∑ m ∈ Finset.Icc 1 P, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 := by
  induction P with
  | zero => simp
  | succ P ih =>
    by_cases hP : P = 0
    · subst hP; norm_num
    · have hrec : ∀ k : ℕ, 1 ≤ k →
          ∑ m ∈ Finset.Icc 1 k, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 - 1 / (k : ℝ) := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ihk =>
          by_cases hk0 : k = 0
          · subst hk0; norm_num
          · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
            have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp)]
            have hih := ihk hk1
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hk1)
            have hterm : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
              have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
              rw [hcast, div_sub_div _ _ hk_pos.ne' (by linarith : (k : ℝ) + 1 ≠ 0)]
              have hnum : 1 * ((k : ℝ) + 1) - (k : ℝ) * 1 = 1 := by ring
              rw [hnum]
              refine one_div_le_one_div_of_le (mul_pos hk_pos (by linarith)) ?_
              nlinarith
            linarith
      have hbound := hrec (P + 1) (by omega)
      have hnn : (0 : ℝ) ≤ 1 / ((P + 1 : ℕ) : ℝ) := by positivity
      linarith

private lemma norm_integral_exp_osc_le {m M L : ℕ} {ε σ' v : ℝ}
    (hm : 1 ≤ m) (hM : 1 ≤ M) (hε : ε = 1 ∨ ε = -1)
    (hσ0 : 0 < σ') (hσ1 : σ' < 1) (hv : |v| ≤ (M : ℝ)) :
    ‖∫ x in (M : ℝ)..((M + L : ℕ) : ℝ),
      Complex.exp (Complex.I * (((2 * Real.pi * ε * (m : ℝ) * x : ℝ) : ℂ))) *
        (x : ℂ) ^ (-((σ' : ℂ) + (v : ℂ) * Complex.I) - 1)‖ ≤
      (1 / (m : ℝ)) * (M : ℝ) ^ (-σ' - 1) := by
  set a : ℝ := (M : ℝ)
  set b : ℝ := ((M + L : ℕ) : ℝ)
  have ha_pos : 0 < a := by
    change (0 : ℝ) < (M : ℝ)
    exact_mod_cast (Nat.succ_le_iff.mp hM)
  have hab : a ≤ b := by
    change (M : ℝ) ≤ ((M + L : ℕ) : ℝ)
    exact_mod_cast Nat.le_add_right M L
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hφ'_lb : ∀ x : ℝ, a ≤ x → 5 * (m : ℝ) ≤ |2 * Real.pi * ε * (m : ℝ) - v / x| := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx
    have hvx : |v / x| ≤ 1 := by
      rw [abs_div, abs_of_pos hx_pos, div_le_one hx_pos]
      exact le_trans hv hx
    have h1 : |2 * Real.pi * ε * (m : ℝ)| = 2 * Real.pi * (m : ℝ) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos, hε_abs, abs_of_pos hm_pos]
      ring
    have h2 : |2 * Real.pi * ε * (m : ℝ)| - |v / x| ≤ |2 * Real.pi * ε * (m : ℝ) - v / x| :=
      abs_sub_abs_le_abs_sub _ _
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hφ'_ne : ∀ x : ℝ, a ≤ x → 2 * Real.pi * ε * (m : ℝ) - v / x ≠ 0 := by
    intro x hx h0
    have hlb := hφ'_lb x hx
    rw [h0, abs_zero] at hlb
    linarith
  let φ : ℝ → ℝ := fun x => 2 * Real.pi * ε * (m : ℝ) * x - v * Real.log x
  let φ' : ℝ → ℝ := fun x => 2 * Real.pi * ε * (m : ℝ) - v / x
  let E : ℝ → ℂ := fun x => Complex.exp (Complex.I * ((φ x : ℝ) : ℂ))
  let W : ℝ → ℂ := fun x =>
    (Complex.I * ((φ' x * x ^ (σ' + 1) : ℝ) : ℂ))⁻¹
  let W' : ℝ → ℂ := fun x =>
    -((Complex.I * (((v / x ^ 2) * x ^ (σ' + 1) + φ' x * ((σ' + 1) * x ^ σ') : ℝ) : ℂ)) /
      (Complex.I * ((φ' x * x ^ (σ' + 1) : ℝ) : ℂ)) ^ 2)
  have h_eq : ∀ x ∈ Set.uIcc a b,
      Complex.exp (Complex.I * (((2 * Real.pi * ε * (m : ℝ) * x : ℝ) : ℂ))) *
          (x : ℂ) ^ (-((σ' : ℂ) + (v : ℂ) * Complex.I) - 1) =
        E x * (((x ^ (-(σ' + 1)) : ℝ) : ℂ)) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hpow : (x : ℂ) ^ (-((σ' : ℂ) + (v : ℂ) * Complex.I) - 1) =
        (((x ^ (-(σ' + 1)) : ℝ) : ℂ)) * Complex.exp (Complex.I * (((-v * Real.log x : ℝ) : ℂ))) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
        ← Complex.ofReal_log hx_pos.le, Real.rpow_def_of_pos hx_pos, Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 1
      push_cast; ring
    rw [hpow]
    have hexp_mul :
        Complex.exp (Complex.I * (((2 * Real.pi * ε * (m : ℝ) * x : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (((-v * Real.log x : ℝ) : ℂ))) = E x := by
      rw [← Complex.exp_add]
      congr 1
      simp only [φ]
      push_cast; ring
    calc Complex.exp (Complex.I * (((2 * Real.pi * ε * (m : ℝ) * x : ℝ) : ℂ))) *
          ((((x ^ (-(σ' + 1)) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (((-v * Real.log x : ℝ) : ℂ))))
        = (Complex.exp (Complex.I * (((2 * Real.pi * ε * (m : ℝ) * x : ℝ) : ℂ))) *
            Complex.exp (Complex.I * (((-v * Real.log x : ℝ) : ℂ)))) *
            (((x ^ (-(σ' + 1)) : ℝ) : ℂ)) := by ring
      _ = E x * (((x ^ (-(σ' + 1)) : ℝ) : ℂ)) := by rw [hexp_mul]
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t => E t * W t)
        (E x * (((x ^ (-(σ' + 1)) : ℝ) : ℂ)) + E x * W' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hφ_d : HasDerivAt φ (φ' x) x := by
      have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * ε * (m : ℝ) * t)
          (2 * Real.pi * ε * (m : ℝ)) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * ε * (m : ℝ))
      have h2 : HasDerivAt (fun t : ℝ => v * Real.log t) (v * x⁻¹) x :=
        (Real.hasDerivAt_log hx_ne).const_mul v
      convert h1.sub h2 using 1
      simp [φ', div_eq_mul_inv]
    have hE_d : HasDerivAt E (E x * (Complex.I * ((φ' x : ℝ) : ℂ))) x := by
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((φ t : ℝ) : ℂ))
          (Complex.I * ((φ' x : ℝ) : ℂ)) x := by
        have hcomp : HasDerivAt (fun t : ℝ => ((φ t : ℝ) : ℂ)) ((φ' x : ℝ) : ℂ) x :=
          HasDerivAt.ofReal_comp hφ_d
        exact hcomp.const_mul Complex.I
      exact Complex.hasDerivAt_exp _ |>.comp x h1
    have hφ'_d : HasDerivAt φ' (v / x ^ 2) x := by
      have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx_ne
      have hmul : HasDerivAt (fun t : ℝ => v * t⁻¹) (v * -(x ^ 2)⁻¹) x := hinv.const_mul v
      have hsub := (hasDerivAt_const x (2 * Real.pi * ε * (m : ℝ))).sub hmul
      convert hsub using 1
      · ext t; simp [φ', div_eq_mul_inv]
      · field_simp [hx_ne]; ring
    have hpow_d : HasDerivAt (fun t : ℝ => t ^ (σ' + 1)) ((σ' + 1) * x ^ σ') x := by
      have h1 := Real.hasDerivAt_rpow_const (p := σ' + 1) (Or.inl hx_ne)
      convert h1 using 1
      ring_nf
    have hprod_d : HasDerivAt (fun t : ℝ => φ' t * t ^ (σ' + 1))
        ((v / x ^ 2) * x ^ (σ' + 1) + φ' x * ((σ' + 1) * x ^ σ')) x :=
      hφ'_d.mul hpow_d
    have hdenom_ne : Complex.I * ((φ' x * x ^ (σ' + 1) : ℝ) : ℂ) ≠ 0 := by
      apply mul_ne_zero Complex.I_ne_zero
      exact_mod_cast mul_ne_zero (hφ'_ne x hx.1) (Real.rpow_pos_of_pos hx_pos (σ' + 1)).ne'
    have hW_d : HasDerivAt W (W' x) x := by
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((φ' t * t ^ (σ' + 1) : ℝ) : ℂ))
          (Complex.I * (((v / x ^ 2) * x ^ (σ' + 1) + φ' x * ((σ' + 1) * x ^ σ') : ℝ) : ℂ)) x :=
        (HasDerivAt.ofReal_comp hprod_d).const_mul Complex.I
      have h2 := h1.inv hdenom_ne
      rw [show W' x =
          -(Complex.I * (((v / x ^ 2) * x ^ (σ' + 1) + φ' x * ((σ' + 1) * x ^ σ') : ℝ) : ℂ)) /
            (Complex.I * ((φ' x * x ^ (σ' + 1) : ℝ) : ℂ)) ^ 2 by
        dsimp only [W']; ring]
      exact h2
    have hmul := hE_d.mul hW_d
    convert hmul using 1
    have hsimp : (E x * (Complex.I * ((φ' x : ℝ) : ℂ))) * W x =
        E x * (((x ^ (-(σ' + 1)) : ℝ) : ℂ)) := by
      simp only [W]
      have hpow_inv : ((x ^ (-(σ' + 1)) : ℝ) : ℂ) = (((x ^ (σ' + 1) : ℝ) : ℂ))⁻¹ := by
        rw [Real.rpow_neg hx_pos.le, Complex.ofReal_inv]
      rw [hpow_inv]
      have hφ_c : ((φ' x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hφ'_ne x hx.1
      have hxp_c : ((x ^ (σ' + 1) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.rpow_pos_of_pos hx_pos (σ' + 1)).ne'
      push_cast
      field_simp [Complex.I_ne_zero, hφ_c, hxp_c]
    rw [hsimp]
  have hcont_E : ContinuousOn E (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hcφ : ContinuousAt φ x :=
      (continuousAt_const.mul continuousAt_id).sub
        (continuousAt_const.mul (Real.continuousAt_log hx_pos.ne'))
    exact (Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hcφ))).continuousWithinAt
  have hcont_main : ContinuousOn (fun x => E x * (((x ^ (-(σ' + 1)) : ℝ) : ℂ))) (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hcp : ContinuousAt (fun t : ℝ => (((t ^ (-(σ' + 1)) : ℝ) : ℂ))) x :=
      Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_rpow_const x (-(σ' + 1)) (Or.inl hx_pos.ne'))
    exact (hcont_E x (by rw [Set.uIcc_of_le hab]; exact hx)).mul hcp.continuousWithinAt
  have hcont_W' : ContinuousOn (fun x => E x * W' x) (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hcφ' : ContinuousAt φ' x :=
      continuousAt_const.sub (continuousAt_const.div continuousAt_id hx_ne)
    have hcp1 : ContinuousAt (fun t : ℝ => t ^ (σ' + 1)) x :=
      Real.continuousAt_rpow_const x (σ' + 1) (Or.inl hx_ne)
    have hcp0 : ContinuousAt (fun t : ℝ => t ^ σ') x :=
      Real.continuousAt_rpow_const x σ' (Or.inl hx_ne)
    have hcnum : ContinuousAt (fun t : ℝ =>
        Complex.I * (((v / t ^ 2) * t ^ (σ' + 1) + φ' t * ((σ' + 1) * t ^ σ') : ℝ) : ℂ)) x := by
      refine continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp ?_)
      exact ((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hx_ne)).mul hcp1).add
        (hcφ'.mul (continuousAt_const.mul hcp0))
    have hcden : ContinuousAt (fun t : ℝ =>
        (Complex.I * ((φ' t * t ^ (σ' + 1) : ℝ) : ℂ)) ^ 2) x :=
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp (hcφ'.mul hcp1))).pow 2
    have hden_ne : (Complex.I * ((φ' x * x ^ (σ' + 1) : ℝ) : ℂ)) ^ 2 ≠ 0 := by
      apply pow_ne_zero 2
      apply mul_ne_zero Complex.I_ne_zero
      exact_mod_cast mul_ne_zero (hφ'_ne x hx.1) (Real.rpow_pos_of_pos hx_pos (σ' + 1)).ne'
    exact (hcont_E x (by rw [Set.uIcc_of_le hab]; exact hx)).mul
      (hcnum.div hcden hden_ne).neg.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_main.intervalIntegrable.add hcont_W'.intervalIntegrable)
  rw [intervalIntegral.integral_add hcont_main.intervalIntegrable hcont_W'.intervalIntegrable] at hftc
  have hcongr : ∫ x in a..b,
      Complex.exp (Complex.I * (((2 * Real.pi * ε * (m : ℝ) * x : ℝ) : ℂ))) *
        (x : ℂ) ^ (-((σ' : ℂ) + (v : ℂ) * Complex.I) - 1) =
      ∫ x in a..b, E x * (((x ^ (-(σ' + 1)) : ℝ) : ℂ)) :=
    intervalIntegral.integral_congr h_eq
  rw [hcongr]
  have hmain_eq : ∫ x in a..b, E x * (((x ^ (-(σ' + 1)) : ℝ) : ℂ)) =
      (E b * W b - E a * W a) - ∫ x in a..b, E x * W' x := by
    linear_combination hftc
  rw [hmain_eq]
  have hE_norm : ∀ x : ℝ, ‖E x‖ = 1 := fun x => by
    simp only [E]
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I (φ x)
  have hW_bound : ∀ x : ℝ, a ≤ x → ‖E x * W x‖ ≤ (1 / (5 * (m : ℝ))) * a ^ (-σ' - 1) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx
    rw [norm_mul, hE_norm, one_mul]
    simp only [W, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hx_pos (σ' + 1))]
    have hlb := hφ'_lb x hx
    have hpow_ge : a ^ (σ' + 1) ≤ x ^ (σ' + 1) :=
      Real.rpow_le_rpow ha_pos.le hx (by linarith)
    have hprod_ge : 5 * (m : ℝ) * a ^ (σ' + 1) ≤ |φ' x| * x ^ (σ' + 1) :=
      mul_le_mul hlb hpow_ge (Real.rpow_nonneg ha_pos.le _) (by positivity)
    have hinv := inv_anti₀ (by positivity : 0 < 5 * (m : ℝ) * a ^ (σ' + 1)) hprod_ge
    calc (|φ' x| * x ^ (σ' + 1))⁻¹ ≤ (5 * (m : ℝ) * a ^ (σ' + 1))⁻¹ := hinv
      _ = (1 / (5 * (m : ℝ))) * a ^ (-σ' - 1) := by
        have hneg : -σ' - 1 = -(σ' + 1) := by ring
        rw [hneg, Real.rpow_neg ha_pos.le]
        ring
  have hW'_bound : ∀ x ∈ Set.Icc a b,
      ‖E x * W' x‖ ≤ (1 / (2 * (m : ℝ))) * x ^ (-σ' - 2) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    rw [norm_mul, hE_norm, one_mul]
    simp only [W', norm_neg, norm_div, norm_mul, norm_pow, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hlb := hφ'_lb x hx.1
    have hφ_pos : 0 < |φ' x| := lt_of_lt_of_le (by positivity) hlb
    have hxp_pos : 0 < x ^ (σ' + 1) := Real.rpow_pos_of_pos hx_pos (σ' + 1)
    have hden : (|φ' x| * |x ^ (σ' + 1)|) ^ 2 = |φ' x| ^ 2 * (x ^ (σ' + 1)) ^ 2 := by
      rw [mul_pow, abs_of_pos hxp_pos]
    rw [hden]
    have hnum_le : |(v / x ^ 2) * x ^ (σ' + 1) + φ' x * ((σ' + 1) * x ^ σ')| ≤
        |v| / x ^ 2 * x ^ (σ' + 1) + |φ' x| * ((σ' + 1) * x ^ σ') := by
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hx_pos), abs_of_pos hxp_pos]
      · rw [abs_mul, abs_of_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hx_pos σ'))]
    have h1 : (|v| / x ^ 2 * x ^ (σ' + 1)) / (|φ' x| ^ 2 * (x ^ (σ' + 1)) ^ 2) ≤
        (1 / (25 * (m : ℝ) ^ 2)) * x ^ (-σ' - 2) := by
      have hvx : |v| / x ≤ 1 := by
        rw [div_le_one hx_pos]
        exact le_trans hv hx.1
      have hpow_eq : x ^ (-σ' - 2) = (x * x ^ (σ' + 1))⁻¹ := by
        have h1 : x * x ^ (σ' + 1) = x ^ (σ' + 2) := by
          calc x * x ^ (σ' + 1) = x ^ (1 : ℝ) * x ^ (σ' + 1) := by rw [Real.rpow_one]
            _ = x ^ (1 + (σ' + 1)) := (Real.rpow_add hx_pos _ _).symm
            _ = x ^ (σ' + 2) := by congr 1; ring
        rw [h1, ← Real.rpow_neg hx_pos.le]
        congr 1; ring
      rw [hpow_eq]
      have hsim : (|v| / x ^ 2 * x ^ (σ' + 1)) / (|φ' x| ^ 2 * (x ^ (σ' + 1)) ^ 2) =
          (|v| / x) * (|φ' x| ^ 2)⁻¹ * (x * x ^ (σ' + 1))⁻¹ := by
        field_simp [hx_pos.ne', hφ_pos.ne', hxp_pos.ne']
      rw [hsim]
      have hinv2 : (|φ' x| ^ 2)⁻¹ ≤ (25 * (m : ℝ) ^ 2)⁻¹ := by
        have hsq : 25 * (m : ℝ) ^ 2 ≤ |φ' x| ^ 2 := by nlinarith
        exact inv_anti₀ (by positivity) hsq
      have hmul1 : (|v| / x) * (|φ' x| ^ 2)⁻¹ ≤ 1 * (25 * (m : ℝ) ^ 2)⁻¹ :=
        mul_le_mul hvx hinv2 (by positivity) (by norm_num)
      have hmul2 := mul_le_mul_of_nonneg_right hmul1 (by positivity : 0 ≤ (x * x ^ (σ' + 1))⁻¹)
      simpa [one_div] using hmul2
    have h2 : (|φ' x| * ((σ' + 1) * x ^ σ')) / (|φ' x| ^ 2 * (x ^ (σ' + 1)) ^ 2) ≤
        (2 / (5 * (m : ℝ))) * x ^ (-σ' - 2) := by
      have hpow_eq : x ^ σ' / (x ^ (σ' + 1)) ^ 2 = x ^ (-σ' - 2) := by
        have hsq : (x ^ (σ' + 1)) ^ 2 = x ^ (2 * σ' + 2) := by
          rw [← Real.rpow_natCast (x ^ (σ' + 1)) 2, ← Real.rpow_mul hx_pos.le]
          congr 1; push_cast; ring
        rw [hsq, ← Real.rpow_sub hx_pos]
        congr 1; ring
      have hsim : (|φ' x| * ((σ' + 1) * x ^ σ')) / (|φ' x| ^ 2 * (x ^ (σ' + 1)) ^ 2) =
          ((σ' + 1) / |φ' x|) * (x ^ σ' / (x ^ (σ' + 1)) ^ 2) := by
        field_simp [hφ_pos.ne', hxp_pos.ne']
      rw [hsim, hpow_eq]
      have hdiv_le : (σ' + 1) / |φ' x| ≤ 2 / (5 * (m : ℝ)) := by
        have hnum2 : σ' + 1 ≤ 2 := by linarith
        exact div_le_div₀ (by norm_num) hnum2 (by positivity) hlb
      exact mul_le_mul_of_nonneg_right hdiv_le (Real.rpow_nonneg hx_pos.le _)
    have hsum_le :
        (|(v / x ^ 2) * x ^ (σ' + 1) + φ' x * ((σ' + 1) * x ^ σ')|) /
          (|φ' x| ^ 2 * (x ^ (σ' + 1)) ^ 2) ≤
        (1 / (25 * (m : ℝ) ^ 2) + 2 / (5 * (m : ℝ))) * x ^ (-σ' - 2) := by
      calc _ ≤ (|v| / x ^ 2 * x ^ (σ' + 1) + |φ' x| * ((σ' + 1) * x ^ σ')) /
            (|φ' x| ^ 2 * (x ^ (σ' + 1)) ^ 2) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = (|v| / x ^ 2 * x ^ (σ' + 1)) / (|φ' x| ^ 2 * (x ^ (σ' + 1)) ^ 2) +
            (|φ' x| * ((σ' + 1) * x ^ σ')) / (|φ' x| ^ 2 * (x ^ (σ' + 1)) ^ 2) := add_div _ _ _
        _ ≤ (1 / (25 * (m : ℝ) ^ 2)) * x ^ (-σ' - 2) + (2 / (5 * (m : ℝ))) * x ^ (-σ' - 2) :=
            add_le_add h1 h2
        _ = (1 / (25 * (m : ℝ) ^ 2) + 2 / (5 * (m : ℝ))) * x ^ (-σ' - 2) := by ring
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hcoeff : 1 / (25 * (m : ℝ) ^ 2) + 2 / (5 * (m : ℝ)) ≤ 1 / (2 * (m : ℝ)) := by
      have hm2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      have h1m : 1 / (25 * (m : ℝ) ^ 2) ≤ 1 / (25 * (m : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h2m : 1 / (25 * (m : ℝ)) + 2 / (5 * (m : ℝ)) ≤ 1 / (2 * (m : ℝ)) := by
        rw [show 1 / (25 * (m : ℝ)) + 2 / (5 * (m : ℝ)) = 11 / (25 * (m : ℝ)) by ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    exact le_trans hsum_le (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hx_pos.le _))
  have hint_W' : ‖∫ x in a..b, E x * W' x‖ ≤ (1 / (2 * (m : ℝ))) * a ^ (-σ' - 1) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm
      (f := fun x => E x * W' x) (μ := MeasureTheory.volume) hab
    have hcont_rpow : ContinuousOn (fun x : ℝ => (1 / (2 * (m : ℝ))) * x ^ (-σ' - 2)) (Set.uIcc a b) := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
      exact (continuousAt_const.mul
        (Real.continuousAt_rpow_const x (-σ' - 2) (Or.inl hx_pos.ne'))).continuousWithinAt
    have h2 : ∫ x in a..b, ‖E x * W' x‖ ≤ ∫ x in a..b, (1 / (2 * (m : ℝ))) * x ^ (-σ' - 2) :=
      intervalIntegral.integral_mono_on hab hcont_W'.norm.intervalIntegrable
        hcont_rpow.intervalIntegrable hW'_bound
    have hd_rpow : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => -(t ^ (-σ' - 1) / (σ' + 1))) (x ^ (-σ' - 2)) x := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
      have h := ((Real.hasDerivAt_rpow_const (p := -σ' - 1) (Or.inl hx_pos.ne')).div_const (σ' + 1)).neg
      convert h using 1
      have hσ_ne : σ' + 1 ≠ 0 := by linarith
      have hexp : -σ' - 1 - 1 = -σ' - 2 := by ring
      rw [hexp]
      field_simp [hσ_ne]
      ring
    have hc_rpow : ContinuousOn (fun x : ℝ => x ^ (-σ' - 2)) (Set.uIcc a b) := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
      exact (Real.continuousAt_rpow_const x (-σ' - 2) (Or.inl hx_pos.ne')).continuousWithinAt
    have hval : ∫ x in a..b, x ^ (-σ' - 2) ≤ a ^ (-σ' - 1) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_rpow hc_rpow.intervalIntegrable]
      have hb_nn : 0 ≤ b ^ (-σ' - 1) / (σ' + 1) := by
        have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
        exact div_nonneg (Real.rpow_nonneg hb_pos.le _) (by linarith)
      have ha_le : a ^ (-σ' - 1) / (σ' + 1) ≤ a ^ (-σ' - 1) :=
        div_le_self (Real.rpow_nonneg ha_pos.le _) (by linarith)
      linarith
    calc ‖∫ x in a..b, E x * W' x‖
        ≤ ∫ x in a..b, ‖E x * W' x‖ := h1
      _ ≤ ∫ x in a..b, (1 / (2 * (m : ℝ))) * x ^ (-σ' - 2) := h2
      _ = (1 / (2 * (m : ℝ))) * ∫ x in a..b, x ^ (-σ' - 2) := intervalIntegral.integral_const_mul _ _
      _ ≤ (1 / (2 * (m : ℝ))) * a ^ (-σ' - 1) :=
          mul_le_mul_of_nonneg_left hval (by positivity)
  have htri : ‖(E b * W b - E a * W a) - ∫ x in a..b, E x * W' x‖ ≤
      ‖E b * W b‖ + ‖E a * W a‖ + ‖∫ x in a..b, E x * W' x‖ := by
    calc ‖(E b * W b - E a * W a) - ∫ x in a..b, E x * W' x‖
        ≤ ‖E b * W b - E a * W a‖ + ‖∫ x in a..b, E x * W' x‖ := norm_sub_le _ _
      _ ≤ (‖E b * W b‖ + ‖E a * W a‖) + ‖∫ x in a..b, E x * W' x‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
  have htot := le_trans htri
    (add_le_add (add_le_add (hW_bound b hab) (hW_bound a le_rfl)) hint_W')
  have hcoeff : (1 / (5 * (m : ℝ))) * a ^ (-σ' - 1) + (1 / (5 * (m : ℝ))) * a ^ (-σ' - 1) +
      (1 / (2 * (m : ℝ))) * a ^ (-σ' - 1) ≤ (1 / (m : ℝ)) * a ^ (-σ' - 1) := by
    have hsum : 1 / (5 * (m : ℝ)) + 1 / (5 * (m : ℝ)) + 1 / (2 * (m : ℝ)) ≤ 1 / (m : ℝ) := by
      have : 1 / (5 * (m : ℝ)) + 1 / (5 * (m : ℝ)) + 1 / (2 * (m : ℝ)) = 9 / (10 * (m : ℝ)) := by
        ring
      rw [this, div_le_div_iff₀ (by positivity) hm_pos]
      linarith
    calc _ = (1 / (5 * (m : ℝ)) + 1 / (5 * (m : ℝ)) + 1 / (2 * (m : ℝ))) * a ^ (-σ' - 1) := by ring
      _ ≤ (1 / (m : ℝ)) * a ^ (-σ' - 1) :=
          mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg ha_pos.le _)
  exact le_trans htot hcoeff

private lemma norm_integral_sin_osc_le {m M L : ℕ} {σ' v : ℝ}
    (hm : 1 ≤ m) (hM : 1 ≤ M) (hσ0 : 0 < σ') (hσ1 : σ' < 1) (hv : |v| ≤ (M : ℝ)) :
    ‖∫ x in (M : ℝ)..((M + L : ℕ) : ℝ),
      ((Real.sin (2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) *
        (x : ℂ) ^ (-((σ' : ℂ) + (v : ℂ) * Complex.I) - 1)‖ ≤
      (1 / (m : ℝ)) * (M : ℝ) ^ (-σ' - 1) := by
  set a : ℝ := (M : ℝ)
  set b : ℝ := ((M + L : ℕ) : ℝ)
  have ha_pos : 0 < a := by
    change (0 : ℝ) < (M : ℝ)
    exact_mod_cast (Nat.succ_le_iff.mp hM)
  have hab : a ≤ b := by
    change (M : ℝ) ≤ ((M + L : ℕ) : ℝ)
    exact_mod_cast Nat.le_add_right M L
  set s : ℂ := (σ' : ℂ) + (v : ℂ) * Complex.I
  have hsin_eq : ∀ x : ℝ,
      ((Real.sin (2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) =
        (1 / (2 * Complex.I)) *
          (Complex.exp (Complex.I * (((2 * Real.pi * (1 : ℝ) * (m : ℝ) * x : ℝ) : ℂ))) *
            (x : ℂ) ^ (-s - 1) -
           Complex.exp (Complex.I * (((2 * Real.pi * (-1 : ℝ) * (m : ℝ) * x : ℝ) : ℂ))) *
            (x : ℂ) ^ (-s - 1)) := by
    intro x
    have hs1 : ((Real.sin (2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) =
        Complex.sin (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ)) :=
      Complex.ofReal_sin _
    rw [hs1, Complex.sin]
    have h1 : (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ)) * Complex.I =
        Complex.I * (((2 * Real.pi * (1 : ℝ) * (m : ℝ) * x : ℝ) : ℂ)) := by push_cast; ring
    have h2 : -(((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ)) * Complex.I =
        Complex.I * (((2 * Real.pi * (-1 : ℝ) * (m : ℝ) * x : ℝ) : ℂ)) := by push_cast; ring
    rw [h1, h2, one_div, mul_inv, Complex.inv_I]
    ring
  simp_rw [hsin_eq]
  have hcont_exp : ∀ ε : ℝ, ContinuousOn
      (fun x : ℝ => Complex.exp (Complex.I * (((2 * Real.pi * ε * (m : ℝ) * x : ℝ) : ℂ))) *
        (x : ℂ) ^ (-s - 1)) (Set.uIcc a b) := by
    intro ε x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hc1 : ContinuousAt
        (fun t : ℝ => Complex.exp (Complex.I * (((2 * Real.pi * ε * (m : ℝ) * t : ℝ) : ℂ)))) x :=
      Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.mul continuousAt_id)))
    have hc2 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-s - 1)) x :=
      (Stone7Step49Mobile.hasDerivAt_ofReal_cpow_neg hx_pos (-s - 1)).continuousAt
    exact (hc1.mul hc2).continuousWithinAt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hcont_exp 1).intervalIntegrable (hcont_exp (-1)).intervalIntegrable,
    norm_mul]
  have hnorm_c : ‖(1 : ℂ) / (2 * Complex.I)‖ = 1 / 2 := by simp
  rw [hnorm_c]
  have hplus := norm_integral_exp_osc_le (L := L) hm hM (Or.inl rfl) hσ0 hσ1 hv
  have hminus := norm_integral_exp_osc_le (L := L) hm hM (Or.inr rfl) hσ0 hσ1 hv
  calc (1 / 2 : ℝ) * ‖(∫ x in a..b, _) - (∫ x in a..b, _)‖
      ≤ (1 / 2 : ℝ) * (‖∫ x in a..b, _‖ + ‖∫ x in a..b, _‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ((1 / (m : ℝ)) * (M : ℝ) ^ (-σ' - 1) + (1 / (m : ℝ)) * (M : ℝ) ^ (-σ' - 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hplus hminus) (by norm_num)
    _ = (1 / (m : ℝ)) * (M : ℝ) ^ (-σ' - 1) := by ring

/-! ### Part 3: Unconditional Titchmarsh Theorem 4.11 on Mathlib's `riemannZeta` -/

private lemma eulerMaclaurin_finite_telescoping_v0183 {M L : ℕ} (hM : 1 ≤ M)
    {s : ℂ} (hs : s ∈ Stone7Step52Mobile.emDomain) :
    riemannZeta s - ZeroDensityMeanSquareBridge.zetaPartialSum M s -
        ((M : ℝ) : ℂ) ^ (1 - s) / (s - 1) =
      -(1 / 2 : ℂ) * ((M : ℝ) : ℂ) ^ (-s) +
        (riemannZeta s - Stone7Step51Mobile.emApprox (M + L) s) +
        (s / 12) * (((M + L : ℕ) : ℝ) : ℂ) ^ (-s - 1) -
        s * ∑ n ∈ Finset.Ico M (M + L),
          ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
            (((x - (n : ℝ) - 1 / 2 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 1) := by
  have hML : 1 ≤ M + L := by omega
  have hB1 : ∀ n ∈ Finset.Ico M (M + L),
      (1 / 2 : ℂ) * (((n : ℝ) : ℂ) ^ (-s) + (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s)) -
        (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s)) =
        -s * (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
          (((x - (n : ℝ) - 1 / 2 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 1)) := by
    intro n hn
    exact Stone7Step49Mobile.eulerMaclaurin_B1_interval_identity s
      (le_trans hM (Finset.mem_Ico.mp hn).1)
  have hB1_sum :
      (∑ n ∈ Finset.Ico M (M + L),
        ((1 / 2 : ℂ) * (((n : ℝ) : ℂ) ^ (-s) + (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s)) -
          (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s)))) =
      -s * ∑ n ∈ Finset.Ico M (M + L),
        ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
          (((x - (n : ℝ) - 1 / 2 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 1) := by
    rw [Finset.sum_congr rfl hB1, ← Finset.mul_sum]
  have htrap : ∀ k : ℕ,
      (∑ n ∈ Finset.Ico M (M + k),
        (1 / 2 : ℂ) * (((n : ℝ) : ℂ) ^ (-s) + (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s))) =
      (ZeroDensityMeanSquareBridge.zetaPartialSum (M + k) s -
        ZeroDensityMeanSquareBridge.zetaPartialSum M s) +
        (1 / 2 : ℂ) * ((M : ℝ) : ℂ) ^ (-s) -
        (1 / 2 : ℂ) * (((M + k : ℕ) : ℝ) : ℂ) ^ (-s) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hIco : Finset.Ico M (M + (k + 1)) = insert (M + k) (Finset.Ico M (M + k)) := by
        ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), ih]
      have hZ : ZeroDensityMeanSquareBridge.zetaPartialSum (M + (k + 1)) s =
          ZeroDensityMeanSquareBridge.zetaPartialSum (M + k) s +
            (((M + (k + 1) : ℕ) : ℝ) : ℂ) ^ (-s) := by
        unfold ZeroDensityMeanSquareBridge.zetaPartialSum
        have hIcc : Finset.Icc 1 (M + (k + 1)) =
            insert (M + (k + 1)) (Finset.Icc 1 (M + k)) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), add_comm]
        simp only [Complex.ofReal_natCast]
      rw [hZ]
      have hadd : M + k + 1 = M + (k + 1) := by omega
      rw [hadd]
      ring
  have hint_sum : ∀ k : ℕ,
      (∑ n ∈ Finset.Ico M (M + k), ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s)) =
        (((M + k : ℕ) : ℝ) : ℂ) ^ (1 - s) / (1 - s) - ((M : ℝ) : ℂ) ^ (1 - s) / (1 - s) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hIco : Finset.Ico M (M + (k + 1)) = insert (M + k) (Finset.Ico M (M + k)) := by
        ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), ih]
      have hpos : (0 : ℝ) < ((M + k : ℕ) : ℝ) := by
        have : 1 ≤ M + k := by omega
        exact_mod_cast (Nat.succ_le_iff.mp this)
      have hle : ((M + k : ℕ) : ℝ) ≤ ((M + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      have heval := Stone7Step50Mobile.eulerMaclaurin_main_integral_eval hs.2 hpos hle
      rw [heval]
      have hadd : M + k + 1 = M + (k + 1) := by omega
      rw [hadd]
      ring
  rw [Finset.sum_sub_distrib, htrap L, hint_sum L] at hB1_sum
  have hem : Stone7Step51Mobile.emApprox (M + L) s =
      ZeroDensityMeanSquareBridge.zetaPartialSum (M + L) s -
        (1 / 2 : ℂ) * (((M + L : ℕ) : ℝ) : ℂ) ^ (-s) +
        (((M + L : ℕ) : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
        (s / 12) * (((M + L : ℕ) : ℝ) : ℂ) ^ (-s - 1) := by
    unfold Stone7Step51Mobile.emApprox ZeroDensityMeanSquareBridge.zetaPartialSum
    have hIcc : Finset.Icc 1 (M + L) = insert (M + L) (Finset.Ico 1 (M + L)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm]
    simp only [Complex.ofReal_natCast]
    ring
  have hneg_denom : ∀ z : ℂ, z / (1 - s) = -(z / (s - 1)) := by
    intro z
    have h1 : (1 : ℂ) - s = -(s - 1) := by ring
    rw [h1, div_neg]
  rw [hneg_denom, hneg_denom] at hB1_sum
  linear_combination hB1_sum + hem

private lemma sum_rpow_neg_gt_one_le {M L : ℕ} {σ' : ℝ} (hM : 1 ≤ M) (hσ0 : 0 < σ') :
    ∑ n ∈ Finset.Ico M (M + L), ((n : ℝ) ^ (-σ' - 1)) ≤
      (1 + 1 / σ') * (M : ℝ) ^ (-σ') := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hM)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hstep : ∀ n : ℕ, M + 1 ≤ n →
      (n : ℝ) ^ (-σ' - 1) ≤ ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-σ' - 1) := by
    intro n hn
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 1 ≤ n - 1 := by omega
      exact_mod_cast (Nat.succ_le_iff.mp this)
    have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hlen : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; ring
    have hc : ContinuousOn (fun x : ℝ => x ^ (-σ' - 1)) (Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := by
      intro x hx
      rw [Set.uIcc_of_le hle] at hx
      exact (Real.continuousAt_rpow_const x (-σ' - 1)
        (Or.inl (lt_of_lt_of_le hn1_pos hx.1).ne')).continuousWithinAt
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle
      intervalIntegrable_const hc.intervalIntegrable
      (fun x hx => Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hn1_pos hx.1) hx.2 (by linarith))
    simp only [intervalIntegral.integral_const, hlen, smul_eq_mul, one_mul] at hmono
    exact hmono
  have hrec : ∀ k : ℕ,
      ∑ n ∈ Finset.Ico M (M + k), (n : ℝ) ^ (-σ' - 1) ≤
        (M : ℝ) ^ (-σ' - 1) + (1 / σ') * (M : ℝ) ^ (-σ') := by
    intro k
    induction k with
    | zero =>
      simp only [add_zero, Finset.Ico_self, Finset.sum_empty]
      positivity
    | succ k _ =>
      by_cases hk0 : k = 0
      · subst hk0
        have hI : Finset.Ico M (M + (0 + 1)) = {M} := by
          ext n; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hI, Finset.sum_singleton]
        have : 0 ≤ (1 / σ') * (M : ℝ) ^ (-σ') := by positivity
        linarith
      · have hsplit : Finset.Ico M (M + (k + 1)) =
            insert M (Finset.Ico (M + 1) (M + (k + 1))) := by
          ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hsum_int : ∀ j : ℕ,
            ∑ n ∈ Finset.Ico (M + 1) (M + 1 + j), (n : ℝ) ^ (-σ' - 1) ≤
              (1 / σ') * (M : ℝ) ^ (-σ') - (1 / σ') * ((M + j : ℕ) : ℝ) ^ (-σ') := by
          intro j
          induction j with
          | zero => simp
          | succ j ihj =>
            have hI : Finset.Ico (M + 1) (M + 1 + (j + 1)) =
                insert (M + 1 + j) (Finset.Ico (M + 1) (M + 1 + j)) := by
              ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hI, Finset.sum_insert (by simp)]
            have h1 := hstep (M + 1 + j) (by omega)
            have hsub : M + 1 + j - 1 = M + j := by omega
            rw [hsub] at h1
            have ha_pos : (0 : ℝ) < ((M + j : ℕ) : ℝ) := by
              have : 1 ≤ M + j := by omega
              exact_mod_cast (Nat.succ_le_iff.mp this)
            have hle : ((M + j : ℕ) : ℝ) ≤ ((M + 1 + j : ℕ) : ℝ) := by
              exact_mod_cast (by omega : M + j ≤ M + 1 + j)
            have hd : ∀ x ∈ Set.uIcc ((M + j : ℕ) : ℝ) ((M + 1 + j : ℕ) : ℝ),
                HasDerivAt (fun t : ℝ => -(t ^ (-σ') / σ')) (x ^ (-σ' - 1)) x := by
              intro x hx
              rw [Set.uIcc_of_le hle] at hx
              have hxp : 0 < x := lt_of_lt_of_le ha_pos hx.1
              have h := ((Real.hasDerivAt_rpow_const (p := -σ') (Or.inl hxp.ne')).div_const σ').neg
              convert h using 1
              field_simp [hσ0.ne']
            have hc : ContinuousOn (fun x : ℝ => x ^ (-σ' - 1))
                (Set.uIcc ((M + j : ℕ) : ℝ) ((M + 1 + j : ℕ) : ℝ)) := by
              intro x hx
              rw [Set.uIcc_of_le hle] at hx
              exact (Real.continuousAt_rpow_const x (-σ' - 1)
                (Or.inl (lt_of_lt_of_le ha_pos hx.1).ne')).continuousWithinAt
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable] at h1
            have heq : M + 1 + j = M + (j + 1) := by omega
            rw [heq] at h1 ihj ⊢
            have hdiv : -(((M + (j + 1) : ℕ) : ℝ) ^ (-σ') / σ') -
                -(((M + j : ℕ) : ℝ) ^ (-σ') / σ') =
                (1 / σ') * ((M + j : ℕ) : ℝ) ^ (-σ') -
                (1 / σ') * ((M + (j + 1) : ℕ) : ℝ) ^ (-σ') := by ring
            linarith
        have hrew : M + (k + 1) = M + 1 + k := by omega
        rw [hrew]
        have hbound := hsum_int k
        have hnn : 0 ≤ (1 / σ') * ((M + k : ℕ) : ℝ) ^ (-σ') := by positivity
        linarith
  have h1 := hrec L
  have hM_le : (M : ℝ) ^ (-σ' - 1) ≤ (M : ℝ) ^ (-σ') :=
    Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
  linarith

/-- **THEOREM 183.2 (`norm_riemannZeta_sub_zetaPartialSum_sub_pole_le` — Titchmarsh Theorem 4.11, UNCONDITIONAL)**:
    For every `0 < σ' < 1`, every integer cutoff `M ≥ 1`, and every `|v| ≤ M`:
    `‖ζ(σ' + iv) - D_M(σ' + iv) - M^(1 - σ' - iv)/(σ' - 1 + iv)‖ ≤ (5 + 1/σ') * M^(-σ')`. -/
theorem norm_riemannZeta_sub_zetaPartialSum_sub_pole_le {M : ℕ} {σ' v : ℝ}
    (hM : 1 ≤ M) (hσ0 : 0 < σ') (hσ1 : σ' < 1) (hv : |v| ≤ (M : ℝ)) :
    let s : ℂ := (σ' : ℂ) + (v : ℂ) * Complex.I
    ‖riemannZeta s - ZeroDensityMeanSquareBridge.zetaPartialSum M s -
      ((M : ℝ) : ℂ) ^ (1 - s) / (s - 1)‖ ≤
      (5 + 1 / σ') * (M : ℝ) ^ (-σ') := by
  intro s
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hM)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hs_re : s.re = σ' := by simp [s, Complex.add_re, Complex.mul_re]
  have hs_mem : s ∈ Stone7Step52Mobile.emDomain := by
    refine ⟨by rw [hs_re]; linarith, ?_⟩
    intro h
    have := congrArg Complex.re h
    simp [hs_re] at this
    linarith
  have hs_norm : ‖s‖ ≤ 2 * (M : ℝ) := by
    calc ‖s‖ ≤ ‖(σ' : ℂ)‖ + ‖(v : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |σ'| + |v| := by simp [Complex.norm_real]
      _ ≤ 1 + (M : ℝ) := by rw [abs_of_pos hσ0]; linarith
      _ ≤ 2 * (M : ℝ) := by linarith
  have hs1_norm : ‖s + 1‖ ≤ 3 * (M : ℝ) := by
    calc ‖s + 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 * (M : ℝ) + 1 := by simp; linarith
      _ ≤ 3 * (M : ℝ) := by linarith
  set L : ℕ := M ^ 2
  set P : ℕ := M ^ 2
  have hP1 : 1 ≤ P := by change 1 ≤ M ^ 2; nlinarith
  have hML1 : 1 ≤ M + L := by omega
  have hML_ge : (M : ℝ) ^ 2 ≤ ((M + L : ℕ) : ℝ) := by
    have : M ^ 2 ≤ M + M ^ 2 := Nat.le_add_left _ _
    exact_mod_cast this
  rw [eulerMaclaurin_finite_telescoping_v0183 (L := L) hM hs_mem]
  have hA : ‖-(1 / 2 : ℂ) * ((M : ℝ) : ℂ) ^ (-s)‖ ≤ (1 / 2 : ℝ) * (M : ℝ) ^ (-σ') := by
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hM_pos (-s)]
    simp [hs_re]
  have hB : ‖riemannZeta s - Stone7Step51Mobile.emApprox (M + L) s‖ ≤
      (1 / 2 : ℝ) * (M : ℝ) ^ (-σ') := by
    have h1 := Stone7Step52Mobile.riemannZeta_eulerMaclaurin_bound_of_emDomain hs_mem hML1
    rw [hs_re] at h1
    have hpow_le : (((M + L : ℕ) : ℝ)) ^ (-σ' - 1) ≤ (M : ℝ) ^ (-2 : ℝ) * (M : ℝ) ^ (-σ') := by
      have h2 : (((M + L : ℕ) : ℝ)) ^ (-σ' - 1) ≤ ((M : ℝ) ^ 2) ^ (-σ' - 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hML_ge (by linarith)
      have h3 : ((M : ℝ) ^ 2) ^ (-σ' - 1) = (M : ℝ) ^ (-2 * σ' - 2) := by
        rw [← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_mul hM_pos.le]
        congr 1; push_cast; ring
      have h4 : (M : ℝ) ^ (-2 * σ' - 2) ≤ (M : ℝ) ^ (-σ' - 2) :=
        Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
      have h5 : (M : ℝ) ^ (-σ' - 2) = (M : ℝ) ^ (-2 : ℝ) * (M : ℝ) ^ (-σ') := by
        rw [← Real.rpow_add hM_pos]
        congr 1; ring
      linarith
    have hfrac : ‖s‖ * ‖s + 1‖ / (12 * (σ' + 1)) ≤ (1 / 2 : ℝ) * (M : ℝ) ^ 2 := by
      have hnum : ‖s‖ * ‖s + 1‖ ≤ 6 * (M : ℝ) ^ 2 := by
        calc ‖s‖ * ‖s + 1‖ ≤ (2 * (M : ℝ)) * (3 * (M : ℝ)) :=
              mul_le_mul hs_norm hs1_norm (norm_nonneg _) (by positivity)
          _ = 6 * (M : ℝ) ^ 2 := by ring
      have hden : (12 : ℝ) ≤ 12 * (σ' + 1) := by linarith
      calc ‖s‖ * ‖s + 1‖ / (12 * (σ' + 1))
          ≤ (6 * (M : ℝ) ^ 2) / 12 := div_le_div₀ (by positivity) hnum (by norm_num) hden
        _ = (1 / 2 : ℝ) * (M : ℝ) ^ 2 := by ring
    calc ‖riemannZeta s - Stone7Step51Mobile.emApprox (M + L) s‖
        ≤ (‖s‖ * ‖s + 1‖ / (12 * (σ' + 1))) * (((M + L : ℕ) : ℝ)) ^ (-σ' - 1) := h1
      _ ≤ ((1 / 2 : ℝ) * (M : ℝ) ^ 2) * ((M : ℝ) ^ (-2 : ℝ) * (M : ℝ) ^ (-σ')) :=
          mul_le_mul hfrac hpow_le (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ = (1 / 2 : ℝ) * (M : ℝ) ^ (-σ') := by
          have hcancel : (M : ℝ) ^ 2 * (M : ℝ) ^ (-2 : ℝ) = 1 := by
            rw [← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_add hM_pos]
            simp
          calc ((1 / 2 : ℝ) * (M : ℝ) ^ 2) * ((M : ℝ) ^ (-2 : ℝ) * (M : ℝ) ^ (-σ'))
              = (1 / 2 : ℝ) * ((M : ℝ) ^ 2 * (M : ℝ) ^ (-2 : ℝ)) * (M : ℝ) ^ (-σ') := by ring
            _ = (1 / 2 : ℝ) * (M : ℝ) ^ (-σ') := by rw [hcancel]; ring
  have hC : ‖(s / 12) * (((M + L : ℕ) : ℝ) : ℂ) ^ (-s - 1)‖ ≤ (1 / 6 : ℝ) * (M : ℝ) ^ (-σ') := by
    rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity) (-s - 1)]
    have hre1 : (-s - 1).re = -σ' - 1 := by simp [hs_re]
    rw [hre1]
    have h12 : ‖(12 : ℂ)‖ = 12 := by norm_num
    rw [h12]
    have hpow : (((M + L : ℕ) : ℝ)) ^ (-σ' - 1) ≤ (M : ℝ) ^ (-1 : ℝ) * (M : ℝ) ^ (-σ') := by
      have h1 : (M : ℝ) ≤ ((M + L : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right M L
      have h2 := Real.rpow_le_rpow_of_nonpos hM_pos h1 (by linarith : -σ' - 1 ≤ 0)
      have h3 : (M : ℝ) ^ (-σ' - 1) = (M : ℝ) ^ (-1 : ℝ) * (M : ℝ) ^ (-σ') := by
        rw [← Real.rpow_add hM_pos]; congr 1; ring
      linarith
    have hdiv : ‖s‖ / 12 ≤ (1 / 6 : ℝ) * (M : ℝ) := by linarith
    calc (‖s‖ / 12) * (((M + L : ℕ) : ℝ)) ^ (-σ' - 1)
        ≤ ((1 / 6 : ℝ) * (M : ℝ)) * ((M : ℝ) ^ (-1 : ℝ) * (M : ℝ) ^ (-σ')) :=
          mul_le_mul hdiv hpow (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ = (1 / 6 : ℝ) * (M : ℝ) ^ (-σ') := by
          have hcancel : (M : ℝ) * (M : ℝ) ^ (-1 : ℝ) = 1 := by
            rw [Real.rpow_neg_one, mul_inv_cancel₀ hM_pos.ne']
          calc ((1 / 6 : ℝ) * (M : ℝ)) * ((M : ℝ) ^ (-1 : ℝ) * (M : ℝ) ^ (-σ'))
              = (1 / 6 : ℝ) * ((M : ℝ) * (M : ℝ) ^ (-1 : ℝ)) * (M : ℝ) ^ (-σ') := by ring
            _ = (1 / 6 : ℝ) * (M : ℝ) ^ (-σ') := by rw [hcancel]; ring
  set sumD1 : ℂ := ∑ n ∈ Finset.Ico M (M + L),
    ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
      ((((x - (n : ℝ) - 1 / 2) - sawtoothTrigApprox P (x - (n : ℝ)) : ℝ) : ℂ)) *
        (x : ℂ) ^ (-s - 1)
  set sumD2 : ℂ := ∑ n ∈ Finset.Ico M (M + L),
    ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
      ((sawtoothTrigApprox P (x - (n : ℝ)) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)
  have hD_split :
      (∑ n ∈ Finset.Ico M (M + L),
        ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
          (((x - (n : ℝ) - 1 / 2 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 1)) =
      sumD1 + sumD2 := by
    simp only [sumD1, sumD2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans hM (Finset.mem_Ico.mp hn).1
      exact_mod_cast (Nat.succ_le_iff.mp this)
    have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hcp : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
      intro x hx
      rw [Set.uIcc_of_le hle] at hx
      exact (Stone7Step49Mobile.hasDerivAt_ofReal_cpow_neg
        (lt_of_lt_of_le hn_pos hx.1) (-s - 1)).continuousAt.continuousWithinAt
    have hc_trig : ContinuousOn (fun x : ℝ => ((sawtoothTrigApprox P (x - (n : ℝ)) : ℝ) : ℂ))
        (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
      (Complex.continuous_ofReal.comp
        ((continuous_sawtoothTrigApprox P).comp (continuous_id.sub continuous_const))).continuousOn
    have hc_diff : ContinuousOn
        (fun x : ℝ => ((((x - (n : ℝ) - 1 / 2) - sawtoothTrigApprox P (x - (n : ℝ)) : ℝ) : ℂ)))
        (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
      (Complex.continuous_ofReal.comp
        (((continuous_id.sub continuous_const).sub continuous_const).sub
          ((continuous_sawtoothTrigApprox P).comp (continuous_id.sub continuous_const)))).continuousOn
    have hi_diff : IntervalIntegrable
        (fun x : ℝ => ((((x - (n : ℝ) - 1 / 2) - sawtoothTrigApprox P (x - (n : ℝ)) : ℝ) : ℂ)) *
          (x : ℂ) ^ (-s - 1)) MeasureTheory.volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
      (hc_diff.mul hcp).intervalIntegrable
    have hi_trig : IntervalIntegrable
        (fun x : ℝ => ((sawtoothTrigApprox P (x - (n : ℝ)) : ℝ) : ℂ) *
          (x : ℂ) ^ (-s - 1)) MeasureTheory.volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
      (hc_trig.mul hcp).intervalIntegrable
    rw [← intervalIntegral.integral_add hi_diff hi_trig]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    push_cast; ring
  have hD1 : ‖s * sumD1‖ ≤ (1 + 1 / σ') * (M : ℝ) ^ (-σ') := by
    rw [norm_mul]
    have hterm_le : ∀ n ∈ Finset.Ico M (M + L),
        ‖∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
          ((((x - (n : ℝ) - 1 / 2) - sawtoothTrigApprox P (x - (n : ℝ)) : ℝ) : ℂ)) *
            (x : ℂ) ^ (-s - 1)‖ ≤
        (1 / (2 * (M : ℝ))) * (n : ℝ) ^ (-σ' - 1) := by
      intro n hn
      have hn1 : 1 ≤ n := le_trans hM (Finset.mem_Ico.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn1)
      have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      let g : ℝ → ℝ := fun u => (u - 1 / 2) - sawtoothTrigApprox P u
      have hcg : Continuous g :=
        (continuous_id.sub continuous_const).sub (continuous_sawtoothTrigApprox P)
      have h1 := intervalIntegral.norm_integral_le_integral_norm
        (f := fun x : ℝ => (((g (x - (n : ℝ)) : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 1))
        (μ := MeasureTheory.volume) hle
      have hcp : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s - 1))
          (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
        intro x hx
        rw [Set.uIcc_of_le hle] at hx
        exact (Stone7Step49Mobile.hasDerivAt_ofReal_cpow_neg
          (lt_of_lt_of_le hn_pos hx.1) (-s - 1)).continuousAt.continuousWithinAt
      have hpt : ∀ x ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
          ‖(((g (x - (n : ℝ)) : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 1)‖ ≤
            |g (x - (n : ℝ))| * (n : ℝ) ^ (-σ' - 1) := by
        intro x hx
        have hxp : 0 < x := lt_of_lt_of_le hn_pos hx.1
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hxp (-s - 1)]
        have hre1 : (-s - 1).re = -σ' - 1 := by simp [hs_re]
        rw [hre1]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hn_pos hx.1 (by linarith)) (abs_nonneg _)
      have h2 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle
        (((Complex.continuous_ofReal.comp
          (hcg.comp (continuous_id.sub continuous_const))).continuousOn.mul hcp).norm.intervalIntegrable)
        ((hcg.abs.comp (continuous_id.sub continuous_const)).mul continuous_const |>.intervalIntegrable _ _)
        hpt
      have hshift : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), |g (x - (n : ℝ))| =
          ∫ u in (0 : ℝ)..1, |g u| := by
        have hcomp := intervalIntegral.integral_comp_add_right (fun u => |g u|) (-(n : ℝ))
          (a := (n : ℝ)) (b := ((n + 1 : ℕ) : ℝ))
        have h0 : (n : ℝ) + -(n : ℝ) = 0 := by ring
        have h1' : ((n + 1 : ℕ) : ℝ) + -(n : ℝ) = 1 := by push_cast; ring
        rw [h0, h1'] at hcomp
        simpa [sub_eq_add_neg] using hcomp
      have hcs : ∫ u in (0 : ℝ)..1, |g u| ≤ 1 / (2 * (M : ℝ)) := by
        have h3 := le_trans (integral_abs_le_sqrt_integral_sq hcg)
          (Real.sqrt_le_sqrt (sawtooth_L2_approx_le hP1))
        have h4 : Real.sqrt (1 / (2 * Real.pi ^ 2 * (P : ℝ))) ≤ 1 / (2 * (M : ℝ)) := by
          rw [Real.sqrt_le_left (by positivity)]
          have hPcast : (P : ℝ) = (M : ℝ) ^ 2 := by simp [P]
          rw [hPcast]
          have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
          have hpi_sq : (4 : ℝ) ≤ 2 * Real.pi ^ 2 := by nlinarith
          have hden : 4 * (M : ℝ) ^ 2 ≤ 2 * Real.pi ^ 2 * (M : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hpi_sq (sq_nonneg _)
          calc 1 / (2 * Real.pi ^ 2 * (M : ℝ) ^ 2)
              ≤ 1 / (4 * (M : ℝ) ^ 2) := one_div_le_one_div_of_le (by positivity) hden
            _ = (1 / (2 * (M : ℝ))) ^ 2 := by ring
        exact le_trans h3 h4
      calc ‖∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
              (((g (x - (n : ℝ)) : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 1)‖
          ≤ ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
              ‖(((g (x - (n : ℝ)) : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 1)‖ := h1
        _ ≤ ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), |g (x - (n : ℝ))| * (n : ℝ) ^ (-σ' - 1) := h2
        _ = (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), |g (x - (n : ℝ))|) * (n : ℝ) ^ (-σ' - 1) :=
            intervalIntegral.integral_mul_const _ _
        _ = (∫ u in (0 : ℝ)..1, |g u|) * (n : ℝ) ^ (-σ' - 1) := by rw [hshift]
        _ ≤ (1 / (2 * (M : ℝ))) * (n : ℝ) ^ (-σ' - 1) :=
            mul_le_mul_of_nonneg_right hcs (Real.rpow_nonneg hn_pos.le _)
    have hsum_le : ‖sumD1‖ ≤ (1 / (2 * (M : ℝ))) * ∑ n ∈ Finset.Ico M (M + L), (n : ℝ) ^ (-σ' - 1) := by
      calc ‖sumD1‖
          ≤ ∑ n ∈ Finset.Ico M (M + L),
              ‖∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
                ((((x - (n : ℝ) - 1 / 2) - sawtoothTrigApprox P (x - (n : ℝ)) : ℝ) : ℂ)) *
                  (x : ℂ) ^ (-s - 1)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ico M (M + L), (1 / (2 * (M : ℝ))) * (n : ℝ) ^ (-σ' - 1) :=
            Finset.sum_le_sum hterm_le
        _ = (1 / (2 * (M : ℝ))) * ∑ n ∈ Finset.Ico M (M + L), (n : ℝ) ^ (-σ' - 1) := by
            rw [← Finset.mul_sum]
    have hsum_bound := sum_rpow_neg_gt_one_le (L := L) hM hσ0
    calc ‖s‖ * ‖sumD1‖
        ≤ (2 * (M : ℝ)) * ((1 / (2 * (M : ℝ))) * ((1 + 1 / σ') * (M : ℝ) ^ (-σ'))) :=
          mul_le_mul hs_norm (le_trans hsum_le (mul_le_mul_of_nonneg_left hsum_bound (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = (1 + 1 / σ') * (M : ℝ) ^ (-σ') := by
          field_simp [hM_pos.ne']
  have hD2 : ‖s * sumD2‖ ≤ 2 * (M : ℝ) ^ (-σ') := by
    set S_osc : ℂ := ∑ m ∈ Finset.Icc 1 P,
      (((1 / (m : ℝ) : ℝ) : ℂ)) *
        (∫ x in (M : ℝ)..((M + L : ℕ) : ℝ),
          ((Real.sin (2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
    have hrew : sumD2 = ((-(1 / Real.pi) : ℝ) : ℂ) * S_osc := by
      simp only [sumD2, S_osc]
      have hper : ∀ (n m : ℕ) (x : ℝ),
          Real.sin (2 * Real.pi * (m : ℝ) * (x - (n : ℝ))) =
            Real.sin (2 * Real.pi * (m : ℝ) * x) := by
        intro n m x
        have h1 : 2 * Real.pi * (m : ℝ) * (x - (n : ℝ)) =
            2 * Real.pi * (m : ℝ) * x - ((m * n : ℕ) : ℝ) * (2 * Real.pi) := by
          push_cast; ring
        rw [h1, sin_sub_nat_mul_two_pi]
      have hinner : ∀ n ∈ Finset.Ico M (M + L),
          (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
            ((sawtoothTrigApprox P (x - (n : ℝ)) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) =
          ((-(1 / Real.pi) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc 1 P,
            (((1 / (m : ℝ) : ℝ) : ℂ)) *
              (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
                ((Real.sin (2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) := by
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have : 1 ≤ n := le_trans hM (Finset.mem_Ico.mp hn).1
          exact_mod_cast (Nat.succ_le_iff.mp this)
        have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        have hterm_eq : ∀ x : ℝ,
            ((sawtoothTrigApprox P (x - (n : ℝ)) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) =
              ((-(1 / Real.pi) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc 1 P,
                (((1 / (m : ℝ) : ℝ) : ℂ)) *
                  (((Real.sin (2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) := by
          intro x
          unfold sawtoothTrigApprox
          have hsum_eq :
              ∑ m ∈ Finset.Icc 1 P, Real.sin (2 * Real.pi * (m : ℝ) * (x - (n : ℝ))) / (m : ℝ) =
              ∑ m ∈ Finset.Icc 1 P, (1 / (m : ℝ)) * Real.sin (2 * Real.pi * (m : ℝ) * x) := by
            refine Finset.sum_congr rfl (fun m _ => ?_)
            rw [hper n m x]; ring
          rw [hsum_eq]
          simp only [Complex.ofReal_mul, Complex.ofReal_sum]
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl (fun m _ => by ring)
        simp_rw [hterm_eq]
        rw [intervalIntegral.integral_const_mul, intervalIntegral_sum_complex]
        · congr 1
          refine Finset.sum_congr rfl (fun m _ => intervalIntegral.integral_const_mul _ _)
        · intro m _
          have hcp : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s - 1))
              (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
            intro x hx
            rw [Set.uIcc_of_le hle] at hx
            exact (Stone7Step49Mobile.hasDerivAt_ofReal_cpow_neg
              (lt_of_lt_of_le hn_pos hx.1) (-s - 1)).continuousAt.continuousWithinAt
          exact (continuousOn_const.mul
            ((Complex.continuous_ofReal.comp
              (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn.mul
              hcp)).intervalIntegrable
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [← Finset.mul_sum]
      congr 1
      have hadj : ∀ k : ℕ,
          (∑ n ∈ Finset.Ico M (M + k),
            ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
              ((Real.sin (2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) =
          ∫ x in (M : ℝ)..((M + k : ℕ) : ℝ),
            ((Real.sin (2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          have hI : Finset.Ico M (M + (k + 1)) = insert (M + k) (Finset.Ico M (M + k)) := by
            ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp), ihk, add_comm]
          have hadd : M + k + 1 = M + (k + 1) := by omega
          rw [hadd]
          have hc_int : ∀ a' b' : ℝ, (M : ℝ) ≤ a' → a' ≤ b' →
              IntervalIntegrable
                (fun x : ℝ => ((Real.sin (2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
                MeasureTheory.volume a' b' := by
            intro a' b' ha' hab'
            have hcp : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Set.uIcc a' b') := by
              intro x hx
              rw [Set.uIcc_of_le hab'] at hx
              exact (Stone7Step49Mobile.hasDerivAt_ofReal_cpow_neg
                (lt_of_lt_of_le hM_pos (le_trans ha' hx.1)) (-s - 1)).continuousAt.continuousWithinAt
            exact ((Complex.continuous_ofReal.comp
              (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn.mul
              hcp).intervalIntegrable
          exact intervalIntegral.integral_add_adjacent_intervals
            (hc_int (M : ℝ) ((M + k : ℕ) : ℝ) le_rfl (by exact_mod_cast Nat.le_add_right M k))
            (hc_int ((M + k : ℕ) : ℝ) ((M + (k + 1) : ℕ) : ℝ)
              (by exact_mod_cast Nat.le_add_right M k) (by exact_mod_cast (by omega : M + k ≤ M + (k + 1))))
      exact hadj L
    rw [hrew, norm_mul, norm_mul]
    have hpi_norm : ‖((-(1 / Real.pi) : ℝ) : ℂ)‖ = 1 / Real.pi := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    rw [hpi_norm]
    have hsum_le : ‖S_osc‖ ≤ 2 * (M : ℝ) ^ (-σ' - 1) := by
      calc ‖S_osc‖
          ≤ ∑ m ∈ Finset.Icc 1 P,
              ‖(((1 / (m : ℝ) : ℝ) : ℂ)) *
                (∫ x in (M : ℝ)..((M + L : ℕ) : ℝ),
                  ((Real.sin (2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.Icc 1 P, (1 / (m : ℝ) ^ 2) * (M : ℝ) ^ (-σ' - 1) := by
            refine Finset.sum_le_sum (fun m hm => ?_)
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm1)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
            have hosc := norm_integral_sin_osc_le (L := L) hm1 hM hσ0 hσ1 hv
            calc (1 / (m : ℝ)) *
                    ‖∫ x in (M : ℝ)..((M + L : ℕ) : ℝ),
                      ((Real.sin (2 * Real.pi * (m : ℝ) * x) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖
                ≤ (1 / (m : ℝ)) * ((1 / (m : ℝ)) * (M : ℝ) ^ (-σ' - 1)) :=
                  mul_le_mul_of_nonneg_left hosc (by positivity)
              _ = (1 / (m : ℝ) ^ 2) * (M : ℝ) ^ (-σ' - 1) := by ring
        _ = (∑ m ∈ Finset.Icc 1 P, 1 / (m : ℝ) ^ 2) * (M : ℝ) ^ (-σ' - 1) := by
            rw [← Finset.sum_mul]
        _ ≤ 2 * (M : ℝ) ^ (-σ' - 1) :=
            mul_le_mul_of_nonneg_right (sum_one_div_sq_le_two P) (Real.rpow_nonneg hM_pos.le _)
    have hcoeff : ‖s‖ * (1 / Real.pi) ≤ (M : ℝ) := by
      have hpi2 : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      calc ‖s‖ * (1 / Real.pi) ≤ (2 * (M : ℝ)) * (1 / 2) :=
            mul_le_mul hs_norm (one_div_le_one_div_of_le (by norm_num) hpi2) (by positivity) (by positivity)
        _ = (M : ℝ) := by ring
    calc ‖s‖ * ((1 / Real.pi) * ‖S_osc‖)
        = (‖s‖ * (1 / Real.pi)) * ‖S_osc‖ := by ring
      _ ≤ (M : ℝ) * (2 * (M : ℝ) ^ (-σ' - 1)) :=
          mul_le_mul hcoeff hsum_le (norm_nonneg _) hM_pos.le
      _ = 2 * (M : ℝ) ^ (-σ') := by
          have hpow : (M : ℝ) * (M : ℝ) ^ (-σ' - 1) = (M : ℝ) ^ (-σ') := by
            calc (M : ℝ) * (M : ℝ) ^ (-σ' - 1)
                = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (-σ' - 1) := by rw [Real.rpow_one]
              _ = (M : ℝ) ^ (1 + (-σ' - 1)) := (Real.rpow_add hM_pos _ _).symm
              _ = (M : ℝ) ^ (-σ') := by congr 1; ring
          calc (M : ℝ) * (2 * (M : ℝ) ^ (-σ' - 1))
              = 2 * ((M : ℝ) * (M : ℝ) ^ (-σ' - 1)) := by ring
            _ = 2 * (M : ℝ) ^ (-σ') := by rw [hpow]
  rw [hD_split, mul_add]
  have htri :
      ‖-(1 / 2 : ℂ) * ((M : ℝ) : ℂ) ^ (-s) +
          (riemannZeta s - Stone7Step51Mobile.emApprox (M + L) s) +
          (s / 12) * (((M + L : ℕ) : ℝ) : ℂ) ^ (-s - 1) -
          (s * sumD1 + s * sumD2)‖ ≤
      ‖-(1 / 2 : ℂ) * ((M : ℝ) : ℂ) ^ (-s)‖ +
        ‖riemannZeta s - Stone7Step51Mobile.emApprox (M + L) s‖ +
        ‖(s / 12) * (((M + L : ℕ) : ℝ) : ℂ) ^ (-s - 1)‖ +
        ‖s * sumD1‖ + ‖s * sumD2‖ := by
    calc _ ≤ ‖-(1 / 2 : ℂ) * ((M : ℝ) : ℂ) ^ (-s) +
              (riemannZeta s - Stone7Step51Mobile.emApprox (M + L) s) +
              (s / 12) * (((M + L : ℕ) : ℝ) : ℂ) ^ (-s - 1)‖ +
            ‖s * sumD1 + s * sumD2‖ :=
          norm_sub_le _ _
      _ ≤ (‖-(1 / 2 : ℂ) * ((M : ℝ) : ℂ) ^ (-s) +
              (riemannZeta s - Stone7Step51Mobile.emApprox (M + L) s)‖ +
            ‖(s / 12) * (((M + L : ℕ) : ℝ) : ℂ) ^ (-s - 1)‖) +
            (‖s * sumD1‖ + ‖s * sumD2‖) :=
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ ((‖-(1 / 2 : ℂ) * ((M : ℝ) : ℂ) ^ (-s)‖ +
              ‖riemannZeta s - Stone7Step51Mobile.emApprox (M + L) s‖) +
            ‖(s / 12) * (((M + L : ℕ) : ℝ) : ℂ) ^ (-s - 1)‖) +
            (‖s * sumD1‖ + ‖s * sumD2‖) :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ = _ := by ring
  have hsum_all := le_trans htri
    (add_le_add (add_le_add (add_le_add (add_le_add hA hB) hC) hD1) hD2)
  have hfinal : (1 / 2 : ℝ) * (M : ℝ) ^ (-σ') + (1 / 2 : ℝ) * (M : ℝ) ^ (-σ') +
      (1 / 6 : ℝ) * (M : ℝ) ^ (-σ') + (1 + 1 / σ') * (M : ℝ) ^ (-σ') +
      2 * (M : ℝ) ^ (-σ') ≤ (5 + 1 / σ') * (M : ℝ) ^ (-σ') := by
    have hnn : 0 ≤ (M : ℝ) ^ (-σ') := Real.rpow_nonneg hM_pos.le _
    nlinarith
  exact le_trans hsum_all hfinal

/-! ### Part 4: Unconditional `√T`-Length AFE Vertical `L²` Energy Bound (`hAFE` Discharged!) -/

/-- Explicit closed-form `C_AFE(σ)` constant for the unconditional `√T`-length AFE
    vertical `L²` energy theorem `afe_tail_vertical_L2_unconditional_v0183`. -/
noncomputable def unconditionalAFEConst (σ : ℝ) : ℝ :=
  300 / (σ - 1 / 2) + 48 / (1 - σ) + 2500

private lemma integral_inv_sq_add_sq_le {c a b : ℝ} (hc : 0 < c) (hab : a ≤ b) :
    ∫ v in a..b, 1 / (c ^ 2 + v ^ 2) ≤ 4 / c := by
  have hden_ne : ∀ v : ℝ, c ^ 2 + v ^ 2 ≠ 0 := fun v => (by positivity : 0 < c ^ 2 + v ^ 2).ne'
  have hpos_tail : ∀ x y : ℝ, c ≤ x → x ≤ y →
      ∫ v in x..y, 1 / (c ^ 2 + v ^ 2) ≤ 1 / c := by
    intro x y hx hxy
    have hx_pos : 0 < x := lt_of_lt_of_le hc hx
    have h1 : ContinuousOn (fun v : ℝ => 1 / (c ^ 2 + v ^ 2)) (Set.uIcc x y) := by
      intro v _
      exact (continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2))
        (hden_ne v)).continuousWithinAt
    have h2 : ContinuousOn (fun v : ℝ => 1 / v ^ 2) (Set.uIcc x y) := by
      intro v hv
      rw [Set.uIcc_of_le hxy] at hv
      exact (continuousAt_const.div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (lt_of_lt_of_le hx_pos hv.1).ne')).continuousWithinAt
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hxy h1.intervalIntegrable h2.intervalIntegrable
      (fun v hv => one_div_le_one_div_of_le (sq_pos_of_pos (lt_of_lt_of_le hx_pos hv.1)) (by nlinarith))
    have hd : ∀ v ∈ Set.uIcc x y, HasDerivAt (fun t : ℝ => -t⁻¹) (1 / v ^ 2) v := by
      intro v hv
      rw [Set.uIcc_of_le hxy] at hv
      have hv_ne : v ≠ 0 := (lt_of_lt_of_le hx_pos hv.1).ne'
      convert (hasDerivAt_inv hv_ne).neg using 1
      simp [one_div]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd h2.intervalIntegrable] at hmono
    have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    have hx_inv : x⁻¹ ≤ c⁻¹ := inv_anti₀ hc hx
    have hy_nn : 0 ≤ y⁻¹ := by positivity
    rw [one_div]
    linarith
  have hneg_tail : ∀ x y : ℝ, x ≤ y → y ≤ -c →
      ∫ v in x..y, 1 / (c ^ 2 + v ^ 2) ≤ 1 / c := by
    intro x y hxy hy
    have hcomp := intervalIntegral.integral_comp_neg (fun v : ℝ => 1 / (c ^ 2 + v ^ 2))
      (a := -y) (b := -x)
    simp only [neg_sq, neg_neg] at hcomp
    rw [← hcomp]
    exact hpos_tail (-y) (-x) (by linarith) (by linarith)
  have hmid : ∀ x y : ℝ, -c ≤ x → x ≤ y → y ≤ c →
      ∫ v in x..y, 1 / (c ^ 2 + v ^ 2) ≤ 2 / c := by
    intro x y hx hxy hy
    have h1 : ContinuousOn (fun v : ℝ => 1 / (c ^ 2 + v ^ 2)) (Set.uIcc x y) := by
      intro v _
      exact (continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2))
        (hden_ne v)).continuousWithinAt
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hxy h1.intervalIntegrable
      intervalIntegrable_const
      (fun v _ => one_div_le_one_div_of_le (sq_pos_of_pos hc) (by nlinarith))
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    calc ∫ v in x..y, 1 / (c ^ 2 + v ^ 2)
        ≤ (y - x) * (1 / c ^ 2) := hmono
      _ ≤ (2 * c) * (1 / c ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2 / c := by field_simp [hc.ne']
  have hcont : Continuous (fun v : ℝ => 1 / (c ^ 2 + v ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) hden_ne
  set A : ℝ := min a (-c)
  set B : ℝ := max b c
  have hAa : A ≤ a := min_le_left _ _
  have hbB : b ≤ B := le_max_left _ _
  have hAc : A ≤ -c := min_le_right _ _
  have hcB : c ≤ B := le_max_right _ _
  have hsub : ∫ v in a..b, 1 / (c ^ 2 + v ^ 2) ≤ ∫ v in A..B, 1 / (c ^ 2 + v ^ 2) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable A a) (hcont.intervalIntegrable a b)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable A b) (hcont.intervalIntegrable b B)
    have hnn1 : 0 ≤ ∫ v in A..a, 1 / (c ^ 2 + v ^ 2) :=
      intervalIntegral.integral_nonneg hAa (fun v _ => by positivity)
    have hnn2 : 0 ≤ ∫ v in b..B, 1 / (c ^ 2 + v ^ 2) :=
      intervalIntegral.integral_nonneg hbB (fun v _ => by positivity)
    linarith
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hcont.intervalIntegrable A (-c)) (hcont.intervalIntegrable (-c) c)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hcont.intervalIntegrable A c) (hcont.intervalIntegrable c B)
  have hb1 := hneg_tail A (-c) hAc le_rfl
  have hb2 := hmid (-c) c le_rfl (by linarith) le_rfl
  have hb3 := hpos_tail c B le_rfl hcB
  have hsum4 : 1 / c + 2 / c + 1 / c = 4 / c := by ring
  linarith

private lemma tail_dirichlet_sum_le {K M : ℕ} {σ' : ℝ}
    (hK : 1 ≤ K) (hKM : K ≤ M) (hσ : 1 / 2 < σ') :
    ∑ n ∈ Finset.Icc (K + 1) M, (n : ℝ) ^ (-2 * σ') ≤
      (K : ℝ) ^ (1 - 2 * σ') / (2 * σ' - 1) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hK)
  have h2σ : 0 < 2 * σ' - 1 := by linarith
  have hstep : ∀ n : ℕ, K + 1 ≤ n →
      (n : ℝ) ^ (-2 * σ') ≤ ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-2 * σ') := by
    intro n hn
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 1 ≤ n - 1 := by omega
      exact_mod_cast (Nat.succ_le_iff.mp this)
    have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hlen : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; ring
    have hc : ContinuousOn (fun x : ℝ => x ^ (-2 * σ')) (Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := by
      intro x hx
      rw [Set.uIcc_of_le hle] at hx
      exact (Real.continuousAt_rpow_const x (-2 * σ')
        (Or.inl (lt_of_lt_of_le hn1_pos hx.1).ne')).continuousWithinAt
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle
      intervalIntegrable_const hc.intervalIntegrable
      (fun x hx => Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hn1_pos hx.1) hx.2 (by linarith))
    simp only [intervalIntegral.integral_const, hlen, smul_eq_mul, one_mul] at hmono
    exact hmono
  have hrec : ∀ j : ℕ,
      ∑ n ∈ Finset.Icc (K + 1) (K + j), (n : ℝ) ^ (-2 * σ') ≤
        (K : ℝ) ^ (1 - 2 * σ') / (2 * σ' - 1) - ((K + j : ℕ) : ℝ) ^ (1 - 2 * σ') / (2 * σ' - 1) := by
    intro j
    induction j with
    | zero =>
      have hempty : Finset.Icc (K + 1) (K + 0) = ∅ := by
        ext n
        simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
        omega
      rw [hempty, Finset.sum_empty, add_zero, sub_self]
    | succ j ihj =>
      have hIcc : Finset.Icc (K + 1) (K + (j + 1)) =
          insert (K + (j + 1)) (Finset.Icc (K + 1) (K + j)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have h1 := hstep (K + (j + 1)) (by omega)
      have hsub : K + (j + 1) - 1 = K + j := by omega
      rw [hsub] at h1
      have ha_pos : (0 : ℝ) < ((K + j : ℕ) : ℝ) := by
        have : 1 ≤ K + j := by omega
        exact_mod_cast (Nat.succ_le_iff.mp this)
      have hle : ((K + j : ℕ) : ℝ) ≤ ((K + (j + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : K + j ≤ K + (j + 1))
      have hd : ∀ x ∈ Set.uIcc ((K + j : ℕ) : ℝ) ((K + (j + 1) : ℕ) : ℝ),
          HasDerivAt (fun t : ℝ => -(t ^ (1 - 2 * σ') / (2 * σ' - 1))) (x ^ (-2 * σ')) x := by
        intro x hx
        rw [Set.uIcc_of_le hle] at hx
        have hxp : 0 < x := lt_of_lt_of_le ha_pos hx.1
        have h := ((Real.hasDerivAt_rpow_const (p := 1 - 2 * σ') (Or.inl hxp.ne')).div_const
          (2 * σ' - 1)).neg
        convert h using 1
        have hexp : 1 - 2 * σ' - 1 = -2 * σ' := by ring
        rw [hexp]
        field_simp [h2σ.ne']
        ring
      have hc : ContinuousOn (fun x : ℝ => x ^ (-2 * σ'))
          (Set.uIcc ((K + j : ℕ) : ℝ) ((K + (j + 1) : ℕ) : ℝ)) := by
        intro x hx
        rw [Set.uIcc_of_le hle] at hx
        exact (Real.continuousAt_rpow_const x (-2 * σ')
          (Or.inl (lt_of_lt_of_le ha_pos hx.1).ne')).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable] at h1
      linarith
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hKM
  have h1 := hrec j
  have hnn : 0 ≤ ((K + j : ℕ) : ℝ) ^ (1 - 2 * σ') / (2 * σ' - 1) := by
    exact div_nonneg (Real.rpow_nonneg (by positivity) _) h2σ.le
  linarith

private lemma norm_add_add_sq_le (x y z : ℂ) :
    ‖x + y + z‖ ^ 2 ≤ 3 * ‖x‖ ^ 2 + 3 * ‖y‖ ^ 2 + 3 * ‖z‖ ^ 2 := by
  have h1 : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
    le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
  have h2 : ‖x + y + z‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖z‖ - ‖x‖)]

private lemma zetaPartialSum_diff_eq_dirichletPoly {K M : ℕ} (hKM : K ≤ M) (σ' v : ℝ) :
    ZeroDensityMeanSquareBridge.zetaPartialSum M ((σ' : ℂ) + (v : ℂ) * Complex.I) -
        ZeroDensityMeanSquareBridge.zetaPartialSum K ((σ' : ℂ) + (v : ℂ) * Complex.I) =
      ZeroDensityEstimate.dirichletPoly M (fun n => if K < n then (1 : ℂ) else 0) σ' v := by
  unfold ZeroDensityMeanSquareBridge.zetaPartialSum ZeroDensityEstimate.dirichletPoly
  have hsub_fin : Finset.Icc 1 M = Finset.Icc 1 K ∪ Finset.Icc (K + 1) M := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) M) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsub_fin, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [Finset.sum_union hdisj]
  have hzero : ∑ n ∈ Finset.Icc 1 K,
      ((if K < n then (1 : ℂ) else 0) * ((((n : ℝ) ^ (-σ')) : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((v * Real.log (n : ℝ) : ℝ) : ℂ))) = 0 := by
    refine Finset.sum_eq_zero (fun n hn => ?_)
    have hnk : ¬ K < n := by have := (Finset.mem_Icc.mp hn).2; omega
    simp [hnk]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn1 : K < n := by have := (Finset.mem_Icc.mp hn).1; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  simp only [hn1, ↓reduceIte, one_mul]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),
    ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le,
    Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast; ring

private lemma afe_split_I1_le {σ T σ' a b : ℝ} {K M : ℕ}
    (hσ_lo : (1 : ℝ) / 2 < σ) (hT : (3 : ℝ) ≤ T) (hlogT_gt1 : 1 < Real.log T)
    (hσ'_lo_half : (1 : ℝ) / 2 < σ') (hσ'_hi_one : σ' < 1)
    (h2σ'_lb : σ - 1 / 2 ≤ 2 * σ' - 1)
    (hK_def : K = Nat.floor (Real.sqrt T)) (hK1 : 1 ≤ K) (hKM : K ≤ M)
    (hM_ge1 : 1 ≤ M) (hM_le_2T : (M : ℝ) ≤ 2 * T)
    (hab : a ≤ b) (hlen : b - a ≤ 2 * T) :
    ∫ v in a..b,
      ‖ZeroDensityMeanSquareBridge.zetaPartialSum M ((σ' : ℂ) + (v : ℂ) * Complex.I) -
        ZeroDensityMeanSquareBridge.zetaPartialSum K ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 ≤
      (100 / (σ - 1 / 2)) * T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ) := by
  have hT_pos : 0 < T := by linarith
  let a_tail : ℕ → ℂ := fun n => if K < n then (1 : ℂ) else 0
  simp_rw [zetaPartialSum_diff_eq_dirichletPoly hKM σ']
  have hmv := ZeroDensityEstimate.dirichletPoly_mean_value_on_interval M a_tail σ' a b hM_ge1 hab
  have hcoeff_sum :
      ∑ n ∈ Finset.Icc 1 M, ‖a_tail n‖ ^ 2 * (n : ℝ) ^ (-2 * σ') =
        ∑ n ∈ Finset.Icc (K + 1) M, (n : ℝ) ^ (-2 * σ') := by
    have hsub_fin : Finset.Icc 1 M = Finset.Icc 1 K ∪ Finset.Icc (K + 1) M := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) M) := by
      rw [Finset.disjoint_left]
      intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsub_fin, Finset.sum_union hdisj]
    have hz : ∑ n ∈ Finset.Icc 1 K, ‖a_tail n‖ ^ 2 * (n : ℝ) ^ (-2 * σ') = 0 := by
      refine Finset.sum_eq_zero (fun n hn => ?_)
      have hnk : ¬ K < n := by have := (Finset.mem_Icc.mp hn).2; omega
      simp [a_tail, hnk]
    rw [hz, zero_add]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hkn : K < n := by have := (Finset.mem_Icc.mp hn).1; omega
    simp [a_tail, hkn]
  rw [hcoeff_sum] at hmv
  have htail := tail_dirichlet_sum_le hK1 hKM hσ'_lo_half
  have hK_ge : (1 / 2 : ℝ) * Real.sqrt T ≤ (K : ℝ) := by
    have h1 : Real.sqrt T < (K : ℝ) + 1 := by
      rw [hK_def]; exact Nat.lt_floor_add_one (Real.sqrt T)
    have h2 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    linarith
  have hK_pow : (K : ℝ) ^ (1 - 2 * σ') ≤ 2 * T ^ ((1 : ℝ) / 2 - σ') := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hK_ge (by linarith : 1 - 2 * σ' ≤ 0)
    have h2 : ((1 / 2 : ℝ) * Real.sqrt T) ^ (1 - 2 * σ') =
        (1 / 2 : ℝ) ^ (1 - 2 * σ') * (Real.sqrt T) ^ (1 - 2 * σ') :=
      Real.mul_rpow (by norm_num) (Real.sqrt_nonneg T)
    have h3 : (1 / 2 : ℝ) ^ (1 - 2 * σ') ≤ 2 := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      have : -(1 - 2 * σ') ≤ 1 := by linarith
      calc (2 : ℝ) ^ (-(1 - 2 * σ')) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) this
        _ = 2 := Real.rpow_one 2
    have h4 : (Real.sqrt T) ^ (1 - 2 * σ') = T ^ ((1 : ℝ) / 2 - σ') := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]
      congr 1; ring
    rw [h2, h4] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hT_pos.le _))
  have htail_T : (K : ℝ) ^ (1 - 2 * σ') / (2 * σ' - 1) ≤
      (2 / (σ - 1 / 2)) * T ^ ((1 : ℝ) / 2 - σ') := by
    calc (K : ℝ) ^ (1 - 2 * σ') / (2 * σ' - 1)
        ≤ (2 * T ^ ((1 : ℝ) / 2 - σ')) / (σ - 1 / 2) :=
          div_le_div₀ (by positivity) hK_pow (by linarith) h2σ'_lb
      _ = (2 / (σ - 1 / 2)) * T ^ ((1 : ℝ) / 2 - σ') := by ring
  have hlogM : Real.log (M : ℝ) ≤ 2 * Real.log T := by
    have h1 : Real.log (M : ℝ) ≤ Real.log (2 * T) :=
      Real.log_le_log (by positivity) hM_le_2T
    rw [Real.log_mul (by norm_num) hT_pos.ne'] at h1
    have hlog2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hpre : (b - a) + 4 * (M : ℝ) * (1 + Real.log (M : ℝ)) ≤ 50 * T * Real.log T := by
    nlinarith
  have hlog5 : Real.log T ≤ (Real.log T) ^ (5 : ℕ) := by
    calc Real.log T = (Real.log T) ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ (Real.log T) ^ (5 : ℕ) := pow_le_pow_right₀ hlogT_gt1.le (by norm_num)
  calc ∫ v in a..b, ‖ZeroDensityEstimate.dirichletPoly M a_tail σ' v‖ ^ 2
      ≤ ((b - a) + 4 * (M : ℝ) * (1 + Real.log (M : ℝ))) *
          ((2 / (σ - 1 / 2)) * T ^ ((1 : ℝ) / 2 - σ')) :=
        le_trans hmv (mul_le_mul_of_nonneg_left (le_trans htail htail_T) (by positivity))
    _ ≤ (50 * T * Real.log T) * ((2 / (σ - 1 / 2)) * T ^ ((1 : ℝ) / 2 - σ')) :=
        mul_le_mul_of_nonneg_right hpre (by positivity)
    _ = (100 / (σ - 1 / 2)) * (T * T ^ ((1 : ℝ) / 2 - σ')) * Real.log T := by ring
    _ = (100 / (σ - 1 / 2)) * T ^ ((3 : ℝ) / 2 - σ') * Real.log T := by
        have hTpow : T * T ^ ((1 : ℝ) / 2 - σ') = T ^ ((3 : ℝ) / 2 - σ') := by
          calc T * T ^ ((1 : ℝ) / 2 - σ')
              = T ^ (1 : ℝ) * T ^ ((1 : ℝ) / 2 - σ') := by rw [Real.rpow_one]
            _ = T ^ (1 + ((1 : ℝ) / 2 - σ')) := (Real.rpow_add hT_pos _ _).symm
            _ = T ^ ((3 : ℝ) / 2 - σ') := by congr 1; ring
        rw [hTpow]
    _ ≤ (100 / (σ - 1 / 2)) * T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ) :=
        mul_le_mul_of_nonneg_left hlog5 (by positivity)

private lemma afe_split_I2_le {σ T σ' a b : ℝ} {M : ℕ}
    (hσ_hi : σ < 1) (hT : (3 : ℝ) ≤ T) (hlogT_gt1 : 1 < Real.log T)
    (hσ'_lo_half : (1 : ℝ) / 2 < σ') (hσ'_hi_one : σ' < 1)
    (h1σ'_lb : (1 - σ) / 2 ≤ 1 - σ')
    (hM_ge1 : 1 ≤ M) (hM_le_2T : (M : ℝ) ≤ 2 * T) (hab : a ≤ b) :
    ∫ v in a..b,
      ‖((M : ℝ) : ℂ) ^ (1 - ((σ' : ℂ) + (v : ℂ) * Complex.I)) /
        (((σ' : ℂ) + (v : ℂ) * Complex.I) - 1)‖ ^ 2 ≤
      (16 / (1 - σ)) * T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ) := by
  have hT_pos : 0 < T := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hM_ge1)
  have hpt : ∀ v : ℝ,
      ‖((M : ℝ) : ℂ) ^ (1 - ((σ' : ℂ) + (v : ℂ) * Complex.I)) /
        (((σ' : ℂ) + (v : ℂ) * Complex.I) - 1)‖ ^ 2 =
      (M : ℝ) ^ (2 - 2 * σ') * (1 / ((1 - σ') ^ 2 + v ^ 2)) := by
    intro v
    rw [norm_div, div_pow]
    have hnum : ‖((M : ℝ) : ℂ) ^ (1 - ((σ' : ℂ) + (v : ℂ) * Complex.I))‖ ^ 2 =
        (M : ℝ) ^ (2 - 2 * σ') := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hM_pos]
      have hre : (1 - ((σ' : ℂ) + (v : ℂ) * Complex.I)).re = 1 - σ' := by
        simp [Complex.add_re, Complex.mul_re]
      rw [hre, ← Real.rpow_natCast ((M : ℝ) ^ (1 - σ')) 2, ← Real.rpow_mul hM_pos.le]
      congr 1; push_cast; ring
    have hden : ‖((σ' : ℂ) + (v : ℂ) * Complex.I) - 1‖ ^ 2 = (1 - σ') ^ 2 + v ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      ring
    rw [hnum, hden]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]
  have hint := integral_inv_sq_add_sq_le (c := 1 - σ') (by linarith) hab
  have hMpow : (M : ℝ) ^ (2 - 2 * σ') ≤ 2 * T ^ ((3 : ℝ) / 2 - σ') := by
    have h1 : (M : ℝ) ^ (2 - 2 * σ') ≤ (2 * T) ^ (2 - 2 * σ') :=
      Real.rpow_le_rpow hM_pos.le hM_le_2T (by linarith)
    rw [Real.mul_rpow (by norm_num) hT_pos.le] at h1
    have h2 : (2 : ℝ) ^ (2 - 2 * σ') ≤ 2 := by
      calc (2 : ℝ) ^ (2 - 2 * σ') ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have h3 : T ^ (2 - 2 * σ') ≤ T ^ ((3 : ℝ) / 2 - σ') :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact le_trans h1 (mul_le_mul h2 h3 (Real.rpow_nonneg hT_pos.le _) (by norm_num))
  have h4div : 4 / (1 - σ') ≤ 8 / (1 - σ) := by
    calc 4 / (1 - σ') ≤ 4 / ((1 - σ) / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith) h1σ'_lb
      _ = 8 / (1 - σ) := by rw [div_div_eq_mul_div]; ring
  have hlog5_ge1 : (1 : ℝ) ≤ (Real.log T) ^ (5 : ℕ) :=
    one_le_pow₀ hlogT_gt1.le
  calc (M : ℝ) ^ (2 - 2 * σ') * ∫ v in a..b, 1 / ((1 - σ') ^ 2 + v ^ 2)
      ≤ (2 * T ^ ((3 : ℝ) / 2 - σ')) * (8 / (1 - σ)) :=
        mul_le_mul hMpow (le_trans hint h4div)
          (intervalIntegral.integral_nonneg hab (fun v _ => by positivity)) (by positivity)
    _ = (16 / (1 - σ)) * T ^ ((3 : ℝ) / 2 - σ') * 1 := by ring
    _ ≤ (16 / (1 - σ)) * T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ) :=
        mul_le_mul_of_nonneg_left hlog5_ge1 (by positivity)

private lemma afe_split_I3_le {T σ' a b : ℝ} {M : ℕ}
    (hT : (3 : ℝ) ≤ T) (hlogT_gt1 : 1 < Real.log T)
    (hσ'_lo_half : (1 : ℝ) / 2 < σ') (hσ'_hi_one : σ' < 1)
    (hM_ge1 : 1 ≤ M) (hM_ge_T : T ≤ (M : ℝ))
    (hab : a ≤ b) (hlen : b - a ≤ 2 * T) (hv_le_M : ∀ v ∈ Set.Icc a b, |v| ≤ (M : ℝ))
    (hc_f3 : Continuous (fun v : ℝ =>
      riemannZeta ((σ' : ℂ) + (v : ℂ) * Complex.I) -
        ZeroDensityMeanSquareBridge.zetaPartialSum M ((σ' : ℂ) + (v : ℂ) * Complex.I) -
        ((M : ℝ) : ℂ) ^ (1 - ((σ' : ℂ) + (v : ℂ) * Complex.I)) /
          (((σ' : ℂ) + (v : ℂ) * Complex.I) - 1))) :
    ∫ v in a..b,
      ‖riemannZeta ((σ' : ℂ) + (v : ℂ) * Complex.I) -
        ZeroDensityMeanSquareBridge.zetaPartialSum M ((σ' : ℂ) + (v : ℂ) * Complex.I) -
        ((M : ℝ) : ℂ) ^ (1 - ((σ' : ℂ) + (v : ℂ) * Complex.I)) /
          (((σ' : ℂ) + (v : ℂ) * Complex.I) - 1)‖ ^ 2 ≤
      800 * T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ) := by
  have hT_pos : 0 < T := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hM_ge1)
  have hpt : ∀ v ∈ Set.Icc a b,
      ‖riemannZeta ((σ' : ℂ) + (v : ℂ) * Complex.I) -
        ZeroDensityMeanSquareBridge.zetaPartialSum M ((σ' : ℂ) + (v : ℂ) * Complex.I) -
        ((M : ℝ) : ℂ) ^ (1 - ((σ' : ℂ) + (v : ℂ) * Complex.I)) /
          (((σ' : ℂ) + (v : ℂ) * Complex.I) - 1)‖ ^ 2 ≤
      49 * (M : ℝ) ^ (-2 * σ') := by
    intro v hv
    have h1 := norm_riemannZeta_sub_zetaPartialSum_sub_pole_le hM_ge1
      (by linarith : 0 < σ') hσ'_hi_one (hv_le_M v hv)
    have h5 : 5 + 1 / σ' ≤ 7 := by
      have : 1 / σ' ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have h2 :
        ‖riemannZeta ((σ' : ℂ) + (v : ℂ) * Complex.I) -
          ZeroDensityMeanSquareBridge.zetaPartialSum M ((σ' : ℂ) + (v : ℂ) * Complex.I) -
          ((M : ℝ) : ℂ) ^ (1 - ((σ' : ℂ) + (v : ℂ) * Complex.I)) /
            (((σ' : ℂ) + (v : ℂ) * Complex.I) - 1)‖ ≤
        7 * (M : ℝ) ^ (-σ') :=
      le_trans h1 (mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hM_pos.le _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h2 2
    calc _ ≤ (7 * (M : ℝ) ^ (-σ')) ^ 2 := hsq
      _ = 49 * ((M : ℝ) ^ (-σ')) ^ 2 := by ring
      _ = 49 * (M : ℝ) ^ (-2 * σ') := by
          rw [← Real.rpow_natCast ((M : ℝ) ^ (-σ')) 2, ← Real.rpow_mul hM_pos.le]
          congr 2; push_cast; ring
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
    ((hc_f3.norm.pow 2).intervalIntegrable a b) intervalIntegrable_const hpt
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hMpow : (M : ℝ) ^ (-2 * σ') ≤ T ^ (-2 * σ') :=
    Real.rpow_le_rpow_of_nonpos hT_pos hM_ge_T (by linarith)
  have hTpow : T * T ^ (-2 * σ') ≤ T ^ ((3 : ℝ) / 2 - σ') := by
    have heq : T * T ^ (-2 * σ') = T ^ (1 - 2 * σ') := by
      calc T * T ^ (-2 * σ')
          = T ^ (1 : ℝ) * T ^ (-2 * σ') := by rw [Real.rpow_one]
        _ = T ^ (1 + (-2 * σ')) := (Real.rpow_add hT_pos _ _).symm
        _ = T ^ (1 - 2 * σ') := by congr 1; ring
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hlog5_ge1 : (1 : ℝ) ≤ (Real.log T) ^ (5 : ℕ) := one_le_pow₀ hlogT_gt1.le
  calc _ ≤ (b - a) * (49 * (M : ℝ) ^ (-2 * σ')) := hmono
    _ ≤ (2 * T) * (49 * T ^ (-2 * σ')) :=
        mul_le_mul hlen (mul_le_mul_of_nonneg_left hMpow (by norm_num)) (by positivity) (by positivity)
    _ = 98 * (T * T ^ (-2 * σ')) := by ring
    _ ≤ 800 * T ^ ((3 : ℝ) / 2 - σ') * 1 := by
        have hnn : 0 ≤ T ^ ((3 : ℝ) / 2 - σ') := Real.rpow_nonneg hT_pos.le _
        nlinarith
    _ ≤ 800 * T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ) :=
        mul_le_mul_of_nonneg_left hlog5_ge1 (by positivity)

/-- **THEOREM 183.3 (`afe_tail_vertical_L2_unconditional_v0183` — UNCONDITIONAL)**:
    Discharges the `v0.182.0` `√T`-length AFE vertical `L²` tail energy hypothesis `hAFE`
    100% unconditionally for every `1/2 < σ < 1`, `3 ≤ T`, and every `σ'` in the dynamic
    collar `[σ - sharpCollarRadius σ T, σ + sharpCollarRadius σ T]`. -/
theorem afe_tail_vertical_L2_unconditional_v0183 {σ T σ' : ℝ}
    (hσ_lo : (1 : ℝ) / 2 < σ) (hσ_hi : σ < 1) (hT : (3 : ℝ) ≤ T)
    (hσ'_lo : σ - ZeroDensitySharpExponentBridge.sharpCollarRadius σ T ≤ σ')
    (hσ'_hi : σ' ≤ σ + ZeroDensitySharpExponentBridge.sharpCollarRadius σ T) :
    (∫ v in (-(1 / Real.log (Nat.floor T : ℝ)) -
              ZeroDensitySharpExponentBridge.sharpCollarRadius σ T)..
            (T + 1 / Real.log (Nat.floor T : ℝ) +
              ZeroDensitySharpExponentBridge.sharpCollarRadius σ T),
      ‖riemannZeta ((σ' : ℂ) + (v : ℂ) * Complex.I) -
        ZeroDensityMeanSquareBridge.zetaPartialSum (Nat.floor (Real.sqrt T))
          ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) ≤
      unconditionalAFEConst σ * T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ) := by
  set N : ℕ := Nat.floor T
  set K : ℕ := Nat.floor (Real.sqrt T)
  set M : ℕ := N + 3
  set r : ℝ := ZeroDensitySharpExponentBridge.sharpCollarRadius σ T
  set r0 : ℝ := ZeroDensityUnconditionalExplicitBridge.collarRadius σ
  set a : ℝ := -(1 / Real.log (N : ℝ)) - r
  set b : ℝ := T + 1 / Real.log (N : ℝ) + r
  have hT_pos : 0 < T := by linarith
  have hlogT_gt1 : 1 < Real.log T := by
    have h3 : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h3 hT)
    rwa [Real.log_exp] at this
  have hN3 : 3 ≤ N := Nat.le_floor (by exact_mod_cast hT)
  have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have h3 : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h3 hN_ge3)
    rwa [Real.log_exp] at this
  have hr_pos : 0 < r := ZeroDensitySharpExponentBridge.sharpCollarRadius_pos hσ_lo hσ_hi hT
  have hr_le_r0 : r ≤ r0 := ZeroDensitySharpExponentBridge.sharpCollarRadius_le_collar σ T
  have hr0_le_lo : r0 ≤ (σ - 1 / 2) / 2 := min_le_left _ _
  have hr0_le_hi : r0 ≤ (1 - σ) / 2 := min_le_right _ _
  have hr_le_half : r ≤ 1 / 2 := by linarith
  have hσ'_lo_half : 1 / 2 < σ' := by linarith
  have hσ'_hi_one : σ' < 1 := by linarith
  have h2σ'_lb : σ - 1 / 2 ≤ 2 * σ' - 1 := by linarith
  have h1σ'_lb : (1 - σ) / 2 ≤ 1 - σ' := by linarith
  have hNT : (N : ℝ) ≤ T := Nat.floor_le hT_pos.le
  have hT_lt_N1 : T < (N : ℝ) + 1 := Nat.lt_floor_add_one T
  have hM_ge1 : 1 ≤ M := by omega
  have hM_ge_T2 : T + 2 ≤ (M : ℝ) := by
    have : (M : ℝ) = (N : ℝ) + 3 := by simp [M]
    linarith
  have hM_le_2T : (M : ℝ) ≤ 2 * T := by
    have : (M : ℝ) = (N : ℝ) + 3 := by simp [M]
    linarith
  have hK1 : 1 ≤ K := Nat.le_floor (by
    have : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    exact le_trans this (Real.sqrt_le_sqrt hT))
  have hKM : K ≤ M := by
    have hsq_le : Real.sqrt T ≤ T := by
      rw [Real.sqrt_le_left hT_pos.le]; nlinarith
    have hKN : K ≤ N := Nat.floor_mono hsq_le
    omega
  have hab : a ≤ b := by
    have : 0 < 1 / Real.log (N : ℝ) := by positivity
    linarith
  have h1logN : 1 / Real.log (N : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hlen : b - a ≤ 2 * T := by linarith
  have hv_le_M : ∀ v ∈ Set.Icc a b, |v| ≤ (M : ℝ) := by
    intro v hv
    rw [abs_le]
    constructor <;> linarith [hv.1, hv.2]
  let f1 : ℝ → ℂ := fun v =>
    ZeroDensityMeanSquareBridge.zetaPartialSum M ((σ' : ℂ) + (v : ℂ) * Complex.I) -
      ZeroDensityMeanSquareBridge.zetaPartialSum K ((σ' : ℂ) + (v : ℂ) * Complex.I)
  let f2 : ℝ → ℂ := fun v =>
    ((M : ℝ) : ℂ) ^ (1 - ((σ' : ℂ) + (v : ℂ) * Complex.I)) /
      (((σ' : ℂ) + (v : ℂ) * Complex.I) - 1)
  let f3 : ℝ → ℂ := fun v =>
    riemannZeta ((σ' : ℂ) + (v : ℂ) * Complex.I) -
      ZeroDensityMeanSquareBridge.zetaPartialSum M ((σ' : ℂ) + (v : ℂ) * Complex.I) - f2 v
  have hf_eq : ∀ v : ℝ,
      riemannZeta ((σ' : ℂ) + (v : ℂ) * Complex.I) -
        ZeroDensityMeanSquareBridge.zetaPartialSum K ((σ' : ℂ) + (v : ℂ) * Complex.I) =
      f1 v + f2 v + f3 v := fun v => by simp only [f1, f2, f3]; ring
  have hc_line : Continuous (fun v : ℝ => (σ' : ℂ) + (v : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hc_f1 : Continuous f1 := by
    have hfun : f1 = ZeroDensityEstimate.dirichletPoly M (fun n => if K < n then (1 : ℂ) else 0) σ' :=
      funext (zetaPartialSum_diff_eq_dirichletPoly hKM σ')
    rw [hfun]
    unfold ZeroDensityEstimate.dirichletPoly
    exact continuous_sum_complex (Finset.Icc 1 M) _ (fun n _ =>
      continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const))).neg)))
  have hc_f2 : Continuous f2 := by
    unfold f2
    have hM_cne : ((M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have hnum : Continuous (fun v : ℝ => ((M : ℝ) : ℂ) ^ (1 - ((σ' : ℂ) + (v : ℂ) * Complex.I))) := by
      have h1 : Continuous (fun v : ℝ => Complex.exp (Complex.log ((M : ℝ) : ℂ) *
          ((1 : ℂ) - ((σ' : ℂ) + (v : ℂ) * Complex.I)))) :=
        Complex.continuous_exp.comp
          (continuous_const.mul ((continuous_const (y := (1 : ℂ))).sub hc_line))
      refine h1.congr (fun v => ?_)
      rw [Complex.cpow_def_of_ne_zero hM_cne]
    refine hnum.div (hc_line.sub continuous_const) (fun v h0 => ?_)
    have := congrArg Complex.re h0
    simp [Complex.add_re, Complex.mul_re] at this
    linarith
  have hc_zeta : Continuous (fun v : ℝ => riemannZeta ((σ' : ℂ) + (v : ℂ) * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro v
    have hne : ((σ' : ℂ) + (v : ℂ) * Complex.I) ≠ 1 := by
      intro h0
      have := congrArg Complex.re h0
      simp [Complex.add_re, Complex.mul_re] at this
      linarith
    exact ContinuousAt.comp (g := riemannZeta)
      (f := fun v : ℝ => (σ' : ℂ) + (v : ℂ) * Complex.I)
      (differentiableAt_riemannZeta hne).continuousAt hc_line.continuousAt
  have hc_part : Continuous (fun v : ℝ =>
      ZeroDensityMeanSquareBridge.zetaPartialSum M ((σ' : ℂ) + (v : ℂ) * Complex.I)) := by
    unfold ZeroDensityMeanSquareBridge.zetaPartialSum
    refine continuous_sum_complex (Finset.Icc 1 M) _ (fun n hn => ?_)
    have hn_cne : ((n : ℕ) : ℂ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1
      exact_mod_cast (by omega : n ≠ 0)
    have h1 : Continuous (fun v : ℝ => Complex.exp (Complex.log ((n : ℕ) : ℂ) *
        -(((σ' : ℂ) + (v : ℂ) * Complex.I)))) :=
      Complex.continuous_exp.comp (continuous_const.mul hc_line.neg)
    refine h1.congr (fun v => ?_)
    rw [Complex.cpow_def_of_ne_zero hn_cne]
  have hc_f3 : Continuous f3 := (hc_zeta.sub hc_part).sub hc_f2
  have hsplit :
      (∫ v in a..b, ‖riemannZeta ((σ' : ℂ) + (v : ℂ) * Complex.I) -
        ZeroDensityMeanSquareBridge.zetaPartialSum K ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) ≤
      3 * (∫ v in a..b, ‖f1 v‖ ^ 2) + 3 * (∫ v in a..b, ‖f2 v‖ ^ 2) +
        3 * (∫ v in a..b, ‖f3 v‖ ^ 2) := by
    simp_rw [hf_eq]
    have hiL : IntervalIntegrable (fun v => ‖f1 v + f2 v + f3 v‖ ^ 2) MeasureTheory.volume a b :=
      (((hc_f1.add hc_f2).add hc_f3).norm.pow 2).intervalIntegrable a b
    have hi1 : IntervalIntegrable (fun v => 3 * ‖f1 v‖ ^ 2) MeasureTheory.volume a b :=
      (continuous_const.mul (hc_f1.norm.pow 2)).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun v => 3 * ‖f2 v‖ ^ 2) MeasureTheory.volume a b :=
      (continuous_const.mul (hc_f2.norm.pow 2)).intervalIntegrable a b
    have hi3 : IntervalIntegrable (fun v => 3 * ‖f3 v‖ ^ 2) MeasureTheory.volume a b :=
      (continuous_const.mul (hc_f3.norm.pow 2)).intervalIntegrable a b
    have hmono := intervalIntegral.integral_mono_on hab hiL ((hi1.add hi2).add hi3)
      (fun v _ => norm_add_add_sq_le (f1 v) (f2 v) (f3 v))
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
    exact hmono
  have hI1 := afe_split_I1_le hσ_lo hT hlogT_gt1 hσ'_lo_half hσ'_hi_one h2σ'_lb
    rfl hK1 hKM hM_ge1 hM_le_2T hab hlen
  have hI2 := afe_split_I2_le hσ_hi hT hlogT_gt1 hσ'_lo_half hσ'_hi_one h1σ'_lb
    hM_ge1 hM_le_2T hab
  have hI3 := afe_split_I3_le hT hlogT_gt1 hσ'_lo_half hσ'_hi_one hM_ge1
    (by linarith) hab hlen hv_le_M hc_f3
  have htot := le_trans hsplit
    (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hI1 (by norm_num))
      (mul_le_mul_of_nonneg_left hI2 (by norm_num)))
      (mul_le_mul_of_nonneg_left hI3 (by norm_num)))
  unfold unconditionalAFEConst
  have hfac : 0 ≤ T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ) := by positivity
  have hcoeff :
      3 * (100 / (σ - 1 / 2) * T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ)) +
        3 * (16 / (1 - σ) * T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ)) +
        3 * (800 * T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ)) ≤
      (300 / (σ - 1 / 2) + 48 / (1 - σ) + 2500) * T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ) := by
    have hdiff :
        (300 / (σ - 1 / 2) + 48 / (1 - σ) + 2500) * T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ) -
        (3 * (100 / (σ - 1 / 2) * T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ)) +
          3 * (16 / (1 - σ) * T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ)) +
          3 * (800 * T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ))) =
        100 * (T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ)) := by ring
    linarith
  exact le_trans htot hcoeff

/-! ### Part 5: 100% Unconditional Strictly Sub-Linear Zero-Density Theorems (`v0.183.0`) -/

/-- Explicit closed-form constant for the 100% unconditional strictly sub-linear
    zero-density theorem `v0.183.0` on Mathlib's `riemannZeta`. -/
noncomputable def unconditionalSublinearConst (σ : ℝ) : ℝ :=
  ZeroDensitySublinearAFEBridge.sublinearAFEConst σ (unconditionalAFEConst σ)

/-- **THEOREM 183.4 (`zero_density_riemannZeta_unconditional_sublinear_v0183` — 100% UNCONDITIONAL, ZERO HYPOTHESES)**:
    For EVERY `1/2 < σ < 1`, EVERY `3 ≤ T` with `4 ≤ T^(σ - 1/2)`, and EVERY
    `(4 / log T)`-separated finite zero set `S ⊆ [0, T]` of Mathlib's `riemannZeta (σ + it)`:
      `|S| ≤ unconditionalSublinearConst σ · T^(1 - (2σ - 1)²/2) · (log T)^6`
    with strictly sub-linear exponent `1 - (2σ - 1)²/2 < 1`! -/
theorem zero_density_riemannZeta_unconditional_sublinear_v0183 {σ T : ℝ} (S : Finset ℝ)
    (hσ_lo : (1 : ℝ) / 2 < σ) (hσ_hi : σ < 1)
    (hT : (3 : ℝ) ≤ T) (hT_X : (4 : ℝ) ≤ T ^ (σ - (1 : ℝ) / 2))
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 4 / Real.log T ≤ |x - y|)
    (hzero : ∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) :
    (S.card : ℝ) ≤
      unconditionalSublinearConst σ *
        T ^ (ZeroDensitySublinearAFEBridge.sublinearExponent σ) * (Real.log T) ^ (6 : ℕ) := by
  have hC_nn : 0 ≤ unconditionalAFEConst σ := by
    unfold unconditionalAFEConst
    have h1 : 0 < σ - 1 / 2 := by linarith
    have h2 : 0 < 1 - σ := by linarith
    positivity
  exact ZeroDensitySublinearAFEBridge.zero_density_riemannZeta_sublinear_from_AFE_v0182
    S hσ_lo hσ_hi hT hT_X hC_nn hsub hsep hzero
    (fun σ' hlo hhi => afe_tail_vertical_L2_unconditional_v0183 hσ_lo hσ_hi hT hlo hhi)

private lemma exists_separated_sub_of_parity_slots_v0183
    (Z : Finset ℝ) (δ : ℝ) (hδ : 0 < δ) (hnonneg : ∀ t ∈ Z, 0 ≤ t)
    (P : Finset ℕ) (hP : P ⊆ Z.image (fun t => Nat.floor (t / δ)))
    (hgap : ∀ k₁ ∈ P, ∀ k₂ ∈ P, k₁ ≠ k₂ → k₁ + 2 ≤ k₂ ∨ k₂ + 2 ≤ k₁) :
    ∃ S : Finset ℝ, S ⊆ Z ∧ S.card = P.card ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) := by
  classical
  let slot : ℝ → ℕ := fun t => Nat.floor (t / δ)
  let rep : ℕ → ℝ := fun k =>
    if h : ∃ t ∈ Z, slot t = k then Classical.choose h else 0
  have hrep_spec : ∀ k ∈ P, rep k ∈ Z ∧ slot (rep k) = k := by
    intro k hk
    rcases Finset.mem_image.mp (hP hk) with ⟨t, htZ, htslot⟩
    have hex : ∃ t ∈ Z, slot t = k := ⟨t, htZ, htslot⟩
    simpa only [rep, hex, ↓reduceDIte] using Classical.choose_spec hex
  refine ⟨P.image rep, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    exact (hrep_spec k hk).1
  · refine Finset.card_image_of_injOn ?_
    intro k₁ hk₁ k₂ hk₂ heq
    have h1 := (hrep_spec k₁ hk₁).2
    have h2 := (hrep_spec k₂ hk₂).2
    rw [← h1, ← h2, heq]
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨k₂, hk₂, rfl⟩
    have hk_ne : k₁ ≠ k₂ := fun h => hxy (congrArg rep h)
    have h1 := (hrep_spec k₁ hk₁).2
    have h2 := (hrep_spec k₂ hk₂).2
    have h1_lo : (k₁ : ℝ) * δ ≤ rep k₁ := by
      have hfl := Nat.floor_le (div_nonneg (hnonneg _ (hrep_spec k₁ hk₁).1) hδ.le)
      change (slot (rep k₁) : ℝ) ≤ rep k₁ / δ at hfl
      rw [h1] at hfl
      exact (le_div_iff₀ hδ).mp hfl
    have h1_hi : rep k₁ < ((k₁ : ℝ) + 1) * δ := by
      have hfl := Nat.lt_floor_add_one (rep k₁ / δ)
      change rep k₁ / δ < (slot (rep k₁) : ℝ) + 1 at hfl
      rw [h1] at hfl
      exact (div_lt_iff₀ hδ).mp hfl
    have h2_lo : (k₂ : ℝ) * δ ≤ rep k₂ := by
      have hfl := Nat.floor_le (div_nonneg (hnonneg _ (hrep_spec k₂ hk₂).1) hδ.le)
      change (slot (rep k₂) : ℝ) ≤ rep k₂ / δ at hfl
      rw [h2] at hfl
      exact (le_div_iff₀ hδ).mp hfl
    have h2_hi : rep k₂ < ((k₂ : ℝ) + 1) * δ := by
      have hfl := Nat.lt_floor_add_one (rep k₂ / δ)
      change rep k₂ / δ < (slot (rep k₂) : ℝ) + 1 at hfl
      rw [h2] at hfl
      exact (div_lt_iff₀ hδ).mp hfl
    rcases hgap k₁ hk₁ k₂ hk₂ hk_ne with h12 | h21
    · have hk_r : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) := by exact_mod_cast h12
      have hdiff : δ ≤ rep k₂ - rep k₁ := by nlinarith
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact hdiff
    · have hk_r : (k₂ : ℝ) + 2 ≤ (k₁ : ℝ) := by exact_mod_cast h21
      have hdiff : δ ≤ rep k₁ - rep k₂ := by nlinarith
      rw [abs_of_nonneg (by linarith)]
      exact hdiff

/-- **THEOREM 183.5 (`zero_density_riemannZeta_unconditional_sublinear_unseparated_v0183` — UNCONDITIONAL)**:
    Lifts Theorem 183.4 via even/odd vertical slot-packing to ARBITRARY unseparated
    finite zero sets `Z ⊆ [0, T]` with local `(4 / log T)`-slot cluster bound `≤ M`:
      `|Z| ≤ 2 · M · unconditionalSublinearConst σ · T^(1 - (2σ - 1)²/2) · (log T)^6`. -/
theorem zero_density_riemannZeta_unconditional_sublinear_unseparated_v0183
    {σ T : ℝ} (Z : Finset ℝ) (M : ℕ)
    (hσ_lo : (1 : ℝ) / 2 < σ) (hσ_hi : σ < 1)
    (hT : (3 : ℝ) ≤ T) (hT_X : (4 : ℝ) ≤ T ^ (σ - (1 : ℝ) / 2))
    (hsub : ∀ t ∈ Z, 0 ≤ t ∧ t ≤ T)
    (hzero : ∀ t ∈ Z, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0)
    (hlocal : ∀ a : ℝ, (Z.filter (fun t => a ≤ t ∧ t < a + 4 / Real.log T)).card ≤ M) :
    (Z.card : ℝ) ≤
      2 * (M : ℝ) * unconditionalSublinearConst σ *
        T ^ (ZeroDensitySublinearAFEBridge.sublinearExponent σ) * (Real.log T) ^ (6 : ℕ) := by
  classical
  have hlogT : 1 < Real.log T := by
    have h3 : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h3 hT)
    rwa [Real.log_exp] at this
  set δ : ℝ := 4 / Real.log T
  have hδ : 0 < δ := div_pos (by norm_num) (by linarith)
  let slot : ℝ → ℕ := fun t => Nat.floor (t / δ)
  set K : Finset ℕ := Z.image slot
  have hfib : ∀ k ∈ K, (Z.filter (fun t => slot t = k)).card ≤ M := by
    intro k _
    refine le_trans (Finset.card_le_card ?_) (hlocal ((k : ℝ) * δ))
    intro t ht
    simp only [Finset.mem_filter] at ht ⊢
    refine ⟨ht.1, ?_, ?_⟩
    · have h1 : (k : ℝ) ≤ t / δ := by
        rw [← ht.2]
        exact Nat.floor_le (div_nonneg (hsub t ht.1).1 hδ.le)
      exact (le_div_iff₀ hδ).mp h1
    · have h2 : t / δ < (k : ℝ) + 1 := by
        rw [← ht.2]
        exact Nat.lt_floor_add_one (t / δ)
      have h3 := (div_lt_iff₀ hδ).mp h2
      linarith
  have hcard_le : Z.card ≤ M * K.card := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := slot) (s := Z) (t := K)
      (fun t ht => Finset.mem_image_of_mem slot ht)
    rw [hpart]
    calc ∑ k ∈ K, (Z.filter (fun t => slot t = k)).card
        ≤ ∑ _k ∈ K, M := Finset.sum_le_sum hfib
      _ = K.card * M := by simp
      _ = M * K.card := mul_comm _ _
  set K_even : Finset ℕ := K.filter (fun k => k % 2 = 0)
  set K_odd : Finset ℕ := K.filter (fun k => ¬ k % 2 = 0)
  have hK_split : K_even.card + K_odd.card = K.card :=
    Finset.card_filter_add_card_filter_not (fun k => k % 2 = 0)
  have hnonneg : ∀ t ∈ Z, 0 ≤ t := fun t ht => (hsub t ht).1
  obtain ⟨S_even, hSe_sub, hSe_card, hSe_sep⟩ :=
    exists_separated_sub_of_parity_slots_v0183 Z δ hδ hnonneg K_even (Finset.filter_subset _ _) (by
      intro k₁ hk₁ k₂ hk₂ hne
      simp only [K_even, Finset.mem_filter] at hk₁ hk₂
      omega)
  obtain ⟨S_odd, hSo_sub, hSo_card, hSo_sep⟩ :=
    exists_separated_sub_of_parity_slots_v0183 Z δ hδ hnonneg K_odd (Finset.filter_subset _ _) (by
      intro k₁ hk₁ k₂ hk₂ hne
      simp only [K_odd, Finset.mem_filter] at hk₁ hk₂
      omega)
  have hSe_bd := zero_density_riemannZeta_unconditional_sublinear_v0183 S_even hσ_lo hσ_hi hT hT_X
    (fun t ht => hsub t (hSe_sub ht)) hSe_sep (fun t ht => hzero t (hSe_sub ht))
  have hSo_bd := zero_density_riemannZeta_unconditional_sublinear_v0183 S_odd hσ_lo hσ_hi hT hT_X
    (fun t ht => hsub t (hSo_sub ht)) hSo_sep (fun t ht => hzero t (hSo_sub ht))
  have hZ_real : (Z.card : ℝ) ≤ (M : ℝ) * ((S_even.card : ℝ) + (S_odd.card : ℝ)) := by
    have hnat : Z.card ≤ M * (S_even.card + S_odd.card) := by
      rw [hSe_card, hSo_card, hK_split]
      exact hcard_le
    exact_mod_cast hnat
  have hsum_bd : (S_even.card : ℝ) + (S_odd.card : ℝ) ≤
      2 * (unconditionalSublinearConst σ *
        T ^ (ZeroDensitySublinearAFEBridge.sublinearExponent σ) * (Real.log T) ^ (6 : ℕ)) := by
    linarith
  have hfinal := le_trans hZ_real (mul_le_mul_of_nonneg_left hsum_bd (Nat.cast_nonneg M))
  linarith

/-- **MASTER THEOREM (`zero_density_unconditional_sublinear_master_v0183` — UNCONDITIONAL)**:
    Seals the complete `v0.183.0` unconditional strictly sub-linear zero-density milestone:
    1. Elementary `L²([0, 1])` sawtooth approximation (`sawtooth_L2_approx_le`);
    2. Unconditional Titchmarsh Theorem 4.11 (`norm_riemannZeta_sub_zetaPartialSum_sub_pole_le`);
    3. Unconditional `√T`-length AFE vertical `L²` discharge (`afe_tail_vertical_L2_unconditional_v0183`);
    4. 100% unconditional strictly sub-linear zero-density bound on Mathlib's `riemannZeta`;
    5. Unconditional unseparated slot-packing lift. -/
theorem zero_density_unconditional_sublinear_master_v0183 :
    (∀ {P : ℕ}, 1 ≤ P →
      ∫ u in (0 : ℝ)..1, ((u - 1 / 2) - sawtoothTrigApprox P u) ^ 2 ≤
        1 / (2 * Real.pi ^ 2 * (P : ℝ))) ∧
    (∀ {M : ℕ} {σ' v : ℝ}, 1 ≤ M → 0 < σ' → σ' < 1 → |v| ≤ (M : ℝ) →
      let s : ℂ := (σ' : ℂ) + (v : ℂ) * Complex.I
      ‖riemannZeta s - ZeroDensityMeanSquareBridge.zetaPartialSum M s -
        ((M : ℝ) : ℂ) ^ (1 - s) / (s - 1)‖ ≤ (5 + 1 / σ') * (M : ℝ) ^ (-σ')) ∧
    (∀ {σ T σ' : ℝ}, (1 : ℝ) / 2 < σ → σ < 1 → (3 : ℝ) ≤ T →
      σ - ZeroDensitySharpExponentBridge.sharpCollarRadius σ T ≤ σ' →
      σ' ≤ σ + ZeroDensitySharpExponentBridge.sharpCollarRadius σ T →
      (∫ v in (-(1 / Real.log (Nat.floor T : ℝ)) -
                ZeroDensitySharpExponentBridge.sharpCollarRadius σ T)..
              (T + 1 / Real.log (Nat.floor T : ℝ) +
                ZeroDensitySharpExponentBridge.sharpCollarRadius σ T),
        ‖riemannZeta ((σ' : ℂ) + (v : ℂ) * Complex.I) -
          ZeroDensityMeanSquareBridge.zetaPartialSum (Nat.floor (Real.sqrt T))
            ((σ' : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) ≤
        unconditionalAFEConst σ * T ^ ((3 : ℝ) / 2 - σ') * (Real.log T) ^ (5 : ℕ)) ∧
    (∀ {σ T : ℝ} (S : Finset ℝ),
      (1 : ℝ) / 2 < σ → σ < 1 → (3 : ℝ) ≤ T → (4 : ℝ) ≤ T ^ (σ - (1 : ℝ) / 2) →
      (∀ t ∈ S, 0 ≤ t ∧ t ≤ T) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 4 / Real.log T ≤ |x - y|) →
      (∀ t ∈ S, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) →
      (S.card : ℝ) ≤
        unconditionalSublinearConst σ *
          T ^ (ZeroDensitySublinearAFEBridge.sublinearExponent σ) * (Real.log T) ^ (6 : ℕ)) ∧
    (∀ {σ T : ℝ} (Z : Finset ℝ) (M : ℕ),
      (1 : ℝ) / 2 < σ → σ < 1 → (3 : ℝ) ≤ T → (4 : ℝ) ≤ T ^ (σ - (1 : ℝ) / 2) →
      (∀ t ∈ Z, 0 ≤ t ∧ t ≤ T) →
      (∀ t ∈ Z, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) = 0) →
      (∀ a : ℝ, (Z.filter (fun t => a ≤ t ∧ t < a + 4 / Real.log T)).card ≤ M) →
      (Z.card : ℝ) ≤
        2 * (M : ℝ) * unconditionalSublinearConst σ *
          T ^ (ZeroDensitySublinearAFEBridge.sublinearExponent σ) * (Real.log T) ^ (6 : ℕ)) :=
  ⟨fun hP => sawtooth_L2_approx_le hP,
   fun hM hσ0 hσ1 hv => norm_riemannZeta_sub_zetaPartialSum_sub_pole_le hM hσ0 hσ1 hv,
   fun hlo hhi hT h1 h2 => afe_tail_vertical_L2_unconditional_v0183 hlo hhi hT h1 h2,
   fun S hlo hhi hT hTX hsub hsep hzero =>
     zero_density_riemannZeta_unconditional_sublinear_v0183 S hlo hhi hT hTX hsub hsep hzero,
   fun Z M hlo hhi hT hTX hsub hzero hloc =>
     zero_density_riemannZeta_unconditional_sublinear_unseparated_v0183 Z M hlo hhi hT hTX hsub hzero hloc⟩

end ZeroDensityUnconditionalSublinearBridge
end CompleteRiemannVerification

#print axioms CompleteRiemannVerification.ZeroDensityUnconditionalSublinearBridge.sawtooth_L2_approx_le
#print axioms CompleteRiemannVerification.ZeroDensityUnconditionalSublinearBridge.norm_riemannZeta_sub_zetaPartialSum_sub_pole_le
#print axioms CompleteRiemannVerification.ZeroDensityUnconditionalSublinearBridge.afe_tail_vertical_L2_unconditional_v0183
#print axioms CompleteRiemannVerification.ZeroDensityUnconditionalSublinearBridge.zero_density_riemannZeta_unconditional_sublinear_v0183
#print axioms CompleteRiemannVerification.ZeroDensityUnconditionalSublinearBridge.zero_density_riemannZeta_unconditional_sublinear_unseparated_v0183
#print axioms CompleteRiemannVerification.ZeroDensityUnconditionalSublinearBridge.zero_density_unconditional_sublinear_master_v0183
