import Mathlib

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

/-! ### Axiom Verification Checks (Expected: strictly `[propext, Classical.choice, Quot.sound]`) -/
#print axioms CompleteRiemannVerification.ZeroDensityCauchyL2Bridge.holomorphic_norm_deriv_sq_le_circle_L2
#print axioms CompleteRiemannVerification.ZeroDensityCauchyL2Bridge.holomorphic_vertical_deriv_L2_le
#print axioms CompleteRiemannVerification.ZeroDensityCauchyL2Bridge.zetaMollifierSobolevEnergy_le_pure_L2
#print axioms CompleteRiemannVerification.ZeroDensityCauchyL2Bridge.zero_density_riemannZeta_pure_L2_value_bound
#print axioms CompleteRiemannVerification.ZeroDensityCauchyL2Bridge.zero_density_riemannZeta_from_strip_L2_sup
#print axioms CompleteRiemannVerification.ZeroDensityCauchyL2Bridge.zero_density_cauchy_L2_bridge_master_v0178
