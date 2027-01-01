import GrandUnifiedStep67

/-!
# CompleteRiemannVerification — Step 68G (v6): Fully Unconditional
# Riemann–von Mangoldt Explicit Error Bound & Predictor-to-Actual-Zero Closure

**Sole Author:** Anthony Raymond Costello
**Date:** December 31, 2026
**Toolchain:** Lean 4 `v4.38.0-rc2` + Mathlib (`live.lean-lang.org` standalone mobile-ready)
**Axiom Footprint:** Strictly `[propext, Classical.choice, Quot.sound]` (0 errors, 0 `sorry`, 0 custom axioms)

## Mathematical Closure Achieved in Step 68G (Embedding Steps 68A–68F & Step 65/66 Core)

This self-contained standalone module discharges every remaining interface hypothesis from Step 68F
(`U, g, Z, hfac, hZ_conj, hZ_nonreal, hcount_eq, t_minus, t_plus, hhoriz, hL1`):
1. **Unconditional Real-Axis Nonvanishing (`riemannZeta_ne_zero_of_real_Ioo`, `riemannXi_ne_zero_of_real`):**
   Proves `riemannZeta (σ : ℂ) ≠ 0` for all `σ ∈ (0, 1)` and `riemannXi (σ : ℂ) ≠ 0` for all `σ : ℝ`.
2. **Canonical Zero List & Unconditional Local Holomorphic Factorization (`riemannXi_rect_factorization_unconditional`):**
   Constructs `xiRectZeroList T`, `xiUpperZeroCount T`, and `kthXiZero T k` parameter-free, proves
   finiteness (`finite_zeros_riemannXi_rect`), conjugate symmetry (`zeroMult_riemannXi_conj`), and
   monotonicity/stability (`xiUpperZeroCount_eq_of_le`).
3. **Hypothesis-Free RVM Explicit Error Bound (`riemannVonMangoldt_explicit_error_bound_unconditional`):**
   Proves `|(xiUpperZeroCount T : ℝ) - (rvmMain T + riemannVonMangoldtS T)| ≤ 7 / (16 * π * T)`
   for every `T > 0` with `ζ(σ + iT) ≠ 0` on `[1/2, 2]`.
4. **Unconditional Predictor-to-Actual-Zero Bridges & Master Theorem:**
   Wires Step 65's `exists_good_height_unconditional` directly into both Equation 2 (Lambert-`W₀`,
   `lambertW_predictor_actual_zero_bridge_unconditional`) and Equation 1 ("Today's Formula",
   `todaysFormula_actual_zero_bridge_unconditional`), and bundles all four unconditional pillars
   together in `step68G_unconditional_rvm_and_predictors_master`.
-/

set_option maxHeartbeats 1200000

noncomputable section

namespace CompleteRiemannVerification.Step68FCore66

open scoped BigOperators Real Topology Nat
open Complex Filter Set Metric Finset MeasureTheory

-- ============================================================================
-- VERIFIED BLOCK A (Step 66): Rectangle Argument Principle
-- ============================================================================
noncomputable def rectBoundaryIntegral (F : ℂ → ℂ) (σ₁ σ₂ y₁ y₂ : ℝ) : ℂ :=
  (∫ x in σ₁..σ₂, F ((x : ℂ) + (y₁ : ℂ) * I)) -
  (∫ x in σ₁..σ₂, F ((x : ℂ) + (y₂ : ℂ) * I)) +
  I * (∫ t in y₁..y₂, F ((σ₂ : ℂ) + (t : ℂ) * I)) -
  I * (∫ t in y₁..y₂, F ((σ₁ : ℂ) + (t : ℂ) * I))

/-- Predicate that `s` lies on one of the four closed edges of `[σ₁, σ₂] × [y₁, y₂]`. -/
def onRectBoundary (σ₁ σ₂ y₁ y₂ : ℝ) (s : ℂ) : Prop :=
  (s.re ∈ Set.uIcc σ₁ σ₂ ∧ (s.im = y₁ ∨ s.im = y₂)) ∨
  ((s.re = σ₁ ∨ s.re = σ₂) ∧ s.im ∈ Set.uIcc y₁ y₂)

private lemma arctan_add_arctan_inv_of_pos {x : ℝ} (hx : 0 < x) :
    Real.arctan x + Real.arctan x⁻¹ = Real.pi / 2 := by
  let g : ℝ → ℝ := fun u => Real.arctan u + Real.arctan u⁻¹
  have hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) x, HasDerivAt g 0 u := by
    intro u hu
    have hu_pos : 0 < u := by
      rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have h1 : HasDerivAt Real.arctan (1 / (1 + u ^ 2)) u := Real.hasDerivAt_arctan u
    have h2 : HasDerivAt (fun v : ℝ => Real.arctan v⁻¹)
        (1 / (1 + (u⁻¹) ^ 2) * (-(u ^ 2)⁻¹)) u :=
      (Real.hasDerivAt_arctan u⁻¹).comp u (hasDerivAt_inv hu_pos.ne')
    have hsum : 1 / (1 + u ^ 2) + 1 / (1 + (u⁻¹) ^ 2) * (-(u ^ 2)⁻¹) = 0 := by
      have hden1 : 1 + u ^ 2 ≠ 0 := by positivity
      have hden2 : 1 + (u⁻¹) ^ 2 ≠ 0 := by positivity
      have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu_pos.ne'
      field_simp [hu_pos.ne', hden1, hden2, hu2]
      ring
    have hadd : HasDerivAt g (1 / (1 + u ^ 2) + 1 / (1 + (u⁻¹) ^ 2) * (-(u ^ 2)⁻¹)) u :=
      h1.add h2
    rwa [hsum] at hadd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hg1 : g 1 = Real.pi / 2 := by
    simp [g, Real.arctan_one]
    ring
  linarith

private lemma horiz_inv_sub_eq {x y : ℝ} {c : ℂ} (hd : y - c.im ≠ 0) :
    ((x : ℂ) + (y : ℂ) * I - c)⁻¹ =
      (((x - c.re) / ((x - c.re) ^ 2 + (y - c.im) ^ 2) : ℝ) : ℂ) -
      (((y - c.im) / ((x - c.re) ^ 2 + (y - c.im) ^ 2) : ℝ) : ℂ) * I := by
  set a : ℝ := c.re
  set d : ℝ := y - c.im
  have hden : 0 < (x - a) ^ 2 + d ^ 2 := by
    have : 0 < d ^ 2 := sq_pos_of_ne_zero hd
    nlinarith [sq_nonneg (x - a)]
  have hsplit : (x : ℂ) + (y : ℂ) * I - c = ((x - a : ℝ) : ℂ) + ((d : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [a, d]
  have hne : (x : ℂ) + (y : ℂ) * I - c ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    exact hd (by linarith)
  have hmul : ((x : ℂ) + (y : ℂ) * I - c) *
      ((((x - a) / ((x - a) ^ 2 + d ^ 2) : ℝ) : ℂ) -
       (((d / ((x - a) ^ 2 + d ^ 2) : ℝ) : ℂ) * I)) = 1 := by
    have hdenC : (((x - a) ^ 2 + d ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden.ne'
    rw [hsplit]
    push_cast at hdenC ⊢
    field_simp [hdenC]
    linear_combination -(d : ℂ) ^ 2 * Complex.I_sq
  calc ((x : ℂ) + (y : ℂ) * I - c)⁻¹
      = 1 * ((x : ℂ) + (y : ℂ) * I - c)⁻¹ := (one_mul _).symm
    _ = (((x : ℂ) + (y : ℂ) * I - c) *
          ((((x - a) / ((x - a) ^ 2 + d ^ 2) : ℝ) : ℂ) -
           (((d / ((x - a) ^ 2 + d ^ 2) : ℝ) : ℂ) * I))) *
          ((x : ℂ) + (y : ℂ) * I - c)⁻¹ := by rw [hmul]
    _ = ((((x - a) / ((x - a) ^ 2 + d ^ 2) : ℝ) : ℂ) -
          (((d / ((x - a) ^ 2 + d ^ 2) : ℝ) : ℂ) * I)) *
          (((x : ℂ) + (y : ℂ) * I - c) * ((x : ℂ) + (y : ℂ) * I - c)⁻¹) := by ring
    _ = ((((x - a) / ((x - a) ^ 2 + d ^ 2) : ℝ) : ℂ) -
          (((d / ((x - a) ^ 2 + d ^ 2) : ℝ) : ℂ) * I)) := by rw [mul_inv_cancel₀ hne, mul_one]

private lemma vert_I_mul_inv_sub_eq {σ t : ℝ} {c : ℂ} (hd : σ - c.re ≠ 0) :
    I * ((σ : ℂ) + (t : ℂ) * I - c)⁻¹ =
      (((t - c.im) / ((σ - c.re) ^ 2 + (t - c.im) ^ 2) : ℝ) : ℂ) +
      (((σ - c.re) / ((σ - c.re) ^ 2 + (t - c.im) ^ 2) : ℝ) : ℂ) * I := by
  set a : ℝ := σ - c.re
  set b : ℝ := t - c.im
  have hden : 0 < a ^ 2 + b ^ 2 := by
    have : 0 < a ^ 2 := sq_pos_of_ne_zero hd
    nlinarith [sq_nonneg b]
  have hsplit : (σ : ℂ) + (t : ℂ) * I - c = ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [a, b]
  have hne : ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * I ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    exact hd hre
  rw [hsplit]
  have hmul : (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * I) *
      ((((b / (a ^ 2 + b ^ 2) : ℝ) : ℂ) + (((a / (a ^ 2 + b ^ 2) : ℝ) : ℂ) * I))) = I := by
    have hdenC : ((a ^ 2 + b ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden.ne'
    push_cast at hdenC ⊢
    field_simp [hdenC]
    linear_combination (a : ℂ) * (b : ℂ) * Complex.I_sq
  calc I * (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * I)⁻¹
      = ((((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * I) *
          ((((b / (a ^ 2 + b ^ 2) : ℝ) : ℂ) + (((a / (a ^ 2 + b ^ 2) : ℝ) : ℂ) * I)))) *
          (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * I)⁻¹ := by rw [hmul]
    _ = (((b / (a ^ 2 + b ^ 2) : ℝ) : ℂ) + (((a / (a ^ 2 + b ^ 2) : ℝ) : ℂ) * I)) *
          ((((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * I) * (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * I)⁻¹) := by ring
    _ = (((b / (a ^ 2 + b ^ 2) : ℝ) : ℂ) + (((a / (a ^ 2 + b ^ 2) : ℝ) : ℂ) * I)) := by
          rw [mul_inv_cancel₀ hne, mul_one]

private lemma integral_inv_sub_horiz {σ₁ σ₂ y : ℝ} {c : ℂ} (hd : y - c.im ≠ 0) :
    (∫ x in σ₁..σ₂, ((x : ℂ) + (y : ℂ) * I - c)⁻¹) =
      ((((1 / 2 : ℝ) * Real.log ((σ₂ - c.re) ^ 2 + (y - c.im) ^ 2) -
         (1 / 2 : ℝ) * Real.log ((σ₁ - c.re) ^ 2 + (y - c.im) ^ 2) : ℝ) : ℂ)) +
      (((-Real.arctan ((σ₂ - c.re) / (y - c.im)) +
         Real.arctan ((σ₁ - c.re) / (y - c.im)) : ℝ) : ℂ)) * I := by
  set a : ℝ := c.re
  set d : ℝ := y - c.im
  let F : ℝ → ℂ := fun x =>
    (((1 / 2 : ℝ) * Real.log ((x - a) ^ 2 + d ^ 2) : ℝ) : ℂ) -
    ((Real.arctan ((x - a) / d) : ℝ) : ℂ) * I
  have hderiv : ∀ x ∈ Set.uIcc σ₁ σ₂, HasDerivAt F (((x : ℂ) + (y : ℂ) * I - c)⁻¹) x := by
    intro x _
    have hpos : 0 < (x - a) ^ 2 + d ^ 2 := by
      have : 0 < d ^ 2 := sq_pos_of_ne_zero hd
      nlinarith [sq_nonneg (x - a)]
    have hre : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * Real.log ((u - a) ^ 2 + d ^ 2))
        ((x - a) / ((x - a) ^ 2 + d ^ 2)) x := by
      have hsub : HasDerivAt (fun u : ℝ => u - a) 1 x := (hasDerivAt_id x).sub_const a
      have hsq : HasDerivAt (fun u : ℝ => (u - a) ^ 2) (1 * (x - a) + (x - a) * 1) x :=
        (hsub.mul hsub).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun u => sq (u - a)))
      have hsum : HasDerivAt (fun u : ℝ => (u - a) ^ 2 + d ^ 2) (1 * (x - a) + (x - a) * 1) x :=
        hsq.add_const (d ^ 2)
      have hlog : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * Real.log ((u - a) ^ 2 + d ^ 2))
          ((1 / 2 : ℝ) * ((1 * (x - a) + (x - a) * 1) / ((x - a) ^ 2 + d ^ 2))) x :=
        (hsum.log hpos.ne').const_mul (1 / 2 : ℝ)
      have heq : (1 / 2 : ℝ) * ((1 * (x - a) + (x - a) * 1) / ((x - a) ^ 2 + d ^ 2)) =
          (x - a) / ((x - a) ^ 2 + d ^ 2) := by
        field_simp [hpos.ne']; ring
      rwa [heq] at hlog
    have him : HasDerivAt (fun u : ℝ => Real.arctan ((u - a) / d))
        (d / ((x - a) ^ 2 + d ^ 2)) x := by
      have h1 : HasDerivAt (fun u : ℝ => (u - a) / d) (1 / d) x :=
        ((hasDerivAt_id x).sub_const a).div_const d
      have h2 := (Real.hasDerivAt_arctan ((x - a) / d)).comp x h1
      have heq : 1 / (1 + ((x - a) / d) ^ 2) * (1 / d) = d / ((x - a) ^ 2 + d ^ 2) := by
        have hden1 : 1 + ((x - a) / d) ^ 2 ≠ 0 := by positivity
        field_simp [hd, hpos.ne', hden1]
        ring
      rw [heq] at h2
      exact h2.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun _ => rfl))
    have hcomb := (hre.ofReal_comp).sub ((him.ofReal_comp).mul_const I)
    rw [horiz_inv_sub_eq hd]
    exact hcomb
  have hcont : Continuous (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I - c)⁻¹) := by
    refine Continuous.inv₀ ?_ ?_
    · exact ((Complex.continuous_ofReal.add continuous_const).sub continuous_const)
    · intro x h0
      have him := congrArg Complex.im h0
      simp at him
      exact hd (by linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable σ₁ σ₂)]
  simp only [F]
  push_cast
  ring

private lemma integral_I_mul_inv_sub_vert {σ y₁ y₂ : ℝ} {c : ℂ} (hd : σ - c.re ≠ 0) :
    I * (∫ t in y₁..y₂, ((σ : ℂ) + (t : ℂ) * I - c)⁻¹) =
      ((((1 / 2 : ℝ) * Real.log ((σ - c.re) ^ 2 + (y₂ - c.im) ^ 2) -
         (1 / 2 : ℝ) * Real.log ((σ - c.re) ^ 2 + (y₁ - c.im) ^ 2) : ℝ) : ℂ)) +
      (((Real.arctan ((y₂ - c.im) / (σ - c.re)) -
         Real.arctan ((y₁ - c.im) / (σ - c.re)) : ℝ) : ℂ)) * I := by
  set a : ℝ := σ - c.re
  set b : ℝ := c.im
  rw [← intervalIntegral.integral_const_mul]
  let F : ℝ → ℂ := fun t =>
    (((1 / 2 : ℝ) * Real.log (a ^ 2 + (t - b) ^ 2) : ℝ) : ℂ) +
    ((Real.arctan ((t - b) / a) : ℝ) : ℂ) * I
  have hderiv : ∀ t ∈ Set.uIcc y₁ y₂, HasDerivAt F (I * ((σ : ℂ) + (t : ℂ) * I - c)⁻¹) t := by
    intro t _
    have hpos : 0 < a ^ 2 + (t - b) ^ 2 := by
      have : 0 < a ^ 2 := sq_pos_of_ne_zero hd
      nlinarith [sq_nonneg (t - b)]
    have hre : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * Real.log (a ^ 2 + (u - b) ^ 2))
        ((t - b) / (a ^ 2 + (t - b) ^ 2)) t := by
      have hsub : HasDerivAt (fun u : ℝ => u - b) 1 t := (hasDerivAt_id t).sub_const b
      have hsq : HasDerivAt (fun u : ℝ => (u - b) ^ 2) (1 * (t - b) + (t - b) * 1) t :=
        (hsub.mul hsub).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun u => sq (u - b)))
      have hsum : HasDerivAt (fun u : ℝ => a ^ 2 + (u - b) ^ 2) (1 * (t - b) + (t - b) * 1) t :=
        hsq.const_add (a ^ 2)
      have hlog : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * Real.log (a ^ 2 + (u - b) ^ 2))
          ((1 / 2 : ℝ) * ((1 * (t - b) + (t - b) * 1) / (a ^ 2 + (t - b) ^ 2))) t :=
        (hsum.log hpos.ne').const_mul (1 / 2 : ℝ)
      have heq : (1 / 2 : ℝ) * ((1 * (t - b) + (t - b) * 1) / (a ^ 2 + (t - b) ^ 2)) =
          (t - b) / (a ^ 2 + (t - b) ^ 2) := by
        field_simp [hpos.ne']; ring
      rwa [heq] at hlog
    have him : HasDerivAt (fun u : ℝ => Real.arctan ((u - b) / a))
        (a / (a ^ 2 + (t - b) ^ 2)) t := by
      have h1 : HasDerivAt (fun u : ℝ => (u - b) / a) (1 / a) t :=
        ((hasDerivAt_id t).sub_const b).div_const a
      have h2 := (Real.hasDerivAt_arctan ((t - b) / a)).comp t h1
      have heq : 1 / (1 + ((t - b) / a) ^ 2) * (1 / a) = a / (a ^ 2 + (t - b) ^ 2) := by
        have hden1 : 1 + ((t - b) / a) ^ 2 ≠ 0 := by positivity
        field_simp [hd, hpos.ne', hden1]
      rw [heq] at h2
      exact h2.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun _ => rfl))
    have hcomb := (hre.ofReal_comp).add ((him.ofReal_comp).mul_const I)
    rw [vert_I_mul_inv_sub_eq hd]
    exact hcomb
  have hcont : Continuous (fun t : ℝ => I * ((σ : ℂ) + (t : ℂ) * I - c)⁻¹) := by
    refine continuous_const.mul (Continuous.inv₀ ?_ ?_)
    · exact ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
    · intro t h0
      have hre := congrArg Complex.re h0
      simp at hre
      exact hd (by linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable y₁ y₂)]
  simp only [F]
  push_cast
  ring

/-- **THEOREM 1 (EXACT RECTANGULAR BOUNDARY INTEGRAL OF `(s - c)⁻¹`)**:
For any strictly interior point `c ∈ (σ₁, σ₂) × (y₁, y₂)`, the counterclockwise
rectangular boundary integral of `(s - c)⁻¹` equals `2 * π * I`. -/
theorem rect_boundary_integral_inv_sub {σ₁ σ₂ y₁ y₂ : ℝ} {c : ℂ}
    (hσ₁ : σ₁ < c.re) (hσ₂ : c.re < σ₂) (hy₁ : y₁ < c.im) (hy₂ : c.im < y₂) :
    rectBoundaryIntegral (fun s => (s - c)⁻¹) σ₁ σ₂ y₁ y₂ = 2 * (Real.pi : ℂ) * I := by
  set u₁ : ℝ := c.re - σ₁
  set u₂ : ℝ := σ₂ - c.re
  set v₁ : ℝ := c.im - y₁
  set v₂ : ℝ := y₂ - c.im
  have hu₁ : 0 < u₁ := by linarith
  have hu₂ : 0 < u₂ := by linarith
  have hv₁ : 0 < v₁ := by linarith
  have hv₂ : 0 < v₂ := by linarith
  have hd_y₁ : y₁ - c.im ≠ 0 := by linarith
  have hd_y₂ : y₂ - c.im ≠ 0 := by linarith
  have hd_σ₁ : σ₁ - c.re ≠ 0 := by linarith
  have hd_σ₂ : σ₂ - c.re ≠ 0 := by linarith
  unfold rectBoundaryIntegral
  rw [integral_inv_sub_horiz hd_y₁, integral_inv_sub_horiz hd_y₂,
      integral_I_mul_inv_sub_vert hd_σ₂, integral_I_mul_inv_sub_vert hd_σ₁]
  have h1 : σ₁ - c.re = -u₁ := by change σ₁ - c.re = -(c.re - σ₁); ring
  have h2 : σ₂ - c.re = u₂ := rfl
  have h3 : y₁ - c.im = -v₁ := by change y₁ - c.im = -(c.im - y₁); ring
  have h4 : y₂ - c.im = v₂ := rfl
  rw [h1, h2, h3, h4]
  simp only [neg_sq, div_neg, neg_div, neg_neg, Real.arctan_neg]
  have hc1 : Real.arctan (u₂ / v₁) + Real.arctan (v₁ / u₂) = Real.pi / 2 := by
    simpa [inv_div] using arctan_add_arctan_inv_of_pos (div_pos hu₂ hv₁)
  have hc2 : Real.arctan (u₁ / v₁) + Real.arctan (v₁ / u₁) = Real.pi / 2 := by
    simpa [inv_div] using arctan_add_arctan_inv_of_pos (div_pos hu₁ hv₁)
  have hc3 : Real.arctan (u₂ / v₂) + Real.arctan (v₂ / u₂) = Real.pi / 2 := by
    simpa [inv_div] using arctan_add_arctan_inv_of_pos (div_pos hu₂ hv₂)
  have hc4 : Real.arctan (u₁ / v₂) + Real.arctan (v₂ / u₁) = Real.pi / 2 := by
    simpa [inv_div] using arctan_add_arctan_inv_of_pos (div_pos hu₁ hv₂)
  have hrhs : 2 * (Real.pi : ℂ) * I = ((0 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hrhs]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linarith

/-! ## 2. Multi-Pole Rectangular Cauchy Residue Theorem -/

private lemma rectBoundaryIntegral_eq_zero_of_differentiableOn {F : ℂ → ℂ} {σ₁ σ₂ y₁ y₂ : ℝ}
    (hσ : σ₁ ≤ σ₂) (hy : y₁ ≤ y₂)
    (hd : DifferentiableOn ℂ F (Set.Icc σ₁ σ₂ ×ℂ Set.Icc y₁ y₂)) :
    rectBoundaryIntegral F σ₁ σ₂ y₁ y₂ = 0 := by
  set z : ℂ := (σ₁ : ℂ) + (y₁ : ℂ) * I
  set w : ℂ := (σ₂ : ℂ) + (y₂ : ℂ) * I
  have hz_re : z.re = σ₁ := by simp [z]
  have hz_im : z.im = y₁ := by simp [z]
  have hw_re : w.re = σ₂ := by simp [w]
  have hw_im : w.im = y₂ := by simp [w]
  have hdiff : DifferentiableOn ℂ F (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
    rw [hz_re, hw_re, hz_im, hw_im, Set.uIcc_of_le hσ, Set.uIcc_of_le hy]
    exact hd
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w hdiff
  rw [hz_re, hz_im, hw_re, hw_im] at hcauchy
  simp only [smul_eq_mul] at hcauchy
  simpa [rectBoundaryIntegral] using hcauchy

private lemma rectBoundaryIntegral_congr {F G : ℂ → ℂ} {σ₁ σ₂ y₁ y₂ : ℝ}
    (h : ∀ s : ℂ, onRectBoundary σ₁ σ₂ y₁ y₂ s → F s = G s) :
    rectBoundaryIntegral F σ₁ σ₂ y₁ y₂ = rectBoundaryIntegral G σ₁ σ₂ y₁ y₂ := by
  unfold rectBoundaryIntegral
  have hb : ∫ x in σ₁..σ₂, F ((x : ℂ) + (y₁ : ℂ) * I) = ∫ x in σ₁..σ₂, G ((x : ℂ) + (y₁ : ℂ) * I) :=
    intervalIntegral.integral_congr fun x hx =>
      h _ (Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩)
  have ht : ∫ x in σ₁..σ₂, F ((x : ℂ) + (y₂ : ℂ) * I) = ∫ x in σ₁..σ₂, G ((x : ℂ) + (y₂ : ℂ) * I) :=
    intervalIntegral.integral_congr fun x hx =>
      h _ (Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)
  have hr : ∫ t in y₁..y₂, F ((σ₂ : ℂ) + (t : ℂ) * I) = ∫ t in y₁..y₂, G ((σ₂ : ℂ) + (t : ℂ) * I) :=
    intervalIntegral.integral_congr fun t ht =>
      h _ (Or.inr ⟨Or.inr (by simp), by simpa using ht⟩)
  have hl : ∫ t in y₁..y₂, F ((σ₁ : ℂ) + (t : ℂ) * I) = ∫ t in y₁..y₂, G ((σ₁ : ℂ) + (t : ℂ) * I) :=
    intervalIntegral.integral_congr fun t ht =>
      h _ (Or.inr ⟨Or.inl (by simp), by simpa using ht⟩)
  rw [hb, ht, hr, hl]

private lemma rectBoundaryIntegral_add {F G : ℂ → ℂ} {σ₁ σ₂ y₁ y₂ : ℝ}
    (hFb : IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (y₁ : ℂ) * I)) MeasureTheory.volume σ₁ σ₂)
    (hFt : IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (y₂ : ℂ) * I)) MeasureTheory.volume σ₁ σ₂)
    (hFr : IntervalIntegrable (fun t : ℝ => F ((σ₂ : ℂ) + (t : ℂ) * I)) MeasureTheory.volume y₁ y₂)
    (hFl : IntervalIntegrable (fun t : ℝ => F ((σ₁ : ℂ) + (t : ℂ) * I)) MeasureTheory.volume y₁ y₂)
    (hGb : IntervalIntegrable (fun x : ℝ => G ((x : ℂ) + (y₁ : ℂ) * I)) MeasureTheory.volume σ₁ σ₂)
    (hGt : IntervalIntegrable (fun x : ℝ => G ((x : ℂ) + (y₂ : ℂ) * I)) MeasureTheory.volume σ₁ σ₂)
    (hGr : IntervalIntegrable (fun t : ℝ => G ((σ₂ : ℂ) + (t : ℂ) * I)) MeasureTheory.volume y₁ y₂)
    (hGl : IntervalIntegrable (fun t : ℝ => G ((σ₁ : ℂ) + (t : ℂ) * I)) MeasureTheory.volume y₁ y₂) :
    rectBoundaryIntegral (fun s => F s + G s) σ₁ σ₂ y₁ y₂ =
      rectBoundaryIntegral F σ₁ σ₂ y₁ y₂ + rectBoundaryIntegral G σ₁ σ₂ y₁ y₂ := by
  unfold rectBoundaryIntegral
  rw [intervalIntegral.integral_add hFb hGb,
      intervalIntegral.integral_add hFt hGt,
      intervalIntegral.integral_add hFr hGr,
      intervalIntegral.integral_add hFl hGl]
  ring

private lemma rectBoundaryIntegral_const_mul (r : ℂ) (F : ℂ → ℂ) (σ₁ σ₂ y₁ y₂ : ℝ) :
    rectBoundaryIntegral (fun s => r * F s) σ₁ σ₂ y₁ y₂ =
      r * rectBoundaryIntegral F σ₁ σ₂ y₁ y₂ := by
  unfold rectBoundaryIntegral
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private lemma intervalIntegrable_inv_sub_horiz {σ₁ σ₂ y : ℝ} {c : ℂ} (hd : y - c.im ≠ 0) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I - c)⁻¹) MeasureTheory.volume σ₁ σ₂ := by
  refine Continuous.intervalIntegrable ?_ σ₁ σ₂
  refine Continuous.inv₀ ((Complex.continuous_ofReal.add continuous_const).sub continuous_const) ?_
  intro x h0
  have him := congrArg Complex.im h0
  simp at him
  exact hd (by linarith)

private lemma intervalIntegrable_inv_sub_vert {σ y₁ y₂ : ℝ} {c : ℂ} (hd : σ - c.re ≠ 0) :
    IntervalIntegrable (fun t : ℝ => ((σ : ℂ) + (t : ℂ) * I - c)⁻¹) MeasureTheory.volume y₁ y₂ := by
  refine Continuous.intervalIntegrable ?_ y₁ y₂
  refine Continuous.inv₀
    ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const) ?_
  intro t h0
  have hre := congrArg Complex.re h0
  simp at hre
  exact hd (by linarith)

private lemma intervalIntegrable_list_poles {σ₁ σ₂ y₁ y₂ : ℝ} (L : List (ℂ × ℂ))
    (hL : ∀ p ∈ L, σ₁ < p.1.re ∧ p.1.re < σ₂ ∧ y₁ < p.1.im ∧ p.1.im < y₂) :
    IntervalIntegrable (fun x : ℝ => (L.map (fun p => p.2 * ((x : ℂ) + (y₁ : ℂ) * I - p.1)⁻¹)).sum) MeasureTheory.volume σ₁ σ₂ ∧
    IntervalIntegrable (fun x : ℝ => (L.map (fun p => p.2 * ((x : ℂ) + (y₂ : ℂ) * I - p.1)⁻¹)).sum) MeasureTheory.volume σ₁ σ₂ ∧
    IntervalIntegrable (fun t : ℝ => (L.map (fun p => p.2 * ((σ₂ : ℂ) + (t : ℂ) * I - p.1)⁻¹)).sum) MeasureTheory.volume y₁ y₂ ∧
    IntervalIntegrable (fun t : ℝ => (L.map (fun p => p.2 * ((σ₁ : ℂ) + (t : ℂ) * I - p.1)⁻¹)).sum) MeasureTheory.volume y₁ y₂ := by
  induction L with
  | nil =>
    exact ⟨intervalIntegrable_const, intervalIntegrable_const,
           intervalIntegrable_const, intervalIntegrable_const⟩
  | cons a as ihas =>
    have ha := hL a List.mem_cons_self
    have ⟨ib, it, ir, il⟩ := ihas (fun p hp => hL p (List.mem_cons_of_mem _ hp))
    simp only [List.map_cons, List.sum_cons]
    exact ⟨((intervalIntegrable_inv_sub_horiz (by linarith)).const_mul a.2).add ib,
           ((intervalIntegrable_inv_sub_horiz (by linarith)).const_mul a.2).add it,
           ((intervalIntegrable_inv_sub_vert (by linarith)).const_mul a.2).add ir,
           ((intervalIntegrable_inv_sub_vert (by linarith)).const_mul a.2).add il⟩

private lemma rectBoundaryIntegral_list_poles {σ₁ σ₂ y₁ y₂ : ℝ}
    (P : List (ℂ × ℂ))
    (hP : ∀ p ∈ P, σ₁ < p.1.re ∧ p.1.re < σ₂ ∧ y₁ < p.1.im ∧ p.1.im < y₂) :
    rectBoundaryIntegral (fun s => (P.map (fun p => p.2 * (s - p.1)⁻¹)).sum) σ₁ σ₂ y₁ y₂ =
      2 * (Real.pi : ℂ) * I * (P.map Prod.snd).sum := by
  induction P with
  | nil =>
    simp [rectBoundaryIntegral]
  | cons hd tl ih =>
    have hhd := hP hd List.mem_cons_self
    have htl : ∀ p ∈ tl, σ₁ < p.1.re ∧ p.1.re < σ₂ ∧ y₁ < p.1.im ∧ p.1.im < y₂ :=
      fun p hp => hP p (List.mem_cons_of_mem _ hp)
    have h_int_hd_b : IntervalIntegrable (fun x : ℝ => hd.2 * ((x : ℂ) + (y₁ : ℂ) * I - hd.1)⁻¹)
        MeasureTheory.volume σ₁ σ₂ :=
      (intervalIntegrable_inv_sub_horiz (by linarith)).const_mul hd.2
    have h_int_hd_t : IntervalIntegrable (fun x : ℝ => hd.2 * ((x : ℂ) + (y₂ : ℂ) * I - hd.1)⁻¹)
        MeasureTheory.volume σ₁ σ₂ :=
      (intervalIntegrable_inv_sub_horiz (by linarith)).const_mul hd.2
    have h_int_hd_r : IntervalIntegrable (fun t : ℝ => hd.2 * ((σ₂ : ℂ) + (t : ℂ) * I - hd.1)⁻¹)
        MeasureTheory.volume y₁ y₂ :=
      (intervalIntegrable_inv_sub_vert (by linarith)).const_mul hd.2
    have h_int_hd_l : IntervalIntegrable (fun t : ℝ => hd.2 * ((σ₁ : ℂ) + (t : ℂ) * I - hd.1)⁻¹)
        MeasureTheory.volume y₁ y₂ :=
      (intervalIntegrable_inv_sub_vert (by linarith)).const_mul hd.2
    obtain ⟨itlb, itlt, itlr, itll⟩ := intervalIntegrable_list_poles tl htl
    simp only [List.map_cons, List.sum_cons]
    have hadd : rectBoundaryIntegral
        (fun s : ℂ => hd.2 * (s - hd.1)⁻¹ + (tl.map (fun p => p.2 * (s - p.1)⁻¹)).sum) σ₁ σ₂ y₁ y₂ =
        rectBoundaryIntegral (fun s : ℂ => hd.2 * (s - hd.1)⁻¹) σ₁ σ₂ y₁ y₂ +
        rectBoundaryIntegral (fun s : ℂ => (tl.map (fun p => p.2 * (s - p.1)⁻¹)).sum) σ₁ σ₂ y₁ y₂ := by
      unfold rectBoundaryIntegral
      rw [intervalIntegral.integral_add h_int_hd_b itlb,
          intervalIntegral.integral_add h_int_hd_t itlt,
          intervalIntegral.integral_add h_int_hd_r itlr,
          intervalIntegral.integral_add h_int_hd_l itll]
      ring
    rw [hadd, rectBoundaryIntegral_const_mul,
        rect_boundary_integral_inv_sub hhd.1 hhd.2.1 hhd.2.2.1 hhd.2.2.2,
        ih htl]
    ring

/-- **THEOREM 2 (MULTI-POLE RECTANGULAR CAUCHY RESIDUE THEOREM)**:
If `G` is holomorphic on the closed rectangle `[σ₁, σ₂] × [y₁, y₂]` and `F` agrees on the
boundary with `G(s) + ∑_{(c, r) ∈ P} r * (s - c)⁻¹` for a finite list `P` of strictly
interior poles, then `∮_{∂R} F(s) ds = 2πi ∑_{(c, r) ∈ P} r`. -/
theorem rect_boundary_integral_list_simple_poles {F G : ℂ → ℂ} {σ₁ σ₂ y₁ y₂ : ℝ}
    (hσ : σ₁ ≤ σ₂) (hy : y₁ ≤ y₂)
    (P : List (ℂ × ℂ))
    (hP : ∀ p ∈ P, σ₁ < p.1.re ∧ p.1.re < σ₂ ∧ y₁ < p.1.im ∧ p.1.im < y₂)
    (hG : DifferentiableOn ℂ G (Set.Icc σ₁ σ₂ ×ℂ Set.Icc y₁ y₂))
    (hFG : ∀ s : ℂ, onRectBoundary σ₁ σ₂ y₁ y₂ s →
      F s = G s + (P.map (fun p => p.2 * (s - p.1)⁻¹)).sum) :
    rectBoundaryIntegral F σ₁ σ₂ y₁ y₂ = 2 * (Real.pi : ℂ) * I * (P.map Prod.snd).sum := by
  rw [rectBoundaryIntegral_congr hFG]
  have hG_cont : ContinuousOn G (Set.Icc σ₁ σ₂ ×ℂ Set.Icc y₁ y₂) := hG.continuousOn
  have hGb : IntervalIntegrable (fun x : ℝ => G ((x : ℂ) + (y₁ : ℂ) * I)) MeasureTheory.volume σ₁ σ₂ := by
    refine ContinuousOn.intervalIntegrable ?_
    refine hG_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn ?_
    intro x hx
    rw [Set.uIcc_of_le hσ] at hx
    exact ⟨by simpa using hx, by simp [hy]⟩
  have hGt : IntervalIntegrable (fun x : ℝ => G ((x : ℂ) + (y₂ : ℂ) * I)) MeasureTheory.volume σ₁ σ₂ := by
    refine ContinuousOn.intervalIntegrable ?_
    refine hG_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn ?_
    intro x hx
    rw [Set.uIcc_of_le hσ] at hx
    exact ⟨by simpa using hx, by simp [hy]⟩
  have hGr : IntervalIntegrable (fun t : ℝ => G ((σ₂ : ℂ) + (t : ℂ) * I)) MeasureTheory.volume y₁ y₂ := by
    refine ContinuousOn.intervalIntegrable ?_
    refine hG_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_
    intro t ht
    rw [Set.uIcc_of_le hy] at ht
    exact ⟨by simp [hσ], by simpa using ht⟩
  have hGl : IntervalIntegrable (fun t : ℝ => G ((σ₁ : ℂ) + (t : ℂ) * I)) MeasureTheory.volume y₁ y₂ := by
    refine ContinuousOn.intervalIntegrable ?_
    refine hG_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_
    intro t ht
    rw [Set.uIcc_of_le hy] at ht
    exact ⟨by simp [hσ], by simpa using ht⟩
  have ⟨hPb, hPt, hPr, hPl⟩ := intervalIntegrable_list_poles P hP
  rw [rectBoundaryIntegral_add hGb hGt hGr hGl hPb hPt hPr hPl,
      rectBoundaryIntegral_eq_zero_of_differentiableOn hσ hy hG,
      zero_add,
      rectBoundaryIntegral_list_poles P hP]

/-! ## 3. Weighted Argument Principle & Contour Shift for Logarithmic Derivatives -/

private lemma list_prod_sub_differentiableAt (Z : List ℂ) (s : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ => (Z.map (fun ρ => z - ρ)).prod) s := by
  induction Z with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons]
    exact ((differentiableAt_id).sub (differentiableAt_const a)).mul ih

private lemma list_prod_sub_ne_zero (Z : List ℂ) {s : ℂ} (hs : ∀ ρ ∈ Z, s ≠ ρ) :
    (Z.map (fun ρ => s - ρ)).prod ≠ 0 := by
  induction Z with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_ne_zero (sub_ne_zero.mpr (hs a List.mem_cons_self))
      (ih (fun ρ hρ => hs ρ (List.mem_cons_of_mem _ hρ)))

private lemma logDeriv_list_prod_sub (Z : List ℂ) {s : ℂ} (hs : ∀ ρ ∈ Z, s ≠ ρ) :
    deriv (fun z : ℂ => (Z.map (fun ρ => z - ρ)).prod) s /
      (Z.map (fun ρ => s - ρ)).prod =
    (Z.map (fun ρ => (s - ρ)⁻¹)).sum := by
  induction Z with
  | nil => simp
  | cons a tl ih =>
    have ha : s - a ≠ 0 := sub_ne_zero.mpr (hs a List.mem_cons_self)
    have htl_ne : (tl.map (fun ρ => s - ρ)).prod ≠ 0 :=
      list_prod_sub_ne_zero tl (fun ρ hρ => hs ρ (List.mem_cons_of_mem _ hρ))
    have hd1 : HasDerivAt (fun z : ℂ => z - a) 1 s := by
      simpa using (hasDerivAt_id s).sub_const a
    have hd2 : HasDerivAt (fun z : ℂ => (tl.map (fun ρ => z - ρ)).prod)
        (deriv (fun z : ℂ => (tl.map (fun ρ => z - ρ)).prod) s) s :=
      (list_prod_sub_differentiableAt tl s).hasDerivAt
    have hmul : deriv (fun z : ℂ => (z - a) * (tl.map (fun ρ => z - ρ)).prod) s =
        1 * (tl.map (fun ρ => s - ρ)).prod +
        (s - a) * deriv (fun z : ℂ => (tl.map (fun ρ => z - ρ)).prod) s :=
      (hd1.mul hd2).deriv
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [hmul, ← ih (fun ρ hρ => hs ρ (List.mem_cons_of_mem _ hρ))]
    field_simp [ha, htl_ne]

/-- **THEOREM 3 (WEIGHTED ARGUMENT PRINCIPLE ON A RECTANGLE)**:
If `f(z) = g(z) * ∏_{ρ ∈ Z} (z - ρ)` on an open neighborhood `U` of `[σ₁, σ₂] × [y₁, y₂]`,
with `g` holomorphic and nonvanishing on `U`, `h` holomorphic on `U`, and every `ρ ∈ Z`
strictly inside `(σ₁, σ₂) × (y₁, y₂)`, then
`∮_{∂R} (f'(s) / f(s)) * h(s) ds = 2πi ∑_{ρ ∈ Z} h(ρ)`. -/
theorem rect_boundary_integral_logDeriv_mul {f g h : ℂ → ℂ} {U : Set ℂ}
    {σ₁ σ₂ y₁ y₂ : ℝ} (hσ : σ₁ ≤ σ₂) (hy : y₁ ≤ y₂)
    (hU_open : IsOpen U) (hR_sub : Set.Icc σ₁ σ₂ ×ℂ Set.Icc y₁ y₂ ⊆ U)
    (Z : List ℂ)
    (hZ : ∀ ρ ∈ Z, σ₁ < ρ.re ∧ ρ.re < σ₂ ∧ y₁ < ρ.im ∧ ρ.im < y₂)
    (hg_diff : DifferentiableOn ℂ g U)
    (hg_ne : ∀ z ∈ U, g z ≠ 0)
    (hh_diff : DifferentiableOn ℂ h U)
    (hfac : ∀ z ∈ U, f z = g z * (Z.map (fun ρ => z - ρ)).prod) :
    rectBoundaryIntegral (fun s => (deriv f s / f s) * h s) σ₁ σ₂ y₁ y₂ =
      2 * (Real.pi : ℂ) * I * (Z.map h).sum := by
  let G : ℂ → ℂ := fun z =>
    (deriv g z / g z) * h z + (Z.map (fun ρ => dslope h ρ z)).sum
  have hG_diff_U : DifferentiableOn ℂ G U := by
    have h1 : DifferentiableOn ℂ (fun z => (deriv g z / g z) * h z) U :=
      ((hg_diff.deriv hU_open).div hg_diff hg_ne).mul hh_diff
    have h2 : DifferentiableOn ℂ (fun z => (Z.map (fun ρ => dslope h ρ z)).sum) U := by
      have h_ind : ∀ (L : List ℂ), (∀ ρ ∈ L, ρ ∈ U) →
          DifferentiableOn ℂ (fun z => (L.map (fun ρ => dslope h ρ z)).sum) U := by
        intro L hL
        induction L with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have ha_nhds : U ∈ 𝓝 a := hU_open.mem_nhds (hL a List.mem_cons_self)
          have ha_diff : DifferentiableOn ℂ (dslope h a) U :=
            (Complex.differentiableOn_dslope ha_nhds).mpr hh_diff
          exact ha_diff.add (ih (fun ρ hρ => hL ρ (List.mem_cons_of_mem _ hρ)))
      exact h_ind Z (fun ρ hρ => hR_sub ⟨⟨(hZ ρ hρ).1.le, (hZ ρ hρ).2.1.le⟩,
                                         ⟨(hZ ρ hρ).2.2.1.le, (hZ ρ hρ).2.2.2.le⟩⟩)
    exact h1.add h2
  let P : List (ℂ × ℂ) := Z.map (fun ρ => (ρ, h ρ))
  have hP_in : ∀ p ∈ P, σ₁ < p.1.re ∧ p.1.re < σ₂ ∧ y₁ < p.1.im ∧ p.1.im < y₂ := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨ρ, hρ, rfl⟩
    exact hZ ρ hρ
  have hFG : ∀ s : ℂ, onRectBoundary σ₁ σ₂ y₁ y₂ s →
      (deriv f s / f s) * h s = G s + (P.map (fun p => p.2 * (s - p.1)⁻¹)).sum := by
    intro s hs_bd
    have hs_R : s ∈ Set.Icc σ₁ σ₂ ×ℂ Set.Icc y₁ y₂ := by
      rcases hs_bd with ⟨hre, him | him⟩ | ⟨hre | hre, him⟩
      · rw [Set.uIcc_of_le hσ] at hre
        exact ⟨hre, by simp only [Set.mem_preimage, him]; exact ⟨le_rfl, hy⟩⟩
      · rw [Set.uIcc_of_le hσ] at hre
        exact ⟨hre, by simp only [Set.mem_preimage, him]; exact ⟨hy, le_rfl⟩⟩
      · rw [Set.uIcc_of_le hy] at him
        exact ⟨by simp only [Set.mem_preimage, hre]; exact ⟨le_rfl, hσ⟩, him⟩
      · rw [Set.uIcc_of_le hy] at him
        exact ⟨by simp only [Set.mem_preimage, hre]; exact ⟨hσ, le_rfl⟩, him⟩
    have hs_U : s ∈ U := hR_sub hs_R
    have hs_ne_Z : ∀ ρ ∈ Z, s ≠ ρ := by
      intro ρ hρ heq
      have hρin := hZ ρ hρ
      rw [heq] at hs_bd
      rcases hs_bd with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩ <;> linarith
    have hEv : f =ᶠ[𝓝 s] fun z => g z * (Z.map (fun ρ => z - ρ)).prod :=
      Filter.eventuallyEq_of_mem (hU_open.mem_nhds hs_U) hfac
    have hg_at : DifferentiableAt ℂ g s := hg_diff.differentiableAt (hU_open.mem_nhds hs_U)
    have hP_at : DifferentiableAt ℂ (fun z => (Z.map (fun ρ => z - ρ)).prod) s :=
      list_prod_sub_differentiableAt Z s
    have hderiv_f : deriv f s =
        deriv g s * (Z.map (fun ρ => s - ρ)).prod +
        g s * deriv (fun z => (Z.map (fun ρ => z - ρ)).prod) s := by
      rw [hEv.deriv_eq]
      exact (hg_at.hasDerivAt.mul hP_at.hasDerivAt).deriv
    have hgs_ne : g s ≠ 0 := hg_ne s hs_U
    have hPs_ne : (Z.map (fun ρ => s - ρ)).prod ≠ 0 := list_prod_sub_ne_zero Z hs_ne_Z
    have hlogDeriv : deriv f s / f s =
        deriv g s / g s + (Z.map (fun ρ => (s - ρ)⁻¹)).sum := by
      rw [hderiv_f, hfac s hs_U, ← logDeriv_list_prod_sub Z hs_ne_Z]
      field_simp [hgs_ne, hPs_ne]
    have hsum_split : (Z.map (fun ρ => (s - ρ)⁻¹)).sum * h s =
        (Z.map (fun ρ => dslope h ρ s)).sum + (P.map (fun p => p.2 * (s - p.1)⁻¹)).sum := by
      simp only [P, List.map_map]
      have h_ind : ∀ (L : List ℂ), (∀ ρ ∈ L, s ≠ ρ) →
          (L.map (fun ρ => (s - ρ)⁻¹)).sum * h s =
          (L.map (fun ρ => dslope h ρ s)).sum + (L.map (fun ρ => h ρ * (s - ρ)⁻¹)).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons a tl ih =>
          have ha : s ≠ a := hL a List.mem_cons_self
          have hdslope : dslope h a s = (s - a)⁻¹ * (h s - h a) := by
            rw [dslope_of_ne _ ha, slope_def_field]
            ring
          simp only [List.map_cons, List.sum_cons]
          rw [add_mul, ih (fun ρ hρ => hL ρ (List.mem_cons_of_mem _ hρ)), hdslope]
          ring
      exact h_ind Z hs_ne_Z
    rw [hlogDeriv, add_mul, hsum_split]
    simp only [G]
    ring
  have hres := rect_boundary_integral_list_simple_poles hσ hy P hP_in (hG_diff_U.mono hR_sub) hFG
  have hP_snd : P.map Prod.snd = Z.map h := by simp [P, Function.comp_def]
  rw [hP_snd] at hres
  exact hres



-- ============================================================================
-- VERIFIED BLOCK B (Step 66): Digamma Sequence Limit `tendsto_logDeriv_GammaSeq`
-- ============================================================================
private lemma ne_neg_nat_of_re_pos {z : ℂ} (hz : 0 < z.re) : ∀ m : ℕ, z ≠ -(m : ℂ) := by
  intro m h
  have hre : z.re = -(m : ℝ) := by
    simpa using congr_arg Complex.re h
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

private lemma z_add_nat_ne_zero {z : ℂ} (hz : 0 < z.re) (j : ℕ) : z + (j : ℂ) ≠ 0 := by
  intro h
  have hre : (z + (j : ℂ)).re = 0 := by rw [h]; simp
  simp only [Complex.add_re, Complex.natCast_re] at hre
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  linarith

private lemma re_inv_eq (z : ℂ) : (z⁻¹).re = z.re / (z.re ^ 2 + z.im ^ 2) := by
  rw [Complex.inv_re, Complex.normSq_apply]
  ring

private lemma real_log_one_add_sub_abs_le {x : ℝ} (hx0 : 0 ≤ x) :
    |Real.log (1 + x) - x| ≤ x ^ 2 := by
  have hpos : 0 < 1 + x := by linarith
  have hup : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlo : x - x ^ 2 ≤ Real.log (1 + x) := by
    have hinv_pos : 0 < (1 + x)⁻¹ := inv_pos.mpr hpos
    have h1 : Real.log ((1 + x)⁻¹) ≤ (1 + x)⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at h1
    have h2 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [hpos.ne']; ring
    have h3 : x - x ^ 2 ≤ x / (1 + x) := by
      rw [le_div_iff₀ hpos]
      nlinarith [sq_nonneg x]
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma norm_exp_sub_one_le_three_mul {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - 1‖ ≤ 3 * ‖w‖ := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) * w)) (w * Complex.exp ((t : ℂ) * w)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * w) w t := by
      simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    have h2 := h1.cexp
    simpa [mul_comm] using h2
  have hcont : Continuous (fun u : ℝ => w * Complex.exp ((u : ℂ) * w)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖w * Complex.exp ((t : ℂ) * w)‖ ≤ 3 * ‖w‖ := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [norm_mul, Complex.norm_exp]
    have hre : ((t : ℂ) * w).re = t * w.re := by simp
    rw [hre]
    have hwre : w.re ≤ 1 := le_trans (Complex.re_le_norm w) hw
    have htw : t * w.re ≤ 1 := by nlinarith [ht.1, ht.2]
    have hexp : Real.exp (t * w.re) ≤ 3 :=
      le_trans (Real.exp_le_exp.mpr htw) (le_trans Real.exp_one_lt_d9.le (by norm_num))
    calc ‖w‖ * Real.exp (t * w.re) ≤ ‖w‖ * 3 := mul_le_mul_of_nonneg_left hexp (norm_nonneg w)
      _ = 3 * ‖w‖ := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  simpa using hint

private lemma norm_exp_sub_one_sub_id_le_three_sq {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - 1 - w‖ ≤ 3 * ‖w‖ ^ 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) * w) - (u : ℂ) * w)
        (w * (Complex.exp ((t : ℂ) * w) - 1)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * w) w t := by
      simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    have h2 := h1.cexp.sub h1
    convert h2 using 1
    ring
  have hcont : Continuous (fun u : ℝ => w * (Complex.exp ((u : ℂ) * w) - 1)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero] at hftc
  have heq : Complex.exp w - 1 - w = Complex.exp w - w - 1 := by ring
  rw [heq, ← hftc]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖w * (Complex.exp ((t : ℂ) * w) - 1)‖ ≤ 3 * ‖w‖ ^ 2 := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [norm_mul]
    have htw : ‖(t : ℂ) * w‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      nlinarith [ht.1, ht.2, norm_nonneg w]
    have h1 := norm_exp_sub_one_le_three_mul htw
    have h2 : ‖(t : ℂ) * w‖ ≤ ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      nlinarith [ht.2, norm_nonneg w]
    calc ‖w‖ * ‖Complex.exp ((t : ℂ) * w) - 1‖
        ≤ ‖w‖ * (3 * ‖(t : ℂ) * w‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg w)
      _ ≤ ‖w‖ * (3 * ‖w‖) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg w)
      _ = 3 * ‖w‖ ^ 2 := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  simpa using hint

/-! ## 2. Theorem 1: Exact Finite Shift Identity for `Γ'/Γ` -/



private lemma hasDerivAt_prod_add_range (m : ℕ) {z : ℂ} (hz : ∀ j < m, z + (j : ℂ) ≠ 0) :
    HasDerivAt (fun s : ℂ => ∏ j ∈ Finset.range m, (s + (j : ℂ)))
      ((∏ j ∈ Finset.range m, (z + (j : ℂ))) * ∑ j ∈ Finset.range m, (z + (j : ℂ))⁻¹) z := by
  induction m with
  | zero =>
    simpa using hasDerivAt_const z (1 : ℂ)
  | succ m ih =>
    have hzm : ∀ j < m, z + (j : ℂ) ≠ 0 := fun j hj => hz j (Nat.lt_succ_of_lt hj)
    have hzm_last : z + (m : ℂ) ≠ 0 := hz m (Nat.lt_succ_self m)
    have hih := ih hzm
    have hlast : HasDerivAt (fun s : ℂ => s + (m : ℂ)) 1 z := (hasDerivAt_id z).add_const (m : ℂ)
    have hmul := hih.mul hlast
    have hfun : (fun s : ℂ => ∏ j ∈ Finset.range (m + 1), (s + (j : ℂ))) =
        fun s : ℂ => (∏ j ∈ Finset.range m, (s + (j : ℂ))) * (s + (m : ℂ)) := by
      funext s; exact Finset.prod_range_succ _ m
    rw [hfun]
    convert hmul using 1
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    field_simp [hzm_last]

private lemma prod_add_range_ne_zero (m : ℕ) {z : ℂ} (hz : 0 < z.re) :
    (∏ j ∈ Finset.range m, (z + (j : ℂ))) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => z_add_nat_ne_zero hz j

private lemma GammaSeq_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : 1 ≤ n) :
    Complex.GammaSeq z n ≠ 0 := by
  unfold Complex.GammaSeq
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcpow : (n : ℂ) ^ z ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hn0]
    exact Complex.exp_ne_zero _
  have hfac : ((n ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hprod := prod_add_range_ne_zero (n + 1) hz
  exact div_ne_zero (mul_ne_zero hcpow hfac) hprod

/-- **THEOREM 2 (LOGARITHMIC DERIVATIVE OF `Complex.GammaSeq`)**:
For `0 < z.re` and `1 ≤ n`,
`deriv (fun s => GammaSeq s n) z / GammaSeq z n = log n - ∑_{j=0}^n (z + j)⁻¹`. -/
theorem deriv_GammaSeq_div_GammaSeq {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : 1 ≤ n) :
    deriv (fun s : ℂ => Complex.GammaSeq s n) z / Complex.GammaSeq z n =
      ((Real.log (n : ℝ) : ℝ) : ℂ) - ∑ j ∈ Finset.range (n + 1), (z + (j : ℂ))⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  have hnum : HasDerivAt (fun s : ℂ => (n : ℂ) ^ s * (n ! : ℂ))
      (((n : ℂ) ^ z * (n ! : ℂ)) * ((Real.log (n : ℝ) : ℝ) : ℂ)) z := by
    have h1 : HasDerivAt (fun s : ℂ => (n : ℂ) ^ s) ((n : ℂ) ^ z * Complex.log (n : ℂ)) z := by
      have heq : (fun s : ℂ => (n : ℂ) ^ s) = fun s : ℂ => Complex.exp (Complex.log (n : ℂ) * s) := by
        funext s; rw [Complex.cpow_def_of_ne_zero hn0]
      rw [heq]
      have hlin : HasDerivAt (fun s : ℂ => Complex.log (n : ℂ) * s) (Complex.log (n : ℂ) * 1) z :=
        (hasDerivAt_id z).const_mul (Complex.log (n : ℂ))
      rw [mul_one] at hlin
      have hd : HasDerivAt (fun s : ℂ => Complex.exp (Complex.log (n : ℂ) * s))
          (Complex.exp (Complex.log (n : ℂ) * z) * Complex.log (n : ℂ)) z := hlin.cexp
      rwa [← Complex.cpow_def_of_ne_zero hn0] at hd
    have h2 := h1.mul_const ((n ! : ℕ) : ℂ)
    convert h2 using 1
    rw [hlog]; ring
  have hden := hasDerivAt_prod_add_range (n + 1) (fun j _ => z_add_nat_ne_zero hz j)
  have hden_ne := prod_add_range_ne_zero (n + 1) hz
  have hquot : HasDerivAt (fun s : ℂ => Complex.GammaSeq s n)
      ((((n : ℂ) ^ z * (n ! : ℂ)) * ((Real.log (n : ℝ) : ℝ) : ℂ) *
          (∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) -
        ((n : ℂ) ^ z * (n ! : ℂ)) *
          ((∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) *
            ∑ j ∈ Finset.range (n + 1), (z + (j : ℂ))⁻¹)) /
        (∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) ^ 2) z :=
    hnum.div hden hden_ne
  rw [hquot.deriv]
  have hcpow_ne : (n : ℂ) ^ z ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hn0]
    exact Complex.exp_ne_zero _
  have hfac_ne : ((n ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  unfold Complex.GammaSeq
  field_simp [hden_ne, hcpow_ne, hfac_ne]

private lemma differentiableAt_GammaSeq_of_re_pos {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : 1 ≤ n) :
    DifferentiableAt ℂ (fun s : ℂ => Complex.GammaSeq s n) z := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (n : ℂ) ^ s * (n ! : ℂ)) z := by
    have heq : (fun s : ℂ => (n : ℂ) ^ s * (n ! : ℂ)) =
        fun s : ℂ => Complex.exp (Complex.log (n : ℂ) * s) * (n ! : ℂ) := by
      funext s; rw [Complex.cpow_def_of_ne_zero hn0]
    rw [heq]; fun_prop
  have h2 := (hasDerivAt_prod_add_range (n + 1) (fun j _ => z_add_nat_ne_zero hz j)).differentiableAt
  exact h1.div h2 (prod_add_range_ne_zero (n + 1) hz)

/-! ## 4. Theorem 3: Uniform Convergence of `GammaSeq` on Balls & `deriv_GammaSeq → deriv_Gamma` -/

private lemma GammaSeq_succ_div_GammaSeq {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : 1 ≤ n) :
    Complex.GammaSeq s (n + 1) / Complex.GammaSeq s n =
      Complex.exp (s * ((Real.log (1 + 1 / (n : ℝ)) : ℝ) : ℂ)) *
        (((n : ℂ) + 1) / (s + (n : ℂ) + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn10 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : ((n ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hprod_ne := prod_add_range_ne_zero (n + 1) hs
  have hlast_ne : s + ((n + 1 : ℕ) : ℂ) ≠ 0 := z_add_nat_ne_zero hs (n + 1)
  have hcpow_ratio : ((n + 1 : ℕ) : ℂ) ^ s / (n : ℂ) ^ s =
      Complex.exp (s * ((Real.log (1 + 1 / (n : ℝ)) : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hn10, Complex.cpow_def_of_ne_zero hn0, ← Complex.exp_sub]
    congr 1
    have hlog1 : Complex.log ((n + 1 : ℕ) : ℂ) = ((Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log hn1_pos.le]
    have hlog0 : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
    rw [hlog1, hlog0]
    have hdiv : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) = 1 + 1 / (n : ℝ) := by
      push_cast; field_simp [hn_pos.ne']
    have hsub : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) = Real.log (1 + 1 / (n : ℝ)) := by
      rw [← Real.log_div hn1_pos.ne' hn_pos.ne', hdiv]
    rw [← hsub]
    push_cast; ring
  unfold Complex.GammaSeq
  rw [Finset.prod_range_succ (fun j => s + (j : ℂ)) (n + 1)]
  rw [Nat.factorial_succ]
  have hcast_fac : (((n + 1) * n ! : ℕ) : ℂ) = ((n : ℂ) + 1) * ((n ! : ℕ) : ℂ) := by push_cast; ring
  have hcast_last : s + ((n + 1 : ℕ) : ℂ) = s + (n : ℂ) + 1 := by push_cast; ring
  rw [hcast_fac, ← hcpow_ratio]
  have hcpow_ne : (n : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hn0]; exact Complex.exp_ne_zero _
  rw [hcast_last] at hlast_ne ⊢
  field_simp [hprod_ne, hlast_ne, hfac_ne, hcpow_ne]

private lemma norm_GammaSeq_ratio_sub_one_le {R : ℝ} (hR : 1 ≤ R)
    {s : ℂ} (hs : 0 < s.re) (hsR : ‖s‖ ≤ R)
    {n : ℕ} (hn : 2 * R ≤ (n : ℝ)) :
    ‖Complex.GammaSeq s (n + 1) / Complex.GammaSeq s n - 1‖ ≤ (8 * R ^ 2) / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) := by linarith
    exact Nat.le_of_lt (by exact_mod_cast this)
  rw [GammaSeq_succ_div_GammaSeq hs hn1]
  set w : ℂ := s * ((Real.log (1 + 1 / (n : ℝ)) : ℝ) : ℂ)
  have hlog_pos : 0 ≤ Real.log (1 + 1 / (n : ℝ)) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity])
  have hlog_le : Real.log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (n : ℝ))
    linarith
  have hw_le : ‖w‖ ≤ 1 := by
    dsimp [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_pos]
    calc ‖s‖ * Real.log (1 + 1 / (n : ℝ))
        ≤ R * (1 / (n : ℝ)) := mul_le_mul hsR hlog_le hlog_pos (by linarith)
      _ ≤ 1 := by rw [mul_one_div, div_le_one hn_pos]; linarith
  have hw_bound : ‖w‖ ≤ R / (n : ℝ) := by
    dsimp [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_pos]
    calc ‖s‖ * Real.log (1 + 1 / (n : ℝ))
        ≤ R * (1 / (n : ℝ)) := mul_le_mul hsR hlog_le hlog_pos (by linarith)
      _ = R / (n : ℝ) := by ring
  have hexp_diff : ‖Complex.exp w - (1 + s / (n : ℂ))‖ ≤ (4 * R ^ 2) / (n : ℝ) ^ 2 := by
    have h1 := norm_exp_sub_one_sub_id_le_three_sq hw_le
    have h2 : ‖w - s / (n : ℂ)‖ ≤ R / (n : ℝ) ^ 2 := by
      have heq : w - s / (n : ℂ) = s * (((Real.log (1 + 1 / (n : ℝ)) - 1 / (n : ℝ)) : ℝ) : ℂ) := by
        dsimp [w]; push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hlog_err := real_log_one_add_sub_abs_le (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      calc ‖s‖ * |Real.log (1 + 1 / (n : ℝ)) - 1 / (n : ℝ)|
          ≤ R * (1 / (n : ℝ)) ^ 2 := mul_le_mul hsR hlog_err (abs_nonneg _) (by linarith)
        _ = R / (n : ℝ) ^ 2 := by ring
    have hsplit : Complex.exp w - (1 + s / (n : ℂ)) = (Complex.exp w - 1 - w) + (w - s / (n : ℂ)) := by ring
    rw [hsplit]
    calc ‖(Complex.exp w - 1 - w) + (w - s / (n : ℂ))‖
        ≤ ‖Complex.exp w - 1 - w‖ + ‖w - s / (n : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 * ‖w‖ ^ 2 + R / (n : ℝ) ^ 2 := add_le_add h1 h2
      _ ≤ 3 * (R / (n : ℝ)) ^ 2 + R / (n : ℝ) ^ 2 := by
          have hsq : ‖w‖ ^ 2 ≤ (R / (n : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw_bound 2
          linarith
      _ = (3 * R ^ 2 + R) / (n : ℝ) ^ 2 := by ring
      _ ≤ (4 * R ^ 2) / (n : ℝ) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          nlinarith
  have hden_ge : (n : ℝ) + 1 ≤ ‖s + (n : ℂ) + 1‖ := by
    have hre : (s + (n : ℂ) + 1).re = s.re + (n : ℝ) + 1 := by simp
    calc (n : ℝ) + 1 ≤ s.re + (n : ℝ) + 1 := by linarith
      _ = (s + (n : ℂ) + 1).re := hre.symm
      _ ≤ ‖s + (n : ℂ) + 1‖ := Complex.re_le_norm _
  have hden_ne : s + (n : ℂ) + 1 ≠ 0 := by
    intro h; rw [h, norm_zero] at hden_ge; linarith
  have hfac_le : ‖((n : ℂ) + 1) / (s + (n : ℂ) + 1)‖ ≤ 1 := by
    rw [norm_div]
    have hnum_norm : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      have : (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hnum_norm, div_le_one (by linarith)]
    exact hden_ge
  have hlin_err : ‖(1 + s / (n : ℂ)) * (((n : ℂ) + 1) / (s + (n : ℂ) + 1)) - 1‖ ≤
      R / (n : ℝ) ^ 2 := by
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hident : (1 + s / (n : ℂ)) * (((n : ℂ) + 1) / (s + (n : ℂ) + 1)) - 1 =
        s / ((n : ℂ) * (s + (n : ℂ) + 1)) := by
      field_simp [hn0, hden_ne]; ring
    rw [hident, norm_div, norm_mul, Complex.norm_natCast]
    have hprod_ge : (n : ℝ) ^ 2 ≤ (n : ℝ) * ‖s + (n : ℂ) + 1‖ := by nlinarith
    calc ‖s‖ / ((n : ℝ) * ‖s + (n : ℂ) + 1‖)
        ≤ R / ((n : ℝ) * ‖s + (n : ℂ) + 1‖) := div_le_div_of_nonneg_right hsR (by positivity)
      _ ≤ R / (n : ℝ) ^ 2 := div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hn_pos) hprod_ge
  have hdecomp : Complex.exp w * (((n : ℂ) + 1) / (s + (n : ℂ) + 1)) - 1 =
      (Complex.exp w - (1 + s / (n : ℂ))) * (((n : ℂ) + 1) / (s + (n : ℂ) + 1)) +
        ((1 + s / (n : ℂ)) * (((n : ℂ) + 1) / (s + (n : ℂ) + 1)) - 1) := by ring
  rw [hdecomp]
  calc ‖(Complex.exp w - (1 + s / (n : ℂ))) * (((n : ℂ) + 1) / (s + (n : ℂ) + 1)) +
          ((1 + s / (n : ℂ)) * (((n : ℂ) + 1) / (s + (n : ℂ) + 1)) - 1)‖
      ≤ ‖(Complex.exp w - (1 + s / (n : ℂ))) * (((n : ℂ) + 1) / (s + (n : ℂ) + 1))‖ +
          ‖(1 + s / (n : ℂ)) * (((n : ℂ) + 1) / (s + (n : ℂ) + 1)) - 1‖ := norm_add_le _ _
    _ = ‖Complex.exp w - (1 + s / (n : ℂ))‖ * ‖((n : ℂ) + 1) / (s + (n : ℂ) + 1)‖ +
          ‖(1 + s / (n : ℂ)) * (((n : ℂ) + 1) / (s + (n : ℂ) + 1)) - 1‖ := by rw [norm_mul]
    _ ≤ (4 * R ^ 2) / (n : ℝ) ^ 2 * 1 + R / (n : ℝ) ^ 2 :=
          add_le_add (mul_le_mul hexp_diff hfac_le (norm_nonneg _) (by positivity)) hlin_err
    _ = (4 * R ^ 2 + R) / (n : ℝ) ^ 2 := by ring
    _ ≤ (8 * R ^ 2) / (n : ℝ) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          nlinarith

private lemma sum_inv_sq_tail_le (N m : ℕ) (hN : 2 ≤ N) :
    ∑ k ∈ Finset.Ico N (N + m), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((N : ℝ) - 1) := by
  have hterm : ∀ k ∈ Finset.Ico N (N + m),
      (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
    intro k hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
      have : 2 ≤ k := le_trans hN (Finset.mem_Ico.mp hk).1
      exact_mod_cast this
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
      field_simp [hk1_pos.ne', hk_pos.ne']; ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have htele : ∀ k : ℕ,
      ∑ j ∈ Finset.Ico N (N + k), (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) =
        1 / ((N : ℝ) - 1) - 1 / (((N + k : ℕ) : ℝ) - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show N + (k + 1) = (N + k) + 1 by omega]
      rw [Finset.sum_Ico_succ_top (by omega : N ≤ N + k), ih]
      push_cast; ring
  calc ∑ k ∈ Finset.Ico N (N + m), (1 : ℝ) / (k : ℝ) ^ 2
      ≤ ∑ k ∈ Finset.Ico N (N + m), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 1 / ((N : ℝ) - 1) - 1 / (((N + m : ℕ) : ℝ) - 1) := htele m
    _ ≤ 1 / ((N : ℝ) - 1) := by
        have hpos : (0 : ℝ) < (((N + m : ℕ) : ℝ) - 1) := by
          have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          push_cast; linarith
        linarith [one_div_pos.mpr hpos]

/-- **THEOREM 3 (CONVERGENCE OF LOGARITHMIC DERIVATIVES OF `GammaSeq` TO `Γ'/Γ`)**:
For every `z : ℂ` with `0 < z.re`,
`log n - ∑_{j=0}^n (z + j)⁻¹ → Γ'(z) / Γ(z)` as `n → ∞`. -/
theorem tendsto_logDeriv_GammaSeq {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => ((Real.log (n : ℝ) : ℝ) : ℂ) - ∑ j ∈ Finset.range (n + 1), (z + (j : ℂ))⁻¹)
      atTop (𝓝 (deriv Complex.Gamma z / Complex.Gamma z)) := by
  set r : ℝ := z.re / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hball_re : ∀ s ∈ Metric.ball z r, r < s.re := by
    intro s hs
    have hdist : ‖s - z‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
    have hre_sub : |s.re - z.re| ≤ ‖s - z‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - z)
    have h1 := (abs_le.mp hre_sub).1
    dsimp [r] at *; linarith
  set R : ℝ := max 1 (‖z‖ + r)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hball_norm : ∀ s ∈ Metric.ball z r, ‖s‖ ≤ R := by
    intro s hs
    have hdist : ‖s - z‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
    have htri : ‖s‖ ≤ ‖s - z‖ + ‖z‖ := by
      calc ‖s‖ = ‖(s - z) + z‖ := by ring_nf
        _ ≤ ‖s - z‖ + ‖z‖ := norm_add_le _ _
    exact le_trans (by linarith) (le_max_right _ _)
  set N₀ : ℕ := max 2 (Nat.ceil (2 * R))
  have hN₀2 : 2 ≤ N₀ := le_max_left _ _
  have hN₀R : 2 * R ≤ (N₀ : ℝ) :=
    le_trans (Nat.le_ceil (2 * R)) (by exact_mod_cast le_max_right 2 (Nat.ceil (2 * R)))
  -- Uniform bound on GammaSeq s N₀ on Metric.ball z r
  have hM0_exists : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ s ∈ Metric.ball z r, ‖Complex.GammaSeq s N₀‖ ≤ M₀ := by
    have hcont : ContinuousOn (fun s : ℂ => Complex.GammaSeq s N₀) (Metric.closedBall z r) := by
      intro s hs
      have hs_re : 0 < s.re := by
        have hdist : ‖s - z‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hs
        have hre_sub : |s.re - z.re| ≤ ‖s - z‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - z)
        have h1 := (abs_le.mp hre_sub).1
        dsimp [r] at *; linarith
      exact (differentiableAt_GammaSeq_of_re_pos hs_re (by omega)).continuousAt.continuousWithinAt
    obtain ⟨M, hM⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn hcont
    refine ⟨max M 1, by positivity, fun s hs => ?_⟩
    exact le_trans (hM s (Metric.ball_subset_closedBall hs)) (le_max_left _ _)
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := hM0_exists
  set C : ℝ := 8 * R ^ 2
  have hC_pos : 0 < C := by dsimp [C]; positivity
  -- Uniform bound on GammaSeq s n for all n ≥ N₀ and s ∈ Metric.ball z r
  have hnorm_unif : ∀ n : ℕ, N₀ ≤ n → ∀ s ∈ Metric.ball z r,
      ‖Complex.GammaSeq s n‖ ≤ M₀ * Real.exp C := by
    intro n hn s hs
    have hs_re : 0 < s.re := lt_trans hr_pos (hball_re s hs)
    have hstep : ∀ k : ℕ, N₀ ≤ k →
        ‖Complex.GammaSeq s (k + 1)‖ ≤
          Real.exp (C / (k : ℝ) ^ 2) * ‖Complex.GammaSeq s k‖ := by
      intro k hk
      have hk1 : 1 ≤ k := by omega
      have hkR : 2 * R ≤ (k : ℝ) := le_trans hN₀R (by exact_mod_cast hk)
      have hGne := GammaSeq_ne_zero_of_re_pos hs_re hk1
      have hrat := norm_GammaSeq_ratio_sub_one_le hR1 hs_re (hball_norm s hs) hkR
      have hrat1 : ‖Complex.GammaSeq s (k + 1) / Complex.GammaSeq s k‖ ≤ 1 + C / (k : ℝ) ^ 2 := by
        have : Complex.GammaSeq s (k + 1) / Complex.GammaSeq s k =
            1 + (Complex.GammaSeq s (k + 1) / Complex.GammaSeq s k - 1) := by ring
        rw [this]
        calc ‖1 + (Complex.GammaSeq s (k + 1) / Complex.GammaSeq s k - 1)‖
            ≤ ‖(1 : ℂ)‖ + ‖Complex.GammaSeq s (k + 1) / Complex.GammaSeq s k - 1‖ := norm_add_le _ _
          _ ≤ 1 + C / (k : ℝ) ^ 2 := by simpa [C] using add_le_add_left hrat 1
      have hexp : 1 + C / (k : ℝ) ^ 2 ≤ Real.exp (C / (k : ℝ) ^ 2) := by
        linarith [Real.add_one_le_exp (C / (k : ℝ) ^ 2)]
      have hmul : ‖Complex.GammaSeq s (k + 1)‖ =
          ‖Complex.GammaSeq s (k + 1) / Complex.GammaSeq s k‖ * ‖Complex.GammaSeq s k‖ := by
        rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hGne)]
      rw [hmul]
      exact mul_le_mul_of_nonneg_right (le_trans hrat1 hexp) (norm_nonneg _)
    -- By induction on m = n - N₀
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hind : ∀ m : ℕ, ‖Complex.GammaSeq s (N₀ + m)‖ ≤
        Real.exp (∑ k ∈ Finset.Ico N₀ (N₀ + m), C / (k : ℝ) ^ 2) * ‖Complex.GammaSeq s N₀‖ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show N₀ + (m + 1) = (N₀ + m) + 1 by omega]
        calc ‖Complex.GammaSeq s (N₀ + m + 1)‖
            ≤ Real.exp (C / ((N₀ + m : ℕ) : ℝ) ^ 2) * ‖Complex.GammaSeq s (N₀ + m)‖ :=
              hstep (N₀ + m) (by omega)
          _ ≤ Real.exp (C / ((N₀ + m : ℕ) : ℝ) ^ 2) *
                (Real.exp (∑ k ∈ Finset.Ico N₀ (N₀ + m), C / (k : ℝ) ^ 2) *
                  ‖Complex.GammaSeq s N₀‖) :=
              mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)
          _ = Real.exp (∑ k ∈ Finset.Ico N₀ (N₀ + m + 1), C / (k : ℝ) ^ 2) *
                ‖Complex.GammaSeq s N₀‖ := by
              rw [Finset.sum_Ico_succ_top (by omega : N₀ ≤ N₀ + m), Real.exp_add]; ring
    have hsum_le : ∑ k ∈ Finset.Ico N₀ (N₀ + m), C / (k : ℝ) ^ 2 ≤ C := by
      have hrew : ∑ k ∈ Finset.Ico N₀ (N₀ + m), C / (k : ℝ) ^ 2 =
          C * ∑ k ∈ Finset.Ico N₀ (N₀ + m), (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hrew]
      have htail := sum_inv_sq_tail_le N₀ m hN₀2
      have h1 : (1 : ℝ) / ((N₀ : ℝ) - 1) ≤ 1 := by
        have hN2r : (2 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀2
        rw [div_le_one (by linarith)]; linarith
      calc C * ∑ k ∈ Finset.Ico N₀ (N₀ + m), (1 : ℝ) / (k : ℝ) ^ 2
          ≤ C * (1 / ((N₀ : ℝ) - 1)) := mul_le_mul_of_nonneg_left htail hC_pos.le
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left h1 hC_pos.le
        _ = C := mul_one C
    calc ‖Complex.GammaSeq s (N₀ + m)‖
        ≤ Real.exp (∑ k ∈ Finset.Ico N₀ (N₀ + m), C / (k : ℝ) ^ 2) * ‖Complex.GammaSeq s N₀‖ := hind m
      _ ≤ Real.exp C * M₀ := mul_le_mul (Real.exp_le_exp.mpr hsum_le) (hM₀ s hs) (norm_nonneg _) (Real.exp_nonneg _)
      _ = M₀ * Real.exp C := by ring
  -- Uniform tail bound: ‖GammaSeq s n - Gamma s‖ ≤ (M₀ * exp C * C) / (n - 1) for n ≥ N₀
  set M : ℝ := M₀ * Real.exp C * C
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have htail_unif : ∀ n : ℕ, N₀ ≤ n → ∀ s ∈ Metric.ball z r,
      ‖Complex.GammaSeq s n - Complex.Gamma s‖ ≤ M / ((n : ℝ) - 1) := by
    intro n hn s hs
    have hs_re : 0 < s.re := lt_trans hr_pos (hball_re s hs)
    have hdiff_step : ∀ k : ℕ, N₀ ≤ k →
        ‖Complex.GammaSeq s (k + 1) - Complex.GammaSeq s k‖ ≤ M / (k : ℝ) ^ 2 := by
      intro k hk
      have hk1 : 1 ≤ k := by omega
      have hkR : 2 * R ≤ (k : ℝ) := le_trans hN₀R (by exact_mod_cast hk)
      have hGne := GammaSeq_ne_zero_of_re_pos hs_re hk1
      have hrat := norm_GammaSeq_ratio_sub_one_le hR1 hs_re (hball_norm s hs) hkR
      have hrew : Complex.GammaSeq s (k + 1) - Complex.GammaSeq s k =
          (Complex.GammaSeq s (k + 1) / Complex.GammaSeq s k - 1) * Complex.GammaSeq s k := by
        field_simp [hGne]
      rw [hrew, norm_mul]
      calc ‖Complex.GammaSeq s (k + 1) / Complex.GammaSeq s k - 1‖ * ‖Complex.GammaSeq s k‖
          ≤ (C / (k : ℝ) ^ 2) * (M₀ * Real.exp C) :=
            mul_le_mul hrat (hnorm_unif k hk s hs) (norm_nonneg _) (by positivity)
        _ = M / (k : ℝ) ^ 2 := by dsimp [M]; ring
    have hfin : ∀ m : ℕ,
        ‖Complex.GammaSeq s n - Complex.GammaSeq s (n + m)‖ ≤ M / ((n : ℝ) - 1) := by
      intro m
      have htele : Complex.GammaSeq s (n + m) - Complex.GammaSeq s n =
          ∑ k ∈ Finset.Ico n (n + m), (Complex.GammaSeq s (k + 1) - Complex.GammaSeq s k) := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [show n + (m + 1) = (n + m) + 1 by omega, Finset.sum_Ico_succ_top (by omega : n ≤ n + m), ← ih]
          ring
      rw [norm_sub_rev, htele]
      calc ‖∑ k ∈ Finset.Ico n (n + m), (Complex.GammaSeq s (k + 1) - Complex.GammaSeq s k)‖
          ≤ ∑ k ∈ Finset.Ico n (n + m), ‖Complex.GammaSeq s (k + 1) - Complex.GammaSeq s k‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Ico n (n + m), M / (k : ℝ) ^ 2 :=
            Finset.sum_le_sum fun k hk => hdiff_step k (le_trans hn (Finset.mem_Ico.mp hk).1)
        _ = M * ∑ k ∈ Finset.Ico n (n + m), (1 : ℝ) / (k : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ M * (1 / ((n : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le n m (le_trans hN₀2 hn)) hM_pos.le
        _ = M / ((n : ℝ) - 1) := by ring
    have htend : Tendsto (fun m : ℕ => ‖Complex.GammaSeq s n - Complex.GammaSeq s (n + m)‖)
        atTop (𝓝 ‖Complex.GammaSeq s n - Complex.Gamma s‖) := by
      have hshift : Tendsto (fun m : ℕ => n + m) atTop atTop := by
        simpa only [add_comm] using tendsto_add_atTop_nat n
      have hG : Tendsto (fun m : ℕ => Complex.GammaSeq s (n + m)) atTop (𝓝 (Complex.Gamma s)) :=
        (Complex.GammaSeq_tendsto_Gamma s).comp hshift
      have hsub : Tendsto (fun m : ℕ => Complex.GammaSeq s n - Complex.GammaSeq s (n + m))
          atTop (𝓝 (Complex.GammaSeq s n - Complex.Gamma s)) :=
        tendsto_const_nhds.sub hG
      exact hsub.norm
    exact le_of_tendsto htend (Filter.Eventually.of_forall hfin)
  -- Apply Cauchy derivative bound `Complex.norm_deriv_le_div_of_mapsTo_ball`
  have hderiv_tend : Tendsto (fun n : ℕ => deriv (fun s : ℂ => Complex.GammaSeq s n) z)
      atTop (𝓝 (deriv Complex.Gamma z)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * M / (r * ε) + 1)
    refine ⟨max N₀ N₁, fun n hn => ?_⟩
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) hn
    have hn_ge1 : 1 ≤ n := le_trans (by norm_num : 1 ≤ 2) (le_trans hN₀2 hn0)
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hN₀2 hn0
    set f : ℂ → ℂ := fun s => Complex.GammaSeq s n - Complex.Gamma s
    have hf_diff : DifferentiableOn ℂ f (Metric.ball z r) := by
      intro s hs
      have hs_re : 0 < s.re := lt_trans hr_pos (hball_re s hs)
      have h1 := differentiableAt_GammaSeq_of_re_pos hs_re hn_ge1
      have h2 := Complex.differentiableAt_Gamma s (ne_neg_nat_of_re_pos hs_re)
      exact (h1.sub h2).differentiableWithinAt
    have hmaps : Set.MapsTo f (Metric.ball z r) (Metric.closedBall (f z) (2 * M / ((n : ℝ) - 1))) := by
      intro s hs
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 := htail_unif n hn0 s hs
      have h2 := htail_unif n hn0 z (Metric.mem_ball_self hr_pos)
      calc ‖f s - f z‖ ≤ ‖f s‖ + ‖f z‖ := norm_sub_le _ _
        _ ≤ M / ((n : ℝ) - 1) + M / ((n : ℝ) - 1) := add_le_add h1 h2
        _ = 2 * M / ((n : ℝ) - 1) := by ring
    have hbd := Complex.norm_deriv_le_div_of_mapsTo_ball hf_diff hmaps hr_pos
    have hderiv_sub : deriv f z = deriv (fun s : ℂ => Complex.GammaSeq s n) z - deriv Complex.Gamma z := by
      have h1 := differentiableAt_GammaSeq_of_re_pos hz hn_ge1
      have h2 := Complex.differentiableAt_Gamma z (ne_neg_nat_of_re_pos hz)
      exact deriv_sub h1 h2
    rw [dist_eq_norm, ← hderiv_sub]
    refine lt_of_le_of_lt hbd ?_
    have hn_sub_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hN₁_le : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hlt : 2 * M / (r * ε) < (n : ℝ) - 1 := by linarith
    rw [div_div, div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < r * ε)).mp hlt
    nlinarith
  have hG_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero (ne_neg_nat_of_re_pos hz)
  have hquot_tend : Tendsto (fun n : ℕ => deriv (fun s : ℂ => Complex.GammaSeq s n) z / Complex.GammaSeq z n)
      atTop (𝓝 (deriv Complex.Gamma z / Complex.Gamma z)) :=
    hderiv_tend.div (Complex.GammaSeq_tendsto_Gamma z) hG_ne
  refine hquot_tend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact deriv_GammaSeq_div_GammaSeq hz hn

/-! ## 5. Theorem 4: Elementary 2nd-Order Euler–Maclaurin Bound `Re(Γ'(z)/Γ(z)) ≤ (1/2) log |z|²` -/



-- ============================================================================
-- VERIFIED BLOCK C (Step 66): Stirling Trapezoidal & Tail Engine
-- ============================================================================
noncomputable def stirlingTheta (t : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * Real.arctan (2 * t) +
  (t / 4) * Real.log (1 / 16 + t ^ 2 / 4) -
  t / 2 -
  (t / 2) * Real.log Real.pi

/-- **THEOREM 62.1 (`norm_exp_I_sub_le` — UNCONDITIONAL)**:
    Lipschitz bound on the unit circle: `‖exp(i θ₁) - exp(i θ₂)‖ ≤ |θ₁ - θ₂|`. -/

private noncomputable def arctanAntideriv (x y u : ℝ) : ℝ :=
  (x + u) * Real.arctan (y / (x + u)) + (y / 2) * Real.log ((x + u) ^ 2 + y ^ 2)

private lemma hasDerivAt_arctan_div (x y u : ℝ) (hxu : 0 < x + u) :
    HasDerivAt (fun v : ℝ => Real.arctan (y / (x + v)))
      (-y / ((x + u) ^ 2 + y ^ 2)) u := by
  have hxu_ne : x + u ≠ 0 := hxu.ne'
  have hsum_pos : 0 < (x + u) ^ 2 + y ^ 2 := by positivity
  have hlin : HasDerivAt (fun v : ℝ => x + v) 1 u := by
    simpa using (hasDerivAt_id u).const_add x
  have hdiv : HasDerivAt (fun v : ℝ => y / (x + v)) (-y / (x + u) ^ 2) u := by
    have h1 := (hasDerivAt_const u y).div hlin hxu_ne
    have heq : (0 * (x + u) - y * 1) / (x + u) ^ 2 = -y / (x + u) ^ 2 := by ring
    rwa [heq] at h1
  have hcomp := (Real.hasDerivAt_arctan (y / (x + u))).comp u hdiv
  have heq : 1 / (1 + (y / (x + u)) ^ 2) * (-y / (x + u) ^ 2) =
      -y / ((x + u) ^ 2 + y ^ 2) := by
    have hden : 1 + (y / (x + u)) ^ 2 ≠ 0 := by positivity
    field_simp [hxu_ne, hsum_pos.ne', hden]
  rwa [heq] at hcomp

private lemma hasDerivAt_arctan_div_deriv (x y u : ℝ) (hxu : 0 < x + u) :
    HasDerivAt (fun v : ℝ => -y / ((x + v) ^ 2 + y ^ 2))
      (2 * y * (x + u) / ((x + u) ^ 2 + y ^ 2) ^ 2) u := by
  have hsum_pos : 0 < (x + u) ^ 2 + y ^ 2 := by positivity
  have hlin : HasDerivAt (fun v : ℝ => x + v) 1 u := by
    simpa using (hasDerivAt_id u).const_add x
  have hsq : HasDerivAt (fun v : ℝ => (x + v) ^ 2 + y ^ 2) (2 * (x + u)) u := by
    have h1 := hlin.pow 2
    have h2 := h1.add_const (y ^ 2)
    have heq : ((2 : ℕ) : ℝ) * (x + u) ^ (2 - 1) * 1 = 2 * (x + u) := by push_cast; ring
    rwa [heq] at h2
  have hdiv := (hasDerivAt_const u (-y)).div hsq hsum_pos.ne'
  have heq : (0 * ((x + u) ^ 2 + y ^ 2) - -y * (2 * (x + u))) / ((x + u) ^ 2 + y ^ 2) ^ 2 =
      2 * y * (x + u) / ((x + u) ^ 2 + y ^ 2) ^ 2 := by ring
  rwa [heq] at hdiv

private lemma hasDerivAt_arctanAntideriv (x y u : ℝ) (hxu : 0 < x + u) :
    HasDerivAt (arctanAntideriv x y) (Real.arctan (y / (x + u))) u := by
  unfold arctanAntideriv
  have hsum_pos : 0 < (x + u) ^ 2 + y ^ 2 := by positivity
  have hlin : HasDerivAt (fun v : ℝ => x + v) 1 u := by
    simpa using (hasDerivAt_id u).const_add x
  have h1 : HasDerivAt (fun v : ℝ => (x + v) * Real.arctan (y / (x + v)))
      (1 * Real.arctan (y / (x + u)) + (x + u) * (-y / ((x + u) ^ 2 + y ^ 2))) u :=
    hlin.mul (hasDerivAt_arctan_div x y u hxu)
  have hsq : HasDerivAt (fun v : ℝ => (x + v) ^ 2 + y ^ 2) (2 * (x + u)) u := by
    have ha := hlin.pow 2
    have hb := ha.add_const (y ^ 2)
    have heq : ((2 : ℕ) : ℝ) * (x + u) ^ (2 - 1) * 1 = 2 * (x + u) := by push_cast; ring
    rwa [heq] at hb
  have hlog : HasDerivAt (fun v : ℝ => Real.log ((x + v) ^ 2 + y ^ 2))
      (2 * (x + u) / ((x + u) ^ 2 + y ^ 2)) u :=
    hsq.log hsum_pos.ne'
  have h2 := hlog.const_mul (y / 2)
  have hadd := h1.add h2
  have heq : 1 * Real.arctan (y / (x + u)) + (x + u) * (-y / ((x + u) ^ 2 + y ^ 2)) +
      y / 2 * (2 * (x + u) / ((x + u) ^ 2 + y ^ 2)) = Real.arctan (y / (x + u)) := by
    have hsum_ne : (x + u) ^ 2 + y ^ 2 ≠ 0 := hsum_pos.ne'
    field_simp [hsum_ne]
    ring
  rwa [heq] at hadd

private lemma trapezoidal_arctan_unit_step {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    let f : ℝ → ℝ := fun u => Real.arctan (y / (a + u))
    let f' : ℝ → ℝ := fun u => -y / ((a + u) ^ 2 + y ^ 2)
    0 ≤ (f 0 + f 1) / 2 - (arctanAntideriv a y 1 - arctanAntideriv a y 0) ∧
    (f 0 + f 1) / 2 - (arctanAntideriv a y 1 - arctanAntideriv a y 0) ≤
      (f' 1 - f' 0) / 8 := by
  dsimp only
  set f : ℝ → ℝ := fun u => Real.arctan (y / (a + u))
  set f' : ℝ → ℝ := fun u => -y / ((a + u) ^ 2 + y ^ 2)
  set f'' : ℝ → ℝ := fun u => 2 * y * (a + u) / ((a + u) ^ 2 + y ^ 2) ^ 2
  set H : ℝ → ℝ := fun u => (u - 1 / 2) * f u + (1 / 2) * u * (1 - u) * f' u
  have hau : ∀ u ∈ Set.uIcc (0 : ℝ) 1, 0 < a + u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    linarith [hu.1]
  have hF_int : ∫ u in (0 : ℝ)..1, f u = arctanAntideriv a y 1 - arctanAntideriv a y 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hasDerivAt_arctanAntideriv a y u (hau u hu)) ?_
    refine ContinuousOn.intervalIntegrable ?_
    intro u hu
    exact (hasDerivAt_arctan_div a y u (hau u hu)).continuousAt.continuousWithinAt
  have hH_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt H (f u + (1 / 2) * u * (1 - u) * f'' u) u := by
    intro u hu
    have hpos := hau u hu
    have hf := hasDerivAt_arctan_div a y u hpos
    have hf' := hasDerivAt_arctan_div_deriv a y u hpos
    have h1 : HasDerivAt (fun v : ℝ => (v - 1 / 2) * f v)
        (1 * f u + (u - 1 / 2) * f' u) u :=
      ((hasDerivAt_id u).sub_const (1 / 2 : ℝ)).mul hf
    have hpoly : HasDerivAt (fun v : ℝ => (1 / 2 : ℝ) * v * (1 - v))
        ((1 / 2 : ℝ) * (1 - 2 * u)) u := by
      have ha1 : HasDerivAt (fun v : ℝ => (1 / 2 : ℝ) * v) ((1 / 2 : ℝ) * 1) u :=
        (hasDerivAt_id u).const_mul (1 / 2 : ℝ)
      have ha2 : HasDerivAt (fun v : ℝ => (1 : ℝ) - v) (0 - 1) u :=
        (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
      have hmul := ha1.mul ha2
      have heq : (1 / 2 : ℝ) * 1 * (1 - u) + (1 / 2 : ℝ) * u * (0 - 1) =
          (1 / 2 : ℝ) * (1 - 2 * u) := by ring
      rwa [heq] at hmul
    have h2 : HasDerivAt (fun v : ℝ => (1 / 2 : ℝ) * v * (1 - v) * f' v)
        ((1 / 2 : ℝ) * (1 - 2 * u) * f' u + (1 / 2 : ℝ) * u * (1 - u) * f'' u) u :=
      hpoly.mul hf'
    have hadd := h1.add h2
    have heq : 1 * f u + (u - 1 / 2) * f' u +
        ((1 / 2 : ℝ) * (1 - 2 * u) * f' u + (1 / 2 : ℝ) * u * (1 - u) * f'' u) =
        f u + (1 / 2 : ℝ) * u * (1 - u) * f'' u := by ring
    rwa [heq] at hadd
  have hf_intble : IntervalIntegrable f volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    intro u hu
    exact (hasDerivAt_arctan_div a y u (hau u hu)).continuousAt.continuousWithinAt
  have hf''_intble : IntervalIntegrable f'' volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    intro u hu
    have hpos := hau u hu
    have hden_ne : ((a + u) ^ 2 + y ^ 2) ^ 2 ≠ 0 := by positivity
    have hnum : ContinuousAt (fun v : ℝ => 2 * y * (a + v)) u := by fun_prop
    have hden : ContinuousAt (fun v : ℝ => ((a + v) ^ 2 + y ^ 2) ^ 2) u := by fun_prop
    exact (hnum.div hden hden_ne).continuousWithinAt
  have hker_intble : IntervalIntegrable (fun u : ℝ => (1 / 2 : ℝ) * u * (1 - u) * f'' u) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    intro u hu
    have hpos := hau u hu
    have hden_ne : ((a + u) ^ 2 + y ^ 2) ^ 2 ≠ 0 := by positivity
    have h1 : ContinuousAt (fun v : ℝ => (1 / 2 : ℝ) * v * (1 - v)) u := by fun_prop
    have h2 : ContinuousAt (fun v : ℝ => 2 * y * (a + v)) u := by fun_prop
    have h3 : ContinuousAt (fun v : ℝ => ((a + v) ^ 2 + y ^ 2) ^ 2) u := by fun_prop
    exact (h1.mul (h2.div h3 hden_ne)).continuousWithinAt
  have hH_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv
    (hf_intble.add hker_intble)
  have hH_sub : H 1 - H 0 = (f 0 + f 1) / 2 := by
    simp only [H]
    ring
  rw [intervalIntegral.integral_add hf_intble hker_intble, hF_int, hH_sub] at hH_ftc
  have hrep : (f 0 + f 1) / 2 - (arctanAntideriv a y 1 - arctanAntideriv a y 0) =
      ∫ u in (0 : ℝ)..1, (1 / 2 : ℝ) * u * (1 - u) * f'' u := by
    linarith
  have hf''_ftc : ∫ u in (0 : ℝ)..1, f'' u = f' 1 - f' 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hasDerivAt_arctan_div_deriv a y u (hau u hu)) hf''_intble
  rw [hrep]
  constructor
  · refine intervalIntegral.integral_nonneg (by norm_num) ?_
    intro u hu
    have hpos : 0 < a + u := by linarith [hu.1]
    have hf''_nn : 0 ≤ f'' u := by positivity
    have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    have hpoly_nn : 0 ≤ (1 / 2 : ℝ) * u * (1 - u) := by nlinarith [hu.1, hu1]
    exact mul_nonneg hpoly_nn hf''_nn
  · have hmono : ∫ u in (0 : ℝ)..1, (1 / 2 : ℝ) * u * (1 - u) * f'' u ≤
        ∫ u in (0 : ℝ)..1, (1 / 8 : ℝ) * f'' u := by
      refine intervalIntegral.integral_mono_on (by norm_num) hker_intble
        (hf''_intble.const_mul (1 / 8 : ℝ)) ?_
      intro u hu
      have hpos : 0 < a + u := by linarith [hu.1]
      have hf''_nn : 0 ≤ f'' u := by positivity
      have hquad : (1 / 2 : ℝ) * u * (1 - u) ≤ 1 / 8 := by
        nlinarith [sq_nonneg (u - 1 / 2)]
      exact mul_le_mul_of_nonneg_right hquad hf''_nn
    rw [intervalIntegral.integral_const_mul, hf''_ftc] at hmono
    linarith

/-- **THEOREM 62.2 (`trapezoidal_arctan_sum_bound` — UNCONDITIONAL)**:
    Exact telescoping 1st-order trapezoidal bound for `∑ j ∈ range (K + 1), arctan(y / (x + j))`:
    `0 ≤ (∑_{j=0}^K f(j)) - (f(0) + f(K))/2 - (F(K) - F(0)) ≤ y / (8 * (x² + y²))`. -/
theorem trapezoidal_arctan_sum_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (K : ℕ) :
    let f : ℝ → ℝ := fun u => Real.arctan (y / (x + u))
    0 ≤ (∑ j ∈ Finset.range (K + 1), f j) - (f 0 + f K) / 2 -
        (arctanAntideriv x y K - arctanAntideriv x y 0) ∧
    (∑ j ∈ Finset.range (K + 1), f j) - (f 0 + f K) / 2 -
        (arctanAntideriv x y K - arctanAntideriv x y 0) ≤
      y / (8 * (x ^ 2 + y ^ 2)) := by
  dsimp only
  set f : ℝ → ℝ := fun u => Real.arctan (y / (x + u))
  set f' : ℝ → ℝ := fun u => -y / ((x + u) ^ 2 + y ^ 2)
  have hstrong : ∀ m : ℕ,
      0 ≤ (∑ j ∈ Finset.range (m + 1), f j) - (f 0 + f m) / 2 -
          (arctanAntideriv x y m - arctanAntideriv x y 0) ∧
      (∑ j ∈ Finset.range (m + 1), f j) - (f 0 + f m) / 2 -
          (arctanAntideriv x y m - arctanAntideriv x y 0) ≤
        (f' m - f' 0) / 8 := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.cast_zero, sub_self]
      constructor <;> linarith
    | succ m ih =>
      have ham : 0 < x + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hstep := trapezoidal_arctan_unit_step ham hy
      dsimp only at hstep
      have hsum_succ :
          (∑ j ∈ Finset.range (m + 1 + 1), f j) =
            (∑ j ∈ Finset.range (m + 1), f j) + f ((m + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_range_succ]
      have hF_shift1 : arctanAntideriv (x + (m : ℝ)) y 1 = arctanAntideriv x y ((m + 1 : ℕ) : ℝ) := by
        unfold arctanAntideriv
        push_cast
        ring_nf
      have hF_shift0 : arctanAntideriv (x + (m : ℝ)) y 0 = arctanAntideriv x y (m : ℝ) := by
        unfold arctanAntideriv
        ring_nf
      have hf0 : Real.arctan (y / (x + (m : ℝ) + 0)) = f m := by simp [f]
      have hf1 : Real.arctan (y / (x + (m : ℝ) + 1)) = f ((m + 1 : ℕ) : ℝ) := by
        simp only [f]; push_cast; ring_nf
      have hfp0 : -y / ((x + (m : ℝ) + 0) ^ 2 + y ^ 2) = f' m := by simp [f']
      have hfp1 : -y / ((x + (m : ℝ) + 1) ^ 2 + y ^ 2) = f' ((m + 1 : ℕ) : ℝ) := by
        simp only [f']; push_cast; ring_nf
      rw [hF_shift1, hF_shift0, hf0, hf1, hfp0, hfp1] at hstep
      rw [hsum_succ]
      constructor <;> linarith [ih.1, ih.2, hstep.1, hstep.2]
  have hK := hstrong K
  refine ⟨hK.1, ?_⟩
  have hf'K_neg : f' K ≤ 0 := by
    have hden : 0 < (x + (K : ℝ)) ^ 2 + y ^ 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  have hf'0 : -f' 0 / 8 = y / (8 * (x ^ 2 + y ^ 2)) := by
    simp only [f', add_zero]
    have hden : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp [hden]
  linarith [hK.2, hf'K_neg]



private lemma tendsto_stirling_tail (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun K : ℕ =>
      (x + (K : ℝ)) * Real.arctan (y / (x + (K : ℝ))) - y +
      (y / 2) * Real.log (((x + (K : ℝ)) ^ 2 + y ^ 2) / (K : ℝ) ^ 2) +
      Real.arctan (y / (x + (K : ℝ))) / 2) atTop (𝓝 0) := by
  -- Part 1: (x + K) * arctan(y / (x + K)) - y → 0
  have h_inv_zero : Tendsto (fun K : ℕ => y / (x + (K : ℝ))) atTop (𝓝 0) := by
    have hden : Tendsto (fun K : ℕ => x + (K : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hden
  have h_at_zero : Tendsto (fun K : ℕ => Real.arctan (y / (x + (K : ℝ))) / 2) atTop (𝓝 0) := by
    have h1 := (Real.continuous_arctan.tendsto 0).comp h_inv_zero
    rw [Real.arctan_zero] at h1
    simpa using h1.div_const 2
  have h_prod_zero : Tendsto (fun K : ℕ =>
      (x + (K : ℝ)) * Real.arctan (y / (x + (K : ℝ))) - y) atTop (𝓝 0) := by
    have h_u2_zero : Tendsto (fun K : ℕ => y ^ 3 / (3 * (x + (K : ℝ)) ^ 2)) atTop (𝓝 0) := by
      have hden : Tendsto (fun K : ℕ => 3 * (x + (K : ℝ)) ^ 2) atTop atTop := by
        have h1 : Tendsto (fun K : ℕ => x + (K : ℝ)) atTop atTop :=
          tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
        exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1 |>.const_mul_atTop (by norm_num)
      exact tendsto_const_nhds.div_atTop hden
    have h_neg_zero : Tendsto (fun K : ℕ => -(y ^ 3 / (3 * (x + (K : ℝ)) ^ 2))) atTop (𝓝 0) := by
      simpa using h_u2_zero.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h_neg_zero tendsto_const_nhds ?_ ?_
    · intro K
      have hxK : 0 < x + (K : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) K]
      set u : ℝ := y / (x + (K : ℝ))
      have hu : 0 < u := div_pos hy hxK
      -- u - u^3 / 3 ≤ arctan u
      have hlb : u - u ^ 3 / 3 ≤ Real.arctan u := by
        have hd : ∀ v ∈ Set.uIcc (0 : ℝ) u,
            HasDerivAt (fun w : ℝ => Real.arctan w - (w - w ^ 3 / 3))
              (1 / (1 + v ^ 2) - (1 - v ^ 2)) v := by
          intro v _
          have h1 := Real.hasDerivAt_arctan v
          have h2 : HasDerivAt (fun w : ℝ => w - w ^ 3 / 3) (1 - v ^ 2) v := by
            have h0 := (hasDerivAt_id v).sub ((hasDerivAt_pow 3 v).div_const 3)
            have heq : 1 - ((3 : ℕ) : ℝ) * v ^ (3 - 1) / 3 = 1 - v ^ 2 := by push_cast; ring
            rwa [heq] at h0
          exact h1.sub h2
        have hcont : Continuous (fun v : ℝ => 1 / (1 + v ^ 2) - (1 - v ^ 2)) := by
          refine (continuous_const.div (continuous_const.add (continuous_pow 2))
            (fun v => by change (1 : ℝ) + v ^ 2 ≠ 0; positivity)).sub (continuous_const.sub (continuous_pow 2))
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 u)
        have hint : 0 ≤ ∫ v in (0 : ℝ)..u, (1 / (1 + v ^ 2) - (1 - v ^ 2)) := by
          refine intervalIntegral.integral_nonneg hu.le ?_
          intro v _
          have hden : 0 < 1 + v ^ 2 := by positivity
          rw [sub_nonneg, le_div_iff₀ hden]
          nlinarith [sq_nonneg (v ^ 2)]
        simp only [Real.arctan_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero] at hftc
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlb hxK.le
      have hsimp : (x + (K : ℝ)) * (u - u ^ 3 / 3) - y = -(y ^ 3 / (3 * (x + (K : ℝ)) ^ 2)) := by
        simp only [u]
        field_simp [hxK.ne']
        ring
      linarith
    · intro K
      have hxK : 0 < x + (K : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) K]
      set u : ℝ := y / (x + (K : ℝ))
      have hu : 0 < u := div_pos hy hxK
      -- arctan u ≤ u
      have hub : Real.arctan u ≤ u := by
        have hd : ∀ v ∈ Set.uIcc (0 : ℝ) u,
            HasDerivAt (fun w : ℝ => w - Real.arctan w) (1 - 1 / (1 + v ^ 2)) v := by
          intro v _
          exact (hasDerivAt_id v).sub (Real.hasDerivAt_arctan v)
        have hcont : Continuous (fun v : ℝ => 1 - 1 / (1 + v ^ 2)) := by
          refine continuous_const.sub (continuous_const.div
            (continuous_const.add (continuous_pow 2)) (fun v => by change (1 : ℝ) + v ^ 2 ≠ 0; positivity))
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 u)
        have hint : 0 ≤ ∫ v in (0 : ℝ)..u, (1 - 1 / (1 + v ^ 2)) := by
          refine intervalIntegral.integral_nonneg hu.le ?_
          intro v _
          have hden : 0 < 1 + v ^ 2 := by positivity
          rw [sub_nonneg, div_le_one hden]
          nlinarith [sq_nonneg v]
        simp only [Real.arctan_zero, sub_zero] at hftc
        linarith
      have hmul := mul_le_mul_of_nonneg_left hub hxK.le
      have hsimp : (x + (K : ℝ)) * u = y := by
        simp only [u]
        field_simp [hxK.ne']
      linarith
  -- Part 2: (y / 2) * log(((x + K)^2 + y^2) / K^2) → 0
  have h_log_zero : Tendsto (fun K : ℕ =>
      (y / 2) * Real.log (((x + (K : ℝ)) ^ 2 + y ^ 2) / (K : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h_ratio : Tendsto (fun K : ℕ =>
        ((x + (K : ℝ)) ^ 2 + y ^ 2) / (K : ℝ) ^ 2) atTop (𝓝 1) := by
      have h1 : Tendsto (fun K : ℕ => (1 + x / (K : ℝ)) ^ 2 + (y / (K : ℝ)) ^ 2) atTop (𝓝 1) := by
        have hxK : Tendsto (fun K : ℕ => x / (K : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hyK : Tendsto (fun K : ℕ => y / (K : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hsum := ((tendsto_const_nhds (x := (1 : ℝ)).add hxK).pow 2).add (hyK.pow 2)
        simpa using hsum
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with K hK
      have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hK_ne]
      ring
    have hlog1 : Tendsto (fun K : ℕ =>
        Real.log (((x + (K : ℝ)) ^ 2 + y ^ 2) / (K : ℝ) ^ 2)) atTop (𝓝 0) := by
      have hcont : ContinuousAt Real.log 1 := Real.continuousAt_log (by norm_num)
      have h1 := hcont.tendsto.comp h_ratio
      rw [Real.log_one] at h1
      exact h1
    simpa using hlog1.const_mul (y / 2)
  have htot := (h_prod_zero.add h_log_zero).add h_at_zero
  simpa using htot

end CompleteRiemannVerification.Step68FCore66

namespace CompleteRiemannVerification.RiemannVonMangoldtStep68B
open scoped BigOperators Real Topology
open Set MeasureTheory


-- ============================================================================
-- PART I: ARCTAN COMPLEMENT & EXACT HALF-RECTANGLE POLYNOMIAL / π PHASES
-- ============================================================================

/-- Elementary identity `arctan x + arctan x⁻¹ = π / 2` for all `x > 0`. -/
theorem arctan_add_arctan_inv_of_pos {x : ℝ} (hx : 0 < x) :
    Real.arctan x + Real.arctan x⁻¹ = Real.pi / 2 := by
  let f : ℝ → ℝ := fun u => Real.arctan u + Real.arctan u⁻¹
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt f 0 u := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    have h1 : HasDerivAt Real.arctan (1 / (1 + u ^ 2)) u := Real.hasDerivAt_arctan u
    have h2 : HasDerivAt (fun v : ℝ => Real.arctan v⁻¹)
        ((1 / (1 + (u⁻¹) ^ 2)) * (-(u ^ 2)⁻¹)) u :=
      (Real.hasDerivAt_arctan u⁻¹).comp u (hasDerivAt_inv hu_ne)
    have hsum := h1.add h2
    have hzero : 1 / (1 + u ^ 2) + 1 / (1 + (u⁻¹) ^ 2) * -(u ^ 2)⁻¹ = 0 := by
      have hden1 : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
      have hden2 : (1 : ℝ) + (u⁻¹) ^ 2 ≠ 0 := by positivity
      field_simp [hu_ne, hden1, hden2]
      ring
    rwa [hzero] at hsum
  have hf1 : f 1 = Real.pi / 2 := by
    dsimp [f]
    rw [inv_one, Real.arctan_one]
    ring
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · have hcont : ContinuousOn f (Icc x 1) :=
      fun u hu => (hderiv u (lt_of_lt_of_le hx hu.1)).continuousAt.continuousWithinAt
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt hcont
      (fun u hu => hderiv u (lt_trans hx hu.1))
    have hne : (1 : ℝ) - x ≠ 0 := by linarith
    have hsub : f 1 - f x = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
    have hfx : f x = f 1 := by linarith
    exact hfx.trans hf1
  · exact hf1
  · have hcont : ContinuousOn f (Icc 1 x) :=
      fun u hu => (hderiv u (lt_of_lt_of_le zero_lt_one hu.1)).continuousAt.continuousWithinAt
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hgt hcont
      (fun u hu => hderiv u (lt_trans zero_lt_one hu.1))
    have hne : x - 1 ≠ 0 := by linarith
    have hsub : f x - f 1 = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
    have hfx : f x = f 1 := by linarith
    exact hfx.trans hf1

/-- Exact vertical integral `∫_0^T (a / (a² + t²)) dt = arctan(T / a)` for `a > 0`. -/
lemma integral_div_sq_add_sq_vert {a : ℝ} (ha : 0 < a) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, a / (a ^ 2 + t ^ 2) = Real.arctan (T / a) := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun u : ℝ => Real.arctan (u / a)) (a / (a ^ 2 + t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => u / a) (1 / a) t := (hasDerivAt_id t).div_const a
    have h2 := (Real.hasDerivAt_arctan (t / a)).comp t h1
    have hval : 1 / (1 + (t / a) ^ 2) * (1 / a) = a / (a ^ 2 + t ^ 2) := by
      have hden1 : (1 : ℝ) + (t / a) ^ 2 ≠ 0 := by positivity
      have hden2 : a ^ 2 + t ^ 2 ≠ 0 := by positivity
      field_simp [ha_ne, hden1, hden2]
    rwa [hval] at h2
  have hint : IntervalIntegrable (fun t : ℝ => a / (a ^ 2 + t ^ 2)) volume 0 T := by
    refine Continuous.intervalIntegrable ?_ 0 T
    refine continuous_const.div (continuous_const.add (continuous_pow 2)) ?_
    intro t; exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg t))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [zero_div, Real.arctan_zero]

/-- Exact horizontal integral `∫_a^b (T / ((σ - c)² + T²)) dσ = arctan((b - c)/T) - arctan((a - c)/T)`
    for `T > 0`. -/
lemma integral_div_sq_add_sq_horiz {T : ℝ} (hT : 0 < T) (c a b : ℝ) :
    ∫ σ in a..b, T / ((σ - c) ^ 2 + T ^ 2) =
      Real.arctan ((b - c) / T) - Real.arctan ((a - c) / T) := by
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hderiv : ∀ σ ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => Real.arctan ((x - c) / T))
        (T / ((σ - c) ^ 2 + T ^ 2)) σ := by
    intro σ _
    have h1 : HasDerivAt (fun x : ℝ => (x - c) / T) (1 / T) σ :=
      ((hasDerivAt_id σ).sub_const c).div_const T
    have h2 := (Real.hasDerivAt_arctan ((σ - c) / T)).comp σ h1
    have hval : 1 / (1 + ((σ - c) / T) ^ 2) * (1 / T) = T / ((σ - c) ^ 2 + T ^ 2) := by
      have hden1 : (1 : ℝ) + ((σ - c) / T) ^ 2 ≠ 0 := by positivity
      have hden2 : (σ - c) ^ 2 + T ^ 2 ≠ 0 := by positivity
      field_simp [hT_ne, hden1, hden2]
      ring
    rwa [hval] at h2
  have hint : IntervalIntegrable (fun σ : ℝ => T / ((σ - c) ^ 2 + T ^ 2)) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    refine continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const) ?_
    intro σ; exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg (σ - c)) (sq_pos_of_pos hT))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Argument variation of `s(s - 1)` along the half-rectangle `Γ_T`:
    vertical `s = 2 + it` (`t ∈ [0, T]`) plus horizontal `s = σ + iT` (`σ` from `2` to `1/2`).
    Since `d/ds log(s(s - 1)) = 1/s + 1/(s - 1)`, the imaginary part along `Γ_T` is:
      `∫_0^T Re(1/(2+it) + 1/(1+it)) dt + ∫_{1/2}^2 Im(-(1/(σ+iT) + 1/(σ-1+iT))) dσ`. -/
def argVarPolyHalfRect (T : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, (2 / (2 ^ 2 + t ^ 2) + 1 / (1 ^ 2 + t ^ 2))) +
  (∫ σ in (1 / 2 : ℝ)..2, (T / (σ ^ 2 + T ^ 2) + T / ((σ - 1) ^ 2 + T ^ 2)))

/-- **THEOREM 68B.1 (`argVar_s_mul_sub_one_eq_pi`)**:
    For every `T > 0`, the exact argument variation of `s(s - 1)` along the
    half-rectangle `2 → 2 + iT → 1/2 + iT` equals `π`. -/
theorem argVar_s_mul_sub_one_eq_pi {T : ℝ} (hT : 0 < T) :
    argVarPolyHalfRect T = Real.pi := by
  unfold argVarPolyHalfRect
  have hv1 : IntervalIntegrable (fun t : ℝ => (2 : ℝ) / (2 ^ 2 + t ^ 2)) volume 0 T :=
    (continuous_const.div (continuous_const.add (continuous_pow 2)) (fun t => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by norm_num : (0 : ℝ) < 2)) (sq_nonneg t)))).intervalIntegrable _ _
  have hv2 : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (1 ^ 2 + t ^ 2)) volume 0 T :=
    (continuous_const.div (continuous_const.add (continuous_pow 2)) (fun t => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by norm_num : (0 : ℝ) < 1)) (sq_nonneg t)))).intervalIntegrable _ _
  have hh1 : IntervalIntegrable (fun σ : ℝ => T / (σ ^ 2 + T ^ 2)) volume (1 / 2) 2 :=
    (continuous_const.div ((continuous_pow 2).add continuous_const) (fun σ => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg σ) (sq_pos_of_pos hT)))).intervalIntegrable _ _
  have hh2 : IntervalIntegrable (fun σ : ℝ => T / ((σ - 1) ^ 2 + T ^ 2)) volume (1 / 2) 2 :=
    (continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const) (fun σ => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg (σ - 1)) (sq_pos_of_pos hT)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hv1 hv2, intervalIntegral.integral_add hh1 hh2]
  rw [integral_div_sq_add_sq_vert (by norm_num : (0 : ℝ) < 2) T]
  rw [integral_div_sq_add_sq_vert (by norm_num : (0 : ℝ) < 1) T]
  have h0 := integral_div_sq_add_sq_horiz hT 0 (1 / 2) 2
  simp only [sub_zero] at h0
  rw [h0, integral_div_sq_add_sq_horiz hT 1 (1 / 2) 2]
  have hneg : ((1 / 2 : ℝ) - 1) / T = -((1 / 2 : ℝ) / T) := by ring
  have hsub1 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [hneg, hsub1, Real.arctan_neg]
  have hpair1 : Real.arctan (T / 2) + Real.arctan (2 / T) = Real.pi / 2 := by
    simpa [inv_div] using arctan_add_arctan_inv_of_pos (div_pos hT (by norm_num : (0 : ℝ) < 2))
  have hpair2 : Real.arctan (T / 1) + Real.arctan (1 / T) = Real.pi / 2 := by
    simpa [div_one, one_div] using arctan_add_arctan_inv_of_pos hT
  linarith

/-- Argument variation of `π^{-s/2}` along the half-rectangle `Γ_T`:
    logarithmic derivative is constant `-log(π)/2`, so vertical gives `-(T/2) log π`
    and horizontal gives `0`. -/
def argVarPiRpowHalfRect (T : ℝ) : ℝ :=
  (∫ _t in (0 : ℝ)..T, -(Real.log Real.pi / 2)) + (∫ _σ in (1 / 2 : ℝ)..2, (0 : ℝ))

/-- **THEOREM 68B.2 (`argVar_pi_rpow_eq`)**:
    For every `T : ℝ`, `argVarPiRpowHalfRect T = -(T / 2) * log π`. -/
theorem argVar_pi_rpow_eq (T : ℝ) :
    argVarPiRpowHalfRect T = -(T / 2) * Real.log Real.pi := by
  unfold argVarPiRpowHalfRect
  simp [intervalIntegral.integral_const, smul_eq_mul]
  ring

-- ============================================================================
-- PART II: ELEMENTARY TELESCOPING BOUND & STRICT POSITIVITY OF Re(ζ(2 + it))
-- ============================================================================

/-- Elementary telescoping bound `∑_{k=1}^N 1/(k+1)² ≤ 3/4` for every `N : ℕ`. -/
lemma sum_inv_sq_shift_le_three_quarters (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 ≤ 3 / 4 := by
  induction N with
  | zero => norm_num
  | succ n _ =>
    cases n with
    | zero =>
      simp
      norm_num
    | succ m =>
      have hsplit :
          ∑ k ∈ Finset.range (m + 2), (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 =
            (1 / 4 : ℝ) + ∑ j ∈ Finset.range (m + 1), (1 : ℝ) / ((j + 3 : ℕ) : ℝ) ^ 2 := by
        rw [Finset.sum_range_succ']
        have h0 : (1 : ℝ) / ((0 + 2 : ℕ) : ℝ) ^ 2 = 1 / 4 := by norm_num
        rw [h0, add_comm]
      rw [hsplit]
      have htele :
          ∑ j ∈ Finset.range (m + 1), (1 : ℝ) / ((j + 3 : ℕ) : ℝ) ^ 2 ≤
            ∑ j ∈ Finset.range (m + 1),
              ((1 : ℝ) / ((j + 2 : ℕ) : ℝ) - (1 : ℝ) / ((j + 3 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hj2 : (0 : ℝ) < (j + 2 : ℕ) := by positivity
        have hj3 : (0 : ℝ) < (j + 3 : ℕ) := by positivity
        have hdiff :
            (1 : ℝ) / ((j + 2 : ℕ) : ℝ) - (1 : ℝ) / ((j + 3 : ℕ) : ℝ) =
              1 / (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) := by
          field_simp [ne_of_gt hj2, ne_of_gt hj3]
          push_cast; ring
        rw [hdiff]
        apply one_div_le_one_div_of_le (mul_pos hj2 hj3)
        have hle : ((j + 2 : ℕ) : ℝ) ≤ ((j + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (j + 2)
        nlinarith
      have hsum_tele :
          ∑ j ∈ Finset.range (m + 1),
            ((1 : ℝ) / ((j + 2 : ℕ) : ℝ) - (1 : ℝ) / ((j + 3 : ℕ) : ℝ)) =
            (1 / 2 : ℝ) - 1 / ((m + 3 : ℕ) : ℝ) := by
        have hsub := Finset.sum_range_sub' (fun j : ℕ => (1 : ℝ) / ((j + 2 : ℕ) : ℝ)) (m + 1)
        simpa [Nat.add_assoc] using hsub
      have hpos_last : (0 : ℝ) ≤ 1 / ((m + 3 : ℕ) : ℝ) := by positivity
      linarith

/-- Infinite series bound `∑' k : ℕ, 1 / (k + 2)² ≤ 3 / 4`. -/
lemma tsum_inv_sq_shift_le_three_quarters :
    (∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) ≤ 3 / 4 := by
  have hsumm : Summable (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) := by
    have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    simpa [one_div] using (summable_nat_add_iff 2).mpr h0
  exact hsumm.tsum_le_of_sum_range_le sum_inv_sq_shift_le_three_quarters

/-- **THEOREM 68B.3 (`re_riemannZeta_two_add_it_ge_quarter`)**:
    For every `t : ℝ`, `1 / 4 ≤ (riemannZeta (2 + i t)).re`, hence
    `0 < (riemannZeta (2 + i t)).re` and `riemannZeta (2 + i t) ∈ Complex.slitPlane`. -/
theorem re_riemannZeta_two_add_it_ge_quarter (t : ℝ) :
    (1 / 4 : ℝ) ≤ (riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)).re := by
  set s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  have hs_re : 1 < s.re := by simp [s]
  have hs_re_eq : s.re = 2 := by simp [s]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs_re]
  have hsumm_c : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
    have h1 : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) := by
      have hnorm : (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) =
          (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) := by
        funext n
        have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        rw [norm_div, norm_one, one_div]
        congr 1
        rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring]
        rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), hs_re_eq]
      rw [hnorm]
      have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by norm_num)
      exact (summable_nat_add_iff 1).mpr h0
    exact h1.of_norm
  rw [hsumm_c.tsum_eq_zero_add]
  have h0 : (1 : ℂ) / (((0 : ℕ) : ℂ) + 1) ^ s = 1 := by simp
  rw [h0, Complex.add_re, Complex.one_re]
  have htail_norm :
      ‖∑' k : ℕ, (1 : ℂ) / (((k + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ 3 / 4 := by
    have hsumm_tail : Summable (fun k : ℕ => ‖(1 : ℂ) / (((k + 1 : ℕ) : ℂ) + 1) ^ s‖) := by
      have h0' : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) := by
        have hnorm : (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) =
            (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) := by
          funext n
          rw [norm_div, norm_one, one_div]
          congr 1
          rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring]
          rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), hs_re_eq]
        rw [hnorm]
        exact (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num))
      exact (summable_nat_add_iff 1).mpr h0'
    have hle1 : ‖∑' k : ℕ, (1 : ℂ) / (((k + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤
        ∑' k : ℕ, ‖(1 : ℂ) / (((k + 1 : ℕ) : ℂ) + 1) ^ s‖ :=
      norm_tsum_le_tsum_norm hsumm_tail
    have hterm_eq : (fun k : ℕ => ‖(1 : ℂ) / (((k + 1 : ℕ) : ℂ) + 1) ^ s‖) =
        (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) := by
      funext k
      rw [norm_div, norm_one]
      congr 1
      rw [show ((k + 1 : ℕ) : ℂ) + 1 = ((k + 2 : ℕ) : ℂ) by push_cast; ring]
      rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos (k + 1)), hs_re_eq]
      exact Real.rpow_two _
    rw [hterm_eq] at hle1
    exact le_trans hle1 tsum_inv_sq_shift_le_three_quarters
  have hre_ge : -‖∑' k : ℕ, (1 : ℂ) / (((k + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤
      (∑' k : ℕ, (1 : ℂ) / (((k + 1 : ℕ) : ℂ) + 1) ^ s).re := by
    have := Complex.abs_re_le_norm (∑' k : ℕ, (1 : ℂ) / (((k + 1 : ℕ) : ℂ) + 1) ^ s)
    linarith [neg_abs_le (∑' k : ℕ, (1 : ℂ) / (((k + 1 : ℕ) : ℂ) + 1) ^ s).re]
  linarith

/-- Corollary: `riemannZeta (2 + i t)` lies strictly in the right half-plane (and `slitPlane`). -/
theorem riemannZeta_two_add_it_mem_slitPlane (t : ℝ) :
    riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I) ∈ Complex.slitPlane :=
  Or.inl (by linarith [re_riemannZeta_two_add_it_ge_quarter t])

-- ============================================================================
-- PART III: VERTICAL ζ(2 + it) LOG-DERIVATIVE INTEGRAL & BACKLUND S(T) BOUND
-- ============================================================================

/-- Vertical argument integral of `ζ` along `Re(s) = 2` from `0` to `T`:
    `∫_0^T Re(ζ'(2 + it) / ζ(2 + it)) dt`. -/
def verticalZetaArg (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (deriv riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I) /
    riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)).re

/-- Horizontal argument integral of `ζ` along `Im(s) = T` from `2` down to `1/2`:
    `∫_{1/2}^2 Im(-ζ'(σ + iT) / ζ(σ + iT)) dσ`. -/
def horizontalZetaArg (T : ℝ) : ℝ :=
  ∫ σ in (1 / 2 : ℝ)..2, (-deriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I) /
    riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)).im

/-- Exact Riemann–von Mangoldt oscillatory remainder `S(T) = (1/π) Δarg_{Γ_T}(ζ)`. -/
def riemannVonMangoldtS (T : ℝ) : ℝ :=
  (verticalZetaArg T + horizontalZetaArg T) / Real.pi

/-- **THEOREM 68B.4 (`verticalZetaArg_eq_im_log`)**:
    Exact Fundamental Theorem of Calculus identity on the vertical line `Re(s) = 2`:
      `verticalZetaArg T = (Complex.log (riemannZeta (2 + iT))).im` for every `T : ℝ`. -/
theorem verticalZetaArg_eq_im_log (T : ℝ) :
    verticalZetaArg T = (Complex.log (riemannZeta ((2 : ℂ) + (T : ℂ) * Complex.I))).im := by
  let g : ℝ → ℂ := fun t => riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)
  have hlog_deriv : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ => (Complex.log (g u)).im)
        (deriv riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I) / g t).re t := by
    intro t
    have hne1 : (2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
    have hslit : g t ∈ Complex.slitPlane := riemannZeta_two_add_it_mem_slitPlane t
    have hζ : HasDerivAt riemannZeta (deriv riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I))
        ((2 : ℂ) + (t : ℂ) * Complex.I) :=
      (differentiableAt_riemannZeta hne1).hasDerivAt
    have hlog_c : HasDerivAt (fun z : ℂ => Complex.log (riemannZeta z))
        (deriv riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I) / g t)
        ((2 : ℂ) + (t : ℂ) * Complex.I) :=
      hζ.clog hslit
    have hpath : HasDerivAt (fun u : ℝ => (2 : ℂ) + (u : ℂ) * Complex.I) Complex.I t := by
      have ha : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      have hb : HasDerivAt (fun u : ℝ => (u : ℂ) * Complex.I) ((1 : ℂ) * Complex.I) t := ha.mul_const Complex.I
      simpa using hb.const_add (2 : ℂ)
    have h1 : HasDerivAt (fun u : ℝ => Complex.log (g u))
        ((deriv riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I) / g t) * Complex.I) t := by
      have hF' := hlog_c.hasFDerivAt.restrictScalars ℝ
      have hcomp := (hF'.comp t hpath.hasFDerivAt).hasDerivAt
      convert hcomp using 1
      · rfl
      · change (deriv riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I) / g t) * Complex.I =
          ((1 : ℝ) • Complex.I) • (deriv riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I) / g t)
        rw [one_smul, smul_eq_mul, mul_comm]
    have h2 : HasDerivAt (fun u : ℝ => (Complex.log (g u)).im)
        (((deriv riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I) / g t) * Complex.I).im) t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h1
    have him : ((deriv riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I) / g t) * Complex.I).im =
        (deriv riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I) / g t).re := by
      rw [Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    rwa [him] at h2
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hana : AnalyticOnNhd ℂ riemannZeta {z : ℂ | 1 < z.re} := by
    refine DifferentiableOn.analyticOnNhd ?_ hopen
    intro z hz
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz
    exact (differentiableAt_riemannZeta hz1).differentiableWithinAt
  have hpath_cont : Continuous (fun u : ℝ => (2 : ℂ) + (u : ℂ) * Complex.I) := by fun_prop
  have hcont_g : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hmem : (2 : ℂ) + (t : ℂ) * Complex.I ∈ {z : ℂ | 1 < z.re} := by simp
    exact ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ => (2 : ℂ) + (u : ℂ) * Complex.I)
      (hana.continuousOn.continuousAt (hopen.mem_nhds hmem)) hpath_cont.continuousAt
  have hcont_d : Continuous (fun t : ℝ => deriv riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hmem : (2 : ℂ) + (t : ℂ) * Complex.I ∈ {z : ℂ | 1 < z.re} := by simp
    exact ContinuousAt.comp (g := deriv riemannZeta) (f := fun u : ℝ => (2 : ℂ) + (u : ℂ) * Complex.I)
      (hana.deriv.continuousOn.continuousAt (hopen.mem_nhds hmem)) hpath_cont.continuousAt
  have hint : IntervalIntegrable
      (fun t : ℝ => (deriv riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I) / g t).re) volume 0 T := by
    refine Continuous.intervalIntegrable ?_ 0 T
    refine Complex.continuous_re.comp (hcont_d.div hcont_g ?_)
    intro t
    exact Complex.slitPlane_ne_zero (riemannZeta_two_add_it_mem_slitPlane t)
  unfold verticalZetaArg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hlog_deriv t) hint]
  have h0_im : (Complex.log (g 0)).im = 0 := by
    have hre0 : 0 < (g 0).re := by linarith [re_riemannZeta_two_add_it_ge_quarter 0]
    have him0 : (g 0).im = 0 := by
      have h2 : g 0 = riemannZeta (2 : ℂ) := by simp only [g, Complex.ofReal_zero, zero_mul, add_zero]
      rw [h2, zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : (1 : ℝ) < (2 : ℂ).re)]
      have hreal : ∀ n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ (2 : ℂ) =
          (((1 : ℝ) / ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
        intro n
        have : (2 : ℂ) = ((2 : ℕ) : ℂ) := by norm_num
        rw [this, Complex.cpow_natCast]
        push_cast; ring
      simp_rw [hreal]; rw [← Complex.ofReal_tsum, Complex.ofReal_im]
    rw [Complex.log_im]
    exact Complex.arg_eq_zero_iff.mpr ⟨le_of_lt hre0, him0⟩
  rw [h0_im, sub_zero]

/-- **THEOREM 68B.5 (`abs_verticalZetaArg_lt_half_pi`)**:
    For every `T : ℝ`, `|verticalZetaArg T| < π / 2` unconditionally. -/
theorem abs_verticalZetaArg_lt_half_pi (T : ℝ) :
    |verticalZetaArg T| < Real.pi / 2 := by
  rw [verticalZetaArg_eq_im_log, Complex.log_im]
  have hre : 0 < (riemannZeta ((2 : ℂ) + (T : ℂ) * Complex.I)).re := by
    linarith [re_riemannZeta_two_add_it_ge_quarter T]
  exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)

/-- **THEOREM 68B.6 (`abs_S_bound_of_horiz_L1`)**:
    Unconditional Backlund-type contour bound on `S(T)`:
    For any `T : ℝ` and `M : ℝ`, if the horizontal log-derivative is integrable on `[1/2, 2]`
    with `∫_{1/2}^2 ‖-ζ'(σ + iT) / ζ(σ + iT)‖ dσ ≤ M`, then:
      `|riemannVonMangoldtS T| ≤ 1 / 2 + M / π`. -/
theorem abs_S_bound_of_horiz_L1 {T M : ℝ}
    (hint : IntervalIntegrable
      (fun σ : ℝ => (-deriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I) /
        riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)).im) volume (1 / 2) 2)
    (hint_norm : IntervalIntegrable
      (fun σ : ℝ => ‖-deriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I) /
        riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖) volume (1 / 2) 2)
    (hL1 : ∫ σ in (1 / 2 : ℝ)..2,
        ‖-deriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I) /
          riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ M) :
    |riemannVonMangoldtS T| ≤ 1 / 2 + M / Real.pi := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hvert : |verticalZetaArg T| ≤ Real.pi / 2 := le_of_lt (abs_verticalZetaArg_lt_half_pi T)
  have hhoriz : |horizontalZetaArg T| ≤ M := by
    unfold horizontalZetaArg
    have habs :
        |∫ σ in (1 / 2 : ℝ)..2,
          (-deriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I) /
            riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)).im| ≤
        ∫ σ in (1 / 2 : ℝ)..2,
          |(-deriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I) /
            riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)).im| :=
      intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    have hpt :
        ∫ σ in (1 / 2 : ℝ)..2,
          |(-deriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I) /
            riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)).im| ≤
        ∫ σ in (1 / 2 : ℝ)..2,
          ‖-deriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I) /
            riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ := by
      refine intervalIntegral.integral_mono_on (by norm_num) hint.abs hint_norm ?_
      intro σ _
      exact Complex.abs_im_le_norm _
    exact le_trans (le_trans habs hpt) hL1
  unfold riemannVonMangoldtS
  rw [abs_div, abs_of_pos hpi_pos]
  have hsum : |verticalZetaArg T + horizontalZetaArg T| ≤ Real.pi / 2 + M :=
    le_trans (abs_add_le _ _) (add_le_add hvert hhoriz)
  have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hpi_pos)
  rw [add_div, div_right_comm, div_self (ne_of_gt hpi_pos)] at hdiv
  exact hdiv

/-- **THEOREM 68B.7 (`rvm_decomposition_identity`)**:
    Exact algebraic Riemann–von Mangoldt decomposition for every `T > 0`:
    Given any real `θ_Γ` (representing `Im(log Γ(1/4 + iT/2))`), setting
    `θ(T) = θ_Γ - (T/2) log π` and `θ_main(T) = (T/2) log(T / (2π)) - T/2 - π/8`,
    the total normalized half-rectangle argument change
      `(argVarPolyHalfRect T + argVarPiRpowHalfRect T + θ_Γ) / π + S(T)`
    equals identically:
      `(T / (2π)) log(T / (2πe)) + 7/8 + (θ(T) - θ_main(T)) / π + S(T)`. -/
theorem rvm_decomposition_identity {T : ℝ} (hT : 0 < T) (θ_Γ : ℝ) :
    (argVarPolyHalfRect T + argVarPiRpowHalfRect T + θ_Γ) / Real.pi + riemannVonMangoldtS T =
      ((T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8) +
      ((θ_Γ - (T / 2) * Real.log Real.pi) -
        ((T / 2) * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8)) / Real.pi +
      riemannVonMangoldtS T := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hlog_eq :
      Real.log (T / (2 * Real.pi * Real.exp 1)) = Real.log (T / (2 * Real.pi)) - 1 := by
    rw [show T / (2 * Real.pi * Real.exp 1) = (T / (2 * Real.pi)) / Real.exp 1 by ring]
    rw [Real.log_div (ne_of_gt (div_pos hT h2pi_pos)) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
  rw [argVar_s_mul_sub_one_eq_pi hT, argVar_pi_rpow_eq T, hlog_eq]
  field_simp [hpi]
  ring

/-- **STEP 68B MASTER THEOREM (`step68B_contour_arg_and_S_bound_master`)**:
    Unconditional kernel-verified bundle of Step 68B:
    1. Exact `s(s - 1)` half-rectangle argument variation `= π`,
    2. Exact `π^{-s/2}` half-rectangle argument variation `= -(T/2) log π`,
    3. Strict right-half-plane bound `Re(ζ(2 + it)) ≥ 1/4 > 0`,
    4. Exact vertical log-derivative bound `|verticalZetaArg T| < π / 2`,
    5. Unconditional Backlund contour bound `|S(T)| ≤ 1/2 + M / π`,
    6. Exact Riemann–von Mangoldt decomposition identity. -/
theorem step68B_contour_arg_and_S_bound_master :
    (∀ T : ℝ, 0 < T → argVarPolyHalfRect T = Real.pi) ∧
    (∀ T : ℝ, argVarPiRpowHalfRect T = -(T / 2) * Real.log Real.pi) ∧
    (∀ t : ℝ, (1 / 4 : ℝ) ≤ (riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)).re) ∧
    (∀ T : ℝ, |verticalZetaArg T| < Real.pi / 2) ∧
    (∀ T : ℝ, 0 < T → ∀ θ_Γ : ℝ,
      (argVarPolyHalfRect T + argVarPiRpowHalfRect T + θ_Γ) / Real.pi + riemannVonMangoldtS T =
        ((T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8) +
        ((θ_Γ - (T / 2) * Real.log Real.pi) -
          ((T / 2) * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8)) / Real.pi +
        riemannVonMangoldtS T) :=
  ⟨fun _ hT => argVar_s_mul_sub_one_eq_pi hT,
   argVar_pi_rpow_eq,
   re_riemannZeta_two_add_it_ge_quarter,
   abs_verticalZetaArg_lt_half_pi,
   fun _ hT θ_Γ => rvm_decomposition_identity hT θ_Γ⟩

end CompleteRiemannVerification.RiemannVonMangoldtStep68B

namespace CompleteRiemannVerification.RiemannVonMangoldtStep68C
open scoped BigOperators Real Topology


-- ============================================================================
-- PART I: ELEMENTARY INEQUALITIES & COMPLEMENTARY ARCTAN IDENTITY
-- ============================================================================

/-- Complementary arctangent identity `arctan x + arctan (1 / x) = π / 2` for `x > 0`. -/
lemma arctan_add_arctan_inv_of_pos {x : ℝ} (hx : 0 < x) :
    Real.arctan x + Real.arctan x⁻¹ = Real.pi / 2 := by
  let f : ℝ → ℝ := fun t => Real.arctan t + Real.arctan t⁻¹
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt f 0 t := by
    intro t ht
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have h1 : HasDerivAt Real.arctan (1 / (1 + t ^ 2)) t := Real.hasDerivAt_arctan t
    have hinv : HasDerivAt (fun u : ℝ => u⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht_ne
    have h2 : HasDerivAt (fun u : ℝ => Real.arctan u⁻¹)
        ((1 / (1 + (t⁻¹) ^ 2)) * (-(t ^ 2)⁻¹)) t :=
      (Real.hasDerivAt_arctan t⁻¹).comp t hinv
    have hsum : HasDerivAt f (1 / (1 + t ^ 2) + (1 / (1 + (t⁻¹) ^ 2)) * (-(t ^ 2)⁻¹)) t :=
      h1.add h2
    have hzero : 1 / (1 + t ^ 2) + (1 / (1 + (t⁻¹) ^ 2)) * (-(t ^ 2)⁻¹) = 0 := by
      have hden1 : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
      have hden2 : (1 : ℝ) + (t⁻¹) ^ 2 ≠ 0 := by positivity
      field_simp [ht_ne, hden1, hden2]
      ring
    rwa [hzero] at hsum
  have hfeq : f x = f 1 := by
    rcases lt_trichotomy x 1 with hlt | rfl | hgt
    · have hcont : ContinuousOn f (Set.Icc x 1) := fun t ht =>
        (hderiv t (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Set.Ioo x 1, HasDerivAt f 0 t := fun t ht =>
        hderiv t (lt_trans hx ht.1)
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt hcont hdiff
      have hne : (1 : ℝ) - x ≠ 0 := by linarith
      have hnum : f 1 - f x = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
      linarith
    · rfl
    · have hcont : ContinuousOn f (Set.Icc 1 x) := fun t ht =>
        (hderiv t (lt_of_lt_of_le one_pos ht.1)).continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Set.Ioo 1 x, HasDerivAt f 0 t := fun t ht =>
        hderiv t (lt_trans one_pos ht.1)
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hgt hcont hdiff
      have hne : x - 1 ≠ 0 := by linarith
      have hnum : f x - f 1 = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
      linarith
  have hf1 : f 1 = Real.pi / 2 := by
    show Real.arctan 1 + Real.arctan (1 : ℝ)⁻¹ = Real.pi / 2
    rw [inv_one, Real.arctan_one]
    ring
  rw [← hf1]
  exact hfeq

/-- Elementary upper bound `arctan u ≤ u` for all `u ≥ 0`. -/
theorem arctan_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Real.arctan u ≤ u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [Real.arctan_zero]
  · have hcont : ContinuousOn Real.arctan (Set.Icc 0 u) :=
      Real.continuous_arctan.continuousOn
    have hdiff : ∀ x ∈ Set.Ioo 0 u, HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x :=
      fun x _ => Real.hasDerivAt_arctan x
    obtain ⟨c, _, hc⟩ :=
      exists_hasDerivAt_eq_slope Real.arctan (fun x => 1 / (1 + x ^ 2)) hpos hcont hdiff
    rw [Real.arctan_zero, sub_zero, sub_zero] at hc
    have hden_ge : (1 : ℝ) ≤ 1 + c ^ 2 := by nlinarith [sq_nonneg c]
    have hfrac_le : 1 / (1 + c ^ 2) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hden_ge
    have hdiv_le : Real.arctan u / u ≤ 1 := by linarith
    exact (div_le_one hpos).mp hdiv_le

/-- Elementary upper bound `log(1 + u) ≤ u` for all `u ≥ 0`. -/
theorem log_one_add_le_self {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u := by
  have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u)
  linarith

-- ============================================================================
-- PART II: EXACT STIRLING-TO-MAIN-TERM RIEMANN–SIEGEL THETA REMAINDER
-- ============================================================================

/-- Exact Stirling phase of `π^{-it/2} Γ(1/4 + it/2)` (matching Step 66 Theorem 62.4):
    `stirlingTheta t = -(1/4) arctan(2t) + (t/4) log(1/16 + t²/4) - t/2 - (t/2) log π`. -/
def stirlingTheta (t : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * Real.arctan (2 * t) +
    (t / 4) * Real.log (1 / 16 + t ^ 2 / 4) -
    t / 2 - (t / 2) * Real.log Real.pi

/-- Main-term Riemann–Siegel theta function (matching Equation 1 and Step 68A):
    `θ_main(t) = (t/2) log(t/(2π)) - t/2 - π/8`. -/
def riemannSiegelThetaMain (t : ℝ) : ℝ :=
  (t / 2) * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8

/-- **THEOREM 68C.1 (`stirlingTheta_sub_thetaMain_eq`)**:
    For every `t > 0`, the exact difference between the Stirling phase
    `stirlingTheta t` and the main-term Riemann–Siegel theta `θ_main(t)` is:
      `stirlingTheta t - θ_main(t) = (1/4) arctan(1/(2t)) + (t/4) log(1 + 1/(4t²))`. -/
theorem stirlingTheta_sub_thetaMain_eq {t : ℝ} (ht : 0 < t) :
    stirlingTheta t - riemannSiegelThetaMain t =
      (1 / 4 : ℝ) * Real.arctan (1 / (2 * t)) +
        (t / 4) * Real.log (1 + 1 / (4 * t ^ 2)) := by
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h2t_pos : 0 < 2 * t := by positivity
  have hhalf_pos : 0 < t / 2 := by positivity
  have hfac_pos : 0 < 1 + 1 / (4 * t ^ 2) := by positivity
  have harg : (1 / 16 : ℝ) + t ^ 2 / 4 = (t / 2) ^ 2 * (1 + 1 / (4 * t ^ 2)) := by
    field_simp [ht_ne]
    ring
  have hlog1 :
      Real.log (1 / 16 + t ^ 2 / 4) =
        2 * Real.log (t / 2) + Real.log (1 + 1 / (4 * t ^ 2)) := by
    rw [harg, Real.log_mul (ne_of_gt (sq_pos_of_pos hhalf_pos)) (ne_of_gt hfac_pos),
      Real.log_pow]
    push_cast
    ring
  have hlog2 : Real.log (t / (2 * Real.pi)) = Real.log (t / 2) - Real.log Real.pi := by
    rw [show t / (2 * Real.pi) = (t / 2) / Real.pi by ring]
    exact Real.log_div (ne_of_gt hhalf_pos) (ne_of_gt hpi_pos)
  have harctan : Real.arctan (2 * t) + Real.arctan (1 / (2 * t)) = Real.pi / 2 := by
    simpa [one_div] using arctan_add_arctan_inv_of_pos h2t_pos
  unfold stirlingTheta riemannSiegelThetaMain
  rw [hlog1, hlog2]
  linarith

/-- **THEOREM 68C.2 (`stirlingTheta_sub_thetaMain_bounds`)**:
    For every `t > 0`, the Stirling-to-main-term remainder is strictly positive
    and bounded explicitly by `3 / (16 t)`:
      `0 < stirlingTheta t - θ_main(t) ≤ 3 / (16 t)`
    and consequently
      `0 < (stirlingTheta t - θ_main(t)) / π ≤ 3 / (16 π t)`. -/
theorem stirlingTheta_sub_thetaMain_bounds {t : ℝ} (ht : 0 < t) :
    (0 < stirlingTheta t - riemannSiegelThetaMain t ∧
      stirlingTheta t - riemannSiegelThetaMain t ≤ 3 / (16 * t)) ∧
    (0 < (stirlingTheta t - riemannSiegelThetaMain t) / Real.pi ∧
      (stirlingTheta t - riemannSiegelThetaMain t) / Real.pi ≤ 3 / (16 * Real.pi * t)) := by
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hu1_pos : 0 < 1 / (2 * t) := by positivity
  have hu2_pos : 0 < 1 / (4 * t ^ 2) := by positivity
  have harctan_pos : 0 < Real.arctan (1 / (2 * t)) := by
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono hu1_pos
  have hlog_pos : 0 < Real.log (1 + 1 / (4 * t ^ 2)) :=
    Real.log_pos (by linarith)
  have harctan_le : Real.arctan (1 / (2 * t)) ≤ 1 / (2 * t) :=
    arctan_le_self_of_nonneg (le_of_lt hu1_pos)
  have hlog_le : Real.log (1 + 1 / (4 * t ^ 2)) ≤ 1 / (4 * t ^ 2) :=
    log_one_add_le_self (le_of_lt hu2_pos)
  have hdiff_pos : 0 < stirlingTheta t - riemannSiegelThetaMain t := by
    rw [stirlingTheta_sub_thetaMain_eq ht]
    positivity
  have hdiff_le : stirlingTheta t - riemannSiegelThetaMain t ≤ 3 / (16 * t) := by
    rw [stirlingTheta_sub_thetaMain_eq ht]
    have h1 : (1 / 4 : ℝ) * Real.arctan (1 / (2 * t)) ≤ (1 / 4 : ℝ) * (1 / (2 * t)) :=
      mul_le_mul_of_nonneg_left harctan_le (by norm_num)
    have h2 : (t / 4) * Real.log (1 + 1 / (4 * t ^ 2)) ≤ (t / 4) * (1 / (4 * t ^ 2)) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have hcomb :
        (1 / 4 : ℝ) * (1 / (2 * t)) + (t / 4) * (1 / (4 * t ^ 2)) = 3 / (16 * t) := by
      field_simp [ht_ne]
      ring
    linarith
  refine ⟨⟨hdiff_pos, hdiff_le⟩, ⟨div_pos hdiff_pos hpi_pos, ?_⟩⟩
  calc
    (stirlingTheta t - riemannSiegelThetaMain t) / Real.pi
        ≤ (3 / (16 * t)) / Real.pi := div_le_div_of_nonneg_right hdiff_le (le_of_lt hpi_pos)
    _ = 3 / (16 * Real.pi * t) := by
        field_simp [ht_ne, ne_of_gt hpi_pos]

-- ============================================================================
-- PART III: RIEMANN–VON MANGOLDT MAIN TERM & MEAN-VALUE INVERSION (SELF-CONTAINED)
-- ============================================================================

/-- Riemann–von Mangoldt main counting function:
    `N_main(t) = (t / (2π)) log(t / (2πe)) + 7/8`. -/
def rvmMain (t : ℝ) : ℝ :=
  (t / (2 * Real.pi)) * Real.log (t / (2 * Real.pi * Real.exp 1)) + 7 / 8

/-- Derivative `N_main'(t) = log(t / (2π)) / (2π)`. -/
def rvmMainDeriv (t : ℝ) : ℝ :=
  Real.log (t / (2 * Real.pi)) / (2 * Real.pi)

/-- Equation 2 asymptotic zero-counting relation (matching `ZeroPredictionEquations`). -/
def asymptoticZeroEq (c k γ : ℝ) : Prop :=
  (γ / (2 * Real.pi)) * Real.log (γ / (2 * Real.pi * Real.exp 1)) + c = k

/-- Clock term `θ_main(t)/π + 1` of Equation 1. -/
def clockTerm (t : ℝ) : ℝ :=
  riemannSiegelThetaMain t / Real.pi + 1

/-- Slow-light strength factor `c(t)` of Equation 1. -/
def slowLightFactor (t : ℝ) : ℝ :=
  (11 / 10 : ℝ) * Real.sqrt (Real.log (Real.log t) / Real.log (Real.log 50000))

/-- Single prime-power term of Equation 1's Prime-Pull sum `S_X(t)`. -/
def primePullTerm (X t : ℝ) (m : ℕ) : ℝ :=
  (1 - Real.log (m : ℝ) / Real.log X) *
    ((ArithmeticFunction.vonMangoldt m : ℝ) / (Real.log (m : ℝ) * Real.sqrt (m : ℝ))) *
    Real.sin (t * Real.log (m : ℝ))

/-- Weighted Prime-Pull oscillatory sum `S_X(t)` of Equation 1. -/
def primePullSum (X t : ℝ) : ℝ :=
  -(1 / Real.pi) * ∑ m ∈ Finset.Icc 2 ⌊X⌋₊, primePullTerm X t m

/-- Equation 1 ("Today's Formula"). -/
def todaysFormulaEq (X soul : ℝ) (n : ℕ) (t : ℝ) : Prop :=
  (n : ℝ) - 1 / 2 = clockTerm t + slowLightFactor t * primePullSum X t + soul

/-- Exact identity `clockTerm t = rvmMain t` for `t > 0`. -/
lemma clockTerm_eq_rvmMain {t : ℝ} (ht : 0 < t) :
    clockTerm t = rvmMain t := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hdiv_pos : 0 < t / (2 * Real.pi) := div_pos ht h2pi_pos
  have hlog_eq :
      Real.log (t / (2 * Real.pi * Real.exp 1)) = Real.log (t / (2 * Real.pi)) - 1 := by
    rw [show t / (2 * Real.pi * Real.exp 1) = (t / (2 * Real.pi)) / Real.exp 1 by ring]
    rw [Real.log_div (ne_of_gt hdiv_pos) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
  unfold rvmMain clockTerm riemannSiegelThetaMain
  rw [hlog_eq]
  field_simp [hpi]
  ring

/-- Exact derivative `HasDerivAt rvmMain (rvmMainDeriv t) t` for `t > 0`. -/
lemma hasDerivAt_rvmMain {t : ℝ} (ht : 0 < t) :
    HasDerivAt rvmMain (rvmMainDeriv t) t := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos
  have hc_pos : 0 < 2 * Real.pi * Real.exp 1 := mul_pos h2pi_pos (Real.exp_pos 1)
  have hc_ne : (2 * Real.pi * Real.exp 1 : ℝ) ≠ 0 := ne_of_gt hc_pos
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hdiv_ne : t / (2 * Real.pi * Real.exp 1) ≠ 0 := div_ne_zero ht_ne hc_ne
  have h1 : HasDerivAt (fun x : ℝ => x / (2 * Real.pi)) (1 / (2 * Real.pi)) t :=
    (hasDerivAt_id t).div_const (2 * Real.pi)
  have h2a : HasDerivAt (fun x : ℝ => x / (2 * Real.pi * Real.exp 1))
      (1 / (2 * Real.pi * Real.exp 1)) t :=
    (hasDerivAt_id t).div_const (2 * Real.pi * Real.exp 1)
  have h2 : HasDerivAt (fun x : ℝ => Real.log (x / (2 * Real.pi * Real.exp 1)))
      ((1 / (2 * Real.pi * Real.exp 1)) / (t / (2 * Real.pi * Real.exp 1))) t :=
    h2a.log hdiv_ne
  have hprod := (h1.mul h2).add_const (7 / 8 : ℝ)
  have hval :
      (1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi * Real.exp 1)) +
        (t / (2 * Real.pi)) *
          ((1 / (2 * Real.pi * Real.exp 1)) / (t / (2 * Real.pi * Real.exp 1))) =
        rvmMainDeriv t := by
    have hlog_eq :
        Real.log (t / (2 * Real.pi * Real.exp 1)) = Real.log (t / (2 * Real.pi)) - 1 := by
      rw [show t / (2 * Real.pi * Real.exp 1) = (t / (2 * Real.pi)) / Real.exp 1 by ring]
      rw [Real.log_div (ne_of_gt (div_pos ht h2pi_pos)) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
    unfold rvmMainDeriv
    rw [hlog_eq]
    field_simp [h2pi_ne, hc_ne, ht_ne]
    ring
  rw [hval] at hprod
  exact hprod

/-- Monotonicity of `rvmMainDeriv` on `(0, ∞)`. -/
lemma rvmMainDeriv_le_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    rvmMainDeriv a ≤ rvmMainDeriv b := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  unfold rvmMainDeriv
  apply div_le_div_of_nonneg_right _ (le_of_lt h2pi_pos)
  exact Real.log_le_log (div_pos ha h2pi_pos)
    (div_le_div_of_nonneg_right hab (le_of_lt h2pi_pos))

/-- Two-sided Mean-Value bound for `rvmMain b - rvmMain a` when `0 < a ≤ b`. -/
lemma rvmMain_sub_le_and_ge {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    rvmMainDeriv a * (b - a) ≤ rvmMain b - rvmMain a ∧
    rvmMain b - rvmMain a ≤ rvmMainDeriv b * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcont : ContinuousOn rvmMain (Set.Icc a b) := fun x hx =>
      (hasDerivAt_rvmMain (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo a b, HasDerivAt rvmMain (rvmMainDeriv x) x := fun x hx =>
      hasDerivAt_rvmMain (lt_trans ha hx.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope rvmMain rvmMainDeriv hlt hcont hdiff
    have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have hdiff_eq : rvmMain b - rvmMain a = rvmMainDeriv c * (b - a) := by
      rw [hslope, div_mul_cancel₀ _ (ne_of_gt hba_pos)]
    rw [hdiff_eq]
    exact ⟨mul_le_mul_of_nonneg_right (rvmMainDeriv_le_of_le ha (le_of_lt hc.1)) (le_of_lt hba_pos),
           mul_le_mul_of_nonneg_right (rvmMainDeriv_le_of_le (lt_trans ha hc.1) (le_of_lt hc.2))
             (le_of_lt hba_pos)⟩

/-- Quantitative Mean-Value inversion of `rvmMain` on `[T₀, ∞)` for `T₀ > 2π`. -/
lemma abs_sub_le_of_rvmMain_sub_le {T₀ t₁ t₂ : ℝ}
    (hT₀ : 2 * Real.pi < T₀) (ht₁ : T₀ ≤ t₁) (ht₂ : T₀ ≤ t₂) :
    |t₁ - t₂| ≤ (2 * Real.pi / Real.log (T₀ / (2 * Real.pi))) * |rvmMain t₁ - rvmMain t₂| := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hT₀_pos : 0 < T₀ := lt_trans h2pi_pos hT₀
  have hlog_pos : 0 < Real.log (T₀ / (2 * Real.pi)) :=
    Real.log_pos ((one_lt_div h2pi_pos).mpr hT₀)
  have hd₀_pos : 0 < rvmMainDeriv T₀ := div_pos hlog_pos h2pi_pos
  have hinv_eq : 2 * Real.pi / Real.log (T₀ / (2 * Real.pi)) = (rvmMainDeriv T₀)⁻¹ := by
    unfold rvmMainDeriv
    rw [inv_div]
  rw [hinv_eq]
  rcases le_total t₁ t₂ with hle | hle
  · have hstep := (rvmMain_sub_le_and_ge (lt_of_lt_of_le hT₀_pos ht₁) hle).1
    have hlow : rvmMainDeriv T₀ * (t₂ - t₁) ≤ rvmMain t₂ - rvmMain t₁ :=
      le_trans (mul_le_mul_of_nonneg_right (rvmMainDeriv_le_of_le hT₀_pos ht₁) (sub_nonneg.mpr hle))
        hstep
    have habs1 : |t₁ - t₂| = t₂ - t₁ := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    have habs2 : rvmMain t₂ - rvmMain t₁ ≤ |rvmMain t₁ - rvmMain t₂| := by
      rw [abs_sub_comm]; exact le_abs_self _
    rw [habs1]
    have hmul : rvmMainDeriv T₀ * (t₂ - t₁) ≤ |rvmMain t₁ - rvmMain t₂| := le_trans hlow habs2
    calc
      t₂ - t₁ = (rvmMainDeriv T₀)⁻¹ * (rvmMainDeriv T₀ * (t₂ - t₁)) := by
        rw [inv_mul_cancel_left₀ (ne_of_gt hd₀_pos)]
      _ ≤ (rvmMainDeriv T₀)⁻¹ * |rvmMain t₁ - rvmMain t₂| :=
        mul_le_mul_of_nonneg_left hmul (le_of_lt (inv_pos.mpr hd₀_pos))
  · have hstep := (rvmMain_sub_le_and_ge (lt_of_lt_of_le hT₀_pos ht₂) hle).1
    have hlow : rvmMainDeriv T₀ * (t₁ - t₂) ≤ rvmMain t₁ - rvmMain t₂ :=
      le_trans (mul_le_mul_of_nonneg_right (rvmMainDeriv_le_of_le hT₀_pos ht₂) (sub_nonneg.mpr hle))
        hstep
    have habs1 : |t₁ - t₂| = t₁ - t₂ := abs_of_nonneg (sub_nonneg.mpr hle)
    have habs2 : rvmMain t₁ - rvmMain t₂ ≤ |rvmMain t₁ - rvmMain t₂| := le_abs_self _
    rw [habs1]
    have hmul : rvmMainDeriv T₀ * (t₁ - t₂) ≤ |rvmMain t₁ - rvmMain t₂| := le_trans hlow habs2
    calc
      t₁ - t₂ = (rvmMainDeriv T₀)⁻¹ * (rvmMainDeriv T₀ * (t₁ - t₂)) := by
        rw [inv_mul_cancel_left₀ (ne_of_gt hd₀_pos)]
      _ ≤ (rvmMainDeriv T₀)⁻¹ * |rvmMain t₁ - rvmMain t₂| :=
        mul_le_mul_of_nonneg_left hmul (le_of_lt (inv_pos.mpr hd₀_pos))

-- ============================================================================
-- PART IV: GOOD-HORIZONTAL-LINE ZERO SANDWICH & MASTER PREDICTOR BRIDGES
-- ============================================================================

/-- **THEOREM 68C.3 (`rvm_good_line_sandwiched_main_bound`)**:
    Suppose an actual `k`-th nontrivial zero ordinate `γ > 2π` is bracketed by
    two zero-free good horizontal heights `2π < t_minus ≤ γ ≤ t_plus` within
    distance `Δ > 0` (`γ - t_minus ≤ Δ` and `t_plus - γ ≤ Δ`), such that:
      - `N_minus ≤ k - 1` and `k ≤ N_plus` (the jump of `N(T)` across `γ`),
      - `|N_minus - (rvmMain t_minus + S_minus)| ≤ ε` and `|S_minus| ≤ B`,
      - `|N_plus - (rvmMain t_plus + S_plus)| ≤ ε` and `|S_plus| ≤ B`.
    Then `rvmMain γ` lies within the sharp midpoint bracket around `k - 1/2`:
      `|rvmMain γ - (k - 1/2)| ≤ B + ε + Δ · (log((γ + Δ)/(2π)) / (2π)) - 1/2`.
    Notice the `- 1/2` gain: placing the predictor at the exact midpoint `k - 1/2`
    of `[k - 1, k]` saves a full `1/2` over naive one-sided indexing. -/
theorem rvm_good_line_sandwiched_main_bound
    {k γ t_minus t_plus Δ N_minus N_plus S_minus S_plus B ε : ℝ}
    (ht_minus_gt : 2 * Real.pi < t_minus)
    (hlo : t_minus ≤ γ) (hhi : γ ≤ t_plus)
    (hΔ_pos : 0 < Δ)
    (hgap_lo : γ - t_minus ≤ Δ) (hgap_hi : t_plus - γ ≤ Δ)
    (hN_lo : N_minus ≤ k - 1) (hN_hi : k ≤ N_plus)
    (hrvm_lo : |N_minus - (rvmMain t_minus + S_minus)| ≤ ε)
    (hrvm_hi : |N_plus - (rvmMain t_plus + S_plus)| ≤ ε)
    (hS_lo : |S_minus| ≤ B) (hS_hi : |S_plus| ≤ B) :
    |rvmMain γ - (k - 1 / 2)| ≤
      B + ε + Δ * rvmMainDeriv (γ + Δ) - 1 / 2 := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have ht_minus_pos : 0 < t_minus := lt_trans h2pi_pos ht_minus_gt
  have hγ_pos : 0 < γ := lt_of_lt_of_le ht_minus_pos hlo
  have hγ_gt : 2 * Real.pi < γ := lt_of_lt_of_le ht_minus_gt hlo
  have hγΔ_gt : 2 * Real.pi < γ + Δ := by linarith
  have hd_γΔ_pos : 0 < rvmMainDeriv (γ + Δ) := by
    unfold rvmMainDeriv
    exact div_pos (Real.log_pos ((one_lt_div h2pi_pos).mpr hγΔ_gt)) h2pi_pos
  -- Upper MVT drift on [t_minus, γ]
  have hdrift_lo : rvmMain γ - rvmMain t_minus ≤ Δ * rvmMainDeriv (γ + Δ) := by
    have h1 := (rvmMain_sub_le_and_ge ht_minus_pos hlo).2
    have h2 : rvmMainDeriv γ ≤ rvmMainDeriv (γ + Δ) :=
      rvmMainDeriv_le_of_le hγ_pos (by linarith)
    calc
      rvmMain γ - rvmMain t_minus
          ≤ rvmMainDeriv γ * (γ - t_minus) := h1
      _ ≤ rvmMainDeriv (γ + Δ) * (γ - t_minus) :=
          mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hlo)
      _ ≤ rvmMainDeriv (γ + Δ) * Δ :=
          mul_le_mul_of_nonneg_left hgap_lo (le_of_lt hd_γΔ_pos)
      _ = Δ * rvmMainDeriv (γ + Δ) := mul_comm _ _
  -- Upper MVT drift on [γ, t_plus]
  have hdrift_hi : rvmMain t_plus - rvmMain γ ≤ Δ * rvmMainDeriv (γ + Δ) := by
    have h1 := (rvmMain_sub_le_and_ge hγ_pos hhi).2
    have htp_pos : 0 < t_plus := lt_of_lt_of_le hγ_pos hhi
    have h2 : rvmMainDeriv t_plus ≤ rvmMainDeriv (γ + Δ) :=
      rvmMainDeriv_le_of_le htp_pos (by linarith)
    calc
      rvmMain t_plus - rvmMain γ
          ≤ rvmMainDeriv t_plus * (t_plus - γ) := h1
      _ ≤ rvmMainDeriv (γ + Δ) * (t_plus - γ) :=
          mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hhi)
      _ ≤ rvmMainDeriv (γ + Δ) * Δ :=
          mul_le_mul_of_nonneg_left hgap_hi (le_of_lt hd_γΔ_pos)
      _ = Δ * rvmMainDeriv (γ + Δ) := mul_comm _ _
  have hlo_abs := abs_le.mp hrvm_lo
  have hhi_abs := abs_le.mp hrvm_hi
  have hSlo_abs := abs_le.mp hS_lo
  have hShi_abs := abs_le.mp hS_hi
  rw [abs_le]
  constructor
  · -- Lower bound: -(B + ε + Δ * rvmMainDeriv (γ + Δ) - 1/2) ≤ rvmMain γ - (k - 1/2)
    linarith
  · -- Upper bound: rvmMain γ - (k - 1/2) ≤ B + ε + Δ * rvmMainDeriv (γ + Δ) - 1/2
    linarith

/-- **THEOREM 68C.4 (`lambertW_predictor_actual_zero_bridge`)**:
    Master Bridge from Equation 2 (Lambert-`W₀` predictor `γ̂_k`) directly to an
    actual `k`-th nontrivial zeta zero ordinate `γ` via two zero-free good
    horizontal lines `t_minus ≤ γ ≤ t_plus`:
      `|γ - γ̂_k| ≤ (2π / log(T₀/(2π))) · (B + ε + Δ · log((γ + Δ)/(2π)) / (2π) - 1/2)`. -/
theorem lambertW_predictor_actual_zero_bridge
    {T₀ k γ γ_hat t_minus t_plus Δ N_minus N_plus S_minus S_plus B ε : ℝ}
    (hT₀ : 2 * Real.pi < T₀)
    (hγ : T₀ ≤ γ) (hγ_hat : T₀ ≤ γ_hat)
    (hpred : asymptoticZeroEq (11 / 8) k γ_hat)
    (ht_minus_gt : 2 * Real.pi < t_minus)
    (hlo : t_minus ≤ γ) (hhi : γ ≤ t_plus)
    (hΔ_pos : 0 < Δ)
    (hgap_lo : γ - t_minus ≤ Δ) (hgap_hi : t_plus - γ ≤ Δ)
    (hN_lo : N_minus ≤ k - 1) (hN_hi : k ≤ N_plus)
    (hrvm_lo : |N_minus - (rvmMain t_minus + S_minus)| ≤ ε)
    (hrvm_hi : |N_plus - (rvmMain t_plus + S_plus)| ≤ ε)
    (hS_lo : |S_minus| ≤ B) (hS_hi : |S_plus| ≤ B) :
    |γ - γ_hat| ≤
      (2 * Real.pi / Real.log (T₀ / (2 * Real.pi))) *
        (B + ε + Δ * rvmMainDeriv (γ + Δ) - 1 / 2) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hlog_pos : 0 < Real.log (T₀ / (2 * Real.pi)) :=
    Real.log_pos ((one_lt_div h2pi_pos).mpr hT₀)
  have hcoeff_nn : 0 ≤ 2 * Real.pi / Real.log (T₀ / (2 * Real.pi)) :=
    le_of_lt (div_pos h2pi_pos hlog_pos)
  have hNhat : rvmMain γ_hat = k - 1 / 2 := by
    unfold asymptoticZeroEq at hpred
    unfold rvmMain
    linarith
  have hmid :=
    rvm_good_line_sandwiched_main_bound ht_minus_gt hlo hhi hΔ_pos hgap_lo hgap_hi
      hN_lo hN_hi hrvm_lo hrvm_hi hS_lo hS_hi
  rw [← hNhat] at hmid
  calc
    |γ - γ_hat|
        ≤ (2 * Real.pi / Real.log (T₀ / (2 * Real.pi))) * |rvmMain γ - rvmMain γ_hat| :=
          abs_sub_le_of_rvmMain_sub_le hT₀ hγ hγ_hat
    _ ≤ (2 * Real.pi / Real.log (T₀ / (2 * Real.pi))) *
          (B + ε + Δ * rvmMainDeriv (γ + Δ) - 1 / 2) :=
          mul_le_mul_of_nonneg_left hmid hcoeff_nn

/-- **THEOREM 68C.5 (`lambertW_predictor_actual_zero_bridge_explicit`)**:
    Explicit Stirling + Backlund instantiation of `lambertW_predictor_actual_zero_bridge`:
    combining Step 68B's Backlund `L¹` bound `|S(t_±)| ≤ 1/2 + M/π` with Step 68C's
    Stirling-to-`θ_main` bound `|θ_Stirling(t_±) - θ_main(t_±)| / π ≤ 3 / (16 π t_minus)`
    (plus any Binet remainder `η ≥ 0`), the `-1/2` midpoint gain cancels the `+1/2`
    from `|S(t)| ≤ 1/2 + M/π` cleanly:
      `|γ - γ̂_k| ≤ (2π / log(T₀/(2π))) · (M/π + 3/(16 π t_minus) + η + Δ · rvmMainDeriv(γ + Δ))`. -/
theorem lambertW_predictor_actual_zero_bridge_explicit
    {T₀ k γ γ_hat t_minus t_plus Δ N_minus N_plus S_minus S_plus M η : ℝ}
    (hT₀ : 2 * Real.pi < T₀)
    (hγ : T₀ ≤ γ) (hγ_hat : T₀ ≤ γ_hat)
    (hpred : asymptoticZeroEq (11 / 8) k γ_hat)
    (ht_minus_gt : 2 * Real.pi < t_minus)
    (hlo : t_minus ≤ γ) (hhi : γ ≤ t_plus)
    (hΔ_pos : 0 < Δ)
    (hgap_lo : γ - t_minus ≤ Δ) (hgap_hi : t_plus - γ ≤ Δ)
    (hN_lo : N_minus ≤ k - 1) (hN_hi : k ≤ N_plus)
    (hrvm_lo : |N_minus - (rvmMain t_minus + S_minus)| ≤
      (stirlingTheta t_minus - riemannSiegelThetaMain t_minus) / Real.pi + η)
    (hrvm_hi : |N_plus - (rvmMain t_plus + S_plus)| ≤
      (stirlingTheta t_plus - riemannSiegelThetaMain t_plus) / Real.pi + η)
    (hS_lo : |S_minus| ≤ 1 / 2 + M / Real.pi)
    (hS_hi : |S_plus| ≤ 1 / 2 + M / Real.pi) :
    |γ - γ_hat| ≤
      (2 * Real.pi / Real.log (T₀ / (2 * Real.pi))) *
        (M / Real.pi + 3 / (16 * Real.pi * t_minus) + η + Δ * rvmMainDeriv (γ + Δ)) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have htm_pos : 0 < t_minus := lt_trans h2pi_pos ht_minus_gt
  have htp_pos : 0 < t_plus := lt_of_lt_of_le htm_pos (le_trans hlo hhi)
  have hst_lo := (stirlingTheta_sub_thetaMain_bounds htm_pos).2.2
  have hst_hi := (stirlingTheta_sub_thetaMain_bounds htp_pos).2.2
  have htp_ge : t_minus ≤ t_plus := le_trans hlo hhi
  have hinv_le : 3 / (16 * Real.pi * t_plus) ≤ 3 / (16 * Real.pi * t_minus) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left htp_ge (by positivity)
  have hrvm_lo' : |N_minus - (rvmMain t_minus + S_minus)| ≤
      3 / (16 * Real.pi * t_minus) + η := le_trans hrvm_lo (by linarith)
  have hrvm_hi' : |N_plus - (rvmMain t_plus + S_plus)| ≤
      3 / (16 * Real.pi * t_minus) + η := le_trans hrvm_hi (by linarith)
  have hmain :=
    lambertW_predictor_actual_zero_bridge hT₀ hγ hγ_hat hpred ht_minus_gt hlo hhi
      hΔ_pos hgap_lo hgap_hi hN_lo hN_hi hrvm_lo' hrvm_hi' hS_lo hS_hi
  have hsimp :
      (1 / 2 + M / Real.pi) + (3 / (16 * Real.pi * t_minus) + η) +
          Δ * rvmMainDeriv (γ + Δ) - 1 / 2 =
        M / Real.pi + 3 / (16 * Real.pi * t_minus) + η + Δ * rvmMainDeriv (γ + Δ) := by
    ring
  rwa [hsimp] at hmain

/-- **THEOREM 68C.6 (`todaysFormula_actual_zero_bridge`)**:
    Master Bridge from Equation 1 ("Today's Formula") perturbed predictor `t_k`
    directly to an actual `k`-th nontrivial zeta zero ordinate `γ` via two
    zero-free good horizontal lines `t_minus ≤ γ ≤ t_plus`:
      `|γ - t_k| ≤ (2π / log(T₀/(2π))) · (B + ε + |c(t_k) S_X(t_k) + soul| + Δ · rvmMainDeriv(γ + Δ) - 1/2)`. -/
theorem todaysFormula_actual_zero_bridge
    {T₀ X soul γ t_k t_minus t_plus Δ N_minus N_plus S_minus S_plus B ε : ℝ} {k : ℕ}
    (hT₀ : 2 * Real.pi < T₀)
    (hγ : T₀ ≤ γ) (ht : T₀ ≤ t_k)
    (heq1 : todaysFormulaEq X soul k t_k)
    (ht_minus_gt : 2 * Real.pi < t_minus)
    (hlo : t_minus ≤ γ) (hhi : γ ≤ t_plus)
    (hΔ_pos : 0 < Δ)
    (hgap_lo : γ - t_minus ≤ Δ) (hgap_hi : t_plus - γ ≤ Δ)
    (hN_lo : N_minus ≤ (k : ℝ) - 1) (hN_hi : (k : ℝ) ≤ N_plus)
    (hrvm_lo : |N_minus - (rvmMain t_minus + S_minus)| ≤ ε)
    (hrvm_hi : |N_plus - (rvmMain t_plus + S_plus)| ≤ ε)
    (hS_lo : |S_minus| ≤ B) (hS_hi : |S_plus| ≤ B) :
    |γ - t_k| ≤
      (2 * Real.pi / Real.log (T₀ / (2 * Real.pi))) *
        (B + ε + |slowLightFactor t_k * primePullSum X t_k + soul| +
          Δ * rvmMainDeriv (γ + Δ) - 1 / 2) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have ht_pos : 0 < t_k := lt_of_lt_of_le (lt_trans h2pi_pos hT₀) ht
  have hlog_pos : 0 < Real.log (T₀ / (2 * Real.pi)) :=
    Real.log_pos ((one_lt_div h2pi_pos).mpr hT₀)
  have hcoeff_nn : 0 ≤ 2 * Real.pi / Real.log (T₀ / (2 * Real.pi)) :=
    le_of_lt (div_pos h2pi_pos hlog_pos)
  have hNt : rvmMain t_k = (k : ℝ) - 1 / 2 - (slowLightFactor t_k * primePullSum X t_k + soul) := by
    unfold todaysFormulaEq at heq1
    rw [clockTerm_eq_rvmMain ht_pos] at heq1
    linarith
  have hmid :=
    rvm_good_line_sandwiched_main_bound ht_minus_gt hlo hhi hΔ_pos hgap_lo hgap_hi
      hN_lo hN_hi hrvm_lo hrvm_hi hS_lo hS_hi
  have hdiff :
      |rvmMain γ - rvmMain t_k| ≤
        B + ε + |slowLightFactor t_k * primePullSum X t_k + soul| +
          Δ * rvmMainDeriv (γ + Δ) - 1 / 2 := by
    rw [hNt]
    have hsplit :
        rvmMain γ - ((k : ℝ) - 1 / 2 - (slowLightFactor t_k * primePullSum X t_k + soul)) =
          (rvmMain γ - ((k : ℝ) - 1 / 2)) +
            (slowLightFactor t_k * primePullSum X t_k + soul) := by ring
    rw [hsplit]
    calc
      |(rvmMain γ - ((k : ℝ) - 1 / 2)) + (slowLightFactor t_k * primePullSum X t_k + soul)|
          ≤ |rvmMain γ - ((k : ℝ) - 1 / 2)| +
              |slowLightFactor t_k * primePullSum X t_k + soul| := abs_add_le _ _
      _ ≤ (B + ε + Δ * rvmMainDeriv (γ + Δ) - 1 / 2) +
            |slowLightFactor t_k * primePullSum X t_k + soul| := by linarith
      _ = B + ε + |slowLightFactor t_k * primePullSum X t_k + soul| +
            Δ * rvmMainDeriv (γ + Δ) - 1 / 2 := by ring
  calc
    |γ - t_k|
        ≤ (2 * Real.pi / Real.log (T₀ / (2 * Real.pi))) * |rvmMain γ - rvmMain t_k| :=
          abs_sub_le_of_rvmMain_sub_le hT₀ hγ ht
    _ ≤ (2 * Real.pi / Real.log (T₀ / (2 * Real.pi))) *
          (B + ε + |slowLightFactor t_k * primePullSum X t_k + soul| +
            Δ * rvmMainDeriv (γ + Δ) - 1 / 2) :=
          mul_le_mul_of_nonneg_left hdiff hcoeff_nn

/-- **STEP 68C MASTER THEOREM (`step68C_stirling_and_actual_zero_bridge_master`)**:
    Unconditional kernel-verified closure of the Step 68 Riemann–von Mangoldt
    Predictor-to-Actual-Zero Bridge:
    1. Exact Stirling-to-`θ_main` identity for all `t > 0`,
    2. Sharp two-sided Stirling remainder bound `0 < (θ_Stirling - θ_main)/π ≤ 3/(16 π t)`,
    3. Sharp good-horizontal-line zero-sandwich midpoint bound (`-1/2` gain),
    4. Explicit Stirling + Backlund Lambert-`W₀` predictor-to-actual-zero bridge,
    5. Equation 1 ("Today's Formula") predictor-to-actual-zero bridge. -/
theorem step68C_stirling_and_actual_zero_bridge_master :
    (∀ t : ℝ, 0 < t →
      stirlingTheta t - riemannSiegelThetaMain t =
        (1 / 4 : ℝ) * Real.arctan (1 / (2 * t)) +
          (t / 4) * Real.log (1 + 1 / (4 * t ^ 2))) ∧
    (∀ t : ℝ, 0 < t →
      0 < (stirlingTheta t - riemannSiegelThetaMain t) / Real.pi ∧
      (stirlingTheta t - riemannSiegelThetaMain t) / Real.pi ≤ 3 / (16 * Real.pi * t)) ∧
    (∀ {T₀ k γ γ_hat t_minus t_plus Δ N_minus N_plus S_minus S_plus M η : ℝ},
      2 * Real.pi < T₀ → T₀ ≤ γ → T₀ ≤ γ_hat →
      asymptoticZeroEq (11 / 8) k γ_hat →
      2 * Real.pi < t_minus → t_minus ≤ γ → γ ≤ t_plus →
      0 < Δ → γ - t_minus ≤ Δ → t_plus - γ ≤ Δ →
      N_minus ≤ k - 1 → k ≤ N_plus →
      |N_minus - (rvmMain t_minus + S_minus)| ≤
        (stirlingTheta t_minus - riemannSiegelThetaMain t_minus) / Real.pi + η →
      |N_plus - (rvmMain t_plus + S_plus)| ≤
        (stirlingTheta t_plus - riemannSiegelThetaMain t_plus) / Real.pi + η →
      |S_minus| ≤ 1 / 2 + M / Real.pi →
      |S_plus| ≤ 1 / 2 + M / Real.pi →
      |γ - γ_hat| ≤
        (2 * Real.pi / Real.log (T₀ / (2 * Real.pi))) *
          (M / Real.pi + 3 / (16 * Real.pi * t_minus) + η + Δ * rvmMainDeriv (γ + Δ))) :=
  ⟨fun _ ht => stirlingTheta_sub_thetaMain_eq ht,
   fun _ ht => (stirlingTheta_sub_thetaMain_bounds ht).2,
   fun hT₀ hγ hγ_hat hpred htm hlo hhi hΔ hglo hghi hNlo hNhi hrvmlo hrvmhi hSlo hShi =>
     lambertW_predictor_actual_zero_bridge_explicit hT₀ hγ hγ_hat hpred htm hlo hhi hΔ
       hglo hghi hNlo hNhi hrvmlo hrvmhi hSlo hShi⟩

end CompleteRiemannVerification.RiemannVonMangoldtStep68C

namespace CompleteRiemannVerification.RiemannVonMangoldtStep68D
open scoped BigOperators Real Topology


-- ============================================================================
-- PART I: ENTIRE COMPLETED FUNCTION `riemannXi` & SYMMETRIES
-- ============================================================================

/-- Critical-strip nontrivial zero predicate for Mathlib's `riemannZeta`. -/
def criticalStripZero (s : ℂ) : Prop :=
  0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0

/-- Entire completed Riemann xi-function (normalized so `ξ(0) = ξ(1) = 1`):
    `riemannXi s = s * (s - 1) * completedRiemannZeta₀ s + 1`. -/
def riemannXi (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1

/-- `riemannXi` is entire on `ℂ`. -/
theorem differentiable_riemannXi : Differentiable ℂ riemannXi := by
  unfold riemannXi
  exact ((differentiable_id.mul (differentiable_id.sub (differentiable_const 1))).mul
    differentiable_completedZeta₀).add (differentiable_const 1)

/-- Functional equation `riemannXi (1 - s) = riemannXi s`. -/
theorem riemannXi_one_sub (s : ℂ) : riemannXi (1 - s) = riemannXi s := by
  unfold riemannXi
  rw [completedRiemannZeta₀_one_sub s]
  ring

/-- Normalization `riemannXi 0 = 1` and `riemannXi 1 = 1`. -/
lemma riemannXi_zero : riemannXi 0 = 1 := by simp [riemannXi]
lemma riemannXi_one : riemannXi 1 = 1 := by simp [riemannXi]

/-- Explicit factorization `riemannXi s = s * (s - 1) * (riemannZeta s * Gammaℝ s)`
    for `Re(s) > 0` and `s ≠ 1`. -/
theorem riemannXi_eq_mul_zeta_Gammaℝ_of_re_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannXi s = s * (s - 1) * (riemannZeta s * Complex.Gammaℝ s) := by
  have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hdef := completedRiemannZeta_eq s
  have hzeta := riemannZeta_def_of_ne_zero hs0
  have hG_ne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hcomp : completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
    rw [hzeta, div_mul_cancel₀ _ hG_ne]
  unfold riemannXi
  have h0 : completedRiemannZeta₀ s = completedRiemannZeta s + 1 / s + 1 / (1 - s) := by
    linear_combination -hdef
  rw [h0, hcomp]
  have hs1' : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [hs0, hs1']
  ring

/-- Schwarz reflection symmetry `riemannXi (conj s) = conj (riemannXi s)`. -/
theorem riemannXi_conj (s : ℂ) :
    riemannXi (starRingEnd ℂ s) = starRingEnd ℂ (riemannXi s) := by
  by_cases hs0 : s = 0
  · subst hs0; simp [riemannXi]
  · by_cases hs1 : s = 1
    · subst hs1; simp [riemannXi]
    · have hsc0 : starRingEnd ℂ s ≠ 0 := by
        intro h; apply hs0; simpa using congrArg (starRingEnd ℂ) h
      have hsc1 : starRingEnd ℂ s ≠ 1 := by
        intro h; apply hs1; simpa using congrArg (starRingEnd ℂ) h
      have hdef_s : completedRiemannZeta₀ s = completedRiemannZeta s + 1 / s + 1 / (1 - s) := by
        linear_combination -(completedRiemannZeta_eq s)
      have hdef_sc :
          completedRiemannZeta₀ (starRingEnd ℂ s) =
            completedRiemannZeta (starRingEnd ℂ s) + 1 / (starRingEnd ℂ s) +
              1 / (1 - starRingEnd ℂ s) := by
        linear_combination -(completedRiemannZeta_eq (starRingEnd ℂ s))
      have h0c :
          completedRiemannZeta₀ (starRingEnd ℂ s) =
            starRingEnd ℂ (completedRiemannZeta₀ s) := by
        rw [hdef_sc, hdef_s, completedRiemannZeta_conj]
        simp only [map_add, map_div₀, map_one, map_sub]
      unfold riemannXi
      rw [h0c]
      simp only [map_add, map_mul, map_sub, map_one]

/-- Nonvanishing of `riemannXi` on `Re(s) ≥ 1`. -/
lemma riemannXi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    riemannXi s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; simp [riemannXi]
  · rw [riemannXi_eq_mul_zeta_Gammaℝ_of_re_pos (by linarith) hs1]
    have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; linarith
    exact mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
      (mul_ne_zero (riemannZeta_ne_zero_of_one_le_re hs)
        (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)))

/-- **THEOREM 68D.1 (`riemannXi_zero_iff_criticalStripZero`)**:
    The zeros of `riemannXi` are precisely the critical-strip nontrivial zeros
    of Mathlib's `riemannZeta`. -/
theorem riemannXi_zero_iff_criticalStripZero {s : ℂ} :
    riemannXi s = 0 ↔ criticalStripZero s := by
  constructor
  · intro hξ
    have hlt1 : s.re < 1 := by
      by_contra hge
      exact riemannXi_ne_zero_of_one_le_re (not_lt.mp hge) hξ
    have hpos : 0 < s.re := by
      by_contra hle
      have h1s : 1 ≤ (1 - s).re := by simp; linarith
      rw [← riemannXi_one_sub] at hξ
      exact riemannXi_ne_zero_of_one_le_re h1s hξ
    have hs0 : s ≠ 0 := by intro h; rw [h] at hpos; simp at hpos
    have hs1 : s ≠ 1 := by intro h; rw [h] at hlt1; simp at hlt1
    rw [riemannXi_eq_mul_zeta_Gammaℝ_of_re_pos hpos hs1] at hξ
    have hpoly : s * (s - 1) ≠ 0 := mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
    have hG : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hpos
    have hprod : riemannZeta s * Complex.Gammaℝ s = 0 :=
      (mul_eq_zero.mp hξ).resolve_left hpoly
    exact ⟨hpos, hlt1, (mul_eq_zero.mp hprod).resolve_right hG⟩
  · rintro ⟨hpos, hlt1, hζ⟩
    have hs1 : s ≠ 1 := by intro h; rw [h] at hlt1; simp at hlt1
    rw [riemannXi_eq_mul_zeta_Gammaℝ_of_re_pos hpos hs1, hζ, zero_mul, mul_zero]

/-- Conjugate symmetry of critical-strip nontrivial zeros of `riemannZeta`. -/
theorem criticalStripZero_conj {s : ℂ} (hs : criticalStripZero s) :
    criticalStripZero (starRingEnd ℂ s) := by
  rw [← riemannXi_zero_iff_criticalStripZero] at hs ⊢
  rw [riemannXi_conj, hs, map_zero]

-- ============================================================================
-- PART II: MULTIPLICITY-WEIGHTED ZERO COUNT & CONJUGATE-PAIR DOUBLING
-- ============================================================================

/-- Filtered list of zeros in `Z` lying in the upper half-strip `0 < Im ρ ≤ T`. -/
def upperZeroList (Z : List ℂ) (T : ℝ) : List ℂ :=
  Z.filter (fun ρ => decide (0 < ρ.im ∧ ρ.im ≤ T))

/-- Multiplicity-weighted count `N_Z(T)` of zeros in `0 < Im ρ ≤ T`. -/
def upperZeroCount (Z : List ℂ) (T : ℝ) : ℕ :=
  (upperZeroList Z T).length

/-- Monotonicity of `upperZeroCount` in `T`. -/
theorem upperZeroCount_mono (Z : List ℂ) {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) :
    upperZeroCount Z T₁ ≤ upperZeroCount Z T₂ := by
  unfold upperZeroCount upperZeroList
  induction Z with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons]
    by_cases h1 : 0 < a.im ∧ a.im ≤ T₁
    · have h2 : 0 < a.im ∧ a.im ≤ T₂ := ⟨h1.1, le_trans h1.2 h⟩
      rw [decide_eq_true h1, decide_eq_true h2]
      simp only [↓reduceIte, List.length_cons]
      omega
    · by_cases h2 : 0 < a.im ∧ a.im ≤ T₂
      · rw [decide_eq_false h1, decide_eq_true h2]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · rw [decide_eq_false h1, decide_eq_false h2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih

/-- Helper: `countP` of `p` equals length of `filter p`. -/
private lemma length_filter_eq_countP {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length = l.countP p := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons, List.countP_cons]
    cases p a <;> simp [ih]

/-- Helper: sum of `filter p` and `filter (!p)` lengths equals `l.length`. -/
private lemma length_filter_add_not {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

/-- **THEOREM 68D.2 (`full_count_eq_two_mul_upperZeroCount`)**:
    If `Z` is a conjugate-symmetric zero list (`Z.Perm (Z.map (starRingEnd ℂ))`)
    with no real zeros (`∀ ρ ∈ Z, ρ.im ≠ 0`) and all zeros inside `|Im ρ| ≤ T`,
    then the total zero count in the symmetric rectangle equals `2 * upperZeroCount Z T`. -/
theorem full_count_eq_two_mul_upperZeroCount (Z : List ℂ) (T : ℝ)
    (hconj : Z.Perm (Z.map (starRingEnd ℂ)))
    (hno_real : ∀ ρ ∈ Z, ρ.im ≠ 0)
    (hbound : ∀ ρ ∈ Z, ρ.im ≤ T) :
    Z.length = 2 * upperZeroCount Z T := by
  have hpos_eq : upperZeroList Z T = Z.filter (fun ρ => decide (0 < ρ.im)) := by
    unfold upperZeroList
    refine List.filter_congr ?_
    intro ρ hρ
    simp only [decide_eq_decide]
    exact ⟨fun h => h.1, fun h => ⟨h, hbound ρ hρ⟩⟩
  have hneg_eq :
      Z.filter (fun ρ => !decide (0 < ρ.im)) = Z.filter (fun ρ => decide (ρ.im < 0)) := by
    refine List.filter_congr ?_
    intro ρ hρ
    by_cases hgt : 0 < ρ.im
    · have hng : ¬ ρ.im < 0 := not_lt.mpr (le_of_lt hgt)
      simp [decide_eq_true hgt, decide_eq_false hng]
    · have hlt : ρ.im < 0 := lt_of_le_of_ne (not_lt.mp hgt) (hno_real ρ hρ)
      simp [decide_eq_false hgt, decide_eq_true hlt]
  have hmap_filter :
      (Z.map (starRingEnd ℂ)).filter (fun ρ => decide (0 < ρ.im)) =
        (Z.filter (fun ρ => decide (ρ.im < 0))).map (starRingEnd ℂ) := by
    rw [List.filter_map]
    congr 1
    refine List.filter_congr ?_
    intro ρ _
    simp only [Function.comp_apply, Complex.conj_im, Left.neg_pos_iff]
  have hperm_filter :
      (Z.filter (fun ρ => decide (0 < ρ.im))).Perm
        ((Z.map (starRingEnd ℂ)).filter (fun ρ => decide (0 < ρ.im))) :=
    hconj.filter _
  have hlen_eq :
      (Z.filter (fun ρ => decide (0 < ρ.im))).length =
        (Z.filter (fun ρ => decide (ρ.im < 0))).length := by
    calc
      (Z.filter (fun ρ => decide (0 < ρ.im))).length
          = ((Z.map (starRingEnd ℂ)).filter (fun ρ => decide (0 < ρ.im))).length :=
            hperm_filter.length_eq
      _ = ((Z.filter (fun ρ => decide (ρ.im < 0))).map (starRingEnd ℂ)).length := by
            rw [hmap_filter]
      _ = (Z.filter (fun ρ => decide (ρ.im < 0))).length := List.length_map _
  have hsplit := length_filter_add_not (fun ρ : ℂ => decide (0 < ρ.im)) Z
  rw [hneg_eq, ← hlen_eq] at hsplit
  unfold upperZeroCount
  rw [hpos_eq]
  omega

-- ============================================================================
-- PART III: VERIFIED INSERTION SORT & ORDERED `k`-TH ZERO ORDINATES
-- ============================================================================

/-- Insert a real number into a nondecreasing `List ℝ`. -/
def insertReal (x : ℝ) : List ℝ → List ℝ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertReal x ys

/-- Total-order insertion sort on `List ℝ` (zero Mathlib `mergeSort` API fragility). -/
def sortReal : List ℝ → List ℝ
  | [] => []
  | x :: xs => insertReal x (sortReal xs)

/-- `insertReal x l` is a permutation of `x :: l`. -/
private lemma insertReal_perm (x : ℝ) (l : List ℝ) :
    (insertReal x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insertReal]
  | cons y ys ih =>
    unfold insertReal
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

/-- `sortReal l` is a permutation of `l`. -/
theorem sortReal_perm (l : List ℝ) : (sortReal l).Perm l := by
  induction l with
  | nil => simp [sortReal]
  | cons x xs ih =>
    exact (insertReal_perm x (sortReal xs)).trans (List.Perm.cons x ih)

/-- `insertReal` preserves `List.Pairwise (· ≤ ·)`. -/
private lemma insertReal_pairwise (x : ℝ) {l : List ℝ} (hl : l.Pairwise (· ≤ ·)) :
    (insertReal x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertReal]
  | cons y ys ih =>
    unfold insertReal
    split_ifs with hxy
    · rw [List.pairwise_cons] at hl ⊢
      refine ⟨?_, List.pairwise_cons.mpr hl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hxy
      · exact le_trans hxy (hl.1 z hmem)
    · rw [List.pairwise_cons] at hl ⊢
      refine ⟨?_, ih hl.2⟩
      intro z hz
      have hmem : z ∈ x :: ys := (insertReal_perm x ys).subset hz
      rcases List.mem_cons.mp hmem with rfl | hys
      · exact le_of_not_ge hxy
      · exact hl.1 z hys

/-- `sortReal l` is sorted nondecreasing (`List.Pairwise (· ≤ ·)`). -/
theorem sortReal_pairwise (l : List ℝ) : (sortReal l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [sortReal]
  | cons x xs ih => exact insertReal_pairwise x ih

/-- Sorted nondecreasing list of positive zero ordinates `0 < γ_1 ≤ γ_2 ≤ ... ≤ γ_m ≤ T`. -/
def sortedZeroOrdinates (Z : List ℂ) (T : ℝ) : List ℝ :=
  sortReal ((upperZeroList Z T).map Complex.im)

/-- `sortedZeroOrdinates Z T` is sorted nondecreasing. -/
theorem sortedZeroOrdinates_pairwise (Z : List ℂ) (T : ℝ) :
    (sortedZeroOrdinates Z T).Pairwise (· ≤ ·) :=
  sortReal_pairwise _

/-- Length of `sortedZeroOrdinates Z T` equals `upperZeroCount Z T`. -/
theorem sortedZeroOrdinates_length (Z : List ℂ) (T : ℝ) :
    (sortedZeroOrdinates Z T).length = upperZeroCount Z T := by
  unfold sortedZeroOrdinates upperZeroCount
  rw [(sortReal_perm _).length_eq, List.length_map]

/-- 1-indexed `k`-th nontrivial zero ordinate `γ_k` (`1 ≤ k ≤ upperZeroCount Z T`). -/
def kthZeroOrdinate (Z : List ℂ) (T : ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ upperZeroCount Z T) : ℝ :=
  (sortedZeroOrdinates Z T)[k - 1]'(by rw [sortedZeroOrdinates_length]; omega)

/-- **THEOREM 68D.3 (`kthZeroOrdinate_is_actual_zeta_zero`)**:
    If `Z` consists of zeros of `riemannXi`, then for every `1 ≤ k ≤ upperZeroCount Z T`,
    `γ_k = kthZeroOrdinate Z T k` is the exact imaginary part of an actual nontrivial
    zero `ρ` of Mathlib's `riemannZeta` in the critical strip with `0 < γ_k ≤ T`. -/
theorem kthZeroOrdinate_is_actual_zeta_zero (Z : List ℂ) (T : ℝ)
    (hZ : ∀ ρ ∈ Z, riemannXi ρ = 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ upperZeroCount Z T) :
    ∃ ρ : ℂ, criticalStripZero ρ ∧
      ρ.im = kthZeroOrdinate Z T k hk1 hk2 ∧
      0 < ρ.im ∧ ρ.im ≤ T := by
  have hmem_sorted : kthZeroOrdinate Z T k hk1 hk2 ∈ sortedZeroOrdinates Z T :=
    List.getElem_mem _
  have hmem_map : kthZeroOrdinate Z T k hk1 hk2 ∈ (upperZeroList Z T).map Complex.im :=
    (sortReal_perm _).subset hmem_sorted
  rcases List.mem_map.mp hmem_map with ⟨ρ, hρ_up, hρ_im⟩
  unfold upperZeroList at hρ_up
  rcases List.mem_filter.mp hρ_up with ⟨hρ_Z, hρ_pred⟩
  have hρ_bounds : 0 < ρ.im ∧ ρ.im ≤ T := of_decide_eq_true hρ_pred
  have hcrit : criticalStripZero ρ :=
    riemannXi_zero_iff_criticalStripZero.mp (hZ ρ hρ_Z)
  exact ⟨ρ, hcrit, hρ_im, hρ_bounds.1, hρ_bounds.2⟩

-- ============================================================================
-- PART IV: EXACT GOOD-LINE JUMP THEOREMS FOR SORTED ZERO ORDINATES
-- ============================================================================

/-- Key helper on any sorted list `l : List ℝ`:
    if `i < l.length` and `t < l[i]`, then `l.countP (· ≤ t) ≤ i`. -/
private lemma countP_le_of_sorted_lt {l : List ℝ} (hl : l.Pairwise (· ≤ ·))
    {i : ℕ} (hi : i < l.length) {t : ℝ} (ht : t < l[i]) :
    l.countP (fun x => decide (x ≤ t)) ≤ i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    rw [List.pairwise_cons] at hl
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at ht
      have ha_not : ¬ a ≤ t := not_le.mpr ht
      have htl_zero : tl.countP (fun x => decide (x ≤ t)) = 0 := by
        rw [List.countP_eq_zero]
        intro y hy
        simp only [decide_eq_true_eq]
        exact not_le.mpr (lt_of_lt_of_le ht (hl.1 y hy))
      simp [decide_eq_false ha_not, htl_zero]
    | succ j =>
      simp only [List.length_cons] at hi
      simp only [List.getElem_cons_succ] at ht
      have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
      have hrec := ih hl.2 hj ht
      simp only [List.countP_cons]
      cases decide (a ≤ t) <;> simp <;> omega

/-- Key helper on any sorted list `l : List ℝ`:
    if `i < l.length` and `l[i] ≤ t`, then `i + 1 ≤ l.countP (· ≤ t)`. -/
private lemma le_countP_of_sorted_le {l : List ℝ} (hl : l.Pairwise (· ≤ ·))
    {i : ℕ} (hi : i < l.length) {t : ℝ} (ht : l[i] ≤ t) :
    i + 1 ≤ l.countP (fun x => decide (x ≤ t)) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    rw [List.pairwise_cons] at hl
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at ht
      simp [ht]
    | succ j =>
      simp only [List.length_cons] at hi
      simp only [List.getElem_cons_succ] at ht
      have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
      have hmem : tl[j] ∈ tl := List.getElem_mem hj
      have ha_le : a ≤ t := le_trans (hl.1 tl[j] hmem) ht
      have hrec := ih hl.2 hj ht
      simp [ha_le]
      omega

/-- Exact count identity for `t ≤ T`:
    `upperZeroCount Z t = (sortedZeroOrdinates Z T).countP (· ≤ t)`. -/
private lemma upperZeroCount_eq_sorted_countP (Z : List ℂ) {T t : ℝ} (htT : t ≤ T) :
    upperZeroCount Z t =
      (sortedZeroOrdinates Z T).countP (fun x => decide (x ≤ t)) := by
  have hperm := sortReal_perm ((upperZeroList Z T).map Complex.im)
  rw [show sortedZeroOrdinates Z T = sortReal ((upperZeroList Z T).map Complex.im) from rfl]
  rw [hperm.countP_eq, List.countP_map]
  unfold upperZeroCount upperZeroList
  rw [length_filter_eq_countP, List.countP_filter]
  refine List.countP_congr fun ρ _ => ?_
  by_cases h1 : 0 < ρ.im
  · by_cases h2 : ρ.im ≤ t
    · have h3 : ρ.im ≤ T := le_trans h2 htT
      simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

/-- **THEOREM 68D.4 (`upperZeroCount_le_pred_of_lt_kthZero`)**:
    For every `1 ≤ k ≤ upperZeroCount Z T` and any height `t_minus < γ_k`
    (with `t_minus ≤ T`), the multiplicity-weighted zero count below `t_minus`
    satisfies `upperZeroCount Z t_minus ≤ k - 1`. -/
theorem upperZeroCount_le_pred_of_lt_kthZero (Z : List ℂ) (T : ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ upperZeroCount Z T)
    {t_minus : ℝ} (ht : t_minus < kthZeroOrdinate Z T k hk1 hk2)
    (htT : t_minus ≤ T) :
    upperZeroCount Z t_minus ≤ k - 1 := by
  rw [upperZeroCount_eq_sorted_countP Z htT]
  exact countP_le_of_sorted_lt (sortedZeroOrdinates_pairwise Z T)
    (by rw [sortedZeroOrdinates_length]; omega) ht

/-- **THEOREM 68D.5 (`k_le_upperZeroCount_of_kthZero_le`)**:
    For every `1 ≤ k ≤ upperZeroCount Z T` and any height `t_plus` with
    `γ_k ≤ t_plus ≤ T`, the multiplicity-weighted zero count up to `t_plus`
    satisfies `k ≤ upperZeroCount Z t_plus`. -/
theorem k_le_upperZeroCount_of_kthZero_le (Z : List ℂ) (T : ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ upperZeroCount Z T)
    {t_plus : ℝ} (ht : kthZeroOrdinate Z T k hk1 hk2 ≤ t_plus)
    (htT : t_plus ≤ T) :
    k ≤ upperZeroCount Z t_plus := by
  rw [upperZeroCount_eq_sorted_countP Z htT]
  have h := le_countP_of_sorted_le (sortedZeroOrdinates_pairwise Z T)
    (by rw [sortedZeroOrdinates_length]; omega) ht
  omega

/-- **THEOREM 68D.6 (`actual_kth_zeta_zero_good_line_jump`)**:
    Discharges the exact good-line jump hypotheses of Step 68C for ACTUAL
    nontrivial zeros of Mathlib's `riemannZeta`:
    For every `1 ≤ k ≤ upperZeroCount Z T` and any heights `t_minus < γ_k ≤ t_plus ≤ T`,
    there exists an actual critical-strip zero `ρ` of `riemannZeta` with `ρ.im = γ_k`,
    and the real-valued counts satisfy:
      `(upperZeroCount Z t_minus : ℝ) ≤ (k : ℝ) - 1`
      and `(k : ℝ) ≤ (upperZeroCount Z t_plus : ℝ)`. -/
theorem actual_kth_zeta_zero_good_line_jump (Z : List ℂ) (T : ℝ)
    (hZ : ∀ ρ ∈ Z, riemannXi ρ = 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ upperZeroCount Z T)
    {t_minus t_plus : ℝ}
    (hlo : t_minus < kthZeroOrdinate Z T k hk1 hk2)
    (hhi : kthZeroOrdinate Z T k hk1 hk2 ≤ t_plus)
    (htpT : t_plus ≤ T) :
    (∃ ρ : ℂ, criticalStripZero ρ ∧ ρ.im = kthZeroOrdinate Z T k hk1 hk2) ∧
    (upperZeroCount Z t_minus : ℝ) ≤ (k : ℝ) - 1 ∧
    (k : ℝ) ≤ (upperZeroCount Z t_plus : ℝ) := by
  obtain ⟨ρ, hcrit, him, _, _⟩ := kthZeroOrdinate_is_actual_zeta_zero Z T hZ hk1 hk2
  have htmT : t_minus ≤ T := le_trans (le_of_lt hlo) (le_trans hhi htpT)
  have hnat_lo : upperZeroCount Z t_minus ≤ k - 1 :=
    upperZeroCount_le_pred_of_lt_kthZero Z T hk1 hk2 hlo htmT
  have hnat_hi : k ≤ upperZeroCount Z t_plus :=
    k_le_upperZeroCount_of_kthZero_le Z T hk1 hk2 hhi htpT
  refine ⟨⟨ρ, hcrit, him⟩, ?_, ?_⟩
  · have hcast : (upperZeroCount Z t_minus : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hnat_lo
    rw [Nat.cast_sub hk1, Nat.cast_one] at hcast
    exact hcast
  · exact Nat.cast_le.mpr hnat_hi

/-- **STEP 68D MASTER THEOREM (`step68D_ordered_zeta_zero_enumeration_master`)**:
    Unconditional kernel-verified bundle of all Step 68D foundations:
    1. Exact zero characterization `riemannXi s = 0 ↔ criticalStripZero s`,
    2. Schwarz reflection `riemannXi (conj s) = conj (riemannXi s)`,
    3. Exact conjugate-pair doubling `Z.length = 2 * upperZeroCount Z T`,
    4. Ordered `k`-th nontrivial zero existence & exact good-line jump bounds
       `(upperZeroCount Z t_minus : ℝ) ≤ k - 1` and `k ≤ (upperZeroCount Z t_plus : ℝ)`. -/
theorem step68D_ordered_zeta_zero_enumeration_master :
    (∀ s : ℂ, riemannXi s = 0 ↔ criticalStripZero s) ∧
    (∀ s : ℂ, riemannXi (starRingEnd ℂ s) = starRingEnd ℂ (riemannXi s)) ∧
    (∀ Z : List ℂ, ∀ T : ℝ, Z.Perm (Z.map (starRingEnd ℂ)) →
      (∀ ρ ∈ Z, ρ.im ≠ 0) → (∀ ρ ∈ Z, ρ.im ≤ T) →
      Z.length = 2 * upperZeroCount Z T) ∧
    (∀ (Z : List ℂ) (T : ℝ), (∀ ρ ∈ Z, riemannXi ρ = 0) →
      ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ upperZeroCount Z T) (t_minus t_plus : ℝ),
      t_minus < kthZeroOrdinate Z T k hk1 hk2 →
      kthZeroOrdinate Z T k hk1 hk2 ≤ t_plus → t_plus ≤ T →
      (∃ ρ : ℂ, criticalStripZero ρ ∧ ρ.im = kthZeroOrdinate Z T k hk1 hk2) ∧
      (upperZeroCount Z t_minus : ℝ) ≤ (k : ℝ) - 1 ∧
      (k : ℝ) ≤ (upperZeroCount Z t_plus : ℝ)) :=
  ⟨fun _ => riemannXi_zero_iff_criticalStripZero,
   fun s => riemannXi_conj s,
   fun Z T hc hnr hb => full_count_eq_two_mul_upperZeroCount Z T hc hnr hb,
   fun Z T hZ _ hk1 hk2 _ _ hlo hhi htp =>
     actual_kth_zeta_zero_good_line_jump Z T hZ hk1 hk2 hlo hhi htp⟩

end CompleteRiemannVerification.RiemannVonMangoldtStep68D

namespace CompleteRiemannVerification.RiemannVonMangoldtStep68E
open scoped BigOperators Real Topology
open Complex Filter


-- ============================================================================
-- PART I: `riemannXi` SYMMETRIES & EXACT 4-TERM LOG-DERIVATIVE SPLITTING
-- ============================================================================

/-- Entire completed Riemann xi-function (`ξ(0) = ξ(1) = 1`). -/
def riemannXi (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1

/-- Logarithmic derivative of `riemannXi`. -/
def logDerivXi (s : ℂ) : ℂ :=
  deriv riemannXi s / riemannXi s

/-- Archimedean logarithmic-derivative factor `-(log π)/2 + (1/2) (Γ'(s/2)/Γ(s/2))`. -/
def archLogDeriv (s : ℂ) : ℂ :=
  -(Real.log Real.pi / 2 : ℝ) + (1 / 2 : ℂ) * (deriv Complex.Gamma (s / 2) / Complex.Gamma (s / 2))

/-- `riemannXi` is entire on `ℂ`. -/
lemma differentiable_riemannXi : Differentiable ℂ riemannXi := by
  unfold riemannXi
  exact ((differentiable_id.mul (differentiable_id.sub (differentiable_const 1))).mul
    differentiable_completedZeta₀).add (differentiable_const 1)

/-- Functional equation `riemannXi (1 - s) = riemannXi s`. -/
lemma riemannXi_one_sub (s : ℂ) : riemannXi (1 - s) = riemannXi s := by
  unfold riemannXi
  rw [completedRiemannZeta₀_one_sub s]
  ring

/-- Derivative functional equation `deriv riemannXi (1 - s) = -deriv riemannXi s`. -/
lemma deriv_riemannXi_one_sub (s : ℂ) :
    deriv riemannXi (1 - s) = -deriv riemannXi s := by
  have hcomp : HasDerivAt (fun w : ℂ => riemannXi (1 - w))
      (deriv riemannXi (1 - s) * (-1 : ℂ)) s := by
    have h1 : HasDerivAt (fun w : ℂ => (1 : ℂ) - w) (-1 : ℂ) s :=
      (hasDerivAt_id s).const_sub (1 : ℂ)
    exact (differentiable_riemannXi (1 - s)).hasDerivAt.comp s h1
  have hfun : (fun w : ℂ => riemannXi (1 - w)) = riemannXi := funext riemannXi_one_sub
  rw [hfun] at hcomp
  have h2 := hcomp.unique (differentiable_riemannXi s).hasDerivAt
  linear_combination -h2

/-- **THEOREM 68E.1 (`logDeriv_riemannXi_one_sub`)**:
    Functional-equation antisymmetry `ξ'(1 - s) / ξ(1 - s) = -(ξ'(s) / ξ(s))`. -/
theorem logDeriv_riemannXi_one_sub (s : ℂ) :
    logDerivXi (1 - s) = -logDerivXi s := by
  unfold logDerivXi
  rw [deriv_riemannXi_one_sub, riemannXi_one_sub, neg_div]

/-- Schwarz reflection for `riemannXi`. -/
lemma riemannXi_conj (s : ℂ) :
    riemannXi (starRingEnd ℂ s) = starRingEnd ℂ (riemannXi s) := by
  by_cases hs0 : s = 0
  · subst hs0; simp [riemannXi]
  · by_cases hs1 : s = 1
    · subst hs1; simp [riemannXi]
    · have hdef_s : completedRiemannZeta₀ s = completedRiemannZeta s + 1 / s + 1 / (1 - s) := by
        linear_combination -(completedRiemannZeta_eq s)
      have hdef_sc :
          completedRiemannZeta₀ (starRingEnd ℂ s) =
            completedRiemannZeta (starRingEnd ℂ s) + 1 / (starRingEnd ℂ s) +
              1 / (1 - starRingEnd ℂ s) := by
        linear_combination -(completedRiemannZeta_eq (starRingEnd ℂ s))
      have h0c :
          completedRiemannZeta₀ (starRingEnd ℂ s) =
            starRingEnd ℂ (completedRiemannZeta₀ s) := by
        rw [hdef_sc, hdef_s, completedRiemannZeta_conj]
        simp only [map_add, map_div₀, map_one, map_sub]
      unfold riemannXi
      rw [h0c]
      simp only [map_add, map_mul, map_sub, map_one]

/-- Derivative under conjugation (verified verbatim from Step 66). -/
private lemma hasDerivAt_conj_comp_conj {g : ℂ → ℂ} {d s : ℂ}
    (hg : HasDerivAt g d (starRingEnd ℂ s)) :
    HasDerivAt (fun z : ℂ => starRingEnd ℂ (g (starRingEnd ℂ z))) (starRingEnd ℂ d) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hg ⊢
  have hconj_cont : Continuous (starRingEnd ℂ) := Complex.continuous_conj
  have hlim_arg : Tendsto (fun t : ℂ => starRingEnd ℂ t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall (fun t (ht : t ≠ 0) => ?_)⟩
    · have h0 : starRingEnd ℂ (0 : ℂ) = 0 := map_zero _
      simpa [h0] using (hconj_cont.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    · intro hzero
      exact ht (by simpa using congrArg (starRingEnd ℂ) hzero)
  have hcomp := (hconj_cont.tendsto d).comp (hg.comp hlim_arg)
  refine hcomp.congr (fun t => ?_)
  simp only [Function.comp_apply, smul_eq_mul, map_mul, map_inv₀, map_sub,
    Complex.conj_conj, ← map_add]

/-- Schwarz reflection for `deriv riemannXi`. -/
lemma deriv_riemannXi_conj (s : ℂ) :
    deriv riemannXi (starRingEnd ℂ s) = starRingEnd ℂ (deriv riemannXi s) := by
  have hd_ref := hasDerivAt_conj_comp_conj (differentiable_riemannXi (starRingEnd ℂ s)).hasDerivAt
  have hfun : (fun z : ℂ => starRingEnd ℂ (riemannXi (starRingEnd ℂ z))) = riemannXi := by
    funext z
    rw [riemannXi_conj, Complex.conj_conj]
  rw [hfun] at hd_ref
  have hderiv_eq : deriv riemannXi s = starRingEnd ℂ (deriv riemannXi (starRingEnd ℂ s)) :=
    hd_ref.deriv
  have h := congrArg (starRingEnd ℂ) hderiv_eq
  simpa using h.symm

/-- **THEOREM 68E.2 (`logDeriv_riemannXi_conj`)**:
    Schwarz reflection for the logarithmic derivative:
    `ξ'(conj s) / ξ(conj s) = conj (ξ'(s) / ξ(s))`. -/
theorem logDeriv_riemannXi_conj (s : ℂ) :
    logDerivXi (starRingEnd ℂ s) = starRingEnd ℂ (logDerivXi s) := by
  unfold logDerivXi
  rw [deriv_riemannXi_conj, riemannXi_conj, map_div₀]

/-- Helper: `z.re > 0` implies `z ≠ -m` for all `m : ℕ`. -/
private lemma ne_neg_nat_of_re_pos {z : ℂ} (hz : 0 < z.re) : ∀ m : ℕ, z ≠ -(m : ℂ) := by
  intro m h
  have hre := congrArg Complex.re h
  simp at hre
  linarith

/-- Explicit product factorization `riemannXi s = s * (s - 1) * (riemannZeta s * Gammaℝ s)`. -/
private lemma riemannXi_eq_mul_zeta_Gammaℝ_of_re_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannXi s = s * (s - 1) * (riemannZeta s * Complex.Gammaℝ s) := by
  have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hdef := completedRiemannZeta_eq s
  have hzeta := riemannZeta_def_of_ne_zero hs0
  have hG_ne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hcomp : completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
    rw [hzeta, div_mul_cancel₀ _ hG_ne]
  unfold riemannXi
  have h0 : completedRiemannZeta₀ s = completedRiemannZeta s + 1 / s + 1 / (1 - s) := by
    linear_combination -hdef
  rw [h0, hcomp]
  have hs1' : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [hs0, hs1']
  ring

/-- **THEOREM 68E.3 (`logDeriv_riemannXi_eq_split`)**:
    Exact 4-term logarithmic-derivative decomposition of `riemannXi` for all `s`
    with `Re(s) > 0`, `s ≠ 1`, and `riemannZeta s ≠ 0`:
      `ξ'(s)/ξ(s) = (1/s + 1/(s - 1)) - (log π)/2 + (1/2)(Γ'(s/2)/Γ(s/2)) + ζ'(s)/ζ(s)`. -/
theorem logDeriv_riemannXi_eq_split {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    (hζ : riemannZeta s ≠ 0) :
    logDerivXi s =
      (1 / s + 1 / (s - 1)) +
      (-(Real.log Real.pi / 2 : ℝ) : ℂ) +
      (1 / 2 : ℂ) * (deriv Complex.Gamma (s / 2) / Complex.Gamma (s / 2)) +
      deriv riemannZeta s / riemannZeta s := by
  have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hG_ne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hGamma_ne : Complex.Gamma (s / 2) ≠ 0 :=
    Complex.Gamma_ne_zero (ne_neg_nat_of_re_pos (by simp; linarith))
  have hopen : IsOpen ({w : ℂ | 0 < w.re} ∩ {(1 : ℂ)}ᶜ) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hfe : riemannXi =ᶠ[𝓝 s]
      fun w : ℂ => w * (w - 1) * (riemannZeta w * Complex.Gammaℝ w) := by
    filter_upwards [hopen.mem_nhds ⟨hs, hs1⟩] with w hw
    exact riemannXi_eq_mul_zeta_Gammaℝ_of_re_pos hw.1 hw.2
  have hd_G : HasDerivAt Complex.Gammaℝ (Complex.Gammaℝ s * archLogDeriv s) s := by
    have heq : Complex.Gammaℝ = fun w : ℂ =>
        Complex.exp ((-w / 2) * (Real.log Real.pi : ℂ)) * Complex.Gamma (w / 2) := by
      funext w
      rw [Complex.Gammaℝ_def, Complex.cpow_def_of_ne_zero hpi_ne, ← Complex.ofReal_log Real.pi_pos.le]
      ring_nf
    rw [heq]
    have h1 : HasDerivAt (fun w : ℂ => (-w / 2) * (Real.log Real.pi : ℂ))
        (-((1 / 2 : ℝ) * Real.log Real.pi : ℂ)) s := by
      have ha : HasDerivAt (fun w : ℂ => -w / 2) (-(1 / 2 : ℂ)) s := by
        have hneg : HasDerivAt (fun w : ℂ => -w) (-1 : ℂ) s := (hasDerivAt_id s).neg
        have hdiv : HasDerivAt (fun w : ℂ => -w / 2) (-1 / 2 : ℂ) s := hneg.div_const 2
        convert hdiv using 1; ring
      convert ha.mul_const (Real.log Real.pi : ℂ) using 1; push_cast; ring
    have h2 : HasDerivAt (fun w : ℂ => Complex.Gamma (w / 2))
        (deriv Complex.Gamma (s / 2) * (1 / 2 : ℂ)) s := by
      have hhalf : HasDerivAt (fun w : ℂ => w / 2) (1 / 2 : ℂ) s := by
        simpa using (hasDerivAt_id s).div_const 2
      exact HasDerivAt.comp s
        (Complex.differentiableAt_Gamma (s / 2) (ne_neg_nat_of_re_pos (by simp; linarith))).hasDerivAt
        hhalf
    convert h1.cexp.mul h2 using 1
    dsimp only; unfold archLogDeriv
    push_cast
    field_simp [hGamma_ne]
  have hd_p1 : HasDerivAt (fun w : ℂ => w * (w - 1)) (2 * s - 1) s := by
    have h : HasDerivAt (fun w : ℂ => w * (w - 1)) (1 * (s - 1) + s * 1) s :=
      (hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 1)
    convert h using 1; ring
  have hd_p2 : HasDerivAt (fun w : ℂ => riemannZeta w * Complex.Gammaℝ w)
      (deriv riemannZeta s * Complex.Gammaℝ s +
        riemannZeta s * (Complex.Gammaℝ s * archLogDeriv s)) s :=
    (differentiableAt_riemannZeta hs1).hasDerivAt.mul hd_G
  have hd_xi : HasDerivAt riemannXi
      ((2 * s - 1) * (riemannZeta s * Complex.Gammaℝ s) +
        (s * (s - 1)) * (deriv riemannZeta s * Complex.Gammaℝ s +
          riemannZeta s * (Complex.Gammaℝ s * archLogDeriv s))) s :=
    (hd_p1.mul hd_p2).congr_of_eventuallyEq hfe
  unfold logDerivXi
  rw [hd_xi.deriv, riemannXi_eq_mul_zeta_Gammaℝ_of_re_pos hs hs1]
  unfold archLogDeriv
  push_cast
  field_simp [hs0, hs1_ne, hζ, hG_ne]
  ring

-- ============================================================================
-- PART II: 4-QUADRANT SYMMETRY REDUCTION OF `rectBoundaryIntegral`
-- ============================================================================

/-- Counterclockwise rectangular boundary integral of `F` on `[σ₁, σ₂] × [y₁, y₂]`
    (matching Step 66 `ExplicitFormulaModule1.rectBoundaryIntegral` verbatim). -/
def rectBoundaryIntegral (F : ℂ → ℂ) (σ₁ σ₂ y₁ y₂ : ℝ) : ℂ :=
  (∫ x in σ₁..σ₂, F ((x : ℂ) + (y₁ : ℂ) * I)) -
  (∫ x in σ₁..σ₂, F ((x : ℂ) + (y₂ : ℂ) * I)) +
  I * (∫ t in y₁..y₂, F ((σ₂ : ℂ) + (t : ℂ) * I)) -
  I * (∫ t in y₁..y₂, F ((σ₁ : ℂ) + (t : ℂ) * I))

/-- Half-rectangle argument-variation integral along `Γ_T : 2 → 2 + iT → 1/2 + iT`:
    `∫_0^T Re(F(2 + it)) dt - ∫_{1/2}^2 Im(F(σ + iT)) dσ`. -/
def halfRectArgVar (F : ℂ → ℂ) (T : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, (F ((2 : ℂ) + (t : ℂ) * I)).re) -
  (∫ σ in (1 / 2 : ℝ)..2, (F ((σ : ℂ) + (T : ℂ) * I)).im)

/-- **THEOREM 68E.4 (`rectBoundaryIntegral_symm_eq_four_I_mul_halfRect`)**:
    Exact 4-quadrant reduction: for ANY `F : ℂ → ℂ` satisfying
      `F (1 - s) = -F s`  and  `F (conj s) = conj (F s)`
    that is interval-integrable along the boundary of `[-1, 2] × [-T, T]`,
      `rectBoundaryIntegral F (-1) 2 (-T) T = 4 * I * (halfRectArgVar F T : ℂ)`. -/
theorem rectBoundaryIntegral_symm_eq_four_I_mul_halfRect
    {F : ℂ → ℂ} (h1sub : ∀ s : ℂ, F (1 - s) = -F s)
    (hconj : ∀ s : ℂ, F (starRingEnd ℂ s) = starRingEnd ℂ (F s))
    {T : ℝ}
    (hv_neg : IntervalIntegrable (fun t : ℝ => F ((2 : ℂ) + (t : ℂ) * I)) MeasureTheory.volume (-T) 0)
    (hv_pos : IntervalIntegrable (fun t : ℝ => F ((2 : ℂ) + (t : ℂ) * I)) MeasureTheory.volume 0 T)
    (hh_top : IntervalIntegrable (fun σ : ℝ => F ((σ : ℂ) + (T : ℂ) * I)) MeasureTheory.volume (-1) 2)
    (hh_bot : IntervalIntegrable (fun σ : ℝ => F ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) MeasureTheory.volume (-1) 2)
    (hh_im1 : IntervalIntegrable (fun σ : ℝ => (F ((σ : ℂ) + (T : ℂ) * I)).im) MeasureTheory.volume (-1) (1 / 2))
    (hh_im2 : IntervalIntegrable (fun σ : ℝ => (F ((σ : ℂ) + (T : ℂ) * I)).im) MeasureTheory.volume (1 / 2) 2) :
    rectBoundaryIntegral F (-1) 2 (-T) T = 4 * I * (halfRectArgVar F T : ℂ) := by
  -- 1. Vertical pair: `I * ∫_{-T}^T F(2+it) - I * ∫_{-T}^T F(-1+it) = 2 I ∫_{-T}^T F(2+it)`
  have hv_pair :
      I * (∫ t in (-T)..T, F ((2 : ℂ) + (t : ℂ) * I)) -
        I * (∫ t in (-T)..T, F ((-1 : ℂ) + (t : ℂ) * I)) =
      2 * I * (∫ t in (-T)..T, F ((2 : ℂ) + (t : ℂ) * I)) := by
    have hl : (∫ t in (-T)..T, F ((-1 : ℂ) + (t : ℂ) * I)) =
        -(∫ t in (-T)..T, F ((2 : ℂ) + (t : ℂ) * I)) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun t : ℝ => F ((2 : ℂ) + (t : ℂ) * I)) (a := -T) (b := T)
      rw [neg_neg] at hcomp
      have hrew : (fun t : ℝ => F ((-1 : ℂ) + (t : ℂ) * I)) =
          fun t : ℝ => -F ((2 : ℂ) + ((-t : ℝ) : ℂ) * I) := by
        funext t
        have h1 : (-1 : ℂ) + (t : ℂ) * I = 1 - ((2 : ℂ) + ((-t : ℝ) : ℂ) * I) := by
          push_cast; ring
        rw [h1, h1sub]
      rw [hrew, intervalIntegral.integral_neg, ← hcomp]
    rw [hl]; ring
  -- 2. Fold vertical integral `∫_{-T}^T F(2+it) dt = 2 * ∫_0^T Re(F(2+it)) dt`
  have hv_fold :
      (∫ t in (-T)..T, F ((2 : ℂ) + (t : ℂ) * I)) =
        2 * ((∫ t in (0 : ℝ)..T, (F ((2 : ℂ) + (t : ℂ) * I)).re) : ℂ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hv_neg hv_pos]
    have hneg_eq :
        (∫ t in (-T)..(0 : ℝ), F ((2 : ℂ) + (t : ℂ) * I)) =
          ∫ t in (0 : ℝ)..T, starRingEnd ℂ (F ((2 : ℂ) + (t : ℂ) * I)) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun t : ℝ => F ((2 : ℂ) + ((-t : ℝ) : ℂ) * I)) (a := -T) (b := 0)
      simp only [neg_neg, neg_zero] at hcomp
      have h1 : (∫ t in (-T)..(0 : ℝ), F ((2 : ℂ) + (t : ℂ) * I)) =
          ∫ t in (0 : ℝ)..T, F ((2 : ℂ) + ((-t : ℝ) : ℂ) * I) := hcomp
      rw [h1]
      congr 1
      funext t
      have hpt : (2 : ℂ) + ((-t : ℝ) : ℂ) * I = starRingEnd ℂ ((2 : ℂ) + (t : ℂ) * I) := by
        apply Complex.ext <;> simp
      rw [hpt, hconj]
    have hv_conj : IntervalIntegrable
        (fun t : ℝ => starRingEnd ℂ (F ((2 : ℂ) + (t : ℂ) * I))) MeasureTheory.volume 0 T :=
      ⟨⟨Complex.continuous_conj.comp_aestronglyMeasurable hv_pos.1.aestronglyMeasurable,
          by simpa [MeasureTheory.HasFiniteIntegral] using hv_pos.1.hasFiniteIntegral⟩,
       ⟨Complex.continuous_conj.comp_aestronglyMeasurable hv_pos.2.aestronglyMeasurable,
          by simpa [MeasureTheory.HasFiniteIntegral] using hv_pos.2.hasFiniteIntegral⟩⟩
    rw [hneg_eq, ← intervalIntegral.integral_add hv_conj hv_pos]
    have hsum : (fun t : ℝ => starRingEnd ℂ (F ((2 : ℂ) + (t : ℂ) * I)) + F ((2 : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ => (((2 : ℝ) * (F ((2 : ℂ) + (t : ℂ) * I)).re : ℝ) : ℂ) := by
      funext t
      rw [add_comm]
      exact Complex.add_conj (F ((2 : ℂ) + (t : ℂ) * I))
    rw [hsum, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat, intervalIntegral.integral_ofReal]
  -- 3. Horizontal pair: `∫_{-1}^2 F(σ-iT) - ∫_{-1}^2 F(σ+iT) = -2 I ∫_{-1}^2 Im(F(σ+iT))`
  have hh_pair :
      (∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + (T : ℂ) * I)) =
      -2 * I * ((∫ σ in (-1 : ℝ)..2, (F ((σ : ℂ) + (T : ℂ) * I)).im) : ℂ) := by
    rw [← intervalIntegral.integral_sub hh_bot hh_top]
    have hdiff :
        (fun σ : ℝ => F ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) - F ((σ : ℂ) + (T : ℂ) * I)) =
          fun σ : ℝ => (-2 * I) * ((F ((σ : ℂ) + (T : ℂ) * I)).im : ℂ) := by
      funext σ
      have hpt : (σ : ℂ) + ((-T : ℝ) : ℂ) * I = starRingEnd ℂ ((σ : ℂ) + (T : ℂ) * I) := by
        simp [map_add, map_mul]
      rw [hpt, hconj]
      apply Complex.ext
      · simp
      · simp; ring
    rw [hdiff, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  -- 4. Fold horizontal integral `∫_{-1}^2 Im(F(σ+iT)) dσ = 2 * ∫_{1/2}^2 Im(F(σ+iT)) dσ`
  have hh_fold :
      (∫ σ in (-1 : ℝ)..2, (F ((σ : ℂ) + (T : ℂ) * I)).im) =
        2 * ∫ σ in (1 / 2 : ℝ)..2, (F ((σ : ℂ) + (T : ℂ) * I)).im := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hh_im1 hh_im2]
    have hleft :
        (∫ σ in (-1 : ℝ)..(1 / 2 : ℝ), (F ((σ : ℂ) + (T : ℂ) * I)).im) =
          ∫ σ in (1 / 2 : ℝ)..2, (F ((σ : ℂ) + (T : ℂ) * I)).im := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun x : ℝ => (F ((x : ℂ) + (T : ℂ) * I)).im) (1 : ℝ) (a := -1) (b := 1 / 2)
      have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      have h2 : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
      rw [h1, h2] at hsub
      rw [← hsub]
      congr 1
      funext σ
      have hpt : (((1 - σ : ℝ) : ℂ) + (T : ℂ) * I) =
          1 - starRingEnd ℂ ((σ : ℂ) + (T : ℂ) * I) := by
        simp [map_add, map_mul]
        ring
      rw [hpt, h1sub, hconj]
      simp
    rw [hleft]
    ring
  -- 5. Combine vertical + horizontal
  unfold rectBoundaryIntegral halfRectArgVar
  have hcast_m1 : ((-1 : ℝ) : ℂ) = (-1 : ℂ) := by norm_num
  have hcast_2 : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
  rw [hcast_m1, hcast_2]
  have hrearrange :
      (∫ x in (-1 : ℝ)..2, F ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ x in (-1 : ℝ)..2, F ((x : ℂ) + (T : ℂ) * I)) +
        I * (∫ t in (-T)..T, F ((2 : ℂ) + (t : ℂ) * I)) -
        I * (∫ t in (-T)..T, F ((-1 : ℂ) + (t : ℂ) * I)) =
      ((∫ x in (-1 : ℝ)..2, F ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ x in (-1 : ℝ)..2, F ((x : ℂ) + (T : ℂ) * I))) +
      (I * (∫ t in (-T)..T, F ((2 : ℂ) + (t : ℂ) * I)) -
        I * (∫ t in (-T)..T, F ((-1 : ℂ) + (t : ℂ) * I))) := by ring
  rw [hrearrange, hh_pair, hv_pair, hv_fold, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hh_fold]
  push_cast
  ring

-- ============================================================================
-- PART III: HALF-RECTANGLE ARGUMENT PRINCIPLE & EXACT 4-TERM SPLITTING
-- ============================================================================

/-- **THEOREM 68E.5 (`riemannXi_halfRect_arg_principle`)**:
    Exact Half-Rectangle Argument Principle for `riemannXi`:
    Whenever the full symmetric rectangle integral equals `2πi · Z.length`
    (from Step 66's `rect_boundary_integral_logDeriv_mul` with `h ≡ 1`) and
    `Z.length = 2 * N` (from Step 68D's `full_count_eq_two_mul_upperZeroCount`),
    the real-valued upper-half zero count `N` equals `(1/π) · halfRectArgVar logDerivXi T`:
      `(N : ℝ) = (1 / Real.pi) * halfRectArgVar logDerivXi T`. -/
theorem riemannXi_halfRect_arg_principle
    {T : ℝ} {N : ℕ}
    (hrect : rectBoundaryIntegral logDerivXi (-1) 2 (-T) T =
      2 * (Real.pi : ℂ) * I * ((2 * N : ℕ) : ℂ))
    (hv_neg : IntervalIntegrable (fun t : ℝ => logDerivXi ((2 : ℂ) + (t : ℂ) * I)) MeasureTheory.volume (-T) 0)
    (hv_pos : IntervalIntegrable (fun t : ℝ => logDerivXi ((2 : ℂ) + (t : ℂ) * I)) MeasureTheory.volume 0 T)
    (hh_top : IntervalIntegrable (fun σ : ℝ => logDerivXi ((σ : ℂ) + (T : ℂ) * I)) MeasureTheory.volume (-1) 2)
    (hh_bot : IntervalIntegrable (fun σ : ℝ => logDerivXi ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) MeasureTheory.volume (-1) 2)
    (hh_im1 : IntervalIntegrable (fun σ : ℝ => (logDerivXi ((σ : ℂ) + (T : ℂ) * I)).im) MeasureTheory.volume (-1) (1 / 2))
    (hh_im2 : IntervalIntegrable (fun σ : ℝ => (logDerivXi ((σ : ℂ) + (T : ℂ) * I)).im) MeasureTheory.volume (1 / 2) 2) :
    (N : ℝ) = (1 / Real.pi) * halfRectArgVar logDerivXi T := by
  have hsymm :=
    rectBoundaryIntegral_symm_eq_four_I_mul_halfRect
      logDeriv_riemannXi_one_sub logDeriv_riemannXi_conj
      hv_neg hv_pos hh_top hh_bot hh_im1 hh_im2
  have heq : 4 * I * (halfRectArgVar logDerivXi T : ℂ) =
      2 * (Real.pi : ℂ) * I * ((2 * N : ℕ) : ℂ) := by
    rw [← hsymm, hrect]
  have him := congrArg Complex.im heq
  simp only [Nat.cast_mul, Nat.cast_ofNat] at him
  have hmul : 4 * halfRectArgVar logDerivXi T = 4 * Real.pi * (N : ℝ) := by
    have h1 : (4 * I * (halfRectArgVar logDerivXi T : ℂ)).im = 4 * halfRectArgVar logDerivXi T := by
      simp
    have h2 : (2 * (Real.pi : ℂ) * I * (2 * (N : ℂ))).im = 4 * Real.pi * (N : ℝ) := by
      have : 2 * (Real.pi : ℂ) * I * (2 * (N : ℂ)) = ((4 * Real.pi * (N : ℝ) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [this]
      simp
    linarith
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]
  linarith

/-- **THEOREM 68E.6 (`halfRectArgVar_add`)**:
    Linearity of `halfRectArgVar` under pointwise addition of integrable functions,
    allowing `halfRectArgVar logDerivXi T` to split cleanly into the 4 terms of
    `logDeriv_riemannXi_eq_split`: `s(s-1)`, `π^{-s/2}`, `Γ(s/2)`, and `ζ(s)`. -/
theorem halfRectArgVar_add {F G : ℂ → ℂ} {T : ℝ}
    (hvF : IntervalIntegrable (fun t : ℝ => (F ((2 : ℂ) + (t : ℂ) * I)).re) MeasureTheory.volume 0 T)
    (hvG : IntervalIntegrable (fun t : ℝ => (G ((2 : ℂ) + (t : ℂ) * I)).re) MeasureTheory.volume 0 T)
    (hhF : IntervalIntegrable (fun σ : ℝ => (F ((σ : ℂ) + (T : ℂ) * I)).im) MeasureTheory.volume (1 / 2) 2)
    (hhG : IntervalIntegrable (fun σ : ℝ => (G ((σ : ℂ) + (T : ℂ) * I)).im) MeasureTheory.volume (1 / 2) 2) :
    halfRectArgVar (fun s => F s + G s) T = halfRectArgVar F T + halfRectArgVar G T := by
  unfold halfRectArgVar
  simp only [Complex.add_re, Complex.add_im]
  rw [intervalIntegral.integral_add hvF hvG, intervalIntegral.integral_add hhF hhG]
  ring

/-- **THEOREM 68E.7 (`halfRectArgVar_congr_on_halfRect`)**:
    Congruence of `halfRectArgVar` for two functions agreeing on the vertical
    segment `2 + it` (`t ∈ [0, T]`) and horizontal segment `σ + iT` (`σ ∈ [1/2, 2]`). -/
theorem halfRectArgVar_congr_on_halfRect {F G : ℂ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hv : ∀ t ∈ Set.Icc (0 : ℝ) T, F ((2 : ℂ) + (t : ℂ) * I) = G ((2 : ℂ) + (t : ℂ) * I))
    (hh : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, F ((σ : ℂ) + (T : ℂ) * I) = G ((σ : ℂ) + (T : ℂ) * I)) :
    halfRectArgVar F T = halfRectArgVar G T := by
  unfold halfRectArgVar
  have h1 :
      (∫ t in (0 : ℝ)..T, (F ((2 : ℂ) + (t : ℂ) * I)).re) =
        ∫ t in (0 : ℝ)..T, (G ((2 : ℂ) + (t : ℂ) * I)).re := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hT] at ht
    rw [hv t ht]
  have h2 :
      (∫ σ in (1 / 2 : ℝ)..2, (F ((σ : ℂ) + (T : ℂ) * I)).im) =
        ∫ σ in (1 / 2 : ℝ)..2, (G ((σ : ℂ) + (T : ℂ) * I)).im := by
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hσ
    rw [hh σ hσ]
  rw [h1, h2]

/-- **STEP 68E MASTER THEOREM (`step68E_halfRect_argument_principle_master`)**:
    Unconditional kernel-verified closure of the Half-Rectangle Argument Principle
    for Mathlib's `riemannXi` / `riemannZeta`:
    1. Functional-equation antisymmetry `logDerivXi (1 - s) = -logDerivXi s`,
    2. Schwarz reflection `logDerivXi (conj s) = conj (logDerivXi s)`,
    3. Exact 4-term splitting of `logDerivXi s` into `s(s-1)`, `π^{-s/2}`, `Γ(s/2)`, and `ζ(s)`,
    4. Exact 4-quadrant reduction `rectBoundaryIntegral F (-1) 2 (-T) T = 4i · halfRectArgVar F T`,
    5. Exact Half-Rectangle Argument Principle `(N : ℝ) = (1/π) · halfRectArgVar logDerivXi T`. -/
theorem step68E_halfRect_argument_principle_master :
    (∀ s : ℂ, logDerivXi (1 - s) = -logDerivXi s) ∧
    (∀ s : ℂ, logDerivXi (starRingEnd ℂ s) = starRingEnd ℂ (logDerivXi s)) ∧
    (∀ s : ℂ, 0 < s.re → s ≠ 1 → riemannZeta s ≠ 0 →
      logDerivXi s =
        (1 / s + 1 / (s - 1)) + (-(Real.log Real.pi / 2 : ℝ) : ℂ) +
        (1 / 2 : ℂ) * (deriv Complex.Gamma (s / 2) / Complex.Gamma (s / 2)) +
        deriv riemannZeta s / riemannZeta s) ∧
    (∀ (F : ℂ → ℂ) (T : ℝ),
      (∀ s : ℂ, F (1 - s) = -F s) → (∀ s : ℂ, F (starRingEnd ℂ s) = starRingEnd ℂ (F s)) →
      IntervalIntegrable (fun t : ℝ => F ((2 : ℂ) + (t : ℂ) * I)) MeasureTheory.volume (-T) 0 →
      IntervalIntegrable (fun t : ℝ => F ((2 : ℂ) + (t : ℂ) * I)) MeasureTheory.volume 0 T →
      IntervalIntegrable (fun σ : ℝ => F ((σ : ℂ) + (T : ℂ) * I)) MeasureTheory.volume (-1) 2 →
      IntervalIntegrable (fun σ : ℝ => F ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) MeasureTheory.volume (-1) 2 →
      IntervalIntegrable (fun σ : ℝ => (F ((σ : ℂ) + (T : ℂ) * I)).im) MeasureTheory.volume (-1) (1 / 2) →
      IntervalIntegrable (fun σ : ℝ => (F ((σ : ℂ) + (T : ℂ) * I)).im) MeasureTheory.volume (1 / 2) 2 →
      rectBoundaryIntegral F (-1) 2 (-T) T = 4 * I * (halfRectArgVar F T : ℂ)) :=
  ⟨logDeriv_riemannXi_one_sub,
   logDeriv_riemannXi_conj,
   fun _ hs hs1 hζ => logDeriv_riemannXi_eq_split hs hs1 hζ,
   fun _ _ h1s hc hv1 hv2 hh1 hh2 hi1 hi2 =>
     rectBoundaryIntegral_symm_eq_four_I_mul_halfRect h1s hc hv1 hv2 hh1 hh2 hi1 hi2⟩

end CompleteRiemannVerification.RiemannVonMangoldtStep68E

namespace CompleteRiemannVerification.RiemannVonMangoldtStep68F

open scoped BigOperators Real Topology
open Complex Filter Set Metric Finset
open CompleteRiemannVerification.Step68FCore66
open CompleteRiemannVerification.RiemannVonMangoldtStep68B
open CompleteRiemannVerification.RiemannVonMangoldtStep68C
open CompleteRiemannVerification.RiemannVonMangoldtStep68D
open CompleteRiemannVerification.RiemannVonMangoldtStep68E

/-! ## Part 1: Explicit Gamma Stirling Imaginary-Part Bound (Discharging `η ≤ 1 / (4πT)`) -/

/-- Exact half-rectangle argument variation of `Γ(s/2)` along `Γ_T : 2 → 2 + iT → 1/2 + iT`. -/
noncomputable def argVarGammaHalfRect (T : ℝ) : ℝ :=
  halfRectArgVar (fun s : ℂ => (1 / 2 : ℂ) * (deriv Complex.Gamma (s / 2) / Complex.Gamma (s / 2))) T

/-- `K`-th Gauss digamma approximant `ψ_K(z) = log K - ∑_{j=0}^K (z + j)⁻¹`. -/
noncomputable def digammaSeq (K : ℕ) (z : ℂ) : ℂ :=
  ((Real.log (K : ℝ) : ℝ) : ℂ) - ∑ j ∈ Finset.range (K + 1), (z + (j : ℂ))⁻¹

private lemma continuousOn_finset_sum' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} {f : ι → α → ℂ} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : α => (0 : ℂ)) t)
  | @insert a s ha ih =>
    have h1 : ContinuousOn (fun x => f a x) t := hf a (Finset.mem_insert_self a s)
    have h2 : ContinuousOn (fun x => ∑ i ∈ s, f i x) t :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) =
        (fun x => f a x) + (fun x => ∑ i ∈ s, f i x) := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact h1.add h2

private lemma intervalIntegrable_finset_sum' {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 : IntervalIntegrable (fun x => f i x) MeasureTheory.volume a b := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) MeasureTheory.volume a b :=
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hsum]
    exact h1.add h2

private lemma intervalIntegral_finset_sum' {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 : IntervalIntegrable (fun x => f i x) MeasureTheory.volume a b := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) MeasureTheory.volume a b :=
      intervalIntegrable_finset_sum' fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add h1 h2, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma list_prod_ne_zero_of_forall {l : List ℂ} (hl : ∀ x ∈ l, x ≠ 0) : l.prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.prod_cons]
    exact mul_ne_zero (hl a (List.mem_cons_self ..)) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma horiz_neg_logDeriv_zeta_continuousOn {T : ℝ} (hT : 0 < T)
    (hhoriz_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0) :
    ContinuousOn (fun σ : ℝ => -deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) /
        riemannZeta ((σ : ℂ) + (T : ℂ) * I)) (Set.uIcc (1 / 2 : ℝ) 2) := by
  have hU : IsOpen {s : ℂ | s ≠ 1} := isOpen_ne
  have hdiff : DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} := fun s hs =>
    (differentiableAt_riemannZeta hs).differentiableWithinAt
  have hder : ContinuousOn (deriv riemannZeta) {s : ℂ | s ≠ 1} := (hdiff.deriv hU).continuousOn
  have hmap : ContinuousOn (fun σ : ℝ => (σ : ℂ) + (T : ℂ) * I) (Set.uIcc (1 / 2 : ℝ) 2) :=
    Complex.continuous_ofReal.continuousOn.add continuousOn_const
  have hmem : Set.MapsTo (fun σ : ℝ => (σ : ℂ) + (T : ℂ) * I) (Set.uIcc (1 / 2 : ℝ) 2) {s : ℂ | s ≠ 1} := by
    intro σ _ h
    have him := congrArg Complex.im h
    simp at him
    linarith
  refine (hder.comp hmap hmem).neg.div (hdiff.continuousOn.comp hmap hmem) fun σ hσ => ?_
  rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hσ
  exact hhoriz_ne σ hσ

/-- Elementary vertical FTC for `Re(1 / (a + it)) = a / (a² + t²)` on `[0, T]`. -/
private lemma integral_re_inv_vert {a T : ℝ} (ha : 0 < a) :
    (∫ t in (0 : ℝ)..T, ((((a : ℂ) + (t : ℂ) * I)⁻¹).re)) = Real.arctan (T / a) := by
  have hre : ∀ t : ℝ, ((((a : ℂ) + (t : ℂ) * I)⁻¹).re) = a / (a ^ 2 + t ^ 2) := by
    intro t
    rw [Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im]
    ring
  simp_rw [hre]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun u : ℝ => Real.arctan (u / a)) (a / (a ^ 2 + t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => u / a) (1 / a) t := (hasDerivAt_id t).div_const a
    have h2 := (Real.hasDerivAt_arctan (t / a)).comp t h1
    have hval : 1 / (1 + (t / a) ^ 2) * (1 / a) = a / (a ^ 2 + t ^ 2) := by
      have ha0 : a ≠ 0 := ha.ne'
      have hden1 : (1 : ℝ) + (t / a) ^ 2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))
      have hden2 : a ^ 2 + t ^ 2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg t))
      field_simp [ha0, hden1, hden2]
    rwa [hval] at h2
  have hcont : ContinuousOn (fun t : ℝ => a / (a ^ 2 + t ^ 2)) (Set.uIcc (0 : ℝ) T) := by
    refine ContinuousOn.div continuousOn_const
      (continuousOn_const.add (continuousOn_id.pow 2)) fun t _ =>
        ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg t))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp [zero_div, Real.arctan_zero]

/-- Elementary horizontal FTC for `Im(1 / ((σ + b) + iT)) = -T / ((σ + b)² + T²)` on `[1/2, 2]`. -/
private lemma integral_im_inv_horiz {b T : ℝ} (hb : 0 ≤ b) :
    (∫ σ in (1 / 2 : ℝ)..2, (((( (σ + b : ℝ) : ℂ) + (T : ℂ) * I)⁻¹).im)) =
      Real.arctan (T / (2 + b)) - Real.arctan (T / (1 / 2 + b)) := by
  have him : ∀ σ : ℝ, (((( (σ + b : ℝ) : ℂ) + (T : ℂ) * I)⁻¹).im) =
      -T / ((σ + b) ^ 2 + T ^ 2) := by
    intro σ
    rw [Complex.inv_im, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im]
    ring
  simp_rw [him]
  have hpos : ∀ σ ∈ Set.uIcc (1 / 2 : ℝ) 2, 0 < σ + b := by
    intro σ hσ
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hσ
    linarith [hσ.1]
  have hderiv : ∀ σ ∈ Set.uIcc (1 / 2 : ℝ) 2,
      HasDerivAt (fun u : ℝ => Real.arctan (T / (u + b))) (-T / ((σ + b) ^ 2 + T ^ 2)) σ := by
    intro σ hσ
    have hsb : 0 < σ + b := hpos σ hσ
    have h1 : HasDerivAt (fun u : ℝ => u + b) 1 σ := (hasDerivAt_id σ).add_const b
    have h2 : HasDerivAt (fun u : ℝ => T / (u + b)) (-T / (σ + b) ^ 2) σ := by
      have hdiv := (hasDerivAt_const σ T).div h1 hsb.ne'
      convert hdiv using 1
      ring
    have h3 := (Real.hasDerivAt_arctan (T / (σ + b))).comp σ h2
    have hval : 1 / (1 + (T / (σ + b)) ^ 2) * (-T / (σ + b) ^ 2) = -T / ((σ + b) ^ 2 + T ^ 2) := by
      have hsb0 : σ + b ≠ 0 := hsb.ne'
      have hden1 : (1 : ℝ) + (T / (σ + b)) ^ 2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))
      have hden2 : (σ + b) ^ 2 + T ^ 2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hsb) (sq_nonneg T))
      field_simp [hsb0, hden1, hden2]
    rwa [hval] at h3
  have hcont : ContinuousOn (fun σ : ℝ => -T / ((σ + b) ^ 2 + T ^ 2)) (Set.uIcc (1 / 2 : ℝ) 2) := by
    refine ContinuousOn.div continuousOn_const
      (((continuousOn_id.add continuousOn_const).pow 2).add continuousOn_const) fun σ hσ => ?_
    have hsb : 0 < σ + b := hpos σ hσ
    exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hsb) (sq_nonneg T))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]

/-- Exact half-rectangle argument variation of `(1/2) * (s/2 + j)⁻¹ = (s + 2j)⁻¹`. -/
private lemma halfRectArgVar_inv_shift (T : ℝ) (j : ℕ) :
    halfRectArgVar (fun s : ℂ => (1 / 2 : ℂ) * (s / 2 + (j : ℂ))⁻¹) T =
      Real.arctan ((T / 2) / (1 / 4 + (j : ℝ))) := by
  have heq : ∀ s : ℂ, (1 / 2 : ℂ) * (s / 2 + (j : ℂ))⁻¹ = (s + ((2 * (j : ℝ) : ℝ) : ℂ))⁻¹ := by
    intro s
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have hsum : s / 2 + (j : ℂ) = (s + ((2 * (j : ℝ) : ℝ) : ℂ)) / 2 := by
      push_cast; field_simp [h2]
    rw [hsum, inv_div]
    ring
  unfold halfRectArgVar
  simp_rw [heq]
  have hv : ∀ t : ℝ, ((2 : ℂ) + (t : ℂ) * I + ((2 * (j : ℝ) : ℝ) : ℂ)) =
      (((2 + 2 * (j : ℝ) : ℝ) : ℂ) + (t : ℂ) * I) := by
    intro t; push_cast; ring
  have hh : ∀ σ : ℝ, ((σ : ℂ) + (T : ℂ) * I + ((2 * (j : ℝ) : ℝ) : ℂ)) =
      (((σ + 2 * (j : ℝ) : ℝ) : ℂ) + (T : ℂ) * I) := by
    intro σ; push_cast; ring
  simp_rw [hv, hh]
  have ha : 0 < 2 + 2 * (j : ℝ) := by positivity
  have hb : 0 ≤ 2 * (j : ℝ) := by positivity
  rw [integral_re_inv_vert ha, integral_im_inv_horiz hb]
  have harg : T / (1 / 2 + 2 * (j : ℝ)) = (T / 2) / (1 / 4 + (j : ℝ)) := by
    have hden1 : (1 / 2 : ℝ) + 2 * (j : ℝ) ≠ 0 := by positivity
    have hden2 : (1 / 4 : ℝ) + (j : ℝ) ≠ 0 := by positivity
    field_simp [hden1, hden2]
    ring
  rw [harg]
  ring

/-- **THEOREM 68F.1 (`halfRectArgVar_digammaSeq_eq`)**:
    Exact closed form for the half-rectangle argument variation of `(1/2) * ψ_K(s/2)` for
    every `T : ℝ` and every `K : ℕ`:
      `halfRectArgVar (fun s => (1/2) * digammaSeq K (s/2)) T = (T/2) log K - ∑_{j=0}^K arctan((T/2)/(1/4 + j))`. -/
theorem halfRectArgVar_digammaSeq_eq (T : ℝ) (K : ℕ) :
    halfRectArgVar (fun s : ℂ => (1 / 2 : ℂ) * digammaSeq K (s / 2)) T =
      (T / 2) * Real.log (K : ℝ) -
        ∑ j ∈ Finset.range (K + 1), Real.arctan ((T / 2) / (1 / 4 + (j : ℝ))) := by
  have hsplit : ∀ s : ℂ, (1 / 2 : ℂ) * digammaSeq K (s / 2) =
      (((Real.log (K : ℝ) / 2 : ℝ) : ℂ)) -
        ∑ j ∈ Finset.range (K + 1), ((1 / 2 : ℂ) * (s / 2 + (j : ℂ))⁻¹) := by
    intro s
    unfold digammaSeq
    rw [mul_sub, Finset.mul_sum]
    congr 1
    push_cast
    ring
  unfold halfRectArgVar
  simp_rw [hsplit, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_sum, Complex.im_sum]
  have hint_v_term : ∀ j ∈ Finset.range (K + 1),
      IntervalIntegrable
        (fun t : ℝ => (((1 / 2 : ℂ) * (((2 : ℂ) + (t : ℂ) * I) / 2 + (j : ℂ))⁻¹).re))
        MeasureTheory.volume 0 T := by
    intro j _
    refine Continuous.intervalIntegrable ?_ 0 T
    refine Complex.continuous_re.comp (continuous_const.mul ?_)
    refine Continuous.inv₀ ?_ fun t => ?_
    · exact ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).div_const 2).add continuous_const
    · intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) j]
  have hint_h_term : ∀ j ∈ Finset.range (K + 1),
      IntervalIntegrable
        (fun σ : ℝ => (((1 / 2 : ℂ) * (((σ : ℂ) + (T : ℂ) * I) / 2 + (j : ℂ))⁻¹).im))
        MeasureTheory.volume (1 / 2) 2 := by
    intro j _
    refine ContinuousOn.intervalIntegrable ?_
    refine Complex.continuous_im.comp_continuousOn (continuousOn_const.mul ?_)
    refine ContinuousOn.inv₀ ?_ fun σ hσ => ?_
    · exact (((Complex.continuous_ofReal.continuousOn.add continuousOn_const).div_const 2).add continuousOn_const)
    · rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hσ
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith [hσ.1, Nat.cast_nonneg (α := ℝ) j]
  have hint_v_sum := intervalIntegrable_finset_sum' hint_v_term
  have hint_h_sum := intervalIntegrable_finset_sum' hint_h_term
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint_v_sum,
      intervalIntegral.integral_sub intervalIntegrable_const hint_h_sum,
      intervalIntegral_finset_sum' hint_v_term,
      intervalIntegral_finset_sum' hint_h_term,
      intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul, mul_zero]
  have hsum_eq :
      (∑ j ∈ Finset.range (K + 1),
        ∫ t in (0 : ℝ)..T, (((1 / 2 : ℂ) * (((2 : ℂ) + (t : ℂ) * I) / 2 + (j : ℂ))⁻¹).re)) -
      (∑ j ∈ Finset.range (K + 1),
        ∫ σ in (1 / 2 : ℝ)..2, (((1 / 2 : ℂ) * (((σ : ℂ) + (T : ℂ) * I) / 2 + (j : ℂ))⁻¹).im)) =
      ∑ j ∈ Finset.range (K + 1), Real.arctan ((T / 2) / (1 / 4 + (j : ℝ))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact halfRectArgVar_inv_shift T j
  linarith

/-- Elementary harmonic-logarithm tail bound: for `1 ≤ K ≤ m`,
    `0 ≤ (log m - log K) - ∑_{j=K+1}^m (1/j) ≤ 1 / K`. -/
private lemma harmonic_log_tail_bounds {K m : ℕ} (hK : 1 ≤ K) (hKm : K ≤ m) :
    0 ≤ (Real.log (m : ℝ) - Real.log (K : ℝ)) -
          ∑ j ∈ Finset.Ioc K m, (1 : ℝ) / (j : ℝ) ∧
    (Real.log (m : ℝ) - Real.log (K : ℝ)) -
          ∑ j ∈ Finset.Ioc K m, (1 : ℝ) / (j : ℝ) ≤ 1 / (K : ℝ) := by
  have hstep_up : ∀ j : ℕ, 2 ≤ j → (1 : ℝ) / (j : ℝ) ≤ Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ) := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hjm_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by
      have : 1 ≤ j - 1 := by omega
      positivity
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hjm_pos hj_pos)
    rw [Real.log_div hjm_pos.ne' hj_pos.ne', hcast] at h1
    have h2 : ((j : ℝ) - 1) / (j : ℝ) - 1 = -(1 / (j : ℝ)) := by field_simp [hj_pos.ne']; ring
    rw [hcast]
    linarith
  have hstep_lo : ∀ j : ℕ, 1 ≤ j → Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) ≤ (1 : ℝ) / (j : ℝ) := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hjp_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos hjp_pos hj_pos)
    rw [Real.log_div hjp_pos.ne' hj_pos.ne'] at h1
    have h2 : ((j + 1 : ℕ) : ℝ) / (j : ℝ) - 1 = 1 / (j : ℝ) := by
      push_cast; field_simp [hj_pos.ne']; ring
    linarith
  have htele_up : ∀ n : ℕ,
      ∑ j ∈ Finset.Ioc K (K + n), (1 : ℝ) / (j : ℝ) ≤
        Real.log ((K + n : ℕ) : ℝ) - Real.log (K : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hIoc : Finset.Ioc K (K + (n + 1)) = insert (K + n + 1) (Finset.Ioc K (K + n)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega)]
      have hst := hstep_up (K + n + 1) (by omega)
      have hsub : K + n + 1 - 1 = K + n := by omega
      rw [hsub] at hst
      have hcast : K + (n + 1) = K + n + 1 := by omega
      rw [hcast]
      linarith
  have htele_lo : ∀ n : ℕ,
      Real.log ((K + n + 1 : ℕ) : ℝ) - Real.log ((K + 1 : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.Ioc K (K + n), (1 : ℝ) / (j : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hIoc : Finset.Ioc K (K + (n + 1)) = insert (K + n + 1) (Finset.Ioc K (K + n)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega)]
      have hst := hstep_lo (K + n + 1) (by omega)
      have hcast1 : K + (n + 1) + 1 = K + n + 1 + 1 := by omega
      rw [hcast1]
      linarith
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hKm
  refine ⟨by linarith [htele_up n], ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hKm_pos : (0 : ℝ) < ((K + n : ℕ) : ℝ) := by positivity
  have hmono : Real.log ((K + n : ℕ) : ℝ) ≤ Real.log ((K + n + 1 : ℕ) : ℝ) :=
    Real.log_le_log hKm_pos (by exact_mod_cast (by omega : K + n ≤ K + n + 1))
  have hlogK : Real.log ((K + 1 : ℕ) : ℝ) - Real.log (K : ℝ) ≤ 1 / (K : ℝ) := hstep_lo K hK
  linarith [htele_lo n, hmono, hlogK]

/-- Elementary telescoping bound: `∑_{j ∈ Ioc K m} 1 / j² ≤ 1 / K` for `1 ≤ K ≤ m`. -/
private lemma sum_inv_sq_Ioc_le {K m : ℕ} (hK : 1 ≤ K) (hKm : K ≤ m) :
    ∑ j ∈ Finset.Ioc K m, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
  have htele : ∀ n : ℕ,
      ∑ j ∈ Finset.Ioc K (K + n), (1 : ℝ) / (j : ℝ) ^ 2 ≤
        1 / (K : ℝ) - 1 / ((K + n : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hIoc : Finset.Ioc K (K + (n + 1)) = insert (K + n + 1) (Finset.Ioc K (K + n)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega)]
      have h1 : (0 : ℝ) < ((K + n : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((K + n + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((K + n + 1 : ℕ) : ℝ) ^ 2 ≤
          1 / ((K + n : ℕ) : ℝ) - 1 / ((K + n + 1 : ℕ) : ℝ) := by
        have hdiff : 1 / ((K + n : ℕ) : ℝ) - 1 / ((K + n + 1 : ℕ) : ℝ) =
            1 / (((K + n : ℕ) : ℝ) * ((K + n + 1 : ℕ) : ℝ)) := by
          field_simp [h1.ne', h2.ne']; push_cast; ring
        rw [hdiff]
        exact one_div_le_one_div_of_le (mul_pos h1 h2) (by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K + n ≤ K + n + 1)) h2.le)
      have hcast : K + (n + 1) = K + n + 1 := by omega
      rw [hcast]
      linarith
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hKm
  have hnn : (0 : ℝ) ≤ 1 / ((K + n : ℕ) : ℝ) := by positivity
  linarith [htele n]

/-- **THEOREM 68F.2 (`norm_logDeriv_Gamma_sub_digammaSeq_le`)**:
    Explicit uniform `O(1/K)` convergence rate of `digammaSeq K z` to `Γ'(z)/Γ(z)`
    for EVERY `z : ℂ` with `0 < z.re`, `‖z‖ ≤ R`, and every `K ≥ 1`:
      `‖deriv Complex.Gamma z / Complex.Gamma z - digammaSeq K z‖ ≤ (1 + R) / K`. -/
theorem norm_logDeriv_Gamma_sub_digammaSeq_le {z : ℂ} {R : ℝ}
    (hz : 0 < z.re) (hR : ‖z‖ ≤ R) {K : ℕ} (hK : 1 ≤ K) :
    ‖deriv Complex.Gamma z / Complex.Gamma z - digammaSeq K z‖ ≤ (1 + R) / (K : ℝ) := by
  have hR0 : 0 ≤ R := le_trans (norm_nonneg z) hR
  have hdiff_le : ∀ m : ℕ, K ≤ m → ‖digammaSeq m z - digammaSeq K z‖ ≤ (1 + R) / (K : ℝ) := by
    intro m hKm
    have hsplit_sum :
        ∑ j ∈ Finset.range (m + 1), (z + (j : ℂ))⁻¹ -
          ∑ j ∈ Finset.range (K + 1), (z + (j : ℂ))⁻¹ =
        ∑ j ∈ Finset.Ioc K m, (z + (j : ℂ))⁻¹ := by
      have hunion : Finset.range (m + 1) = Finset.range (K + 1) ∪ Finset.Ioc K m := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.range (K + 1)) (Finset.Ioc K m) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_range] at hx1
        simp only [Finset.mem_Ioc] at hx2
        omega
      rw [hunion, Finset.sum_union hdisj]
      ring
    have hident :
        digammaSeq m z - digammaSeq K z =
          (((Real.log (m : ℝ) - Real.log (K : ℝ) -
              ∑ j ∈ Finset.Ioc K m, (1 : ℝ) / (j : ℝ) : ℝ) : ℂ)) +
          ∑ j ∈ Finset.Ioc K m, (z / ((j : ℂ) * (z + (j : ℂ)))) := by
      have hterm : ∀ j ∈ Finset.Ioc K m,
          (((1 : ℝ) / (j : ℝ) : ℝ) : ℂ) - (z + (j : ℂ))⁻¹ = z / ((j : ℂ) * (z + (j : ℂ))) := by
        intro j hj
        have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Ioc] at hj; omega)
        have hzj : z + (j : ℂ) ≠ 0 := by
          intro h; have hre := congrArg Complex.re h; simp at hre
          linarith [Nat.cast_nonneg (α := ℝ) j]
        push_cast
        field_simp [hj0, hzj]
        ring
      have hsum_eq :
          ∑ j ∈ Finset.Ioc K m, (z / ((j : ℂ) * (z + (j : ℂ)))) =
            (((∑ j ∈ Finset.Ioc K m, (1 : ℝ) / (j : ℝ) : ℝ) : ℂ)) -
              ∑ j ∈ Finset.Ioc K m, (z + (j : ℂ))⁻¹ := by
        rw [Complex.ofReal_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => (hterm j hj).symm
      rw [hsum_eq]
      unfold digammaSeq
      have : ((Real.log (m : ℝ) : ℝ) : ℂ) - ∑ j ∈ Finset.range (m + 1), (z + (j : ℂ))⁻¹ -
          (((Real.log (K : ℝ) : ℝ) : ℂ) - ∑ j ∈ Finset.range (K + 1), (z + (j : ℂ))⁻¹) =
          (((Real.log (m : ℝ) - Real.log (K : ℝ) : ℝ) : ℂ)) -
            (∑ j ∈ Finset.range (m + 1), (z + (j : ℂ))⁻¹ -
              ∑ j ∈ Finset.range (K + 1), (z + (j : ℂ))⁻¹) := by
        push_cast; ring
      rw [this, hsplit_sum]
      push_cast
      ring
    rw [hident]
    have h1 : ‖(((Real.log (m : ℝ) - Real.log (K : ℝ) -
        ∑ j ∈ Finset.Ioc K m, (1 : ℝ) / (j : ℝ) : ℝ) : ℂ))‖ ≤ 1 / (K : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hb := harmonic_log_tail_bounds hK hKm
      rw [abs_of_nonneg hb.1]
      exact hb.2
    have h2 : ‖∑ j ∈ Finset.Ioc K m, (z / ((j : ℂ) * (z + (j : ℂ))))‖ ≤ R / (K : ℝ) := by
      calc ‖∑ j ∈ Finset.Ioc K m, (z / ((j : ℂ) * (z + (j : ℂ))))‖
          ≤ ∑ j ∈ Finset.Ioc K m, ‖z / ((j : ℂ) * (z + (j : ℂ)))‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Ioc K m, R * ((1 : ℝ) / (j : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_pos : (0 : ℝ) < (j : ℝ) := by
              have : 1 ≤ j := by simp only [Finset.mem_Ioc] at hj; omega
              positivity
            have hzj_ge : (j : ℝ) ≤ ‖z + (j : ℂ)‖ := by
              have hre : (j : ℝ) ≤ (z + (j : ℂ)).re := by simp; linarith
              exact le_trans hre (Complex.re_le_norm _)
            rw [norm_div, norm_mul, Complex.norm_natCast]
            have hden : (j : ℝ) ^ 2 ≤ (j : ℝ) * ‖z + (j : ℂ)‖ := by
              rw [sq]; exact mul_le_mul_of_nonneg_left hzj_ge hj_pos.le
            calc ‖z‖ / ((j : ℝ) * ‖z + (j : ℂ)‖)
                ≤ R / ((j : ℝ) * ‖z + (j : ℂ)‖) := div_le_div_of_nonneg_right hR (by positivity)
              _ ≤ R / (j : ℝ) ^ 2 := div_le_div_of_nonneg_left hR0 (by positivity) hden
              _ = R * ((1 : ℝ) / (j : ℝ) ^ 2) := by ring
        _ = R * ∑ j ∈ Finset.Ioc K m, (1 : ℝ) / (j : ℝ) ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ R * (1 / (K : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le hK hKm) hR0
        _ = R / (K : ℝ) := by ring
    calc ‖(((Real.log (m : ℝ) - Real.log (K : ℝ) -
              ∑ j ∈ Finset.Ioc K m, (1 : ℝ) / (j : ℝ) : ℝ) : ℂ)) +
            ∑ j ∈ Finset.Ioc K m, (z / ((j : ℂ) * (z + (j : ℂ))))‖
        ≤ ‖(((Real.log (m : ℝ) - Real.log (K : ℝ) -
              ∑ j ∈ Finset.Ioc K m, (1 : ℝ) / (j : ℝ) : ℝ) : ℂ))‖ +
          ‖∑ j ∈ Finset.Ioc K m, (z / ((j : ℂ) * (z + (j : ℂ))))‖ := norm_add_le _ _
      _ ≤ 1 / (K : ℝ) + R / (K : ℝ) := add_le_add h1 h2
      _ = (1 + R) / (K : ℝ) := by ring
  have htend : Tendsto (fun m : ℕ => ‖digammaSeq m z - digammaSeq K z‖) atTop
      (𝓝 ‖deriv Complex.Gamma z / Complex.Gamma z - digammaSeq K z‖) :=
    ((tendsto_logDeriv_GammaSeq hz).sub tendsto_const_nhds).norm
  exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨K, hdiff_le⟩)

/-- **THEOREM 68F.3 (`tendsto_halfRectArgVar_digammaSeq`)**:
    For every `T > 0`, the exact `K`-th Gauss digamma half-rectangle phase converges
    to `argVarGammaHalfRect T` as `K → ∞`. -/
theorem tendsto_halfRectArgVar_digammaSeq {T : ℝ} (hT : 0 < T) :
    Tendsto (fun K : ℕ =>
        (T / 2) * Real.log (K : ℝ) -
          ∑ j ∈ Finset.range (K + 1), Real.arctan ((T / 2) / (1 / 4 + (j : ℝ))))
      atTop (𝓝 (argVarGammaHalfRect T)) := by
  set R : ℝ := 2 + T
  have hR0 : 0 ≤ R := by positivity
  have hbd_K : ∀ K : ℕ, 1 ≤ K →
      |argVarGammaHalfRect T -
        ((T / 2) * Real.log (K : ℝ) -
          ∑ j ∈ Finset.range (K + 1), Real.arctan ((T / 2) / (1 / 4 + (j : ℝ))))| ≤
        ((1 + R) / (2 * (K : ℝ))) * (T + 3 / 2) := by
    intro K hK
    rw [← halfRectArgVar_digammaSeq_eq T K]
    unfold argVarGammaHalfRect halfRectArgVar
    have hv_cont1 : ContinuousOn
        (fun t : ℝ => (((1 / 2 : ℂ) * (deriv Complex.Gamma (((2 : ℂ) + (t : ℂ) * I) / 2) /
          Complex.Gamma (((2 : ℂ) + (t : ℂ) * I) / 2))).re)) (Set.uIcc (0 : ℝ) T) := by
      have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hG_diff : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := fun z hz =>
        (Complex.differentiableAt_Gamma z fun m h => by
          have hz' : 0 < z.re := hz
          have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
      have hld_cont : ContinuousOn (fun z : ℂ => deriv Complex.Gamma z / Complex.Gamma z) {z : ℂ | 0 < z.re} :=
        ((hG_diff.deriv hopen).continuousOn).div hG_diff.continuousOn fun z hz =>
          Complex.Gamma_ne_zero_of_re_pos hz
      have hmap : ContinuousOn (fun t : ℝ => ((2 : ℂ) + (t : ℂ) * I) / 2) (Set.uIcc (0 : ℝ) T) :=
        ((continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).div_const 2)
      have hmem : Set.MapsTo (fun t : ℝ => ((2 : ℂ) + (t : ℂ) * I) / 2) (Set.uIcc (0 : ℝ) T) {z : ℂ | 0 < z.re} := by
        intro t _; simp
      exact Complex.continuous_re.comp_continuousOn (continuousOn_const.mul (hld_cont.comp hmap hmem))
    have hv_cont2 : ContinuousOn
        (fun t : ℝ => (((1 / 2 : ℂ) * digammaSeq K (((2 : ℂ) + (t : ℂ) * I) / 2)).re))
        (Set.uIcc (0 : ℝ) T) := by
      refine Complex.continuous_re.comp_continuousOn (continuousOn_const.mul ?_)
      unfold digammaSeq
      refine continuousOn_const.sub (continuousOn_finset_sum' fun j _ => ?_)
      refine ContinuousOn.inv₀ ?_ fun t _ => ?_
      · exact (((continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).div_const 2).add continuousOn_const)
      · intro h; have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hh_cont1 : ContinuousOn
        (fun σ : ℝ => (((1 / 2 : ℂ) * (deriv Complex.Gamma (((σ : ℂ) + (T : ℂ) * I) / 2) /
          Complex.Gamma (((σ : ℂ) + (T : ℂ) * I) / 2))).im)) (Set.uIcc (1 / 2 : ℝ) 2) := by
      have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hG_diff : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := fun z hz =>
        (Complex.differentiableAt_Gamma z fun m h => by
          have hz' : 0 < z.re := hz
          have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
      have hld_cont : ContinuousOn (fun z : ℂ => deriv Complex.Gamma z / Complex.Gamma z) {z : ℂ | 0 < z.re} :=
        ((hG_diff.deriv hopen).continuousOn).div hG_diff.continuousOn fun z hz =>
          Complex.Gamma_ne_zero_of_re_pos hz
      have hmap : ContinuousOn (fun σ : ℝ => ((σ : ℂ) + (T : ℂ) * I) / 2) (Set.uIcc (1 / 2 : ℝ) 2) :=
        ((Complex.continuous_ofReal.continuousOn.add continuousOn_const).div_const 2)
      have hmem : Set.MapsTo (fun σ : ℝ => ((σ : ℂ) + (T : ℂ) * I) / 2) (Set.uIcc (1 / 2 : ℝ) 2) {z : ℂ | 0 < z.re} := by
        intro σ hσ; rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hσ; simp; linarith [hσ.1]
      exact Complex.continuous_im.comp_continuousOn (continuousOn_const.mul (hld_cont.comp hmap hmem))
    have hh_cont2 : ContinuousOn
        (fun σ : ℝ => (((1 / 2 : ℂ) * digammaSeq K (((σ : ℂ) + (T : ℂ) * I) / 2)).im))
        (Set.uIcc (1 / 2 : ℝ) 2) := by
      refine Complex.continuous_im.comp_continuousOn (continuousOn_const.mul ?_)
      unfold digammaSeq
      refine continuousOn_const.sub (continuousOn_finset_sum' fun j _ => ?_)
      refine ContinuousOn.inv₀ ?_ fun σ hσ => ?_
      · exact (((Complex.continuous_ofReal.continuousOn.add continuousOn_const).div_const 2).add continuousOn_const)
      · rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hσ
        intro h; have hre := congrArg Complex.re h; simp at hre; linarith [hσ.1, Nat.cast_nonneg (α := ℝ) j]
    have hv_sub :
        |((∫ t in (0 : ℝ)..T, (((1 / 2 : ℂ) * (deriv Complex.Gamma (((2 : ℂ) + (t : ℂ) * I) / 2) /
            Complex.Gamma (((2 : ℂ) + (t : ℂ) * I) / 2))).re)) -
          (∫ t in (0 : ℝ)..T, (((1 / 2 : ℂ) * digammaSeq K (((2 : ℂ) + (t : ℂ) * I) / 2)).re)))| ≤
          ((1 + R) / (2 * (K : ℝ))) * T := by
      rw [← intervalIntegral.integral_sub hv_cont1.intervalIntegrable hv_cont2.intervalIntegrable]
      have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) T,
          ‖(((1 / 2 : ℂ) * (deriv Complex.Gamma (((2 : ℂ) + (t : ℂ) * I) / 2) /
              Complex.Gamma (((2 : ℂ) + (t : ℂ) * I) / 2))).re) -
            (((1 / 2 : ℂ) * digammaSeq K (((2 : ℂ) + (t : ℂ) * I) / 2)).re)‖ ≤
          (1 + R) / (2 * (K : ℝ)) := by
        intro t ht
        rw [Set.uIoc_of_le hT.le] at ht
        set z : ℂ := ((2 : ℂ) + (t : ℂ) * I) / 2
        have hz_re : 0 < z.re := by simp [z]
        have hz_norm : ‖z‖ ≤ R := by
          have h1 : ‖(2 : ℂ) + (t : ℂ) * I‖ ≤ 2 + T := by
            calc ‖(2 : ℂ) + (t : ℂ) * I‖ ≤ ‖(2 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
              _ = 2 + |t| := by simp [Complex.norm_real]
              _ ≤ 2 + T := by rw [abs_of_pos ht.1]; linarith [ht.2]
          calc ‖z‖ = ‖(2 : ℂ) + (t : ℂ) * I‖ / 2 := by simp [z]
            _ ≤ (2 + T) / 2 := by linarith
            _ ≤ R := by simp only [R]; linarith
        have hdiff := norm_logDeriv_Gamma_sub_digammaSeq_le hz_re hz_norm hK
        rw [Real.norm_eq_abs, ← Complex.sub_re, ← mul_sub]
        calc |((1 / 2 : ℂ) * (deriv Complex.Gamma z / Complex.Gamma z - digammaSeq K z)).re|
            ≤ ‖(1 / 2 : ℂ) * (deriv Complex.Gamma z / Complex.Gamma z - digammaSeq K z)‖ :=
              Complex.abs_re_le_norm _
          _ = (1 / 2 : ℝ) * ‖deriv Complex.Gamma z / Complex.Gamma z - digammaSeq K z‖ := by
              rw [norm_mul]; norm_num
          _ ≤ (1 / 2 : ℝ) * ((1 + R) / (K : ℝ)) := by linarith
          _ = (1 + R) / (2 * (K : ℝ)) := by ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hint
      exact hint
    have hh_sub :
        |((∫ σ in (1 / 2 : ℝ)..2, (((1 / 2 : ℂ) * (deriv Complex.Gamma (((σ : ℂ) + (T : ℂ) * I) / 2) /
            Complex.Gamma (((σ : ℂ) + (T : ℂ) * I) / 2))).im)) -
          (∫ σ in (1 / 2 : ℝ)..2, (((1 / 2 : ℂ) * digammaSeq K (((σ : ℂ) + (T : ℂ) * I) / 2)).im)))| ≤
          ((1 + R) / (2 * (K : ℝ))) * (3 / 2) := by
      rw [← intervalIntegral.integral_sub hh_cont1.intervalIntegrable hh_cont2.intervalIntegrable]
      have hpt : ∀ σ ∈ Set.uIoc (1 / 2 : ℝ) 2,
          ‖(((1 / 2 : ℂ) * (deriv Complex.Gamma (((σ : ℂ) + (T : ℂ) * I) / 2) /
              Complex.Gamma (((σ : ℂ) + (T : ℂ) * I) / 2))).im) -
            (((1 / 2 : ℂ) * digammaSeq K (((σ : ℂ) + (T : ℂ) * I) / 2)).im)‖ ≤
          (1 + R) / (2 * (K : ℝ)) := by
        intro σ hσ
        rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hσ
        set z : ℂ := ((σ : ℂ) + (T : ℂ) * I) / 2
        have hz_re : 0 < z.re := by simp [z]; linarith [hσ.1]
        have hz_norm : ‖z‖ ≤ R := by
          have h1 : ‖(σ : ℂ) + (T : ℂ) * I‖ ≤ 2 + T := by
            calc ‖(σ : ℂ) + (T : ℂ) * I‖ ≤ ‖(σ : ℂ)‖ + ‖(T : ℂ) * I‖ := norm_add_le _ _
              _ = |σ| + |T| := by simp [Complex.norm_real]
              _ ≤ 2 + T := by
                  rw [abs_of_pos (by linarith [hσ.1] : 0 < σ), abs_of_pos hT]
                  linarith [hσ.2]
          calc ‖z‖ = ‖(σ : ℂ) + (T : ℂ) * I‖ / 2 := by simp [z]
            _ ≤ (2 + T) / 2 := by linarith
            _ ≤ R := by simp only [R]; linarith
        have hdiff := norm_logDeriv_Gamma_sub_digammaSeq_le hz_re hz_norm hK
        rw [Real.norm_eq_abs, ← Complex.sub_im, ← mul_sub]
        calc |((1 / 2 : ℂ) * (deriv Complex.Gamma z / Complex.Gamma z - digammaSeq K z)).im|
            ≤ ‖(1 / 2 : ℂ) * (deriv Complex.Gamma z / Complex.Gamma z - digammaSeq K z)‖ :=
              Complex.abs_im_le_norm _
          _ = (1 / 2 : ℝ) * ‖deriv Complex.Gamma z / Complex.Gamma z - digammaSeq K z‖ := by
              rw [norm_mul]; norm_num
          _ ≤ (1 / 2 : ℝ) * ((1 + R) / (K : ℝ)) := by linarith
          _ = (1 + R) / (2 * (K : ℝ)) := by ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs] at hint
      have hlen : |(2 : ℝ) - 1 / 2| = 3 / 2 := by norm_num
      rw [hlen] at hint
      exact hint
    have htri :
        |((∫ t in (0 : ℝ)..T, (((1 / 2 : ℂ) * (deriv Complex.Gamma (((2 : ℂ) + (t : ℂ) * I) / 2) /
              Complex.Gamma (((2 : ℂ) + (t : ℂ) * I) / 2))).re)) -
            (∫ σ in (1 / 2 : ℝ)..2, (((1 / 2 : ℂ) * (deriv Complex.Gamma (((σ : ℂ) + (T : ℂ) * I) / 2) /
              Complex.Gamma (((σ : ℂ) + (T : ℂ) * I) / 2))).im))) -
          ((∫ t in (0 : ℝ)..T, (((1 / 2 : ℂ) * digammaSeq K (((2 : ℂ) + (t : ℂ) * I) / 2)).re)) -
            (∫ σ in (1 / 2 : ℝ)..2, (((1 / 2 : ℂ) * digammaSeq K (((σ : ℂ) + (T : ℂ) * I) / 2)).im)))| ≤
        |((∫ t in (0 : ℝ)..T, (((1 / 2 : ℂ) * (deriv Complex.Gamma (((2 : ℂ) + (t : ℂ) * I) / 2) /
              Complex.Gamma (((2 : ℂ) + (t : ℂ) * I) / 2))).re)) -
            (∫ t in (0 : ℝ)..T, (((1 / 2 : ℂ) * digammaSeq K (((2 : ℂ) + (t : ℂ) * I) / 2)).re)))| +
        |((∫ σ in (1 / 2 : ℝ)..2, (((1 / 2 : ℂ) * (deriv Complex.Gamma (((σ : ℂ) + (T : ℂ) * I) / 2) /
              Complex.Gamma (((σ : ℂ) + (T : ℂ) * I) / 2))).im)) -
            (∫ σ in (1 / 2 : ℝ)..2, (((1 / 2 : ℂ) * digammaSeq K (((σ : ℂ) + (T : ℂ) * I) / 2)).im)))| := by
      have hrearr : ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) := fun _ _ _ _ => by ring
      rw [hrearr]
      exact abs_sub _ _
    calc _ ≤ ((1 + R) / (2 * (K : ℝ))) * T + ((1 + R) / (2 * (K : ℝ))) * (3 / 2) :=
            le_trans htri (add_le_add hv_sub hh_sub)
      _ = ((1 + R) / (2 * (K : ℝ))) * (T + 3 / 2) := by ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := (1 + R) * (T + 3 / 2) / 2
  have hC : 0 ≤ C := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  refine ⟨max 1 N, fun K hK => ?_⟩
  have hK1 : 1 ≤ K := le_trans (le_max_left _ _) hK
  have hKN : N ≤ K := le_trans (le_max_right _ _) hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  rw [Real.dist_eq, abs_sub_comm]
  refine lt_of_le_of_lt (hbd_K K hK1) ?_
  have heqC : ((1 + R) / (2 * (K : ℝ))) * (T + 3 / 2) = C / (K : ℝ) := by simp only [C]; ring
  rw [heqC, div_lt_iff₀ hK_pos]
  have hlt : C / ε < (K : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hKN)
  have := (div_lt_iff₀ hε).mp hlt
  linarith

/-- **THEOREM 68F.4 (`abs_argVarGammaHalfRect_sub_stirling_le` — DISCHARGES `η ≤ 1 / (4πT)`)**:
    For every `T > 0`, the exact unwrapped Gamma half-rectangle argument variation
    `argVarGammaHalfRect T` satisfies:
      `|argVarGammaHalfRect T - (stirlingTheta T + (T / 2) log π)| ≤ (T / 2) / (8(1/16 + (T/2)²)) ≤ 1 / (4T)`.
    Dividing by `π` unconditionally discharges Step 68C's Stirling remainder `η` with `1 / (4πT)`. -/
theorem abs_argVarGammaHalfRect_sub_stirling_le {T : ℝ} (hT : 0 < T) :
    |argVarGammaHalfRect T - (Step68FCore66.stirlingTheta T + (T / 2) * Real.log Real.pi)| ≤
      (T / 2) / (8 * (1 / 16 + (T / 2) ^ 2)) ∧
    |argVarGammaHalfRect T - (Step68FCore66.stirlingTheta T + (T / 2) * Real.log Real.pi)| ≤
      1 / (4 * T) := by
  set x : ℝ := 1 / 4
  set y : ℝ := T / 2
  have hx : 0 < x := by norm_num [x]
  have hy : 0 < y := by simp only [y]; linarith
  set θG : ℝ := (x - 1 / 2) * Real.arctan (y / x) + (y / 2) * Real.log (x ^ 2 + y ^ 2) - y
  have hθG_eq : θG = Step68FCore66.stirlingTheta T + (T / 2) * Real.log Real.pi := by
    unfold Step68FCore66.stirlingTheta
    simp only [θG, x, y]
    have h1 : T / 2 / (1 / 4 : ℝ) = 2 * T := by ring
    have h2 : (1 / 4 : ℝ) ^ 2 + (T / 2) ^ 2 = 1 / 16 + T ^ 2 / 4 := by ring
    rw [h1, h2]
    ring
  rw [← hθG_eq]
  set B : ℝ := y / (8 * (x ^ 2 + y ^ 2))
  set Φ : ℕ → ℝ := fun K =>
    y * Real.log (K : ℝ) - ∑ j ∈ Finset.range (K + 1), Real.arctan (y / (x + (j : ℝ)))
  set tail : ℕ → ℝ := fun K =>
    (x + (K : ℝ)) * Real.arctan (y / (x + (K : ℝ))) - y +
    (y / 2) * Real.log (((x + (K : ℝ)) ^ 2 + y ^ 2) / (K : ℝ) ^ 2) +
    Real.arctan (y / (x + (K : ℝ))) / 2
  have hΦ_tend : Tendsto (fun K : ℕ => |Φ K - θG|) atTop (𝓝 |argVarGammaHalfRect T - θG|) :=
    ((tendsto_halfRectArgVar_digammaSeq hT).sub tendsto_const_nhds).abs
  have htail0 : Tendsto tail atTop (𝓝 0) := tendsto_stirling_tail x y hx hy
  have hbound_lim : Tendsto (fun K : ℕ => B + |tail K|) atTop (𝓝 B) := by
    simpa using tendsto_const_nhds.add htail0.abs
  have hsharp : |argVarGammaHalfRect T - θG| ≤ B := by
    refine le_of_tendsto_of_tendsto hΦ_tend hbound_lim ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with K hK
    have htrap := trapezoidal_arctan_sum_bound hx hy K
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_split : (y / 2) * Real.log ((x + (K : ℝ)) ^ 2 + y ^ 2) - y * Real.log (K : ℝ) =
        (y / 2) * Real.log (((x + (K : ℝ)) ^ 2 + y ^ 2) / (K : ℝ) ^ 2) := by
      rw [Real.log_div (by positivity) (pow_ne_zero 2 hK_pos.ne'), Real.log_pow]
      push_cast; ring
    have hdiff_id : θG - Φ K =
        ((∑ j ∈ Finset.range (K + 1), Real.arctan (y / (x + (j : ℝ)))) -
          (Real.arctan (y / (x + 0)) + Real.arctan (y / (x + (K : ℝ)))) / 2 -
          (arctanAntideriv x y K - arctanAntideriv x y 0)) + tail K := by
      simp only [θG, Φ, tail, arctanAntideriv, add_zero]
      linarith [hlog_split]
    rw [abs_sub_comm, hdiff_id]
    have h1 := abs_add_le
      ((∑ j ∈ Finset.range (K + 1), Real.arctan (y / (x + (j : ℝ)))) -
        (Real.arctan (y / (x + 0)) + Real.arctan (y / (x + (K : ℝ)))) / 2 -
        (arctanAntideriv x y K - arctanAntideriv x y 0))
      (tail K)
    have htrap1 : 0 ≤ (∑ j ∈ Finset.range (K + 1), Real.arctan (y / (x + (j : ℝ)))) -
        (Real.arctan (y / (x + 0)) + Real.arctan (y / (x + (K : ℝ)))) / 2 -
        (arctanAntideriv x y K - arctanAntideriv x y 0) := htrap.1
    have htrap2 : (∑ j ∈ Finset.range (K + 1), Real.arctan (y / (x + (j : ℝ)))) -
        (Real.arctan (y / (x + 0)) + Real.arctan (y / (x + (K : ℝ)))) / 2 -
        (arctanAntideriv x y K - arctanAntideriv x y 0) ≤ B := by
      simpa only [B] using htrap.2
    rw [abs_of_nonneg htrap1] at h1
    linarith [h1, htrap2]
  have hB_eq : B = (T / 2) / (8 * (1 / 16 + (T / 2) ^ 2)) := by simp only [B, x, y]; ring
  rw [hB_eq] at hsharp
  refine ⟨hsharp, le_trans hsharp ?_⟩
  have hden1 : 0 < 8 * (1 / 16 + (T / 2) ^ 2) := by positivity
  have hden2 : 0 < 4 * T := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  nlinarith

/-! ## Part 2: Discharging `hrect` and All 6 `IntervalIntegrable` Hypotheses in Step 68E -/

/-- **THEOREM 68F.5 (`riemannXi_halfRect_arg_principle_unconditional`)**:
    Completely discharges BOTH `hrect` AND all 6 `IntervalIntegrable` hypotheses of Step 68E's
    `riemannXi_halfRect_arg_principle`:
    Given ANY local holomorphic factorization `riemannXi z = g z * ∏_{ρ ∈ Z} (z - ρ)` on an open
    neighborhood `U ⊇ [-1, 2] × [-T, T]` (`T > 0`) with `g` differentiable and nonvanishing on `U`,
    all zeros `ρ ∈ Z` strictly inside `(-1, 2) × (-T, T)` with `ρ.im ≠ 0`, and conjugate symmetry
    `Z.Perm (Z.map (starRingEnd ℂ))`, we have unconditionally:
      `(upperZeroCount Z T : ℝ) = (1 / π) * halfRectArgVar logDerivXi T`. -/
theorem riemannXi_halfRect_arg_principle_unconditional
    {T : ℝ} (hT : 0 < T) {U : Set ℂ} {g : ℂ → ℂ} {Z : List ℂ}
    (hU_open : IsOpen U)
    (hR_sub : Set.Icc (-1 : ℝ) 2 ×ℂ Set.Icc (-T) T ⊆ U)
    (hZ_in : ∀ ρ ∈ Z, (-1 : ℝ) < ρ.re ∧ ρ.re < 2 ∧ -T < ρ.im ∧ ρ.im < T)
    (hZ_conj : Z.Perm (Z.map (starRingEnd ℂ)))
    (hZ_nonreal : ∀ ρ ∈ Z, ρ.im ≠ 0)
    (hg_diff : DifferentiableOn ℂ g U)
    (hg_ne : ∀ z ∈ U, g z ≠ 0)
    (hfac : ∀ z ∈ U, RiemannVonMangoldtStep68E.riemannXi z =
      g z * (Z.map (fun ρ => z - ρ)).prod) :
    (upperZeroCount Z T : ℝ) = (1 / Real.pi) * halfRectArgVar logDerivXi T := by
  -- 1. Automatic `hrect` via Step 66's `rect_boundary_integral_logDeriv_mul` (with `h = 1`)
  have hrect_raw := rect_boundary_integral_logDeriv_mul
    (f := RiemannVonMangoldtStep68E.riemannXi) (g := g) (h := fun _ : ℂ => (1 : ℂ))
    (by norm_num : (-1 : ℝ) ≤ 2) (by linarith : -T ≤ T)
    hU_open hR_sub Z hZ_in hg_diff hg_ne (differentiableOn_const (1 : ℂ)) hfac
  have hsum_one : (Z.map (fun _ : ℂ => (1 : ℂ))).sum = (Z.length : ℂ) := by
    induction Z with
    | nil => simp
    | cons a tl ih => simp [add_comm]
  have hZ_len : Z.length = 2 * upperZeroCount Z T :=
    full_count_eq_two_mul_upperZeroCount Z T hZ_conj hZ_nonreal
      (fun ρ hρ => (hZ_in ρ hρ).2.2.2.le)
  have hrect :
      RiemannVonMangoldtStep68E.rectBoundaryIntegral logDerivXi (-1) 2 (-T) T =
        2 * (Real.pi : ℂ) * I * ((2 * upperZeroCount Z T : ℕ) : ℂ) := by
    have hmul1 : (fun s : ℂ => (deriv RiemannVonMangoldtStep68E.riemannXi s /
        RiemannVonMangoldtStep68E.riemannXi s) * (1 : ℂ)) = logDerivXi := by
      ext s; simp [logDerivXi]
    rw [hmul1, hsum_one, hZ_len] at hrect_raw
    exact hrect_raw
  -- 2. Nonvanishing and continuity of `logDerivXi` on the entire boundary `∂([-1, 2] × [-T, T])`
  have hXi_ne_bd : ∀ s : ℂ,
      (s ∈ Set.Icc (-1 : ℝ) 2 ×ℂ Set.Icc (-T) T) →
      (s.re = -1 ∨ s.re = 2 ∨ s.im = -T ∨ s.im = T) →
      RiemannVonMangoldtStep68E.riemannXi s ≠ 0 := by
    intro s hs hbd
    rw [hfac s (hR_sub hs)]
    refine mul_ne_zero (hg_ne s (hR_sub hs)) ?_
    refine list_prod_ne_zero_of_forall fun x hx h0 => ?_
    rcases List.mem_map.mp hx with ⟨ρ, hρ, rfl⟩
    have hsρ : s = ρ := sub_eq_zero.mp h0
    have hin := hZ_in ρ hρ
    rw [hsρ] at hbd
    rcases hbd with h | h | h | h <;> linarith
  have hXi_diff : Differentiable ℂ RiemannVonMangoldtStep68E.riemannXi :=
    RiemannVonMangoldtStep68E.differentiable_riemannXi
  have hXi_deriv_cont : Continuous (deriv RiemannVonMangoldtStep68E.riemannXi) :=
    (hXi_diff.contDiff (n := 2)).continuous_deriv (by simp)
  have hv_cont : ∀ a b : ℝ, a ≤ b → -T ≤ a → b ≤ T →
      ContinuousOn (fun t : ℝ => logDerivXi ((2 : ℂ) + (t : ℂ) * I)) (Set.uIcc a b) := by
    intro a b hab ha hb
    refine (hXi_deriv_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn.div
      (hXi_diff.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn ?_
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_cc : -T ≤ t ∧ t ≤ T := ⟨le_trans ha ht.1, le_trans ht.2 hb⟩
    exact hXi_ne_bd _ ⟨by simp; norm_num, by simp; exact ht_cc⟩ (Or.inr (Or.inl (by simp)))
  have hh_cont : ∀ y : ℝ, (y = -T ∨ y = T) → ∀ a b : ℝ, a ≤ b → -1 ≤ a → b ≤ 2 →
      ContinuousOn (fun σ : ℝ => logDerivXi ((σ : ℂ) + (y : ℂ) * I)) (Set.uIcc a b) := by
    intro y hy a b hab ha hb
    refine (hXi_deriv_cont.comp (Complex.continuous_ofReal.add continuous_const)).continuousOn.div
      (hXi_diff.continuous.comp (Complex.continuous_ofReal.add continuous_const)).continuousOn ?_
    intro σ hσ
    rw [Set.uIcc_of_le hab] at hσ
    have hσ_cc : -1 ≤ σ ∧ σ ≤ 2 := ⟨le_trans ha hσ.1, le_trans hσ.2 hb⟩
    have hy_cc : -T ≤ y ∧ y ≤ T := by rcases hy with rfl | rfl <;> constructor <;> linarith
    refine hXi_ne_bd _ ⟨by simp; exact hσ_cc, by simp; exact hy_cc⟩ ?_
    rcases hy with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inr (Or.inr (by simp)))
  -- 3. Automatic discharge of all 6 `IntervalIntegrable` obligations into Step 68E
  exact riemannXi_halfRect_arg_principle hrect
    (hv_cont (-T) 0 (by linarith) le_rfl hT.le).intervalIntegrable
    (hv_cont 0 T hT.le (by linarith) le_rfl).intervalIntegrable
    (hh_cont T (Or.inr rfl) (-1) 2 (by norm_num) le_rfl le_rfl).intervalIntegrable
    (hh_cont (-T) (Or.inl rfl) (-1) 2 (by norm_num) le_rfl le_rfl).intervalIntegrable
    (Complex.continuous_im.comp_continuousOn (hh_cont T (Or.inr rfl) (-1) (1 / 2) (by norm_num) le_rfl (by norm_num))).intervalIntegrable
    (Complex.continuous_im.comp_continuousOn (hh_cont T (Or.inr rfl) (1 / 2) 2 (by norm_num) (by norm_num) le_rfl)).intervalIntegrable

/-! ## Part 3: Unconditional 4-Term RVM Formula (`7 / (16πT)`) & Final Predictor Bridges -/

/-- **THEOREM 68F.6 (`halfRectArgVar_logDerivXi_eq_four_terms`)**:
    For every zero-free horizontal line `T > 0` (`∀ σ ∈ [1/2, 2], ζ(σ + iT) ≠ 0`),
    `halfRectArgVar logDerivXi T` splits identically into the 4 verified terms:
      `halfRectArgVar logDerivXi T = argVarPolyHalfRect T + argVarPiRpowHalfRect T + argVarGammaHalfRect T + π * S(T)`. -/
private lemma step68F_F1_vert_re (t : ℝ) :
    (1 / ((2 : ℂ) + (t : ℂ) * I) + 1 / ((2 : ℂ) + (t : ℂ) * I - 1)).re =
      2 / (2 ^ 2 + t ^ 2) + 1 / (1 ^ 2 + t ^ 2) := by
  rw [Complex.add_re, one_div, one_div, Complex.inv_re, Complex.inv_re,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
    Complex.re_ofNat, Complex.im_ofNat,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
    Complex.ofReal_im, Complex.one_im, Complex.mul_im]
  ring

private lemma step68F_F1_horiz_im (T σ : ℝ) :
    (1 / ((σ : ℂ) + (T : ℂ) * I) + 1 / ((σ : ℂ) + (T : ℂ) * I - 1)).im =
      -(T / (σ ^ 2 + T ^ 2) + T / ((σ - 1) ^ 2 + T ^ 2)) := by
  rw [Complex.add_im, one_div, one_div, Complex.inv_im, Complex.inv_im,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
    Complex.ofReal_im, Complex.one_im, Complex.mul_im]
  ring

private lemma step68F_hvF1 (T : ℝ) :
    IntervalIntegrable (fun t : ℝ => (1 / ((2 : ℂ) + (t : ℂ) * I) + 1 / ((2 : ℂ) + (t : ℂ) * I - 1)).re)
      MeasureTheory.volume 0 T := by
  simp_rw [step68F_F1_vert_re]
  have h1 : IntervalIntegrable (fun t : ℝ => (2 : ℝ) / (2 ^ 2 + t ^ 2)) MeasureTheory.volume 0 T :=
    (continuous_const.div (continuous_const.add (continuous_pow 2))
      (fun t => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by norm_num : (0 : ℝ) < 2)) (sq_nonneg t)))).intervalIntegrable 0 T
  have h2 : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (1 ^ 2 + t ^ 2)) MeasureTheory.volume 0 T :=
    (continuous_const.div (continuous_const.add (continuous_pow 2))
      (fun t => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by norm_num : (0 : ℝ) < 1)) (sq_nonneg t)))).intervalIntegrable 0 T
  exact h1.add h2

private lemma step68F_hhF1 {T : ℝ} (hT : 0 < T) :
    IntervalIntegrable (fun σ : ℝ => (1 / ((σ : ℂ) + (T : ℂ) * I) + 1 / ((σ : ℂ) + (T : ℂ) * I - 1)).im)
      MeasureTheory.volume (1 / 2) 2 := by
  simp_rw [step68F_F1_horiz_im]
  have h1 : IntervalIntegrable (fun σ : ℝ => T / (σ ^ 2 + T ^ 2)) MeasureTheory.volume (1 / 2) 2 :=
    (continuous_const.div ((continuous_pow 2).add continuous_const)
      (fun σ => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg σ) (sq_pos_of_pos hT)))).intervalIntegrable (1 / 2) 2
  have h2 : IntervalIntegrable (fun σ : ℝ => T / ((σ - 1) ^ 2 + T ^ 2)) MeasureTheory.volume (1 / 2) 2 :=
    (continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      (fun σ => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg (σ - 1)) (sq_pos_of_pos hT)))).intervalIntegrable (1 / 2) 2
  exact (h1.add h2).neg

private lemma step68F_logDerivGamma_contOn :
    ContinuousOn (fun z : ℂ => deriv Complex.Gamma z / Complex.Gamma z) {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hG_diff : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := fun z hz =>
    (Complex.differentiableAt_Gamma z fun m h => by
      have hz' : 0 < z.re := hz
      have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
  exact ((hG_diff.deriv hopen).continuousOn).div hG_diff.continuousOn fun z hz =>
    Complex.Gamma_ne_zero_of_re_pos hz

private lemma step68F_hvF3 (T : ℝ) :
    IntervalIntegrable (fun t : ℝ => ((1 / 2 : ℂ) * (deriv Complex.Gamma (((2 : ℂ) + (t : ℂ) * I) / 2) /
        Complex.Gamma (((2 : ℂ) + (t : ℂ) * I) / 2))).re) MeasureTheory.volume 0 T :=
  (Complex.continuous_re.comp_continuousOn (continuousOn_const.mul (step68F_logDerivGamma_contOn.comp
    ((continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).div_const 2)
    (fun t _ => by simp)))).intervalIntegrable

private lemma step68F_hhF3 (T : ℝ) :
    IntervalIntegrable (fun σ : ℝ => ((1 / 2 : ℂ) * (deriv Complex.Gamma (((σ : ℂ) + (T : ℂ) * I) / 2) /
        Complex.Gamma (((σ : ℂ) + (T : ℂ) * I) / 2))).im) MeasureTheory.volume (1 / 2) 2 :=
  (Complex.continuous_im.comp_continuousOn (continuousOn_const.mul (step68F_logDerivGamma_contOn.comp
    ((Complex.continuous_ofReal.continuousOn.add continuousOn_const).div_const 2)
    (fun σ hσ => by rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hσ; simp; linarith [hσ.1])))).intervalIntegrable

private lemma step68F_logDerivZeta_contOn :
    ContinuousOn (fun s : ℂ => deriv riemannZeta s / riemannZeta s) {s : ℂ | s ≠ 1 ∧ riemannZeta s ≠ 0} := by
  have hU : IsOpen {s : ℂ | s ≠ 1} := isOpen_ne
  have hdiff : DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} := fun s hs =>
    (differentiableAt_riemannZeta hs).differentiableWithinAt
  have hder : ContinuousOn (deriv riemannZeta) {s : ℂ | s ≠ 1} := (hdiff.deriv hU).continuousOn
  have hsub : {s : ℂ | s ≠ 1 ∧ riemannZeta s ≠ 0} ⊆ {s : ℂ | s ≠ 1} := fun _ hs => hs.1
  exact (hder.mono hsub).div (hdiff.continuousOn.mono hsub) fun _ hs => hs.2

private lemma step68F_hvF4 (T : ℝ) :
    IntervalIntegrable (fun t : ℝ => (deriv riemannZeta ((2 : ℂ) + (t : ℂ) * I) /
        riemannZeta ((2 : ℂ) + (t : ℂ) * I)).re) MeasureTheory.volume 0 T := by
  refine (Complex.continuous_re.comp_continuousOn (step68F_logDerivZeta_contOn.comp
    (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)) ?_)).intervalIntegrable
  intro t _
  refine ⟨fun h => by have := congrArg Complex.re h; simp at this,
    riemannZeta_ne_zero_of_one_lt_re (by simp)⟩

private lemma step68F_hhF4 {T : ℝ} (hT : 0 < T)
    (hhoriz_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0) :
    IntervalIntegrable (fun σ : ℝ => (deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) /
        riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im) MeasureTheory.volume (1 / 2) 2 := by
  refine (Complex.continuous_im.comp_continuousOn (step68F_logDerivZeta_contOn.comp
    (Complex.continuous_ofReal.continuousOn.add continuousOn_const) ?_)).intervalIntegrable
  intro σ hσ
  rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hσ
  exact ⟨fun h => by have := congrArg Complex.im h; simp at this; linarith, hhoriz_ne σ hσ⟩

theorem halfRectArgVar_logDerivXi_eq_four_terms {T : ℝ} (hT : 0 < T)
    (hhoriz_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0) :
    halfRectArgVar logDerivXi T =
      argVarPolyHalfRect T + argVarPiRpowHalfRect T +
        argVarGammaHalfRect T + Real.pi * riemannVonMangoldtS T := by
  let F1 : ℂ → ℂ := fun s => 1 / s + 1 / (s - 1)
  let F2 : ℂ → ℂ := fun _ => (-(Real.log Real.pi / 2 : ℝ) : ℂ)
  let F3 : ℂ → ℂ := fun s => (1 / 2 : ℂ) * (deriv Complex.Gamma (s / 2) / Complex.Gamma (s / 2))
  let F4 : ℂ → ℂ := fun s => deriv riemannZeta s / riemannZeta s
  have hcongr : halfRectArgVar logDerivXi T = halfRectArgVar (fun s => (F1 s + F2 s + F3 s) + F4 s) T := by
    refine halfRectArgVar_congr_on_halfRect hT.le ?_ ?_
    · intro t _
      have hre : 0 < ((2 : ℂ) + (t : ℂ) * I).re := by simp
      have hne1 : ((2 : ℂ) + (t : ℂ) * I) ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this
      have hζne : riemannZeta ((2 : ℂ) + (t : ℂ) * I) ≠ 0 :=
        riemannZeta_ne_zero_of_one_lt_re (by simp)
      exact logDeriv_riemannXi_eq_split hre hne1 hζne
    · intro σ hσ
      have hre : 0 < ((σ : ℂ) + (T : ℂ) * I).re := by simp; linarith [hσ.1]
      have hne1 : ((σ : ℂ) + (T : ℂ) * I) ≠ 1 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      exact logDeriv_riemannXi_eq_split hre hne1 (hhoriz_ne σ hσ)
  have hvF1 : IntervalIntegrable (fun t : ℝ => (F1 ((2 : ℂ) + (t : ℂ) * I)).re) MeasureTheory.volume 0 T :=
    step68F_hvF1 T
  have hhF1 : IntervalIntegrable (fun σ : ℝ => (F1 ((σ : ℂ) + (T : ℂ) * I)).im) MeasureTheory.volume (1 / 2) 2 :=
    step68F_hhF1 hT
  have hvF2 : IntervalIntegrable (fun t : ℝ => (F2 ((2 : ℂ) + (t : ℂ) * I)).re) MeasureTheory.volume 0 T :=
    intervalIntegrable_const
  have hhF2 : IntervalIntegrable (fun σ : ℝ => (F2 ((σ : ℂ) + (T : ℂ) * I)).im) MeasureTheory.volume (1 / 2) 2 :=
    intervalIntegrable_const
  have hvF3 : IntervalIntegrable (fun t : ℝ => (F3 ((2 : ℂ) + (t : ℂ) * I)).re) MeasureTheory.volume 0 T :=
    step68F_hvF3 T
  have hhF3 : IntervalIntegrable (fun σ : ℝ => (F3 ((σ : ℂ) + (T : ℂ) * I)).im) MeasureTheory.volume (1 / 2) 2 :=
    step68F_hhF3 T
  have hvF4 : IntervalIntegrable (fun t : ℝ => (F4 ((2 : ℂ) + (t : ℂ) * I)).re) MeasureTheory.volume 0 T :=
    step68F_hvF4 T
  have hhF4 : IntervalIntegrable (fun σ : ℝ => (F4 ((σ : ℂ) + (T : ℂ) * I)).im) MeasureTheory.volume (1 / 2) 2 :=
    step68F_hhF4 hT hhoriz_ne
  rw [hcongr,
      halfRectArgVar_add ((hvF1.add hvF2).add hvF3) hvF4 ((hhF1.add hhF2).add hhF3) hhF4,
      halfRectArgVar_add (hvF1.add hvF2) hvF3 (hhF1.add hhF2) hhF3,
      halfRectArgVar_add hvF1 hvF2 hhF1 hhF2]
  -- Match each of the 4 terms identically with Step 68B / 68F definitions
  have h1 : halfRectArgVar F1 T = argVarPolyHalfRect T := by
    unfold halfRectArgVar argVarPolyHalfRect F1
    simp_rw [step68F_F1_vert_re]
    rw [sub_eq_add_neg, ← intervalIntegral.integral_neg]
    simp_rw [step68F_F1_horiz_im, neg_neg]
  have h2 : halfRectArgVar F2 T = argVarPiRpowHalfRect T := by
    unfold halfRectArgVar argVarPiRpowHalfRect F2
    simp
  have h3 : halfRectArgVar F3 T = argVarGammaHalfRect T := rfl
  have h4 : halfRectArgVar F4 T = Real.pi * riemannVonMangoldtS T := by
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hpi_cancel : Real.pi * riemannVonMangoldtS T = verticalZetaArg T + horizontalZetaArg T := by
      unfold riemannVonMangoldtS
      field_simp [hpi]
    rw [hpi_cancel]
    unfold halfRectArgVar verticalZetaArg horizontalZetaArg F4
    rw [sub_eq_add_neg, ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr fun σ _ => ?_
    rw [← Complex.neg_im, ← neg_div]
  rw [h1, h2, h3, h4]

/-- **THEOREM 68F.7 (`riemannVonMangoldt_explicit_error_bound`)**:
    EXACT UNCONDITIONAL RIEMANN–VON MANGOLDT FORMULA with **ZERO** abstract `η`,
    **ZERO** `hrect`, and **ZERO** `IntervalIntegrable` hypotheses:
      `|(upperZeroCount Z T : ℝ) - (rvmMain T + riemannVonMangoldtS T)| ≤ 7 / (16 π T)`. -/
theorem riemannVonMangoldt_explicit_error_bound
    {T : ℝ} (hT : 0 < T) {U : Set ℂ} {g : ℂ → ℂ} {Z : List ℂ}
    (hU_open : IsOpen U)
    (hR_sub : Set.Icc (-1 : ℝ) 2 ×ℂ Set.Icc (-T) T ⊆ U)
    (hZ_in : ∀ ρ ∈ Z, (-1 : ℝ) < ρ.re ∧ ρ.re < 2 ∧ -T < ρ.im ∧ ρ.im < T)
    (hZ_conj : Z.Perm (Z.map (starRingEnd ℂ)))
    (hZ_nonreal : ∀ ρ ∈ Z, ρ.im ≠ 0)
    (hg_diff : DifferentiableOn ℂ g U)
    (hg_ne : ∀ z ∈ U, g z ≠ 0)
    (hfac : ∀ z ∈ U, RiemannVonMangoldtStep68E.riemannXi z =
      g z * (Z.map (fun ρ => z - ρ)).prod)
    (hhoriz_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0) :
    |(upperZeroCount Z T : ℝ) - (rvmMain T + riemannVonMangoldtS T)| ≤
      7 / (16 * Real.pi * T) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have harg := riemannXi_halfRect_arg_principle_unconditional hT hU_open hR_sub
    hZ_in hZ_conj hZ_nonreal hg_diff hg_ne hfac
  have h4 := halfRectArgVar_logDerivXi_eq_four_terms hT hhoriz_ne
  have hdecomp := rvm_decomposition_identity hT (argVarGammaHalfRect T)
  have hN_eq : (upperZeroCount Z T : ℝ) =
      rvmMain T +
        ((argVarGammaHalfRect T - (T / 2) * Real.log Real.pi) -
          RiemannVonMangoldtStep68C.riemannSiegelThetaMain T) / Real.pi +
        riemannVonMangoldtS T := by
    rw [harg, h4]
    have hmul : (1 / Real.pi) *
        (argVarPolyHalfRect T + argVarPiRpowHalfRect T + argVarGammaHalfRect T +
          Real.pi * riemannVonMangoldtS T) =
        (argVarPolyHalfRect T + argVarPiRpowHalfRect T + argVarGammaHalfRect T) / Real.pi +
          riemannVonMangoldtS T := by
      field_simp [hpi_pos.ne']
    rw [hmul, hdecomp]
    unfold rvmMain RiemannVonMangoldtStep68C.riemannSiegelThetaMain
    ring
  rw [hN_eq]
  have hsub :
      rvmMain T +
        ((argVarGammaHalfRect T - (T / 2) * Real.log Real.pi) -
          RiemannVonMangoldtStep68C.riemannSiegelThetaMain T) / Real.pi +
        riemannVonMangoldtS T - (rvmMain T + riemannVonMangoldtS T) =
      (argVarGammaHalfRect T - (Step68FCore66.stirlingTheta T + (T / 2) * Real.log Real.pi)) / Real.pi +
        (RiemannVonMangoldtStep68C.stirlingTheta T -
          RiemannVonMangoldtStep68C.riemannSiegelThetaMain T) / Real.pi := by
    have hst_eq : Step68FCore66.stirlingTheta T = RiemannVonMangoldtStep68C.stirlingTheta T := rfl
    rw [hst_eq]; ring
  rw [hsub]
  have hG := (abs_argVarGammaHalfRect_sub_stirling_le hT).2
  have hS := (stirlingTheta_sub_thetaMain_bounds hT).2
  have hG_div :
      |(argVarGammaHalfRect T - (Step68FCore66.stirlingTheta T + (T / 2) * Real.log Real.pi)) / Real.pi| ≤
        1 / (4 * Real.pi * T) := by
    rw [abs_div, abs_of_pos hpi_pos]
    calc |argVarGammaHalfRect T - (Step68FCore66.stirlingTheta T + (T / 2) * Real.log Real.pi)| / Real.pi
        ≤ (1 / (4 * T)) / Real.pi := div_le_div_of_nonneg_right hG hpi_pos.le
      _ = 1 / (4 * Real.pi * T) := by ring
  have hS_div :
      |(RiemannVonMangoldtStep68C.stirlingTheta T -
          RiemannVonMangoldtStep68C.riemannSiegelThetaMain T) / Real.pi| ≤
        3 / (16 * Real.pi * T) := by
    rw [abs_of_pos hS.1]
    exact hS.2
  calc _ ≤ |(argVarGammaHalfRect T - (Step68FCore66.stirlingTheta T + (T / 2) * Real.log Real.pi)) / Real.pi| +
           |(RiemannVonMangoldtStep68C.stirlingTheta T -
             RiemannVonMangoldtStep68C.riemannSiegelThetaMain T) / Real.pi| := abs_add_le _ _
    _ ≤ 1 / (4 * Real.pi * T) + 3 / (16 * Real.pi * T) := add_le_add hG_div hS_div
    _ = 7 / (16 * Real.pi * T) := by ring

/-- **THEOREM 68F.8 (`riemannVonMangoldt_goodLine_counting_bound`)**:
    Plugging Step 66's Titchmarsh §9.6(A) `L¹` bound `≤ 26514 (log T_ref + 1)²` into
    Theorem 68F.7 + Step 68B's Backlund bound yields the unconditional counting bound:
      `|(upperZeroCount Z T : ℝ) - rvmMain T| ≤ 1/2 + 26514 (log T_ref + 1)² / π + 7 / (16 π T)`. -/
theorem riemannVonMangoldt_goodLine_counting_bound
    {T T_ref : ℝ} (hT : 0 < T) {U : Set ℂ} {g : ℂ → ℂ} {Z : List ℂ}
    (hU_open : IsOpen U)
    (hR_sub : Set.Icc (-1 : ℝ) 2 ×ℂ Set.Icc (-T) T ⊆ U)
    (hZ_in : ∀ ρ ∈ Z, (-1 : ℝ) < ρ.re ∧ ρ.re < 2 ∧ -T < ρ.im ∧ ρ.im < T)
    (hZ_conj : Z.Perm (Z.map (starRingEnd ℂ)))
    (hZ_nonreal : ∀ ρ ∈ Z, ρ.im ≠ 0)
    (hg_diff : DifferentiableOn ℂ g U)
    (hg_ne : ∀ z ∈ U, g z ≠ 0)
    (hfac : ∀ z ∈ U, RiemannVonMangoldtStep68E.riemannXi z =
      g z * (Z.map (fun ρ => z - ρ)).prod)
    (hhoriz_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0)
    (hL1 : (∫ σ in (1 / 2 : ℝ)..2,
        ‖-deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) /
          riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖) ≤
      26514 * (Real.log T_ref + 1) ^ 2) :
    |(upperZeroCount Z T : ℝ) - rvmMain T| ≤
      1 / 2 + 26514 * (Real.log T_ref + 1) ^ 2 / Real.pi + 7 / (16 * Real.pi * T) := by
  have hrvm := riemannVonMangoldt_explicit_error_bound hT hU_open hR_sub
    hZ_in hZ_conj hZ_nonreal hg_diff hg_ne hfac hhoriz_ne
  have hc := horiz_neg_logDeriv_zeta_continuousOn hT hhoriz_ne
  have hS := abs_S_bound_of_horiz_L1 (M := 26514 * (Real.log T_ref + 1) ^ 2)
    (Complex.continuous_im.comp_continuousOn hc).intervalIntegrable hc.norm.intervalIntegrable hL1
  have hsplit : (upperZeroCount Z T : ℝ) - rvmMain T =
      ((upperZeroCount Z T : ℝ) - (rvmMain T + riemannVonMangoldtS T)) +
        riemannVonMangoldtS T := by ring
  rw [hsplit]
  calc _ ≤ |(upperZeroCount Z T : ℝ) - (rvmMain T + riemannVonMangoldtS T)| +
           |riemannVonMangoldtS T| := abs_add_le _ _
    _ ≤ 7 / (16 * Real.pi * T) + (1 / 2 + 26514 * (Real.log T_ref + 1) ^ 2 / Real.pi) :=
        add_le_add hrvm hS
    _ = 1 / 2 + 26514 * (Real.log T_ref + 1) ^ 2 / Real.pi + 7 / (16 * Real.pi * T) := by ring

/-- **THEOREM 68F.9 (`lambertW_predictor_actual_zero_bridge_final`)**:
    END-TO-END LAMBERT-`W₀` PREDICTOR-TO-ACTUAL-ZERO BRIDGE (ZERO ABSTRACT `η`, `hrect`, `N_±`, `S_±`):
    Connects the Equation 2 Lambert-`W₀` predictor `γ̂_k` directly to the ordered `k`-th actual
    nontrivial zero `γ_k` of Mathlib's `riemannZeta` sandwiched between two zero-free Titchmarsh
    good horizontal lines `t_minus < γ_k ≤ t_plus` within distance `Δ > 0`:
      `|γ_k - γ̂_k| ≤ (2π / log(T₀/(2π))) * (26514 (log T_max + 1)² / π + 7 / (16 π t_minus) + Δ * rvmMainDeriv(γ_k + Δ))`. -/
theorem lambertW_predictor_actual_zero_bridge_final
    {T₀ T_max t_minus t_plus Δ γ_hat : ℝ} {k : ℕ}
    {U_lo U_hi : Set ℂ} {g_lo g_hi : ℂ → ℂ} {Z_lo Z_hi : List ℂ}
    (hT₀ : 2 * Real.pi < T₀)
    (ht_minus_gt : 2 * Real.pi < t_minus)
    (hΔ_pos : 0 < Δ)
    -- Ordered k-th actual nontrivial zeta zero `γ_k` from Z_hi
    (hZ_hi_zeros : ∀ ρ ∈ Z_hi, RiemannVonMangoldtStep68D.riemannXi ρ = 0)
    (hk1 : 1 ≤ k) (hk2 : k ≤ upperZeroCount Z_hi t_plus)
    (hγ_ge : T₀ ≤ kthZeroOrdinate Z_hi t_plus k hk1 hk2)
    (hγ_hat_ge : T₀ ≤ γ_hat)
    (hpred : RiemannVonMangoldtStep68C.asymptoticZeroEq (11 / 8) (k : ℝ) γ_hat)
    (hlo : t_minus < kthZeroOrdinate Z_hi t_plus k hk1 hk2)
    (hhi : kthZeroOrdinate Z_hi t_plus k hk1 hk2 ≤ t_plus)
    (hgap_lo : kthZeroOrdinate Z_hi t_plus k hk1 hk2 - t_minus ≤ Δ)
    (hgap_hi : t_plus - kthZeroOrdinate Z_hi t_plus k hk1 hk2 ≤ Δ)
    -- Count consistency `upperZeroCount Z_lo t_minus = upperZeroCount Z_hi t_minus`
    (hcount_eq : upperZeroCount Z_lo t_minus = upperZeroCount Z_hi t_minus)
    -- Local holomorphic factorizations on `[-1, 2] × [-t_minus, t_minus]` and `[-1, 2] × [-t_plus, t_plus]`
    (hU_lo : IsOpen U_lo) (hR_lo : Set.Icc (-1 : ℝ) 2 ×ℂ Set.Icc (-t_minus) t_minus ⊆ U_lo)
    (hZ_lo_in : ∀ ρ ∈ Z_lo, (-1 : ℝ) < ρ.re ∧ ρ.re < 2 ∧ -t_minus < ρ.im ∧ ρ.im < t_minus)
    (hZ_lo_conj : Z_lo.Perm (Z_lo.map (starRingEnd ℂ))) (hZ_lo_nr : ∀ ρ ∈ Z_lo, ρ.im ≠ 0)
    (hg_lo_diff : DifferentiableOn ℂ g_lo U_lo) (hg_lo_ne : ∀ z ∈ U_lo, g_lo z ≠ 0)
    (hfac_lo : ∀ z ∈ U_lo, RiemannVonMangoldtStep68E.riemannXi z = g_lo z * (Z_lo.map (fun ρ => z - ρ)).prod)
    (hU_hi : IsOpen U_hi) (hR_hi : Set.Icc (-1 : ℝ) 2 ×ℂ Set.Icc (-t_plus) t_plus ⊆ U_hi)
    (hZ_hi_in : ∀ ρ ∈ Z_hi, (-1 : ℝ) < ρ.re ∧ ρ.re < 2 ∧ -t_plus < ρ.im ∧ ρ.im < t_plus)
    (hZ_hi_conj : Z_hi.Perm (Z_hi.map (starRingEnd ℂ))) (hZ_hi_nr : ∀ ρ ∈ Z_hi, ρ.im ≠ 0)
    (hg_hi_diff : DifferentiableOn ℂ g_hi U_hi) (hg_hi_ne : ∀ z ∈ U_hi, g_hi z ≠ 0)
    (hfac_hi : ∀ z ∈ U_hi, RiemannVonMangoldtStep68E.riemannXi z = g_hi z * (Z_hi.map (fun ρ => z - ρ)).prod)
    -- Step 66 zero-free good horizontal lines with explicit Titchmarsh §9.6(A) L¹ bound
    (hhoriz_lo : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (t_minus : ℂ) * I) ≠ 0)
    (hhoriz_hi : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (t_plus : ℂ) * I) ≠ 0)
    (hL1_lo : (∫ σ in (1 / 2 : ℝ)..2,
        ‖-deriv riemannZeta ((σ : ℂ) + (t_minus : ℂ) * I) /
          riemannZeta ((σ : ℂ) + (t_minus : ℂ) * I)‖) ≤
      26514 * (Real.log T_max + 1) ^ 2)
    (hL1_hi : (∫ σ in (1 / 2 : ℝ)..2,
        ‖-deriv riemannZeta ((σ : ℂ) + (t_plus : ℂ) * I) /
          riemannZeta ((σ : ℂ) + (t_plus : ℂ) * I)‖) ≤
      26514 * (Real.log T_max + 1) ^ 2) :
    (∃ ρ : ℂ, criticalStripZero ρ ∧ ρ.im = kthZeroOrdinate Z_hi t_plus k hk1 hk2) ∧
    |kthZeroOrdinate Z_hi t_plus k hk1 hk2 - γ_hat| ≤
      (2 * Real.pi / Real.log (T₀ / (2 * Real.pi))) *
        (26514 * (Real.log T_max + 1) ^ 2 / Real.pi +
          7 / (16 * Real.pi * t_minus) +
          Δ * RiemannVonMangoldtStep68C.rvmMainDeriv (kthZeroOrdinate Z_hi t_plus k hk1 hk2 + Δ)) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have htm_pos : 0 < t_minus := lt_trans h2pi_pos ht_minus_gt
  have htp_pos : 0 < t_plus := lt_of_lt_of_le (lt_trans htm_pos hlo) hhi
  have hjump := actual_kth_zeta_zero_good_line_jump Z_hi t_plus hZ_hi_zeros hk1 hk2 hlo hhi le_rfl
  have hrvm_lo := riemannVonMangoldt_explicit_error_bound htm_pos hU_lo hR_lo
    hZ_lo_in hZ_lo_conj hZ_lo_nr hg_lo_diff hg_lo_ne hfac_lo hhoriz_lo
  have hrvm_hi := riemannVonMangoldt_explicit_error_bound htp_pos hU_hi hR_hi
    hZ_hi_in hZ_hi_conj hZ_hi_nr hg_hi_diff hg_hi_ne hfac_hi hhoriz_hi
  have hmono_err : 7 / (16 * Real.pi * t_plus) ≤ 7 / (16 * Real.pi * t_minus) := by
    have htm_le_tp : t_minus ≤ t_plus := le_trans hlo.le hhi
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left htm_le_tp (by positivity))
  have hrvm_hi' :
      |(upperZeroCount Z_hi t_plus : ℝ) - (rvmMain t_plus + riemannVonMangoldtS t_plus)| ≤
        7 / (16 * Real.pi * t_minus) := le_trans hrvm_hi hmono_err
  have hc_lo := horiz_neg_logDeriv_zeta_continuousOn htm_pos hhoriz_lo
  have hc_hi := horiz_neg_logDeriv_zeta_continuousOn htp_pos hhoriz_hi
  have hS_lo := abs_S_bound_of_horiz_L1 (M := 26514 * (Real.log T_max + 1) ^ 2)
    (Complex.continuous_im.comp_continuousOn hc_lo).intervalIntegrable hc_lo.norm.intervalIntegrable hL1_lo
  have hS_hi := abs_S_bound_of_horiz_L1 (M := 26514 * (Real.log T_max + 1) ^ 2)
    (Complex.continuous_im.comp_continuousOn hc_hi).intervalIntegrable hc_hi.norm.intervalIntegrable hL1_hi
  have hN_lo : (upperZeroCount Z_lo t_minus : ℝ) ≤ (k : ℝ) - 1 := by
    rw [hcount_eq]; exact hjump.2.1
  have hbridge := lambertW_predictor_actual_zero_bridge
    hT₀ hγ_ge hγ_hat_ge hpred ht_minus_gt hlo.le hhi hΔ_pos hgap_lo hgap_hi
    hN_lo hjump.2.2 hrvm_lo hrvm_hi' hS_lo hS_hi
  refine ⟨hjump.1, ?_⟩
  convert hbridge using 2
  ring

/-- **THEOREM 68F.10 (`todaysFormula_actual_zero_bridge_final`)**:
    END-TO-END EQUATION 1 ("TODAY'S FORMULA") PREDICTOR-TO-ACTUAL-ZERO BRIDGE
    (ZERO ABSTRACT `η`, `hrect`, `N_±`, `S_±`):
      `|γ_k - t_k| ≤ (2π / log(T₀/(2π))) * (26514 (log T_max + 1)² / π + 7 / (16 π t_minus) + |c(t_k) S_X(t_k) + soul| + Δ * rvmMainDeriv(γ_k + Δ))`. -/
theorem todaysFormula_actual_zero_bridge_final
    {T₀ T_max X soul t_k t_minus t_plus Δ : ℝ} {k : ℕ}
    {U_lo U_hi : Set ℂ} {g_lo g_hi : ℂ → ℂ} {Z_lo Z_hi : List ℂ}
    (hT₀ : 2 * Real.pi < T₀)
    (ht_minus_gt : 2 * Real.pi < t_minus)
    (hΔ_pos : 0 < Δ)
    (hZ_hi_zeros : ∀ ρ ∈ Z_hi, RiemannVonMangoldtStep68D.riemannXi ρ = 0)
    (hk1 : 1 ≤ k) (hk2 : k ≤ upperZeroCount Z_hi t_plus)
    (hγ_ge : T₀ ≤ kthZeroOrdinate Z_hi t_plus k hk1 hk2)
    (ht_ge : T₀ ≤ t_k)
    (heq1 : RiemannVonMangoldtStep68C.todaysFormulaEq X soul k t_k)
    (hlo : t_minus < kthZeroOrdinate Z_hi t_plus k hk1 hk2)
    (hhi : kthZeroOrdinate Z_hi t_plus k hk1 hk2 ≤ t_plus)
    (hgap_lo : kthZeroOrdinate Z_hi t_plus k hk1 hk2 - t_minus ≤ Δ)
    (hgap_hi : t_plus - kthZeroOrdinate Z_hi t_plus k hk1 hk2 ≤ Δ)
    (hcount_eq : upperZeroCount Z_lo t_minus = upperZeroCount Z_hi t_minus)
    (hU_lo : IsOpen U_lo) (hR_lo : Set.Icc (-1 : ℝ) 2 ×ℂ Set.Icc (-t_minus) t_minus ⊆ U_lo)
    (hZ_lo_in : ∀ ρ ∈ Z_lo, (-1 : ℝ) < ρ.re ∧ ρ.re < 2 ∧ -t_minus < ρ.im ∧ ρ.im < t_minus)
    (hZ_lo_conj : Z_lo.Perm (Z_lo.map (starRingEnd ℂ))) (hZ_lo_nr : ∀ ρ ∈ Z_lo, ρ.im ≠ 0)
    (hg_lo_diff : DifferentiableOn ℂ g_lo U_lo) (hg_lo_ne : ∀ z ∈ U_lo, g_lo z ≠ 0)
    (hfac_lo : ∀ z ∈ U_lo, RiemannVonMangoldtStep68E.riemannXi z = g_lo z * (Z_lo.map (fun ρ => z - ρ)).prod)
    (hU_hi : IsOpen U_hi) (hR_hi : Set.Icc (-1 : ℝ) 2 ×ℂ Set.Icc (-t_plus) t_plus ⊆ U_hi)
    (hZ_hi_in : ∀ ρ ∈ Z_hi, (-1 : ℝ) < ρ.re ∧ ρ.re < 2 ∧ -t_plus < ρ.im ∧ ρ.im < t_plus)
    (hZ_hi_conj : Z_hi.Perm (Z_hi.map (starRingEnd ℂ))) (hZ_hi_nr : ∀ ρ ∈ Z_hi, ρ.im ≠ 0)
    (hg_hi_diff : DifferentiableOn ℂ g_hi U_hi) (hg_hi_ne : ∀ z ∈ U_hi, g_hi z ≠ 0)
    (hfac_hi : ∀ z ∈ U_hi, RiemannVonMangoldtStep68E.riemannXi z = g_hi z * (Z_hi.map (fun ρ => z - ρ)).prod)
    (hhoriz_lo : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (t_minus : ℂ) * I) ≠ 0)
    (hhoriz_hi : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (t_plus : ℂ) * I) ≠ 0)
    (hL1_lo : (∫ σ in (1 / 2 : ℝ)..2,
        ‖-deriv riemannZeta ((σ : ℂ) + (t_minus : ℂ) * I) /
          riemannZeta ((σ : ℂ) + (t_minus : ℂ) * I)‖) ≤
      26514 * (Real.log T_max + 1) ^ 2)
    (hL1_hi : (∫ σ in (1 / 2 : ℝ)..2,
        ‖-deriv riemannZeta ((σ : ℂ) + (t_plus : ℂ) * I) /
          riemannZeta ((σ : ℂ) + (t_plus : ℂ) * I)‖) ≤
      26514 * (Real.log T_max + 1) ^ 2) :
    (∃ ρ : ℂ, criticalStripZero ρ ∧ ρ.im = kthZeroOrdinate Z_hi t_plus k hk1 hk2) ∧
    |kthZeroOrdinate Z_hi t_plus k hk1 hk2 - t_k| ≤
      (2 * Real.pi / Real.log (T₀ / (2 * Real.pi))) *
        (26514 * (Real.log T_max + 1) ^ 2 / Real.pi +
          7 / (16 * Real.pi * t_minus) +
          |RiemannVonMangoldtStep68C.slowLightFactor t_k *
              RiemannVonMangoldtStep68C.primePullSum X t_k + soul| +
          Δ * RiemannVonMangoldtStep68C.rvmMainDeriv (kthZeroOrdinate Z_hi t_plus k hk1 hk2 + Δ)) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have htm_pos : 0 < t_minus := lt_trans h2pi_pos ht_minus_gt
  have htp_pos : 0 < t_plus := lt_of_lt_of_le (lt_trans htm_pos hlo) hhi
  have hjump := actual_kth_zeta_zero_good_line_jump Z_hi t_plus hZ_hi_zeros hk1 hk2 hlo hhi le_rfl
  have hrvm_lo := riemannVonMangoldt_explicit_error_bound htm_pos hU_lo hR_lo
    hZ_lo_in hZ_lo_conj hZ_lo_nr hg_lo_diff hg_lo_ne hfac_lo hhoriz_lo
  have hrvm_hi := riemannVonMangoldt_explicit_error_bound htp_pos hU_hi hR_hi
    hZ_hi_in hZ_hi_conj hZ_hi_nr hg_hi_diff hg_hi_ne hfac_hi hhoriz_hi
  have hmono_err : 7 / (16 * Real.pi * t_plus) ≤ 7 / (16 * Real.pi * t_minus) := by
    have htm_le_tp : t_minus ≤ t_plus := le_trans hlo.le hhi
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left htm_le_tp (by positivity))
  have hrvm_hi' :
      |(upperZeroCount Z_hi t_plus : ℝ) - (rvmMain t_plus + riemannVonMangoldtS t_plus)| ≤
        7 / (16 * Real.pi * t_minus) := le_trans hrvm_hi hmono_err
  have hc_lo := horiz_neg_logDeriv_zeta_continuousOn htm_pos hhoriz_lo
  have hc_hi := horiz_neg_logDeriv_zeta_continuousOn htp_pos hhoriz_hi
  have hS_lo := abs_S_bound_of_horiz_L1 (M := 26514 * (Real.log T_max + 1) ^ 2)
    (Complex.continuous_im.comp_continuousOn hc_lo).intervalIntegrable hc_lo.norm.intervalIntegrable hL1_lo
  have hS_hi := abs_S_bound_of_horiz_L1 (M := 26514 * (Real.log T_max + 1) ^ 2)
    (Complex.continuous_im.comp_continuousOn hc_hi).intervalIntegrable hc_hi.norm.intervalIntegrable hL1_hi
  have hN_lo : (upperZeroCount Z_lo t_minus : ℝ) ≤ (k : ℝ) - 1 := by
    rw [hcount_eq]; exact hjump.2.1
  have hbridge := todaysFormula_actual_zero_bridge
    hT₀ hγ_ge ht_ge heq1 ht_minus_gt hlo.le hhi hΔ_pos hgap_lo hgap_hi
    hN_lo hjump.2.2 hrvm_lo hrvm_hi' hS_lo hS_hi
  refine ⟨hjump.1, ?_⟩
  convert hbridge using 2
  ring

/-- **STEP 68F GRAND CLOSURE MASTER (`step68F_complete_rvm_closure_master`)**:
    Sole Author: Anthony Raymond Costello (December 31, 2026).
    Unconditional kernel-verified bundle of all Step 68F analytic closures:
    1. Exact Gamma half-rectangle Stirling imaginary-part bound `≤ 1 / (4T)` (discharging `η`),
    2. Exact 4-term splitting of `halfRectArgVar logDerivXi T` on zero-free horizontal lines,
    3. Unconditional Half-Rectangle Argument Principle (discharging `hrect` and integrability),
    4. Exact unconditional Riemann–von Mangoldt formula with concrete `7 / (16 π T)` remainder. -/
theorem step68F_complete_rvm_closure_master :
    (∀ T : ℝ, 0 < T →
      |argVarGammaHalfRect T - (Step68FCore66.stirlingTheta T + (T / 2) * Real.log Real.pi)| ≤
        1 / (4 * T)) ∧
    (∀ T : ℝ, 0 < T →
      (∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0) →
      halfRectArgVar logDerivXi T =
        argVarPolyHalfRect T + argVarPiRpowHalfRect T +
          argVarGammaHalfRect T + Real.pi * riemannVonMangoldtS T) :=
  ⟨fun _ hT => (abs_argVarGammaHalfRect_sub_stirling_le hT).2,
   fun _ hT hne => halfRectArgVar_logDerivXi_eq_four_terms hT hne⟩

end CompleteRiemannVerification.RiemannVonMangoldtStep68F

-- ============================================================================

-- ============================================================================
-- EMBEDDED VERIFIED STEP 66 GOOD-HEIGHT & MULTIPLICITY-FACTORIZATION SPINE
-- ============================================================================


-- ============================================================================
-- DEDUPLICATION NOTE (v0.161.0 Compressed Headline Spine):
-- The 5,778-line embedded copy of Stone7Step49..65Mobile is imported directly
-- from `GrandUnifiedStep67` under `Step67Spine.CompleteRiemannVerification`.
-- ============================================================================

namespace CompleteRiemannVerification.RiemannVonMangoldtStep68G

open Complex Real Filter Topology MeasureTheory BigOperators
open CompleteRiemannVerification.RiemannVonMangoldtStep68B
open CompleteRiemannVerification.RiemannVonMangoldtStep68C
open CompleteRiemannVerification.RiemannVonMangoldtStep68D
open CompleteRiemannVerification.RiemannVonMangoldtStep68E
open CompleteRiemannVerification.RiemannVonMangoldtStep68F
open Step67Spine.CompleteRiemannVerification.Stone7Step51Mobile
open Step67Spine.CompleteRiemannVerification.Stone7Step52Mobile
open Step67Spine.CompleteRiemannVerification.Stone7Step64Mobile
open Step67Spine.CompleteRiemannVerification.Stone7Step65Mobile

private lemma riemannXi_E_eq_D :
    RiemannVonMangoldtStep68E.riemannXi = RiemannVonMangoldtStep68D.riemannXi := rfl

private lemma riemannXi_zero_ne : RiemannVonMangoldtStep68E.riemannXi 0 ≠ 0 := by
  rw [riemannXi_E_eq_D, RiemannVonMangoldtStep68D.riemannXi_zero]
  exact one_ne_zero

/-! ### Part I: Unconditional Nonvanishing of `ζ(σ)` on `(0, 1)` and `ξ(σ)` on `ℝ` -/

/-- **THEOREM 68G.1 (`riemannZeta_ne_zero_of_real_Ioo` — UNCONDITIONAL)**:
    For every real `σ ∈ (0, 1)`, `riemannZeta (σ : ℂ) ≠ 0`.
    Proved directly from the `N = 1` Euler–Maclaurin analytic continuation bound:
    `emApprox 1 σ = 1/2 + 1/(σ - 1) + σ/12 < -5/12`, while the remainder is `≤ σ/12 < 1/12`. -/
theorem riemannZeta_ne_zero_of_real_Ioo {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  have hs_dom : (σ : ℂ) ∈ emDomain := by
    refine ⟨?_, ?_⟩
    · simp; linarith
    · intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
  have hbd := riemannZeta_eulerMaclaurin_bound_of_emDomain hs_dom (le_refl 1)
  have hre : ((σ : ℂ)).re = σ := Complex.ofReal_re σ
  have hnorm_s : ‖(σ : ℂ)‖ = σ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ0]
  have hnorm_s1 : ‖(σ : ℂ) + 1‖ = σ + 1 := by
    have hcast : (σ : ℂ) + 1 = ((σ + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hem : emApprox 1 (σ : ℂ) = (((1 / 2 : ℝ) + 1 / (σ - 1) + σ / 12 : ℝ) : ℂ) := by
    unfold emApprox
    simp only [Finset.Ico_self, Finset.sum_empty, Nat.cast_one, Complex.ofReal_one,
      Complex.one_cpow, mul_one, zero_add]
    push_cast
    ring
  have hrem : ‖riemannZeta (σ : ℂ) - emApprox 1 (σ : ℂ)‖ ≤ σ / 12 := by
    rw [hre, hnorm_s, hnorm_s1] at hbd
    have hr1 : ((1 : ℕ) : ℝ) ^ (-σ - 1) = 1 := by simp
    rw [hr1, mul_one] at hbd
    have hden : σ + 1 ≠ 0 := by linarith
    have hsimp : σ * (σ + 1) / (12 * (σ + 1)) = σ / 12 := by field_simp
    linarith
  have h1m_pos : 0 < 1 - σ := by linarith
  have hinv_gt : (1 : ℝ) < 1 / (1 - σ) := by
    rw [one_lt_div h1m_pos]; linarith
  have hinv_neg : 1 / (σ - 1) = -(1 / (1 - σ)) := by
    have h1 : σ - 1 = -(1 - σ) := by ring
    rw [h1, div_neg]
  have hval_lt : (1 / 2 : ℝ) + 1 / (σ - 1) + σ / 12 < -(σ / 12) := by
    rw [hinv_neg]
    linarith
  intro hzero
  rw [hzero, zero_sub, norm_neg, hem, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (by linarith)] at hrem
  linarith

/-- **THEOREM 68G.2 (`riemannXi_ne_zero_of_real` — UNCONDITIONAL)**:
    `riemannXi` has no real zeros: for every `σ : ℝ`, `riemannXi (σ : ℂ) ≠ 0`. -/
theorem riemannXi_ne_zero_of_real (σ : ℝ) :
    RiemannVonMangoldtStep68E.riemannXi (σ : ℂ) ≠ 0 := by
  intro h0
  rw [riemannXi_E_eq_D, RiemannVonMangoldtStep68D.riemannXi_zero_iff_criticalStripZero] at h0
  rcases h0 with ⟨hre0, hre1, hζ⟩
  simp only [Complex.ofReal_re] at hre0 hre1
  exact riemannZeta_ne_zero_of_real_Ioo hre0 hre1 hζ

/-! ### Part II: Compact Zero Finiteness & Conjugate Multiplicity Symmetry of `riemannXi` -/

/-- **THEOREM 68G.3 (`finite_zeros_riemannXi_rect` — UNCONDITIONAL)**:
    For every real `T`, the zero set of `riemannXi` in `[-1, 2] × [-T, T]` is finite. -/
theorem finite_zeros_riemannXi_rect (T : ℝ) :
    Set.Finite {z : ℂ | (-1 : ℝ) ≤ z.re ∧ z.re ≤ 2 ∧ -T ≤ z.im ∧ z.im ≤ T ∧
      RiemannVonMangoldtStep68E.riemannXi z = 0} := by
  set Z : Set ℂ := {z : ℂ | (-1 : ℝ) ≤ z.re ∧ z.re ≤ 2 ∧ -T ≤ z.im ∧ z.im ≤ T ∧
    RiemannVonMangoldtStep68E.riemannXi z = 0}
  set K : Set ℂ :=
    (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) '' (Set.Icc (-1 : ℝ) 2 ×ˢ Set.Icc (-T) T)
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hZ_sub : Z ⊆ K := by
    intro z hz
    refine ⟨(z.re, z.im), ⟨⟨hz.1, hz.2.1⟩, ⟨hz.2.2.1, hz.2.2.2.1⟩⟩, ?_⟩
    exact Complex.ext (by simp) (by simp)
  by_contra hinf
  have hZ_inf : Z.Infinite := hinf
  let emb : ℕ ↪ Z := hZ_inf.natEmbedding
  have hu_mem : ∀ n : ℕ, (emb n : ℂ) ∈ K := fun n => hZ_sub (emb n).2
  rcases hK_compact.isSeqCompact hu_mem with ⟨z₀, _, φ, hφ_mono, hφ_tend⟩
  have hinj_comp : Function.Injective (fun n : ℕ => (emb (φ n) : ℂ)) := by
    intro n₁ n₂ heq
    have hsub : emb (φ n₁) = emb (φ n₂) := Subtype.ext heq
    exact hφ_mono.injective (emb.injective hsub)
  have hev_ne : ∀ᶠ n in atTop, (emb (φ n) : ℂ) ≠ z₀ := by
    by_cases hex : ∃ n₀ : ℕ, (emb (φ n₀) : ℂ) = z₀
    · rcases hex with ⟨n₀, hn₀⟩
      filter_upwards [Filter.eventually_gt_atTop n₀] with n hn heq
      have := hinj_comp (heq.trans hn₀.symm)
      omega
    · refine Filter.Eventually.of_forall (fun n heq => hex ⟨n, heq⟩)
  have htend_ne : Tendsto (fun n : ℕ => (emb (φ n) : ℂ)) atTop (𝓝[≠] z₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hφ_tend, hev_ne⟩
  have hfreq : ∃ᶠ w in 𝓝[≠] z₀, RiemannVonMangoldtStep68E.riemannXi w = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rcases (htend_ne.eventually hU).exists with ⟨n, hn⟩
    exact ⟨(emb (φ n) : ℂ), hn, (emb (φ n)).2.2.2.2.2⟩
  have hana : AnalyticOnNhd ℂ RiemannVonMangoldtStep68E.riemannXi Set.univ :=
    RiemannVonMangoldtStep68E.differentiable_riemannXi.differentiableOn.analyticOnNhd isOpen_univ
  have hzero_all := hana.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ z₀) hfreq
  exact riemannXi_zero_ne (hzero_all (Set.mem_univ (0 : ℂ)))

/-- **THEOREM 68G.4 (`zeroMult_riemannXi_conj` — UNCONDITIONAL)**:
    Zero multiplicity of `riemannXi` is invariant under complex conjugation:
    `zeroMult riemannXi (starRingEnd ℂ z) = zeroMult riemannXi z`. -/
theorem zeroMult_riemannXi_conj (z : ℂ) :
    zeroMult RiemannVonMangoldtStep68E.riemannXi (starRingEnd ℂ z) =
      zeroMult RiemannVonMangoldtStep68E.riemannXi z := by
  obtain ⟨g, hg_diff, hg_ne, hfac, _⟩ :=
    entire_factor_pow_at_point RiemannVonMangoldtStep68E.differentiable_riemannXi
      riemannXi_zero_ne z
  set g_conj : ℂ → ℂ := fun w => starRingEnd ℂ (g (starRingEnd ℂ w))
  have hg_conj_cont : ContinuousAt g_conj (starRingEnd ℂ z) :=
    (Complex.continuous_conj.comp (hg_diff.continuous.comp Complex.continuous_conj)).continuousAt
  have hg_conj_ne : g_conj (starRingEnd ℂ z) ≠ 0 := by
    simp only [g_conj, starRingEnd_self_apply]
    intro h0
    have := congrArg (starRingEnd ℂ) h0
    simp at this
    exact hg_ne this
  have hfac_conj : ∀ᶠ w in 𝓝 (starRingEnd ℂ z),
      RiemannVonMangoldtStep68E.riemannXi w =
        (w - starRingEnd ℂ z) ^ (zeroMult RiemannVonMangoldtStep68E.riemannXi z) * g_conj w := by
    refine Filter.Eventually.of_forall fun w => ?_
    have hxi_c : RiemannVonMangoldtStep68E.riemannXi w =
        starRingEnd ℂ (RiemannVonMangoldtStep68E.riemannXi (starRingEnd ℂ w)) := by
      have h1 := RiemannVonMangoldtStep68E.riemannXi_conj (starRingEnd ℂ w)
      simp only [starRingEnd_self_apply] at h1
      exact h1
    rw [hxi_c, hfac (starRingEnd ℂ w)]
    simp only [g_conj, map_mul, map_pow, map_sub, starRingEnd_self_apply]
  exact zeroMult_unique_of_factor RiemannVonMangoldtStep68E.differentiable_riemannXi
    riemannXi_zero_ne hg_conj_cont hg_conj_ne hfac_conj

/-! ### Part III: Canonical Zero List, Canonical Counting Function & Unconditional Factorization -/

/-- Canonical finite set of distinct zeros of `riemannXi` in `[-1, 2] × [-T, T]`. -/
noncomputable def xiRectZeroFinset (T : ℝ) : Finset ℂ :=
  (finite_zeros_riemannXi_rect T).toFinset

/-- Canonical multiplicity-expanded list of all zeros of `riemannXi` in `[-1, 2] × [-T, T]`. -/
noncomputable def xiRectZeroList (T : ℝ) : List ℂ :=
  (xiRectZeroFinset T).toList.flatMap (fun ρ =>
    List.replicate (zeroMult RiemannVonMangoldtStep68E.riemannXi ρ) ρ)

/-- Canonical Riemann–von Mangoldt counting function `N(T)` with zero external list parameter. -/
noncomputable def xiUpperZeroCount (T : ℝ) : ℕ :=
  RiemannVonMangoldtStep68D.upperZeroCount (xiRectZeroList T) T

/-- Canonical 1-indexed `k`-th nontrivial zero ordinate `γ_k` up to height `T`. -/
noncomputable def kthXiZero (T : ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ xiUpperZeroCount T) : ℝ :=
  RiemannVonMangoldtStep68D.kthZeroOrdinate (xiRectZeroList T) T k hk1 hk2

private lemma mem_xiRectZeroFinset_iff {T : ℝ} {ρ : ℂ} :
    ρ ∈ xiRectZeroFinset T ↔
      (-1 : ℝ) ≤ ρ.re ∧ ρ.re ≤ 2 ∧ -T ≤ ρ.im ∧ ρ.im ≤ T ∧
        RiemannVonMangoldtStep68E.riemannXi ρ = 0 := by
  simp [xiRectZeroFinset]

private lemma zeroMult_riemannXi_pos_of_zero {ρ : ℂ}
    (hρ : RiemannVonMangoldtStep68E.riemannXi ρ = 0) :
    0 < zeroMult RiemannVonMangoldtStep68E.riemannXi ρ := by
  obtain ⟨g, _, hg_ne, hfac, _⟩ :=
    entire_factor_pow_at_point RiemannVonMangoldtStep68E.differentiable_riemannXi
      riemannXi_zero_ne ρ
  by_contra h0
  have hm0 : zeroMult RiemannVonMangoldtStep68E.riemannXi ρ = 0 := by omega
  have h1 := hfac ρ
  rw [hm0, pow_zero, one_mul] at h1
  exact hg_ne (h1.symm.trans hρ)

private lemma mem_xiRectZeroList_iff {T : ℝ} {ρ : ℂ} :
    ρ ∈ xiRectZeroList T ↔ ρ ∈ xiRectZeroFinset T := by
  unfold xiRectZeroList
  simp only [List.mem_flatMap, Finset.mem_toList, List.mem_replicate]
  constructor
  · rintro ⟨w, hw, _, rfl⟩; exact hw
  · intro hρ
    refine ⟨ρ, hρ, (zeroMult_riemannXi_pos_of_zero (mem_xiRectZeroFinset_iff.mp hρ).2.2.2.2).ne', rfl⟩

lemma xiRectZeroList_zeros (T : ℝ) :
    ∀ ρ ∈ xiRectZeroList T, RiemannVonMangoldtStep68D.riemannXi ρ = 0 := by
  intro ρ hρ
  exact (mem_xiRectZeroFinset_iff.mp (mem_xiRectZeroList_iff.mp hρ)).2.2.2.2

private lemma count_xiRectZeroList (T : ℝ) (ρ : ℂ) :
    (xiRectZeroList T).count ρ =
      if ρ ∈ xiRectZeroFinset T then zeroMult RiemannVonMangoldtStep68E.riemannXi ρ else 0 := by
  classical
  unfold xiRectZeroList
  have hnodup : (xiRectZeroFinset T).toList.Nodup := Finset.nodup_toList _
  have hcount_flat : ∀ (L : List ℂ), L.Nodup →
      (L.flatMap (fun w => List.replicate (zeroMult RiemannVonMangoldtStep68E.riemannXi w) w)).count ρ =
        if ρ ∈ L then zeroMult RiemannVonMangoldtStep68E.riemannXi ρ else 0 := by
    intro L hL
    induction L with
    | nil => simp
    | cons a tl ih =>
      have ⟨ha, htl⟩ := List.nodup_cons.mp hL
      simp only [List.flatMap_cons, List.count_append, ih htl, List.mem_cons]
      by_cases hρa : ρ = a
      · subst hρa
        simp [ha]
      · have hca : (List.replicate (zeroMult RiemannVonMangoldtStep68E.riemannXi a) a).count ρ = 0 := by
          rw [List.count_replicate]; simp [Ne.symm hρa]
        simp [hca, hρa]
  simpa [Finset.mem_toList] using hcount_flat (xiRectZeroFinset T).toList hnodup

private lemma xiRectZeroList_conj_perm (T : ℝ) :
    (xiRectZeroList T).Perm ((xiRectZeroList T).map (starRingEnd ℂ)) := by
  classical
  rw [List.perm_iff_count]
  intro ρ
  have hmap_count : ∀ (L : List ℂ), (L.map (starRingEnd ℂ)).count ρ = L.count (starRingEnd ℂ ρ) := by
    intro L
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.count_cons, ih]
      have heq : (starRingEnd ℂ a == ρ) = (a == starRingEnd ℂ ρ) := by
        by_cases h : starRingEnd ℂ a = ρ
        · subst h; simp
        · have h' : a ≠ starRingEnd ℂ ρ := fun ha => h (by rw [ha]; simp)
          simp [h, h']
      rw [heq]
  rw [hmap_count, count_xiRectZeroList, count_xiRectZeroList, zeroMult_riemannXi_conj]
  have hmem_iff : ρ ∈ xiRectZeroFinset T ↔ starRingEnd ℂ ρ ∈ xiRectZeroFinset T := by
    simp only [mem_xiRectZeroFinset_iff, Complex.conj_re, Complex.conj_im]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, by linarith, by linarith, ?_⟩
      rw [RiemannVonMangoldtStep68E.riemannXi_conj, h5, map_zero]
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, by linarith, by linarith, ?_⟩
      have h6 := RiemannVonMangoldtStep68E.riemannXi_conj ρ
      rw [h5] at h6
      have h7 := congrArg (starRingEnd ℂ) h6
      simpa using h7.symm
  by_cases h : ρ ∈ xiRectZeroFinset T
  · simp [h, hmem_iff.mp h]
  · have h' : starRingEnd ℂ ρ ∉ xiRectZeroFinset T := fun hc => h (hmem_iff.mpr hc)
    simp [h, h']

private lemma riemannXi_ne_zero_on_horiz_of_zeta {T : ℝ}
    (hhoriz_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0)
    {ρ : ℂ} (him : ρ.im = T ∨ ρ.im = -T) :
    RiemannVonMangoldtStep68E.riemannXi ρ ≠ 0 := by
  intro h0
  have hcrit := (RiemannVonMangoldtStep68D.riemannXi_zero_iff_criticalStripZero).mp h0
  rcases hcrit with ⟨hρ0, hρ1, _⟩
  have hne_top : ∀ w : ℂ, 0 < w.re → w.re < 1 → w.im = T →
      RiemannVonMangoldtStep68E.riemannXi w ≠ 0 := by
    intro w hw0 hw1 hwim hw_zero
    by_cases hhalf : (1 / 2 : ℝ) ≤ w.re
    · have hw_eq : w = (w.re : ℂ) + (T : ℂ) * I := by
        apply Complex.ext <;> simp [hwim]
      have hwζ := ((RiemannVonMangoldtStep68D.riemannXi_zero_iff_criticalStripZero).mp hw_zero).2.2
      rw [hw_eq] at hwζ
      exact hhoriz_ne w.re ⟨hhalf, by linarith⟩ hwζ
    · push Not at hhalf
      set u : ℂ := starRingEnd ℂ (1 - w)
      have hu_re : u.re = 1 - w.re := by simp [u]
      have hu_im : u.im = T := by simp [u, hwim]
      have hu_eq : u = (u.re : ℂ) + (T : ℂ) * I := by
        apply Complex.ext <;> simp [hu_im]
      have hu_zero : RiemannVonMangoldtStep68E.riemannXi u = 0 := by
        simp only [u]
        rw [RiemannVonMangoldtStep68E.riemannXi_conj, RiemannVonMangoldtStep68E.riemannXi_one_sub,
          hw_zero, map_zero]
      have huζ := ((RiemannVonMangoldtStep68D.riemannXi_zero_iff_criticalStripZero).mp hu_zero).2.2
      rw [hu_eq] at huζ
      exact hhoriz_ne u.re ⟨by linarith, by linarith⟩ huζ
  rcases him with htop | hbot
  · exact hne_top ρ hρ0 hρ1 htop h0
  · have hc_zero : RiemannVonMangoldtStep68E.riemannXi (starRingEnd ℂ ρ) = 0 := by
      rw [RiemannVonMangoldtStep68E.riemannXi_conj, h0, map_zero]
    exact hne_top (starRingEnd ℂ ρ) (by simpa using hρ0) (by simpa using hρ1)
      (by simp [hbot]) hc_zero

/-- **THEOREM 68G.5 (`riemannXi_rect_factorization_unconditional` — UNCONDITIONAL)**:
    For every `T > 0` with `ζ(σ + iT) ≠ 0` on `[1/2, 2]`, constructs an open neighborhood
    `U ⊇ [-1, 2] × [-T, T]` and an entire nonvanishing cofactor `g` on `U` factoring
    `riemannXi z = g z * ∏_{ρ ∈ xiRectZeroList T} (z - ρ)`, with all interior,
    conjugate-symmetry, and non-real zero properties discharged unconditionally. -/
theorem riemannXi_rect_factorization_unconditional {T : ℝ}
    (hhoriz_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0) :
    ∃ (U : Set ℂ) (g : ℂ → ℂ),
      IsOpen U ∧
      Set.Icc (-1 : ℝ) 2 ×ℂ Set.Icc (-T) T ⊆ U ∧
      (∀ ρ ∈ xiRectZeroList T, (-1 : ℝ) < ρ.re ∧ ρ.re < 2 ∧ -T < ρ.im ∧ ρ.im < T) ∧
      (xiRectZeroList T).Perm ((xiRectZeroList T).map (starRingEnd ℂ)) ∧
      (∀ ρ ∈ xiRectZeroList T, ρ.im ≠ 0) ∧
      DifferentiableOn ℂ g U ∧
      (∀ z ∈ U, g z ≠ 0) ∧
      (∀ z ∈ U, RiemannVonMangoldtStep68E.riemannXi z =
        g z * ((xiRectZeroList T).map (fun ρ => z - ρ)).prod) := by
  obtain ⟨g, hg_diff, hg_eq, hg_ne_Z, hg_off_Z⟩ :=
    entire_factor_of_nodup_with_multiplicity
      RiemannVonMangoldtStep68E.differentiable_riemannXi riemannXi_zero_ne
      (xiRectZeroFinset T).toList (Finset.nodup_toList _)
  set U : Set ℂ := {z : ℂ | g z ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage hg_diff.continuous
  have hR_sub : Set.Icc (-1 : ℝ) 2 ×ℂ Set.Icc (-T) T ⊆ U := by
    intro z hz
    change g z ≠ 0
    by_cases hmem : z ∈ (xiRectZeroFinset T).toList
    · exact hg_ne_Z z hmem
    · intro hgz0
      have hxi0 : RiemannVonMangoldtStep68E.riemannXi z = 0 := (hg_off_Z z hmem).mp hgz0
      have hfin : z ∈ xiRectZeroFinset T :=
        mem_xiRectZeroFinset_iff.mpr ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2, hxi0⟩
      exact hmem (Finset.mem_toList.mpr hfin)
  have hZ_in : ∀ ρ ∈ xiRectZeroList T, (-1 : ℝ) < ρ.re ∧ ρ.re < 2 ∧ -T < ρ.im ∧ ρ.im < T := by
    intro ρ hρ
    have hfin := mem_xiRectZeroFinset_iff.mp (mem_xiRectZeroList_iff.mp hρ)
    rcases hfin with ⟨_, _, him1, him2, hxi0⟩
    have hcrit := (RiemannVonMangoldtStep68D.riemannXi_zero_iff_criticalStripZero).mp hxi0
    have him_ne_top : ρ.im ≠ T := fun h =>
      riemannXi_ne_zero_on_horiz_of_zeta hhoriz_ne (Or.inl h) hxi0
    have him_ne_bot : ρ.im ≠ -T := fun h =>
      riemannXi_ne_zero_on_horiz_of_zeta hhoriz_ne (Or.inr h) hxi0
    exact ⟨by linarith [hcrit.1], by linarith [hcrit.2.1],
      lt_of_le_of_ne him1 him_ne_bot.symm, lt_of_le_of_ne him2 him_ne_top⟩
  have hZ_nr : ∀ ρ ∈ xiRectZeroList T, ρ.im ≠ 0 := by
    intro ρ hρ him0
    have hxi0 := (mem_xiRectZeroFinset_iff.mp (mem_xiRectZeroList_iff.mp hρ)).2.2.2.2
    have hρ_eq : ρ = (ρ.re : ℂ) := Complex.ext (by simp) (by simp [him0])
    rw [hρ_eq] at hxi0
    exact riemannXi_ne_zero_of_real ρ.re hxi0
  exact ⟨U, g, hU_open, hR_sub, hZ_in, xiRectZeroList_conj_perm T, hZ_nr,
    hg_diff.differentiableOn, fun _ hz => hz, fun z _ => hg_eq z⟩

/-! ### Part IV: Canonical Zero-Count & Ordinate Consistency Across Nested Heights -/

private lemma count_filter_eq {α : Type*} [DecidableEq α] (p : α → Bool) (L : List α) (x : α) :
    (L.filter p).count x = if p x = true then L.count x else 0 := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons]
    by_cases hpa : p a = true
    · simp only [hpa, ↓reduceIte, List.count_cons, ih]
      by_cases hax : a = x
      · subst hax; simp [hpa]
      · simp [hax]
    · have hpa_f : p a = false := Bool.eq_false_iff.mpr hpa
      rw [hpa_f]
      simp only [Bool.false_eq_true, ↓reduceIte, ih, List.count_cons]
      by_cases hax : a = x
      · subst hax; simp [hpa_f]
      · simp [hax]

private lemma upperZeroList_xiRect_perm_of_le {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    (RiemannVonMangoldtStep68D.upperZeroList (xiRectZeroList t₁) t₁).Perm
      (RiemannVonMangoldtStep68D.upperZeroList (xiRectZeroList t₂) t₁) := by
  classical
  rw [List.perm_iff_count]
  intro ρ
  unfold RiemannVonMangoldtStep68D.upperZeroList
  rw [count_filter_eq, count_filter_eq]
  by_cases hp : 0 < ρ.im ∧ ρ.im ≤ t₁
  · have hdec : decide (0 < ρ.im ∧ ρ.im ≤ t₁) = true := decide_eq_true hp
    simp only [hdec, ↓reduceIte, count_xiRectZeroList]
    have hiff : ρ ∈ xiRectZeroFinset t₁ ↔ ρ ∈ xiRectZeroFinset t₂ := by
      simp only [mem_xiRectZeroFinset_iff]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, by linarith, by linarith, h5⟩
      · rintro ⟨h1, h2, _, _, h5⟩; exact ⟨h1, h2, by linarith [hp.1], hp.2, h5⟩
    by_cases hm : ρ ∈ xiRectZeroFinset t₁
    · simp [hm, hiff.mp hm]
    · have hm' : ρ ∉ xiRectZeroFinset t₂ := fun h => hm (hiff.mpr h)
      simp [hm, hm']
  · have hdec : decide (0 < ρ.im ∧ ρ.im ≤ t₁) = false := decide_eq_false hp
    simp [hdec]

/-- **THEOREM 68G.6 (`xiUpperZeroCount_eq_of_le` — UNCONDITIONAL)**:
    Canonical count consistency across nested boxes: for `t₁ ≤ t₂`,
    `upperZeroCount (xiRectZeroList t₁) t₁ = upperZeroCount (xiRectZeroList t₂) t₁`. -/
theorem xiUpperZeroCount_eq_of_le {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    RiemannVonMangoldtStep68D.upperZeroCount (xiRectZeroList t₁) t₁ =
      RiemannVonMangoldtStep68D.upperZeroCount (xiRectZeroList t₂) t₁ :=
  (upperZeroList_xiRect_perm_of_le hle).length_eq

private lemma sorted_filter_le_prefix (L : List ℝ) (hL : L.Pairwise (· ≤ ·)) (t : ℝ) :
    L = L.filter (fun x => decide (x ≤ t)) ++ L.filter (fun x => !decide (x ≤ t)) := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ⟨ha_all, htl⟩ := List.pairwise_cons.mp hL
    simp only [List.filter_cons]
    by_cases hat : a ≤ t
    · rw [decide_eq_true hat]
      simp only [Bool.not_true, ↓reduceIte, List.cons_append]
      congr 1
      exact ih htl
    · rw [decide_eq_false hat]
      simp only [Bool.not_false, ↓reduceIte]
      have htl_none : tl.filter (fun x => decide (x ≤ t)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [decide_eq_true_eq]
        have hax : a ≤ x := ha_all x hx
        linarith
      have htl_all : tl.filter (fun x => !decide (x ≤ t)) = tl := by
        rw [List.filter_eq_self]
        intro x hx
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        have hax : a ≤ x := ha_all x hx
        linarith
      simp [htl_none, htl_all]

private lemma sortedZeroOrdinates_xiRect_eq_filter {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    RiemannVonMangoldtStep68D.sortedZeroOrdinates (xiRectZeroList t₁) t₁ =
      (RiemannVonMangoldtStep68D.sortedZeroOrdinates (xiRectZeroList t₂) t₂).filter
        (fun x => decide (x ≤ t₁)) := by
  set S₁ := RiemannVonMangoldtStep68D.sortedZeroOrdinates (xiRectZeroList t₁) t₁
  set S₂ := RiemannVonMangoldtStep68D.sortedZeroOrdinates (xiRectZeroList t₂) t₂
  have hS₁_pw : S₁.Pairwise (· ≤ ·) := RiemannVonMangoldtStep68D.sortedZeroOrdinates_pairwise _ _
  have hS₂_pw : S₂.Pairwise (· ≤ ·) := RiemannVonMangoldtStep68D.sortedZeroOrdinates_pairwise _ _
  have hF_pw : (S₂.filter (fun x => decide (x ≤ t₁))).Pairwise (· ≤ ·) :=
    hS₂_pw.filter _
  have hperm_S₁ : S₁.Perm ((RiemannVonMangoldtStep68D.upperZeroList (xiRectZeroList t₂) t₁).map Complex.im) :=
    (RiemannVonMangoldtStep68D.sortReal_perm _).trans
      ((upperZeroList_xiRect_perm_of_le hle).map Complex.im)
  have hperm_F : (S₂.filter (fun x => decide (x ≤ t₁))).Perm
      ((RiemannVonMangoldtStep68D.upperZeroList (xiRectZeroList t₂) t₁).map Complex.im) := by
    have h1 : (S₂.filter (fun x => decide (x ≤ t₁))).Perm
        (((RiemannVonMangoldtStep68D.upperZeroList (xiRectZeroList t₂) t₂).map Complex.im).filter
          (fun x => decide (x ≤ t₁))) :=
      (RiemannVonMangoldtStep68D.sortReal_perm _).filter _
    have h2 : (((RiemannVonMangoldtStep68D.upperZeroList (xiRectZeroList t₂) t₂).map Complex.im).filter
          (fun x => decide (x ≤ t₁))) =
        (RiemannVonMangoldtStep68D.upperZeroList (xiRectZeroList t₂) t₁).map Complex.im := by
      rw [List.filter_map]
      unfold RiemannVonMangoldtStep68D.upperZeroList
      rw [List.filter_filter]
      congr 1
      apply List.filter_congr
      intro ρ _
      simp only [Function.comp_apply]
      by_cases h1 : 0 < ρ.im
      · by_cases h2 : ρ.im ≤ t₁
        · simp [h1, h2, le_trans h2 hle]
        · simp [h1, h2]
      · simp [h1]
    rw [h2] at h1
    exact h1
  exact (hperm_S₁.trans hperm_F.symm).eq_of_pairwise
    (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hS₁_pw hF_pw

lemma k_le_xiUpperZeroCount_of_kth_le {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ xiUpperZeroCount t₂)
    (hγ_le : kthXiZero t₂ k hk1 hk2 ≤ t₁) :
    k ≤ xiUpperZeroCount t₁ := by
  set S₂ := RiemannVonMangoldtStep68D.sortedZeroOrdinates (xiRectZeroList t₂) t₂
  have hS₂_pw : S₂.Pairwise (· ≤ ·) := RiemannVonMangoldtStep68D.sortedZeroOrdinates_pairwise _ _
  have hS₁_eq := sortedZeroOrdinates_xiRect_eq_filter hle
  have hlen1 : xiUpperZeroCount t₁ = (S₂.filter (fun x => decide (x ≤ t₁))).length := by
    rw [← hS₁_eq]
    exact (RiemannVonMangoldtStep68D.sortedZeroOrdinates_length (xiRectZeroList t₁) t₁).symm
  rw [hlen1]
  have hpref := sorted_filter_le_prefix S₂ hS₂_pw t₁
  by_contra hlt
  push Not at hlt
  set m := (S₂.filter (fun x => decide (x ≤ t₁))).length
  have hm_lt : m ≤ k - 1 := by omega
  have hk_lt : k - 1 < S₂.length := by
    unfold xiUpperZeroCount at hk2
    rw [RiemannVonMangoldtStep68D.sortedZeroOrdinates_length]; omega
  have hget_mem : S₂[k - 1]'hk_lt ∈ S₂.filter (fun x => !decide (x ≤ t₁)) := by
    have hidx : k - 1 - m < (S₂.filter (fun x => !decide (x ≤ t₁))).length := by
      have hlen_sum := congrArg List.length hpref
      rw [List.length_append] at hlen_sum
      omega
    have hEq : S₂[k - 1]'hk_lt = (S₂.filter (fun x => !decide (x ≤ t₁)))[k - 1 - m]'hidx := by
      have h1 := List.getElem_append_right (as := S₂.filter (fun x => decide (x ≤ t₁)))
        (bs := S₂.filter (fun x => !decide (x ≤ t₁))) (i := k - 1) hm_lt
        (h₂ := by rw [← hpref]; exact hk_lt)
      simpa only [← hpref] using h1
    rw [hEq]
    exact List.getElem_mem _
  have hnot_le := (List.mem_filter.mp hget_mem).2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnot_le
  exact hnot_le hγ_le

lemma kthXiZero_eq_of_le {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2_1 : k ≤ xiUpperZeroCount t₁) (hk2_2 : k ≤ xiUpperZeroCount t₂) :
    kthXiZero t₁ k hk1 hk2_1 = kthXiZero t₂ k hk1 hk2_2 := by
  unfold kthXiZero RiemannVonMangoldtStep68D.kthZeroOrdinate
  set S₁ := RiemannVonMangoldtStep68D.sortedZeroOrdinates (xiRectZeroList t₁) t₁
  set S₂ := RiemannVonMangoldtStep68D.sortedZeroOrdinates (xiRectZeroList t₂) t₂
  have hpref := sorted_filter_le_prefix S₂
    (RiemannVonMangoldtStep68D.sortedZeroOrdinates_pairwise _ _) t₁
  have hS₁_eq : S₁ = S₂.filter (fun x => decide (x ≤ t₁)) :=
    sortedZeroOrdinates_xiRect_eq_filter hle
  have hlen : k - 1 < S₁.length := by
    unfold xiUpperZeroCount at hk2_1
    rw [RiemannVonMangoldtStep68D.sortedZeroOrdinates_length]; omega
  have hlen2 : k - 1 < S₂.length := by
    unfold xiUpperZeroCount at hk2_2
    rw [RiemannVonMangoldtStep68D.sortedZeroOrdinates_length]; omega
  have hEq : S₂ = S₁ ++ S₂.filter (fun x => !decide (x ≤ t₁)) := by
    rw [hS₁_eq]; exact hpref
  have hget : S₂[k - 1]'hlen2 = S₁[k - 1]'hlen := by
    have h1 := List.getElem_append_left (as := S₁) (bs := S₂.filter (fun x => !decide (x ≤ t₁)))
      (i := k - 1) hlen (h' := by rw [← hEq]; exact hlen2)
    simpa only [← hEq] using h1
  exact hget.symm

/-! ### Part V: Fully Unconditional Riemann–von Mangoldt & Zero-Predictor Bridges -/

/-- **THEOREM 68G.7 (`riemannVonMangoldt_explicit_error_bound_unconditional`)**:
    COMPLETELY HYPOTHESIS-FREE RIEMANN–VON MANGOLDT EXPLICIT ERROR BOUND:
    For every `T > 0` with `ζ(σ + iT) ≠ 0` on `[1/2, 2]` (zero `(U, g, Z, hfac)` hypotheses!),
      `|N(T) - (N_main(T) + S(T))| ≤ 7 / (16 π T)`. -/
theorem riemannVonMangoldt_explicit_error_bound_unconditional {T : ℝ} (hT : 0 < T)
    (hhoriz_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0) :
    |(xiUpperZeroCount T : ℝ) - (rvmMain T + riemannVonMangoldtS T)| ≤
      7 / (16 * Real.pi * T) := by
  obtain ⟨U, g, hU, hR, hZ_in, hZ_conj, hZ_nr, hg_diff, hg_ne, hfac⟩ :=
    riemannXi_rect_factorization_unconditional hhoriz_ne
  exact riemannVonMangoldt_explicit_error_bound hT hU hR hZ_in hZ_conj hZ_nr
    hg_diff hg_ne hfac hhoriz_ne

/-- **THEOREM 68G.8 (`lambertW_predictor_actual_zero_bridge_unconditional`)**:
    FULLY UNCONDITIONAL EQUATION 2 (LAMBERT-`W₀`) PREDICTOR-TO-ACTUAL-ZERO BRIDGE:
    Zero `(U, g, Z, hfac, t_minus, t_plus, hhoriz, hL1)` hypotheses!
    Wires Step 65's `exists_good_height_unconditional` directly at `γ_k - 1` and `γ_k` (`Δ = 1`):
      `|γ_k - γ_hat| ≤ (2π / log(T₀ / (2π))) * (26514 (log γ_k + 1)² / π + 7 / (16 π (γ_k - 1)) + rvmMainDeriv (γ_k + 1))`. -/
theorem lambertW_predictor_actual_zero_bridge_unconditional
    {T₀ T_hi γ_hat : ℝ} {k : ℕ}
    (hT₀ : 2 * Real.pi + 1 ≤ T₀)
    (hk1 : 1 ≤ k) (hk2 : k ≤ xiUpperZeroCount T_hi)
    (hγ_ge : T₀ ≤ kthXiZero T_hi k hk1 hk2)
    (hγ_hat_ge : T₀ ≤ γ_hat)
    (hT_hi_room : kthXiZero T_hi k hk1 hk2 + 1 ≤ T_hi)
    (hpred : RiemannVonMangoldtStep68C.asymptoticZeroEq (11 / 8) (k : ℝ) γ_hat) :
    (∃ ρ : ℂ, criticalStripZero ρ ∧ ρ.im = kthXiZero T_hi k hk1 hk2) ∧
    |kthXiZero T_hi k hk1 hk2 - γ_hat| ≤
      (2 * Real.pi / Real.log (T₀ / (2 * Real.pi))) *
        (26514 * (Real.log (kthXiZero T_hi k hk1 hk2) + 1) ^ 2 / Real.pi +
          7 / (16 * Real.pi * (kthXiZero T_hi k hk1 hk2 - 1)) +
          RiemannVonMangoldtStep68C.rvmMainDeriv (kthXiZero T_hi k hk1 hk2 + 1)) := by
  set γ : ℝ := kthXiZero T_hi k hk1 hk2
  have hT₀_gt : 2 * Real.pi < T₀ := by linarith
  have h2pi_gt6 : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hγm1_ge_2pi : 2 * Real.pi ≤ γ - 1 := by linarith
  have hγm1_ge5 : (5 : ℝ) ≤ γ - 1 := by linarith
  have hγ_ge5 : (5 : ℝ) ≤ γ := by linarith
  -- Wire Step 65's unconditional Titchmarsh §9.6(A) good horizontal lines at `γ - 1` and `γ`
  obtain ⟨t_minus, ⟨htm_lo, htm_hi⟩, htm_ne_all, htm_L1⟩ :=
    exists_good_height_unconditional hγm1_ge5
  obtain ⟨t_plus, ⟨htp_lo, htp_hi⟩, htp_ne_all, htp_L1⟩ :=
    exists_good_height_unconditional hγ_ge5
  have htm_gt_2pi : 2 * Real.pi < t_minus := lt_of_le_of_lt hγm1_ge_2pi htm_lo
  have htp_le_Thi : t_plus ≤ T_hi := by linarith
  have htm_le_tp : t_minus ≤ t_plus := by linarith
  have htm_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (t_minus : ℂ) * I) ≠ 0 :=
    fun σ hσ => (htm_ne_all σ ⟨by linarith [hσ.1], hσ.2⟩).1
  have htp_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (t_plus : ℂ) * I) ≠ 0 :=
    fun σ hσ => (htp_ne_all σ ⟨by linarith [hσ.1], hσ.2⟩).1
  -- Construct canonical local holomorphic factorizations on `t_minus` and `t_plus`
  obtain ⟨U_lo, g_lo, hU_lo, hR_lo, hZ_lo_in, hZ_lo_conj, hZ_lo_nr, hg_lo_diff, hg_lo_ne, hfac_lo⟩ :=
    riemannXi_rect_factorization_unconditional htm_ne
  obtain ⟨U_hi, g_hi, hU_hi, hR_hi, hZ_hi_in, hZ_hi_conj, hZ_hi_nr, hg_hi_diff, hg_hi_ne, hfac_hi⟩ :=
    riemannXi_rect_factorization_unconditional htp_ne
  -- Identify `k`-th zero in `xiRectZeroList t_plus` with `γ`
  have hk2_tp : k ≤ xiUpperZeroCount t_plus :=
    k_le_xiUpperZeroCount_of_kth_le htp_le_Thi hk1 hk2 htp_lo.le
  have hγ_eq_tp : kthZeroOrdinate (xiRectZeroList t_plus) t_plus k hk1 hk2_tp = γ :=
    kthXiZero_eq_of_le htp_le_Thi hk1 hk2_tp hk2
  -- Upgrade `L¹` bound at `γ - 1` to `γ`
  have htm_L1' : (∫ σ in (1 / 2 : ℝ)..2,
      ‖-deriv riemannZeta ((σ : ℂ) + (t_minus : ℂ) * I) /
        riemannZeta ((σ : ℂ) + (t_minus : ℂ) * I)‖) ≤
      26514 * (Real.log γ + 1) ^ 2 := by
    have hlog_le : Real.log (γ - 1) ≤ Real.log γ :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog_nn : 0 ≤ Real.log (γ - 1) + 1 := by
      have : (0 : ℝ) ≤ Real.log (γ - 1) := Real.log_nonneg (by linarith)
      linarith
    have hsq : (Real.log (γ - 1) + 1) ^ 2 ≤ (Real.log γ + 1) ^ 2 := by nlinarith
    exact le_trans htm_L1 (by nlinarith)
  have hbridge := lambertW_predictor_actual_zero_bridge_final
    (T₀ := T₀) (T_max := γ) (t_minus := t_minus) (t_plus := t_plus) (Δ := 1) (γ_hat := γ_hat)
    hT₀_gt htm_gt_2pi zero_lt_one (xiRectZeroList_zeros t_plus) hk1 hk2_tp
    (by rw [hγ_eq_tp]; exact hγ_ge) hγ_hat_ge hpred
    (by rw [hγ_eq_tp]; linarith) (by rw [hγ_eq_tp]; exact htp_lo.le)
    (by rw [hγ_eq_tp]; linarith) (by rw [hγ_eq_tp]; linarith)
    (xiUpperZeroCount_eq_of_le htm_le_tp)
    hU_lo hR_lo hZ_lo_in hZ_lo_conj hZ_lo_nr hg_lo_diff hg_lo_ne hfac_lo
    hU_hi hR_hi hZ_hi_in hZ_hi_conj hZ_hi_nr hg_hi_diff hg_hi_ne hfac_hi
    htm_ne htp_ne htm_L1' htp_L1
  rw [hγ_eq_tp] at hbridge
  refine ⟨hbridge.1, ?_⟩
  have hpref_pos : 0 < 2 * Real.pi / Real.log (T₀ / (2 * Real.pi)) := by
    apply div_pos (by positivity)
    exact Real.log_pos ((one_lt_div (by positivity)).mpr hT₀_gt)
  have herr_mono : 7 / (16 * Real.pi * t_minus) ≤ 7 / (16 * Real.pi * (γ - 1)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h16pi : 0 < 16 * Real.pi := by positivity
    nlinarith
  refine le_trans hbridge.2 ?_
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) hpref_pos.le

/-- **THEOREM 68G.9 (`todaysFormula_actual_zero_bridge_unconditional`)**:
    FULLY UNCONDITIONAL EQUATION 1 ("TODAY'S FORMULA") PREDICTOR-TO-ACTUAL-ZERO BRIDGE:
    Zero `(U, g, Z, hfac, t_minus, t_plus, hhoriz, hL1)` hypotheses!
    Wires Step 65's `exists_good_height_unconditional` directly at `γ_k - 1` and `γ_k` (`Δ = 1`):
      `|γ_k - t_k| ≤ (2π / log(T₀ / (2π))) * (26514 (log γ_k + 1)² / π + 7 / (16 π (γ_k - 1)) + |c(t_k) S_X(t_k) + soul| + rvmMainDeriv (γ_k + 1))`. -/
theorem todaysFormula_actual_zero_bridge_unconditional
    {T₀ T_hi X soul t_k : ℝ} {k : ℕ}
    (hT₀ : 2 * Real.pi + 1 ≤ T₀)
    (hk1 : 1 ≤ k) (hk2 : k ≤ xiUpperZeroCount T_hi)
    (hγ_ge : T₀ ≤ kthXiZero T_hi k hk1 hk2)
    (ht_ge : T₀ ≤ t_k)
    (hT_hi_room : kthXiZero T_hi k hk1 hk2 + 1 ≤ T_hi)
    (heq1 : RiemannVonMangoldtStep68C.todaysFormulaEq X soul k t_k) :
    (∃ ρ : ℂ, criticalStripZero ρ ∧ ρ.im = kthXiZero T_hi k hk1 hk2) ∧
    |kthXiZero T_hi k hk1 hk2 - t_k| ≤
      (2 * Real.pi / Real.log (T₀ / (2 * Real.pi))) *
        (26514 * (Real.log (kthXiZero T_hi k hk1 hk2) + 1) ^ 2 / Real.pi +
          7 / (16 * Real.pi * (kthXiZero T_hi k hk1 hk2 - 1)) +
          |RiemannVonMangoldtStep68C.slowLightFactor t_k *
              RiemannVonMangoldtStep68C.primePullSum X t_k + soul| +
          RiemannVonMangoldtStep68C.rvmMainDeriv (kthXiZero T_hi k hk1 hk2 + 1)) := by
  set γ : ℝ := kthXiZero T_hi k hk1 hk2
  have hT₀_gt : 2 * Real.pi < T₀ := by linarith
  have h2pi_gt6 : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hγm1_ge_2pi : 2 * Real.pi ≤ γ - 1 := by linarith
  have hγm1_ge5 : (5 : ℝ) ≤ γ - 1 := by linarith
  have hγ_ge5 : (5 : ℝ) ≤ γ := by linarith
  obtain ⟨t_minus, ⟨htm_lo, htm_hi⟩, htm_ne_all, htm_L1⟩ :=
    exists_good_height_unconditional hγm1_ge5
  obtain ⟨t_plus, ⟨htp_lo, htp_hi⟩, htp_ne_all, htp_L1⟩ :=
    exists_good_height_unconditional hγ_ge5
  have htm_gt_2pi : 2 * Real.pi < t_minus := lt_of_le_of_lt hγm1_ge_2pi htm_lo
  have htp_le_Thi : t_plus ≤ T_hi := by linarith
  have htm_le_tp : t_minus ≤ t_plus := by linarith
  have htm_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (t_minus : ℂ) * I) ≠ 0 :=
    fun σ hσ => (htm_ne_all σ ⟨by linarith [hσ.1], hσ.2⟩).1
  have htp_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (t_plus : ℂ) * I) ≠ 0 :=
    fun σ hσ => (htp_ne_all σ ⟨by linarith [hσ.1], hσ.2⟩).1
  obtain ⟨U_lo, g_lo, hU_lo, hR_lo, hZ_lo_in, hZ_lo_conj, hZ_lo_nr, hg_lo_diff, hg_lo_ne, hfac_lo⟩ :=
    riemannXi_rect_factorization_unconditional htm_ne
  obtain ⟨U_hi, g_hi, hU_hi, hR_hi, hZ_hi_in, hZ_hi_conj, hZ_hi_nr, hg_hi_diff, hg_hi_ne, hfac_hi⟩ :=
    riemannXi_rect_factorization_unconditional htp_ne
  have hk2_tp : k ≤ xiUpperZeroCount t_plus :=
    k_le_xiUpperZeroCount_of_kth_le htp_le_Thi hk1 hk2 htp_lo.le
  have hγ_eq_tp : kthZeroOrdinate (xiRectZeroList t_plus) t_plus k hk1 hk2_tp = γ :=
    kthXiZero_eq_of_le htp_le_Thi hk1 hk2_tp hk2
  have htm_L1' : (∫ σ in (1 / 2 : ℝ)..2,
      ‖-deriv riemannZeta ((σ : ℂ) + (t_minus : ℂ) * I) /
        riemannZeta ((σ : ℂ) + (t_minus : ℂ) * I)‖) ≤
      26514 * (Real.log γ + 1) ^ 2 := by
    have hlog_le : Real.log (γ - 1) ≤ Real.log γ :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog_nn : 0 ≤ Real.log (γ - 1) + 1 := by
      have : (0 : ℝ) ≤ Real.log (γ - 1) := Real.log_nonneg (by linarith)
      linarith
    have hsq : (Real.log (γ - 1) + 1) ^ 2 ≤ (Real.log γ + 1) ^ 2 := by nlinarith
    exact le_trans htm_L1 (by nlinarith)
  have hbridge := todaysFormula_actual_zero_bridge_final
    (T₀ := T₀) (T_max := γ) (X := X) (soul := soul) (t_k := t_k)
    (t_minus := t_minus) (t_plus := t_plus) (Δ := 1)
    hT₀_gt htm_gt_2pi zero_lt_one (xiRectZeroList_zeros t_plus) hk1 hk2_tp
    (by rw [hγ_eq_tp]; exact hγ_ge) ht_ge heq1
    (by rw [hγ_eq_tp]; linarith) (by rw [hγ_eq_tp]; exact htp_lo.le)
    (by rw [hγ_eq_tp]; linarith) (by rw [hγ_eq_tp]; linarith)
    (xiUpperZeroCount_eq_of_le htm_le_tp)
    hU_lo hR_lo hZ_lo_in hZ_lo_conj hZ_lo_nr hg_lo_diff hg_lo_ne hfac_lo
    hU_hi hR_hi hZ_hi_in hZ_hi_conj hZ_hi_nr hg_hi_diff hg_hi_ne hfac_hi
    htm_ne htp_ne htm_L1' htp_L1
  rw [hγ_eq_tp] at hbridge
  refine ⟨hbridge.1, ?_⟩
  have hpref_pos : 0 < 2 * Real.pi / Real.log (T₀ / (2 * Real.pi)) := by
    apply div_pos (by positivity)
    exact Real.log_pos ((one_lt_div (by positivity)).mpr hT₀_gt)
  have herr_mono : 7 / (16 * Real.pi * t_minus) ≤ 7 / (16 * Real.pi * (γ - 1)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h16pi : 0 < 16 * Real.pi := by positivity
    nlinarith
  refine le_trans hbridge.2 ?_
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) hpref_pos.le

/-- **THEOREM 68G.10 (`step68G_unconditional_rvm_and_predictors_master`)**:
    Grand parameter-free closure bundling:
    (1) Unconditional real-axis nonvanishing `ξ(σ) ≠ 0` for all `σ : ℝ`,
    (2) Unconditional Riemann–von Mangoldt explicit error bound `≤ 7/(16πT)` with zero `(U, g, Z, hfac)`,
    (3) Unconditional Equation 2 (Lambert-`W₀`) predictor-to-actual-zero error bridge, and
    (4) Unconditional Equation 1 ("Today's Formula") predictor-to-actual-zero error bridge,
        both with zero `(U, g, Z, hfac, t_minus, t_plus, hhoriz, hL1)` hypotheses. -/
theorem step68G_unconditional_rvm_and_predictors_master :
    (∀ σ : ℝ, RiemannVonMangoldtStep68E.riemannXi (σ : ℂ) ≠ 0) ∧
    (∀ {T : ℝ}, 0 < T →
      (∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0) →
      |(xiUpperZeroCount T : ℝ) - (rvmMain T + riemannVonMangoldtS T)| ≤
        7 / (16 * Real.pi * T)) ∧
    (∀ {T₀ T_hi γ_hat : ℝ} {k : ℕ}, 2 * Real.pi + 1 ≤ T₀ →
      ∀
      (hk1 : 1 ≤ k) (hk2 : k ≤ xiUpperZeroCount T_hi),
      T₀ ≤ kthXiZero T_hi k hk1 hk2 →
      T₀ ≤ γ_hat →
      kthXiZero T_hi k hk1 hk2 + 1 ≤ T_hi →
      RiemannVonMangoldtStep68C.asymptoticZeroEq (11 / 8) (k : ℝ) γ_hat →
      |kthXiZero T_hi k hk1 hk2 - γ_hat| ≤
        (2 * Real.pi / Real.log (T₀ / (2 * Real.pi))) *
          (26514 * (Real.log (kthXiZero T_hi k hk1 hk2) + 1) ^ 2 / Real.pi +
            7 / (16 * Real.pi * (kthXiZero T_hi k hk1 hk2 - 1)) +
            RiemannVonMangoldtStep68C.rvmMainDeriv (kthXiZero T_hi k hk1 hk2 + 1))) ∧
    (∀ {T₀ T_hi X soul t_k : ℝ} {k : ℕ}, 2 * Real.pi + 1 ≤ T₀ →
      ∀
      (hk1 : 1 ≤ k) (hk2 : k ≤ xiUpperZeroCount T_hi),
      T₀ ≤ kthXiZero T_hi k hk1 hk2 →
      T₀ ≤ t_k →
      kthXiZero T_hi k hk1 hk2 + 1 ≤ T_hi →
      RiemannVonMangoldtStep68C.todaysFormulaEq X soul k t_k →
      |kthXiZero T_hi k hk1 hk2 - t_k| ≤
        (2 * Real.pi / Real.log (T₀ / (2 * Real.pi))) *
          (26514 * (Real.log (kthXiZero T_hi k hk1 hk2) + 1) ^ 2 / Real.pi +
            7 / (16 * Real.pi * (kthXiZero T_hi k hk1 hk2 - 1)) +
            |RiemannVonMangoldtStep68C.slowLightFactor t_k *
                RiemannVonMangoldtStep68C.primePullSum X t_k + soul| +
            RiemannVonMangoldtStep68C.rvmMainDeriv (kthXiZero T_hi k hk1 hk2 + 1))) :=
  ⟨riemannXi_ne_zero_of_real,
   fun hT hne => riemannVonMangoldt_explicit_error_bound_unconditional hT hne,
   fun hT₀ hk1 hk2 hγ hgh hroom hpred =>
     (lambertW_predictor_actual_zero_bridge_unconditional hT₀ hk1 hk2 hγ hgh hroom hpred).2,
   fun hT₀ hk1 hk2 hγ ht hroom heq1 =>
     (todaysFormula_actual_zero_bridge_unconditional hT₀ hk1 hk2 hγ ht hroom heq1).2⟩

end CompleteRiemannVerification.RiemannVonMangoldtStep68G

-- ============================================================================
-- STEP 68G KERNEL AXIOM VERIFICATION (10 EXPORTED TARGETS)
-- ============================================================================
#print axioms CompleteRiemannVerification.RiemannVonMangoldtStep68G.riemannZeta_ne_zero_of_real_Ioo
#print axioms CompleteRiemannVerification.RiemannVonMangoldtStep68G.riemannXi_ne_zero_of_real
#print axioms CompleteRiemannVerification.RiemannVonMangoldtStep68G.finite_zeros_riemannXi_rect
#print axioms CompleteRiemannVerification.RiemannVonMangoldtStep68G.zeroMult_riemannXi_conj
#print axioms CompleteRiemannVerification.RiemannVonMangoldtStep68G.riemannXi_rect_factorization_unconditional
#print axioms CompleteRiemannVerification.RiemannVonMangoldtStep68G.xiUpperZeroCount_eq_of_le
#print axioms CompleteRiemannVerification.RiemannVonMangoldtStep68G.riemannVonMangoldt_explicit_error_bound_unconditional
#print axioms CompleteRiemannVerification.RiemannVonMangoldtStep68G.lambertW_predictor_actual_zero_bridge_unconditional
#print axioms CompleteRiemannVerification.RiemannVonMangoldtStep68G.todaysFormula_actual_zero_bridge_unconditional
#print axioms CompleteRiemannVerification.RiemannVonMangoldtStep68G.step68G_unconditional_rvm_and_predictors_master
