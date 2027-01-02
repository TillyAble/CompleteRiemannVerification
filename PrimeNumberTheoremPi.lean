import CompleteRiemannVerification.CertifiedHeight74B

/-!
================================================================================
  RELEASE v0.172.0 — UNCONDITIONAL EXPLICIT QUANTITATIVE PRIME NUMBER THEOREM
  FOR `θ(X)` AND `π(X) - li(X)`
  Sole Author: Anthony Raymond Costello (January 2, 2027)
================================================================================

  Bridges the kernel-verified unconditional explicit Chebyshev bound
  `chebyshevPsi_sub_id_quant_tight` (`CertifiedHeight74B.lean`, Edition 126):
      `|ψ(X) - X| ≤ 2 × 10¹⁷ · X · exp(-(1 / 9600) √(log X))`  (∀ X ≥ 2)
  through `chebyshevPsi_sub_chebyshevTheta_bounds` and the exact forward Abel
  summation identity `primePi_sub_logIntegral_eq` (`Core.lean`) to obtain:

  1. `chebyshevTheta_sub_id_quant_unconditional`:
       `∀ X ≥ 2, |θ(X) - X| ≤ 200000000000000004 · X · exp(-(1 / 9600) √(log X))`
  2. `primePi_sub_logIntegral_quant_div_log_unconditional`:
       `∀ X ≥ 2, |π(X) - li(X)| ≤ 6 × 10¹⁸ · (X / log X) · exp(-(1 / 19200) √(log X))`
  3. `primePi_sub_logIntegral_quant_unconditional`:
       `∀ X ≥ 2, |π(X) - li(X)| ≤ 12 × 10¹⁸ · X · exp(-(1 / 19200) √(log X))`
  4. `primeNumberTheorem_explicit_master`:
       Master unconditional conjunction sealing `ψ(X)`, `θ(X)`, and `π(X) - li(X)`.

  Axiom policy: Strictly `[propext, Classical.choice, Quot.sound]`,
  `0` `sorry`, `0` `admit`, `0` custom axioms, `0` RH assumptions.
================================================================================
-/

namespace CompleteRiemannVerification.PrimeNumberTheoremPi

open Complex Real MeasureTheory Filter Topology
open PrimeCountingEquivModule
open CompleteRiemannVerification.Edition126.TightenedExplicitConstants

/-! ### 1. Elementary Numeric & Exponential Helpers -/

private lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_two_lt_d9]

private lemma inv_log_two_le_two : (Real.log 2)⁻¹ ≤ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [inv_le_iff_one_le_mul₀ hlog2]
  linarith [log_two_ge_half]

private lemma inv_log_two_sq_le_four : ((Real.log 2) ^ 2)⁻¹ ≤ 4 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [inv_le_iff_one_le_mul₀ (sq_pos_of_pos hlog2)]
  have hsq : (1 / 4 : ℝ) ≤ (Real.log 2) ^ 2 := by nlinarith [log_two_ge_half]
  linarith

private lemma exp_neg_one_ge_third : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
  have hmul : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hlt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  nlinarith

/-- For every `X ≥ 2`, `√X · log X ≤ 4 · X · exp(-(1 / 9600) √(log X))`. -/
private lemma sqrt_mul_log_le_four_mul_exp {X : ℝ} (hX : 2 ≤ X) :
    Real.sqrt X * Real.log X ≤
      4 * X * Real.exp (-(1 / 9600 : ℝ) * Real.sqrt (Real.log X)) := by
  have hX_pos : 0 < X := by linarith
  set u : ℝ := Real.log X
  have hu_ge : (1 / 2 : ℝ) ≤ u :=
    le_trans log_two_ge_half (Real.log_le_log (by norm_num) hX)
  have hu_pos : 0 < u := by linarith
  have hsqrt_u_ge : (1 / 2400 : ℝ) ≤ Real.sqrt u := by
    rw [Real.le_sqrt (by norm_num) hu_pos.le]
    norm_num
    linarith
  have hcu : (1 / 9600 : ℝ) * Real.sqrt u ≤ u / 4 := by
    have h1 := mul_le_mul_of_nonneg_right hsqrt_u_ge (Real.sqrt_nonneg u)
    rw [Real.mul_self_sqrt hu_pos.le] at h1
    linarith
  have hexp_ge : u / 4 ≤ Real.exp (u / 2 - (1 / 9600 : ℝ) * Real.sqrt u) := by
    calc u / 4
        ≤ u / 4 + 1 := by linarith
      _ ≤ Real.exp (u / 4) := Real.add_one_le_exp (u / 4)
      _ ≤ Real.exp (u / 2 - (1 / 9600 : ℝ) * Real.sqrt u) :=
          Real.exp_le_exp.mpr (by linarith)
  have hsq : Real.exp (u / 2) * Real.exp (u / 2) = X := by
    rw [← Real.exp_add]
    have hsum : u / 2 + u / 2 = u := by ring
    rw [hsum, Real.exp_log hX_pos]
  have hsqrt_exp : Real.sqrt X = Real.exp (u / 2) := by
    rw [← hsq, Real.sqrt_mul_self (Real.exp_pos _).le]
  have hprod :
      Real.exp (u / 2) * Real.exp (u / 2 - (1 / 9600 : ℝ) * Real.sqrt u) =
        X * Real.exp (-(1 / 9600 : ℝ) * Real.sqrt u) := by
    rw [← Real.exp_add,
      show u / 2 + (u / 2 - (1 / 9600 : ℝ) * Real.sqrt u) =
        u + (-(1 / 9600 : ℝ) * Real.sqrt u) by ring,
      Real.exp_add, Real.exp_log hX_pos]
  calc Real.sqrt X * u
      = Real.exp (u / 2) * u := by rw [hsqrt_exp]
    _ ≤ Real.exp (u / 2) * (4 * Real.exp (u / 2 - (1 / 9600 : ℝ) * Real.sqrt u)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = 4 * (Real.exp (u / 2) * Real.exp (u / 2 - (1 / 9600 : ℝ) * Real.sqrt u)) := by ring
    _ = 4 * X * Real.exp (-(1 / 9600 : ℝ) * Real.sqrt u) := by rw [hprod]; ring

/-- For every `X ≥ 2`, `√X ≤ 4 · (X / log X) · exp(-(1 / 9600) √(log X))`. -/
private lemma sqrt_le_four_div_log_mul_exp {X : ℝ} (hX : 2 ≤ X) :
    Real.sqrt X ≤
      4 * (X / Real.log X) * Real.exp (-(1 / 9600 : ℝ) * Real.sqrt (Real.log X)) := by
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have h1 := sqrt_mul_log_le_four_mul_exp hX
  have h2 := div_le_div_of_nonneg_right h1 hlogX_pos.le
  rw [mul_div_cancel_right₀ _ hlogX_pos.ne'] at h2
  calc Real.sqrt X
      ≤ 4 * X * Real.exp (-(1 / 9600 : ℝ) * Real.sqrt (Real.log X)) / Real.log X := h2
    _ = 4 * (X / Real.log X) * Real.exp (-(1 / 9600 : ℝ) * Real.sqrt (Real.log X)) := by ring

private lemma exp_9600_le_exp_19200 (X : ℝ) :
    Real.exp (-(1 / 9600 : ℝ) * Real.sqrt (Real.log X)) ≤
      Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) :=
  Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log X)])

/-! ### 2. Interval Integrability Helpers for Abel Summation -/

private lemma intervalIntegrable_finset_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hfs : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert x s hx ih =>
    have h1 : IntervalIntegrable (f x) volume a b := hfs x (Finset.mem_insert_self x s)
    have h2 : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b :=
      ih fun i hi => hfs i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert hx] using h1.add h2

private lemma intervalIntegrable_ite_inv_mul_log_sq {a c d : ℝ} (hc : 2 ≤ c) (hcd : c ≤ d) :
    IntervalIntegrable (fun t : ℝ => if a ≤ t then (t * (Real.log t) ^ 2)⁻¹ else 0) volume c d := by
  have hg_meas : Measurable (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹) :=
    (measurable_id.mul (Real.measurable_log.pow_const 2)).inv
  have hmeas : Measurable (fun t : ℝ => if a ≤ t then (t * (Real.log t) ^ 2)⁻¹ else 0) :=
    Measurable.ite measurableSet_Ici hg_meas measurable_const
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine IntervalIntegrable.mono_fun'
    (intervalIntegrable_const (c := (2 * (Real.log 2) ^ 2)⁻¹))
    hmeas.aestronglyMeasurable ?_
  rw [Set.uIoc_of_le hcd]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht2 : 2 ≤ t := le_trans hc ht.1.le
  have ht_pos : 0 < t := by linarith
  have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
  have hden_pos : 0 < 2 * (Real.log 2) ^ 2 := by positivity
  have hden_le : 2 * (Real.log 2) ^ 2 ≤ t * (Real.log t) ^ 2 :=
    mul_le_mul ht2 (pow_le_pow_left₀ hlog2.le hlogt 2) (sq_nonneg _) ht_pos.le
  split_ifs with h
  · rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hden_pos hden_le))]
    exact inv_anti₀ hden_pos hden_le
  · rw [norm_zero]
    positivity

private lemma intervalIntegrable_theta_sub_id_div_mul_log_sq {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)) volume a b := by
  set P := (Finset.Icc 1 ⌊b⌋₊).filter Nat.Prime
  have hsum_int : IntervalIntegrable
      (fun t : ℝ => ∑ p ∈ P, Real.log (p : ℝ) * (if (p : ℝ) ≤ t then (t * (Real.log t) ^ 2)⁻¹ else 0))
      volume a b :=
    intervalIntegrable_finset_sum P _ a b fun p _ =>
      (intervalIntegrable_ite_inv_mul_log_sq ha hab).const_mul _
  have htheta_int :
      IntervalIntegrable (fun t : ℝ => chebyshevTheta t / (t * (Real.log t) ^ 2)) volume a b := by
    refine hsum_int.congr_ae ?_
    rw [Set.uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hsub : (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime ⊆ P :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono ht.2))
    unfold chebyshevTheta
    rw [Finset.sum_div, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hp_le : (p : ℝ) ≤ t :=
        (Nat.le_floor_iff ht0).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      simp [hp_le, div_eq_mul_inv]
    · intro p hp hp_not
      have hnot_le : ¬ (p : ℝ) ≤ t := by
        intro hle
        apply hp_not
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, (Nat.le_floor_iff ht0).mpr hle⟩,
          (Finset.mem_filter.mp hp).2⟩
        exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      simp [hnot_le]
  have hcont_rem : ContinuousOn (fun t : ℝ => t / (t * (Real.log t) ^ 2)) (Set.uIcc a b) := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_gt1 : 1 < t := by linarith [ht.1]
    have ht_ne : t ≠ 0 := by linarith
    have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht_gt1).ne'
    exact (continuousAt_id.div (continuousAt_id.mul ((Real.continuousAt_log ht_ne).pow 2))
      (mul_ne_zero ht_ne (pow_ne_zero 2 hlog_ne))).continuousWithinAt
  refine (htheta_int.sub hcont_rem.intervalIntegrable).congr_ae (Filter.Eventually.of_forall fun t => ?_)
  ring

/-! ### 3. Theorem 1: Unconditional Explicit Quantitative PNT for `θ(X)` -/

/-- Exact definitional identification between `PrimeCountingEquivModule.chebyshevPsi`
    and `PNTModule2.chebyshevPsi`. -/
theorem chebyshevPsi_eq_pntModule2_unconditional :
    PrimeCountingEquivModule.chebyshevPsi = PNTModule2.chebyshevPsi := rfl

/-- **THEOREM 1 (`chebyshevTheta_sub_id_quant_unconditional` — UNCONDITIONAL)**:
    Explicit quantitative Prime Number Theorem for the first Chebyshev function `θ(X)`:
    for every real `X ≥ 2`,
      `|θ(X) - X| ≤ 200,000,000,000,000,004 · X · exp(-(1 / 9600) √(log X))`. -/
theorem chebyshevTheta_sub_id_quant_unconditional :
    ∀ X : ℝ, 2 ≤ X →
      |chebyshevTheta X - X| ≤
        (200000000000000004 : ℝ) * X *
          Real.exp (-(1 / 9600 : ℝ) * Real.sqrt (Real.log X)) := by
  intro X hX
  have hpsi := chebyshevPsi_sub_id_quant_tight X hX
  have htail := chebyshevPsi_sub_chebyshevTheta_bounds (by linarith : (1 : ℝ) ≤ X)
  have hsqrt := sqrt_mul_log_le_four_mul_exp hX
  have habs : |chebyshevTheta X - X| ≤
      |PrimeCountingEquivModule.chebyshevPsi X - X| +
        |PrimeCountingEquivModule.chebyshevPsi X - chebyshevTheta X| := by
    have heq : chebyshevTheta X - X =
        (PrimeCountingEquivModule.chebyshevPsi X - X) -
          (PrimeCountingEquivModule.chebyshevPsi X - chebyshevTheta X) := by ring
    rw [heq]
    exact abs_sub _ _
  rw [abs_of_nonneg htail.1, chebyshevPsi_eq_pntModule2_unconditional] at habs
  linarith [show (200000000000000004 : ℝ) * X *
      Real.exp (-(1 / 9600 : ℝ) * Real.sqrt (Real.log X)) =
    (200000000000000000 : ℝ) * X * Real.exp (-(1 / 9600 : ℝ) * Real.sqrt (Real.log X)) +
      4 * X * Real.exp (-(1 / 9600 : ℝ) * Real.sqrt (Real.log X)) by ring]

/-! ### 4. Abel Integral Bound & Theorems 2–3: Unconditional Explicit PNT for `π(X) - li(X)` -/

private lemma integral_theta_sub_id_bound {X : ℝ} (hX : 2 ≤ X) :
    |∫ t in (2 : ℝ)..X, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)| ≤
      (24 * (200000000000000004 : ℝ)) * (X / Real.log X) *
        Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) := by
  set Cθ : ℝ := 200000000000000004
  have hCθ_pos : 0 < Cθ := by positivity
  have hX_pos : 0 < X := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hpt_const : ∀ t : ℝ, 2 ≤ t →
      ‖(chebyshevTheta t - t) / (t * (Real.log t) ^ 2)‖ ≤ 4 * Cθ := by
    intro t ht
    rw [Real.norm_eq_abs, abs_div,
      abs_of_pos (by
        have ht_pos : 0 < t := by linarith
        have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith)
        positivity : 0 < t * (Real.log t) ^ 2)]
    have ht_pos : 0 < t := by linarith
    have hlt_ge : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
    have hlt_pos : 0 < Real.log t := lt_of_lt_of_le hlog2_pos hlt_ge
    have hexp_le1 : Real.exp (-(1 / 9600 : ℝ) * Real.sqrt (Real.log t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log t)])
    have hbd := chebyshevTheta_sub_id_quant_unconditional t ht
    have hbd1 : |chebyshevTheta t - t| ≤ Cθ * t := by
      calc |chebyshevTheta t - t|
          ≤ Cθ * t * Real.exp (-(1 / 9600 : ℝ) * Real.sqrt (Real.log t)) := hbd
        _ ≤ Cθ * t * 1 := mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
        _ = Cθ * t := by ring
    have hsq_ge : (Real.log 2) ^ 2 ≤ (Real.log t) ^ 2 :=
      pow_le_pow_left₀ hlog2_pos.le hlt_ge 2
    have hinv_le : ((Real.log t) ^ 2)⁻¹ ≤ 4 :=
      le_trans (inv_anti₀ (sq_pos_of_pos hlog2_pos) hsq_ge) inv_log_two_sq_le_four
    calc |chebyshevTheta t - t| / (t * (Real.log t) ^ 2)
        ≤ (Cθ * t) / (t * (Real.log t) ^ 2) := div_le_div_of_nonneg_right hbd1 (by positivity)
      _ = Cθ * ((Real.log t) ^ 2)⁻¹ := by field_simp [ht_pos.ne', hlt_pos.ne']
      _ ≤ Cθ * 4 := mul_le_mul_of_nonneg_left hinv_le hCθ_pos.le
      _ = 4 * Cθ := by ring
  by_cases hX4 : 4 ≤ X
  · -- Large range `4 ≤ X`: split at `√X ∈ [2, X]`
    have h2_le_sq : 2 ≤ Real.sqrt X := by
      rw [Real.le_sqrt (by norm_num) hX_pos.le]
      norm_num
      linarith
    have hsq_le_X : Real.sqrt X ≤ X := by
      rw [Real.sqrt_le_iff]
      exact ⟨hX_pos.le, by nlinarith⟩
    have hint1 := intervalIntegrable_theta_sub_id_div_mul_log_sq (by norm_num : (2 : ℝ) ≤ 2) h2_le_sq
    have hint2 := intervalIntegrable_theta_sub_id_div_mul_log_sq h2_le_sq hsq_le_X
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have htri := abs_add_le
      (∫ t in (2 : ℝ)..Real.sqrt X, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))
      (∫ t in Real.sqrt X..X, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))
    -- Part A: `[2, √X]`
    have hpartA :
        |∫ t in (2 : ℝ)..Real.sqrt X, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)| ≤
          16 * Cθ * (X / Real.log X) * Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) := by
      have hnorm :
          |∫ t in (2 : ℝ)..Real.sqrt X, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)| ≤
            ∫ t in (2 : ℝ)..Real.sqrt X, ‖(chebyshevTheta t - t) / (t * (Real.log t) ^ 2)‖ := by
        simpa only [Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_integral_norm h2_le_sq
            (f := fun t : ℝ => (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)))
      have hmono :
          ∫ t in (2 : ℝ)..Real.sqrt X, ‖(chebyshevTheta t - t) / (t * (Real.log t) ^ 2)‖ ≤
            ∫ _t in (2 : ℝ)..Real.sqrt X, (4 * Cθ) :=
        intervalIntegral.integral_mono_on h2_le_sq hint1.norm intervalIntegrable_const
          fun t ht => hpt_const t ht.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hlen : (Real.sqrt X - 2) * (4 * Cθ) ≤ 4 * Cθ * Real.sqrt X := by nlinarith
      have hsq_bd := le_trans (sqrt_le_four_div_log_mul_exp hX)
        (mul_le_mul_of_nonneg_left (exp_9600_le_exp_19200 X) (by positivity))
      calc |∫ t in (2 : ℝ)..Real.sqrt X, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)|
          ≤ 4 * Cθ * Real.sqrt X := le_trans (le_trans hnorm hmono) hlen
        _ ≤ 4 * Cθ * (4 * (X / Real.log X) *
              Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X))) :=
            mul_le_mul_of_nonneg_left hsq_bd (by positivity)
        _ = 16 * Cθ * (X / Real.log X) *
              Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) := by ring
    -- Part B: `[√X, X]`
    have hpartB :
        |∫ t in Real.sqrt X..X, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)| ≤
          8 * Cθ * (X / Real.log X) * Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) := by
      set M : ℝ := 4 * Cθ * Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) / (Real.log X) ^ 2
      have hnorm :
          |∫ t in Real.sqrt X..X, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)| ≤
            ∫ t in Real.sqrt X..X, ‖(chebyshevTheta t - t) / (t * (Real.log t) ^ 2)‖ := by
        simpa only [Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_integral_norm hsq_le_X
            (f := fun t : ℝ => (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)))
      have hmono :
          ∫ t in Real.sqrt X..X, ‖(chebyshevTheta t - t) / (t * (Real.log t) ^ 2)‖ ≤
            ∫ _t in Real.sqrt X..X, M := by
        refine intervalIntegral.integral_mono_on hsq_le_X hint2.norm intervalIntegrable_const ?_
        intro t ht
        have ht2 : 2 ≤ t := le_trans h2_le_sq ht.1
        have ht_pos : 0 < t := by linarith
        have hlt_ge : Real.log X / 2 ≤ Real.log t := by
          have h1 : Real.log (Real.sqrt X) ≤ Real.log t :=
            Real.log_le_log (Real.sqrt_pos.mpr hX_pos) ht.1
          rwa [Real.log_sqrt hX_pos.le] at h1
        have hlt_pos : 0 < Real.log t := by linarith
        have hsqrt_lt : Real.sqrt (Real.log X) / 2 ≤ Real.sqrt (Real.log t) := by
          rw [Real.le_sqrt (by positivity) hlt_pos.le]
          have hsqX : (Real.sqrt (Real.log X) / 2) ^ 2 = Real.log X / 4 := by
            rw [div_pow, Real.sq_sqrt hlogX_pos.le]
            norm_num
          linarith
        have hexp_le :
            Real.exp (-(1 / 9600 : ℝ) * Real.sqrt (Real.log t)) ≤
              Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hsq_lt : (Real.log X) ^ 2 / 4 ≤ (Real.log t) ^ 2 := by nlinarith
        have hbd := chebyshevTheta_sub_id_quant_unconditional t ht2
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t * (Real.log t) ^ 2)]
        calc |chebyshevTheta t - t| / (t * (Real.log t) ^ 2)
            ≤ (Cθ * t * Real.exp (-(1 / 9600 : ℝ) * Real.sqrt (Real.log t))) /
                (t * (Real.log t) ^ 2) :=
              div_le_div_of_nonneg_right hbd (by positivity)
          _ = Cθ * Real.exp (-(1 / 9600 : ℝ) * Real.sqrt (Real.log t)) / (Real.log t) ^ 2 := by
              field_simp [ht_pos.ne', hlt_pos.ne']
          _ ≤ Cθ * Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) / (Real.log t) ^ 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_le hCθ_pos.le) (sq_nonneg _)
          _ ≤ Cθ * Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) /
                ((Real.log X) ^ 2 / 4) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_lt
          _ = M := by dsimp [M]; ring
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hM_nn : 0 ≤ M := by dsimp [M]; positivity
      have hlen : (X - Real.sqrt X) * M ≤ X * M :=
        mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg X]) hM_nn
      have hinv_logX : (Real.log X)⁻¹ ≤ 2 :=
        le_trans (inv_anti₀ hlog2_pos (Real.log_le_log (by norm_num) hX)) inv_log_two_le_two
      have hXM : X * M ≤
          8 * Cθ * (X / Real.log X) * Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) := by
        have hrew : X * M =
            (4 * Cθ * (X / Real.log X) * Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X))) *
              (Real.log X)⁻¹ := by
          dsimp [M]
          field_simp [hlogX_pos.ne']
        rw [hrew]
        have hmul := mul_le_mul_of_nonneg_left hinv_logX
          (show 0 ≤ 4 * Cθ * (X / Real.log X) *
            Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) by positivity)
        linarith
      exact le_trans (le_trans (le_trans hnorm hmono) hlen) hXM
    linarith
  · -- Small range `2 ≤ X < 4`
    have hX_le4 : X ≤ 4 := le_of_not_ge hX4
    have hint := intervalIntegrable_theta_sub_id_div_mul_log_sq (by norm_num : (2 : ℝ) ≤ 2) hX
    have hnorm :
        |∫ t in (2 : ℝ)..X, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)| ≤
          ∫ t in (2 : ℝ)..X, ‖(chebyshevTheta t - t) / (t * (Real.log t) ^ 2)‖ := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm hX
          (f := fun t : ℝ => (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)))
    have hmono :
        ∫ t in (2 : ℝ)..X, ‖(chebyshevTheta t - t) / (t * (Real.log t) ^ 2)‖ ≤
          ∫ _t in (2 : ℝ)..X, (4 * Cθ) :=
      intervalIntegral.integral_mono_on hX hint.norm intervalIntegrable_const
        fun t ht => hpt_const t ht.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hbd_4C : |∫ t in (2 : ℝ)..X, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)| ≤ 4 * Cθ * X := by
      have hlen : (X - 2) * (4 * Cθ) ≤ 4 * Cθ * X := by nlinarith
      exact le_trans (le_trans hnorm hmono) hlen
    have hlogX_le2 : Real.log X ≤ 2 := by
      have hlog4 : Real.log 4 = Real.log 2 + Real.log 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      have h1 : Real.log X ≤ Real.log 4 := Real.log_le_log hX_pos hX_le4
      linarith [log_two_le_one]
    have hsqrt_le2 : Real.sqrt (Real.log X) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith⟩
    have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) :=
      le_trans exp_neg_one_ge_third (Real.exp_le_exp.mpr (by linarith))
    have hX_le_div : X ≤ 2 * (X / Real.log X) := by
      have h1 : X * Real.log X ≤ X * 2 := mul_le_mul_of_nonneg_left hlogX_le2 hX_pos.le
      have h2 := div_le_div_of_nonneg_right h1 hlogX_pos.le
      rw [mul_div_cancel_right₀ _ hlogX_pos.ne'] at h2
      linarith [show X * 2 / Real.log X = 2 * (X / Real.log X) by ring]
    calc |∫ t in (2 : ℝ)..X, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)|
        ≤ 4 * Cθ * X := hbd_4C
      _ ≤ 4 * Cθ * (2 * (X / Real.log X)) := mul_le_mul_of_nonneg_left hX_le_div (by positivity)
      _ = 24 * Cθ * (X / Real.log X) * (1 / 3 : ℝ) := by ring
      _ ≤ 24 * Cθ * (X / Real.log X) * Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)

/-- **THEOREM 2 (`primePi_sub_logIntegral_quant_div_log_unconditional` — UNCONDITIONAL)**:
    Explicit quantitative Prime Number Theorem for `π(X) - li(X)` with logarithmic saving:
    for every real `X ≥ 2`,
      `|π(X) - li(X)| ≤ 6 × 10¹⁸ · (X / log X) · exp(-(1 / 19200) √(log X))`. -/
theorem primePi_sub_logIntegral_quant_div_log_unconditional :
    ∀ X : ℝ, 2 ≤ X →
      |primePi X - logIntegral X| ≤
        (6000000000000000000 : ℝ) * (X / Real.log X) *
          Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) := by
  intro X hX
  set Cθ : ℝ := 200000000000000004
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hE_nn : 0 ≤ (X / Real.log X) * Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) := by
    positivity
  rw [primePi_sub_logIntegral_eq hX]
  -- Term 1: |(θ(X) - X) / log X|
  have hterm1 :
      |(chebyshevTheta X - X) / Real.log X| ≤
        Cθ * (X / Real.log X) * Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) := by
    rw [abs_div, abs_of_pos hlogX_pos]
    calc |chebyshevTheta X - X| / Real.log X
        ≤ (Cθ * X * Real.exp (-(1 / 9600 : ℝ) * Real.sqrt (Real.log X))) / Real.log X :=
          div_le_div_of_nonneg_right (chebyshevTheta_sub_id_quant_unconditional X hX) hlogX_pos.le
      _ = Cθ * (X / Real.log X) * Real.exp (-(1 / 9600 : ℝ) * Real.sqrt (Real.log X)) := by ring
      _ ≤ Cθ * (X / Real.log X) * Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) :=
          mul_le_mul_of_nonneg_left (exp_9600_le_exp_19200 X) (by positivity)
  -- Term 2: 2 / log 2 ≤ 16 · (X / log X) · exp(-(1/19200) √(log X)) ≤ Cθ · (...)
  have hterm2 :
      |2 / Real.log 2| ≤
        Cθ * (X / Real.log X) * Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [abs_of_pos (by positivity)]
    have h2_div : 2 / Real.log 2 ≤ 4 := by
      rw [div_eq_mul_inv]
      linarith [inv_log_two_le_two]
    have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt X := by
      rw [Real.le_sqrt (by norm_num) hX_pos.le]
      linarith
    have h1_le_E : (1 : ℝ) ≤
        4 * (X / Real.log X) * Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) :=
      le_trans h1_le_sqrt
        (le_trans (sqrt_le_four_div_log_mul_exp hX)
          (mul_le_mul_of_nonneg_left (exp_9600_le_exp_19200 X) (by positivity)))
    have h16 : (4 : ℝ) ≤
        16 * ((X / Real.log X) * Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X))) := by
      linarith [mul_le_mul_of_nonneg_left h1_le_E (by norm_num : (0 : ℝ) ≤ 4)]
    have h16_le_C : (16 : ℝ) ≤ Cθ := by dsimp [Cθ]; norm_num
    calc 2 / Real.log 2
        ≤ 4 := h2_div
      _ ≤ 16 * ((X / Real.log X) * Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X))) := h16
      _ ≤ Cθ * ((X / Real.log X) * Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X))) :=
          mul_le_mul_of_nonneg_right h16_le_C hE_nn
      _ = Cθ * (X / Real.log X) * Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) := by ring
  -- Term 3: Abel integral
  have hterm3 := integral_theta_sub_id_bound hX
  have htri1 := abs_add_le
    ((chebyshevTheta X - X) / Real.log X + 2 / Real.log 2)
    (∫ t in (2 : ℝ)..X, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))
  have htri2 := abs_add_le ((chebyshevTheta X - X) / Real.log X) (2 / Real.log 2)
  have hsum :
      |((chebyshevTheta X - X) / Real.log X + 2 / Real.log 2) +
          ∫ t in (2 : ℝ)..X, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)| ≤
        (26 * Cθ) * ((X / Real.log X) * Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X))) := by
    linarith
  have hcoef : 26 * Cθ ≤ (6000000000000000000 : ℝ) := by dsimp [Cθ]; norm_num
  calc |((chebyshevTheta X - X) / Real.log X + 2 / Real.log 2) +
          ∫ t in (2 : ℝ)..X, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)|
      ≤ (26 * Cθ) * ((X / Real.log X) * Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X))) := hsum
    _ ≤ (6000000000000000000 : ℝ) *
          ((X / Real.log X) * Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X))) :=
        mul_le_mul_of_nonneg_right hcoef hE_nn
    _ = (6000000000000000000 : ℝ) * (X / Real.log X) *
          Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) := by ring

/-- **THEOREM 3 (`primePi_sub_logIntegral_quant_unconditional` — UNCONDITIONAL)**:
    Classic de la Vallée Poussin form of the explicit Prime Number Theorem for `π(X) - li(X)`:
    for every real `X ≥ 2`,
      `|π(X) - li(X)| ≤ 12 × 10¹⁸ · X · exp(-(1 / 19200) √(log X))`. -/
theorem primePi_sub_logIntegral_quant_unconditional :
    ∀ X : ℝ, 2 ≤ X →
      |primePi X - logIntegral X| ≤
        (12000000000000000000 : ℝ) * X *
          Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) := by
  intro X hX
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv_logX : (Real.log X)⁻¹ ≤ 2 :=
    le_trans (inv_anti₀ hlog2_pos (Real.log_le_log (by norm_num) hX)) inv_log_two_le_two
  have hX_div : X / Real.log X ≤ 2 * X := by
    rw [div_eq_mul_inv]
    have := mul_le_mul_of_nonneg_left hinv_logX (show (0 : ℝ) ≤ X by linarith)
    linarith
  calc |primePi X - logIntegral X|
      ≤ (6000000000000000000 : ℝ) * (X / Real.log X) *
          Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) :=
        primePi_sub_logIntegral_quant_div_log_unconditional X hX
    _ ≤ (6000000000000000000 : ℝ) * (2 * X) *
          Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) := by
        gcongr
    _ = (12000000000000000000 : ℝ) * X *
          Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X)) := by ring

/-- **THEOREM 4 (`primeNumberTheorem_explicit_master` — UNCONDITIONAL)**:
    Master packaging of the full unconditional quantitative Prime Number Theorem chain
    (`ψ(X)`, `θ(X)`, and `π(X) - li(X)`) for all `X ≥ 2`. -/
theorem primeNumberTheorem_explicit_master :
    (∀ X : ℝ, 2 ≤ X →
      |PrimeCountingEquivModule.chebyshevPsi X - X| ≤
        (200000000000000000 : ℝ) * X * Real.exp (-(1 / 9600 : ℝ) * Real.sqrt (Real.log X))) ∧
    (∀ X : ℝ, 2 ≤ X →
      |chebyshevTheta X - X| ≤
        (200000000000000004 : ℝ) * X * Real.exp (-(1 / 9600 : ℝ) * Real.sqrt (Real.log X))) ∧
    (∀ X : ℝ, 2 ≤ X →
      |primePi X - logIntegral X| ≤
        (6000000000000000000 : ℝ) * (X / Real.log X) *
          Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X))) ∧
    (∀ X : ℝ, 2 ≤ X →
      |primePi X - logIntegral X| ≤
        (12000000000000000000 : ℝ) * X *
          Real.exp (-(1 / 19200 : ℝ) * Real.sqrt (Real.log X))) :=
  ⟨fun X hX => by
      rw [chebyshevPsi_eq_pntModule2_unconditional]
      exact chebyshevPsi_sub_id_quant_tight X hX,
   chebyshevTheta_sub_id_quant_unconditional,
   primePi_sub_logIntegral_quant_div_log_unconditional,
   primePi_sub_logIntegral_quant_unconditional⟩

end CompleteRiemannVerification.PrimeNumberTheoremPi

-- ============================================================================
-- KERNEL AXIOM AUDIT (5 TARGETS — STRICTLY [propext, Classical.choice, Quot.sound])
-- ============================================================================
#print axioms CompleteRiemannVerification.PrimeNumberTheoremPi.chebyshevPsi_eq_pntModule2_unconditional
#print axioms CompleteRiemannVerification.PrimeNumberTheoremPi.chebyshevTheta_sub_id_quant_unconditional
#print axioms CompleteRiemannVerification.PrimeNumberTheoremPi.primePi_sub_logIntegral_quant_div_log_unconditional
#print axioms CompleteRiemannVerification.PrimeNumberTheoremPi.primePi_sub_logIntegral_quant_unconditional
#print axioms CompleteRiemannVerification.PrimeNumberTheoremPi.primeNumberTheorem_explicit_master
