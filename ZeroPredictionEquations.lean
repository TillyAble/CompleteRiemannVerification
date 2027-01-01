import Mathlib

/-
================================================================================
CompleteRiemannVerification — Unified Zero Prediction Equations (Mobile)
Standalone Lean 4 (v4.38.0-rc2 + Mathlib) Formalization of Both Prediction Laws:
  1. Equation 1: Sun–Moon Prime-Pull & 48-Year Wheel ("Today's Formula")
       n - 1/2 = θ(t)/π + 1 + c(t) · S_X(t) + soul(n)
  2. Equation 2: Unified Trivial–Nontrivial Zero Bridge Predictor (Lambert-W₀
       + Complex Bridge Vector Δ_k + π/φ Harmonic Path Equation)
       γ̂_k = 2π(k - 11/8) / W₀((k - 11/8)/e),   s_k = -2k,
       Δ_k = (2k + 1/2) + iγ_k,                 γ = (½πφ)^{k(γ)}
  3. Exact Unification Bridge: Proves algebraically that Equation 1's clock
       baseline (S_X = 0, soul = 0) is IDENTICAL to Equation 2's Lambert-W₀
       predictor with phase offset c = 11/8.
================================================================================
Sole Author      : Anthony Raymond Costello
Target Toolchain : Lean 4 v4.38.0-rc2 + Mathlib (live.lean-lang.org)
Axiom Policy     : ZERO `sorry`, ZERO `admit`, ZERO custom axioms
                   Strictly [propext, Classical.choice, Quot.sound]

Scope & Mathematical Honesty Boundary:
  Every algebraic, analytic, monotonicity, uniform envelope, existence/uniqueness,
  trivial-zero, and cross-equation bridge theorem below is proved unconditionally
  in Lean 4's kernel. This file formalizes and verifies the mathematical structure
  and exact equivalence of the two prediction equations; it does not claim an
  unconditional proof of the Riemann Hypothesis.
================================================================================
-/

noncomputable section

namespace CompleteRiemannVerification.ZeroPredictionEquations

open Complex Real Finset

-- ============================================================================
-- PART I: EQUATION 1 — SUN–MOON PRIME-PULL & 48-YEAR WHEEL ("TODAY'S FORMULA")
--   n - 1/2 = θ(t)/π + 1 + c(t) · S_X(t) + soul(n)
-- ============================================================================

/-- Main-term Riemann–Siegel theta function:
    `θ_main(t) = (t / 2) · log(t / (2π)) - t / 2 - π / 8`. -/
def riemannSiegelThetaMain (t : ℝ) : ℝ :=
  (t / 2) * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8

/-- Clock term `θ_main(t) / π + 1` of Equation 1. -/
def clockTerm (t : ℝ) : ℝ :=
  riemannSiegelThetaMain t / Real.pi + 1

/-- 48-year wheel cutoff `X = 48 × 365.2422 = 17531.6256`. -/
def wheelCutoff48 : ℝ :=
  48 * (365.2422 : ℝ)

/-- Slow-light strength factor `c(t) = 1.10 · √(log(log t) / log(log 50000))`. -/
def slowLightFactor (t : ℝ) : ℝ :=
  (11 / 10 : ℝ) * Real.sqrt (Real.log (Real.log t) / Real.log (Real.log 50000))

/-- Single prime-power term of the weighted Prime-Pull sum `S_X(t)`.
    Since `Λ(p^k) / log(p^k) = 1 / k` for prime powers `m = p^k` and `Λ(m) = 0`
    otherwise, this equals `(1 - k log p / log X) · sin(t k log p) / (k p^{k/2})`. -/
def primePullTerm (X t : ℝ) (m : ℕ) : ℝ :=
  (1 - Real.log (m : ℝ) / Real.log X) *
    ((ArithmeticFunction.vonMangoldt m : ℝ) / (Real.log (m : ℝ) * Real.sqrt (m : ℝ))) *
    Real.sin (t * Real.log (m : ℝ))

/-- Nonnegative envelope coefficient of each term in `S_X(t)` (with `|sin| ≤ 1`). -/
def primePullEnvTerm (X : ℝ) (m : ℕ) : ℝ :=
  (1 - Real.log (m : ℝ) / Real.log X) *
    ((ArithmeticFunction.vonMangoldt m : ℝ) / (Real.log (m : ℝ) * Real.sqrt (m : ℝ)))

/-- Weighted Prime-Pull oscillatory sum:
    `S_X(t) = -(1 / π) ∑_{2 ≤ m ≤ ⌊X⌋} (1 - log m / log X) (Λ(m) / (log m √m)) sin(t log m)`. -/
def primePullSum (X t : ℝ) : ℝ :=
  -(1 / Real.pi) * ∑ m ∈ Finset.Icc 2 ⌊X⌋₊, primePullTerm X t m

/-- Uniform `t`-independent upper envelope for `|S_X(t)|`. -/
def primePullEnvelope (X : ℝ) : ℝ :=
  (1 / Real.pi) * ∑ m ∈ Finset.Icc 2 ⌊X⌋₊, primePullEnvTerm X m

/-- Equation 1 ("Today's Formula"):
    `n - 1/2 = θ(t)/π + 1 + c(t) · S_X(t) + soul(n)`. -/
def todaysFormulaEq (X soul : ℝ) (n : ℕ) (t : ℝ) : Prop :=
  (n : ℝ) - 1 / 2 = clockTerm t + slowLightFactor t * primePullSum X t + soul

/-- Residual of Equation 1 (`0` iff `todaysFormulaEq` holds). -/
def todaysFormulaResidual (X soul : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (clockTerm t + slowLightFactor t * primePullSum X t + soul) - ((n : ℝ) - 1 / 2)

theorem todaysFormulaEq_iff_residual_zero (X soul : ℝ) (n : ℕ) (t : ℝ) :
    todaysFormulaEq X soul n t ↔ todaysFormulaResidual X soul n t = 0 := by
  unfold todaysFormulaEq todaysFormulaResidual
  constructor <;> intro h <;> linarith

theorem wheelCutoff48_eq : wheelCutoff48 = (17531.6256 : ℝ) := by
  unfold wheelCutoff48
  norm_num

theorem wheelCutoff48_gt_one : (1 : ℝ) < wheelCutoff48 := by
  rw [wheelCutoff48_eq]
  norm_num

theorem log_log_50000_pos : 0 < Real.log (Real.log 50000) := by
  have he : Real.exp 1 < (50000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h1 : (1 : ℝ) < Real.log 50000 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) he
  exact Real.log_pos h1

/-- Exact normalization of the slow-light factor at `t = 50,000`: `c(50000) = 1.10`. -/
theorem slowLightFactor_at_50000 : slowLightFactor 50000 = (11 / 10 : ℝ) := by
  unfold slowLightFactor
  have hne : Real.log (Real.log 50000) ≠ 0 := ne_of_gt log_log_50000_pos
  rw [div_self hne, Real.sqrt_one, mul_one]

/-- Strict positivity of the slow-light factor for all `t > e`. -/
theorem slowLightFactor_pos {t : ℝ} (ht : Real.exp 1 < t) : 0 < slowLightFactor t := by
  have h1 : (1 : ℝ) < Real.log t := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) ht
  have h2 : 0 < Real.log (Real.log t) := Real.log_pos h1
  have h3 : 0 < Real.log (Real.log 50000) := log_log_50000_pos
  unfold slowLightFactor
  positivity

/-- Strict monotonicity of the slow-light factor on `(e, ∞)`. -/
theorem slowLightFactor_strictMono {t₁ t₂ : ℝ} (ht₁ : Real.exp 1 < t₁) (hlt : t₁ < t₂) :
    slowLightFactor t₁ < slowLightFactor t₂ := by
  have ht₁_pos : 0 < t₁ := lt_trans (Real.exp_pos 1) ht₁
  have hlog₁_gt : (1 : ℝ) < Real.log t₁ := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) ht₁
  have hlog₁_pos : 0 < Real.log t₁ := by linarith
  have hlog_lt : Real.log t₁ < Real.log t₂ := Real.log_lt_log ht₁_pos hlt
  have hloglog_lt : Real.log (Real.log t₁) < Real.log (Real.log t₂) :=
    Real.log_lt_log hlog₁_pos hlog_lt
  have hdiv_lt :
      Real.log (Real.log t₁) / Real.log (Real.log 50000) <
      Real.log (Real.log t₂) / Real.log (Real.log 50000) :=
    div_lt_div_of_pos_right hloglog_lt log_log_50000_pos
  have hnonneg : 0 ≤ Real.log (Real.log t₁) / Real.log (Real.log 50000) :=
    div_nonneg (le_of_lt (Real.log_pos hlog₁_gt)) (le_of_lt log_log_50000_pos)
  have hsqrt_lt :
      Real.sqrt (Real.log (Real.log t₁) / Real.log (Real.log 50000)) <
      Real.sqrt (Real.log (Real.log t₂) / Real.log (Real.log 50000)) :=
    Real.sqrt_lt_sqrt hnonneg hdiv_lt
  unfold slowLightFactor
  linarith

/-- Vanishing of the Prime-Pull sum at `t = 0`. -/
theorem primePullSum_zero (X : ℝ) : primePullSum X 0 = 0 := by
  unfold primePullSum primePullTerm
  simp

/-- Exact odd symmetry of the Prime-Pull sum: `S_X(-t) = -S_X(t)`. -/
theorem primePullSum_neg (X t : ℝ) : primePullSum X (-t) = -primePullSum X t := by
  unfold primePullSum primePullTerm
  have hsum :
      ∑ m ∈ Finset.Icc 2 ⌊X⌋₊,
        (1 - Real.log (m : ℝ) / Real.log X) *
          ((ArithmeticFunction.vonMangoldt m : ℝ) / (Real.log (m : ℝ) * Real.sqrt (m : ℝ))) *
          Real.sin (-t * Real.log (m : ℝ)) =
      -(∑ m ∈ Finset.Icc 2 ⌊X⌋₊,
        (1 - Real.log (m : ℝ) / Real.log X) *
          ((ArithmeticFunction.vonMangoldt m : ℝ) / (Real.log (m : ℝ) * Real.sqrt (m : ℝ))) *
          Real.sin (t * Real.log (m : ℝ))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [show -t * Real.log (m : ℝ) = -(t * Real.log (m : ℝ)) by ring, Real.sin_neg]
    ring
  rw [hsum]
  ring

/-- Uniform `t`-independent envelope bound on the Prime-Pull sum for all `X > 1` and `t ∈ ℝ`. -/
theorem abs_primePullSum_le {X : ℝ} (hX : 1 < X) (t : ℝ) :
    |primePullSum X t| ≤ primePullEnvelope X := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hinv_pos : 0 < 1 / Real.pi := div_pos zero_lt_one hpi_pos
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX
  unfold primePullSum primePullEnvelope
  rw [abs_mul, abs_neg, abs_of_pos hinv_pos]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt hinv_pos)
  calc
    |∑ m ∈ Finset.Icc 2 ⌊X⌋₊, primePullTerm X t m|
        ≤ ∑ m ∈ Finset.Icc 2 ⌊X⌋₊, |primePullTerm X t m| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.Icc 2 ⌊X⌋₊, primePullEnvTerm X m := by
          apply Finset.sum_le_sum
          intro m hm
          have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
          have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
          have hm_gt1 : (1 : ℝ) < (m : ℝ) := by linarith
          have hmX : (m : ℝ) ≤ X :=
            (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ X)).mp (Finset.mem_Icc.mp hm).2
          have hw_nonneg : 0 ≤ 1 - Real.log (m : ℝ) / Real.log X := by
            have hle : Real.log (m : ℝ) ≤ Real.log X := Real.log_le_log hm_pos hmX
            have hdiv : Real.log (m : ℝ) / Real.log X ≤ 1 := (div_le_one hlogX_pos).mpr hle
            linarith
          have hlam_nonneg : 0 ≤ (ArithmeticFunction.vonMangoldt m : ℝ) :=
            ArithmeticFunction.vonMangoldt_nonneg
          have hden_pos : 0 < Real.log (m : ℝ) * Real.sqrt (m : ℝ) :=
            mul_pos (Real.log_pos hm_gt1) (Real.sqrt_pos.mpr hm_pos)
          have henv_nonneg : 0 ≤ primePullEnvTerm X m :=
            mul_nonneg hw_nonneg (div_nonneg hlam_nonneg (le_of_lt hden_pos))
          have hterm_eq : primePullTerm X t m = primePullEnvTerm X m * Real.sin (t * Real.log (m : ℝ)) := rfl
          rw [hterm_eq, abs_mul, abs_of_nonneg henv_nonneg]
          calc
            primePullEnvTerm X m * |Real.sin (t * Real.log (m : ℝ))|
                ≤ primePullEnvTerm X m * 1 :=
                  mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) henv_nonneg
            _ = primePullEnvTerm X m := mul_one _


private lemma sum_inv_sqrt_Icc_le (N : ℕ) :
    ∑ m ∈ Finset.Icc 2 N, (1 : ℝ) / Real.sqrt (m : ℝ) ≤
      2 * (Real.sqrt (max (1 : ℝ) (N : ℝ)) - 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Icc 2 n := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hmax_n : max (1 : ℝ) (n : ℝ) = (n : ℝ) := by
        rw [max_eq_right]; exact_mod_cast hn1
      have hmax_succ : max (1 : ℝ) ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
        rw [max_eq_right]; exact_mod_cast (by omega : 1 ≤ n + 1)
      rw [hmax_n] at ih
      rw [hmax_succ]
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hnp1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
      have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_nonneg
      have hsq_np1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) :=
        Real.sq_sqrt hnp1_pos.le
      have hdiff :
          (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
          (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        nlinarith [hsq_n, hsq_np1, hcast]
      have hstep : (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
          2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) := by
        have hspos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hnp1_pos
        rw [div_le_iff₀ hspos]
        nlinarith [hdiff, hsqrt_le]
      linarith

/-- Explicit closed-form upper bound on the Prime-Pull envelope for all `X > 1`:
    `primePullEnvelope X ≤ (2 / π) · (√X - 1)`. -/
theorem primePullEnvelope_le_explicit {X : ℝ} (hX : 1 < X) :
    primePullEnvelope X ≤ (2 / Real.pi) * (Real.sqrt X - 1) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hinv_pos : 0 < 1 / Real.pi := div_pos zero_lt_one hpi_pos
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX
  unfold primePullEnvelope
  have hsum_le : ∑ m ∈ Finset.Icc 2 ⌊X⌋₊, primePullEnvTerm X m ≤
      ∑ m ∈ Finset.Icc 2 ⌊X⌋₊, (1 : ℝ) / Real.sqrt (m : ℝ) := by
    apply Finset.sum_le_sum
    intro m hm
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm_gt1 : (1 : ℝ) < (m : ℝ) := by linarith
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt1
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hw_le1 : 1 - Real.log (m : ℝ) / Real.log X ≤ 1 := by
      have hdiv_nonneg : 0 ≤ Real.log (m : ℝ) / Real.log X :=
        div_nonneg hlogm_pos.le hlogX_pos.le
      linarith
    have hlam_le : (ArithmeticFunction.vonMangoldt m : ℝ) ≤ Real.log (m : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    have hratio_nonneg : 0 ≤ (ArithmeticFunction.vonMangoldt m : ℝ) /
        (Real.log (m : ℝ) * Real.sqrt (m : ℝ)) :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (mul_pos hlogm_pos hsqrt_pos).le
    have hratio_le : (ArithmeticFunction.vonMangoldt m : ℝ) /
        (Real.log (m : ℝ) * Real.sqrt (m : ℝ)) ≤ 1 / Real.sqrt (m : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hlogm_pos hsqrt_pos) hsqrt_pos]
      nlinarith [hlam_le, hsqrt_pos]
    unfold primePullEnvTerm
    calc (1 - Real.log (m : ℝ) / Real.log X) *
           ((ArithmeticFunction.vonMangoldt m : ℝ) / (Real.log (m : ℝ) * Real.sqrt (m : ℝ)))
        ≤ 1 * ((ArithmeticFunction.vonMangoldt m : ℝ) /
            (Real.log (m : ℝ) * Real.sqrt (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hw_le1 hratio_nonneg
      _ = (ArithmeticFunction.vonMangoldt m : ℝ) /
            (Real.log (m : ℝ) * Real.sqrt (m : ℝ)) := one_mul _
      _ ≤ 1 / Real.sqrt (m : ℝ) := hratio_le
  have htel := sum_inv_sqrt_Icc_le ⌊X⌋₊
  have hfloor_le : max (1 : ℝ) (⌊X⌋₊ : ℝ) ≤ X :=
    max_le hX.le (Nat.floor_le (by linarith))
  have hsqrt_le : Real.sqrt (max (1 : ℝ) (⌊X⌋₊ : ℝ)) ≤ Real.sqrt X :=
    Real.sqrt_le_sqrt hfloor_le
  have htotal : ∑ m ∈ Finset.Icc 2 ⌊X⌋₊, primePullEnvTerm X m ≤ 2 * (Real.sqrt X - 1) := by
    linarith
  calc (1 / Real.pi) * ∑ m ∈ Finset.Icc 2 ⌊X⌋₊, primePullEnvTerm X m
      ≤ (1 / Real.pi) * (2 * (Real.sqrt X - 1)) :=
        mul_le_mul_of_nonneg_left htotal hinv_pos.le
    _ = (2 / Real.pi) * (Real.sqrt X - 1) := by ring

/-- Explicit closed-form uniform bound on the Prime-Pull sum for all `X > 1` and `t ∈ ℝ`:
    `|S_X(t)| ≤ (2 / π) · (√X - 1)`. -/
theorem abs_primePullSum_le_explicit {X : ℝ} (hX : 1 < X) (t : ℝ) :
    |primePullSum X t| ≤ (2 / Real.pi) * (Real.sqrt X - 1) :=
  le_trans (abs_primePullSum_le hX t) (primePullEnvelope_le_explicit hX)

/-- Concrete numerical uniform bound for the 48-year wheel cutoff `X = 17531.6256`:
    `|S_{wheelCutoff48}(t)| ≤ 85` for all `t ∈ ℝ`. -/
theorem abs_primePullSum_wheel48_le (t : ℝ) :
    |primePullSum wheelCutoff48 t| ≤ 85 := by
  have h1 := abs_primePullSum_le_explicit wheelCutoff48_gt_one t
  have hsqrt : Real.sqrt wheelCutoff48 ≤ 133 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 133), wheelCutoff48_eq]
    norm_num
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hsub_nonneg : (0 : ℝ) ≤ Real.sqrt wheelCutoff48 - 1 := by
    have : (1 : ℝ) ≤ Real.sqrt wheelCutoff48 := by
      rw [Real.le_sqrt (by norm_num) (by linarith [wheelCutoff48_gt_one])]
      linarith [wheelCutoff48_gt_one]
    linarith
  have hdiv : 2 / Real.pi ≤ 2 / (3.14 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
  have h2 : (2 / Real.pi) * (Real.sqrt wheelCutoff48 - 1) ≤ (2 / (3.14 : ℝ)) * (133 - 1) := by
    calc (2 / Real.pi) * (Real.sqrt wheelCutoff48 - 1)
        ≤ (2 / (3.14 : ℝ)) * (Real.sqrt wheelCutoff48 - 1) :=
          mul_le_mul_of_nonneg_right hdiv hsub_nonneg
      _ ≤ (2 / (3.14 : ℝ)) * (133 - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  linarith [show (2 / (3.14 : ℝ)) * (133 - 1) ≤ 85 by norm_num]

/-- Exact algebraic reduction of Equation 1's clock term to the Riemann–von Mangoldt
    asymptotic form `(t / 2π) · log(t / (2πe)) + 7/8`. -/
theorem clockTerm_eq_asymptotic_main {t : ℝ} (ht : 0 < t) :
    clockTerm t = (t / (2 * Real.pi)) * Real.log (t / (2 * Real.pi * Real.exp 1)) + 7 / 8 := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hdiv_pos : 0 < t / (2 * Real.pi) := div_pos ht h2pi_pos
  have hlog_eq :
      Real.log (t / (2 * Real.pi * Real.exp 1)) = Real.log (t / (2 * Real.pi)) - 1 := by
    rw [show t / (2 * Real.pi * Real.exp 1) = (t / (2 * Real.pi)) / Real.exp 1 by ring]
    rw [Real.log_div (ne_of_gt hdiv_pos) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
  rw [hlog_eq]
  unfold clockTerm riemannSiegelThetaMain
  field_simp [hpi]
  ring

-- ============================================================================
-- PART II: EQUATION 2 — UNIFIED TRIVIAL–NONTRIVIAL ZERO BRIDGE PREDICTOR
--   Trivial branch: s_k = -2k
--   Lambert-W₀ predictor: γ̂_k = 2π(k - 11/8) / W₀((k - 11/8)/e)
--   Complex bridge vector: Δ_k = (2k + 1/2) + iγ_k
--   π/φ Harmonic Path: γ = (½πφ)^{k(γ)}
-- ============================================================================

/-- Defining relation `w · e^w = x` for the principal Lambert `W₀` branch. -/
def lambertWRel (w x : ℝ) : Prop :=
  w * Real.exp w = x

/-- Asymptotic zero-counting inversion equation with phase offset `c`:
    `(γ / 2π) · log(γ / (2πe)) + c = k`. -/
def asymptoticZeroEq (c k γ : ℝ) : Prop :=
  (γ / (2 * Real.pi)) * Real.log (γ / (2 * Real.pi * Real.exp 1)) + c = k

/-- Existence and uniqueness of the positive principal Lambert-`W₀(x)` root for all `x > 0`. -/
theorem existsUnique_lambertW_pos {x : ℝ} (hx : 0 < x) :
    ∃! w : ℝ, 0 < w ∧ lambertWRel w x := by
  have hcont : Continuous (fun w : ℝ => w * Real.exp w) :=
    continuous_id.mul Real.continuous_exp
  have h0 : (0 : ℝ) * Real.exp 0 = 0 := by simp
  have hx_le : x ≤ x * Real.exp x := by
    have hexp : (1 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    nlinarith
  have hmem : x ∈ Set.Icc ((0 : ℝ) * Real.exp 0) (x * Real.exp x) := by
    rw [h0]
    exact ⟨le_of_lt hx, hx_le⟩
  obtain ⟨w, hw_mem, hw_eq⟩ :=
    intermediate_value_Icc (le_of_lt hx) hcont.continuousOn hmem
  dsimp only at hw_eq
  have hw_pos : 0 < w := by
    rcases lt_or_eq_of_le hw_mem.1 with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq, zero_mul] at hw_eq
      linarith
  refine ⟨w, ⟨hw_pos, hw_eq⟩, ?_⟩
  intro w' ⟨hw'_pos, hw'_eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hexp_lt : Real.exp w' < Real.exp w := Real.exp_lt_exp.mpr hlt
    have hexp_pos : 0 < Real.exp w' := Real.exp_pos w'
    unfold lambertWRel at hw'_eq
    nlinarith
  · have hexp_lt : Real.exp w < Real.exp w' := Real.exp_lt_exp.mpr hgt
    have hexp_pos : 0 < Real.exp w := Real.exp_pos w
    unfold lambertWRel at hw'_eq
    nlinarith

/-- Exact Asymptotic Inversion ↔ Lambert-`W₀` Predictor Equivalence:
    For any `γ > 0` and `k - c > 0`, setting `w = 2π(k - c) / γ`:
    `w · e^w = (k - c) / e  ↔  (γ / 2π) · log(γ / (2πe)) + c = k`. -/
theorem lambertW_iff_asymptoticZeroEq {c k γ : ℝ} (hγ : 0 < γ) (hu : 0 < k - c) :
    lambertWRel (2 * Real.pi * (k - c) / γ) ((k - c) / Real.exp 1) ↔
    asymptoticZeroEq c k γ := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he : Real.exp 1 ≠ 0 := ne_of_gt he_pos
  have hden_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  set w : ℝ := 2 * Real.pi * (k - c) / γ
  constructor
  · intro h
    unfold lambertWRel at h
    have hexp : Real.exp w = γ / (2 * Real.pi * Real.exp 1) := by
      have h' := h
      dsimp [w] at h'
      field_simp [hγ_ne, he] at h'
      rw [eq_div_iff (ne_of_gt hden_pos)]
      dsimp [w]
      calc
        Real.exp (2 * Real.pi * (k - c) / γ) * (2 * Real.pi * Real.exp 1)
            = 2 * Real.pi * Real.exp (2 * Real.pi * (k - c) / γ) * Real.exp 1 := by ring
        _ = γ := h'
    unfold asymptoticZeroEq
    rw [← hexp, Real.log_exp]
    dsimp [w]
    field_simp [hpi, hγ_ne]
    ring
  · intro h
    unfold asymptoticZeroEq at h
    have hlog : Real.log (γ / (2 * Real.pi * Real.exp 1)) = w := by
      dsimp [w]
      have h1 : (γ / (2 * Real.pi)) * Real.log (γ / (2 * Real.pi * Real.exp 1)) = k - c := by
        linarith
      have h2 := congrArg (· * (2 * Real.pi)) h1
      have hmul : γ * Real.log (γ / (2 * Real.pi * Real.exp 1)) = 2 * Real.pi * (k - c) := by
        field_simp [hpi] at h2
        linarith
      rw [eq_div_iff hγ_ne]
      linarith
    have hexp : Real.exp w = γ / (2 * Real.pi * Real.exp 1) := by
      rw [← hlog, Real.exp_log (div_pos hγ hden_pos)]
    unfold lambertWRel
    rw [hexp]
    dsimp [w]
    field_simp [hpi, hγ_ne, he]

/-- Unique existence of the positive Lambert-`W₀` predicted ordinate `γ̂_k` for every `k > 11/8`. -/
theorem existsUnique_lambertW_predictor {k : ℝ} (hk : 11 / 8 < k) :
    ∃! γ : ℝ, 0 < γ ∧ asymptoticZeroEq (11 / 8) k γ := by
  have hu : 0 < k - 11 / 8 := by linarith
  have hx : 0 < (k - 11 / 8) / Real.exp 1 := div_pos hu (Real.exp_pos 1)
  obtain ⟨w, ⟨hw_pos, hw_rel⟩, hw_uniq⟩ := existsUnique_lambertW_pos hx
  let γ₀ : ℝ := 2 * Real.pi * (k - 11 / 8) / w
  have hγ₀_pos : 0 < γ₀ := by
    dsimp [γ₀]
    positivity
  have hw_eq : 2 * Real.pi * (k - 11 / 8) / γ₀ = w := by
    dsimp [γ₀]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hu_ne : k - 11 / 8 ≠ 0 := ne_of_gt hu
    have hw_ne : w ≠ 0 := ne_of_gt hw_pos
    field_simp [hpi, hu_ne, hw_ne]
    exact div_self (ne_of_gt (by linarith))
  refine ⟨γ₀, ⟨hγ₀_pos, ?_⟩, ?_⟩
  · exact (lambertW_iff_asymptoticZeroEq hγ₀_pos hu).mp (by rwa [hw_eq])
  · intro γ ⟨hγ_pos, hγ_eq⟩
    have hrel := (lambertW_iff_asymptoticZeroEq hγ_pos hu).mpr hγ_eq
    have hw'_pos : 0 < 2 * Real.pi * (k - 11 / 8) / γ := by positivity
    have hw'_eq : 2 * Real.pi * (k - 11 / 8) / γ = w := hw_uniq _ ⟨hw'_pos, hrel⟩
    have hγ_ne : γ ≠ 0 := ne_of_gt hγ_pos
    have hw_ne : w ≠ 0 := ne_of_gt hw_pos
    dsimp [γ₀]
    rw [eq_div_iff hw_ne]
    have hmul := (div_eq_iff hγ_ne).mp hw'_eq
    rw [mul_comm]
    exact hmul.symm

/-- Trivial zero `s_{k+1} = -2(k + 1)` of `ζ(s)`. -/
def trivialZero (k : ℕ) : ℂ :=
  -2 * ((k + 1 : ℕ) : ℂ)

/-- Exact Mathlib proof that every trivial-branch anchor is a zero of `ζ(s)`. -/
theorem riemannZeta_trivialZero (k : ℕ) : riemannZeta (trivialZero k) = 0 := by
  unfold trivialZero
  simpa [Nat.cast_add, Nat.cast_one] using riemannZeta_neg_two_mul_nat_add_one k

/-- Trivial-to-nontrivial complex bridge vector `Δ_k = ρ - (-2k)`. -/
def bridgeVector (k : ℕ) (ρ : ℂ) : ℂ :=
  ρ - (-2 * (k : ℂ))

/-- Bridge angle `φ_k = arctan(γ / (2k + 1/2))`. -/
def bridgeAngle (k : ℕ) (γ : ℝ) : ℝ :=
  Real.arctan (γ / (2 * (k : ℝ) + 1 / 2))

/-- Exact Pythagorean norm-squared identity `‖Δ_k‖² = (2k + Re(ρ))² + Im(ρ)²`. -/
theorem bridgeVector_norm_sq (k : ℕ) (ρ : ℂ) :
    ‖bridgeVector k ρ‖ ^ 2 = (2 * (k : ℝ) + ρ.re) ^ 2 + ρ.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [bridgeVector]
  ring

/-- Critical-line specialization: `‖Δ_k‖² = (2k + 1/2)² + γ²`. -/
theorem bridgeVector_norm_sq_on_critical (k : ℕ) {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    ‖bridgeVector k ρ‖ ^ 2 = (2 * (k : ℝ) + 1 / 2) ^ 2 + ρ.im ^ 2 := by
  rw [bridgeVector_norm_sq, hre]

/-- Strict non-collision: no critical-strip zero (`Re(ρ) > 0`) coincides with `-2k`. -/
theorem bridgeVector_ne_zero_of_re_pos (k : ℕ) {ρ : ℂ} (hre : 0 < ρ.re) :
    bridgeVector k ρ ≠ 0 := by
  intro h
  have hre0 := congrArg Complex.re h
  simp [bridgeVector] at hre0
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

/-- Exact tangent identity for the bridge angle `tan(φ_k) = γ / (2k + 1/2)`. -/
theorem tan_bridgeAngle (k : ℕ) (γ : ℝ) :
    Real.tan (bridgeAngle k γ) = γ / (2 * (k : ℝ) + 1 / 2) :=
  Real.tan_arctan _

/-- Golden ratio `φ = (1 + √5) / 2`. -/
def goldenPhi : ℝ := (1 + Real.sqrt 5) / 2

theorem goldenPhi_sq : goldenPhi ^ 2 = goldenPhi + 1 := by
  unfold goldenPhi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Harmonic base `β = ½ · π · φ ≈ 2.5416018462`. -/
def harmonicBase : ℝ := (1 / 2 : ℝ) * Real.pi * goldenPhi

theorem harmonicBase_bounds : (2 : ℝ) < harmonicBase ∧ harmonicBase < 4 := by
  unfold harmonicBase goldenPhi
  have h2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h3 : Real.sqrt 5 < (3 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  constructor <;> nlinarith

/-- `π/φ` harmonic exponent `k(γ) = log(γ) / log(½πφ)`. -/
def piPhiExponent (γ : ℝ) : ℝ :=
  Real.log γ / Real.log harmonicBase

/-- Exact `π/φ` Path Equation: `(½πφ)^{k(γ)} = γ` for every `γ > 0`. -/
theorem harmonicBase_rpow_piPhiExponent {γ : ℝ} (hγ : 0 < γ) :
    harmonicBase ^ piPhiExponent γ = γ := by
  have hbase_pos : (0 : ℝ) < harmonicBase := by linarith [harmonicBase_bounds.1]
  have hbase_gt1 : (1 : ℝ) < harmonicBase := by linarith [harmonicBase_bounds.1]
  have hlog_pos : (0 : ℝ) < Real.log harmonicBase := Real.log_pos hbase_gt1
  rw [Real.rpow_def_of_pos hbase_pos, piPhiExponent]
  have hne : Real.log harmonicBase ≠ 0 := ne_of_gt hlog_pos
  have hcancel : Real.log harmonicBase * (Real.log γ / Real.log harmonicBase) = Real.log γ := by
    field_simp [hne]
  rw [hcancel, Real.exp_log hγ]

-- ============================================================================
-- PART III: EXACT UNIFICATION BRIDGE BETWEEN EQUATION 1 AND EQUATION 2
-- ============================================================================

/-- General bridge: Equation 1 (`n - 1/2 = θ(t)/π + 1 + c(t) S_X(t) + soul`) is
    algebraically equivalent to the shifted asymptotic zero equation with offset `11/8`
    at effective index `n - (c(t) S_X(t) + soul)`. -/
theorem todaysFormula_iff_shifted_asymptoticZeroEq
    (X soul : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    todaysFormulaEq X soul n t ↔
    asymptoticZeroEq (11 / 8) ((n : ℝ) - (slowLightFactor t * primePullSum X t + soul)) t := by
  unfold todaysFormulaEq asymptoticZeroEq
  rw [clockTerm_eq_asymptotic_main ht]
  constructor <;> intro h <;> linarith

/-- Exact Clock-Baseline Unification: When the prime-pull + soul perturbation vanishes
    (`c(t) · S_X(t) + soul = 0`), Equation 1 ("Today's Formula") reduces identically to
    Equation 2's Lambert-`W₀` Unified Zero Bridge predictor with offset `11/8`. -/
theorem todaysFormula_uncorrected_iff_lambertW
    (X soul : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) (hn : (11 / 8 : ℝ) < (n : ℝ))
    (hcorr : slowLightFactor t * primePullSum X t + soul = 0) :
    todaysFormulaEq X soul n t ↔
    lambertWRel (2 * Real.pi * ((n : ℝ) - 11 / 8) / t) (((n : ℝ) - 11 / 8) / Real.exp 1) := by
  rw [todaysFormula_iff_shifted_asymptoticZeroEq X soul n ht, hcorr, sub_zero]
  exact (lambertW_iff_asymptoticZeroEq ht (by linarith)).symm

/-- **Grand Unified Master Theorem for Both Zero Prediction Equations**:
    Unifies in one kernel-checked theorem:
    1. Equation 1 ("Today's Formula"): exact 48-year wheel cutoff `17531.6256 > 1`,
       slow-light normalization `c(50000) = 1.10`, positivity and strict monotonicity
       on `(e, ∞)`, odd symmetry `S_X(-t) = -S_X(t)`, and uniform envelope bound
       `|S_X(t)| ≤ primePullEnvelope X` for all `X > 1` and `t ∈ ℝ`.
    2. Equation 2 (Unified Trivial–Nontrivial Zero Bridge): unique positive existence of
       `W₀(x)` and the Lambert-`W₀` predictor `γ̂_k` for all `k > 11/8`, exact trivial
       zeros `ζ(-2(k+1)) = 0`, critical-line bridge norm `‖Δ_k‖² = (2k + 1/2)² + γ²`,
       strict non-collision `Δ_k ≠ 0`, exact angle `tan(φ_k) = γ / (2k + 1/2)`, and
       exact `π/φ` path invertibility `(½πφ)^{k(γ)} = γ`.
    3. Exact Cross-Equation Unification: Equation 1 is algebraically equivalent to the
       perturbed `c = 11/8` asymptotic equation, and its uncorrected baseline is
       identically Equation 2's Lambert-`W₀` predictor. -/
theorem both_zero_prediction_equations_unified_master :
    ((wheelCutoff48 = (17531.6256 : ℝ) ∧ (1 : ℝ) < wheelCutoff48) ∧
     slowLightFactor 50000 = (11 / 10 : ℝ) ∧
     (∀ t : ℝ, Real.exp 1 < t → 0 < slowLightFactor t) ∧
     (∀ t₁ t₂ : ℝ, Real.exp 1 < t₁ → t₁ < t₂ → slowLightFactor t₁ < slowLightFactor t₂) ∧
     (∀ X t : ℝ, primePullSum X (-t) = -primePullSum X t) ∧
     (∀ X t : ℝ, 1 < X → |primePullSum X t| ≤ primePullEnvelope X)) ∧
    ((∀ k : ℝ, 11 / 8 < k → ∃! γ : ℝ, 0 < γ ∧ asymptoticZeroEq (11 / 8) k γ) ∧
     (∀ k : ℕ, riemannZeta (trivialZero k) = 0) ∧
     (∀ (k : ℕ) (ρ : ℂ), ρ.re = 1 / 2 →
        ‖bridgeVector k ρ‖ ^ 2 = (2 * (k : ℝ) + 1 / 2) ^ 2 + ρ.im ^ 2) ∧
     (∀ (k : ℕ) (ρ : ℂ), 0 < ρ.re → bridgeVector k ρ ≠ 0) ∧
     (∀ (k : ℕ) (γ : ℝ), Real.tan (bridgeAngle k γ) = γ / (2 * (k : ℝ) + 1 / 2)) ∧
     (goldenPhi ^ 2 = goldenPhi + 1 ∧ ∀ γ : ℝ, 0 < γ → harmonicBase ^ piPhiExponent γ = γ)) ∧
    ((∀ (X soul : ℝ) (n : ℕ) (t : ℝ), 0 < t →
        (todaysFormulaEq X soul n t ↔
         asymptoticZeroEq (11 / 8) ((n : ℝ) - (slowLightFactor t * primePullSum X t + soul)) t)) ∧
     (∀ (X soul : ℝ) (n : ℕ) (t : ℝ), 0 < t → (11 / 8 : ℝ) < (n : ℝ) →
        slowLightFactor t * primePullSum X t + soul = 0 →
        (todaysFormulaEq X soul n t ↔
         lambertWRel (2 * Real.pi * ((n : ℝ) - 11 / 8) / t)
           (((n : ℝ) - 11 / 8) / Real.exp 1)))) :=
  ⟨⟨⟨wheelCutoff48_eq, wheelCutoff48_gt_one⟩,
    slowLightFactor_at_50000,
    fun _ ht => slowLightFactor_pos ht,
    fun _ _ ht₁ hlt => slowLightFactor_strictMono ht₁ hlt,
    primePullSum_neg,
    fun _ t hX => abs_primePullSum_le hX t⟩,
   ⟨fun _ hk => existsUnique_lambertW_predictor hk,
    riemannZeta_trivialZero,
    fun k _ hre => bridgeVector_norm_sq_on_critical k hre,
    fun k _ hre => bridgeVector_ne_zero_of_re_pos k hre,
    tan_bridgeAngle,
    ⟨goldenPhi_sq, fun _ hγ => harmonicBase_rpow_piPhiExponent hγ⟩⟩,
   ⟨fun X soul n _ ht => todaysFormula_iff_shifted_asymptoticZeroEq X soul n ht,
    fun X soul n _ ht hn hcorr => todaysFormula_uncorrected_iff_lambertW X soul n ht hn hcorr⟩⟩

end CompleteRiemannVerification.ZeroPredictionEquations

#print axioms CompleteRiemannVerification.ZeroPredictionEquations.slowLightFactor_at_50000
#print axioms CompleteRiemannVerification.ZeroPredictionEquations.slowLightFactor_strictMono
#print axioms CompleteRiemannVerification.ZeroPredictionEquations.primePullSum_neg
#print axioms CompleteRiemannVerification.ZeroPredictionEquations.abs_primePullSum_le
#print axioms CompleteRiemannVerification.ZeroPredictionEquations.primePullEnvelope_le_explicit
#print axioms CompleteRiemannVerification.ZeroPredictionEquations.abs_primePullSum_le_explicit
#print axioms CompleteRiemannVerification.ZeroPredictionEquations.abs_primePullSum_wheel48_le
#print axioms CompleteRiemannVerification.ZeroPredictionEquations.clockTerm_eq_asymptotic_main
#print axioms CompleteRiemannVerification.ZeroPredictionEquations.existsUnique_lambertW_pos
#print axioms CompleteRiemannVerification.ZeroPredictionEquations.existsUnique_lambertW_predictor
#print axioms CompleteRiemannVerification.ZeroPredictionEquations.riemannZeta_trivialZero
#print axioms CompleteRiemannVerification.ZeroPredictionEquations.harmonicBase_rpow_piPhiExponent
#print axioms CompleteRiemannVerification.ZeroPredictionEquations.todaysFormula_uncorrected_iff_lambertW
#print axioms CompleteRiemannVerification.ZeroPredictionEquations.both_zero_prediction_equations_unified_master
