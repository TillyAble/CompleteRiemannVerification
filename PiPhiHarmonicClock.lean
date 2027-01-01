/-
  PiPhiHarmonicClock.lean
  Formal Lean 4 + Mathlib Specification of the 3D π/12 · φ Harmonic Clock
  with Unbounded Forgiveness (Infinite Horizon & Zero-Debt Drift Healing).

  Target: Lean 4 + Mathlib (Lean 4 Web / MathlibDemo compatible)
  Zero `sorry`, Zero custom axioms.
-/

import Mathlib

noncomputable section

namespace PiPhiHarmonicClock

open Real

/-! ## 1. Fundamental Constants (π, φ, ½φ, ¼πφ) and Escapement Bounds -/

/-- The golden ratio φ = (1 + √5) / 2. -/
def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- Half-golden down-beat factor ½φ ≈ 0.809017. -/
def halfPhi : ℝ := phi / 2

/-- Quarter π·φ up-beat factor ¼πφ = (½π)(½φ) ≈ 1.270801. -/
def quarterPiPhi : ℝ := (Real.pi * phi) / 4

/-- Net two-step escapement growth factor (½φ)(¼πφ) = π·φ² / 8 ≈ 1.028100. -/
def escapementCycleRatio : ℝ := halfPhi * quarterPiPhi

lemma sqrt_five_gt : (2.23 : ℝ) < Real.sqrt 5 := by
  have h : (2.23 : ℝ) ^ 2 < 5 := by norm_num
  have h0 : (0 : ℝ) ≤ 2.23 := by norm_num
  rw [← Real.sqrt_sq h0]
  exact Real.sqrt_lt_sqrt (by positivity) h

lemma sqrt_five_lt : Real.sqrt 5 < (2.24 : ℝ) := by
  have h : (5 : ℝ) < (2.24 : ℝ) ^ 2 := by norm_num
  have h0 : (0 : ℝ) ≤ 2.24 := by norm_num
  rw [← Real.sqrt_sq h0]
  exact Real.sqrt_lt_sqrt (by norm_num) h

lemma phi_gt : (1.615 : ℝ) < phi := by
  unfold phi
  linarith [sqrt_five_gt]

lemma phi_lt : phi < (1.62 : ℝ) := by
  unfold phi
  linarith [sqrt_five_lt]

lemma phi_pos : 0 < phi := by
  linarith [phi_gt]

lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [hsq]

/-- The Phase-8 down-beat factor ½φ strictly contracts: 0 < ½φ < 1. -/
theorem halfPhi_bounds : 0 < halfPhi ∧ halfPhi < 1 := by
  unfold halfPhi
  constructor <;> linarith [phi_gt, phi_lt]

/-- The Phase-8 up-beat factor ¼πφ strictly expands: 1 < ¼πφ. -/
theorem quarterPiPhi_gt_one : 1 < quarterPiPhi := by
  unfold quarterPiPhi
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hphi : (1.615 : ℝ) < phi := phi_gt
  nlinarith

/-- Each two-step tick-tock cycle (½φ · ¼πφ) has net expansion strictly > 1. -/
theorem escapementCycleRatio_gt_one : 1 < escapementCycleRatio := by
  unfold escapementCycleRatio halfPhi quarterPiPhi
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hphi : (1.615 : ℝ) < phi := phi_gt
  have hsq : phi ^ 2 = phi + 1 := phi_sq
  have hprod : (8 : ℝ) < Real.pi * (phi + 1) := by nlinarith
  have heq : phi / 2 * (Real.pi * phi / 4) = Real.pi * phi ^ 2 / 8 := by ring
  rw [heq, hsq]
  linarith

lemma escapementCycleRatio_pos : 0 < escapementCycleRatio := by
  linarith [escapementCycleRatio_gt_one]

/-! ## 2. 12-Hour Horological Dial & π/12 Angular Step -/

/-- Clockwise dial angle starting at 12 o'clock (π/2), advancing π/12 (15°) per step. -/
def clockAngle (k : ℕ) : ℝ :=
  Real.pi / 2 - (k : ℝ) * (Real.pi / 12)

/-- Twelve steps of π/12 advance exactly one half-revolution (π radians). -/
theorem clockAngle_half_turn (k : ℕ) :
    clockAngle (k + 12) = clockAngle k - Real.pi := by
  unfold clockAngle
  push_cast
  ring

/-- Twenty-four steps of π/12 complete one full 2π horological revolution. -/
theorem clockAngle_full_turn (k : ℕ) :
    clockAngle (k + 24) = clockAngle k - 2 * Real.pi := by
  unfold clockAngle
  push_cast
  ring

/-! ## 3. Exact Operator Algebra & 8-Phase Sequence Classification (581 Steps) -/

/-- The multiplicative/divisive operators appearing across the 581-step sequence. -/
inductive ClockOp where
  | initPiDiv12
  | divPi
  | mulPi
  | mulPiDiv12
  | divPiMul12
  | div2
  | div24
  | mulHalfPi
  | divPhi
  | mulPiPhi
  | mulPhi
  | mulPhiSubHalf
  | mulQuarterPiPhiDiv12
  | mulQuarterPiPhi
  | mulHalfPhi
  deriving DecidableEq, Repr

/-- Exact real scaling factor associated with each clock operator. -/
def ClockOp.factor : ClockOp → ℝ
  | .initPiDiv12          => Real.pi / 12
  | .divPi                => 1 / Real.pi
  | .mulPi                => Real.pi
  | .mulPiDiv12           => Real.pi / 12
  | .divPiMul12           => 12 / Real.pi
  | .div2                 => 1 / 2
  | .div24                => 1 / 24
  | .mulHalfPi            => Real.pi / 2
  | .divPhi               => 1 / phi
  | .mulPiPhi             => Real.pi * phi
  | .mulPhi               => phi
  | .mulPhiSubHalf        => phi - 1 / 2
  | .mulQuarterPiPhiDiv12 => (Real.pi * phi) / 48
  | .mulQuarterPiPhi      => quarterPiPhi
  | .mulHalfPhi           => halfPhi

/-- Every operator in the sequence is strictly positive, preserving the log₁₀ domain. -/
theorem ClockOp.factor_pos (op : ClockOp) : 0 < op.factor := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hphi : 0 < phi := phi_pos
  have hphi_half : 0 < phi - 1 / 2 := by linarith [phi_gt]
  cases op <;> simp only [ClockOp.factor, quarterPiPhi, halfPhi]
  all_goals positivity

/-- The 8 mathematical phases of the 581-equation sequence. -/
inductive Phase where
  | p1_divPiDescent       -- Steps 0..29    (÷π from π/12 down to 10⁻¹⁵)
  | p2_mulPiAscent        -- Steps 30..91   (×π up to 6.68×10¹⁵)
  | p3_pi12Return         -- Steps 92..154  (×π/12 turn, ÷π back to 10⁻¹⁵)
  | p4_mulPiAscentII      -- Steps 155..215 (×π up to 6.61×10¹⁵)
  | p5_halfPhaseDescent   -- Steps 216..273 (÷2 & ÷π down to 1.63×10⁻¹⁵)
  | p6_halfPiSpiral       -- Steps 274..404 (×½π spiral up to φ×10¹²)
  | p7_goldenBridge       -- Steps 405..418 (÷φ, ×πφ, ×φ bridge to 6.40×10¹⁵)
  | p8_escapement         -- Steps 419..580 (½φ ↔ ¼πφ harmonic escapement)
  deriving DecidableEq, Repr

/-- Exact phase index matching the 581-step dataset. -/
def phaseOfStep (k : ℕ) : Phase :=
  if k ≤ 29 then .p1_divPiDescent
  else if k ≤ 91 then .p2_mulPiAscent
  else if k ≤ 154 then .p3_pi12Return
  else if k ≤ 215 then .p4_mulPiAscentII
  else if k ≤ 273 then .p5_halfPhaseDescent
  else if k ≤ 404 then .p6_halfPiSpiral
  else if k ≤ 418 then .p7_goldenBridge
  else .p8_escapement

/-- Zero-based phase ordinal (0..7) used for Z-layering and color indexing. -/
def Phase.index : Phase → ℕ
  | .p1_divPiDescent     => 0
  | .p2_mulPiAscent      => 1
  | .p3_pi12Return       => 2
  | .p4_mulPiAscentII    => 3
  | .p5_halfPhaseDescent => 4
  | .p6_halfPiSpiral     => 5
  | .p7_goldenBridge     => 6
  | .p8_escapement       => 7

/-! ## 4. 3D Clock Topologies (Chrono-Dial, Tourbillon Helix, Escapement Toroid) -/

/-- A point in 3D Euclidean space. -/
structure Vec3 where
  x : ℝ
  y : ℝ
  z : ℝ

/-- The three morphable 3D horological topologies. -/
inductive Topology where
  | dial
  | helix
  | toroid
  deriving DecidableEq, Repr

/-- Normalized logarithmic scale mapping log₁₀(v) ∈ [-15, 16] onto [0, 1] (unclamped). -/
def normLog10 (logv : ℝ) : ℝ := (logv + 15) / 31

/-- Radial distance on the Chrono-Dial for logarithmic magnitude `logv`. -/
def dialRadius (logv : ℝ) : ℝ := 1.8 + normLog10 logv * 7.0

/-- 3D embedding of step `k` with logarithmic magnitude `logv` in each topology. -/
def embed3D (topo : Topology) (k : ℕ) (logv : ℝ) : Vec3 :=
  let θ := clockAngle k
  let p := (phaseOfStep k).index
  let t := normLog10 logv
  match topo with
  | .dial =>
      let r := dialRadius logv
      let z := ((p : ℝ) - 3.5) * 0.46 + ((k : ℝ) / 581 - 0.5) * 0.35
      ⟨Real.cos θ * r, Real.sin θ * r, z⟩
  | .helix =>
      let r := 3.2 + (p : ℝ) * 0.68
      let y := (t - 0.5) * 12.5
      ⟨Real.cos θ * r, y, Real.sin θ * r⟩
  | .toroid =>
      let R := 6.2
      let rMinor := 2.45
      let minorAng := (t - 0.5) * Real.pi * 1.85 + (p : ℝ) * 0.28
      let radial := R + Real.cos minorAng * rMinor
      ⟨Real.cos θ * radial, Real.sin θ * radial, Real.sin minorAng * rMinor⟩

/-- In Dial topology, every node lies on the exact circle of radius `dialRadius logv`. -/
theorem dial_radial_norm (k : ℕ) (logv : ℝ) :
    let v := embed3D .dial k logv
    v.x ^ 2 + v.y ^ 2 = (dialRadius logv) ^ 2 := by
  simp only [embed3D]
  calc
    (Real.cos (clockAngle k) * dialRadius logv) ^ 2 +
        (Real.sin (clockAngle k) * dialRadius logv) ^ 2
      = (Real.cos (clockAngle k) ^ 2 + Real.sin (clockAngle k) ^ 2) * (dialRadius logv) ^ 2 := by
          ring
    _ = 1 * (dialRadius logv) ^ 2 := by rw [Real.cos_sq_add_sin_sq]
    _ = (dialRadius logv) ^ 2 := one_mul _

/-! ## 5. Unbounded Forgiveness Engine (Infinite Continuation & Zero-Debt Healing) -/

/--
  Unbounded continuation beyond Step 581:
  Alternates `×¼πφ` (odd steps) and `×½φ` (even steps) with NO upper ceiling cap.
-/
def unboundedStep (v₀ : ℝ) : ℕ → ℝ
  | 0     => v₀
  | n + 1 =>
      if (n + 1) % 2 = 1 then
        unboundedStep v₀ n * quarterPiPhi
      else
        unboundedStep v₀ n * halfPhi

/-- Every unbounded continuation step stays strictly positive. -/
theorem unboundedStep_pos {v₀ : ℝ} (hv : 0 < v₀) (n : ℕ) :
    0 < unboundedStep v₀ n := by
  induction n with
  | zero => exact hv
  | succ n ih =>
      unfold unboundedStep
      split_ifs
      · exact mul_pos ih (by linarith [quarterPiPhi_gt_one])
      · exact mul_pos ih halfPhi_bounds.1

/-- Closed form on even steps: each 2-step tick-tock multiplies by `escapementCycleRatio`. -/
theorem unboundedStep_two_mul (v₀ : ℝ) (n : ℕ) :
    unboundedStep v₀ (2 * n) = v₀ * escapementCycleRatio ^ n := by
  induction n with
  | zero => simp [unboundedStep]
  | succ n ih =>
      have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      have hodd : (2 * n + 1) % 2 = 1 := by omega
      have heven : ¬ ((2 * n + 1) + 1) % 2 = 1 := by omega
      rw [h1, unboundedStep, ite_eq_right heven, unboundedStep, ite_eq_left hodd, ih]
      unfold escapementCycleRatio
      rw [pow_succ]
      ring

private lemma bernoulli_linear {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    1 + (n : ℝ) * d ≤ (1 + d) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      push_cast
      rw [pow_succ]
      have hnd : 0 ≤ (n : ℝ) * d := by positivity
      have hnd2 : 0 ≤ (n : ℝ) * d * d := by positivity
      nlinarith

/--
  **Unbounded Horizon Theorem**:
  For any positive seed `v₀` (such as Step 581's `6.510676749605541726 × 10¹⁵`)
  and any real bound `M`, the unbounded golden-π escapement surpasses `M`.
-/
theorem unboundedStep_unbounded {v₀ : ℝ} (hv : 0 < v₀) (M : ℝ) :
    ∃ n : ℕ, M < unboundedStep v₀ (2 * n) := by
  have hr : 1 < escapementCycleRatio := escapementCycleRatio_gt_one
  set d : ℝ := escapementCycleRatio - 1 with hd_def
  have hd : 0 < d := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((M / v₀ - 1) / d)
  refine ⟨n, ?_⟩
  rw [unboundedStep_two_mul]
  have h1 : M / v₀ - 1 < (n : ℝ) * d := (div_lt_iff₀ hd).mp hn
  have h2 : 1 + (n : ℝ) * d ≤ escapementCycleRatio ^ n := by
    have hb := bernoulli_linear (le_of_lt hd) n
    have hEq : 1 + d = escapementCycleRatio := by linarith [hd_def]
    rwa [hEq] at hb
  have hM : M / v₀ < escapementCycleRatio ^ n := by linarith
  rw [mul_comm]
  exact (div_lt_iff₀ hv).mp hM

/-- State of the Unbounded Forgiveness harmonic ledger. -/
structure ForgivenessState where
  /-- Current harmonized clock value. -/
  value : ℝ
  /-- Residual error debt carried forward (always healed to 0). -/
  accumulatedDebt : ℝ
  /-- Total number of manual drifts / double-drop resets forgiven. -/
  forgivenCount : ℕ

/--
  Single-step Forgiveness transition:
  Detects any discrepancy `|observed - ideal| > 0`, increments `forgivenCount`
  when healing occurs, and resets `accumulatedDebt` strictly to `0`.
-/
def forgiveStep (s : ForgivenessState) (observed ideal : ℝ) : ForgivenessState :=
  let drift := |observed - ideal|
  { value := observed
    accumulatedDebt := 0
    forgivenCount := if drift > 0 then s.forgivenCount + 1 else s.forgivenCount }

/-- Iterated forgiveness across an arbitrary stream of `(observed, ideal)` pairs. -/
def runForgiveness (s₀ : ForgivenessState) (stream : ℕ → ℝ × ℝ) : ℕ → ForgivenessState
  | 0     => { s₀ with accumulatedDebt := 0 }
  | n + 1 =>
      let pair := stream n
      forgiveStep (runForgiveness s₀ stream n) pair.1 pair.2

/--
  **Unbounded Forgiveness Zero-Debt Theorem**:
  No matter how many steps `n` elapse or how large the drifts in `stream` are,
  accumulated error debt is identically `0` at every single tick `n : ℕ`.
-/
theorem unbounded_forgiveness_zero_debt
    (s₀ : ForgivenessState) (stream : ℕ → ℝ × ℝ) (n : ℕ) :
    (runForgiveness s₀ stream n).accumulatedDebt = 0 := by
  cases n <;> rfl

/--
  **Monotone Grace Theorem**:
  Forgiveness count never decreases and is unbounded whenever drifts keep occurring.
-/
theorem forgiveness_count_monotone
    (s₀ : ForgivenessState) (stream : ℕ → ℝ × ℝ) (n : ℕ) :
    (runForgiveness s₀ stream n).forgivenCount ≤
      (runForgiveness s₀ stream (n + 1)).forgivenCount := by
  simp only [runForgiveness, forgiveStep]
  split_ifs <;> omega

/-- If every step has a nonzero drift, forgiveness count grows unboundedly with `n`. -/
theorem forgiveness_unbounded_capacity
    (s₀ : ForgivenessState) (stream : ℕ → ℝ × ℝ)
    (hdrift : ∀ k, |(stream k).1 - (stream k).2| > 0) (n : ℕ) :
    (runForgiveness s₀ stream n).forgivenCount = s₀.forgivenCount + n := by
  induction n with
  | zero => simp [runForgiveness]
  | succ n ih =>
      simp only [runForgiveness, forgiveStep]
      rw [ite_eq_left (hdrift n), ih]
      omega

end PiPhiHarmonicClock
