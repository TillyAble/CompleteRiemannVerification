import RiemannVonMangoldtStep68G

/-!
# CompleteRiemannVerification — Step 68I: Explicit Unconditional de la Vallée Poussin Zero-Free Region (`v0.171.0`)

Sole Author: Anthony Raymond Costello

Modular extraction of `CompleteRiemannVerification.ZeroFreeRegionStep68I` for the 8-module
`HeadlineMasterBridge` spine. Strictly `[propext, Classical.choice, Quot.sound]` — completely unconditional.
-/

namespace CompleteRiemannVerification.ZeroFreeRegionStep68I

open scoped BigOperators Real Nat Topology
open Complex Filter Set MeasureTheory
open Step67Spine.CompleteRiemannVerification.Stone7Step51Mobile
open Step67Spine.CompleteRiemannVerification.Stone7Step52Mobile
open Step67Spine.CompleteRiemannVerification.Stone7Step53Mobile
open Step67Spine.CompleteRiemannVerification.Stone7Step60Mobile
open Step67Spine.CompleteRiemannVerification.Stone7Step65Mobile
open CompleteRiemannVerification.RiemannVonMangoldtStep68D
open Step67Spine.CompleteRiemannVerification.Stone7Step55Mobile
open Step67Spine.CompleteRiemannVerification.Stone7Step58Mobile
open Step67Spine.CompleteRiemannVerification.Stone7Step61Mobile
open Step67Spine.CompleteRiemannVerification.Stone7Step64Mobile

/-- Logarithmic derivative of a finite product of differentiable non-vanishing functions. -/
private lemma hasDerivAt_list_prod_logDeriv {α : Type*} (L : List α)
    (f : α → ℂ → ℂ) (f' : α → ℂ) (w : ℂ)
    (hd : ∀ a ∈ L, HasDerivAt (f a) (f' a) w)
    (hne : ∀ a ∈ L, f a w ≠ 0) :
    HasDerivAt (fun z => (L.map (fun a => f a z)).prod)
      ((L.map (fun a => f a w)).prod * (L.map (fun a => f' a / f a w)).sum) w := by
  induction L with
  | nil =>
    simpa using hasDerivAt_const w (1 : ℂ)
  | cons a tl ih =>
    have hda : HasDerivAt (f a) (f' a) w := hd a (List.mem_cons_self ..)
    have hnea : f a w ≠ 0 := hne a (List.mem_cons_self ..)
    have ihtl := ih (fun b hb => hd b (List.mem_cons_of_mem _ hb))
                    (fun b hb => hne b (List.mem_cons_of_mem _ hb))
    have hmul := hda.mul ihtl
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    convert hmul using 1
    field_simp [hnea]

/-- **THEOREM 65.6 (`zetaResidueExt_local_zero_count_and_logDeriv_decomp` — UNCONDITIONAL)**:
    Unconditional, multiplicity-aware Titchmarsh 9.6(A) local zero-count and
    partial-fraction decomposition of `ζ'/ζ` on `[1/2, 2] × (T, T + 1)` for every `T ≥ 5`. -/
private theorem zetaResidueExt_local_zero_count_and_logDeriv_decomp_with_zeros
    {T : ℝ} (hT : 5 ≤ T) :
    ∃ L : List ℂ,
      (L.length : ℝ) ≤ 35 * (Real.log T + 1) ∧
      (∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 2 → T ≤ z.im → z.im ≤ T + 1 →
        zetaResidueExt z = 0 → z ∈ L) ∧
      (∀ ρ ∈ L, zetaResidueExt ρ = 0) ∧
      (∀ t ∈ Set.Ioo T (T + 1),
        (∀ ρ ∈ L, t ≠ ρ.im) →
        ∀ x ∈ Set.Icc (1 / 2 : ℝ) 2,
          ‖deriv riemannZeta ((x : ℂ) + (t : ℂ) * I) /
              riemannZeta ((x : ℂ) + (t : ℂ) * I) -
            (L.map (fun ρ => ((x : ℂ) + (t : ℂ) * I - ρ)⁻¹)).sum‖ ≤
          15156 * (Real.log T + 1)) := by
  set s₀ : ℂ := (2 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * I
  let f : ℂ → ℂ := fun z => zetaResidueExt (s₀ + z)
  obtain ⟨hf_diff, hf0, hfM⟩ := norm_zetaResidueExt_disk_bounds hT
  set M : ℝ := (T + 6) ^ 3
  have hM_pos : 0 < M := by positivity
  obtain ⟨L₀, h, hL₀_norm, hL₀_cover, hh_diff, hh_ne, hh_M, hh0_ge, hL₀_count, hident⟩ :=
    entire_blaschke_zero_count_and_bound hf_diff (by norm_num : (0 : ℝ) < 1 / 4) hM_pos hf0 hfM
  have hh0_ne : h 0 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hh0_ge; linarith
  -- Elementary log bounds via `Real.log_le_sub_one_of_pos`
  have hlog54 : (1 / 5 : ℝ) ≤ Real.log (5 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 5 by norm_num)
    have h2 : Real.log (4 / 5 : ℝ) = -Real.log (5 / 4 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have h4M_le : 4 * M ≤ (2 : ℝ) ^ (7 : ℕ) * T ^ (3 : ℕ) := by
    dsimp only [M]
    have h1 : (T + 6) ^ 3 ≤ (3 * T) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h2 : (3 * T) ^ 3 = 27 * T ^ 3 := by ring
    have h3 : (0 : ℝ) ≤ T ^ 3 := by positivity
    have h27 : (2 : ℝ) ^ (7 : ℕ) = 128 := by norm_num
    linarith
  have hlog4M_le : Real.log (4 * M) ≤ 7 * (Real.log T + 1) := by
    have h1 : Real.log (4 * M) ≤ Real.log ((2 : ℝ) ^ (7 : ℕ) * T ^ (3 : ℕ)) :=
      Real.log_le_log (by positivity) h4M_le
    have h2 : Real.log ((2 : ℝ) ^ (7 : ℕ) * T ^ (3 : ℕ)) = 7 * Real.log 2 + 3 * Real.log T := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    linarith
  have hlog4M_pos : 0 < Real.log (4 * M) := by
    apply Real.log_pos
    dsimp only [M]
    nlinarith
  have hM_div : M / (1 / 4 : ℝ) = 4 * M := by ring
  rw [hM_div] at hL₀_count
  have hL₀_len_le : (L₀.length : ℝ) ≤ 35 * (Real.log T + 1) := by
    have h1 : (L₀.length : ℝ) * (1 / 5 : ℝ) ≤ Real.log (4 * M) :=
      le_trans (mul_le_mul_of_nonneg_left hlog54 (Nat.cast_nonneg _)) hL₀_count
    linarith
  -- Normalize `h₁ z = h z / h 0` and construct its holomorphic logarithm `F` on `ball 0 2`
  let h₁ : ℂ → ℂ := fun z => h z / h 0
  have hh₁_diff : DifferentiableOn ℂ h₁ (Metric.ball (0 : ℂ) 2) :=
    (hh_diff.div_const (h 0)).differentiableOn
  have hh₁_ne : ∀ z ∈ Metric.ball (0 : ℂ) 2, h₁ z ≠ 0 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact div_ne_zero (hh_ne z (le_of_lt hz)) hh0_ne
  have hh₁0 : h₁ 0 = 1 := div_self hh0_ne
  obtain ⟨F, hF_diff, hF0, hF_exp, hF_deriv⟩ :=
    exists_analytic_log_on_ball (by norm_num : (0 : ℝ) < 2) hh₁_diff hh₁_ne hh₁0
  have hF_re : ∀ z ∈ Metric.ball (0 : ℂ) 2, (F z).re ≤ Real.log (4 * M) := by
    intro z hz
    have hnorm_z : ‖z‖ ≤ (5 / 2 : ℝ) := by
      rw [Metric.mem_ball, dist_zero_right] at hz; linarith
    have hexp_norm : Real.exp (F z).re = ‖h₁ z‖ := by
      rw [← Complex.norm_exp, hF_exp z hz]
    have hh₁_le : ‖h₁ z‖ ≤ 4 * M := by
      dsimp only [h₁]
      rw [norm_div]
      calc ‖h z‖ / ‖h 0‖ ≤ M / (1 / 4 : ℝ) :=
            div_le_div₀ (le_of_lt hM_pos) (hh_M z hnorm_z) (by norm_num) hh0_ge
        _ = 4 * M := by ring
    have hle : Real.exp (F z).re ≤ 4 * M := by linarith
    rw [← Real.log_exp (F z).re]
    exact Real.log_le_log (Real.exp_pos _) hle
  have hF_bd : ∀ z : ℂ, ‖z‖ ≤ (18 / 10 : ℝ) → ‖F z‖ ≤ 36 * Real.log (4 * M) := by
    intro z hz
    have hbc := borel_caratheodory_ball_bound (R := 2) (A := Real.log (4 * M))
      (r := 18 / 10) (r' := 19 / 10) (by norm_num) hlog4M_pos (by norm_num)
      (by norm_num) (by norm_num) hF_diff hF0 hF_re z hz
    have hcoef : 2 * (18 / 10 : ℝ) / (19 / 10 - 18 / 10) = 36 := by norm_num
    rwa [hcoef] at hbc
  have hF_deriv_bd : ∀ w : ℂ, ‖w‖ ≤ (17 / 10 : ℝ) → ‖deriv F w‖ ≤ 2160 * Real.log (4 * M) := by
    intro w hw
    have hc := cauchy_deriv_bound_of_ball (R := 2) (r₀ := 17 / 10) (r₁ := 18 / 10)
      (B := 36 * Real.log (4 * M)) (by norm_num) (by norm_num) (by norm_num)
      (by positivity) hF_diff hF_bd w hw
    have hcoef : 6 * (36 * Real.log (4 * M)) / (18 / 10 - 17 / 10) = 2160 * Real.log (4 * M) := by ring
    rwa [hcoef] at hc
  -- Shift the zero list back by `s₀`: `L = L₀.map (fun ρ => s₀ + ρ)`
  let L : List ℂ := L₀.map (fun ρ => s₀ + ρ)
  have hL_all_zero : ∀ ρ ∈ L, zetaResidueExt ρ = 0 := by
    intro ρ hρ
    rcases List.mem_map.mp hρ with ⟨w, hw, rfl⟩
    have hfac := hident w
    have hnum0 : (L₀.map (fun ρ' => w - ρ')).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨w, hw, sub_self w⟩)
    rw [hnum0, mul_zero] at hfac
    have hden_ne : (L₀.map (fun ρ' => ((25 / 4 : ℂ) - starRingEnd ℂ ρ' * w) / (5 / 2 : ℂ))).prod ≠ 0 := by
      intro h0
      rcases List.mem_map.mp (List.prod_eq_zero_iff.mp h0) with ⟨ρ', hρ', hρ'0⟩
      have hnum_eq : (25 / 4 : ℂ) - starRingEnd ℂ ρ' * w = 0 := by
        have h52 : (5 / 2 : ℂ) ≠ 0 := by norm_num
        exact (div_eq_zero_iff.mp hρ'0).resolve_right h52
      have hEq : ‖starRingEnd ℂ ρ' * w‖ = 25 / 4 := by
        rw [(sub_eq_zero.mp hnum_eq).symm]; norm_num
      rw [norm_mul, Complex.norm_conj] at hEq
      nlinarith [hL₀_norm ρ' hρ', hL₀_norm w hw, norm_nonneg ρ', norm_nonneg w]
    exact (mul_eq_zero.mp hfac).resolve_right hden_ne
  refine ⟨L, by simpa [L] using hL₀_len_le, ?_, hL_all_zero, ?_⟩
  · intro z hre1 hre2 him1 him2 hz0
    set w : ℂ := z - s₀
    have hw_norm : ‖w‖ ≤ 2 := by
      have hre_w : |w.re| ≤ 3 / 2 := by
        have : w.re = z.re - 2 := by simp [w, s₀]
        rw [this, abs_le]; constructor <;> linarith
      have him_w : |w.im| ≤ 1 / 2 := by
        have : w.im = z.im - (T + 1 / 2) := by simp [w, s₀]
        rw [this, abs_le]; constructor <;> linarith
      have htri := Complex.norm_le_abs_re_add_abs_im w
      linarith
    have hfw : f w = 0 := by
      dsimp only [f, w]
      simpa [add_sub_cancel] using hz0
    have hwL₀ : w ∈ L₀ := hL₀_cover w hw_norm hfw
    exact List.mem_map.mpr ⟨w, hwL₀, by simp [w]⟩
  · intro t ht ht_ne x hx
    set s : ℂ := (x : ℂ) + (t : ℂ) * I
    set w : ℂ := s - s₀
    have hw_norm17 : ‖w‖ ≤ (17 / 10 : ℝ) := by
      have hre_w : w.re = x - 2 := by simp [w, s, s₀]
      have him_w : w.im = t - (T + 1 / 2) := by simp [w, s, s₀]
      have hre2 : w.re ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        rw [hre_w]; nlinarith [hx.1, hx.2]
      have him2 : w.im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [him_w]; nlinarith [ht.1, ht.2]
      have hw_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      nlinarith [norm_nonneg w]
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hs_ne1 : s ≠ 1 := by
      intro h1
      have := congrArg Complex.im h1
      simp [s] at this
      linarith [ht.1]
    have hfw_ne : f w ≠ 0 := by
      intro h0
      have hwL₀ : w ∈ L₀ := hL₀_cover w (by linarith) h0
      have hsL : s ∈ L := List.mem_map.mpr ⟨w, hwL₀, by simp [w]⟩
      exact ht_ne s hsL (by simp [s])
    have hζs_ne : riemannZeta s ≠ 0 := by
      intro h0
      have : f w = 0 := by
        dsimp only [f, w]
        simp [add_sub_cancel, zetaResidueExt, Function.update, hs_ne1, h0]
      exact hfw_ne this
    -- Logarithmic derivative of `f z * Bden z = h z * Bnum z` at `w`
    have hBden_ne : ∀ ρ ∈ L₀, ((25 / 4 : ℂ) - starRingEnd ℂ ρ * w) / (5 / 2 : ℂ) ≠ 0 := by
      intro ρ hρ h0
      have h52 : (5 / 2 : ℂ) ≠ 0 := by norm_num
      have hnum0 : (25 / 4 : ℂ) - starRingEnd ℂ ρ * w = 0 := (div_eq_zero_iff.mp h0).resolve_right h52
      have hEq : ‖starRingEnd ℂ ρ * w‖ = (25 / 4 : ℝ) := by
        rw [(sub_eq_zero.mp hnum0).symm]; norm_num
      rw [norm_mul, Complex.norm_conj] at hEq
      nlinarith [hL₀_norm ρ hρ, norm_nonneg ρ, norm_nonneg w]
    have hBnum_ne : ∀ ρ ∈ L₀, w - ρ ≠ 0 := by
      intro ρ hρ h0
      have hEq : s = s₀ + ρ := by
        have : w = ρ := sub_eq_zero.mp h0
        dsimp only [w] at this
        linear_combination this
      have hsL : s ∈ L := List.mem_map.mpr ⟨ρ, hρ, hEq.symm⟩
      exact ht_ne s hsL (by simp [s])
    have hBden_prod_ne : (L₀.map (fun ρ => ((25 / 4 : ℂ) - starRingEnd ℂ ρ * w) / (5 / 2 : ℂ))).prod ≠ 0 := by
      intro h0
      rcases List.mem_map.mp (List.prod_eq_zero_iff.mp h0) with ⟨ρ, hρ, hρ0⟩
      exact hBden_ne ρ hρ hρ0
    have hBnum_prod_ne : (L₀.map (fun ρ => w - ρ)).prod ≠ 0 := by
      intro h0
      rcases List.mem_map.mp (List.prod_eq_zero_iff.mp h0) with ⟨ρ, hρ, hρ0⟩
      exact hBnum_ne ρ hρ hρ0
    have hd_Bden := hasDerivAt_list_prod_logDeriv L₀
      (fun ρ z => ((25 / 4 : ℂ) - starRingEnd ℂ ρ * z) / (5 / 2 : ℂ))
      (fun ρ => (-starRingEnd ℂ ρ) / (5 / 2 : ℂ)) w
      (fun ρ _ => by
        have h1 : HasDerivAt (fun z : ℂ => (25 / 4 : ℂ) - starRingEnd ℂ ρ * z) (-starRingEnd ℂ ρ) w := by
          simpa using ((hasDerivAt_id w).const_mul (starRingEnd ℂ ρ)).const_sub (25 / 4 : ℂ)
        exact h1.div_const (5 / 2 : ℂ))
      hBden_ne
    have hd_Bnum := hasDerivAt_list_prod_logDeriv L₀
      (fun ρ z => z - ρ) (fun _ => (1 : ℂ)) w
      (fun ρ _ => (hasDerivAt_id w).sub_const ρ)
      hBnum_ne
    have hd_lhs := (hf_diff w).hasDerivAt.mul hd_Bden
    have hd_rhs := (hh_diff w).hasDerivAt.mul hd_Bnum
    have hderiv_eq :
        deriv f w * (L₀.map (fun ρ => ((25 / 4 : ℂ) - starRingEnd ℂ ρ * w) / (5 / 2 : ℂ))).prod +
          f w * ((L₀.map (fun ρ => ((25 / 4 : ℂ) - starRingEnd ℂ ρ * w) / (5 / 2 : ℂ))).prod *
            (L₀.map (fun ρ => ((-starRingEnd ℂ ρ) / (5 / 2 : ℂ)) /
              (((25 / 4 : ℂ) - starRingEnd ℂ ρ * w) / (5 / 2 : ℂ)))).sum) =
        deriv h w * (L₀.map (fun ρ => w - ρ)).prod +
          h w * ((L₀.map (fun ρ => w - ρ)).prod * (L₀.map (fun ρ => (1 : ℂ) / (w - ρ))).sum) :=
      (hd_lhs.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun z => (hident z).symm))).unique hd_rhs
    have hprod_eq : f w * (L₀.map (fun ρ => ((25 / 4 : ℂ) - starRingEnd ℂ ρ * w) / (5 / 2 : ℂ))).prod =
        h w * (L₀.map (fun ρ => w - ρ)).prod := hident w
    have hhh_ne_w : h w ≠ 0 := hh_ne w (by linarith)
    have hlog_eq :
        deriv f w / f w +
          (L₀.map (fun ρ => (-starRingEnd ℂ ρ) / ((25 / 4 : ℂ) - starRingEnd ℂ ρ * w))).sum =
        deriv h w / h w + (L₀.map (fun ρ => (w - ρ)⁻¹)).sum := by
      have hterm_den :
          (L₀.map (fun ρ => ((-starRingEnd ℂ ρ) / (5 / 2 : ℂ)) /
            (((25 / 4 : ℂ) - starRingEnd ℂ ρ * w) / (5 / 2 : ℂ)))).sum =
          (L₀.map (fun ρ => (-starRingEnd ℂ ρ) / ((25 / 4 : ℂ) - starRingEnd ℂ ρ * w))).sum := by
        congr 1
        refine List.map_congr_left (fun ρ _ => ?_)
        have h52 : (5 / 2 : ℂ) ≠ 0 := by norm_num
        field_simp [h52]
      have hterm_num :
          (L₀.map (fun ρ => (1 : ℂ) / (w - ρ))).sum = (L₀.map (fun ρ => (w - ρ)⁻¹)).sum := by
        congr 1; refine List.map_congr_left (fun ρ _ => by simp [one_div])
      rw [← hterm_den, ← hterm_num]
      set Pden := (L₀.map (fun ρ => ((25 / 4 : ℂ) - starRingEnd ℂ ρ * w) / (5 / 2 : ℂ))).prod
      set Pnum := (L₀.map (fun ρ => w - ρ)).prod
      set Sden := (L₀.map (fun ρ => ((-starRingEnd ℂ ρ) / (5 / 2 : ℂ)) /
          (((25 / 4 : ℂ) - starRingEnd ℂ ρ * w) / (5 / 2 : ℂ)))).sum
      have hdiv_lhs : (deriv f w * Pden + f w * (Pden * Sden)) / (f w * Pden) =
          deriv f w / f w + Sden := by
        field_simp [hfw_ne, hBden_prod_ne]
      have hdiv_rhs : (deriv h w * Pnum + h w * (Pnum * (L₀.map (fun ρ => (1 : ℂ) / (w - ρ))).sum)) / (h w * Pnum) =
          deriv h w / h w + (L₀.map (fun ρ => (1 : ℂ) / (w - ρ))).sum := by
        field_simp [hhh_ne_w, hBnum_prod_ne]
      rw [← hdiv_lhs, ← hdiv_rhs, hderiv_eq, hprod_eq]
    -- Relate `deriv f w / f w` to `deriv riemannZeta s / riemannZeta s`
    have hf_logDeriv : deriv f w / f w = (s - 1)⁻¹ + deriv riemannZeta s / riemannZeta s := by
      have hev : f =ᶠ[𝓝 w] (fun z => (s₀ + z - 1) * riemannZeta (s₀ + z)) := by
        have hopen : IsOpen {z : ℂ | s₀ + z ≠ 1} :=
          isOpen_ne.preimage (continuous_const.add continuous_id)
        have hmem : w ∈ {z : ℂ | s₀ + z ≠ 1} := by
          change s₀ + w ≠ 1; simpa [w, add_sub_cancel] using hs_ne1
        filter_upwards [hopen.mem_nhds hmem] with z hz
        simp [f, zetaResidueExt, Function.update, hz]
      have hshift : HasDerivAt (fun z : ℂ => s₀ + z) 1 w :=
        (hasDerivAt_id w).const_add s₀
      have hζ_at : HasDerivAt riemannZeta (deriv riemannZeta s) (s₀ + w) := by
        have hEq : s₀ + w = s := by simp [w]
        rw [hEq]
        exact (differentiableAt_riemannZeta hs_ne1).hasDerivAt
      have hd_prod : HasDerivAt (fun z : ℂ => (s₀ + z - 1) * riemannZeta (s₀ + z))
          (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) w := by
        have h1 : HasDerivAt (fun z : ℂ => s₀ + z - 1) 1 w := hshift.sub_const 1
        have h2 : HasDerivAt (fun z : ℂ => riemannZeta (s₀ + z)) (deriv riemannZeta s) w := by
          have hc := hζ_at.comp w hshift
          rw [mul_one] at hc
          exact hc
        have hmul := h1.mul h2
        have hEq : s₀ + w = s := by simp [w]
        rw [hEq] at hmul
        exact hmul
      have hdf : deriv f w = riemannZeta s + (s - 1) * deriv riemannZeta s := by
        rw [hev.deriv_eq, hd_prod.deriv, one_mul]
      have hfw_val : f w = (s - 1) * riemannZeta s := by
        dsimp only [f, w]
        simp [add_sub_cancel, zetaResidueExt, Function.update, hs_ne1]
      have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
      rw [hdf, hfw_val]
      field_simp [hs1_ne, hζs_ne]
    -- Relate `deriv h w / h w` to `deriv F w`
    have hh_logDeriv : deriv h w / h w = deriv F w := by
      rw [hF_deriv w hw_ball]
      have hd1 : deriv h₁ w = deriv h w / h 0 := by
        simp [h₁]
      rw [hd1]
      dsimp only [h₁]
      field_simp [hh0_ne, hhh_ne_w]
    -- Relate the `L₀` and `L` sums
    have hL_sum_eq : (L₀.map (fun ρ => (w - ρ)⁻¹)).sum = (L.map (fun ρ => (s - ρ)⁻¹)).sum := by
      dsimp only [L]
      rw [List.map_map]
      congr 1
      refine List.map_congr_left (fun ρ _ => ?_)
      simp [Function.comp, w, sub_sub]
    -- Bound each term on the RHS
    have hdiff_eq :
        deriv riemannZeta s / riemannZeta s - (L.map (fun ρ => (s - ρ)⁻¹)).sum =
        deriv F w - (s - 1)⁻¹ -
          (L₀.map (fun ρ => (-starRingEnd ℂ ρ) / ((25 / 4 : ℂ) - starRingEnd ℂ ρ * w))).sum := by
      rw [← hL_sum_eq]
      rw [hf_logDeriv, hh_logDeriv] at hlog_eq
      linear_combination hlog_eq
    have hBden_sum_le :
        ‖(L₀.map (fun ρ => (-starRingEnd ℂ ρ) / ((25 / 4 : ℂ) - starRingEnd ℂ ρ * w))).sum‖ ≤
        (L₀.length : ℝ) := by
      have haux : ∀ l : List ℂ, (∀ ρ ∈ l, ‖ρ‖ ≤ 2) →
          ‖(l.map (fun ρ => (-starRingEnd ℂ ρ) / ((25 / 4 : ℂ) - starRingEnd ℂ ρ * w))).sum‖ ≤
          (l.length : ℝ) := by
        intro l hl
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have ha_le : ‖a‖ ≤ 2 := hl a (List.mem_cons_self ..)
          have hden_ge : (2 : ℝ) ≤ ‖(25 / 4 : ℂ) - starRingEnd ℂ a * w‖ := by
            have htri : ‖(25 / 4 : ℂ)‖ ≤ ‖(25 / 4 : ℂ) - starRingEnd ℂ a * w‖ + ‖starRingEnd ℂ a * w‖ := by
              simpa [sub_add_cancel] using norm_add_le ((25 / 4 : ℂ) - starRingEnd ℂ a * w) (starRingEnd ℂ a * w)
            have h25 : ‖(25 / 4 : ℂ)‖ = 25 / 4 := by norm_num
            rw [norm_mul, Complex.norm_conj] at htri
            nlinarith [norm_nonneg a, norm_nonneg w]
          have hterm_le : ‖(-starRingEnd ℂ a) / ((25 / 4 : ℂ) - starRingEnd ℂ a * w)‖ ≤ 1 := by
            rw [norm_div, norm_neg, Complex.norm_conj, div_le_one (by linarith)]
            linarith
          have htl := ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem _ hρ))
          linarith [norm_add_le ((-starRingEnd ℂ a) / ((25 / 4 : ℂ) - starRingEnd ℂ a * w))
            ((tl.map (fun ρ => (-starRingEnd ℂ ρ) / ((25 / 4 : ℂ) - starRingEnd ℂ ρ * w))).sum)]
      exact haux L₀ hL₀_norm
    have hs1_inv_le : ‖(s - 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      have hge1 : (1 : ℝ) ≤ ‖s - 1‖ := by
        have h1 : |(s - 1).im| ≤ ‖s - 1‖ := Complex.abs_im_le_norm (s - 1)
        have h2 : (s - 1).im = t := by simp [s]
        rw [h2, abs_of_pos (by linarith [ht.1])] at h1
        linarith [ht.1]
      exact inv_le_one_of_one_le₀ hge1
    rw [hdiff_eq]
    have htri1 := norm_sub_le (deriv F w - (s - 1)⁻¹)
      ((L₀.map (fun ρ => (-starRingEnd ℂ ρ) / ((25 / 4 : ℂ) - starRingEnd ℂ ρ * w))).sum)
    have htri2 := norm_sub_le (deriv F w) (s - 1)⁻¹
    have hF' := hF_deriv_bd w hw_norm17
    linarith [hlog4M_le, hL₀_len_le, hlogT_nn]



/-- Helper: real part commutes with `tsum` for a summable `ℕ → ℂ` series. -/
private lemma re_tsum_of_summable {g : ℕ → ℂ} (hg : Summable g) :
    (∑' n : ℕ, g n).re = ∑' n : ℕ, (g n).re ∧ Summable (fun n : ℕ => (g n).re) := by
  have hhas : HasSum (fun n : ℕ => (g n).re) (∑' n : ℕ, g n).re := by
    have h := hg.hasSum.map Complex.reCLM Complex.reCLM.continuous
    simpa [Function.comp_def, Complex.reCLM_apply] using h
  exact ⟨hhas.tsum_eq.symm, hhas.summable⟩

/-- Real part of the `n`-th von Mangoldt L-series term at `σ + y * I`. -/
private lemma re_vonMangoldt_term (σ y : ℝ) (n : ℕ) :
    (LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) ((σ : ℂ) + (y : ℂ) * I) n).re =
      if n = 0 then 0
      else (ArithmeticFunction.vonMangoldt n : ℝ) * Real.exp (-σ * Real.log (n : ℝ)) *
        Real.cos (y * Real.log (n : ℝ)) := by
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hdiv : ((ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)) =
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          Complex.exp (((-σ * Real.log (n : ℝ) : ℝ) : ℂ) + ((-y * Real.log (n : ℝ) : ℝ) : ℂ) * I) := by
      rw [div_eq_mul_inv, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hn_ne]
      congr 2
      have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
      rw [hlog]
      push_cast
      ring
    rw [hdiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_re]
    have hre : (((-σ * Real.log (n : ℝ) : ℝ) : ℂ) + ((-y * Real.log (n : ℝ) : ℝ) : ℂ) * I).re =
        -σ * Real.log (n : ℝ) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero]
      ring
    have him : (((-σ * Real.log (n : ℝ) : ℝ) : ℂ) + ((-y * Real.log (n : ℝ) : ℝ) : ℂ) * I).im =
        -y * Real.log (n : ℝ) := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
    rw [hre, him, show -y * Real.log (n : ℝ) = -(y * Real.log (n : ℝ)) by ring, Real.cos_neg]
    ring

/-- **THEOREM 68I.1 (`re_neg_logDeriv_zeta_three_four_one_nonneg` — UNCONDITIONAL)**:
    Classical Mertens / de la Vallée Poussin `3-4-1` trigonometric positivity for `-Re(ζ'/ζ)`:
    for every `σ > 1` and `t : ℝ`,
      `0 ≤ 3 * (-ζ'(σ)/ζ(σ)).re + 4 * (-ζ'(σ + it)/ζ(σ + it)).re + (-ζ'(σ + 2it)/ζ(σ + 2it)).re`. -/
theorem re_neg_logDeriv_zeta_three_four_one_nonneg {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
        4 * (-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) /
              riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re +
        (-deriv riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) /
          riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re := by
  have hs0_re : (1 : ℝ) < ((σ : ℂ) + ((0 : ℝ) : ℂ) * I).re := by simpa using hσ
  have hs1_re : (1 : ℝ) < ((σ : ℂ) + (t : ℂ) * I).re := by simpa using hσ
  have hs2_re : (1 : ℝ) < ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I).re := by simpa using hσ
  have hL0 := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs0_re
  have hL1 := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1_re
  have hL2 := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs2_re
  have hS0 := re_tsum_of_summable (ArithmeticFunction.LSeriesSummable_vonMangoldt hs0_re)
  have hS1 := re_tsum_of_summable (ArithmeticFunction.LSeriesSummable_vonMangoldt hs1_re)
  have hS2 := re_tsum_of_summable (ArithmeticFunction.LSeriesSummable_vonMangoldt hs2_re)
  have h0_eq : (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re =
      ∑' n : ℕ, (LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
        ((σ : ℂ) + ((0 : ℝ) : ℂ) * I) n).re := by
    have hsimp : ((σ : ℂ) + ((0 : ℝ) : ℂ) * I) = (σ : ℂ) := by simp
    rw [← hS0.1, show (∑' n, LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
      ((σ : ℂ) + ((0 : ℝ) : ℂ) * I) n) = LSeries (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
      ((σ : ℂ) + ((0 : ℝ) : ℂ) * I) from rfl, hL0, hsimp]
  have h1_eq : (-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) /
        riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re =
      ∑' n : ℕ, (LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
        ((σ : ℂ) + (t : ℂ) * I) n).re := by
    rw [← hS1.1, show (∑' n, LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
      ((σ : ℂ) + (t : ℂ) * I) n) = LSeries (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
      ((σ : ℂ) + (t : ℂ) * I) from rfl, hL1]
  have h2_eq : (-deriv riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) /
        riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re =
      ∑' n : ℕ, (LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) n).re := by
    rw [← hS2.1, show (∑' n, LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
      ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) n) = LSeries (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
      ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) from rfl, hL2]
  rw [h0_eq, h1_eq, h2_eq]
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add (hS0.2.mul_left 3) (hS1.2.mul_left 4),
    ← Summable.tsum_add ((hS0.2.mul_left 3).add (hS1.2.mul_left 4)) hS2.2]
  refine tsum_nonneg fun n => ?_
  rw [re_vonMangoldt_term σ 0 n, re_vonMangoldt_term σ t n, re_vonMangoldt_term σ (2 * t) n]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, zero_mul, Real.cos_zero, mul_one]
    have hlam : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
    have hexp : 0 ≤ Real.exp (-σ * Real.log (n : ℝ)) := (Real.exp_pos _).le
    have htrig : 0 ≤ 3 + 4 * Real.cos (t * Real.log (n : ℝ)) +
        Real.cos (2 * t * Real.log (n : ℝ)) := by
      have h2 := Real.cos_two_mul (t * Real.log (n : ℝ))
      rw [show 2 * t * Real.log (n : ℝ) = 2 * (t * Real.log (n : ℝ)) by ring, h2]
      nlinarith [sq_nonneg (1 + Real.cos (t * Real.log (n : ℝ)))]
    have hfac :
        3 * ((ArithmeticFunction.vonMangoldt n : ℝ) * Real.exp (-σ * Real.log (n : ℝ))) +
          4 * ((ArithmeticFunction.vonMangoldt n : ℝ) * Real.exp (-σ * Real.log (n : ℝ)) *
            Real.cos (t * Real.log (n : ℝ))) +
          (ArithmeticFunction.vonMangoldt n : ℝ) * Real.exp (-σ * Real.log (n : ℝ)) *
            Real.cos (2 * t * Real.log (n : ℝ)) =
        (ArithmeticFunction.vonMangoldt n : ℝ) * Real.exp (-σ * Real.log (n : ℝ)) *
          (3 + 4 * Real.cos (t * Real.log (n : ℝ)) + Real.cos (2 * t * Real.log (n : ℝ))) := by
      ring
    rw [hfac]
    exact mul_nonneg (mul_nonneg hlam hexp) htrig

/-- Explicit `N = 1` Euler–Maclaurin formula for `(z - 1) * emApprox 1 z`. -/
private lemma sub_one_mul_emApprox_one {z : ℂ} (hz : z ≠ 1) :
    (z - 1) * emApprox 1 z = 1 + (z - 1) / 2 + (z - 1) * z / 12 := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  unfold emApprox
  simp only [Finset.Ico_self, Finset.sum_empty, zero_add, Nat.cast_one, Complex.ofReal_one,
    Complex.one_cpow, mul_one]
  field_simp [hz1]
  ring

/-- Uniform upper bound `‖zetaResidueExt z‖ ≤ 6` on the closed disk `‖z - 2‖ ≤ 3/2`. -/
private lemma norm_zetaResidueExt_le_six_near_two {z : ℂ} (hz : ‖z - 2‖ ≤ (3 / 2 : ℝ)) :
    ‖zetaResidueExt z‖ ≤ 6 := by
  by_cases hz1 : z = 1
  · subst hz1; simp [zetaResidueExt]
  · have hre : (1 / 2 : ℝ) ≤ z.re := by
      have h1 : |(z - 2).re| ≤ ‖z - 2‖ := Complex.abs_re_le_norm (z - 2)
      have h2 : (z - 2).re = z.re - 2 := by simp
      rw [h2] at h1
      linarith [(abs_le.mp (le_trans h1 hz)).1]
    have hdom : z ∈ emDomain := ⟨by linarith, hz1⟩
    have hEM := riemannZeta_eulerMaclaurin_bound_of_emDomain hdom (N := 1) le_rfl
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at hEM
    have hz_eq : zetaResidueExt z = (z - 1) * riemannZeta z := by
      simp [zetaResidueExt, Function.update, hz1]
    have hnorm_z : ‖z‖ ≤ 7 / 2 := by
      calc ‖z‖ = ‖(z - 2) + 2‖ := by ring_nf
        _ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ = ‖z - 2‖ + 2 := by norm_num
        _ ≤ 7 / 2 := by linarith
    have hnorm_zm1 : ‖z - 1‖ ≤ 5 / 2 := by
      calc ‖z - 1‖ = ‖(z - 2) + 1‖ := by ring_nf
        _ ≤ ‖z - 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = ‖z - 2‖ + 1 := by norm_num
        _ ≤ 5 / 2 := by linarith
    have hnorm_zp1 : ‖z + 1‖ ≤ 9 / 2 := by
      calc ‖z + 1‖ = ‖(z - 2) + 3‖ := by ring_nf
        _ ≤ ‖z - 2‖ + ‖(3 : ℂ)‖ := norm_add_le _ _
        _ = ‖z - 2‖ + 3 := by norm_num
        _ ≤ 9 / 2 := by linarith
    have hmain : ‖(z - 1) * emApprox 1 z‖ ≤ 3 := by
      rw [sub_one_mul_emApprox_one hz1]
      have h1 : ‖(1 : ℂ) + (z - 1) / 2 + (z - 1) * z / 12‖ ≤
          ‖(1 : ℂ)‖ + ‖(z - 1) / 2‖ + ‖(z - 1) * z / 12‖ := by
        linarith [norm_add_le ((1 : ℂ) + (z - 1) / 2) ((z - 1) * z / 12),
          norm_add_le (1 : ℂ) ((z - 1) / 2)]
      have h2 : ‖(z - 1) / 2‖ = ‖z - 1‖ / 2 := by rw [norm_div]; norm_num
      have h3 : ‖(z - 1) * z / 12‖ = ‖z - 1‖ * ‖z‖ / 12 := by
        rw [norm_div, norm_mul]; norm_num
      have hprod : ‖z - 1‖ * ‖z‖ ≤ (5 / 2 : ℝ) * (7 / 2) :=
        mul_le_mul hnorm_zm1 hnorm_z (norm_nonneg _) (by positivity)
      rw [h2, h3] at h1
      simp only [norm_one] at h1
      linarith
    have herr : ‖(z - 1) * (riemannZeta z - emApprox 1 z)‖ ≤ 3 := by
      rw [norm_mul]
      have hden : (18 : ℝ) ≤ 12 * (z.re + 1) := by linarith
      have hnum : ‖z‖ * ‖z + 1‖ ≤ (7 / 2 : ℝ) * (9 / 2) :=
        mul_le_mul hnorm_z hnorm_zp1 (norm_nonneg _) (by positivity)
      have hfrac : ‖z‖ * ‖z + 1‖ / (12 * (z.re + 1)) ≤ ((7 / 2 : ℝ) * (9 / 2)) / 18 :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      have hmul : ‖z - 1‖ * ‖riemannZeta z - emApprox 1 z‖ ≤
          (5 / 2 : ℝ) * (((7 / 2 : ℝ) * (9 / 2)) / 18) :=
        mul_le_mul hnorm_zm1 (le_trans hEM hfrac) (norm_nonneg _) (by positivity)
      linarith
    rw [hz_eq]
    have hsplit : (z - 1) * riemannZeta z =
        (z - 1) * emApprox 1 z + (z - 1) * (riemannZeta z - emApprox 1 z) := by ring
    rw [hsplit]
    linarith [norm_add_le ((z - 1) * emApprox 1 z) ((z - 1) * (riemannZeta z - emApprox 1 z))]

/-- **THEOREM 68I.2 (`re_neg_logDeriv_zeta_real_le` — UNCONDITIONAL)**:
    Explicit real-axis pole bound on `(1, 2]`: for every `σ ∈ (1, 2]`,
      `(-ζ'(σ)/ζ(σ)).re ≤ 1 / (σ - 1) + 72`. -/
theorem re_neg_logDeriv_zeta_real_le {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + 72 := by
  have hσ_ne : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hζ_ne : riemannZeta (σ : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ1)
  have hsub_ne : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hσ_ne
  -- Lower bound `1 ≤ ‖zetaResidueExt σ‖` via `N = 1` Euler–Maclaurin
  have hdom : (σ : ℂ) ∈ emDomain := ⟨by simp; linarith, hσ_ne⟩
  have hEM := riemannZeta_eulerMaclaurin_bound_of_emDomain hdom (N := 1) le_rfl
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hEM
  have hz_eq : zetaResidueExt (σ : ℂ) = ((σ : ℂ) - 1) * riemannZeta (σ : ℂ) := by
    simp [zetaResidueExt, Function.update, hσ_ne]
  have hnorm_ge1 : (1 : ℝ) ≤ ‖zetaResidueExt (σ : ℂ)‖ := by
    have hmain_eq : ((σ : ℂ) - 1) * emApprox 1 (σ : ℂ) =
        ((1 + (σ - 1) / 2 + (σ - 1) * σ / 12 : ℝ) : ℂ) := by
      rw [sub_one_mul_emApprox_one hσ_ne]; push_cast; ring
    have hmain_norm : ‖((σ : ℂ) - 1) * emApprox 1 (σ : ℂ)‖ =
        1 + (σ - 1) / 2 + (σ - 1) * σ / 12 := by
      rw [hmain_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by nlinarith)]
    have hnorm_σ : ‖(σ : ℂ)‖ = σ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hnorm_σ1 : ‖(σ : ℂ) + 1‖ = σ + 1 := by
      rw [show (σ : ℂ) + 1 = ((σ + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hnorm_sub : ‖(σ : ℂ) - 1‖ = σ - 1 := by
      rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hre_σ : ((σ : ℂ)).re = σ := by simp
    rw [hnorm_σ, hnorm_σ1, hre_σ] at hEM
    have herr_le : ‖((σ : ℂ) - 1) * (riemannZeta (σ : ℂ) - emApprox 1 (σ : ℂ))‖ ≤
        (σ - 1) * σ / 12 := by
      rw [norm_mul, hnorm_sub]
      have hsimp : σ * (σ + 1) / (12 * (σ + 1)) = σ / 12 := by
        have hpos : σ + 1 ≠ 0 := by linarith
        field_simp [hpos]
      rw [hsimp] at hEM
      have := mul_le_mul_of_nonneg_left hEM (by linarith : 0 ≤ σ - 1)
      linarith
    have htri : ‖((σ : ℂ) - 1) * emApprox 1 (σ : ℂ)‖ ≤
        ‖zetaResidueExt (σ : ℂ)‖ + ‖((σ : ℂ) - 1) * (riemannZeta (σ : ℂ) - emApprox 1 (σ : ℂ))‖ := by
      rw [hz_eq]
      have hrew : ((σ : ℂ) - 1) * emApprox 1 (σ : ℂ) =
          ((σ : ℂ) - 1) * riemannZeta (σ : ℂ) - ((σ : ℂ) - 1) * (riemannZeta (σ : ℂ) - emApprox 1 (σ : ℂ)) := by
        ring
      rw [hrew]
      exact norm_sub_le _ _
    linarith
  -- Upper bound `‖deriv zetaResidueExt σ‖ ≤ 72` via `cauchy_deriv_bound_of_ball`
  have hderiv_le72 : ‖deriv zetaResidueExt (σ : ℂ)‖ ≤ 72 := by
    let F : ℂ → ℂ := fun w => zetaResidueExt ((2 : ℂ) + w)
    have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 2) :=
      (differentiable_zetaResidueExt.comp ((differentiable_const (2 : ℂ)).add differentiable_id)).differentiableOn
    have hF_bd : ∀ w : ℂ, ‖w‖ ≤ (3 / 2 : ℝ) → ‖F w‖ ≤ 6 := by
      intro w hw
      refine norm_zetaResidueExt_le_six_near_two ?_
      simpa using hw
    have hcd := cauchy_deriv_bound_of_ball (F := F) (R := 2) (r₀ := 1) (r₁ := 3 / 2) (B := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hF_diff hF_bd
    have hw_norm : ‖(σ : ℂ) - 2‖ ≤ 1 := by
      rw [show (σ : ℂ) - 2 = ((σ - 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hcd_w := hcd ((σ : ℂ) - 2) hw_norm
    have hF_deriv_eq : deriv F ((σ : ℂ) - 2) = deriv zetaResidueExt (σ : ℂ) := by
      have hcomp : HasDerivAt F (deriv zetaResidueExt ((2 : ℂ) + ((σ : ℂ) - 2)) * 1) ((σ : ℂ) - 2) :=
        (differentiable_zetaResidueExt ((2 : ℂ) + ((σ : ℂ) - 2))).hasDerivAt.comp ((σ : ℂ) - 2)
          ((hasDerivAt_id ((σ : ℂ) - 2)).const_add (2 : ℂ))
      rw [hcomp.deriv, mul_one, show (2 : ℂ) + ((σ : ℂ) - 2) = (σ : ℂ) by ring]
    rw [hF_deriv_eq] at hcd_w
    linarith
  -- Logarithmic derivative identity at `σ`
  have hlog_id :
      deriv zetaResidueExt (σ : ℂ) / zetaResidueExt (σ : ℂ) =
        ((σ : ℂ) - 1)⁻¹ + deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) := by
    have hev : (fun z : ℂ => (z - 1) * riemannZeta z) =ᶠ[𝓝 (σ : ℂ)] zetaResidueExt := by
      filter_upwards [isOpen_ne.mem_nhds hσ_ne] with z hz
      simp [zetaResidueExt, Function.update, hz]
    have hd_prod : HasDerivAt (fun z : ℂ => (z - 1) * riemannZeta z)
        (1 * riemannZeta (σ : ℂ) + ((σ : ℂ) - 1) * deriv riemannZeta (σ : ℂ)) (σ : ℂ) :=
      ((hasDerivAt_id (σ : ℂ)).sub_const (1 : ℂ)).mul (differentiableAt_riemannZeta hσ_ne).hasDerivAt
    have hd_ext : deriv zetaResidueExt (σ : ℂ) =
        riemannZeta (σ : ℂ) + ((σ : ℂ) - 1) * deriv riemannZeta (σ : ℂ) := by
      have h := (hd_prod.congr_of_eventuallyEq hev.symm).deriv
      simpa using h
    rw [hd_ext, hz_eq]
    field_simp [hsub_ne, hζ_ne]
  have hneg_eq :
      -deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) =
        ((σ : ℂ) - 1)⁻¹ - deriv zetaResidueExt (σ : ℂ) / zetaResidueExt (σ : ℂ) := by
    linear_combination hlog_id
  have hinv_re : (((σ : ℂ) - 1)⁻¹).re = 1 / (σ - 1) := by
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_inv,
      Complex.ofReal_re, one_div]
  have hratio_le : ‖deriv zetaResidueExt (σ : ℂ) / zetaResidueExt (σ : ℂ)‖ ≤ 72 := by
    rw [norm_div]
    calc ‖deriv zetaResidueExt (σ : ℂ)‖ / ‖zetaResidueExt (σ : ℂ)‖
        ≤ 72 / 1 := div_le_div₀ (by positivity) hderiv_le72 (by norm_num) hnorm_ge1
      _ = 72 := by norm_num
  have hre_abs : |(deriv zetaResidueExt (σ : ℂ) / zetaResidueExt (σ : ℂ)).re| ≤ 72 :=
    le_trans (Complex.abs_re_le_norm _) hratio_le
  rw [hneg_eq, Complex.sub_re, hinv_re]
  linarith [(abs_le.mp hre_abs).1]

/-- Every zero of `zetaResidueExt` has real part strictly less than `1`. -/
private lemma zetaResidueExt_zero_re_lt_one {ρ : ℂ} (hρ : zetaResidueExt ρ = 0) : ρ.re < 1 := by
  by_contra hge
  have hre1 : (1 : ℝ) ≤ ρ.re := not_lt.mp hge
  by_cases h1 : ρ = 1
  · subst h1; simp [zetaResidueExt] at hρ
  · simp only [zetaResidueExt, Function.update, h1, ↓reduceDIte] at hρ
    exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re hre1) hρ

/-- Continuity limit extending `zetaResidueExt_local_zero_count_and_logDeriv_decomp` to every
    height `t ∈ (T, T + 1)` (even when `t = ρ.im` for some zero `ρ ∈ L`) for `σ ∈ (1, 2]`. -/
private lemma local_logDeriv_bound_of_re_gt_one {T σ t : ℝ}
    (hT : 5 ≤ T) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (ht : t ∈ Set.Ioo T (T + 1)) :
    ∃ L : List ℂ,
      (∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 2 → T ≤ z.im → z.im ≤ T + 1 →
        zetaResidueExt z = 0 → z ∈ L) ∧
      (∀ ρ ∈ L, ρ.re < 1) ∧
      ‖deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) /
          riemannZeta ((σ : ℂ) + (t : ℂ) * I) -
        (L.map (fun ρ => ((σ : ℂ) + (t : ℂ) * I - ρ)⁻¹)).sum‖ ≤
        15156 * (Real.log T + 1) := by
  obtain ⟨L, _, hL_cover, hL_zero, hL_decomp⟩ := zetaResidueExt_local_zero_count_and_logDeriv_decomp_with_zeros hT
  have hL_re : ∀ ρ ∈ L, ρ.re < 1 := fun ρ hρ => zetaResidueExt_zero_re_lt_one (hL_zero ρ hρ)
  refine ⟨L, hL_cover, hL_re, ?_⟩
  let G : ℝ → ℂ := fun y =>
    deriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) / riemannZeta ((σ : ℂ) + (y : ℂ) * I) -
      (L.map (fun ρ => ((σ : ℂ) + (y : ℂ) * I - ρ)⁻¹)).sum
  have hpath_cont : Continuous (fun y : ℝ => (σ : ℂ) + (y : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hG_cont : ContinuousAt G t := by
    have hU : IsOpen {s : ℂ | s ≠ 1} := isOpen_ne
    have hdiff : DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} :=
      fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
    have hs_ne1 : (σ : ℂ) + (t : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hs_ζ : riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0 :=
      riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ1)
    have hder_at : ContinuousAt (deriv riemannZeta) ((σ : ℂ) + (t : ℂ) * I) :=
      (hdiff.deriv hU).continuousOn.continuousAt (hU.mem_nhds hs_ne1)
    have hζ_at : ContinuousAt riemannZeta ((σ : ℂ) + (t : ℂ) * I) :=
      (differentiableAt_riemannZeta hs_ne1).continuousAt
    have hpart1 : ContinuousAt (fun y : ℝ =>
        deriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) / riemannZeta ((σ : ℂ) + (y : ℂ) * I)) t :=
      (ContinuousAt.comp (g := deriv riemannZeta) (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * I)
        hder_at hpath_cont.continuousAt).div
      (ContinuousAt.comp (g := riemannZeta) (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * I)
        hζ_at hpath_cont.continuousAt) hs_ζ
    have hpart2 : ∀ l : List ℂ, (∀ ρ ∈ l, ρ.re < 1) →
        ContinuousAt (fun y : ℝ => (l.map (fun ρ => ((σ : ℂ) + (y : ℂ) * I - ρ)⁻¹)).sum) t := by
      intro l hl
      induction l with
      | nil => simpa using continuousAt_const
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have ha_ne : (σ : ℂ) + (t : ℂ) * I - a ≠ 0 := by
          intro h0
          have hre := congrArg Complex.re h0
          simp at hre
          linarith [hl a (List.mem_cons_self ..)]
        have ha_cont : ContinuousAt (fun y : ℝ => ((σ : ℂ) + (y : ℂ) * I - a)⁻¹) t :=
          (hpath_cont.continuousAt.sub continuousAt_const).inv₀ ha_ne
        exact ha_cont.add (ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem _ hρ)))
    exact hpart1.sub (hpart2 L hL_re)
  have hEv_avoid : ∀ l : List ℂ, ∀ᶠ y in 𝓝[>] t, ∀ ρ ∈ l, y ≠ ρ.im := by
    intro l
    induction l with
    | nil => exact Filter.Eventually.of_forall fun _ _ h => absurd h (List.not_mem_nil)
    | cons a tl ih =>
      have ha_ev : ∀ᶠ y in 𝓝[>] t, y ≠ a.im := by
        by_cases hEq : t = a.im
        · subst hEq
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact ne_of_gt hy
        · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hEq)
      filter_upwards [ha_ev, ih] with y hya hytl ρ hρ
      rcases List.mem_cons.mp hρ with rfl | hρ_tl
      · exact hya
      · exact hytl ρ hρ_tl
  have hEv_Ioo : ∀ᶠ y in 𝓝[>] t, y ∈ Set.Ioo T (T + 1) :=
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht)
  have hEv_bd : ∀ᶠ y in 𝓝[>] t, ‖G y‖ ≤ 15156 * (Real.log T + 1) := by
    filter_upwards [hEv_Ioo, hEv_avoid L] with y hy_Ioo hy_avoid
    exact hL_decomp y hy_Ioo hy_avoid σ ⟨by linarith, hσ2⟩
  exact le_of_tendsto (hG_cont.norm.tendsto.mono_left nhdsWithin_le_nhds) hEv_bd

/-- Every term `Re(1 / (σ + i t - ρ))` is strictly positive when `ρ.re < 1 < σ`. -/
private lemma re_inv_sub_nonneg_of_re_lt {σ t : ℝ} {ρ : ℂ} (hρ : ρ.re < σ) :
    0 ≤ (((σ : ℂ) + (t : ℂ) * I - ρ)⁻¹).re := by
  rw [Complex.inv_re]
  have hre : ((σ : ℂ) + (t : ℂ) * I - ρ).re = σ - ρ.re := by simp
  rw [hre]
  exact div_nonneg (by linarith) (Complex.normSq_nonneg _)

/-- Sum of `Re(1 / (σ + i t - ρ))` over a list of zeros with `ρ.re < 1 < σ` is nonnegative,
    and if `ρ₀ ∈ L` then the sum is at least `Re(1 / (σ + i t - ρ₀))`. -/
private lemma list_sum_re_inv_ge {σ t : ℝ} (L : List ℂ) (hL : ∀ ρ ∈ L, ρ.re < σ) :
    0 ≤ ((L.map (fun ρ => ((σ : ℂ) + (t : ℂ) * I - ρ)⁻¹)).sum).re ∧
    ∀ ρ₀ ∈ L, (((σ : ℂ) + (t : ℂ) * I - ρ₀)⁻¹).re ≤
      ((L.map (fun ρ => ((σ : ℂ) + (t : ℂ) * I - ρ)⁻¹)).sum).re := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha : 0 ≤ (((σ : ℂ) + (t : ℂ) * I - a)⁻¹).re :=
      re_inv_sub_nonneg_of_re_lt (hL a (List.mem_cons_self ..))
    have htl := ih (fun ρ hρ => hL ρ (List.mem_cons_of_mem _ hρ))
    simp only [List.map_cons, List.sum_cons, Complex.add_re]
    refine ⟨by linarith [htl.1], ?_⟩
    intro ρ₀ hρ₀
    rcases List.mem_cons.mp hρ₀ with rfl | hρ₀_tl
    · linarith [htl.1]
    · linarith [htl.2 ρ₀ hρ₀_tl]

/-- Upper bound for `Re(-ζ'(σ + i t) / ζ(σ + i t))` on `σ ∈ (1, 2]`, `t ≥ 6` (general). -/
private lemma re_neg_logDeriv_zeta_upper {σ t : ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (ht : 6 ≤ t) :
    (-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) /
      riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re ≤
      15156 * (Real.log t + 1) := by
  set T : ℝ := t - 1 / 2
  have hT5 : 5 ≤ T := by dsimp only [T]; linarith
  have ht_Ioo : t ∈ Set.Ioo T (T + 1) := by dsimp only [T]; constructor <;> linarith
  obtain ⟨L, _, hL_re, hbd⟩ := local_logDeriv_bound_of_re_gt_one hT5 hσ1 hσ2 ht_Ioo
  have hsum_nn := (list_sum_re_inv_ge (σ := σ) (t := t) L (fun ρ hρ => lt_trans (hL_re ρ hρ) hσ1)).1
  have hre_abs :
      |(deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) /
          riemannZeta ((σ : ℂ) + (t : ℂ) * I) -
        (L.map (fun ρ => ((σ : ℂ) + (t : ℂ) * I - ρ)⁻¹)).sum).re| ≤
        15156 * (Real.log T + 1) :=
    le_trans (Complex.abs_re_le_norm _) hbd
  have hlog_le : Real.log T ≤ Real.log t :=
    Real.log_le_log (by dsimp only [T]; linarith) (by dsimp only [T]; linarith)
  have hneg_re :
      (-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) /
        riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re =
      -(deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) /
        riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re := by
    rw [neg_div, Complex.neg_re]
  rw [Complex.sub_re] at hre_abs
  rw [hneg_re]
  linarith [(abs_le.mp hre_abs).1, hsum_nn, hlog_le]

/-- Upper bound for `Re(-ζ'(σ + i t) / ζ(σ + i t))` when `β + i t` is a zero of `ζ` (`1/2 ≤ β < 1`). -/
private lemma re_neg_logDeriv_zeta_upper_of_zero {σ β t : ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (hβ_lo : 1 / 2 ≤ β) (hβ_hi : β < 1) (ht : 6 ≤ t)
    (hzero : riemannZeta ((β : ℂ) + (t : ℂ) * I) = 0) :
    (-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) /
      riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re ≤
      -(1 / (σ - β)) + 15156 * (Real.log t + 1) := by
  set T : ℝ := t - 1 / 2
  have hT5 : 5 ≤ T := by dsimp only [T]; linarith
  have ht_Ioo : t ∈ Set.Ioo T (T + 1) := by dsimp only [T]; constructor <;> linarith
  obtain ⟨L, hL_cover, hL_re, hbd⟩ := local_logDeriv_bound_of_re_gt_one hT5 hσ1 hσ2 ht_Ioo
  set ρ₀ : ℂ := (β : ℂ) + (t : ℂ) * I
  have hρ₀_ne1 : ρ₀ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [ρ₀] at this; linarith
  have hρ₀_ext : zetaResidueExt ρ₀ = 0 := by
    simp [zetaResidueExt, Function.update, hρ₀_ne1, ρ₀, hzero]
  have hρ₀_mem : ρ₀ ∈ L :=
    hL_cover ρ₀ (by simp [ρ₀]; linarith) (by simp [ρ₀]; linarith)
      (by simp [ρ₀, T]) (by simp [ρ₀, T]; linarith) hρ₀_ext
  have hsum_ge := (list_sum_re_inv_ge (σ := σ) (t := t) L
    (fun ρ hρ => lt_trans (hL_re ρ hρ) hσ1)).2 ρ₀ hρ₀_mem
  have hterm0 : (((σ : ℂ) + (t : ℂ) * I - ρ₀)⁻¹).re = 1 / (σ - β) := by
    have hsub : (σ : ℂ) + (t : ℂ) * I - ρ₀ = ((σ - β : ℝ) : ℂ) := by
      dsimp only [ρ₀]; push_cast; ring
    rw [hsub, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  rw [hterm0] at hsum_ge
  have hre_abs :
      |(deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) /
          riemannZeta ((σ : ℂ) + (t : ℂ) * I) -
        (L.map (fun ρ => ((σ : ℂ) + (t : ℂ) * I - ρ)⁻¹)).sum).re| ≤
        15156 * (Real.log T + 1) :=
    le_trans (Complex.abs_re_le_norm _) hbd
  have hlog_le : Real.log T ≤ Real.log t :=
    Real.log_le_log (by dsimp only [T]; linarith) (by dsimp only [T]; linarith)
  have hneg_re :
      (-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) /
        riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re =
      -(deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) /
        riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re := by
    rw [neg_div, Complex.neg_re]
  rw [Complex.sub_re] at hre_abs
  rw [hneg_re]
  linarith [(abs_le.mp hre_abs).1, hsum_ge, hlog_le]

/-- **THEOREM 68I.3 (`riemannZeta_ne_zero_of_deLaValleePoussin_region` — UNCONDITIONAL)**:
    EXPLICIT DE LA VALLÉE POUSSIN ZERO-FREE REGION FOR `riemannZeta`:
    For every `s : ℂ` with `6 ≤ |s.im|` and
      `1 - 1 / (1400000 * (Real.log |s.im| + 1)) < s.re`,
    `riemannZeta s ≠ 0`. -/
theorem riemannZeta_ne_zero_of_deLaValleePoussin_region
    {s : ℂ} (ht : 6 ≤ |s.im|)
    (hre : 1 - 1 / (1400000 * (Real.log |s.im| + 1)) < s.re) :
    riemannZeta s ≠ 0 := by
  by_cases hs1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hs1
  intro hzero
  have hs_lt1 : s.re < 1 := lt_of_not_ge hs1
  set t : ℝ := |s.im|
  set β : ℝ := s.re
  have ht6 : 6 ≤ t := ht
  have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hlogt1_ge1 : 1 ≤ Real.log t + 1 := by linarith
  have hβ_ge_half : (1 / 2 : ℝ) ≤ β := by
    have hinv_le : 1 / (1400000 * (Real.log t + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  -- Reduce to positive imaginary part `β + t * I` via Schwarz reflection
  have hzero_pos : riemannZeta ((β : ℂ) + (t : ℂ) * I) = 0 := by
    have hs_decomp : s = (β : ℂ) + (s.im : ℂ) * I := by
      apply Complex.ext <;> simp [β]
    by_cases him : 0 ≤ s.im
    · have ht_eq : t = s.im := abs_of_nonneg him
      rw [ht_eq, ← hs_decomp]; exact hzero
    · have ht_eq : t = -s.im := abs_of_neg (lt_of_not_ge him)
      have hs_ne1 : s ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      have hconj_eq : starRingEnd ℂ s = (β : ℂ) + (t : ℂ) * I := by
        apply Complex.ext <;> simp [β, ht_eq]
      rw [← hconj_eq, riemannZeta_conj_and_logDeriv_norm.1 s hs_ne1, hzero, map_zero]
  -- Choose `σ = 1 + δ` with `δ = 1 / (200000 * (log t + 1))`
  set δ : ℝ := 1 / (200000 * (Real.log t + 1))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]
    rw [div_le_one (by positivity)]
    nlinarith
  set σ : ℝ := 1 + δ
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith
  have hσ2 : σ ≤ 2 := by dsimp only [σ]; linarith
  have h341 := re_neg_logDeriv_zeta_three_four_one_nonneg hσ1 t
  have hpole := re_neg_logDeriv_zeta_real_le hσ1 hσ2
  have hmid := re_neg_logDeriv_zeta_upper_of_zero hσ1 hσ2 hβ_ge_half hs_lt1 ht6 hzero_pos
  have h2t := re_neg_logDeriv_zeta_upper hσ1 hσ2 (show (6 : ℝ) ≤ 2 * t by linarith)
  have hlog2t : Real.log (2 * t) + 1 ≤ 2 * (Real.log t + 1) := by
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith
  have hcomb : 4 / (σ - β) ≤ 3 / (σ - 1) + 100000 * (Real.log t + 1) := by
    have h3div : 3 * (1 / (σ - 1)) = 3 / (σ - 1) := by ring
    have h4div : 4 * (-(1 / (σ - β))) = -(4 / (σ - β)) := by ring
    linarith [h341, hpole, hmid, h2t, hlog2t, hlogt1_ge1, h3div, h4div]
  have hσm1 : σ - 1 = δ := by dsimp only [σ]; ring
  have hσmβ : σ - β = δ + (1 - β) := by dsimp only [σ]; ring
  have hhalf_inv : 100000 * (Real.log t + 1) = 1 / (2 * δ) := by
    dsimp only [δ]
    have hpos : Real.log t + 1 ≠ 0 := by linarith
    field_simp [hpos]
    ring
  rw [hσm1, hσmβ, hhalf_inv] at hcomb
  have hden_pos : 0 < δ + (1 - β) := by linarith
  have hclear : 8 * δ ≤ 7 * (δ + (1 - β)) := by
    have h1 : 4 / (δ + (1 - β)) ≤ 7 / (2 * δ) := by
      have hsum : 3 / δ + 1 / (2 * δ) = 7 / (2 * δ) := by
        field_simp [hδ_pos.ne']
        ring
      linarith
    have h2 := (div_le_div_iff₀ hden_pos (by positivity : 0 < 2 * δ)).mp h1
    linarith
  have hgap : δ / 7 ≤ 1 - β := by linarith
  have hδ7 : δ / 7 = 1 / (1400000 * (Real.log t + 1)) := by
    dsimp only [δ]
    have hpos : Real.log t + 1 ≠ 0 := by linarith
    field_simp [hpos]
    ring
  rw [hδ7] at hgap
  linarith [hre]

/-- **THEOREM 68I.4 (`criticalStripZero_re_mem_deLaValleePoussin_strip` — UNCONDITIONAL)**:
    Two-sided explicit de la Vallée Poussin zero-free strip for every nontrivial zero `ρ`
    of `riemannZeta` with `0 < ρ.re` and `6 ≤ |ρ.im|`:
      `1 / (1400000 * (log |ρ.im| + 1)) ≤ ρ.re ≤ 1 - 1 / (1400000 * (log |ρ.im| + 1))`. -/
theorem criticalStripZero_re_mem_deLaValleePoussin_strip
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hre0 : 0 < ρ.re) (ht : 6 ≤ |ρ.im|) :
    1 / (1400000 * (Real.log |ρ.im| + 1)) ≤ ρ.re ∧
    ρ.re ≤ 1 - 1 / (1400000 * (Real.log |ρ.im| + 1)) := by
  have hright : ρ.re ≤ 1 - 1 / (1400000 * (Real.log |ρ.im| + 1)) := by
    by_contra hlt
    exact riemannZeta_ne_zero_of_deLaValleePoussin_region ht (lt_of_not_ge hlt) hρ
  have hlt1 : ρ.re < 1 := by
    have hpos : 0 < 1 / (1400000 * (Real.log |ρ.im| + 1)) := by
      have : 0 ≤ Real.log |ρ.im| := Real.log_nonneg (by linarith)
      positivity
    linarith
  have hξ : RiemannVonMangoldtStep68D.riemannXi ρ = 0 := riemannXi_zero_iff_criticalStripZero.mpr ⟨hre0, hlt1, hρ⟩
  have hξ1 : RiemannVonMangoldtStep68D.riemannXi (1 - ρ) = 0 := by rw [riemannXi_one_sub]; exact hξ
  have hcs1 : criticalStripZero (1 - ρ) := riemannXi_zero_iff_criticalStripZero.mp hξ1
  have him1 : |(1 - ρ).im| = |ρ.im| := by simp [abs_neg]
  have hright1 : (1 - ρ).re ≤ 1 - 1 / (1400000 * (Real.log |ρ.im| + 1)) := by
    by_contra hlt
    have hgt : 1 - 1 / (1400000 * (Real.log |(1 - ρ).im| + 1)) < (1 - ρ).re := by
      rw [him1]; exact lt_of_not_ge hlt
    exact riemannZeta_ne_zero_of_deLaValleePoussin_region (by rw [him1]; exact ht) hgt hcs1.2.2
  have hleft : 1 / (1400000 * (Real.log |ρ.im| + 1)) ≤ ρ.re := by
    simp only [Complex.sub_re, Complex.one_re] at hright1
    linarith
  exact ⟨hleft, hright⟩

/-- **THEOREM 68I.5 (`step68I_deLaValleePoussin_zeroFree_master` — UNCONDITIONAL)**:
    Master packaging of the explicit de la Vallée Poussin zero-free region and two-sided
    critical-strip exclusion theorem for Mathlib's `riemannZeta`. -/
theorem step68I_deLaValleePoussin_zeroFree_master :
    (∀ {σ : ℝ}, 1 < σ → ∀ t : ℝ,
      0 ≤ 3 * (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
          4 * (-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) /
                riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re +
          (-deriv riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) /
            riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re) ∧
    (∀ {s : ℂ}, 6 ≤ |s.im| →
      1 - 1 / (1400000 * (Real.log |s.im| + 1)) < s.re → riemannZeta s ≠ 0) ∧
    (∀ {ρ : ℂ}, riemannZeta ρ = 0 → 0 < ρ.re → 6 ≤ |ρ.im| →
      1 / (1400000 * (Real.log |ρ.im| + 1)) ≤ ρ.re ∧
      ρ.re ≤ 1 - 1 / (1400000 * (Real.log |ρ.im| + 1))) :=
  ⟨fun hσ t => re_neg_logDeriv_zeta_three_four_one_nonneg hσ t,
   fun ht hre => riemannZeta_ne_zero_of_deLaValleePoussin_region ht hre,
   fun hρ hre0 ht => criticalStripZero_re_mem_deLaValleePoussin_strip hρ hre0 ht⟩

end CompleteRiemannVerification.ZeroFreeRegionStep68I

#print axioms CompleteRiemannVerification.ZeroFreeRegionStep68I.re_neg_logDeriv_zeta_three_four_one_nonneg
#print axioms CompleteRiemannVerification.ZeroFreeRegionStep68I.re_neg_logDeriv_zeta_real_le
#print axioms CompleteRiemannVerification.ZeroFreeRegionStep68I.riemannZeta_ne_zero_of_deLaValleePoussin_region
#print axioms CompleteRiemannVerification.ZeroFreeRegionStep68I.criticalStripZero_re_mem_deLaValleePoussin_strip
#print axioms CompleteRiemannVerification.ZeroFreeRegionStep68I.step68I_deLaValleePoussin_zeroFree_master
