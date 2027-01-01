import RiemannVonMangoldtStep68G

-- ============================================================================
-- STEP 68H: UNCONDITIONAL BACKLUND S(T) = O(log T) & O(1) PREDICTOR CLOSURE
-- Wires Backlund's real-part sign-change argument directly to Step 68G's
-- entire Blaschke factorization (`entire_blaschke_zero_count_and_bound`) and
-- strip polynomial bound (`norm_riemannZeta_strip_poly_bound`), upgrading:
--   • |horizontalZetaArg T| ≤ (35/2) * π * log T          (for all T ≥ 5)
--   • |riemannVonMangoldtS T| ≤ 1/2 + (35/2) * log T      (for all T ≥ 5)
--   • |N(T) - N_main(T)| ≤ 1/2 + (35/2) * log T + 7/(16πT)
--   • Equation 1 & Equation 2 predictor-to-actual-zero error bounds from
--     O((log γ_k)² / log T₀) [const 26514/π] down to O(log(γ_k+1) / log T₀)
--     [const 35/2] — i.e., O(1) as γ_k → ∞.
-- Sole Author: Anthony Raymond Costello (December 31, 2026)
-- ============================================================================

namespace CompleteRiemannVerification.RiemannVonMangoldtStep68H

open scoped BigOperators Real Nat Topology
open Complex Filter Set MeasureTheory
open CompleteRiemannVerification.RiemannVonMangoldtStep68B
open CompleteRiemannVerification.RiemannVonMangoldtStep68C
open CompleteRiemannVerification.RiemannVonMangoldtStep68D
open CompleteRiemannVerification.RiemannVonMangoldtStep68E
open CompleteRiemannVerification.RiemannVonMangoldtStep68F
open CompleteRiemannVerification.RiemannVonMangoldtStep68G

/-- **BACKLUND SUBINTERVAL BOUND (POSITIVE REAL PART)**:
    If `F` is holomorphic on an open set `U ⊇ [a, b]` (`a < b`), nonvanishing on `[a, b]`,
    and `0 < (F x).re` on `(a, b)`, then `|∫ x in a..b, (deriv F x / F x).im| ≤ π`. -/
private lemma abs_integral_im_logDeriv_le_pi_of_re_pos {F : ℂ → ℂ} {U : Set ℂ} {a b : ℝ}
    (hab : a < b) (hU : IsOpen U) (hsub : ∀ x ∈ Set.Icc a b, (x : ℂ) ∈ U)
    (hdiff : DifferentiableOn ℂ F U) (hne : ∀ x ∈ Set.Icc a b, F (x : ℂ) ≠ 0)
    (hre_pos : ∀ x ∈ Set.Ioo a b, 0 < (F (x : ℂ)).re) :
    |∫ x in a..b, (deriv F (x : ℂ) / F (x : ℂ)).im| ≤ Real.pi := by
  let g : ℝ → ℝ := fun x => (deriv F (x : ℂ) / F (x : ℂ)).im
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    have hc1 : ContinuousOn (fun x : ℝ => deriv F (x : ℂ)) (Set.Icc a b) :=
      (hdiff.deriv hU).continuousOn.comp Complex.continuous_ofReal.continuousOn
        (fun x hx => hsub x hx)
    have hc2 : ContinuousOn (fun x : ℝ => F (x : ℂ)) (Set.Icc a b) :=
      hdiff.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun x hx => hsub x hx)
    exact Complex.continuous_im.comp_continuousOn (hc1.div hc2 hne)
  have hsub_bd : ∀ a' b' : ℝ, a < a' → a' ≤ b' → b' < b → |∫ x in a'..b', g x| ≤ Real.pi := by
    intro a' b' ha' hab' hb'
    have hderiv : ∀ x ∈ Set.uIcc a' b',
        HasDerivAt (fun t : ℝ => Complex.log (F (t : ℂ))) (deriv F (x : ℂ) / F (x : ℂ)) x := by
      intro x hx
      rw [Set.uIcc_of_le hab'] at hx
      have hx_open : x ∈ Set.Ioo a b := ⟨lt_of_lt_of_le ha' hx.1, lt_of_le_of_lt hx.2 hb'⟩
      have hx_cc : x ∈ Set.Icc a b := ⟨hx_open.1.le, hx_open.2.le⟩
      have hF_diff : DifferentiableAt ℂ F (x : ℂ) := hdiff.differentiableAt (hU.mem_nhds (hsub x hx_cc))
      have hslit : F (x : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (hre_pos x hx_open))
      have hlog := ((Complex.hasDerivAt_log hslit).comp (x : ℂ) hF_diff.hasDerivAt).comp_ofReal
      rw [show (F (x : ℂ))⁻¹ * deriv F (x : ℂ) = deriv F (x : ℂ) / F (x : ℂ) by ring] at hlog
      exact hlog
    have hcont_c : ContinuousOn (fun x : ℝ => deriv F (x : ℂ) / F (x : ℂ)) (Set.uIcc a' b') := by
      rw [Set.uIcc_of_le hab']
      have hsub' : Set.Icc a' b' ⊆ Set.Icc a b := fun x hx =>
        ⟨le_trans ha'.le hx.1, le_trans hx.2 hb'.le⟩
      have hc1 : ContinuousOn (fun x : ℝ => deriv F (x : ℂ)) (Set.Icc a' b') :=
        (hdiff.deriv hU).continuousOn.comp Complex.continuous_ofReal.continuousOn
          (fun x hx => hsub x (hsub' hx))
      have hc2 : ContinuousOn (fun x : ℝ => F (x : ℂ)) (Set.Icc a' b') :=
        hdiff.continuousOn.comp Complex.continuous_ofReal.continuousOn
          (fun x hx => hsub x (hsub' hx))
      exact hc1.div hc2 (fun x hx => hne x (hsub' hx))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_c.intervalIntegrable
    have him : ∫ x in a'..b', g x = (Complex.log (F (b' : ℂ)) - Complex.log (F (a' : ℂ))).im := by
      have h1 := congrArg Complex.im hftc
      have h2 := Complex.imCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume) hcont_c.intervalIntegrable
      simpa [Complex.imCLM_apply, g] using h2.trans h1
    rw [him, Complex.sub_im, Complex.log_im, Complex.log_im]
    have ha_arg : |(F (a' : ℂ)).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hre_pos a' ⟨ha', lt_of_le_of_lt hab' hb'⟩))
    have hb_arg : |(F (b' : ℂ)).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hre_pos b' ⟨lt_of_lt_of_le ha' hab', hb'⟩))
    have htri := abs_sub (F (b' : ℂ)).arg (F (a' : ℂ)).arg
    linarith
  let a_seq : ℕ → ℝ := fun n => a + (b - a) / ((n + 3 : ℕ) : ℝ)
  let b_seq : ℕ → ℝ := fun n => b - (b - a) / ((n + 3 : ℕ) : ℝ)
  have ha_tend : Tendsto a_seq atTop (𝓝 a) := by
    have h0 : Tendsto (fun n : ℕ => (b - a) * (1 / ((n + 3 : ℕ) : ℝ))) atTop (𝓝 ((b - a) * 0)) :=
      tendsto_const_nhds.mul (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 3))
    rw [mul_zero] at h0
    have h1 := (tendsto_const_nhds (x := a)).add h0
    rw [add_zero] at h1
    exact h1.congr fun n => by dsimp [a_seq]; ring
  have hb_tend : Tendsto b_seq atTop (𝓝 b) := by
    have h0 : Tendsto (fun n : ℕ => (b - a) * (1 / ((n + 3 : ℕ) : ℝ))) atTop (𝓝 ((b - a) * 0)) :=
      tendsto_const_nhds.mul (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 3))
    rw [mul_zero] at h0
    have h1 := (tendsto_const_nhds (x := b)).sub h0
    rw [sub_zero] at h1
    exact h1.congr fun n => by dsimp [b_seq]; ring
  have hg_int : IntervalIntegrable g volume a b := by
    rw [← Set.uIcc_of_le hab.le] at hg_cont
    exact hg_cont.intervalIntegrable
  have hprim_cont : ContinuousOn (fun x : ℝ => ∫ t in a..x, g t) (Set.Icc a b) := by
    intro x hx
    have hcont_at : ContinuousWithinAt (fun y : ℝ => ∫ t in a..y, g t) (Set.Icc a b) x := by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hg_cont
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      set M' : ℝ := max 1 |M|
      refine ⟨ε / M', by positivity, fun y hy hxy => ?_⟩
      rw [Real.dist_eq] at hxy ⊢
      have hsub_int : (∫ t in a..y, g t) - (∫ t in a..x, g t) = ∫ t in x..y, g t := by
        have h1 : IntervalIntegrable g volume a x := hg_int.mono_set (Set.uIcc_subset_uIcc_left (by
          rw [Set.uIcc_of_le hab.le]; exact hx))
        have h2 : IntervalIntegrable g volume x y := hg_int.mono_set (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le hab.le]; exact hx) (by rw [Set.uIcc_of_le hab.le]; exact hy))
        linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
      rw [hsub_int]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y) (C := M')
        (f := g) fun t ht => by
          have ht_cc : t ∈ Set.Icc a b := by
            have hmem : t ∈ Set.uIcc x y := Set.uIoc_subset_uIcc ht
            exact Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hab.le]; exact hx)
              (by rw [Set.uIcc_of_le hab.le]; exact hy) hmem |> fun h => by
                rwa [Set.uIcc_of_le hab.le] at h
          calc ‖g t‖ ≤ M := hM t ht_cc
            _ ≤ |M| := le_abs_self M
            _ ≤ M' := le_max_right _ _
      simp only [Real.norm_eq_abs] at hbd
      calc |∫ t in x..y, g t| ≤ M' * |y - x| := hbd
        _ < M' * (ε / M') := mul_lt_mul_of_pos_left hxy (by positivity)
        _ = ε := by field_simp [show M' ≠ 0 by positivity]
    exact hcont_at
  have ha_mem : ∀ n : ℕ, a_seq n ∈ Set.Icc a b := fun n => by
    have hpos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
    have hge3 : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ n + 3 by omega)
    have hstep : (b - a) / ((n + 3 : ℕ) : ℝ) ≤ (b - a) / 3 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hge3
    dsimp [a_seq]
    exact ⟨by linarith [div_pos (sub_pos.mpr hab) hpos], by linarith⟩
  have hb_mem : ∀ n : ℕ, b_seq n ∈ Set.Icc a b := fun n => by
    have hpos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
    have hge3 : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ n + 3 by omega)
    have hstep : (b - a) / ((n + 3 : ℕ) : ℝ) ≤ (b - a) / 3 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hge3
    dsimp [b_seq]
    exact ⟨by linarith, by linarith [div_pos (sub_pos.mpr hab) hpos]⟩
  have ha_lim : Tendsto (fun n : ℕ => ∫ t in a..a_seq n, g t) atTop (𝓝 0) := by
    have h1 := (hprim_cont a ⟨le_rfl, hab.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_tend
        (Filter.Eventually.of_forall ha_mem))
    rw [intervalIntegral.integral_same] at h1
    exact h1
  have hb_lim : Tendsto (fun n : ℕ => ∫ t in a..b_seq n, g t) atTop (𝓝 (∫ t in a..b, g t)) :=
    (hprim_cont b ⟨hab.le, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb_tend
        (Filter.Eventually.of_forall hb_mem))
  have hlim : Tendsto (fun n : ℕ => ∫ t in a_seq n..b_seq n, g t) atTop (𝓝 (∫ t in a..b, g t)) := by
    have hsub_lim := hb_lim.sub ha_lim
    rw [sub_zero] at hsub_lim
    refine hsub_lim.congr fun n => ?_
    have h1 : IntervalIntegrable g volume a (a_seq n) := hg_int.mono_set
      (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hab.le]; exact ha_mem n))
    have h2 : IntervalIntegrable g volume (a_seq n) (b_seq n) := hg_int.mono_set
      (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hab.le]; exact ha_mem n)
        (by rw [Set.uIcc_of_le hab.le]; exact hb_mem n))
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  refine le_of_tendsto (continuous_abs.tendsto _ |>.comp hlim) (Filter.Eventually.of_forall fun n => ?_)
  have hpos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
  have hge3 : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ n + 3 by omega)
  have hstep : (b - a) / ((n + 3 : ℕ) : ℝ) ≤ (b - a) / 3 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) hge3
  exact hsub_bd (a_seq n) (b_seq n) (by dsimp [a_seq]; linarith [div_pos (sub_pos.mpr hab) hpos])
    (by dsimp [a_seq, b_seq]; linarith) (by dsimp [b_seq]; linarith [div_pos (sub_pos.mpr hab) hpos])

/-- **BACKLUND SUBINTERVAL BOUND (SIGN-CONSTANT REAL PART)**:
    If `F` is holomorphic on an open set `U ⊇ [a, b]` (`a ≤ b`), nonvanishing on `[a, b]`,
    and `(F x).re ≠ 0` on `(a, b)`, then `|∫ x in a..b, (deriv F x / F x).im| ≤ π`. -/
private lemma abs_integral_im_logDeriv_le_pi_of_re_ne_zero {F : ℂ → ℂ} {U : Set ℂ} {a b : ℝ}
    (hab : a ≤ b) (hU : IsOpen U) (hsub : ∀ x ∈ Set.Icc a b, (x : ℂ) ∈ U)
    (hdiff : DifferentiableOn ℂ F U) (hne : ∀ x ∈ Set.Icc a b, F (x : ℂ) ≠ 0)
    (hre_ne : ∀ x ∈ Set.Ioo a b, (F (x : ℂ)).re ≠ 0) :
    |∫ x in a..b, (deriv F (x : ℂ) / F (x : ℂ)).im| ≤ Real.pi := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp [Real.pi_pos.le]
  have hcont_re : ContinuousOn (fun x : ℝ => (F (x : ℂ)).re) (Set.Ioo a b) :=
    Complex.continuous_re.comp_continuousOn
      (hdiff.continuousOn.comp Complex.continuous_ofReal.continuousOn
        (fun x hx => hsub x ⟨hx.1.le, hx.2.le⟩))
  set m : ℝ := (a + b) / 2
  have hm : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  rcases lt_or_gt_of_ne (hre_ne m hm) with hm_neg | hm_pos
  · have hre_neg : ∀ x ∈ Set.Ioo a b, (F (x : ℂ)).re < 0 := by
      intro x hx
      by_contra hge
      push Not at hge
      have hpos : 0 < (F (x : ℂ)).re := lt_of_le_of_ne hge (hre_ne x hx).symm
      have h0_mem : (0 : ℝ) ∈ (fun t : ℝ => (F (t : ℂ)).re) '' Set.Ioo a b :=
        (isPreconnected_Ioo.image _ hcont_re).ordConnected.out
          ⟨m, hm, rfl⟩ ⟨x, hx, rfl⟩ ⟨hm_neg.le, hpos.le⟩
      obtain ⟨c, hc, hfc⟩ := h0_mem
      exact hre_ne c hc hfc
    have heq : ∀ x : ℝ, (deriv (fun z => -F z) (x : ℂ) / (-F (x : ℂ))).im =
        (deriv F (x : ℂ) / F (x : ℂ)).im := by
      intro x
      have h1 : deriv (fun z => -F z) (x : ℂ) = -deriv F (x : ℂ) := deriv.neg
      rw [h1, neg_div_neg_eq]
    have hbd := abs_integral_im_logDeriv_le_pi_of_re_pos (F := fun z => -F z) hab_lt hU hsub
      hdiff.neg (fun x hx => neg_ne_zero.mpr (hne x hx))
      (fun x hx => by simp; exact hre_neg x hx)
    simpa only [heq] using hbd
  · have hre_pos : ∀ x ∈ Set.Ioo a b, 0 < (F (x : ℂ)).re := by
      intro x hx
      by_contra hle
      push Not at hle
      have hneg : (F (x : ℂ)).re < 0 := lt_of_le_of_ne hle (hre_ne x hx)
      have h0_mem : (0 : ℝ) ∈ (fun t : ℝ => (F (t : ℂ)).re) '' Set.Ioo a b :=
        (isPreconnected_Ioo.image _ hcont_re).ordConnected.out
          ⟨x, hx, rfl⟩ ⟨m, hm, rfl⟩ ⟨hneg.le, hm_pos.le⟩
      obtain ⟨c, hc, hfc⟩ := h0_mem
      exact hre_ne c hc hfc
    exact abs_integral_im_logDeriv_le_pi_of_re_pos hab_lt hU hsub hdiff hne hre_pos

/-- **BACKLUND PARTITION INDUCTION**:
    If `L : List ℝ` is strictly increasing, lies in `(a, b)`, and contains every zero of
    `x ↦ (F x).re` in `(a, b)`, then `|∫ x in a..b, (deriv F x / F x).im| ≤ (L.length + 1) * π`. -/
private lemma abs_integral_im_logDeriv_le_of_sorted_re_zeros {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hdiff : DifferentiableOn ℂ F U) :
    ∀ (L : List ℝ) (a b : ℝ), a ≤ b →
      (∀ x ∈ Set.Icc a b, (x : ℂ) ∈ U) →
      (∀ x ∈ Set.Icc a b, F (x : ℂ) ≠ 0) →
      L.Pairwise (· < ·) →
      (∀ c ∈ L, a < c ∧ c < b) →
      (∀ x ∈ Set.Ioo a b, (F (x : ℂ)).re = 0 → x ∈ L) →
      |∫ x in a..b, (deriv F (x : ℂ) / F (x : ℂ)).im| ≤ ((L.length : ℝ) + 1) * Real.pi := by
  intro L
  induction L with
  | nil =>
    intro a b hab hsub hne _ _ hzeros
    have hre_ne : ∀ x ∈ Set.Ioo a b, (F (x : ℂ)).re ≠ 0 := fun x hx h0 => by
      have := hzeros x hx h0; simp at this
    simpa using abs_integral_im_logDeriv_le_pi_of_re_ne_zero hab hU hsub hdiff hne hre_ne
  | cons c rest ih =>
    intro a b hab hsub hne hpw hmem hzeros
    have hc : a < c ∧ c < b := hmem c List.mem_cons_self
    have hpw_cons := List.pairwise_cons.mp hpw
    have hsub_ac : ∀ x ∈ Set.Icc a c, (x : ℂ) ∈ U := fun x hx => hsub x ⟨hx.1, le_trans hx.2 hc.2.le⟩
    have hne_ac : ∀ x ∈ Set.Icc a c, F (x : ℂ) ≠ 0 := fun x hx => hne x ⟨hx.1, le_trans hx.2 hc.2.le⟩
    have hsub_cb : ∀ x ∈ Set.Icc c b, (x : ℂ) ∈ U := fun x hx => hsub x ⟨le_trans hc.1.le hx.1, hx.2⟩
    have hne_cb : ∀ x ∈ Set.Icc c b, F (x : ℂ) ≠ 0 := fun x hx => hne x ⟨le_trans hc.1.le hx.1, hx.2⟩
    have hre_ac : ∀ x ∈ Set.Ioo a c, (F (x : ℂ)).re ≠ 0 := by
      intro x hx h0
      have hx_ab : x ∈ Set.Ioo a b := ⟨hx.1, lt_trans hx.2 hc.2⟩
      rcases List.mem_cons.mp (hzeros x hx_ab h0) with rfl | hrest
      · exact lt_irrefl _ hx.2
      · exact lt_asymm hx.2 (hpw_cons.1 x hrest)
    have h1 := abs_integral_im_logDeriv_le_pi_of_re_ne_zero hc.1.le hU hsub_ac hdiff hne_ac hre_ac
    have h2 := ih c b hc.2.le hsub_cb hne_cb hpw_cons.2
      (fun d hd => ⟨hpw_cons.1 d hd, (hmem d (List.mem_cons_of_mem _ hd)).2⟩)
      (fun x hx h0 => by
        have hx_ab : x ∈ Set.Ioo a b := ⟨lt_trans hc.1 hx.1, hx.2⟩
        rcases List.mem_cons.mp (hzeros x hx_ab h0) with rfl | hrest
        · exact absurd hx.1 (lt_irrefl _)
        · exact hrest)
    have hg_cont : ContinuousOn (fun x : ℝ => (deriv F (x : ℂ) / F (x : ℂ)).im) (Set.Icc a b) := by
      have hc1 : ContinuousOn (fun x : ℝ => deriv F (x : ℂ)) (Set.Icc a b) :=
        (hdiff.deriv hU).continuousOn.comp Complex.continuous_ofReal.continuousOn (fun x hx => hsub x hx)
      have hc2 : ContinuousOn (fun x : ℝ => F (x : ℂ)) (Set.Icc a b) :=
        hdiff.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun x hx => hsub x hx)
      exact Complex.continuous_im.comp_continuousOn (hc1.div hc2 hne)
    have hi_ac : IntervalIntegrable (fun x : ℝ => (deriv F (x : ℂ) / F (x : ℂ)).im) volume a c := by
      refine (hg_cont.mono (fun x hx => ?_)).intervalIntegrable
      rw [Set.uIcc_of_le hc.1.le] at hx; exact ⟨hx.1, le_trans hx.2 hc.2.le⟩
    have hi_cb : IntervalIntegrable (fun x : ℝ => (deriv F (x : ℂ) / F (x : ℂ)).im) volume c b := by
      refine (hg_cont.mono (fun x hx => ?_)).intervalIntegrable
      rw [Set.uIcc_of_le hc.2.le] at hx; exact ⟨le_trans hc.1.le hx.1, hx.2⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_ac hi_cb]
    have htri := abs_add_le
      (∫ x in a..c, (deriv F (x : ℂ) / F (x : ℂ)).im)
      (∫ x in c..b, (deriv F (x : ℂ) / F (x : ℂ)).im)
    simp only [List.length_cons, Nat.cast_succ]
    linarith

set_option maxHeartbeats 400000 in

/-- Elementary telescoping bound `∑_{k < N} 1 / (k + 2)² ≤ 2/3 - 1/(N + 3/2)`. -/
private lemma sum_inv_sq_shift_le_two_thirds_aux (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 ≤
      2 / 3 - 1 / ((N : ℝ) + 3 / 2) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤
        1 / ((n : ℝ) + 3 / 2) - 1 / (((n + 1 : ℕ) : ℝ) + 3 / 2) := by
      have h1 : (0 : ℝ) < (n : ℝ) + 3 / 2 := by positivity
      have h2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 3 / 2 := by positivity
      have h3 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ 2 := by positivity
      have hcast1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      have hcast2 : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
      rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ h3 (mul_pos h1 h2)]
      nlinarith [hcast1, hcast2]
    linarith

/-- Sharpened infinite series bound `∑' k : ℕ, 1 / (k + 2)² ≤ 2 / 3`. -/
private lemma tsum_inv_sq_shift_le_two_thirds :
    (∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) ≤ 2 / 3 := by
  have hsumm : Summable (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) := by
    have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    simpa [one_div] using (summable_nat_add_iff 2).mpr h0
  refine hsumm.tsum_le_of_sum_range_le fun N => ?_
  have haux := sum_inv_sq_shift_le_two_thirds_aux N
  have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 3 / 2) := by positivity
  linarith

/-- Sharpened right-edge lower bound: `1 / 3 ≤ Re(ζ(2 + i t))` for all `t : ℝ`. -/
private lemma re_riemannZeta_two_add_it_ge_third (t : ℝ) :
    (1 / 3 : ℝ) ≤ (riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)).re := by
  set s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  have hs_re : 1 < s.re := by simp [s]
  have hs_re_eq : s.re = 2 := by simp [s]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs_re]
  have hsumm_c : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
    have h1 : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) := by
      have hnorm : (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) =
          (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) := by
        funext n
        rw [norm_div, norm_one, one_div]
        congr 1
        rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring]
        rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), hs_re_eq]
      rw [hnorm]
      exact (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num))
    exact h1.of_norm
  rw [hsumm_c.tsum_eq_zero_add]
  have h0 : (1 : ℂ) / (((0 : ℕ) : ℂ) + 1) ^ s = 1 := by simp
  rw [h0, Complex.add_re, Complex.one_re]
  have htail_norm :
      ‖∑' k : ℕ, (1 : ℂ) / (((k + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ 2 / 3 := by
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
    exact le_trans hle1 tsum_inv_sq_shift_le_two_thirds
  have hre_ge : -‖∑' k : ℕ, (1 : ℂ) / (((k + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤
      (∑' k : ℕ, (1 : ℂ) / (((k + 1 : ℕ) : ℂ) + 1) ^ s).re := by
    have := Complex.abs_re_le_norm (∑' k : ℕ, (1 : ℂ) / (((k + 1 : ℕ) : ℂ) + 1) ^ s)
    linarith [neg_abs_le (∑' k : ℕ, (1 : ℂ) / (((k + 1 : ℕ) : ℂ) + 1) ^ s).re]
  linarith

/-- **THEOREM 68H.1 (`backlund_horizontalZetaArg_bound`)**:
    EXPLICIT UNCONDITIONAL BACKLUND HORIZONTAL ARGUMENT BOUND (`C_B = (35/2) * π`):
    For every `T ≥ 5` with no zeros of `riemannZeta` on `[1/2, 2] + iT`,
      `|horizontalZetaArg T| ≤ ((35/2) * π) * log T`.
    Uses Step 68G's entire Blaschke zero count (`entire_blaschke_zero_count_and_bound`)
    applied to the entire pole-cleared symmetrization
      `f(w) = ((w + 1 - iT) · ζ̃(w + 2 + iT) + (w + 1 + iT) · ζ̃(w + 2 - iT)) / 2`. -/
theorem backlund_horizontalZetaArg_bound {T : ℝ} (hT : 5 ≤ T)
    (hhoriz_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0) :
    |horizontalZetaArg T| ≤ ((35 / 2 : ℝ) * Real.pi) * Real.log T := by
  classical
  -- Entire pole-cleared real-part detector centered at `z = 2` (`w = z - 2`)
  let f : ℂ → ℂ := fun w =>
    ((w + 1 - (T : ℂ) * I) * Step67Spine.CompleteRiemannVerification.Stone7Step53Mobile.zetaResidueExt (w + 2 + (T : ℂ) * I) +
     (w + 1 + (T : ℂ) * I) * Step67Spine.CompleteRiemannVerification.Stone7Step53Mobile.zetaResidueExt (w + 2 - (T : ℂ) * I)) / 2
  have hf_diff : Differentiable ℂ f := by
    have h1 : Differentiable ℂ (fun w : ℂ => w + 1 - (T : ℂ) * I) :=
      (differentiable_id.add (differentiable_const _)).sub (differentiable_const _)
    have h2 : Differentiable ℂ (fun w : ℂ => Step67Spine.CompleteRiemannVerification.Stone7Step53Mobile.zetaResidueExt (w + 2 + (T : ℂ) * I)) :=
      Step67Spine.CompleteRiemannVerification.Stone7Step53Mobile.differentiable_zetaResidueExt.comp
        ((differentiable_id.add (differentiable_const _)).add (differentiable_const _))
    have h3 : Differentiable ℂ (fun w : ℂ => w + 1 + (T : ℂ) * I) :=
      (differentiable_id.add (differentiable_const _)).add (differentiable_const _)
    have h4 : Differentiable ℂ (fun w : ℂ => Step67Spine.CompleteRiemannVerification.Stone7Step53Mobile.zetaResidueExt (w + 2 - (T : ℂ) * I)) :=
      Step67Spine.CompleteRiemannVerification.Stone7Step53Mobile.differentiable_zetaResidueExt.comp
        ((differentiable_id.add (differentiable_const _)).sub (differentiable_const _))
    exact ((h1.mul h2).add (h3.mul h4)).div_const 2
  have hf_eq : ∀ w : ℂ, w + 2 + (T : ℂ) * I ≠ 1 → w + 2 - (T : ℂ) * I ≠ 1 →
      f w = (((w + 1) ^ 2 + (T : ℂ) ^ 2) / 2) *
        (riemannZeta (w + 2 + (T : ℂ) * I) + riemannZeta (w + 2 - (T : ℂ) * I)) := by
    intro w hne1 hne2
    dsimp [f, Step67Spine.CompleteRiemannVerification.Stone7Step53Mobile.zetaResidueExt]
    rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
    have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
    linear_combination
      -(T : ℂ) ^ 2 * riemannZeta (w + 2 + (T : ℂ) * I) / 2 * hI2
      - (T : ℂ) ^ 2 * riemannZeta (w + 2 - (T : ℂ) * I) / 2 * hI2
  have hf_real : ∀ σ : ℝ,
      f ((σ : ℂ) - 2) =
        (((σ - 1) ^ 2 + T ^ 2 : ℝ) : ℂ) *
          ((riemannZeta ((σ : ℂ) + (T : ℂ) * I)).re : ℂ) := by
    intro σ
    have hne1 : ((σ : ℂ) - 2) + 2 + (T : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have hne2 : ((σ : ℂ) - 2) + 2 - (T : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    rw [hf_eq _ hne1 hne2]
    have harg1 : ((σ : ℂ) - 2) + 2 + (T : ℂ) * I = (σ : ℂ) + (T : ℂ) * I := by ring
    have harg2 : ((σ : ℂ) - 2) + 2 - (T : ℂ) * I = starRingEnd ℂ ((σ : ℂ) + (T : ℂ) * I) := by
      simp [sub_eq_add_neg]
    have hsne1 : (σ : ℂ) + (T : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    rw [harg1, harg2, Step67Spine.CompleteRiemannVerification.Stone7Step60Mobile.riemannZeta_conj_and_logDeriv_norm.1 _ hsne1,
      Complex.add_conj]
    push_cast
    ring
  -- Rescaled entire detector `g(z) = f((3/4) * z)` so `‖z‖ ≤ 2` maps tightly onto `‖w‖ ≤ 3/2`
  let g : ℂ → ℂ := fun z => f ((3 / 4 : ℂ) * z)
  have hg_diff : Differentiable ℂ g :=
    hf_diff.comp (differentiable_const _ |>.mul differentiable_id)
  -- Lower bound at `z = 0` (`σ = 2`): `‖g 0‖ = ‖f 0‖ ≥ T² / 3`
  set c : ℝ := T ^ 2 / 3
  have hc : 0 < c := by dsimp [c]; positivity
  have hg0 : c ≤ ‖g 0‖ := by
    have hg0_eq : g 0 = f 0 := by simp [g]
    rw [hg0_eq]
    have h0 : f 0 = (((1 + T ^ 2 : ℝ) : ℂ)) * ((riemannZeta ((2 : ℂ) + (T : ℂ) * I)).re : ℂ) := by
      have hr := hf_real 2
      have h20 : ((2 : ℝ) : ℂ) - 2 = 0 := by norm_num
      rw [h20] at hr
      convert hr using 2; norm_num
    rw [h0, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hre2 : (1 / 3 : ℝ) ≤ (riemannZeta ((2 : ℂ) + (T : ℂ) * I)).re :=
      re_riemannZeta_two_add_it_ge_third T
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 + T ^ 2),
      abs_of_pos (by linarith : (0 : ℝ) < (riemannZeta ((2 : ℂ) + (T : ℂ) * I)).re)]
    dsimp [c]
    nlinarith
  -- Upper bound on `‖z‖ ≤ 5 / 2` (`‖w‖ ≤ 15 / 8`): `‖g z‖ ≤ (4 / 3) * T² * (T + 39 / 8)²`
  set M : ℝ := (4 / 3 : ℝ) * T ^ 2 * (T + 39 / 8) ^ 2
  have hM : 0 < M := by dsimp [M]; positivity
  have hgM : ∀ z : ℂ, ‖z‖ ≤ (5 / 2 : ℝ) → ‖g z‖ ≤ M := by
    intro z hz
    set w : ℂ := (3 / 4 : ℂ) * z
    have hw : ‖w‖ ≤ 15 / 8 := by
      dsimp [w]
      rw [norm_mul]
      have h34 : ‖(3 / 4 : ℂ)‖ = (3 / 4 : ℝ) := by
        rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs]
        norm_num
      rw [h34]
      linarith
    have hw_re : |w.re| ≤ 15 / 8 := le_trans (Complex.abs_re_le_norm w) hw
    have hw_im : |w.im| ≤ 15 / 8 := le_trans (Complex.abs_im_le_norm w) hw
    have hre1 : -(1 / 2 : ℝ) ≤ (w + 2 + (T : ℂ) * I).re := by
      simp; linarith [(abs_le.mp hw_re).1]
    have hre2 : -(1 / 2 : ℝ) ≤ (w + 2 - (T : ℂ) * I).re := by
      simp; linarith [(abs_le.mp hw_re).1]
    have him1 : 2 ≤ |(w + 2 + (T : ℂ) * I).im| := by
      have : (w + 2 + (T : ℂ) * I).im = w.im + T := by simp
      rw [this, abs_of_pos (by linarith [(abs_le.mp hw_im).1])]
      linarith [(abs_le.mp hw_im).1]
    have him2 : 2 ≤ |(w + 2 - (T : ℂ) * I).im| := by
      have : (w + 2 - (T : ℂ) * I).im = w.im - T := by simp
      rw [this, abs_of_neg (by linarith [(abs_le.mp hw_im).2])]
      linarith [(abs_le.mp hw_im).2]
    have hne1 : w + 2 + (T : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith [(abs_le.mp hw_im).1]
    have hne2 : w + 2 - (T : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith [(abs_le.mp hw_im).2]
    have hTI : ‖(T : ℂ) * I‖ = T := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < T), Complex.norm_I, mul_one]
    have hnorm1 : ‖w + 2 + (T : ℂ) * I‖ + 1 ≤ T + 39 / 8 := by
      have htri : ‖w + 2 + (T : ℂ) * I‖ ≤ ‖w‖ + ‖(2 : ℂ)‖ + ‖(T : ℂ) * I‖ := by
        calc ‖w + 2 + (T : ℂ) * I‖ ≤ ‖w + 2‖ + ‖(T : ℂ) * I‖ := norm_add_le _ _
          _ ≤ ‖w‖ + ‖(2 : ℂ)‖ + ‖(T : ℂ) * I‖ := by linarith [norm_add_le w (2 : ℂ)]
      rw [Complex.norm_ofNat, hTI] at htri
      linarith
    have hnorm2 : ‖w + 2 - (T : ℂ) * I‖ + 1 ≤ T + 39 / 8 := by
      have htri : ‖w + 2 - (T : ℂ) * I‖ ≤ ‖w‖ + ‖(2 : ℂ)‖ + ‖(T : ℂ) * I‖ := by
        calc ‖w + 2 - (T : ℂ) * I‖ ≤ ‖w + 2‖ + ‖(T : ℂ) * I‖ := norm_sub_le _ _
          _ ≤ ‖w‖ + ‖(2 : ℂ)‖ + ‖(T : ℂ) * I‖ := by linarith [norm_add_le w (2 : ℂ)]
      rw [Complex.norm_ofNat, hTI] at htri
      linarith
    have hz1 : ‖riemannZeta (w + 2 + (T : ℂ) * I)‖ ≤ (T + 39 / 8) ^ 2 :=
      le_trans (Step67Spine.CompleteRiemannVerification.Stone7Step61Mobile.norm_riemannZeta_strip_poly_bound hre1 him1)
        (by nlinarith [norm_nonneg (w + 2 + (T : ℂ) * I)])
    have hz2 : ‖riemannZeta (w + 2 - (T : ℂ) * I)‖ ≤ (T + 39 / 8) ^ 2 :=
      le_trans (Step67Spine.CompleteRiemannVerification.Stone7Step61Mobile.norm_riemannZeta_strip_poly_bound hre2 him2)
        (by nlinarith [norm_nonneg (w + 2 - (T : ℂ) * I)])
    have hpoly : ‖(w + 1) ^ 2 + (T : ℂ) ^ 2‖ ≤ (4 / 3 : ℝ) * T ^ 2 := by
      have h1 : ‖w + 1‖ ≤ 23 / 8 := by
        calc ‖w + 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ = ‖w‖ + 1 := by simp
          _ ≤ 23 / 8 := by linarith
      have h2 : ‖(w + 1) ^ 2 + (T : ℂ) ^ 2‖ ≤ ‖w + 1‖ ^ 2 + T ^ 2 := by
        calc ‖(w + 1) ^ 2 + (T : ℂ) ^ 2‖ ≤ ‖(w + 1) ^ 2‖ + ‖(T : ℂ) ^ 2‖ := norm_add_le _ _
          _ = ‖w + 1‖ ^ 2 + T ^ 2 := by
              rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (by linarith : 0 < T)]
      nlinarith [norm_nonneg (w + 1)]
    change ‖f w‖ ≤ M
    rw [hf_eq w hne1 hne2, norm_mul, norm_div, Complex.norm_ofNat]
    have hsum : ‖riemannZeta (w + 2 + (T : ℂ) * I) + riemannZeta (w + 2 - (T : ℂ) * I)‖ ≤
        2 * (T + 39 / 8) ^ 2 := by
      linarith [norm_add_le (riemannZeta (w + 2 + (T : ℂ) * I)) (riemannZeta (w + 2 - (T : ℂ) * I))]
    dsimp [M]
    have hdiv : ‖(w + 1) ^ 2 + (T : ℂ) ^ 2‖ / 2 ≤ (2 / 3 : ℝ) * T ^ 2 := by linarith
    have hmul := mul_le_mul hdiv hsum (norm_nonneg _) (by positivity)
    linarith
  -- Apply Step 68G's entire Blaschke zero count to `g`
  obtain ⟨L, _, _, hL_zeros, _, _, _, _, hL_len, _⟩ :=
    Step67Spine.CompleteRiemannVerification.Stone7Step65Mobile.entire_blaschke_zero_count_and_bound hg_diff hc hM hg0 hgM
  have hreal_in_L : ∀ σ ∈ Set.Ioo (1 / 2 : ℝ) 2,
      (riemannZeta ((σ : ℂ) + (T : ℂ) * I)).re = 0 →
      σ ∈ L.map (fun z : ℂ => (3 / 4 : ℝ) * z.re + 2) := by
    intro σ hσ hre0
    set z₀ : ℂ := ((4 / 3 * (σ - 2) : ℝ) : ℂ)
    have hz₀_norm : ‖z₀‖ ≤ 2 := by
      dsimp [z₀]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hgz₀ : g z₀ = 0 := by
      have harg : (3 / 4 : ℂ) * z₀ = (σ : ℂ) - 2 := by
        dsimp [z₀]; push_cast; ring
      dsimp [g]
      rw [harg, hf_real σ, hre0]
      simp
    have hmem := hL_zeros z₀ hz₀_norm hgz₀
    refine List.mem_map.mpr ⟨z₀, hmem, ?_⟩
    dsimp [z₀]
    ring
  let S : Finset ℝ := (L.map (fun z : ℂ => (3 / 4 : ℝ) * z.re + 2)).toFinset.filter (fun x => 1 / 2 < x ∧ x < 2)
  let L_re : List ℝ := S.sort (· ≤ ·)
  have hL_re_len : L_re.length ≤ L.length := by
    calc L_re.length = S.card := Finset.length_sort _
      _ ≤ (L.map (fun z : ℂ => (3 / 4 : ℝ) * z.re + 2)).toFinset.card := Finset.card_filter_le _ _
      _ ≤ (L.map (fun z : ℂ => (3 / 4 : ℝ) * z.re + 2)).length := List.toFinset_card_le _
      _ = L.length := List.length_map _
  have hL_re_pw : L_re.Pairwise (· < ·) := by
    have hle : L_re.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    have hnd : L_re.Nodup := Finset.sort_nodup S (· ≤ ·)
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
        (fun heq => (Nat.ne_of_lt hij) ((List.Nodup.getElem_inj_iff hnd).mp heq)))
  have hL_re_mem : ∀ x ∈ L_re, (1 / 2 : ℝ) < x ∧ x < 2 := fun x hx =>
    (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hx)).2
  let F : ℂ → ℂ := fun z => riemannZeta (z + (T : ℂ) * I)
  let U : Set ℂ := {z : ℂ | z + (T : ℂ) * I ≠ 1}
  have hU_open : IsOpen U := isOpen_ne.preimage (continuous_id.add continuous_const)
  have hF_diff : DifferentiableOn ℂ F U := fun z hz =>
    ((differentiableAt_riemannZeta hz).comp z
      (differentiableAt_id.add (differentiableAt_const _))).differentiableWithinAt
  have hF_sub : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 2, (x : ℂ) ∈ U := fun x _ h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hF_deriv : ∀ x : ℝ, deriv F (x : ℂ) = deriv riemannZeta ((x : ℂ) + (T : ℂ) * I) := by
    intro x
    change deriv (fun z => riemannZeta (z + (T : ℂ) * I)) (x : ℂ) = _
    simpa using deriv_comp_add_const (f := riemannZeta) ((T : ℂ) * I) (x : ℂ)
  have hback := abs_integral_im_logDeriv_le_of_sorted_re_zeros hU_open hF_diff L_re (1 / 2) 2
    (by norm_num) hF_sub (fun x hx => hhoriz_ne x hx) hL_re_pw hL_re_mem
    (fun x hx h0 => (Finset.mem_sort (· ≤ ·)).mpr
      (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hreal_in_L x hx h0), hx⟩))
  simp_rw [hF_deriv] at hback
  -- Flip sign inside `horizontalZetaArg`: `(-a / b).im = -(a / b).im`
  have hhoriz_eq : |horizontalZetaArg T| =
      |∫ σ in (1 / 2 : ℝ)..2,
        (deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) /
          riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im| := by
    unfold horizontalZetaArg
    have hfun : (fun σ : ℝ => (-deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) /
        riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im) =
      fun σ : ℝ => -(deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) /
        riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im := by
      ext σ; rw [neg_div, Complex.neg_im]
    rw [hfun, intervalIntegral.integral_neg, abs_neg]
  -- Sharpened explicit constant (v0.165.0): `(L.length + 1) ≤ (35 / 2) * log T` for `T ≥ 5`
  have hlog54 : (2 / 9 : ℝ) ≤ Real.log (5 / 4 : ℝ) := by
    have he : Real.exp 1 ≤ (2.7182818286 : ℝ) := Real.exp_one_lt_d9.le
    have hpow : (Real.exp 1) ^ (2 : ℕ) ≤ (5 / 4 : ℝ) ^ (9 : ℕ) := by
      calc (Real.exp 1) ^ (2 : ℕ) ≤ (2.7182818286 : ℝ) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (Real.exp_pos 1).le he 2
        _ ≤ (5 / 4 : ℝ) ^ (9 : ℕ) := by norm_num
    rw [← Real.exp_natCast_mul] at hpow
    have hlog := Real.log_le_log (Real.exp_pos _) hpow
    rw [Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hlogT_ge : (8 / 5 : ℝ) ≤ Real.log T := by
    have he : Real.exp 1 ≤ (2.7182818286 : ℝ) := Real.exp_one_lt_d9.le
    have hpow : (Real.exp 1) ^ (8 : ℕ) ≤ T ^ (5 : ℕ) := by
      calc (Real.exp 1) ^ (8 : ℕ) ≤ (2.7182818286 : ℝ) ^ (8 : ℕ) :=
            pow_le_pow_left₀ (Real.exp_pos 1).le he 8
        _ ≤ (5 : ℝ) ^ (5 : ℕ) := by norm_num
        _ ≤ T ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hT 5
    rw [← Real.exp_natCast_mul] at hpow
    have hlog := Real.log_le_log (Real.exp_pos _) hpow
    rw [Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hMc_le : M / c ≤ 16 * T ^ 2 := by
    dsimp [M, c]
    have hT2_pos : 0 < T ^ 2 := by positivity
    have heq : (4 / 3 : ℝ) * T ^ 2 * (T + 39 / 8) ^ 2 / (T ^ 2 / 3) = 4 * (T + 39 / 8) ^ 2 := by
      field_simp [hT2_pos.ne']
    rw [heq]
    nlinarith
  have hlog16 : Real.log 16 ≤ 14 / 5 := by
    have he271 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (16 : ℝ) ^ (5 : ℕ) ≤ (Real.exp 1) ^ (14 : ℕ) := by
      calc (16 : ℝ) ^ (5 : ℕ) ≤ (2.71 : ℝ) ^ (14 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (14 : ℕ) := pow_le_pow_left₀ (by norm_num) he271 14
    rw [← Real.exp_natCast_mul] at hpow
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hlogMc : Real.log (M / c) ≤ (15 / 4 : ℝ) * Real.log T := by
    have h1 : Real.log (M / c) ≤ Real.log (16 * T ^ 2) :=
      Real.log_le_log (div_pos hM hc) hMc_le
    have h2 : Real.log (16 * T ^ 2) = Real.log 16 + 2 * Real.log T := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      ring
    linarith
  have hL_le : (L.length : ℝ) ≤ (135 / 8 : ℝ) * Real.log T := by
    have h1 : (L.length : ℝ) * (2 / 9 : ℝ) ≤ (L.length : ℝ) * Real.log (5 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog54 (Nat.cast_nonneg _)
    linarith
  have hLre_cast : (L_re.length : ℝ) ≤ (L.length : ℝ) := by exact_mod_cast hL_re_len
  rw [hhoriz_eq]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  calc |∫ σ in (1 / 2 : ℝ)..2,
          (deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) /
            riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im|
      ≤ ((L_re.length : ℝ) + 1) * Real.pi := hback
    _ ≤ ((35 / 2 : ℝ) * Real.log T) * Real.pi := by nlinarith
    _ = ((35 / 2 : ℝ) * Real.pi) * Real.log T := by ring

/-- **THEOREM 68H.2 (`backlund_riemannVonMangoldtS_bound`)**:
    EXPLICIT UNCONDITIONAL BACKLUND `S(T)` BOUND:
    For every `T ≥ 5` with no zeros of `riemannZeta` on `[1/2, 2] + iT`,
      `|riemannVonMangoldtS T| ≤ 1 / 2 + (35/2) * log T`. -/
theorem backlund_riemannVonMangoldtS_bound {T : ℝ} (hT : 5 ≤ T)
    (hhoriz_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0) :
    |riemannVonMangoldtS T| ≤ 1 / 2 + (35 / 2 : ℝ) * Real.log T := by
  unfold riemannVonMangoldtS
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hvert : |verticalZetaArg T| ≤ Real.pi / 2 := le_of_lt (abs_verticalZetaArg_lt_half_pi T)
  have hhoriz : |horizontalZetaArg T| ≤ ((35 / 2 : ℝ) * Real.pi) * Real.log T :=
    backlund_horizontalZetaArg_bound hT hhoriz_ne
  rw [abs_div, abs_of_pos hpi_pos, div_le_iff₀ hpi_pos]
  have htri := abs_add_le (verticalZetaArg T) (horizontalZetaArg T)
  have hmul : (1 / 2 + (35 / 2 : ℝ) * Real.log T) * Real.pi = Real.pi / 2 + ((35 / 2 : ℝ) * Real.pi) * Real.log T := by
    ring
  linarith

/-- **THEOREM 68H.3 (`riemannVonMangoldt_O_log_error_unconditional`)**:
    UNCONDITIONAL `O(log T)` RIEMANN–VON MANGOLDT ZERO-COUNTING ERROR BOUND:
    For every `T ≥ 5` with no zeros of `riemannZeta` on `[1/2, 2] + iT`,
      `|(xiUpperZeroCount T : ℝ) - rvmMain T| ≤ 1 / 2 + (35/2) * log T + 7 / (16 * π * T)`. -/
theorem riemannVonMangoldt_O_log_error_unconditional {T : ℝ} (hT : 5 ≤ T)
    (hhoriz_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0) :
    |(xiUpperZeroCount T : ℝ) - rvmMain T| ≤
      1 / 2 + (35 / 2 : ℝ) * Real.log T + 7 / (16 * Real.pi * T) := by
  have hrvm := riemannVonMangoldt_explicit_error_bound_unconditional (by linarith : 0 < T) hhoriz_ne
  have hS := backlund_riemannVonMangoldtS_bound hT hhoriz_ne
  have hsplit : (xiUpperZeroCount T : ℝ) - rvmMain T =
      ((xiUpperZeroCount T : ℝ) - (rvmMain T + riemannVonMangoldtS T)) + riemannVonMangoldtS T := by
    ring
  rw [hsplit]
  linarith [abs_add_le ((xiUpperZeroCount T : ℝ) - (rvmMain T + riemannVonMangoldtS T))
    (riemannVonMangoldtS T)]

/-- **THEOREM 68H.4 (`lambertW_predictor_actual_zero_bridge_backlund_unconditional`)**:
    SHARPENED UNCONDITIONAL EQUATION 2 (LAMBERT-`W₀`) PREDICTOR-TO-ACTUAL-ZERO BRIDGE:
    Replaces Step 68G's `O((log γ_k)² / log T₀)` error (`26514 (log γ_k + 1)² / π`) with
    Backlund's `O(log(γ_k + 1) / log T₀)` error (`(35/2) * log(γ_k + 1)` — i.e., `O(1)` as
    `γ_k → ∞` when `T₀ ≍ γ_k`), with zero auxiliary hypotheses! -/
theorem lambertW_predictor_actual_zero_bridge_backlund_unconditional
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
        ((35 / 2 : ℝ) * Real.log (kthXiZero T_hi k hk1 hk2 + 1) +
          7 / (16 * Real.pi * (kthXiZero T_hi k hk1 hk2 - 1)) +
          RiemannVonMangoldtStep68C.rvmMainDeriv (kthXiZero T_hi k hk1 hk2 + 1)) := by
  set γ : ℝ := kthXiZero T_hi k hk1 hk2
  have hT₀_gt : 2 * Real.pi < T₀ := by linarith
  have h2pi_gt6 : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hγm1_ge_2pi : 2 * Real.pi ≤ γ - 1 := by linarith
  have hγm1_ge5 : (5 : ℝ) ≤ γ - 1 := by linarith
  have hγ_ge5 : (5 : ℝ) ≤ γ := by linarith
  obtain ⟨t_minus, ⟨htm_lo, htm_hi⟩, htm_ne_all, _⟩ :=
    Step67Spine.CompleteRiemannVerification.Stone7Step65Mobile.exists_good_height_unconditional hγm1_ge5
  obtain ⟨t_plus, ⟨htp_lo, htp_hi⟩, htp_ne_all, _⟩ :=
    Step67Spine.CompleteRiemannVerification.Stone7Step65Mobile.exists_good_height_unconditional hγ_ge5
  have htm_gt_2pi : 2 * Real.pi < t_minus := lt_of_le_of_lt hγm1_ge_2pi htm_lo
  have htm_ge5 : (5 : ℝ) ≤ t_minus := by linarith
  have htp_ge5 : (5 : ℝ) ≤ t_plus := by linarith
  have htp_le_Thi : t_plus ≤ T_hi := by linarith
  have htm_le_tp : t_minus ≤ t_plus := by linarith
  have htm_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (t_minus : ℂ) * I) ≠ 0 :=
    fun σ hσ => (htm_ne_all σ ⟨by linarith [hσ.1], hσ.2⟩).1
  have htp_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (t_plus : ℂ) * I) ≠ 0 :=
    fun σ hσ => (htp_ne_all σ ⟨by linarith [hσ.1], hσ.2⟩).1
  have hk2_tp : k ≤ xiUpperZeroCount t_plus :=
    k_le_xiUpperZeroCount_of_kth_le htp_le_Thi hk1 hk2 htp_lo.le
  have hγ_eq_tp : kthZeroOrdinate (xiRectZeroList t_plus) t_plus k hk1 hk2_tp = γ :=
    kthXiZero_eq_of_le htp_le_Thi hk1 hk2_tp hk2
  have hjump := actual_kth_zeta_zero_good_line_jump (xiRectZeroList t_plus) t_plus
    (xiRectZeroList_zeros t_plus) hk1 hk2_tp (t_minus := t_minus) (t_plus := t_plus)
    (by rw [hγ_eq_tp]; linarith) (by rw [hγ_eq_tp]; exact htp_lo.le) le_rfl
  have hN_lo : (xiUpperZeroCount t_minus : ℝ) ≤ (k : ℝ) - 1 := by
    unfold xiUpperZeroCount
    rw [xiUpperZeroCount_eq_of_le htm_le_tp]
    exact hjump.2.1
  have hrvm_lo := riemannVonMangoldt_explicit_error_bound_unconditional (by linarith : 0 < t_minus) htm_ne
  have hrvm_hi_raw := riemannVonMangoldt_explicit_error_bound_unconditional (by linarith : 0 < t_plus) htp_ne
  have herr_lo : 7 / (16 * Real.pi * t_minus) ≤ 7 / (16 * Real.pi * (γ - 1)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [Real.pi_pos])
  have herr_hi : 7 / (16 * Real.pi * t_plus) ≤ 7 / (16 * Real.pi * (γ - 1)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [Real.pi_pos])
  have hrvm_lo' : |(xiUpperZeroCount t_minus : ℝ) - (rvmMain t_minus + riemannVonMangoldtS t_minus)| ≤
      7 / (16 * Real.pi * (γ - 1)) := le_trans hrvm_lo herr_lo
  have hrvm_hi' : |(xiUpperZeroCount t_plus : ℝ) - (rvmMain t_plus + riemannVonMangoldtS t_plus)| ≤
      7 / (16 * Real.pi * (γ - 1)) := le_trans hrvm_hi_raw herr_hi
  have hS_lo : |riemannVonMangoldtS t_minus| ≤ 1 / 2 + (35 / 2 : ℝ) * Real.log (γ + 1) := by
    have h1 := backlund_riemannVonMangoldtS_bound htm_ge5 htm_ne
    have hlog : Real.log t_minus ≤ Real.log (γ + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  have hS_hi : |riemannVonMangoldtS t_plus| ≤ 1 / 2 + (35 / 2 : ℝ) * Real.log (γ + 1) := by
    have h1 := backlund_riemannVonMangoldtS_bound htp_ge5 htp_ne
    have hlog : Real.log t_plus ≤ Real.log (γ + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  have hbridge := RiemannVonMangoldtStep68C.lambertW_predictor_actual_zero_bridge
    (T₀ := T₀) (k := (k : ℝ)) (γ := γ) (γ_hat := γ_hat)
    (t_minus := t_minus) (t_plus := t_plus) (Δ := 1)
    (N_minus := (xiUpperZeroCount t_minus : ℝ)) (N_plus := (xiUpperZeroCount t_plus : ℝ))
    (S_minus := riemannVonMangoldtS t_minus) (S_plus := riemannVonMangoldtS t_plus)
    (B := 1 / 2 + (35 / 2 : ℝ) * Real.log (γ + 1)) (ε := 7 / (16 * Real.pi * (γ - 1)))
    hT₀_gt hγ_ge hγ_hat_ge hpred htm_gt_2pi (by linarith) htp_lo.le zero_lt_one
    (by linarith) (by linarith) hN_lo hjump.2.2 hrvm_lo' hrvm_hi' hS_lo hS_hi
  refine ⟨by rw [← hγ_eq_tp]; exact hjump.1, ?_⟩
  convert hbridge using 2
  ring

/-- **THEOREM 68H.5 (`todaysFormula_actual_zero_bridge_backlund_unconditional`)**:
    SHARPENED UNCONDITIONAL EQUATION 1 ("TODAY'S FORMULA") PREDICTOR-TO-ACTUAL-ZERO BRIDGE:
    Upgrades Step 68G's `O((log γ_k)² / log T₀)` bound to Backlund's `O(log(γ_k + 1) / log T₀)`
    bound (`(35/2) * log(γ_k + 1)` — i.e., `O(1)` when `T₀ ≍ γ_k`), with zero auxiliary hypotheses! -/
theorem todaysFormula_actual_zero_bridge_backlund_unconditional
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
        ((35 / 2 : ℝ) * Real.log (kthXiZero T_hi k hk1 hk2 + 1) +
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
  obtain ⟨t_minus, ⟨htm_lo, htm_hi⟩, htm_ne_all, _⟩ :=
    Step67Spine.CompleteRiemannVerification.Stone7Step65Mobile.exists_good_height_unconditional hγm1_ge5
  obtain ⟨t_plus, ⟨htp_lo, htp_hi⟩, htp_ne_all, _⟩ :=
    Step67Spine.CompleteRiemannVerification.Stone7Step65Mobile.exists_good_height_unconditional hγ_ge5
  have htm_gt_2pi : 2 * Real.pi < t_minus := lt_of_le_of_lt hγm1_ge_2pi htm_lo
  have htm_ge5 : (5 : ℝ) ≤ t_minus := by linarith
  have htp_ge5 : (5 : ℝ) ≤ t_plus := by linarith
  have htp_le_Thi : t_plus ≤ T_hi := by linarith
  have htm_le_tp : t_minus ≤ t_plus := by linarith
  have htm_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (t_minus : ℂ) * I) ≠ 0 :=
    fun σ hσ => (htm_ne_all σ ⟨by linarith [hσ.1], hσ.2⟩).1
  have htp_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (t_plus : ℂ) * I) ≠ 0 :=
    fun σ hσ => (htp_ne_all σ ⟨by linarith [hσ.1], hσ.2⟩).1
  have hk2_tp : k ≤ xiUpperZeroCount t_plus :=
    k_le_xiUpperZeroCount_of_kth_le htp_le_Thi hk1 hk2 htp_lo.le
  have hγ_eq_tp : kthZeroOrdinate (xiRectZeroList t_plus) t_plus k hk1 hk2_tp = γ :=
    kthXiZero_eq_of_le htp_le_Thi hk1 hk2_tp hk2
  have hjump := actual_kth_zeta_zero_good_line_jump (xiRectZeroList t_plus) t_plus
    (xiRectZeroList_zeros t_plus) hk1 hk2_tp (t_minus := t_minus) (t_plus := t_plus)
    (by rw [hγ_eq_tp]; linarith) (by rw [hγ_eq_tp]; exact htp_lo.le) le_rfl
  have hN_lo : (xiUpperZeroCount t_minus : ℝ) ≤ (k : ℝ) - 1 := by
    unfold xiUpperZeroCount
    rw [xiUpperZeroCount_eq_of_le htm_le_tp]
    exact hjump.2.1
  have hrvm_lo := riemannVonMangoldt_explicit_error_bound_unconditional (by linarith : 0 < t_minus) htm_ne
  have hrvm_hi_raw := riemannVonMangoldt_explicit_error_bound_unconditional (by linarith : 0 < t_plus) htp_ne
  have herr_lo : 7 / (16 * Real.pi * t_minus) ≤ 7 / (16 * Real.pi * (γ - 1)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [Real.pi_pos])
  have herr_hi : 7 / (16 * Real.pi * t_plus) ≤ 7 / (16 * Real.pi * (γ - 1)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [Real.pi_pos])
  have hrvm_lo' : |(xiUpperZeroCount t_minus : ℝ) - (rvmMain t_minus + riemannVonMangoldtS t_minus)| ≤
      7 / (16 * Real.pi * (γ - 1)) := le_trans hrvm_lo herr_lo
  have hrvm_hi' : |(xiUpperZeroCount t_plus : ℝ) - (rvmMain t_plus + riemannVonMangoldtS t_plus)| ≤
      7 / (16 * Real.pi * (γ - 1)) := le_trans hrvm_hi_raw herr_hi
  have hS_lo : |riemannVonMangoldtS t_minus| ≤ 1 / 2 + (35 / 2 : ℝ) * Real.log (γ + 1) := by
    have h1 := backlund_riemannVonMangoldtS_bound htm_ge5 htm_ne
    have hlog : Real.log t_minus ≤ Real.log (γ + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  have hS_hi : |riemannVonMangoldtS t_plus| ≤ 1 / 2 + (35 / 2 : ℝ) * Real.log (γ + 1) := by
    have h1 := backlund_riemannVonMangoldtS_bound htp_ge5 htp_ne
    have hlog : Real.log t_plus ≤ Real.log (γ + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  have hbridge := RiemannVonMangoldtStep68C.todaysFormula_actual_zero_bridge
    (T₀ := T₀) (X := X) (soul := soul) (γ := γ) (t_k := t_k)
    (t_minus := t_minus) (t_plus := t_plus) (Δ := 1) (k := k)
    (N_minus := (xiUpperZeroCount t_minus : ℝ)) (N_plus := (xiUpperZeroCount t_plus : ℝ))
    (S_minus := riemannVonMangoldtS t_minus) (S_plus := riemannVonMangoldtS t_plus)
    (B := 1 / 2 + (35 / 2 : ℝ) * Real.log (γ + 1)) (ε := 7 / (16 * Real.pi * (γ - 1)))
    hT₀_gt hγ_ge ht_ge heq1 htm_gt_2pi (by linarith) htp_lo.le zero_lt_one
    (by linarith) (by linarith) hN_lo hjump.2.2 hrvm_lo' hrvm_hi' hS_lo hS_hi
  refine ⟨by rw [← hγ_eq_tp]; exact hjump.1, ?_⟩
  convert hbridge using 2
  ring

/-- **THEOREM 68H.6 (`step68H_backlund_O1_master`)**:
    Grand parameter-free Step 68H master theorem bundling:
    (1) Explicit Backlund horizontal argument bound `|horizontalZetaArg T| ≤ (35/2)π log T` (`T ≥ 5`),
    (2) Explicit Backlund `S(T)` bound `|riemannVonMangoldtS T| ≤ 1/2 + (35/2) log T` (`T ≥ 5`),
    (3) Unconditional `O(log T)` Riemann–von Mangoldt counting bound `|N(T) - N_main(T)| ≤ 1/2 + (35/2) log T + 7/(16πT)`,
    (4) Sharpened Equation 2 (Lambert-`W₀`) predictor-to-actual-zero bridge (`(35/2) log(γ_k + 1)`),
    (5) Sharpened Equation 1 ("Today's Formula") predictor-to-actual-zero bridge (`(35/2) log(γ_k + 1)`). -/
theorem step68H_backlund_O1_master :
    (∀ {T : ℝ}, 5 ≤ T →
      (∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0) →
      |horizontalZetaArg T| ≤ ((35 / 2 : ℝ) * Real.pi) * Real.log T) ∧
    (∀ {T : ℝ}, 5 ≤ T →
      (∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0) →
      |riemannVonMangoldtS T| ≤ 1 / 2 + (35 / 2 : ℝ) * Real.log T) ∧
    (∀ {T : ℝ}, 5 ≤ T →
      (∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0) →
      |(xiUpperZeroCount T : ℝ) - rvmMain T| ≤
        1 / 2 + (35 / 2 : ℝ) * Real.log T + 7 / (16 * Real.pi * T)) ∧
    (∀ {T₀ T_hi γ_hat : ℝ} {k : ℕ}, 2 * Real.pi + 1 ≤ T₀ →
      ∀ (hk1 : 1 ≤ k) (hk2 : k ≤ xiUpperZeroCount T_hi),
      T₀ ≤ kthXiZero T_hi k hk1 hk2 →
      T₀ ≤ γ_hat →
      kthXiZero T_hi k hk1 hk2 + 1 ≤ T_hi →
      RiemannVonMangoldtStep68C.asymptoticZeroEq (11 / 8) (k : ℝ) γ_hat →
      |kthXiZero T_hi k hk1 hk2 - γ_hat| ≤
        (2 * Real.pi / Real.log (T₀ / (2 * Real.pi))) *
          ((35 / 2 : ℝ) * Real.log (kthXiZero T_hi k hk1 hk2 + 1) +
            7 / (16 * Real.pi * (kthXiZero T_hi k hk1 hk2 - 1)) +
            RiemannVonMangoldtStep68C.rvmMainDeriv (kthXiZero T_hi k hk1 hk2 + 1))) ∧
    (∀ {T₀ T_hi X soul t_k : ℝ} {k : ℕ}, 2 * Real.pi + 1 ≤ T₀ →
      ∀ (hk1 : 1 ≤ k) (hk2 : k ≤ xiUpperZeroCount T_hi),
      T₀ ≤ kthXiZero T_hi k hk1 hk2 →
      T₀ ≤ t_k →
      kthXiZero T_hi k hk1 hk2 + 1 ≤ T_hi →
      RiemannVonMangoldtStep68C.todaysFormulaEq X soul k t_k →
      |kthXiZero T_hi k hk1 hk2 - t_k| ≤
        (2 * Real.pi / Real.log (T₀ / (2 * Real.pi))) *
          ((35 / 2 : ℝ) * Real.log (kthXiZero T_hi k hk1 hk2 + 1) +
            7 / (16 * Real.pi * (kthXiZero T_hi k hk1 hk2 - 1)) +
            |RiemannVonMangoldtStep68C.slowLightFactor t_k *
                RiemannVonMangoldtStep68C.primePullSum X t_k + soul| +
            RiemannVonMangoldtStep68C.rvmMainDeriv (kthXiZero T_hi k hk1 hk2 + 1))) :=
  ⟨fun hT hne => backlund_horizontalZetaArg_bound hT hne,
   fun hT hne => backlund_riemannVonMangoldtS_bound hT hne,
   fun hT hne => riemannVonMangoldt_O_log_error_unconditional hT hne,
   fun hT₀ hk1 hk2 hγ hgh hroom hpred =>
     (lambertW_predictor_actual_zero_bridge_backlund_unconditional hT₀ hk1 hk2 hγ hgh hroom hpred).2,
   fun hT₀ hk1 hk2 hγ ht hroom heq1 =>
     (todaysFormula_actual_zero_bridge_backlund_unconditional hT₀ hk1 hk2 hγ ht hroom heq1).2⟩

end CompleteRiemannVerification.RiemannVonMangoldtStep68H

-- ============================================================================
-- STEP 68H KERNEL AXIOM VERIFICATION (6 NEW TARGETS — 16 TOTAL WITH STEP 68G)
-- ============================================================================
#print axioms CompleteRiemannVerification.RiemannVonMangoldtStep68H.backlund_horizontalZetaArg_bound
#print axioms CompleteRiemannVerification.RiemannVonMangoldtStep68H.backlund_riemannVonMangoldtS_bound
#print axioms CompleteRiemannVerification.RiemannVonMangoldtStep68H.riemannVonMangoldt_O_log_error_unconditional
#print axioms CompleteRiemannVerification.RiemannVonMangoldtStep68H.lambertW_predictor_actual_zero_bridge_backlund_unconditional
#print axioms CompleteRiemannVerification.RiemannVonMangoldtStep68H.todaysFormula_actual_zero_bridge_backlund_unconditional
#print axioms CompleteRiemannVerification.RiemannVonMangoldtStep68H.step68H_backlund_O1_master
