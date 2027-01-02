import RiemannVonMangoldtStep68G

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

/-- Elementary square-root partial sum bound: `∑ n ∈ Ico 1 N, √n ≤ (2 / 3) * N * √N`. -/
private lemma sum_sqrt_Ico_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ico 1 N, Real.sqrt (n : ℝ) ≤ (2 / 3 : ℝ) * (N : ℝ) * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp; norm_num
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hih := ih hk1
      rw [Finset.sum_Ico_succ_top hk1]
      have hstep : (2 / 3 : ℝ) * (k : ℝ) * Real.sqrt (k : ℝ) + Real.sqrt (k : ℝ) ≤
          (2 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hsq_k : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_nn
        have hsq_k1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg _)
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        have hLHS_nn : 0 ≤ (2 / 3 : ℝ) * (k : ℝ) * Real.sqrt (k : ℝ) + Real.sqrt (k : ℝ) := by
          positivity
        have hRHS_nn : 0 ≤ (2 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
          positivity
        have hsq_le :
            ((2 / 3 : ℝ) * (k : ℝ) * Real.sqrt (k : ℝ) + Real.sqrt (k : ℝ)) ^ 2 ≤
            ((2 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 := by
          have hL : ((2 / 3 : ℝ) * (k : ℝ) * Real.sqrt (k : ℝ) + Real.sqrt (k : ℝ)) ^ 2 =
              ((2 / 3 : ℝ) * (k : ℝ) + 1) ^ 2 * Real.sqrt (k : ℝ) ^ 2 := by ring
          have hR : ((2 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 =
              ((2 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ)) ^ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 := by ring
          rw [hL, hR, hsq_k, hsq_k1, hcast]
          have hdiff : ((2 / 3 : ℝ) * ((k : ℝ) + 1)) ^ 2 * ((k : ℝ) + 1) -
              ((2 / 3 : ℝ) * (k : ℝ) + 1) ^ 2 * (k : ℝ) = (1 / 3 : ℝ) * (k : ℝ) + 4 / 9 := by ring
          linarith only [hdiff, hk_nn]
        nlinarith only [hsq_le, hLHS_nn, hRHS_nn]
      linarith only [hih, hstep]

private lemma rpow_half_eq_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 2 : ℝ) = Real.sqrt x := by
  have h1 : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [Real.rpow_def_of_pos hx, ← Real.exp_natCast_mul]
    have heq : ((2 : ℕ) : ℝ) * (Real.log x * (1 / 2 : ℝ)) = Real.log x := by push_cast; ring
    rw [heq, Real.exp_log hx]
  have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hp1 : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
  have hp2 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  nlinarith only [h1, h2, hp1, hp2]

private lemma rpow_neg_half_eq_inv_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
  rw [← rpow_half_eq_sqrt hx, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx,
    mul_neg, Real.exp_neg]

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [← rpow_half_eq_sqrt hx, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx]
  have heq : Real.log x * (3 / 2 : ℝ) = Real.log x + Real.log x * (1 / 2 : ℝ) := by ring
  rw [heq, Real.exp_add, Real.exp_log hx]

/-- Sharpened `O(T^{3/2})` Euler-Maclaurin strip bound (`Re s ≥ -1/2`, `T/2 ≤ |Im s|`,
    `‖s‖ ≤ T + 4`, `5 ≤ T`) using `N = ⌊T / 2⌋`:
    `‖ζ(s)‖ ≤ (161 / 100) * T * √T`. -/
private lemma norm_riemannZeta_strip_sqrt_bound {T : ℝ} {s : ℂ}
    (hT : 5 ≤ T) (hre : -(1 / 2 : ℝ) ≤ s.re) (him : T / 2 ≤ |s.im|) (hnorm : ‖s‖ ≤ T + 4) :
    ‖riemannZeta s‖ ≤ (161 / 100 : ℝ) * (T * Real.sqrt T) := by
  have hT_pos : (0 : ℝ) < T := by linarith
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hs_ne1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    rw [this, abs_zero] at him
    linarith
  have hs_mem : s ∈ Step67Spine.CompleteRiemannVerification.Stone7Step52Mobile.emDomain := ⟨by linarith, hs_ne1⟩
  set N : ℕ := Nat.floor (T / 2)
  have hN_ge2 : 2 ≤ N := (Nat.le_floor_iff (by positivity)).mpr (by push_cast; linarith)
  have hN_ge1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
  have hN_le : (N : ℝ) ≤ T / 2 := Nat.floor_le (by positivity)
  have hN_gt : T / 2 - 1 < (N : ℝ) := by
    by_contra h
    push Not at h
    have h1 : ((N + 1 : ℕ) : ℝ) ≤ T / 2 := by push_cast; linarith
    have h2 := (Nat.le_floor_iff (by positivity)).mpr h1
    omega
  have hN_ge_lo : (3 / 10 : ℝ) * T ≤ (N : ℝ) := by linarith
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqrtN_le : Real.sqrt (N : ℝ) ≤ (71 / 100 : ℝ) * Real.sqrt T := by
    have hsq : Real.sqrt (N : ℝ) ^ 2 ≤ ((71 / 100 : ℝ) * Real.sqrt T) ^ 2 := by
      rw [Real.sq_sqrt hN_pos.le, mul_pow, Real.sq_sqrt hT_pos.le]
      linarith only [hN_le, hT_pos]
    nlinarith only [hsq, hsqrtN_pos, hsqrtT_pos]
  have hsqrtT_le : Real.sqrt T ≤ (183 / 100 : ℝ) * Real.sqrt (N : ℝ) := by
    have hsq : Real.sqrt T ^ 2 ≤ ((183 / 100 : ℝ) * Real.sqrt (N : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hT_pos.le, mul_pow, Real.sq_sqrt hN_pos.le]
      linarith only [hN_ge_lo, hT_pos]
    nlinarith only [hsq, hsqrtN_pos, hsqrtT_pos]
  have hinv_sqrtN : (Real.sqrt (N : ℝ))⁻¹ ≤ (183 / 100 : ℝ) / Real.sqrt T := by
    rw [inv_eq_one_div, div_le_div_iff₀ hsqrtN_pos hsqrtT_pos]
    linarith only [hsqrtT_le]
  have ht1 : ‖∑ n ∈ Finset.Ico 1 N, ((n : ℝ) : ℂ) ^ (-s)‖ ≤
      (2 / 3 : ℝ) * (N : ℝ) * Real.sqrt (N : ℝ) := by
    calc ‖∑ n ∈ Finset.Ico 1 N, ((n : ℝ) : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Ico 1 N, ‖((n : ℝ) : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ico 1 N, Real.sqrt (n : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re,
            ← rpow_half_eq_sqrt hn_pos]
          exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      _ ≤ (2 / 3 : ℝ) * (N : ℝ) * Real.sqrt (N : ℝ) := sum_sqrt_Ico_le N hN_ge1
  have ht2 : ‖(1 / 2 : ℂ) * ((N : ℝ) : ℂ) ^ (-s)‖ ≤ (1 / 2 : ℝ) * Real.sqrt (N : ℝ) := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, Complex.neg_re]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf, ← rpow_half_eq_sqrt hN_pos]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN_ge1_r (by linarith)) (by norm_num)
  have hs_sub1_ge : T / 2 ≤ ‖s - 1‖ := by
    have h1 : |(s - 1).im| ≤ ‖s - 1‖ := Complex.abs_im_le_norm (s - 1)
    have h2 : (s - 1).im = s.im := by simp
    rw [h2] at h1
    linarith
  have ht3 : ‖((N : ℝ) : ℂ) ^ (1 - s) / (s - 1)‖ ≤ Real.sqrt (N : ℝ) := by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
    have hre1 : (1 - s).re = 1 - s.re := by simp
    rw [hre1]
    have hnum : (N : ℝ) ^ (1 - s.re) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by
      rw [← rpow_three_halves_eq_mul_sqrt hN_pos]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1_r (by linarith)
    have hdiv : (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ ≤ ((N : ℝ) * Real.sqrt (N : ℝ)) / (T / 2) :=
      div_le_div₀ (by positivity) hnum (by positivity) hs_sub1_ge
    have hle_sqrt : ((N : ℝ) * Real.sqrt (N : ℝ)) / (T / 2) ≤ Real.sqrt (N : ℝ) := by
      rw [div_le_iff₀ (by positivity), mul_comm (Real.sqrt (N : ℝ))]
      exact mul_le_mul_of_nonneg_right hN_le hsqrtN_pos.le
    exact le_trans hdiv hle_sqrt
  have ht4 : ‖(s / 12) * ((N : ℝ) : ℂ) ^ (-s - 1)‖ ≤ (‖s‖ / 12) * (Real.sqrt (N : ℝ))⁻¹ := by
    rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
    have hre2 : (-s - 1).re = -s.re - 1 := by simp
    rw [hre2, ← rpow_neg_half_eq_inv_sqrt hN_pos]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN_ge1_r (by linarith)) (by positivity)
  have hem_norm : ‖Step67Spine.CompleteRiemannVerification.Stone7Step51Mobile.emApprox N s‖ ≤
      (2 / 3 : ℝ) * (N : ℝ) * Real.sqrt (N : ℝ) +
      (1 / 2 : ℝ) * Real.sqrt (N : ℝ) +
      Real.sqrt (N : ℝ) +
      (‖s‖ / 12) * (Real.sqrt (N : ℝ))⁻¹ := by
    unfold Step67Spine.CompleteRiemannVerification.Stone7Step51Mobile.emApprox
    have hadd1 := norm_add_le
      ((∑ n ∈ Finset.Ico 1 N, ((n : ℝ) : ℂ) ^ (-s)) +
        (1 / 2 : ℂ) * ((N : ℝ) : ℂ) ^ (-s) +
        ((N : ℝ) : ℂ) ^ (1 - s) / (s - 1))
      ((s / 12) * ((N : ℝ) : ℂ) ^ (-s - 1))
    have hadd2 := norm_add_le
      ((∑ n ∈ Finset.Ico 1 N, ((n : ℝ) : ℂ) ^ (-s)) +
        (1 / 2 : ℂ) * ((N : ℝ) : ℂ) ^ (-s))
      (((N : ℝ) : ℂ) ^ (1 - s) / (s - 1))
    have hadd3 := norm_add_le
      (∑ n ∈ Finset.Ico 1 N, ((n : ℝ) : ℂ) ^ (-s))
      ((1 / 2 : ℂ) * ((N : ℝ) : ℂ) ^ (-s))
    linarith only [hadd1, hadd2, hadd3, ht1, ht2, ht3, ht4]
  have hrem_le : ‖riemannZeta s - Step67Spine.CompleteRiemannVerification.Stone7Step51Mobile.emApprox N s‖ ≤
      (‖s‖ * (‖s‖ + 1) / 6) * (Real.sqrt (N : ℝ))⁻¹ := by
    have hrem := Step67Spine.CompleteRiemannVerification.Stone7Step52Mobile.riemannZeta_eulerMaclaurin_bound_of_emDomain hs_mem hN_ge1
    have hden_ge : (6 : ℝ) ≤ 12 * (s.re + 1) := by linarith
    have hs1 : ‖s + 1‖ ≤ ‖s‖ + 1 := by simpa using norm_add_le s 1
    have hnum_nn : 0 ≤ ‖s‖ * ‖s + 1‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hstep1 : ‖s‖ * ‖s + 1‖ / (12 * (s.re + 1)) ≤ ‖s‖ * (‖s‖ + 1) / 6 :=
      le_trans (div_le_div_of_nonneg_left hnum_nn (by norm_num) hden_ge)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 (norm_nonneg _)) (by norm_num))
    have hpow_le : (N : ℝ) ^ (-s.re - 1) ≤ (Real.sqrt (N : ℝ))⁻¹ := by
      rw [← rpow_neg_half_eq_inv_sqrt hN_pos]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1_r (by linarith)
    exact le_trans hrem (mul_le_mul hstep1 hpow_le (Real.rpow_pos_of_pos hN_pos _).le (by positivity))
  have htri : ‖riemannZeta s‖ ≤
      ‖riemannZeta s - Step67Spine.CompleteRiemannVerification.Stone7Step51Mobile.emApprox N s‖ + ‖Step67Spine.CompleteRiemannVerification.Stone7Step51Mobile.emApprox N s‖ := by
    simpa [sub_add_cancel] using
      norm_add_le (riemannZeta s - Step67Spine.CompleteRiemannVerification.Stone7Step51Mobile.emApprox N s) (Step67Spine.CompleteRiemannVerification.Stone7Step51Mobile.emApprox N s)
  have h_sqrtT_le : Real.sqrt T ≤ (1 / 5 : ℝ) * (T * Real.sqrt T) := by
    have h1 : (1 : ℝ) ≤ (1 / 5 : ℝ) * T := by linarith only [hT]
    have h2 := mul_le_mul_of_nonneg_right h1 hsqrtT_pos.le
    have heq : (1 / 5 : ℝ) * T * Real.sqrt T = (1 / 5 : ℝ) * (T * Real.sqrt T) := by ring
    linarith only [h2, heq]
  have h_T_div_sqrtT : T / Real.sqrt T = Real.sqrt T := by
    rw [div_eq_iff hsqrtT_pos.ne', ← sq, Real.sq_sqrt hT_pos.le]
  have h_T2_div_sqrtT : T ^ 2 / Real.sqrt T = T * Real.sqrt T := by
    rw [div_eq_iff hsqrtT_pos.ne']
    have hsq := Real.sq_sqrt hT_pos.le
    calc T ^ 2 = T * T := by ring
      _ = T * Real.sqrt T ^ 2 := by rw [hsq]
      _ = T * Real.sqrt T * Real.sqrt T := by ring
  have hb1 : (2 / 3 : ℝ) * (N : ℝ) * Real.sqrt (N : ℝ) ≤ (71 / 300 : ℝ) * (T * Real.sqrt T) := by
    have hmul := mul_le_mul hN_le hsqrtN_le hsqrtN_pos.le (by positivity)
    have heq : (T / 2) * ((71 / 100 : ℝ) * Real.sqrt T) = (71 / 200 : ℝ) * (T * Real.sqrt T) := by ring
    rw [heq] at hmul
    have hmul2 : (2 / 3 : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ)) ≤
        (2 / 3 : ℝ) * ((71 / 200 : ℝ) * (T * Real.sqrt T)) :=
      mul_le_mul_of_nonneg_left hmul (by norm_num)
    have heq1 : (2 / 3 : ℝ) * (N : ℝ) * Real.sqrt (N : ℝ) =
        (2 / 3 : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ)) := by ring
    linarith only [hmul2, heq1]
  have hb23 : (1 / 2 : ℝ) * Real.sqrt (N : ℝ) + Real.sqrt (N : ℝ) ≤
      (213 / 1000 : ℝ) * (T * Real.sqrt T) := by
    linarith only [hsqrtN_le, h_sqrtT_le]
  have hs_le_T : ‖s‖ ≤ (9 / 5 : ℝ) * T := by linarith only [hnorm, hT]
  have hs1_le_T : ‖s‖ + 1 ≤ 2 * T := by linarith only [hnorm, hT]
  have hb4 : (‖s‖ / 12) * (Real.sqrt (N : ℝ))⁻¹ ≤ (549 / 10000 : ℝ) * (T * Real.sqrt T) := by
    have h1 : ‖s‖ / 12 ≤ (3 / 20 : ℝ) * T := by linarith only [hs_le_T]
    have h2 := mul_le_mul h1 hinv_sqrtN (inv_nonneg.mpr hsqrtN_pos.le) (by positivity)
    have h3 : (3 / 20 : ℝ) * T * ((183 / 100 : ℝ) / Real.sqrt T) =
        (549 / 2000 : ℝ) * (T / Real.sqrt T) := by ring
    rw [h3, h_T_div_sqrtT] at h2
    linarith only [h2, h_sqrtT_le]
  have hb5 : (‖s‖ * (‖s‖ + 1) / 6) * (Real.sqrt (N : ℝ))⁻¹ ≤
      (549 / 500 : ℝ) * (T * Real.sqrt T) := by
    have hprod : ‖s‖ * (‖s‖ + 1) ≤ (18 / 5 : ℝ) * T ^ 2 := by
      have h := mul_le_mul hs_le_T hs1_le_T (by positivity) (by positivity)
      have heq : (9 / 5 : ℝ) * T * (2 * T) = (18 / 5 : ℝ) * T ^ 2 := by ring
      rw [heq] at h
      exact h
    have h1 : ‖s‖ * (‖s‖ + 1) / 6 ≤ (3 / 5 : ℝ) * T ^ 2 := by linarith only [hprod]
    have h2 := mul_le_mul h1 hinv_sqrtN (inv_nonneg.mpr hsqrtN_pos.le) (by positivity)
    have h3 : (3 / 5 : ℝ) * T ^ 2 * ((183 / 100 : ℝ) / Real.sqrt T) =
        (549 / 500 : ℝ) * (T ^ 2 / Real.sqrt T) := by ring
    rw [h3, h_T2_div_sqrtT] at h2
    exact h2
  have hT_sqrtT_nn : 0 ≤ T * Real.sqrt T := by positivity
  linarith only [htri, hem_norm, hrem_le, hb1, hb23, hb4, hb5, hT_sqrtT_nn]

/-- Sub-disk Blaschke product bound: for zeros `ρ ∈ L` with `‖ρ‖ ≤ 2`, filtering to the
    inner disk `‖ρ‖ ≤ 3/2` boosts the Blaschke ratio from `5/4` to `(5/2)/(3/2) = 5/3`. -/
private lemma list_prod_norm_mul_pow_five_thirds (L : List ℂ) (hL : ∀ ρ ∈ L, ‖ρ‖ ≤ (2 : ℝ)) :
    ‖(L.map (fun ρ : ℂ => (0 : ℂ) - ρ)).prod‖ *
        (5 / 3 : ℝ) ^ (L.filter (fun ρ => decide (‖ρ‖ ≤ (3 / 2 : ℝ)))).length ≤
      (5 / 2 : ℝ) ^ L.length := by
  induction L with
  | nil => simp
  | cons a l ih =>
    have ha : ‖a‖ ≤ (2 : ℝ) := hL a (List.mem_cons_self ..)
    have hl : ∀ ρ ∈ l, ‖ρ‖ ≤ (2 : ℝ) := fun ρ hρ => hL ρ (List.mem_cons_of_mem a hρ)
    have ih' := ih hl
    have ha_neg : ‖(0 : ℂ) - a‖ = ‖a‖ := by simp
    rw [List.map_cons, List.prod_cons, norm_mul, ha_neg, List.length_cons, List.filter_cons]
    by_cases h32 : ‖a‖ ≤ (3 / 2 : ℝ)
    · rw [decide_eq_true h32]
      simp only [↓reduceIte, List.length_cons, pow_succ]
      have hmul : ‖a‖ * (5 / 3 : ℝ) ≤ (5 / 2 : ℝ) := by linarith
      calc ‖a‖ * ‖(l.map (fun ρ : ℂ => (0 : ℂ) - ρ)).prod‖ *
            ((5 / 3 : ℝ) ^ (l.filter (fun ρ => decide (‖ρ‖ ≤ (3 / 2 : ℝ)))).length * (5 / 3 : ℝ))
          = (‖a‖ * (5 / 3 : ℝ)) * (‖(l.map (fun ρ : ℂ => (0 : ℂ) - ρ)).prod‖ *
              (5 / 3 : ℝ) ^ (l.filter (fun ρ => decide (‖ρ‖ ≤ (3 / 2 : ℝ)))).length) := by ring
        _ ≤ (5 / 2 : ℝ) * (5 / 2 : ℝ) ^ l.length :=
            mul_le_mul hmul ih' (by positivity) (by norm_num)
        _ = (5 / 2 : ℝ) ^ l.length * (5 / 2 : ℝ) := by ring
    · rw [decide_eq_false h32]
      simp only [Bool.false_eq_true, ↓reduceIte, pow_succ]
      have ha52 : ‖a‖ ≤ (5 / 2 : ℝ) := by linarith
      calc ‖a‖ * ‖(l.map (fun ρ : ℂ => (0 : ℂ) - ρ)).prod‖ *
            (5 / 3 : ℝ) ^ (l.filter (fun ρ => decide (‖ρ‖ ≤ (3 / 2 : ℝ)))).length
          = ‖a‖ * (‖(l.map (fun ρ : ℂ => (0 : ℂ) - ρ)).prod‖ *
              (5 / 3 : ℝ) ^ (l.filter (fun ρ => decide (‖ρ‖ ≤ (3 / 2 : ℝ)))).length) := by ring
        _ ≤ (5 / 2 : ℝ) * (5 / 2 : ℝ) ^ l.length :=
            mul_le_mul ha52 ih' (by positivity) (by norm_num)
        _ = (5 / 2 : ℝ) ^ l.length * (5 / 2 : ℝ) := by ring

/-- Evaluation of the Blaschke denominator product at `z = 0`. -/
private lemma list_prod_blaschke_den_zero (L : List ℂ) :
    ‖(L.map (fun ρ : ℂ => ((25 / 4 : ℂ) - starRingEnd ℂ ρ * 0) / (5 / 2 : ℂ))).prod‖ =
      (5 / 2 : ℝ) ^ L.length := by
  have hconst : ‖((25 / 4 : ℂ) / (5 / 2 : ℂ))‖ = (5 / 2 : ℝ) := by
    rw [show (25 / 4 : ℂ) / (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) by push_cast; norm_num,
      Complex.norm_real, Real.norm_eq_abs]
    norm_num
  simp only [mul_zero, sub_zero]
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, norm_mul, pow_succ']
    rw [ih, hconst]


/-- Exact Euler-reflection norm bound on the critical line:
    `‖Γ(1/2 + i t)‖² ≤ 2π exp(-π |t|)` for all `t : ℝ`. -/
private lemma norm_Gamma_half_add_I_mul (t : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      2 * Real.pi * Real.exp (-Real.pi * |t|) := by
  set z : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have h1sub : (1 : ℂ) - z = starRingEnd ℂ z := by
    apply Complex.ext
    · simp [z]; norm_num
    · simp [z]
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z
  rw [h1sub, Complex.Gamma_conj] at hrefl
  have hnorm_lhs : ‖Complex.Gamma z * starRingEnd ℂ (Complex.Gamma z)‖ =
      ‖Complex.Gamma z‖ ^ 2 := by
    rw [norm_mul, ← Complex.star_def, norm_star, sq]
  have hsin_eq : Complex.sin ((Real.pi : ℂ) * z) =
      (((Real.exp (Real.pi * t) + Real.exp (-(Real.pi * t))) / 2 : ℝ) : ℂ) := by
    rw [Complex.sin]
    have harg1 : (Real.pi : ℂ) * z * I =
        ((Real.pi / 2 : ℝ) : ℂ) * I + ((-(Real.pi * t) : ℝ) : ℂ) := by
      dsimp [z]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have harg2 : -((Real.pi : ℂ) * z) * I =
        ((-(Real.pi / 2) : ℝ) : ℂ) * I + (((Real.pi * t) : ℝ) : ℂ) := by
      dsimp [z]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hexp_pos : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have hexp_neg : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) = -I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [harg1, harg2, Complex.exp_add, Complex.exp_add, hexp_pos, hexp_neg,
      ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    have hI2 : (2 : ℂ) * I ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [hI2]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hcosh_pos : 0 < (Real.exp (Real.pi * t) + Real.exp (-(Real.pi * t))) / 2 := by positivity
  have hcosh_ge : Real.exp (Real.pi * |t|) / 2 ≤
      (Real.exp (Real.pi * t) + Real.exp (-(Real.pi * t))) / 2 := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-(Real.pi * t))]
    · rw [abs_of_neg ht, mul_neg]; linarith [Real.exp_pos (Real.pi * t)]
  have hnorm_rhs : ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)‖ =
      Real.pi / ((Real.exp (Real.pi * t) + Real.exp (-(Real.pi * t))) / 2) := by
    rw [hsin_eq, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hcosh_pos]
  have hsq : ‖Complex.Gamma z‖ ^ 2 =
      Real.pi / ((Real.exp (Real.pi * t) + Real.exp (-(Real.pi * t))) / 2) := by
    rw [← hnorm_lhs, hrefl, hnorm_rhs]
  rw [hsq]
  have hexp_pos2 : 0 < Real.exp (Real.pi * |t|) / 2 := by positivity
  calc Real.pi / ((Real.exp (Real.pi * t) + Real.exp (-(Real.pi * t))) / 2)
      ≤ Real.pi / (Real.exp (Real.pi * |t|) / 2) :=
        div_le_div_of_nonneg_left Real.pi_pos.le hexp_pos2 hcosh_ge
    _ = 2 * Real.pi * Real.exp (-Real.pi * |t|) := by
        rw [show -Real.pi * |t| = -(Real.pi * |t|) by ring, Real.exp_neg]
        field_simp [(Real.exp_pos (Real.pi * |t|)).ne']

/-- Telescoping bound `‖ζ(s)‖ ≤ 3` for all `s : ℂ` with `3 / 2 ≤ s.re`. -/
private lemma norm_riemannZeta_re_ge_three_halves {s : ℂ} (hs : (3 / 2 : ℝ) ≤ s.re) :
    ‖riemannZeta s‖ ≤ 3 := by
  have hs1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  have hsumm_ref : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have h1 := (summable_nat_add_iff 1).mpr h0
    refine h1.congr (fun n => ?_)
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
  have hterm_le : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ ≤
      ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro n
    have hn_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [norm_div, norm_one, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), one_div,
      ← Real.rpow_neg hn_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  have hsumm_norm : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsumm_ref
  have hsum_range : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
    intro N
    cases N with
    | zero => simp
    | succ M =>
      rw [Finset.sum_range_succ']
      have h0 : (((0 + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) = 1 := by simp
      rw [h0]
      have hstep : ∀ k : ℕ,
          ((k + 1 + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
            2 / Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 / Real.sqrt ((k + 2 : ℕ) : ℝ) := by
        intro k
        have ha_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hb_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hsqa_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr ha_pos
        have hsqb_pos : 0 < Real.sqrt ((k + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr hb_pos
        have hsq_le : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ Real.sqrt ((k + 2 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (k + 1))
        have hrpow_eq : ((k + 1 + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
            1 / (((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ)) := by
          rw [show k + 1 + 1 = k + 2 by omega, Real.rpow_neg hb_pos.le,
            rpow_three_halves_eq_mul_sqrt hb_pos, one_div]
        rw [hrpow_eq]
        have hdiff : 2 / Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 / Real.sqrt ((k + 2 : ℕ) : ℝ) =
            2 / (Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) *
              (Real.sqrt ((k + 2 : ℕ) : ℝ) + Real.sqrt ((k + 1 : ℕ) : ℝ))) := by
          have hsum_pos : 0 < Real.sqrt ((k + 2 : ℕ) : ℝ) + Real.sqrt ((k + 1 : ℕ) : ℝ) := by positivity
          have hsub : (Real.sqrt ((k + 2 : ℕ) : ℝ) - Real.sqrt ((k + 1 : ℕ) : ℝ)) *
              (Real.sqrt ((k + 2 : ℕ) : ℝ) + Real.sqrt ((k + 1 : ℕ) : ℝ)) = 1 := by
            have h1 := Real.sq_sqrt hb_pos.le
            have h2 := Real.sq_sqrt ha_pos.le
            have h3 : ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
            nlinarith
          field_simp [hsqa_pos.ne', hsqb_pos.ne', hsum_pos.ne']
          linarith
        rw [hdiff]
        have hden_le : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) *
            (Real.sqrt ((k + 2 : ℕ) : ℝ) + Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
            2 * (((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ)) := by
          have hsqb_sq : Real.sqrt ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) =
              ((k + 2 : ℕ) : ℝ) := Real.mul_self_sqrt hb_pos.le
          have h1 : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) ≤
              ((k + 2 : ℕ) : ℝ) := by
            calc Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ)
                ≤ Real.sqrt ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_right hsq_le hsqb_pos.le
              _ = ((k + 2 : ℕ) : ℝ) := hsqb_sq
          have h2 : Real.sqrt ((k + 2 : ℕ) : ℝ) + Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
              2 * Real.sqrt ((k + 2 : ℕ) : ℝ) := by linarith
          calc Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) *
                (Real.sqrt ((k + 2 : ℕ) : ℝ) + Real.sqrt ((k + 1 : ℕ) : ℝ))
              ≤ ((k + 2 : ℕ) : ℝ) * (2 * Real.sqrt ((k + 2 : ℕ) : ℝ)) :=
                mul_le_mul h1 h2 (by positivity) hb_pos.le
            _ = 2 * (((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ)) := by ring
        have hden_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) *
            (Real.sqrt ((k + 2 : ℕ) : ℝ) + Real.sqrt ((k + 1 : ℕ) : ℝ)) := by positivity
        rw [div_le_div_iff₀ (by positivity) hden_pos]
        linarith
      have htel : ∑ k ∈ Finset.range M,
          (2 / Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 / Real.sqrt ((k + 2 : ℕ) : ℝ)) =
          2 / Real.sqrt ((1 : ℕ) : ℝ) - 2 / Real.sqrt ((M + 1 : ℕ) : ℝ) := by
        simpa [Nat.add_assoc] using
          (Finset.sum_range_sub' (fun k : ℕ => 2 / Real.sqrt ((k + 1 : ℕ) : ℝ)) M)
      have hsum_le : ∑ k ∈ Finset.range M, ((k + 1 + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
          2 / Real.sqrt ((1 : ℕ) : ℝ) - 2 / Real.sqrt ((M + 1 : ℕ) : ℝ) := by
        calc ∑ k ∈ Finset.range M, ((k + 1 + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
            ≤ ∑ k ∈ Finset.range M,
                (2 / Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 / Real.sqrt ((k + 2 : ℕ) : ℝ)) :=
              Finset.sum_le_sum (fun k _ => hstep k)
          _ = 2 / Real.sqrt ((1 : ℕ) : ℝ) - 2 / Real.sqrt ((M + 1 : ℕ) : ℝ) := htel
      have hsq1 : (2 : ℝ) / Real.sqrt ((1 : ℕ) : ℝ) = 2 := by simp
      have hnn : (0 : ℝ) ≤ 2 / Real.sqrt ((M + 1 : ℕ) : ℝ) := by positivity
      linarith
  calc ‖∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ s‖
      ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ := norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
        hsumm_norm.tsum_le_tsum hterm_le hsumm_ref
    _ ≤ 3 := hsumm_ref.tsum_le_of_sum_range_le hsum_range

/-- Sharp linear bound `‖ζ(-1/2 + i t)‖ ≤ |t|` for all `|t| ≥ 5 / 2`, proved from the
    functional equation (`riemannZeta_one_sub`) and exact Euler reflection (`norm_Gamma_half_add_I_mul`). -/
private lemma norm_riemannZeta_neg_half_line {t : ℝ} (ht : (5 / 2 : ℝ) ≤ |t|) :
    ‖riemannZeta (-(1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ |t| := by
  set z : ℂ := -(1 / 2 : ℂ) + (t : ℂ) * I
  have hz_im : z.im ≠ 0 := by
    have : z.im = t := by simp [z]
    rw [this]; intro h; rw [h, abs_zero] at ht; linarith
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity [Real.pi_pos]
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2pi_pos.ne'
    push_cast at this; exact this
  have hw_ne_neg : ∀ n : ℕ, 1 - z ≠ -(n : ℂ) := by
    intro n h; have := congrArg Complex.im h; simp [z] at this; exact hz_im (by simp [z, this])
  have hw_ne_one : 1 - z ≠ 1 := fun h => by
    have := congrArg Complex.im h; simp [z] at this; exact hz_im (by simp [z, this])
  have hfe := riemannZeta_one_sub hw_ne_neg hw_ne_one
  rw [sub_sub_cancel, show -(1 - z) = z - 1 by ring] at hfe
  have hlog : Complex.log (2 * (Real.pi : ℂ)) = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
    have hcast : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ← Complex.ofReal_log h2pi_pos.le]
  rw [hfe, Complex.cpow_def_of_ne_zero h2pi_ne, hlog]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  -- Factor 1: `‖exp(log(2π) * (z - 1))‖ = 1 / (2π * √(2π))`
  have hfac1 : ‖Complex.exp (((Real.log (2 * Real.pi) : ℝ) : ℂ) * (z - 1))‖ =
      1 / ((2 * Real.pi) * Real.sqrt (2 * Real.pi)) := by
    rw [Complex.norm_exp]
    have hre : (((Real.log (2 * Real.pi) : ℝ) : ℂ) * (z - 1)).re =
        Real.log (2 * Real.pi) * (-(3 / 2 : ℝ)) := by
      simp [z]; ring
    rw [hre, ← Real.rpow_def_of_pos h2pi_pos, Real.rpow_neg h2pi_pos.le,
      rpow_three_halves_eq_mul_sqrt h2pi_pos, one_div]
  -- Factor 2: `‖Γ(1 - z)‖ = ‖(1/2 - it)‖ * ‖Γ(1/2 - it)‖ ≤ √(1/4 + t²) * √(2π) * exp(-π|t|/2)`
  have h1sub_eq : (1 : ℂ) - z = ((1 / 2 : ℂ) - (t : ℂ) * I) + 1 := by dsimp [z]; ring
  have hne_half : ((1 / 2 : ℂ) - (t : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hG_rec : Complex.Gamma (1 - z) =
      ((1 / 2 : ℂ) - (t : ℂ) * I) * Complex.Gamma ((1 / 2 : ℂ) - (t : ℂ) * I) := by
    rw [h1sub_eq, Complex.Gamma_add_one _ hne_half]
  have hG_conj : ‖Complex.Gamma ((1 / 2 : ℂ) - (t : ℂ) * I)‖ =
      ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * I)‖ := by
    have heq : (1 / 2 : ℂ) - (t : ℂ) * I = starRingEnd ℂ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [heq, Complex.Gamma_conj, ← Complex.star_def, norm_star]
  have hG_half : ‖Complex.Gamma ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ≤
      Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |t| / 2)) := by
    rw [hG_conj]
    have hsq := norm_Gamma_half_add_I_mul t
    have hrhs_sq : (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |t| / 2))) ^ 2 =
        2 * Real.pi * Real.exp (-Real.pi * |t|) := by
      rw [mul_pow, Real.sq_sqrt h2pi_pos.le, ← Real.exp_natCast_mul]; push_cast
      congr 1; ring_nf
    nlinarith [norm_nonneg (Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * I)),
      show (0 : ℝ) ≤ Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |t| / 2)) by positivity]
  have hnorm_half : ‖(1 / 2 : ℂ) - (t : ℂ) * I‖ ≤ (26 / 25 : ℝ) * |t| := by
    have hsq : ‖(1 / 2 : ℂ) - (t : ℂ) * I‖ ^ 2 ≤ ((26 / 25 : ℝ) * |t|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : ((1 / 2 : ℂ) - (t : ℂ) * I).re = 1 / 2 := by simp
      have him : ((1 / 2 : ℂ) - (t : ℂ) * I).im = -t := by simp
      rw [hre, him, mul_pow, sq_abs]
      have ht2 : (25 / 4 : ℝ) ≤ t ^ 2 := by
        have := sq_le_sq' (by linarith) ht
        rw [sq_abs] at this
        linarith
      nlinarith
    nlinarith [norm_nonneg ((1 / 2 : ℂ) - (t : ℂ) * I), show (0 : ℝ) ≤ (26 / 25 : ℝ) * |t| by positivity]
  have hfac2 : ‖Complex.Gamma (1 - z)‖ ≤
      ((26 / 25 : ℝ) * |t|) * (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |t| / 2))) := by
    rw [hG_rec, norm_mul]
    exact mul_le_mul hnorm_half hG_half (norm_nonneg _) (by positivity)
  -- Factor 3: `‖cos(π (1 - z) / 2)‖ ≤ exp(π |t| / 2)`
  have hfac3 : ‖Complex.cos ((Real.pi : ℂ) * (1 - z) / 2)‖ ≤ Real.exp (Real.pi * |t| / 2) := by
    rw [Complex.cos, norm_div, Complex.norm_ofNat]
    have hre1 : ((Real.pi : ℂ) * (1 - z) / 2 * I).re = Real.pi * t / 2 := by
      dsimp [z]; simp; ring
    have hre2 : (-((Real.pi : ℂ) * (1 - z) / 2) * I).re = -(Real.pi * t / 2) := by
      dsimp [z]; simp; ring
    have he1 : ‖Complex.exp ((Real.pi : ℂ) * (1 - z) / 2 * I)‖ ≤ Real.exp (Real.pi * |t| / 2) := by
      rw [Complex.norm_exp, hre1]
      exact Real.exp_le_exp.mpr (by nlinarith [le_abs_self t, Real.pi_pos])
    have he2 : ‖Complex.exp (-((Real.pi : ℂ) * (1 - z) / 2) * I)‖ ≤ Real.exp (Real.pi * |t| / 2) := by
      rw [Complex.norm_exp, hre2]
      exact Real.exp_le_exp.mpr (by nlinarith [neg_le_abs t, Real.pi_pos])
    have htri := norm_add_le (Complex.exp ((Real.pi : ℂ) * (1 - z) / 2 * I))
      (Complex.exp (-((Real.pi : ℂ) * (1 - z) / 2) * I))
    linarith
  -- Factor 4: `‖ζ(1 - z)‖ ≤ 3`
  have hfac4 : ‖riemannZeta (1 - z)‖ ≤ 3 :=
    norm_riemannZeta_re_ge_three_halves (by simp [z]; norm_num)
  rw [hfac1]
  have hprod12 :
      2 * (1 / ((2 * Real.pi) * Real.sqrt (2 * Real.pi))) * ‖Complex.Gamma (1 - z)‖ ≤
        ((26 / 25 : ℝ) * |t| / Real.pi) * Real.exp (-(Real.pi * |t| / 2)) := by
    have hsq_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr h2pi_pos
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    calc 2 * (1 / ((2 * Real.pi) * Real.sqrt (2 * Real.pi))) * ‖Complex.Gamma (1 - z)‖
        ≤ 2 * (1 / ((2 * Real.pi) * Real.sqrt (2 * Real.pi))) *
            (((26 / 25 : ℝ) * |t|) * (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |t| / 2)))) :=
          mul_le_mul_of_nonneg_left hfac2 (by positivity)
      _ = ((26 / 25 : ℝ) * |t| / Real.pi) * Real.exp (-(Real.pi * |t| / 2)) := by
          field_simp [hpi_pos.ne', hsq_pos.ne']
  have hprod123 :
      2 * (1 / ((2 * Real.pi) * Real.sqrt (2 * Real.pi))) * ‖Complex.Gamma (1 - z)‖ *
          ‖Complex.cos ((Real.pi : ℂ) * (1 - z) / 2)‖ ≤
        (26 / 25 : ℝ) * |t| / Real.pi := by
    calc 2 * (1 / ((2 * Real.pi) * Real.sqrt (2 * Real.pi))) * ‖Complex.Gamma (1 - z)‖ *
            ‖Complex.cos ((Real.pi : ℂ) * (1 - z) / 2)‖
        ≤ (((26 / 25 : ℝ) * |t| / Real.pi) * Real.exp (-(Real.pi * |t| / 2))) *
            Real.exp (Real.pi * |t| / 2) :=
          mul_le_mul hprod12 hfac3 (norm_nonneg _) (by positivity)
      _ = (26 / 25 : ℝ) * |t| / Real.pi := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  calc 2 * (1 / ((2 * Real.pi) * Real.sqrt (2 * Real.pi))) * ‖Complex.Gamma (1 - z)‖ *
          ‖Complex.cos ((Real.pi : ℂ) * (1 - z) / 2)‖ * ‖riemannZeta (1 - z)‖
      ≤ ((26 / 25 : ℝ) * |t| / Real.pi) * 3 :=
        mul_le_mul hprod123 hfac4 (norm_nonneg _) (by positivity)
    _ ≤ |t| := by
        rw [mul_comm _ (3 : ℝ), ← mul_div_assoc, div_le_iff₀ Real.pi_pos]
        nlinarith [show (0 : ℝ) < |t| by linarith]

/-- Sharp `O(T)` critical-strip bound via Gaussian-damped Maximum Modulus Principle on
    `[-1/2, 2] × [T/2, 3T/2]`: for all `T ≥ 5`, `-(1/2) ≤ s.re`, and `|s.im ± T| ≤ 5/2`,
    `‖ζ(s)‖ ≤ 25 * T`. -/
private lemma norm_riemannZeta_strip_linear_bound {T : ℝ} {s : ℂ}
    (hT : 5 ≤ T) (hre : -(1 / 2 : ℝ) ≤ s.re)
    (him : |s.im - T| ≤ 5 / 2 ∨ |s.im + T| ≤ 5 / 2) :
    ‖riemannZeta s‖ ≤ 25 * T := by
  -- Reduce negative-imaginary branch to positive-imaginary branch via Schwarz reflection
  suffices hpos : ∀ w : ℂ, -(1 / 2 : ℝ) ≤ w.re → |w.im - T| ≤ 5 / 2 → ‖riemannZeta w‖ ≤ 25 * T by
    rcases him with hp | hn
    · exact hpos s hre hp
    · have hne1 : s ≠ 1 := by
        intro h; rw [h] at hn; simp at hn; linarith [(abs_le.mp hn).2]
      have hconj := Step67Spine.CompleteRiemannVerification.Stone7Step60Mobile.riemannZeta_conj_and_logDeriv_norm.1 s hne1
      have hnorm_eq : ‖riemannZeta s‖ = ‖riemannZeta (starRingEnd ℂ s)‖ := by
        rw [hconj, ← Complex.star_def, norm_star]
      rw [hnorm_eq]
      refine hpos (starRingEnd ℂ s) (by simpa using hre) ?_
      have hsim : (starRingEnd ℂ s).im - T = -(s.im + T) := by simp; ring
      rw [hsim, abs_neg]
      exact hn
  intro w hw_re hw_im
  by_cases hre2 : (2 : ℝ) ≤ w.re
  · have h3 := norm_riemannZeta_re_ge_three_halves (by linarith : (3 / 2 : ℝ) ≤ w.re)
    linarith
  push Not at hre2
  -- Open rectangle `U = (-1/2, 2) × (T/2, 3T/2)` with Gaussian damping `g z = ζ(z) exp((z - iT)² / T)`
  let U : Set ℂ := {z : ℂ | -(1 / 2 : ℝ) < z.re ∧ z.re < 2 ∧ T / 2 < z.im ∧ z.im < 3 * T / 2}
  let K : Set ℂ := {z : ℂ | -(1 / 2 : ℝ) ≤ z.re ∧ z.re ≤ 2 ∧ T / 2 ≤ z.im ∧ z.im ≤ 3 * T / 2}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : ℂ | -(1 / 2 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {z : ℂ | z.re < 2} := isOpen_lt Complex.continuous_re continuous_const
    have h3 : IsOpen {z : ℂ | T / 2 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have h4 : IsOpen {z : ℂ | z.im < 3 * T / 2} := isOpen_lt Complex.continuous_im continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {z : ℂ | -(1 / 2 : ℝ) ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
    have h2 : IsClosed {z : ℂ | z.re ≤ 2} := isClosed_le Complex.continuous_re continuous_const
    have h3 : IsClosed {z : ℂ | T / 2 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
    have h4 : IsClosed {z : ℂ | z.im ≤ 3 * T / 2} := isClosed_le Complex.continuous_im continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hU_sub_K : U ⊆ K := fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩
  have hcl_sub_K : closure U ⊆ K := closure_minimal hU_sub_K hK_closed
  have hU_bdd : Bornology.IsBounded U := by
    refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 3 * T / 2 + 3)).subset (fun z hz => ?_)
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖z‖ ^ 2 < (3 * T / 2 + 3) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
    nlinarith [norm_nonneg z]
  let g : ℂ → ℂ := fun z => riemannZeta z * Complex.exp ((z - (T : ℂ) * I) ^ 2 / (T : ℂ))
  have hg_diff_K : ∀ z ∈ K, DifferentiableAt ℂ g z := by
    intro z hz
    have hne1 : z ≠ 1 := by
      intro h; subst h; have h1 := hz.2.2.1; simp at h1; linarith
    have hd1 : DifferentiableAt ℂ riemannZeta z := differentiableAt_riemannZeta hne1
    have hd2 : DifferentiableAt ℂ (fun u : ℂ => Complex.exp ((u - (T : ℂ) * I) ^ 2 / (T : ℂ))) z :=
      ((((differentiableAt_id.sub (differentiableAt_const _)).pow 2).div_const (T : ℂ)).cexp)
    exact hd1.mul hd2
  have hg_dc : DiffContOnCl ℂ g U :=
    ⟨fun z hz => (hg_diff_K z (hU_sub_K hz)).differentiableWithinAt,
     fun z hz => (hg_diff_K z (hcl_sub_K hz)).continuousAt.continuousWithinAt⟩
  -- Elementary exponential constants: `exp(4/5) ≤ 9/4` and `exp(5/4) ≤ 7/2`
  have he_ub : Real.exp 1 ≤ (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hexp45 : Real.exp (4 / 5 : ℝ) ≤ 9 / 4 := by
    have h5 : (Real.exp (4 / 5 : ℝ)) ^ 5 ≤ (9 / 4 : ℝ) ^ 5 := by
      rw [← Real.exp_natCast_mul]
      calc Real.exp ((5 : ℕ) * (4 / 5 : ℝ)) = (Real.exp 1) ^ 4 := by
            rw [← Real.exp_natCast_mul]; congr 1; norm_num
        _ ≤ (272 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he_ub 4
        _ ≤ (9 / 4 : ℝ) ^ 5 := by norm_num
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 5 ≠ 0)
    linarith
  have hexp54 : Real.exp (5 / 4 : ℝ) ≤ 7 / 2 := by
    have h4 : (Real.exp (5 / 4 : ℝ)) ^ 4 ≤ (7 / 2 : ℝ) ^ 4 := by
      rw [← Real.exp_natCast_mul]
      calc Real.exp ((4 : ℕ) * (5 / 4 : ℝ)) = (Real.exp 1) ^ 5 := by
            rw [← Real.exp_natCast_mul]; congr 1; norm_num
        _ ≤ (272 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le he_ub 5
        _ ≤ (7 / 2 : ℝ) ^ 4 := by norm_num
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 4 ≠ 0)
    linarith
  have hre_quad : ∀ z : ℂ,
      (((z - (T : ℂ) * I) ^ 2 / (T : ℂ)).re) = (z.re ^ 2 - (z.im - T) ^ 2) / T := by
    intro z
    have hdiv : ((z - (T : ℂ) * I) ^ 2 / (T : ℂ)).re = ((z - (T : ℂ) * I) ^ 2).re / T := by
      simp
    rw [hdiv, sq, Complex.mul_re]
    simp; ring
  -- Bound `‖g z‖ ≤ 7 * T` on all 4 edges of `frontier U`
  have hfr : ∀ z ∈ frontier U, ‖g z‖ ≤ 7 * T := by
    intro z hz
    have hzK : z ∈ K := hcl_sub_K hz.1
    have hz_notU : z ∉ U := by simpa [hU_open.interior_eq] using hz.2
    have hT_pos : (0 : ℝ) < T := by linarith
    have hedge : z.re = -(1 / 2 : ℝ) ∨ z.re = 2 ∨ z.im = T / 2 ∨ z.im = 3 * T / 2 := by
      by_contra hall; push Not at hall
      exact hz_notU ⟨lt_of_le_of_ne hzK.1 (Ne.symm hall.1),
        lt_of_le_of_ne hzK.2.1 hall.2.1,
        lt_of_le_of_ne hzK.2.2.1 (Ne.symm hall.2.2.1),
        lt_of_le_of_ne hzK.2.2.2 hall.2.2.2⟩
    rw [show ‖g z‖ = ‖riemannZeta z‖ * Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T) by
      dsimp [g]; rw [norm_mul, Complex.norm_exp, hre_quad]]
    rcases hedge with hleft | hright | hbot | htop
    · -- Left edge: `z.re = -1/2`, `‖ζ(z)‖ ≤ z.im ≤ 3T/2`
      have hz_eq : z = -(1 / 2 : ℂ) + (z.im : ℂ) * I := by
        apply Complex.ext <;> simp [hleft]
      have hzim_abs : |z.im| = z.im := abs_of_pos (by linarith [hzK.2.2.1])
      have hzeta_le : ‖riemannZeta z‖ ≤ 3 * T / 2 := by
        rw [hz_eq]
        have h1 := norm_riemannZeta_neg_half_line (t := z.im) (by rw [hzim_abs]; linarith [hzK.2.2.1])
        linarith [hzK.2.2.2]
      have hexp_le : Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T) ≤ 9 / 4 := by
        have harg : (z.re ^ 2 - (z.im - T) ^ 2) / T ≤ 4 / 5 := by
          rw [hleft, div_le_iff₀ hT_pos]; nlinarith [sq_nonneg (z.im - T)]
        exact le_trans (Real.exp_le_exp.mpr harg) hexp45
      calc ‖riemannZeta z‖ * Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T)
          ≤ (3 * T / 2) * (9 / 4) := mul_le_mul hzeta_le hexp_le (Real.exp_pos _).le (by positivity)
        _ ≤ 7 * T := by linarith
    · -- Right edge: `z.re = 2`, `‖ζ(z)‖ ≤ 3`
      have hzeta_le : ‖riemannZeta z‖ ≤ 3 :=
        norm_riemannZeta_re_ge_three_halves (by linarith)
      have hexp_le : Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T) ≤ 9 / 4 := by
        have harg : (z.re ^ 2 - (z.im - T) ^ 2) / T ≤ 4 / 5 := by
          rw [hright, div_le_iff₀ hT_pos]; nlinarith [sq_nonneg (z.im - T)]
        exact le_trans (Real.exp_le_exp.mpr harg) hexp45
      calc ‖riemannZeta z‖ * Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T)
          ≤ 3 * (9 / 4) := mul_le_mul hzeta_le hexp_le (Real.exp_pos _).le (by positivity)
        _ ≤ 7 * T := by linarith
    · -- Bottom edge: `z.im = T / 2`, damped by `exp(-T / 4)`
      have hnorm_z : ‖z‖ ≤ T + 4 := by
        have hsq : ‖z‖ ^ 2 ≤ (T + 4) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hbot]
          nlinarith [hzK.1, hzK.2.1]
        nlinarith [norm_nonneg z]
      have hzeta_le : ‖riemannZeta z‖ ≤ (161 / 100 : ℝ) * (T * Real.sqrt T) :=
        norm_riemannZeta_strip_sqrt_bound hT hzK.1
          (by rw [hbot, abs_of_pos (by linarith)]) hnorm_z
      have hsqrt_exp : Real.sqrt T * Real.exp (-(T / 4)) ≤ 1 := by
        have h1 : Real.sqrt T ≤ 1 + T / 4 := by
          have hsq : (Real.sqrt T) ^ 2 ≤ (1 + T / 4) ^ 2 := by
            rw [Real.sq_sqrt hT_pos.le]; nlinarith
          nlinarith [Real.sqrt_nonneg T]
        have h2 : Real.sqrt T ≤ Real.exp (T / 4) := le_trans h1 (by linarith [Real.add_one_le_exp (T / 4)])
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        exact h2
      have hexp_le : Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T) ≤ (9 / 4 : ℝ) * Real.exp (-(T / 4)) := by
        have harg : (z.re ^ 2 - (z.im - T) ^ 2) / T ≤ 4 / 5 + -(T / 4) := by
          rw [hbot, div_le_iff₀ hT_pos]; nlinarith [hzK.1, hzK.2.1]
        calc Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T)
            ≤ Real.exp (4 / 5 + -(T / 4)) := Real.exp_le_exp.mpr harg
          _ = Real.exp (4 / 5 : ℝ) * Real.exp (-(T / 4)) := Real.exp_add _ _
          _ ≤ (9 / 4 : ℝ) * Real.exp (-(T / 4)) :=
              mul_le_mul_of_nonneg_right hexp45 (Real.exp_pos _).le
      calc ‖riemannZeta z‖ * Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T)
          ≤ ((161 / 100 : ℝ) * (T * Real.sqrt T)) * ((9 / 4 : ℝ) * Real.exp (-(T / 4))) :=
            mul_le_mul hzeta_le hexp_le (Real.exp_pos _).le (by positivity)
        _ = (161 / 100 : ℝ) * (9 / 4 : ℝ) * T * (Real.sqrt T * Real.exp (-(T / 4))) := by ring
        _ ≤ (161 / 100 : ℝ) * (9 / 4 : ℝ) * T * 1 :=
            mul_le_mul_of_nonneg_left hsqrt_exp (by positivity)
        _ ≤ 7 * T := by linarith
    · -- Top edge: `z.im = 3 * T / 2`, damped by `exp(-T / 4)`
      set T' : ℝ := 3 * T / 2
      have hT' : 5 ≤ T' := by dsimp [T']; linarith
      have hnorm_z : ‖z‖ ≤ T' + 4 := by
        have hsq : ‖z‖ ^ 2 ≤ (T' + 4) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, htop]
          dsimp [T']; nlinarith [hzK.1, hzK.2.1]
        nlinarith [norm_nonneg z]
      have hzeta_le' : ‖riemannZeta z‖ ≤ (161 / 100 : ℝ) * (T' * Real.sqrt T') :=
        norm_riemannZeta_strip_sqrt_bound hT' hzK.1
          (by rw [htop, abs_of_pos (by linarith)]; dsimp [T']; linarith) hnorm_z
      have hsqrt32 : Real.sqrt (3 / 2 : ℝ) ≤ 5 / 4 := by
        have : (Real.sqrt (3 / 2 : ℝ)) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg (3 / 2 : ℝ)]
      have hzeta_le : ‖riemannZeta z‖ ≤ 31 / 10 * (T * Real.sqrt T) := by
        have hT'_sqrt : Real.sqrt T' = Real.sqrt (3 / 2 : ℝ) * Real.sqrt T := by
          dsimp [T']; rw [show 3 * T / 2 = (3 / 2 : ℝ) * T by ring, Real.sqrt_mul (by norm_num)]
        rw [hT'_sqrt] at hzeta_le'
        have h1 : (161 / 100 : ℝ) * (T' * (Real.sqrt (3 / 2 : ℝ) * Real.sqrt T)) ≤
            (161 / 100 : ℝ) * ((3 * T / 2) * ((5 / 4 : ℝ) * Real.sqrt T)) := by
          dsimp [T']
          have hnn : (0 : ℝ) ≤ (161 / 100 : ℝ) * (3 * T / 2) * Real.sqrt T := by positivity
          nlinarith [hsqrt32, hnn]
        have hTsqrt_nn : (0 : ℝ) ≤ T * Real.sqrt T := by positivity
        linarith only [hzeta_le', h1, hTsqrt_nn]
      have hsqrt_exp : Real.sqrt T * Real.exp (-(T / 4)) ≤ 1 := by
        have h1 : Real.sqrt T ≤ 1 + T / 4 := by
          have hsq : (Real.sqrt T) ^ 2 ≤ (1 + T / 4) ^ 2 := by
            rw [Real.sq_sqrt hT_pos.le]; nlinarith
          nlinarith [Real.sqrt_nonneg T]
        have h2 : Real.sqrt T ≤ Real.exp (T / 4) := le_trans h1 (by linarith [Real.add_one_le_exp (T / 4)])
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        exact h2
      have hexp_le : Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T) ≤ (9 / 4 : ℝ) * Real.exp (-(T / 4)) := by
        have harg : (z.re ^ 2 - (z.im - T) ^ 2) / T ≤ 4 / 5 + -(T / 4) := by
          rw [htop, div_le_iff₀ hT_pos]; dsimp [T']; nlinarith [hzK.1, hzK.2.1]
        calc Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T)
            ≤ Real.exp (4 / 5 + -(T / 4)) := Real.exp_le_exp.mpr harg
          _ = Real.exp (4 / 5 : ℝ) * Real.exp (-(T / 4)) := Real.exp_add _ _
          _ ≤ (9 / 4 : ℝ) * Real.exp (-(T / 4)) :=
              mul_le_mul_of_nonneg_right hexp45 (Real.exp_pos _).le
      calc ‖riemannZeta z‖ * Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T)
          ≤ (31 / 10 * (T * Real.sqrt T)) * ((9 / 4 : ℝ) * Real.exp (-(T / 4))) :=
            mul_le_mul hzeta_le hexp_le (Real.exp_pos _).le (by positivity)
        _ = (31 / 10 : ℝ) * (9 / 4 : ℝ) * T * (Real.sqrt T * Real.exp (-(T / 4))) := by ring
        _ ≤ (31 / 10 : ℝ) * (9 / 4 : ℝ) * T * 1 :=
            mul_le_mul_of_nonneg_left hsqrt_exp (by positivity)
        _ ≤ 7 * T := by linarith
  -- Apply Maximum Modulus Principle at `w ∈ closure U`
  have hw_cl : w ∈ closure U := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := by positivity
    let w' : ℂ := ⟨if w.re ≤ -(1 / 2 : ℝ) then -(1 / 2 : ℝ) + δ else w.re,
                   if w.im ≤ T / 2 then T / 2 + δ else if 3 * T / 2 ≤ w.im then 3 * T / 2 - δ else w.im⟩
    refine ⟨w', ?_, ?_⟩
    · have him_lo : T / 2 ≤ w.im := by linarith [(abs_le.mp hw_im).1]
      have him_hi : w.im ≤ 3 * T / 2 := by linarith [(abs_le.mp hw_im).2]
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [w']; split_ifs with h <;> linarith
      · dsimp [w']; split_ifs with h <;> linarith [min_le_right (ε / 2) (1 / 2 : ℝ)]
      · dsimp [w']; split_ifs with h1 h2 <;> linarith [min_le_right (ε / 2) (1 / 2 : ℝ)]
      · dsimp [w']; split_ifs with h1 h2 <;> linarith [min_le_right (ε / 2) (1 / 2 : ℝ)]
    · rw [Complex.dist_eq]
      have hre_diff : |w.re - w'.re| ≤ δ := by
        dsimp [w']; split_ifs with h
        · rw [abs_le]; constructor <;> linarith
        · simp [hδ_pos.le]
      have him_diff : |w.im - w'.im| ≤ δ := by
        have him_lo : T / 2 ≤ w.im := by linarith [(abs_le.mp hw_im).1]
        have him_hi : w.im ≤ 3 * T / 2 := by linarith [(abs_le.mp hw_im).2]
        dsimp [w']; split_ifs with h1 h2
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
        · simp [hδ_pos.le]
      have hsq : ‖w - w'‖ ^ 2 < ε ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h1 : (w - w').re ^ 2 ≤ δ ^ 2 := by
          have : (w - w').re = w.re - w'.re := rfl
          rw [this]; nlinarith [abs_le.mp hre_diff]
        have h2 : (w - w').im ^ 2 ≤ δ ^ 2 := by
          have : (w - w').im = w.im - w'.im := rfl
          rw [this]; nlinarith [abs_le.mp him_diff]
        have hδ_le : δ ≤ ε / 2 := min_le_left _ _
        nlinarith
      nlinarith [norm_nonneg (w - w')]
  have hgw : ‖g w‖ ≤ 7 * T := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hg_dc hfr hw_cl
  have hgw_eq : ‖g w‖ = ‖riemannZeta w‖ * Real.exp ((w.re ^ 2 - (w.im - T) ^ 2) / T) := by
    dsimp [g]; rw [norm_mul, Complex.norm_exp, hre_quad]
  rw [hgw_eq] at hgw
  have hinv_le : Real.exp (-((w.re ^ 2 - (w.im - T) ^ 2) / T)) ≤ 7 / 2 := by
    have hT_pos : (0 : ℝ) < T := by linarith
    have harg : -((w.re ^ 2 - (w.im - T) ^ 2) / T) ≤ 5 / 4 := by
      have h1 : (w.im - T) ^ 2 ≤ 25 / 4 := by
        have := sq_le_sq' (by linarith [abs_nonneg (w.im - T)]) hw_im
        rw [sq_abs] at this
        linarith
      rw [← neg_div, div_le_iff₀ hT_pos]
      nlinarith [sq_nonneg w.re]
    exact le_trans (Real.exp_le_exp.mpr harg) hexp54
  have hzeta_eq : ‖riemannZeta w‖ =
      (‖riemannZeta w‖ * Real.exp ((w.re ^ 2 - (w.im - T) ^ 2) / T)) *
        Real.exp (-((w.re ^ 2 - (w.im - T) ^ 2) / T)) := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hzeta_eq]
  calc (‖riemannZeta w‖ * Real.exp ((w.re ^ 2 - (w.im - T) ^ 2) / T)) *
          Real.exp (-((w.re ^ 2 - (w.im - T) ^ 2) / T))
      ≤ (7 * T) * (7 / 2) := mul_le_mul hgw hinv_le (Real.exp_pos _).le (by positivity)
    _ ≤ 25 * T := by linarith


/-- Elementary harmonic sum bound `∑ n ∈ Ico 1 (M + 1), (n : ℝ)⁻¹ ≤ 1 + Real.log (M : ℝ)` for `1 ≤ M`. -/
private lemma sum_inv_Ico_succ_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Ico 1 (M + 1), ((n : ℝ))⁻¹ ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
      have hstep : (((k + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hdiv : (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 - (((k + 1 : ℕ) : ℝ))⁻¹ := by
          have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          field_simp [hk1_pos.ne']
          linarith
        have hlog_le := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne', hdiv] at hlog_le
        linarith
      linarith [ih hk1]

/-- Euler-Maclaurin bound on the 1-line: `‖ζ(1 - i t)‖ ≤ 4 * Real.log |t|` for all `|t| ≥ 5 / 2`. -/
private lemma norm_riemannZeta_one_line {t : ℝ} (ht : (5 / 2 : ℝ) ≤ |t|) :
    ‖riemannZeta (1 - (t : ℂ) * I)‖ ≤ 4 * Real.log |t| := by
  set s : ℂ := 1 - (t : ℂ) * I
  have ht_pos : (0 : ℝ) < |t| := by linarith
  have hs_re : s.re = 1 := by simp [s]
  have hs_im : s.im = -t := by simp [s]
  have hs_ne1 : s ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp [s] at this; rw [this, abs_zero] at ht; linarith
  have hs_mem : s ∈ Step67Spine.CompleteRiemannVerification.Stone7Step52Mobile.emDomain := ⟨by rw [hs_re]; norm_num, hs_ne1⟩
  set N : ℕ := Nat.floor |t|
  have hN_ge2 : 2 ≤ N := (Nat.le_floor_iff ht_pos.le).mpr (by push_cast; linarith)
  have hN_ge1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_le : (N : ℝ) ≤ |t| := Nat.floor_le ht_pos.le
  have hN_gt : |t| - 1 < (N : ℝ) := by
    by_contra h
    push Not at h
    have h1 : ((N + 1 : ℕ) : ℝ) ≤ |t| := by push_cast; linarith
    have h2 := (Nat.le_floor_iff ht_pos.le).mpr h1
    omega
  have hN_ge_lo : (3 / 5 : ℝ) * |t| ≤ (N : ℝ) := by linarith
  have hs_norm : ‖s‖ ≤ |t| + 1 := by
    calc ‖s‖ = ‖(1 : ℂ) + (-(t : ℂ) * I)‖ := by dsimp [s]; ring_nf
      _ ≤ ‖(1 : ℂ)‖ + ‖-(t : ℂ) * I‖ := norm_add_le _ _
      _ = 1 + |t| := by simp [Complex.norm_real]
      _ = |t| + 1 := by ring
  have hs_sub1 : ‖s - 1‖ = |t| := by
    have : s - 1 = -(t : ℂ) * I := by dsimp [s]; ring
    rw [this]; simp [Complex.norm_real]
  have ht1 : ‖∑ n ∈ Finset.Ico 1 N, ((n : ℝ) : ℂ) ^ (-s)‖ ≤ 1 + Real.log |t| := by
    have hle1 : ∑ n ∈ Finset.Ico 1 N, ((n : ℝ))⁻¹ ≤ 1 + Real.log (N : ℝ) := by
      have hsub : Finset.Ico 1 N ⊆ Finset.Ico 1 (N + 1) := Finset.Ico_subset_Ico_right (Nat.le_succ N)
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
        (sum_inv_Ico_succ_le_one_add_log N hN_ge1)
    calc ‖∑ n ∈ Finset.Ico 1 N, ((n : ℝ) : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Ico 1 N, ‖((n : ℝ) : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Ico 1 N, ((n : ℝ))⁻¹ := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn_pos : (0 : ℝ) < (n : ℝ) := by
            have := (Finset.mem_Ico.mp hn).1; positivity
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re, hs_re, Real.rpow_neg_one]
      _ ≤ 1 + Real.log (N : ℝ) := hle1
      _ ≤ 1 + Real.log |t| := by linarith [Real.log_le_log hN_pos hN_le]
  have ht2 : ‖(1 / 2 : ℂ) * ((N : ℝ) : ℂ) ^ (-s)‖ ≤ 1 / 4 := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, Complex.neg_re, hs_re,
      Real.rpow_neg_one]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
    rw [hhalf, inv_eq_one_div]
    have hinv : (1 : ℝ) / (N : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN2
    linarith
  have ht3 : ‖((N : ℝ) : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 2 / 5 := by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, hs_sub1]
    have hre0 : (1 - s).re = 0 := by simp [hs_re]
    rw [hre0, Real.rpow_zero]
    calc (1 : ℝ) / |t| ≤ 1 / (5 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht
      _ = 2 / 5 := by norm_num
  have ht4 : ‖(s / 12) * ((N : ℝ) : ℂ) ^ (-s - 1)‖ ≤ 1 / 4 := by
    rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
    have hre2 : (-s - 1).re = -(2 : ℝ) := by simp [hs_re]; norm_num
    rw [hre2, Real.rpow_neg hN_pos.le, Real.rpow_two, inv_eq_one_div]
    have hN_sq : (9 / 25 : ℝ) * |t| ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith
    have hN_ge2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
    rw [div_mul_div_comm, mul_one, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg s]
  have hem_le : ‖Step67Spine.CompleteRiemannVerification.Stone7Step51Mobile.emApprox N s‖ ≤ 1 + Real.log |t| + 9 / 10 := by
    unfold Step67Spine.CompleteRiemannVerification.Stone7Step51Mobile.emApprox
    have hadd1 := norm_add_le
      ((∑ n ∈ Finset.Ico 1 N, ((n : ℝ) : ℂ) ^ (-s)) +
        (1 / 2 : ℂ) * ((N : ℝ) : ℂ) ^ (-s) +
        ((N : ℝ) : ℂ) ^ (1 - s) / (s - 1))
      ((s / 12) * ((N : ℝ) : ℂ) ^ (-s - 1))
    have hadd2 := norm_add_le
      ((∑ n ∈ Finset.Ico 1 N, ((n : ℝ) : ℂ) ^ (-s)) +
        (1 / 2 : ℂ) * ((N : ℝ) : ℂ) ^ (-s))
      (((N : ℝ) : ℂ) ^ (1 - s) / (s - 1))
    have hadd3 := norm_add_le
      (∑ n ∈ Finset.Ico 1 N, ((n : ℝ) : ℂ) ^ (-s))
      ((1 / 2 : ℂ) * ((N : ℝ) : ℂ) ^ (-s))
    linarith only [hadd1, hadd2, hadd3, ht1, ht2, ht3, ht4]
  have hrem_le : ‖riemannZeta s - Step67Spine.CompleteRiemannVerification.Stone7Step51Mobile.emApprox N s‖ ≤ 1 / 3 := by
    have hrem := Step67Spine.CompleteRiemannVerification.Stone7Step52Mobile.riemannZeta_eulerMaclaurin_bound_of_emDomain hs_mem hN_ge1
    have hs1 : ‖s + 1‖ ≤ |t| + 2 := by
      have := norm_add_le s 1
      simp only [norm_one] at this
      linarith
    have hpow_eq : (N : ℝ) ^ (-s.re - 1) = ((N : ℝ) ^ 2)⁻¹ := by
      rw [hs_re, show -(1 : ℝ) - 1 = -(2 : ℝ) by norm_num, Real.rpow_neg hN_pos.le, Real.rpow_two]
    have hden_eq : 12 * (s.re + 1) = (24 : ℝ) := by rw [hs_re]; norm_num
    rw [hpow_eq, hden_eq, inv_eq_one_div] at hrem
    have hnum_le : ‖s‖ * ‖s + 1‖ ≤ (|t| + 1) * (|t| + 2) :=
      mul_le_mul hs_norm hs1 (norm_nonneg _) (by positivity)
    have hN_sq : (9 / 25 : ℝ) * |t| ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith
    have hbound : ‖s‖ * ‖s + 1‖ / 24 * (1 / (N : ℝ) ^ 2) ≤ 1 / 3 := by
      rw [div_mul_div_comm, mul_one, div_le_iff₀ (by positivity)]
      nlinarith
    exact le_trans hrem hbound
  have htri : ‖riemannZeta s‖ ≤
      ‖riemannZeta s - Step67Spine.CompleteRiemannVerification.Stone7Step51Mobile.emApprox N s‖ + ‖Step67Spine.CompleteRiemannVerification.Stone7Step51Mobile.emApprox N s‖ := by
    simpa [sub_add_cancel] using
      norm_add_le (riemannZeta s - Step67Spine.CompleteRiemannVerification.Stone7Step51Mobile.emApprox N s) (Step67Spine.CompleteRiemannVerification.Stone7Step51Mobile.emApprox N s)
  have hlog52 : (4 / 5 : ℝ) ≤ Real.log |t| := by
    have he_ub : Real.exp 1 ≤ (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hpow : (Real.exp 1) ^ 4 ≤ (5 / 2 : ℝ) ^ 5 := by
      calc (Real.exp 1) ^ 4 ≤ (272 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he_ub 4
        _ ≤ (5 / 2 : ℝ) ^ 5 := by norm_num
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow, Real.log_exp] at hlog
    push_cast at hlog
    have hmono : Real.log (5 / 2 : ℝ) ≤ Real.log |t| := Real.log_le_log (by norm_num) ht
    linarith
  linarith

/-- Exact Euler-reflection norm bound on `Re(s) = 1`:
    `‖Γ(1 - i t)‖² ≤ 3π |t| exp(-π |t|)` for all `|t| ≥ 5 / 2`. -/
private lemma norm_Gamma_one_sub_I_mul {t : ℝ} (ht : (5 / 2 : ℝ) ≤ |t|) :
    ‖Complex.Gamma ((1 : ℂ) - (t : ℂ) * I)‖ ^ 2 ≤
      3 * Real.pi * |t| * Real.exp (-Real.pi * |t|) := by
  have ht_ne : (t : ℂ) * I ≠ 0 := by
    intro h
    have : t = 0 := by simpa [Complex.I_ne_zero] using h
    rw [this, abs_zero] at ht; linarith
  have hrec := Complex.Gamma_add_one ((t : ℂ) * I) ht_ne
  have hrefl := Complex.Gamma_mul_Gamma_one_sub ((t : ℂ) * I)
  have hconj : Complex.Gamma ((t : ℂ) * I + 1) = starRingEnd ℂ (Complex.Gamma ((1 : ℂ) - (t : ℂ) * I)) := by
    rw [← Complex.Gamma_conj]
    congr 1
    apply Complex.ext
    · simp
    · simp
  have hprod : Complex.Gamma ((t : ℂ) * I + 1) * Complex.Gamma ((1 : ℂ) - (t : ℂ) * I) =
      ((t : ℂ) * I) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * I))) := by
    rw [hrec, mul_assoc, hrefl]
  have hnorm_lhs : ‖Complex.Gamma ((t : ℂ) * I + 1) * Complex.Gamma ((1 : ℂ) - (t : ℂ) * I)‖ =
      ‖Complex.Gamma ((1 : ℂ) - (t : ℂ) * I)‖ ^ 2 := by
    rw [hconj, norm_mul, ← Complex.star_def, norm_star, sq]
  have hsin_eq : Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * I)) =
      I * (((Real.exp (Real.pi * t) - Real.exp (-(Real.pi * t))) / 2 : ℝ) : ℂ) := by
    rw [Complex.sin]
    have harg1 : (Real.pi : ℂ) * ((t : ℂ) * I) * I = ((-(Real.pi * t) : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    have harg2 : -((Real.pi : ℂ) * ((t : ℂ) * I)) * I = (((Real.pi * t) : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [harg1, harg2, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    have hI2 : (2 : ℂ) * I ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [hI2]
    push_cast
    ring_nf
  have hsinh_ge : Real.exp (Real.pi * |t|) / 3 ≤
      |(Real.exp (Real.pi * t) - Real.exp (-(Real.pi * t))) / 2| := by
    have hpi_gt : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have h2pit : (2 : ℝ) ≤ 2 * Real.pi * |t| := by nlinarith
    have hexp_ge3 : (3 : ℝ) ≤ Real.exp (2 * Real.pi * |t|) := by
      linarith [Real.add_one_le_exp (2 * Real.pi * |t|)]
    have h1 : Real.exp (Real.pi * |t|) / 3 ≤ (Real.exp (Real.pi * |t|) - Real.exp (-(Real.pi * |t|))) / 2 := by
      have hmul : (3 : ℝ) * Real.exp (-(Real.pi * |t|)) ≤ Real.exp (Real.pi * |t|) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have : Real.exp (Real.pi * |t|) * Real.exp (Real.pi * |t|) = Real.exp (2 * Real.pi * |t|) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      linarith
    rcases le_or_gt 0 t with htp | htn
    · rw [abs_of_nonneg htp] at h1 ⊢
      have hpos : 0 ≤ (Real.exp (Real.pi * t) - Real.exp (-(Real.pi * t))) / 2 := by
        linarith [Real.exp_pos (Real.pi * t)]
      rw [abs_of_nonneg hpos]; exact h1
    · rw [abs_of_neg htn, mul_neg] at h1 ⊢
      have hneg : (Real.exp (Real.pi * t) - Real.exp (-(Real.pi * t))) / 2 =
          -((Real.exp (-(Real.pi * t)) - Real.exp (Real.pi * t)) / 2) := by ring
      rw [hneg, abs_neg]
      have hpos : 0 ≤ (Real.exp (-(Real.pi * t)) - Real.exp (Real.pi * t)) / 2 := by
        have : Real.exp (Real.pi * t) ≤ Real.exp (-(Real.pi * t)) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
        linarith
      rw [abs_of_nonneg hpos]
      simpa [neg_neg] using h1
  have hsinh_pos : 0 < |(Real.exp (Real.pi * t) - Real.exp (-(Real.pi * t))) / 2| :=
    lt_of_lt_of_le (by positivity) hsinh_ge
  have hnorm_rhs : ‖((t : ℂ) * I) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * I)))‖ =
      |t| * (Real.pi / |(Real.exp (Real.pi * t) - Real.exp (-(Real.pi * t))) / 2|) := by
    rw [hsin_eq, norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Complex.norm_I, mul_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hsq : ‖Complex.Gamma ((1 : ℂ) - (t : ℂ) * I)‖ ^ 2 =
      |t| * (Real.pi / |(Real.exp (Real.pi * t) - Real.exp (-(Real.pi * t))) / 2|) := by
    rw [← hnorm_lhs, hprod, hnorm_rhs]
  rw [hsq]
  have hexp_pos3 : 0 < Real.exp (Real.pi * |t|) / 3 := by positivity
  calc |t| * (Real.pi / |(Real.exp (Real.pi * t) - Real.exp (-(Real.pi * t))) / 2|)
      ≤ |t| * (Real.pi / (Real.exp (Real.pi * |t|) / 3)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left Real.pi_pos.le hexp_pos3 hsinh_ge) (abs_nonneg t)
    _ = 3 * Real.pi * |t| * Real.exp (-Real.pi * |t|) := by
        rw [show -Real.pi * |t| = -(Real.pi * |t|) by ring, Real.exp_neg]
        field_simp [(Real.exp_pos (Real.pi * |t|)).ne']

/-- Sub-linear bound on the imaginary axis: `‖ζ(i t)‖ ≤ 4 * √|t| * log |t|` for all `|t| ≥ 5 / 2`. -/
private lemma norm_riemannZeta_imag_axis {t : ℝ} (ht : (5 / 2 : ℝ) ≤ |t|) :
    ‖riemannZeta ((t : ℂ) * I)‖ ≤ 4 * Real.sqrt |t| * Real.log |t| := by
  set z : ℂ := (t : ℂ) * I
  have hz_im : z.im ≠ 0 := by
    have : z.im = t := by simp [z]
    rw [this]; intro h; rw [h, abs_zero] at ht; linarith
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity [Real.pi_pos]
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2pi_pos.ne'
    push_cast at this; exact this
  have hw_ne_neg : ∀ n : ℕ, 1 - z ≠ -(n : ℂ) := by
    intro n h; have := congrArg Complex.im h; simp [z] at this; exact hz_im (by simp [z, this])
  have hw_ne_one : 1 - z ≠ 1 := fun h => by
    have := congrArg Complex.im h; simp [z] at this; exact hz_im (by simp [z, this])
  have hfe := riemannZeta_one_sub hw_ne_neg hw_ne_one
  rw [sub_sub_cancel, show -(1 - z) = z - 1 by ring] at hfe
  have hlog : Complex.log (2 * (Real.pi : ℂ)) = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
    have hcast : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ← Complex.ofReal_log h2pi_pos.le]
  rw [hfe, Complex.cpow_def_of_ne_zero h2pi_ne, hlog]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  have hfac1 : ‖Complex.exp (((Real.log (2 * Real.pi) : ℝ) : ℂ) * (z - 1))‖ = 1 / (2 * Real.pi) := by
    rw [Complex.norm_exp]
    have hre : (((Real.log (2 * Real.pi) : ℝ) : ℂ) * (z - 1)).re = -Real.log (2 * Real.pi) := by
      simp [z]
    rw [hre, Real.exp_neg, Real.exp_log h2pi_pos, one_div]
  have hfac2 : ‖Complex.Gamma (1 - z)‖ ≤
      Real.sqrt (3 * Real.pi) * Real.sqrt |t| * Real.exp (-(Real.pi * |t| / 2)) := by
    have hsq := norm_Gamma_one_sub_I_mul ht
    have hrhs_sq : (Real.sqrt (3 * Real.pi) * Real.sqrt |t| * Real.exp (-(Real.pi * |t| / 2))) ^ 2 =
        3 * Real.pi * |t| * Real.exp (-Real.pi * |t|) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (abs_nonneg t),
        ← Real.exp_natCast_mul]
      push_cast; congr 1; ring_nf
    nlinarith [norm_nonneg (Complex.Gamma (1 - z)),
      show (0 : ℝ) ≤ Real.sqrt (3 * Real.pi) * Real.sqrt |t| * Real.exp (-(Real.pi * |t| / 2)) by positivity]
  have hfac3 : ‖Complex.cos ((Real.pi : ℂ) * (1 - z) / 2)‖ ≤ Real.exp (Real.pi * |t| / 2) := by
    rw [Complex.cos, norm_div, Complex.norm_ofNat]
    have hre1 : ((Real.pi : ℂ) * (1 - z) / 2 * I).re = Real.pi * t / 2 := by
      dsimp [z]; simp; ring
    have hre2 : (-((Real.pi : ℂ) * (1 - z) / 2) * I).re = -(Real.pi * t / 2) := by
      dsimp [z]; simp; ring
    have he1 : ‖Complex.exp ((Real.pi : ℂ) * (1 - z) / 2 * I)‖ ≤ Real.exp (Real.pi * |t| / 2) := by
      rw [Complex.norm_exp, hre1]
      exact Real.exp_le_exp.mpr (by nlinarith [le_abs_self t, Real.pi_pos])
    have he2 : ‖Complex.exp (-((Real.pi : ℂ) * (1 - z) / 2) * I)‖ ≤ Real.exp (Real.pi * |t| / 2) := by
      rw [Complex.norm_exp, hre2]
      exact Real.exp_le_exp.mpr (by nlinarith [neg_le_abs t, Real.pi_pos])
    have htri := norm_add_le (Complex.exp ((Real.pi : ℂ) * (1 - z) / 2 * I))
      (Complex.exp (-((Real.pi : ℂ) * (1 - z) / 2) * I))
    linarith
  have hfac4 : ‖riemannZeta (1 - z)‖ ≤ 4 * Real.log |t| := norm_riemannZeta_one_line ht
  have hsqrt3pi_le : Real.sqrt (3 * Real.pi) ≤ Real.pi := by
    have hpi_gt : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have hsq : Real.sqrt (3 * Real.pi) ^ 2 ≤ Real.pi ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; nlinarith
    nlinarith [Real.sqrt_nonneg (3 * Real.pi), Real.pi_pos]
  rw [hfac1]
  have hprod12 :
      2 * (1 / (2 * Real.pi)) * ‖Complex.Gamma (1 - z)‖ ≤
        Real.sqrt |t| * Real.exp (-(Real.pi * |t| / 2)) := by
    calc 2 * (1 / (2 * Real.pi)) * ‖Complex.Gamma (1 - z)‖
        ≤ 2 * (1 / (2 * Real.pi)) *
            (Real.sqrt (3 * Real.pi) * Real.sqrt |t| * Real.exp (-(Real.pi * |t| / 2))) :=
          mul_le_mul_of_nonneg_left hfac2 (by positivity)
      _ = (Real.sqrt (3 * Real.pi) / Real.pi) * (Real.sqrt |t| * Real.exp (-(Real.pi * |t| / 2))) := by
          field_simp [Real.pi_pos.ne']
      _ ≤ 1 * (Real.sqrt |t| * Real.exp (-(Real.pi * |t| / 2))) :=
          mul_le_mul_of_nonneg_right ((div_le_one Real.pi_pos).mpr hsqrt3pi_le) (by positivity)
      _ = Real.sqrt |t| * Real.exp (-(Real.pi * |t| / 2)) := one_mul _
  have hprod123 :
      2 * (1 / (2 * Real.pi)) * ‖Complex.Gamma (1 - z)‖ *
          ‖Complex.cos ((Real.pi : ℂ) * (1 - z) / 2)‖ ≤
        Real.sqrt |t| := by
    calc 2 * (1 / (2 * Real.pi)) * ‖Complex.Gamma (1 - z)‖ *
            ‖Complex.cos ((Real.pi : ℂ) * (1 - z) / 2)‖
        ≤ (Real.sqrt |t| * Real.exp (-(Real.pi * |t| / 2))) * Real.exp (Real.pi * |t| / 2) :=
          mul_le_mul hprod12 hfac3 (norm_nonneg _) (by positivity)
      _ = Real.sqrt |t| := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  calc 2 * (1 / (2 * Real.pi)) * ‖Complex.Gamma (1 - z)‖ *
          ‖Complex.cos ((Real.pi : ℂ) * (1 - z) / 2)‖ * ‖riemannZeta (1 - z)‖
      ≤ Real.sqrt |t| * (4 * Real.log |t|) :=
        mul_le_mul hprod123 hfac4 (norm_nonneg _) (by positivity)
    _ = 4 * Real.sqrt |t| * Real.log |t| := by ring

/-- Elementary exponential-damping bound `T * √T * exp(-T / 4) ≤ 6` for all `T > 0`. -/
private lemma mul_sqrt_mul_exp_neg_div_four_le_six {T : ℝ} (hT : 0 < T) :
    T * Real.sqrt T * Real.exp (-(T / 4)) ≤ 6 := by
  have hT12 : 0 ≤ T / 12 := by linarith
  have hsq : Real.sqrt (T / 12) ^ 2 = T / 12 := Real.sq_sqrt hT12
  have hamgm : 2 * Real.sqrt (T / 12) ≤ 1 + T / 12 := by
    nlinarith [sq_nonneg (1 - Real.sqrt (T / 12)), hsq]
  have hexp1 : 1 + T / 12 ≤ Real.exp (T / 12) := by linarith [Real.add_one_le_exp (T / 12)]
  have hcube : (2 * Real.sqrt (T / 12)) ^ 3 ≤ (Real.exp (T / 12)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (le_trans hamgm hexp1) 3
  have hexp3 : (Real.exp (T / 12)) ^ 3 = Real.exp (T / 4) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [hexp3] at hcube
  have h12 : Real.sqrt (T / 12) = Real.sqrt T / Real.sqrt 12 := Real.sqrt_div hT.le 12
  have hsq12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hs12_pos : 0 < Real.sqrt 12 := Real.sqrt_pos.mpr (by norm_num)
  have hs12_le : Real.sqrt 12 ≤ 4 := by
    have : Real.sqrt 12 ^ 2 ≤ 4 ^ 2 := by rw [hsq12]; norm_num
    nlinarith [hs12_pos]
  have hcube_eq : (2 * Real.sqrt (T / 12)) ^ 3 = 8 * (T / 12) * (Real.sqrt T / Real.sqrt 12) := by
    have : (2 * Real.sqrt (T / 12)) ^ 3 = 8 * Real.sqrt (T / 12) ^ 2 * Real.sqrt (T / 12) := by ring
    rw [this, hsq, h12]
  rw [hcube_eq] at hcube
  have hmul : 8 * (T / 12) * Real.sqrt T ≤ Real.exp (T / 4) * Real.sqrt 12 := by
    exact (div_le_iff₀ hs12_pos).mp (by
      calc (8 * (T / 12) * Real.sqrt T) / Real.sqrt 12
          = 8 * (T / 12) * (Real.sqrt T / Real.sqrt 12) := by ring
        _ ≤ Real.exp (T / 4) := hcube)
  have hbound : T * Real.sqrt T ≤ 6 * Real.exp (T / 4) := by
    have h1 : Real.exp (T / 4) * Real.sqrt 12 ≤ Real.exp (T / 4) * 4 :=
      mul_le_mul_of_nonneg_left hs12_le (Real.exp_pos _).le
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- Lindelöf-tilted Gaussian-damped Maximum Modulus Principle on `[0, 1] × [T / 2, 3T / 2]`:
    `‖ζ(w)‖ * exp((w.re - 1) * (log T / 2)) ≤ 36 * log T` for `0 ≤ w.re ≤ 1`, `|w.im - T| ≤ 2`, `T ≥ 5`. -/
private lemma norm_riemannZeta_strip01_tilted_bound {T : ℝ} {w : ℂ}
    (hT : 5 ≤ T) (hw_re0 : (0 : ℝ) ≤ w.re) (hw_re1 : w.re ≤ 1) (hw_im : |w.im - T| ≤ 2) :
    ‖riemannZeta w‖ * Real.exp ((w.re - 1) * (Real.log T / 2)) ≤ 36 * Real.log T := by
  have hT_pos : (0 : ℝ) < T := by linarith
  have he_ub : Real.exp 1 ≤ (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlogT_ge : (3 / 2 : ℝ) ≤ Real.log T := by
    have hpow : (Real.exp 1) ^ 3 ≤ (5 : ℝ) ^ 2 := by
      calc (Real.exp 1) ^ 3 ≤ (272 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he_ub 3
        _ ≤ (5 : ℝ) ^ 2 := by norm_num
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow, Real.log_exp] at hlog
    push_cast at hlog
    have hmono : Real.log (5 : ℝ) ≤ Real.log T := Real.log_le_log (by norm_num) hT
    linarith
  have hexp15 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
    have h5 : (Real.exp (1 / 5 : ℝ)) ^ 5 ≤ (5 / 4 : ℝ) ^ 5 := by
      rw [← Real.exp_natCast_mul]
      calc Real.exp ((5 : ℕ) * (1 / 5 : ℝ)) = Real.exp 1 := by congr 1; norm_num
        _ ≤ (272 / 100 : ℝ) := he_ub
        _ ≤ (5 / 4 : ℝ) ^ 5 := by norm_num
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 5 ≠ 0)
    linarith
  have hexp45 : Real.exp (4 / 5 : ℝ) ≤ 9 / 4 := by
    have h5 : (Real.exp (4 / 5 : ℝ)) ^ 5 ≤ (9 / 4 : ℝ) ^ 5 := by
      rw [← Real.exp_natCast_mul]
      calc Real.exp ((5 : ℕ) * (4 / 5 : ℝ)) = (Real.exp 1) ^ 4 := by
            rw [← Real.exp_natCast_mul]; congr 1; norm_num
        _ ≤ (272 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he_ub 4
        _ ≤ (9 / 4 : ℝ) ^ 5 := by norm_num
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 5 ≠ 0)
    linarith
  let U : Set ℂ := {z : ℂ | (0 : ℝ) < z.re ∧ z.re < 1 ∧ T / 2 < z.im ∧ z.im < 3 * T / 2}
  let K : Set ℂ := {z : ℂ | (0 : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ T / 2 ≤ z.im ∧ z.im ≤ 3 * T / 2}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : ℂ | (0 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
    have h3 : IsOpen {z : ℂ | T / 2 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have h4 : IsOpen {z : ℂ | z.im < 3 * T / 2} := isOpen_lt Complex.continuous_im continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {z : ℂ | (0 : ℝ) ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
    have h2 : IsClosed {z : ℂ | z.re ≤ 1} := isClosed_le Complex.continuous_re continuous_const
    have h3 : IsClosed {z : ℂ | T / 2 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
    have h4 : IsClosed {z : ℂ | z.im ≤ 3 * T / 2} := isClosed_le Complex.continuous_im continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hU_sub_K : U ⊆ K := fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩
  have hcl_sub_K : closure U ⊆ K := closure_minimal hU_sub_K hK_closed
  have hU_bdd : Bornology.IsBounded U := by
    refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 3 * T / 2 + 3)).subset (fun z hz => ?_)
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖z‖ ^ 2 < (3 * T / 2 + 3) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
    nlinarith [norm_nonneg z]
  let g : ℂ → ℂ := fun z =>
    riemannZeta z * Complex.exp ((z - 1) * ((Real.log T / 2 : ℝ) : ℂ)) *
      Complex.exp ((z - (T : ℂ) * I) ^ 2 / (T : ℂ))
  have hg_diff_K : ∀ z ∈ K, DifferentiableAt ℂ g z := by
    intro z hz
    have hne1 : z ≠ 1 := by
      intro h; subst h; have h1 := hz.2.2.1; simp at h1; linarith
    have hd1 : DifferentiableAt ℂ riemannZeta z := differentiableAt_riemannZeta hne1
    have hd2 : DifferentiableAt ℂ (fun u : ℂ => Complex.exp ((u - 1) * ((Real.log T / 2 : ℝ) : ℂ))) z :=
      ((differentiableAt_id.sub (differentiableAt_const _)).mul_const _).cexp
    have hd3 : DifferentiableAt ℂ (fun u : ℂ => Complex.exp ((u - (T : ℂ) * I) ^ 2 / (T : ℂ))) z :=
      ((((differentiableAt_id.sub (differentiableAt_const _)).pow 2).div_const (T : ℂ)).cexp)
    exact (hd1.mul hd2).mul hd3
  have hg_dc : DiffContOnCl ℂ g U :=
    ⟨fun z hz => (hg_diff_K z (hU_sub_K hz)).differentiableWithinAt,
     fun z hz => (hg_diff_K z (hcl_sub_K hz)).continuousAt.continuousWithinAt⟩
  have hre_tilt : ∀ z : ℂ,
      ((z - 1) * ((Real.log T / 2 : ℝ) : ℂ)).re = (z.re - 1) * (Real.log T / 2) := by
    intro z; rw [Complex.mul_re]; simp
  have hre_quad : ∀ z : ℂ,
      (((z - (T : ℂ) * I) ^ 2 / (T : ℂ)).re) = (z.re ^ 2 - (z.im - T) ^ 2) / T := by
    intro z
    have hdiv : ((z - (T : ℂ) * I) ^ 2 / (T : ℂ)).re = ((z - (T : ℂ) * I) ^ 2).re / T := by simp
    rw [hdiv, sq, Complex.mul_re]
    simp; ring
  have hg_norm : ∀ z : ℂ,
      ‖g z‖ = ‖riemannZeta z‖ * Real.exp ((z.re - 1) * (Real.log T / 2)) *
        Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T) := by
    intro z
    dsimp [g]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, hre_tilt, hre_quad]
  have hfr : ∀ z ∈ frontier U, ‖g z‖ ≤ 16 * Real.log T := by
    intro z hz
    have hzK : z ∈ K := hcl_sub_K hz.1
    have hz_notU : z ∉ U := by simpa [hU_open.interior_eq] using hz.2
    have hedge : z.re = 0 ∨ z.re = 1 ∨ z.im = T / 2 ∨ z.im = 3 * T / 2 := by
      by_contra hall; push Not at hall
      exact hz_notU ⟨lt_of_le_of_ne hzK.1 (Ne.symm hall.1),
        lt_of_le_of_ne hzK.2.1 hall.2.1,
        lt_of_le_of_ne hzK.2.2.1 (Ne.symm hall.2.2.1),
        lt_of_le_of_ne hzK.2.2.2 hall.2.2.2⟩
    rw [hg_norm z]
    have htilt_le1 : Real.exp ((z.re - 1) * (Real.log T / 2)) ≤ 1 := by
      have harg : (z.re - 1) * (Real.log T / 2) ≤ 0 := by nlinarith [hzK.2.1, hlogT_ge]
      exact le_trans (Real.exp_le_exp.mpr harg) (by simp)
    rcases hedge with hleft | hright | hbot | htop
    · -- Left edge: `z.re = 0`, `‖ζ(z)‖ ≤ 10 √T log T`, `tilt = 1 / √T`, `quad ≤ 1`
      have hz_eq : z = (z.im : ℂ) * I := by
        apply Complex.ext
        · simp [hleft]
        · simp
      have hzim_pos : 0 < z.im := by linarith [hzK.2.2.1]
      have hzim_abs : |z.im| = z.im := abs_of_pos hzim_pos
      have hsqrt32 : Real.sqrt (3 / 2 : ℝ) ≤ 5 / 4 := by
        have : Real.sqrt (3 / 2 : ℝ) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg (3 / 2 : ℝ)]
      have hsqrt_le : Real.sqrt z.im ≤ (5 / 4 : ℝ) * Real.sqrt T := by
        calc Real.sqrt z.im ≤ Real.sqrt ((3 / 2 : ℝ) * T) :=
              Real.sqrt_le_sqrt (by linarith [hzK.2.2.2])
          _ = Real.sqrt (3 / 2 : ℝ) * Real.sqrt T := Real.sqrt_mul (by norm_num) _
          _ ≤ (5 / 4 : ℝ) * Real.sqrt T :=
              mul_le_mul_of_nonneg_right hsqrt32 (Real.sqrt_nonneg T)
      have hlog_le : Real.log z.im ≤ 2 * Real.log T := by
        have hlog32 : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        calc Real.log z.im ≤ Real.log ((3 / 2 : ℝ) * T) :=
              Real.log_le_log hzim_pos (by linarith [hzK.2.2.2])
          _ = Real.log (3 / 2 : ℝ) + Real.log T := Real.log_mul (by norm_num) hT_pos.ne'
          _ ≤ 2 * Real.log T := by linarith
      have hzeta_le : ‖riemannZeta z‖ ≤ 10 * Real.sqrt T * Real.log T := by
        rw [hz_eq]
        have h1 := norm_riemannZeta_imag_axis (t := z.im) (by rw [hzim_abs]; linarith [hzK.2.2.1])
        rw [hzim_abs] at h1
        have h2 : 4 * Real.sqrt z.im * Real.log z.im ≤
            4 * ((5 / 4 : ℝ) * Real.sqrt T) * (2 * Real.log T) := by
          have hlog_nn : 0 ≤ Real.log z.im := Real.log_nonneg (by linarith [hzK.2.2.1])
          have hmul := mul_le_mul hsqrt_le hlog_le hlog_nn (by positivity)
          linarith
        linarith
      have htilt_eq : Real.exp ((z.re - 1) * (Real.log T / 2)) = (Real.sqrt T)⁻¹ := by
        have hlog_sqrt : Real.log (Real.sqrt T) = Real.log T / 2 := by
          have hsq := congrArg Real.log (Real.sq_sqrt hT_pos.le)
          rw [Real.log_pow] at hsq; push_cast at hsq; linarith
        rw [hleft, show ((0 : ℝ) - 1) * (Real.log T / 2) = -Real.log (Real.sqrt T) by linarith,
          Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr hT_pos)]
      have hquad_le : Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T) ≤ 1 := by
        rw [hleft, zero_pow (by norm_num : 2 ≠ 0), zero_sub]
        have harg : -((z.im - T) ^ 2) / T ≤ 0 := by
          rw [div_le_iff₀ hT_pos]; nlinarith [sq_nonneg (z.im - T)]
        exact le_trans (Real.exp_le_exp.mpr harg) (by simp)
      have hprod1 : ‖riemannZeta z‖ * Real.exp ((z.re - 1) * (Real.log T / 2)) ≤ 10 * Real.log T := by
        rw [htilt_eq]
        have hsqpos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
        calc ‖riemannZeta z‖ * (Real.sqrt T)⁻¹
            ≤ (10 * Real.sqrt T * Real.log T) * (Real.sqrt T)⁻¹ :=
              mul_le_mul_of_nonneg_right hzeta_le (by positivity)
          _ = 10 * Real.log T := by field_simp [hsqpos.ne']
      calc ‖riemannZeta z‖ * Real.exp ((z.re - 1) * (Real.log T / 2)) *
              Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T)
          ≤ (10 * Real.log T) * 1 := mul_le_mul hprod1 hquad_le (Real.exp_pos _).le (by positivity)
        _ ≤ 16 * Real.log T := by linarith
    · -- Right edge: `z.re = 1`, `‖ζ(z)‖ ≤ 8 log T`, `tilt = 1`, `quad ≤ 5 / 4`
      have hzim_pos : 0 < z.im := by linarith [hzK.2.2.1]
      have hz_eq : z = 1 - ((-z.im : ℝ) : ℂ) * I := by
        apply Complex.ext
        · simp [hright]
        · simp
      have hlog_le : Real.log z.im ≤ 2 * Real.log T := by
        have hlog32 : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        calc Real.log z.im ≤ Real.log ((3 / 2 : ℝ) * T) :=
              Real.log_le_log hzim_pos (by linarith [hzK.2.2.2])
          _ = Real.log (3 / 2 : ℝ) + Real.log T := Real.log_mul (by norm_num) hT_pos.ne'
          _ ≤ 2 * Real.log T := by linarith
      have hzeta_le : ‖riemannZeta z‖ ≤ 8 * Real.log T := by
        rw [hz_eq]
        have h1 := norm_riemannZeta_one_line (t := -z.im)
          (by rw [abs_neg, abs_of_pos hzim_pos]; linarith [hzK.2.2.1])
        rw [abs_neg, abs_of_pos hzim_pos] at h1
        linarith
      have htilt_eq : Real.exp ((z.re - 1) * (Real.log T / 2)) = 1 := by
        rw [hright]; simp
      have hquad_le : Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T) ≤ 5 / 4 := by
        have harg : (z.re ^ 2 - (z.im - T) ^ 2) / T ≤ 1 / 5 := by
          rw [hright, div_le_iff₀ hT_pos]; nlinarith [sq_nonneg (z.im - T)]
        exact le_trans (Real.exp_le_exp.mpr harg) hexp15
      rw [htilt_eq, mul_one]
      calc ‖riemannZeta z‖ * Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T)
          ≤ (8 * Real.log T) * (5 / 4) := mul_le_mul hzeta_le hquad_le (Real.exp_pos _).le (by positivity)
        _ ≤ 16 * Real.log T := by linarith
    · -- Bottom edge: `z.im = T / 2`, damped by `T * √T * exp(-T / 4) ≤ 6`
      have hnorm_z : ‖z‖ ≤ T + 4 := by
        have hsq : ‖z‖ ^ 2 ≤ (T + 4) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hbot]
          nlinarith [hzK.1, hzK.2.1]
        nlinarith [norm_nonneg z]
      have hzeta_le : ‖riemannZeta z‖ ≤ (161 / 100 : ℝ) * (T * Real.sqrt T) :=
        norm_riemannZeta_strip_sqrt_bound hT (by linarith [hzK.1])
          (by rw [hbot, abs_of_pos (by linarith)]) hnorm_z
      have hT_exp := mul_sqrt_mul_exp_neg_div_four_le_six hT_pos
      have hquad_le : Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T) ≤ (5 / 4 : ℝ) * Real.exp (-(T / 4)) := by
        have harg : (z.re ^ 2 - (z.im - T) ^ 2) / T ≤ 1 / 5 + -(T / 4) := by
          rw [hbot, div_le_iff₀ hT_pos]; nlinarith [hzK.1, hzK.2.1]
        calc Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T)
            ≤ Real.exp (1 / 5 + -(T / 4)) := Real.exp_le_exp.mpr harg
          _ = Real.exp (1 / 5 : ℝ) * Real.exp (-(T / 4)) := Real.exp_add _ _
          _ ≤ (5 / 4 : ℝ) * Real.exp (-(T / 4)) :=
              mul_le_mul_of_nonneg_right hexp15 (Real.exp_pos _).le
      have hprod1 : ‖riemannZeta z‖ * Real.exp ((z.re - 1) * (Real.log T / 2)) ≤
          (161 / 100 : ℝ) * (T * Real.sqrt T) := by
        calc ‖riemannZeta z‖ * Real.exp ((z.re - 1) * (Real.log T / 2))
            ≤ ((161 / 100 : ℝ) * (T * Real.sqrt T)) * 1 :=
              mul_le_mul hzeta_le htilt_le1 (Real.exp_pos _).le (by positivity)
          _ = (161 / 100 : ℝ) * (T * Real.sqrt T) := mul_one _
      calc ‖riemannZeta z‖ * Real.exp ((z.re - 1) * (Real.log T / 2)) *
              Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T)
          ≤ ((161 / 100 : ℝ) * (T * Real.sqrt T)) * ((5 / 4 : ℝ) * Real.exp (-(T / 4))) :=
            mul_le_mul hprod1 hquad_le (Real.exp_pos _).le (by positivity)
        _ = (161 / 100 : ℝ) * (5 / 4 : ℝ) * (T * Real.sqrt T * Real.exp (-(T / 4))) := by ring
        _ ≤ (161 / 100 : ℝ) * (5 / 4 : ℝ) * 6 :=
            mul_le_mul_of_nonneg_left hT_exp (by positivity)
        _ ≤ 16 * Real.log T := by linarith
    · -- Top edge: `z.im = 3 * T / 2`, damped by `T * √T * exp(-T / 4) ≤ 6`
      set T' : ℝ := 3 * T / 2
      have hT' : 5 ≤ T' := by dsimp [T']; linarith
      have hnorm_z : ‖z‖ ≤ T' + 4 := by
        have hsq : ‖z‖ ^ 2 ≤ (T' + 4) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, htop]
          dsimp [T']; nlinarith [hzK.1, hzK.2.1]
        nlinarith [norm_nonneg z]
      have hzeta_le' : ‖riemannZeta z‖ ≤ (161 / 100 : ℝ) * (T' * Real.sqrt T') :=
        norm_riemannZeta_strip_sqrt_bound hT' (by linarith [hzK.1])
          (by rw [htop, abs_of_pos (by linarith)]; dsimp [T']; linarith) hnorm_z
      have hsqrt32 : Real.sqrt (3 / 2 : ℝ) ≤ 5 / 4 := by
        have : (Real.sqrt (3 / 2 : ℝ)) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg (3 / 2 : ℝ)]
      have hzeta_le : ‖riemannZeta z‖ ≤ 31 / 10 * (T * Real.sqrt T) := by
        have hT'_sqrt : Real.sqrt T' = Real.sqrt (3 / 2 : ℝ) * Real.sqrt T := by
          dsimp [T']; rw [show 3 * T / 2 = (3 / 2 : ℝ) * T by ring, Real.sqrt_mul (by norm_num)]
        rw [hT'_sqrt] at hzeta_le'
        have h1 : (161 / 100 : ℝ) * (T' * (Real.sqrt (3 / 2 : ℝ) * Real.sqrt T)) ≤
            (161 / 100 : ℝ) * ((3 * T / 2) * ((5 / 4 : ℝ) * Real.sqrt T)) := by
          dsimp [T']
          have hnn : (0 : ℝ) ≤ (161 / 100 : ℝ) * (3 * T / 2) * Real.sqrt T := by positivity
          nlinarith [hsqrt32, hnn]
        have hTsqrt_nn : (0 : ℝ) ≤ T * Real.sqrt T := by positivity
        linarith only [hzeta_le', h1, hTsqrt_nn]
      have hT_exp := mul_sqrt_mul_exp_neg_div_four_le_six hT_pos
      have hquad_le : Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T) ≤ (5 / 4 : ℝ) * Real.exp (-(T / 4)) := by
        have harg : (z.re ^ 2 - (z.im - T) ^ 2) / T ≤ 1 / 5 + -(T / 4) := by
          rw [htop, div_le_iff₀ hT_pos]; dsimp [T']; nlinarith [hzK.1, hzK.2.1]
        calc Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T)
            ≤ Real.exp (1 / 5 + -(T / 4)) := Real.exp_le_exp.mpr harg
          _ = Real.exp (1 / 5 : ℝ) * Real.exp (-(T / 4)) := Real.exp_add _ _
          _ ≤ (5 / 4 : ℝ) * Real.exp (-(T / 4)) :=
              mul_le_mul_of_nonneg_right hexp15 (Real.exp_pos _).le
      have hprod1 : ‖riemannZeta z‖ * Real.exp ((z.re - 1) * (Real.log T / 2)) ≤
          (31 / 10 : ℝ) * (T * Real.sqrt T) := by
        calc ‖riemannZeta z‖ * Real.exp ((z.re - 1) * (Real.log T / 2))
            ≤ ((31 / 10 : ℝ) * (T * Real.sqrt T)) * 1 :=
              mul_le_mul hzeta_le htilt_le1 (Real.exp_pos _).le (by positivity)
          _ = (31 / 10 : ℝ) * (T * Real.sqrt T) := mul_one _
      calc ‖riemannZeta z‖ * Real.exp ((z.re - 1) * (Real.log T / 2)) *
              Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T)
          ≤ ((31 / 10 : ℝ) * (T * Real.sqrt T)) * ((5 / 4 : ℝ) * Real.exp (-(T / 4))) :=
            mul_le_mul hprod1 hquad_le (Real.exp_pos _).le (by positivity)
        _ = (31 / 10 : ℝ) * (5 / 4 : ℝ) * (T * Real.sqrt T * Real.exp (-(T / 4))) := by ring
        _ ≤ (31 / 10 : ℝ) * (5 / 4 : ℝ) * 6 :=
            mul_le_mul_of_nonneg_left hT_exp (by positivity)
        _ ≤ 16 * Real.log T := by linarith
  have hw_cl : w ∈ closure U := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set δ : ℝ := min (ε / 2) (1 / 4)
    have hδ_pos : 0 < δ := by positivity
    let w' : ℂ := ⟨if w.re ≤ 0 then δ else if 1 ≤ w.re then 1 - δ else w.re,
                   if w.im ≤ T / 2 then T / 2 + δ else if 3 * T / 2 ≤ w.im then 3 * T / 2 - δ else w.im⟩
    refine ⟨w', ?_, ?_⟩
    · have him_lo : T / 2 ≤ w.im := by linarith [(abs_le.mp hw_im).1]
      have him_hi : w.im ≤ 3 * T / 2 := by linarith [(abs_le.mp hw_im).2]
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [w']; split_ifs with h1 h2 <;> linarith [min_le_right (ε / 2) (1 / 4 : ℝ)]
      · dsimp [w']; split_ifs with h1 h2 <;> linarith [min_le_right (ε / 2) (1 / 4 : ℝ)]
      · dsimp [w']; split_ifs with h1 h2 <;> linarith [min_le_right (ε / 2) (1 / 4 : ℝ)]
      · dsimp [w']; split_ifs with h1 h2 <;> linarith [min_le_right (ε / 2) (1 / 4 : ℝ)]
    · rw [Complex.dist_eq]
      have hre_diff : |w.re - w'.re| ≤ δ := by
        dsimp [w']; split_ifs with h1 h2
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
        · simp [hδ_pos.le]
      have him_diff : |w.im - w'.im| ≤ δ := by
        have him_lo : T / 2 ≤ w.im := by linarith [(abs_le.mp hw_im).1]
        have him_hi : w.im ≤ 3 * T / 2 := by linarith [(abs_le.mp hw_im).2]
        dsimp [w']; split_ifs with h1 h2
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
        · simp [hδ_pos.le]
      have hsq : ‖w - w'‖ ^ 2 < ε ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h1 : (w - w').re ^ 2 ≤ δ ^ 2 := by
          have : (w - w').re = w.re - w'.re := rfl
          rw [this]; nlinarith [abs_le.mp hre_diff]
        have h2 : (w - w').im ^ 2 ≤ δ ^ 2 := by
          have : (w - w').im = w.im - w'.im := rfl
          rw [this]; nlinarith [abs_le.mp him_diff]
        have hδ_le : δ ≤ ε / 2 := min_le_left _ _
        nlinarith
      nlinarith [norm_nonneg (w - w')]
  have hgw : ‖g w‖ ≤ 16 * Real.log T :=
    Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hg_dc hfr hw_cl
  rw [hg_norm w] at hgw
  have hinv_le : Real.exp (-((w.re ^ 2 - (w.im - T) ^ 2) / T)) ≤ 9 / 4 := by
    have harg : -((w.re ^ 2 - (w.im - T) ^ 2) / T) ≤ 4 / 5 := by
      have h1 : (w.im - T) ^ 2 ≤ 4 := by
        have := sq_le_sq' (by linarith [abs_nonneg (w.im - T)]) hw_im
        rw [sq_abs] at this
        linarith
      rw [← neg_div, div_le_iff₀ hT_pos]
      nlinarith [sq_nonneg w.re]
    exact le_trans (Real.exp_le_exp.mpr harg) hexp45
  have hcancel : ‖riemannZeta w‖ * Real.exp ((w.re - 1) * (Real.log T / 2)) =
      (‖riemannZeta w‖ * Real.exp ((w.re - 1) * (Real.log T / 2)) *
        Real.exp ((w.re ^ 2 - (w.im - T) ^ 2) / T)) *
      Real.exp (-((w.re ^ 2 - (w.im - T) ^ 2) / T)) := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hcancel]
  calc (‖riemannZeta w‖ * Real.exp ((w.re - 1) * (Real.log T / 2)) *
          Real.exp ((w.re ^ 2 - (w.im - T) ^ 2) / T)) *
          Real.exp (-((w.re ^ 2 - (w.im - T) ^ 2) / T))
      ≤ (16 * Real.log T) * (9 / 4) :=
        mul_le_mul hgw hinv_le (Real.exp_pos _).le (by positivity)
    _ = 36 * Real.log T := by ring

/-- Gaussian-damped Maximum Modulus Principle on `[1, 2] × [T / 2, 3T / 2]`:
    `‖ζ(w)‖ ≤ 63 * log T` for all `1 ≤ w.re`, `|w.im - T| ≤ 2`, `T ≥ 5`. -/
private lemma norm_riemannZeta_re_ge_one_bound {T : ℝ} {w : ℂ}
    (hT : 5 ≤ T) (hw_re1 : (1 : ℝ) ≤ w.re) (hw_im : |w.im - T| ≤ 2) :
    ‖riemannZeta w‖ ≤ 63 * Real.log T := by
  have hT_pos : (0 : ℝ) < T := by linarith
  have he_ub : Real.exp 1 ≤ (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlogT_ge : (3 / 2 : ℝ) ≤ Real.log T := by
    have hpow : (Real.exp 1) ^ 3 ≤ (5 : ℝ) ^ 2 := by
      calc (Real.exp 1) ^ 3 ≤ (272 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he_ub 3
        _ ≤ (5 : ℝ) ^ 2 := by norm_num
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow, Real.log_exp] at hlog
    push_cast at hlog
    have hmono : Real.log (5 : ℝ) ≤ Real.log T := Real.log_le_log (by norm_num) hT
    linarith
  by_cases hre2 : (2 : ℝ) ≤ w.re
  · have h3 := norm_riemannZeta_re_ge_three_halves (by linarith : (3 / 2 : ℝ) ≤ w.re)
    linarith
  push Not at hre2
  have hexp15 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
    have h5 : (Real.exp (1 / 5 : ℝ)) ^ 5 ≤ (5 / 4 : ℝ) ^ 5 := by
      rw [← Real.exp_natCast_mul]
      calc Real.exp ((5 : ℕ) * (1 / 5 : ℝ)) = Real.exp 1 := by congr 1; norm_num
        _ ≤ (272 / 100 : ℝ) := he_ub
        _ ≤ (5 / 4 : ℝ) ^ 5 := by norm_num
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 5 ≠ 0)
    linarith
  have hexp45 : Real.exp (4 / 5 : ℝ) ≤ 9 / 4 := by
    have h5 : (Real.exp (4 / 5 : ℝ)) ^ 5 ≤ (9 / 4 : ℝ) ^ 5 := by
      rw [← Real.exp_natCast_mul]
      calc Real.exp ((5 : ℕ) * (4 / 5 : ℝ)) = (Real.exp 1) ^ 4 := by
            rw [← Real.exp_natCast_mul]; congr 1; norm_num
        _ ≤ (272 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he_ub 4
        _ ≤ (9 / 4 : ℝ) ^ 5 := by norm_num
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 5 ≠ 0)
    linarith
  let U : Set ℂ := {z : ℂ | (1 : ℝ) < z.re ∧ z.re < 2 ∧ T / 2 < z.im ∧ z.im < 3 * T / 2}
  let K : Set ℂ := {z : ℂ | (1 : ℝ) ≤ z.re ∧ z.re ≤ 2 ∧ T / 2 ≤ z.im ∧ z.im ≤ 3 * T / 2}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : ℂ | (1 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {z : ℂ | z.re < 2} := isOpen_lt Complex.continuous_re continuous_const
    have h3 : IsOpen {z : ℂ | T / 2 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have h4 : IsOpen {z : ℂ | z.im < 3 * T / 2} := isOpen_lt Complex.continuous_im continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {z : ℂ | (1 : ℝ) ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
    have h2 : IsClosed {z : ℂ | z.re ≤ 2} := isClosed_le Complex.continuous_re continuous_const
    have h3 : IsClosed {z : ℂ | T / 2 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
    have h4 : IsClosed {z : ℂ | z.im ≤ 3 * T / 2} := isClosed_le Complex.continuous_im continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hU_sub_K : U ⊆ K := fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩
  have hcl_sub_K : closure U ⊆ K := closure_minimal hU_sub_K hK_closed
  have hU_bdd : Bornology.IsBounded U := by
    refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 3 * T / 2 + 3)).subset (fun z hz => ?_)
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖z‖ ^ 2 < (3 * T / 2 + 3) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
    nlinarith [norm_nonneg z]
  let g : ℂ → ℂ := fun z => riemannZeta z * Complex.exp ((z - (T : ℂ) * I) ^ 2 / (T : ℂ))
  have hg_diff_K : ∀ z ∈ K, DifferentiableAt ℂ g z := by
    intro z hz
    have hne1 : z ≠ 1 := by
      intro h; subst h; have h1 := hz.2.2.1; simp at h1; linarith
    have hd1 : DifferentiableAt ℂ riemannZeta z := differentiableAt_riemannZeta hne1
    have hd2 : DifferentiableAt ℂ (fun u : ℂ => Complex.exp ((u - (T : ℂ) * I) ^ 2 / (T : ℂ))) z :=
      ((((differentiableAt_id.sub (differentiableAt_const _)).pow 2).div_const (T : ℂ)).cexp)
    exact hd1.mul hd2
  have hg_dc : DiffContOnCl ℂ g U :=
    ⟨fun z hz => (hg_diff_K z (hU_sub_K hz)).differentiableWithinAt,
     fun z hz => (hg_diff_K z (hcl_sub_K hz)).continuousAt.continuousWithinAt⟩
  have hre_quad : ∀ z : ℂ,
      (((z - (T : ℂ) * I) ^ 2 / (T : ℂ)).re) = (z.re ^ 2 - (z.im - T) ^ 2) / T := by
    intro z
    have hdiv : ((z - (T : ℂ) * I) ^ 2 / (T : ℂ)).re = ((z - (T : ℂ) * I) ^ 2).re / T := by simp
    rw [hdiv, sq, Complex.mul_re]
    simp; ring
  have hfr : ∀ z ∈ frontier U, ‖g z‖ ≤ 28 * Real.log T := by
    intro z hz
    have hzK : z ∈ K := hcl_sub_K hz.1
    have hz_notU : z ∉ U := by simpa [hU_open.interior_eq] using hz.2
    have hedge : z.re = 1 ∨ z.re = 2 ∨ z.im = T / 2 ∨ z.im = 3 * T / 2 := by
      by_contra hall; push Not at hall
      exact hz_notU ⟨lt_of_le_of_ne hzK.1 (Ne.symm hall.1),
        lt_of_le_of_ne hzK.2.1 hall.2.1,
        lt_of_le_of_ne hzK.2.2.1 (Ne.symm hall.2.2.1),
        lt_of_le_of_ne hzK.2.2.2 hall.2.2.2⟩
    rw [show ‖g z‖ = ‖riemannZeta z‖ * Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T) by
      dsimp [g]; rw [norm_mul, Complex.norm_exp, hre_quad]]
    rcases hedge with hleft | hright | hbot | htop
    · -- Left edge: `z.re = 1`, `‖ζ(z)‖ ≤ 8 log T`, `quad ≤ 5 / 4`
      have hzim_pos : 0 < z.im := by linarith [hzK.2.2.1]
      have hz_eq : z = 1 - ((-z.im : ℝ) : ℂ) * I := by
        apply Complex.ext
        · simp [hleft]
        · simp
      have hlog_le : Real.log z.im ≤ 2 * Real.log T := by
        have hlog32 : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        calc Real.log z.im ≤ Real.log ((3 / 2 : ℝ) * T) :=
              Real.log_le_log hzim_pos (by linarith [hzK.2.2.2])
          _ = Real.log (3 / 2 : ℝ) + Real.log T := Real.log_mul (by norm_num) hT_pos.ne'
          _ ≤ 2 * Real.log T := by linarith
      have hzeta_le : ‖riemannZeta z‖ ≤ 8 * Real.log T := by
        rw [hz_eq]
        have h1 := norm_riemannZeta_one_line (t := -z.im)
          (by rw [abs_neg, abs_of_pos hzim_pos]; linarith [hzK.2.2.1])
        rw [abs_neg, abs_of_pos hzim_pos] at h1
        linarith
      have hquad_le : Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T) ≤ 5 / 4 := by
        have harg : (z.re ^ 2 - (z.im - T) ^ 2) / T ≤ 1 / 5 := by
          rw [hleft, div_le_iff₀ hT_pos]; nlinarith [sq_nonneg (z.im - T)]
        exact le_trans (Real.exp_le_exp.mpr harg) hexp15
      calc ‖riemannZeta z‖ * Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T)
          ≤ (8 * Real.log T) * (5 / 4) := mul_le_mul hzeta_le hquad_le (Real.exp_pos _).le (by positivity)
        _ ≤ 28 * Real.log T := by linarith
    · -- Right edge: `z.re = 2`, `‖ζ(z)‖ ≤ 3`, `quad ≤ 9 / 4`
      have hzeta_le : ‖riemannZeta z‖ ≤ 3 :=
        norm_riemannZeta_re_ge_three_halves (by linarith)
      have hquad_le : Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T) ≤ 9 / 4 := by
        have harg : (z.re ^ 2 - (z.im - T) ^ 2) / T ≤ 4 / 5 := by
          rw [hright, div_le_iff₀ hT_pos]; nlinarith [sq_nonneg (z.im - T)]
        exact le_trans (Real.exp_le_exp.mpr harg) hexp45
      calc ‖riemannZeta z‖ * Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T)
          ≤ 3 * (9 / 4) := mul_le_mul hzeta_le hquad_le (Real.exp_pos _).le (by positivity)
        _ ≤ 28 * Real.log T := by linarith
    · -- Bottom edge: `z.im = T / 2`
      have hnorm_z : ‖z‖ ≤ T + 4 := by
        have hsq : ‖z‖ ^ 2 ≤ (T + 4) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hbot]
          nlinarith [hzK.1, hzK.2.1]
        nlinarith [norm_nonneg z]
      have hzeta_le : ‖riemannZeta z‖ ≤ (161 / 100 : ℝ) * (T * Real.sqrt T) :=
        norm_riemannZeta_strip_sqrt_bound hT (by linarith [hzK.1])
          (by rw [hbot, abs_of_pos (by linarith)]) hnorm_z
      have hT_exp := mul_sqrt_mul_exp_neg_div_four_le_six hT_pos
      have hquad_le : Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T) ≤ (9 / 4 : ℝ) * Real.exp (-(T / 4)) := by
        have harg : (z.re ^ 2 - (z.im - T) ^ 2) / T ≤ 4 / 5 + -(T / 4) := by
          rw [hbot, div_le_iff₀ hT_pos]; nlinarith [hzK.1, hzK.2.1]
        calc Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T)
            ≤ Real.exp (4 / 5 + -(T / 4)) := Real.exp_le_exp.mpr harg
          _ = Real.exp (4 / 5 : ℝ) * Real.exp (-(T / 4)) := Real.exp_add _ _
          _ ≤ (9 / 4 : ℝ) * Real.exp (-(T / 4)) :=
              mul_le_mul_of_nonneg_right hexp45 (Real.exp_pos _).le
      calc ‖riemannZeta z‖ * Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T)
          ≤ ((161 / 100 : ℝ) * (T * Real.sqrt T)) * ((9 / 4 : ℝ) * Real.exp (-(T / 4))) :=
            mul_le_mul hzeta_le hquad_le (Real.exp_pos _).le (by positivity)
        _ = (161 / 100 : ℝ) * (9 / 4 : ℝ) * (T * Real.sqrt T * Real.exp (-(T / 4))) := by ring
        _ ≤ (161 / 100 : ℝ) * (9 / 4 : ℝ) * 6 :=
            mul_le_mul_of_nonneg_left hT_exp (by positivity)
        _ ≤ 28 * Real.log T := by linarith
    · -- Top edge: `z.im = 3 * T / 2`
      set T' : ℝ := 3 * T / 2
      have hT' : 5 ≤ T' := by dsimp [T']; linarith
      have hnorm_z : ‖z‖ ≤ T' + 4 := by
        have hsq : ‖z‖ ^ 2 ≤ (T' + 4) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, htop]
          dsimp [T']; nlinarith [hzK.1, hzK.2.1]
        nlinarith [norm_nonneg z]
      have hzeta_le' : ‖riemannZeta z‖ ≤ (161 / 100 : ℝ) * (T' * Real.sqrt T') :=
        norm_riemannZeta_strip_sqrt_bound hT' (by linarith [hzK.1])
          (by rw [htop, abs_of_pos (by linarith)]; dsimp [T']; linarith) hnorm_z
      have hsqrt32 : Real.sqrt (3 / 2 : ℝ) ≤ 5 / 4 := by
        have : (Real.sqrt (3 / 2 : ℝ)) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg (3 / 2 : ℝ)]
      have hzeta_le : ‖riemannZeta z‖ ≤ 31 / 10 * (T * Real.sqrt T) := by
        have hT'_sqrt : Real.sqrt T' = Real.sqrt (3 / 2 : ℝ) * Real.sqrt T := by
          dsimp [T']; rw [show 3 * T / 2 = (3 / 2 : ℝ) * T by ring, Real.sqrt_mul (by norm_num)]
        rw [hT'_sqrt] at hzeta_le'
        have h1 : (161 / 100 : ℝ) * (T' * (Real.sqrt (3 / 2 : ℝ) * Real.sqrt T)) ≤
            (161 / 100 : ℝ) * ((3 * T / 2) * ((5 / 4 : ℝ) * Real.sqrt T)) := by
          dsimp [T']
          have hnn : (0 : ℝ) ≤ (161 / 100 : ℝ) * (3 * T / 2) * Real.sqrt T := by positivity
          nlinarith [hsqrt32, hnn]
        have hTsqrt_nn : (0 : ℝ) ≤ T * Real.sqrt T := by positivity
        linarith only [hzeta_le', h1, hTsqrt_nn]
      have hT_exp := mul_sqrt_mul_exp_neg_div_four_le_six hT_pos
      have hquad_le : Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T) ≤ (9 / 4 : ℝ) * Real.exp (-(T / 4)) := by
        have harg : (z.re ^ 2 - (z.im - T) ^ 2) / T ≤ 4 / 5 + -(T / 4) := by
          rw [htop, div_le_iff₀ hT_pos]; dsimp [T']; nlinarith [hzK.1, hzK.2.1]
        calc Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T)
            ≤ Real.exp (4 / 5 + -(T / 4)) := Real.exp_le_exp.mpr harg
          _ = Real.exp (4 / 5 : ℝ) * Real.exp (-(T / 4)) := Real.exp_add _ _
          _ ≤ (9 / 4 : ℝ) * Real.exp (-(T / 4)) :=
              mul_le_mul_of_nonneg_right hexp45 (Real.exp_pos _).le
      calc ‖riemannZeta z‖ * Real.exp ((z.re ^ 2 - (z.im - T) ^ 2) / T)
          ≤ ((31 / 10 : ℝ) * (T * Real.sqrt T)) * ((9 / 4 : ℝ) * Real.exp (-(T / 4))) :=
            mul_le_mul hzeta_le hquad_le (Real.exp_pos _).le (by positivity)
        _ = (31 / 10 : ℝ) * (9 / 4 : ℝ) * (T * Real.sqrt T * Real.exp (-(T / 4))) := by ring
        _ ≤ (31 / 10 : ℝ) * (9 / 4 : ℝ) * 6 :=
            mul_le_mul_of_nonneg_left hT_exp (by positivity)
        _ ≤ 28 * Real.log T := by linarith
  have hw_cl : w ∈ closure U := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set δ : ℝ := min (ε / 2) (1 / 4)
    have hδ_pos : 0 < δ := by positivity
    let w' : ℂ := ⟨if w.re ≤ 1 then 1 + δ else w.re,
                   if w.im ≤ T / 2 then T / 2 + δ else if 3 * T / 2 ≤ w.im then 3 * T / 2 - δ else w.im⟩
    refine ⟨w', ?_, ?_⟩
    · have him_lo : T / 2 ≤ w.im := by linarith [(abs_le.mp hw_im).1]
      have him_hi : w.im ≤ 3 * T / 2 := by linarith [(abs_le.mp hw_im).2]
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [w']; split_ifs with h <;> linarith [min_le_right (ε / 2) (1 / 4 : ℝ)]
      · dsimp [w']; split_ifs with h <;> linarith [min_le_right (ε / 2) (1 / 4 : ℝ)]
      · dsimp [w']; split_ifs with h1 h2 <;> linarith [min_le_right (ε / 2) (1 / 4 : ℝ)]
      · dsimp [w']; split_ifs with h1 h2 <;> linarith [min_le_right (ε / 2) (1 / 4 : ℝ)]
    · rw [Complex.dist_eq]
      have hre_diff : |w.re - w'.re| ≤ δ := by
        dsimp [w']; split_ifs with h
        · rw [abs_le]; constructor <;> linarith
        · simp [hδ_pos.le]
      have him_diff : |w.im - w'.im| ≤ δ := by
        have him_lo : T / 2 ≤ w.im := by linarith [(abs_le.mp hw_im).1]
        have him_hi : w.im ≤ 3 * T / 2 := by linarith [(abs_le.mp hw_im).2]
        dsimp [w']; split_ifs with h1 h2
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
        · simp [hδ_pos.le]
      have hsq : ‖w - w'‖ ^ 2 < ε ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h1 : (w - w').re ^ 2 ≤ δ ^ 2 := by
          have : (w - w').re = w.re - w'.re := rfl
          rw [this]; nlinarith [abs_le.mp hre_diff]
        have h2 : (w - w').im ^ 2 ≤ δ ^ 2 := by
          have : (w - w').im = w.im - w'.im := rfl
          rw [this]; nlinarith [abs_le.mp him_diff]
        have hδ_le : δ ≤ ε / 2 := min_le_left _ _
        nlinarith
      nlinarith [norm_nonneg (w - w')]
  have hgw : ‖g w‖ ≤ 28 * Real.log T :=
    Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hg_dc hfr hw_cl
  have hgw_eq : ‖g w‖ = ‖riemannZeta w‖ * Real.exp ((w.re ^ 2 - (w.im - T) ^ 2) / T) := by
    dsimp [g]; rw [norm_mul, Complex.norm_exp, hre_quad]
  rw [hgw_eq] at hgw
  have hinv_le : Real.exp (-((w.re ^ 2 - (w.im - T) ^ 2) / T)) ≤ 9 / 4 := by
    have harg : -((w.re ^ 2 - (w.im - T) ^ 2) / T) ≤ 4 / 5 := by
      have h1 : (w.im - T) ^ 2 ≤ 4 := by
        have := sq_le_sq' (by linarith [abs_nonneg (w.im - T)]) hw_im
        rw [sq_abs] at this
        linarith
      rw [← neg_div, div_le_iff₀ hT_pos]
      nlinarith [sq_nonneg w.re]
    exact le_trans (Real.exp_le_exp.mpr harg) hexp45
  have hzeta_eq : ‖riemannZeta w‖ =
      (‖riemannZeta w‖ * Real.exp ((w.re ^ 2 - (w.im - T) ^ 2) / T)) *
        Real.exp (-((w.re ^ 2 - (w.im - T) ^ 2) / T)) := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hzeta_eq]
  calc (‖riemannZeta w‖ * Real.exp ((w.re ^ 2 - (w.im - T) ^ 2) / T)) *
          Real.exp (-((w.re ^ 2 - (w.im - T) ^ 2) / T))
      ≤ (28 * Real.log T) * (9 / 4) :=
        mul_le_mul hgw hinv_le (Real.exp_pos _).le (by positivity)
    _ = 63 * Real.log T := by ring

/-- Unified exponentially-tilted strip bound (`O(T^{1/4} log T)`) for `0 ≤ s.re ≤ 4` and
    `|s.im - T| ≤ 2 ∨ |s.im + T| ≤ 2`:
    `‖ζ(s)‖ * exp(((s.re - 2) / 8) * log T) ≤ 63 * exp((1 / 4) * log T) * log T`. -/
private lemma norm_riemannZeta_tilted_quarter_bound {T : ℝ} {s : ℂ}
    (hT : 5 ≤ T) (hre0 : (0 : ℝ) ≤ s.re) (hre4 : s.re ≤ 4)
    (him : |s.im - T| ≤ 2 ∨ |s.im + T| ≤ 2) :
    ‖riemannZeta s‖ * Real.exp (((s.re - 2) / 8) * Real.log T) ≤
      63 * Real.exp ((1 / 4 : ℝ) * Real.log T) * Real.log T := by
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  suffices hpos : ∀ w : ℂ, (0 : ℝ) ≤ w.re → w.re ≤ 4 → |w.im - T| ≤ 2 →
      ‖riemannZeta w‖ * Real.exp (((w.re - 2) / 8) * Real.log T) ≤
        63 * Real.exp ((1 / 4 : ℝ) * Real.log T) * Real.log T by
    rcases him with hp | hn
    · exact hpos s hre0 hre4 hp
    · have hne1 : s ≠ 1 := by
        intro h; rw [h] at hn; simp at hn; linarith [(abs_le.mp hn).2]
      have hconj := Step67Spine.CompleteRiemannVerification.Stone7Step60Mobile.riemannZeta_conj_and_logDeriv_norm.1 s hne1
      have hnorm_eq : ‖riemannZeta s‖ = ‖riemannZeta (starRingEnd ℂ s)‖ := by
        rw [hconj, ← Complex.star_def, norm_star]
      rw [hnorm_eq, show s.re = (starRingEnd ℂ s).re by simp]
      refine hpos (starRingEnd ℂ s) (by simpa using hre0) (by simpa using hre4) ?_
      have hsim : (starRingEnd ℂ s).im - T = -(s.im + T) := by simp; ring
      rw [hsim, abs_neg]
      exact hn
  intro w hw0 hw4 hwim
  by_cases h1 : w.re ≤ 1
  · have h01 := norm_riemannZeta_strip01_tilted_bound hT hw0 h1 hwim
    have hexp_shift : Real.exp (((w.re - 2) / 8 - (w.re - 1) / 2) * Real.log T) ≤
        Real.exp ((1 / 4 : ℝ) * Real.log T) := by
      apply Real.exp_le_exp.mpr
      have hcoef : (w.re - 2) / 8 - (w.re - 1) / 2 ≤ 1 / 4 := by linarith
      exact mul_le_mul_of_nonneg_right hcoef hlogT_pos.le
    have hrewrite : Real.exp (((w.re - 2) / 8) * Real.log T) =
        Real.exp ((w.re - 1) * (Real.log T / 2)) *
          Real.exp (((w.re - 2) / 8 - (w.re - 1) / 2) * Real.log T) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hrewrite, ← mul_assoc]
    calc (‖riemannZeta w‖ * Real.exp ((w.re - 1) * (Real.log T / 2))) *
            Real.exp (((w.re - 2) / 8 - (w.re - 1) / 2) * Real.log T)
        ≤ (36 * Real.log T) * Real.exp ((1 / 4 : ℝ) * Real.log T) :=
          mul_le_mul h01 hexp_shift (Real.exp_pos _).le (by positivity)
      _ ≤ 63 * Real.exp ((1 / 4 : ℝ) * Real.log T) * Real.log T := by
          have hnn : 0 ≤ Real.exp ((1 / 4 : ℝ) * Real.log T) * Real.log T := by positivity
          linarith
  · push Not at h1
    have hge1 := norm_riemannZeta_re_ge_one_bound hT h1.le hwim
    have hexp_le : Real.exp (((w.re - 2) / 8) * Real.log T) ≤
        Real.exp ((1 / 4 : ℝ) * Real.log T) := by
      apply Real.exp_le_exp.mpr
      have hcoef : (w.re - 2) / 8 ≤ 1 / 4 := by linarith
      exact mul_le_mul_of_nonneg_right hcoef hlogT_pos.le
    calc ‖riemannZeta w‖ * Real.exp (((w.re - 2) / 8) * Real.log T)
        ≤ (63 * Real.log T) * Real.exp ((1 / 4 : ℝ) * Real.log T) :=
          mul_le_mul hge1 hexp_le (Real.exp_pos _).le (by positivity)
      _ = 63 * Real.exp ((1 / 4 : ℝ) * Real.log T) * Real.log T := by ring

/-- Filtered Blaschke zero-product bound for the rescaled disk `‖ρ‖ ≤ 15 / 8` inside `‖z‖ ≤ 5 / 2`
    (`(5/2) / (15/8) = 4/3`). -/
private lemma list_prod_norm_mul_pow_four_thirds (L : List ℂ) (hL : ∀ ρ ∈ L, ‖ρ‖ ≤ (2 : ℝ)) :
    ‖(L.map (fun ρ : ℂ => (0 : ℂ) - ρ)).prod‖ *
      (4 / 3 : ℝ) ^ (L.filter (fun ρ => decide (‖ρ‖ ≤ (15 / 8 : ℝ)))).length ≤
      (5 / 2 : ℝ) ^ L.length := by
  induction L with
  | nil => simp
  | cons a l ih =>
    have ha : ‖a‖ ≤ 2 := hL a (by simp)
    have hl : ∀ ρ ∈ l, ‖ρ‖ ≤ 2 := fun ρ hρ => hL ρ (by simp [hρ])
    have ih' := ih hl
    have hpow_nn : 0 ≤ (4 / 3 : ℝ) ^ (l.filter (fun ρ => decide (‖ρ‖ ≤ (15 / 8 : ℝ)))).length := by
      positivity
    simp only [List.map_cons, List.prod_cons, List.length_cons, norm_mul]
    have ha0 : ‖(0 : ℂ) - a‖ = ‖a‖ := by simp
    rw [ha0]
    by_cases h15 : ‖a‖ ≤ (15 / 8 : ℝ)
    · have hfilt : (a :: l).filter (fun ρ => decide (‖ρ‖ ≤ (15 / 8 : ℝ))) =
          a :: l.filter (fun ρ => decide (‖ρ‖ ≤ (15 / 8 : ℝ))) := by
        simp [h15]
      rw [hfilt, List.length_cons, pow_succ, pow_succ']
      calc ‖a‖ * ‖(l.map (fun ρ : ℂ => (0 : ℂ) - ρ)).prod‖ *
              ((4 / 3 : ℝ) ^ (l.filter (fun ρ => decide (‖ρ‖ ≤ (15 / 8 : ℝ)))).length * (4 / 3 : ℝ))
          = (‖a‖ * (4 / 3 : ℝ)) *
              (‖(l.map (fun ρ : ℂ => (0 : ℂ) - ρ)).prod‖ *
                (4 / 3 : ℝ) ^ (l.filter (fun ρ => decide (‖ρ‖ ≤ (15 / 8 : ℝ)))).length) := by ring
        _ ≤ (5 / 2 : ℝ) * (5 / 2 : ℝ) ^ l.length :=
            mul_le_mul (by linarith) ih' (by positivity) (by norm_num)
    · have hfilt : (a :: l).filter (fun ρ => decide (‖ρ‖ ≤ (15 / 8 : ℝ))) =
          l.filter (fun ρ => decide (‖ρ‖ ≤ (15 / 8 : ℝ))) := by
        simp [h15]
      rw [hfilt, pow_succ']
      calc ‖a‖ * ‖(l.map (fun ρ : ℂ => (0 : ℂ) - ρ)).prod‖ *
              (4 / 3 : ℝ) ^ (l.filter (fun ρ => decide (‖ρ‖ ≤ (15 / 8 : ℝ)))).length
          = ‖a‖ * (‖(l.map (fun ρ : ℂ => (0 : ℂ) - ρ)).prod‖ *
              (4 / 3 : ℝ) ^ (l.filter (fun ρ => decide (‖ρ‖ ≤ (15 / 8 : ℝ)))).length) := by ring
        _ ≤ (5 / 2 : ℝ) * (5 / 2 : ℝ) ^ l.length :=
            mul_le_mul (by linarith) ih' (by positivity) (by norm_num)

/-- Elementary numerical log constants for the `(9 / 10) log T + 36` Backlund bound. -/
private lemma backlund_log_constants :
    (2 / 7 : ℝ) ≤ Real.log (4 / 3 : ℝ) ∧ Real.log (252 : ℝ) ≤ 6 ∧ Real.log (140 : ℝ) ≤ 5 := by
  have he_ub : Real.exp 1 ≤ (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have he_lb : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  refine ⟨?_, ?_, ?_⟩
  · have hpow : (Real.exp 1) ^ (2 : ℕ) ≤ (4 / 3 : ℝ) ^ (7 : ℕ) := by
      calc (Real.exp 1) ^ (2 : ℕ) ≤ (272 / 100 : ℝ) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (Real.exp_pos 1).le he_ub 2
        _ ≤ (4 / 3 : ℝ) ^ (7 : ℕ) := by norm_num
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow, Real.log_exp] at hlog
    push_cast at hlog
    linarith
  · have hpow : (252 : ℝ) ≤ (Real.exp 1) ^ (6 : ℕ) := by
      calc (252 : ℝ) ≤ (27 / 10 : ℝ) ^ (6 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (6 : ℕ) := pow_le_pow_left₀ (by norm_num) he_lb 6
    rw [← Real.exp_natCast_mul] at hpow
    have hlog := Real.log_le_log (by norm_num) hpow
    rw [Real.log_exp] at hlog
    push_cast at hlog
    linarith
  · have hpow : (140 : ℝ) ≤ (Real.exp 1) ^ (5 : ℕ) := by
      calc (140 : ℝ) ≤ (27 / 10 : ℝ) ^ (5 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) he_lb 5
    rw [← Real.exp_natCast_mul] at hpow
    have hlog := Real.log_le_log (by norm_num) hpow
    rw [Real.log_exp] at hlog
    push_cast at hlog
    linarith

/-- Uniform `O(T^{9/4} log T)` upper bound for the exponentially tilted Backlund detector
    `u ↦ f ((4/5) * u) * exp((1/8) * ((4/5) * u) * log T)` on `‖u‖ ≤ 5 / 2` (`‖w‖ ≤ 2`). -/
private lemma backlund_detector_disk_bound {T : ℝ} (hT : 5 ≤ T)
    (f : ℂ → ℂ)
    (hf_eq : ∀ w : ℂ, w + 2 + (T : ℂ) * I ≠ 1 → w + 2 - (T : ℂ) * I ≠ 1 →
      f w = (((w + 1) ^ 2 + (T : ℂ) ^ 2) / 2) *
        (riemannZeta (w + 2 + (T : ℂ) * I) + riemannZeta (w + 2 - (T : ℂ) * I))) :
    ∀ u : ℂ, ‖u‖ ≤ (5 / 2 : ℝ) →
      ‖f ((4 / 5 : ℂ) * u) * Complex.exp ((1 / 8 : ℂ) * ((4 / 5 : ℂ) * u) * ((Real.log T : ℝ) : ℂ))‖ ≤
        (4 / 3 : ℝ) * (1 + T ^ 2) * (63 * Real.exp ((1 / 4 : ℝ) * Real.log T) * Real.log T) := by
  intro u hu
  set w : ℂ := (4 / 5 : ℂ) * u
  have hw : ‖w‖ ≤ 2 := by
    dsimp [w]
    rw [norm_mul]
    have h45 : ‖(4 / 5 : ℂ)‖ = (4 / 5 : ℝ) := by norm_num
    rw [h45]; linarith
  have hw_re : |w.re| ≤ 2 := le_trans (Complex.abs_re_le_norm w) hw
  have hw_im : |w.im| ≤ 2 := le_trans (Complex.abs_im_le_norm w) hw
  have hre1_lo : (0 : ℝ) ≤ (w + 2 + (T : ℂ) * I).re := by
    simp; linarith [(abs_le.mp hw_re).1]
  have hre1_hi : (w + 2 + (T : ℂ) * I).re ≤ 4 := by
    simp; linarith [(abs_le.mp hw_re).2]
  have hre2_lo : (0 : ℝ) ≤ (w + 2 - (T : ℂ) * I).re := by
    simp; linarith [(abs_le.mp hw_re).1]
  have hre2_hi : (w + 2 - (T : ℂ) * I).re ≤ 4 := by
    simp; linarith [(abs_le.mp hw_re).2]
  have him1 : |(w + 2 + (T : ℂ) * I).im - T| ≤ 2 := by
    have : (w + 2 + (T : ℂ) * I).im - T = w.im := by simp
    rw [this]; exact hw_im
  have him2 : |(w + 2 - (T : ℂ) * I).im + T| ≤ 2 := by
    have : (w + 2 - (T : ℂ) * I).im + T = w.im := by simp
    rw [this]; exact hw_im
  have hne1 : w + 2 + (T : ℂ) * I ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith [(abs_le.mp hw_im).1]
  have hne2 : w + 2 - (T : ℂ) * I ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith [(abs_le.mp hw_im).2]
  have hre_sub1 : ((w + 2 + (T : ℂ) * I).re - 2) / 8 = w.re / 8 := by simp
  have hre_sub2 : ((w + 2 - (T : ℂ) * I).re - 2) / 8 = w.re / 8 := by simp
  have hz1 : ‖riemannZeta (w + 2 + (T : ℂ) * I)‖ * Real.exp ((w.re / 8) * Real.log T) ≤
      63 * Real.exp ((1 / 4 : ℝ) * Real.log T) * Real.log T := by
    rw [← hre_sub1]
    exact norm_riemannZeta_tilted_quarter_bound hT hre1_lo hre1_hi (Or.inl him1)
  have hz2 : ‖riemannZeta (w + 2 - (T : ℂ) * I)‖ * Real.exp ((w.re / 8) * Real.log T) ≤
      63 * Real.exp ((1 / 4 : ℝ) * Real.log T) * Real.log T := by
    rw [← hre_sub2]
    exact norm_riemannZeta_tilted_quarter_bound hT hre2_lo hre2_hi (Or.inr him2)
  have hpoly : ‖(w + 1) ^ 2 + (T : ℂ) ^ 2‖ ≤ (4 / 3 : ℝ) * (1 + T ^ 2) := by
    have h1 : ‖w + 1‖ ≤ 3 := by
      calc ‖w + 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = ‖w‖ + 1 := by simp
        _ ≤ 3 := by linarith
    have h2 : ‖(w + 1) ^ 2 + (T : ℂ) ^ 2‖ ≤ ‖w + 1‖ ^ 2 + T ^ 2 := by
      calc ‖(w + 1) ^ 2 + (T : ℂ) ^ 2‖ ≤ ‖(w + 1) ^ 2‖ + ‖(T : ℂ) ^ 2‖ := norm_add_le _ _
        _ = ‖w + 1‖ ^ 2 + T ^ 2 := by
            rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by linarith : 0 < T)]
    nlinarith [norm_nonneg (w + 1)]
  have hexp_norm : ‖Complex.exp ((1 / 8 : ℂ) * w * ((Real.log T : ℝ) : ℂ))‖ =
      Real.exp ((w.re / 8) * Real.log T) := by
    rw [Complex.norm_exp]
    congr 1
    have h1 : ((1 / 8 : ℂ) * w).re = w.re / 8 := by
      rw [show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, h1]
  rw [norm_mul, hexp_norm, hf_eq w hne1 hne2, norm_mul, norm_div, Complex.norm_ofNat, mul_assoc]
  have hsum : ‖riemannZeta (w + 2 + (T : ℂ) * I) + riemannZeta (w + 2 - (T : ℂ) * I)‖ *
        Real.exp ((w.re / 8) * Real.log T) ≤
      2 * (63 * Real.exp ((1 / 4 : ℝ) * Real.log T) * Real.log T) := by
    have htri := norm_add_le (riemannZeta (w + 2 + (T : ℂ) * I)) (riemannZeta (w + 2 - (T : ℂ) * I))
    have hmul := mul_le_mul_of_nonneg_right htri (Real.exp_pos ((w.re / 8) * Real.log T)).le
    rw [add_mul] at hmul
    linarith
  have hdiv : ‖(w + 1) ^ 2 + (T : ℂ) ^ 2‖ / 2 ≤ (2 / 3 : ℝ) * (1 + T ^ 2) := by linarith
  have hmul := mul_le_mul hdiv hsum (by positivity) (by positivity)
  linarith

/-- **THEOREM 68H.1 (`backlund_horizontalZetaArg_bound`)**:
    EXPLICIT UNCONDITIONAL BACKLUND HORIZONTAL ARGUMENT BOUND (`(9 / 10) * log T + 36`, v0.170.0):
    For every `T ≥ 5` with no zeros of `riemannZeta` on `[1/2, 2] + iT`,
      `|horizontalZetaArg T| ≤ ((9 / 10) * log T + 36) * π`.
    Uses Lindelöf-tilted Gaussian-damped MMP (`[0, 1]` and `[1, 2]`) with the exponentially
    tilted entire detector `g u = f ((4/5) * u) * exp((1/8) * ((4/5) * u) * log T)` on `‖u‖ ≤ 5/2`
    (`M / c = 252 * T^{1/4} * log T`, `R / r = 4 / 3`, `log(4/3) ≥ 2/7`), cutting the
    unconditional Backlund slope below `1` for the first time (`9/10 = 0.9`). -/
theorem backlund_horizontalZetaArg_bound {T : ℝ} (hT : 5 ≤ T)
    (hhoriz_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0) :
    |horizontalZetaArg T| ≤ ((9 / 10 : ℝ) * Real.log T + 36) * Real.pi := by
  classical
  have hT_pos : (0 : ℝ) < T := by linarith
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
  -- Lower bound at `w = 0` (`σ = 2`): `‖f 0‖ ≥ (1 + T²) / 3`
  set c : ℝ := (1 + T ^ 2) / 3
  have hc : 0 < c := by dsimp [c]; positivity
  have hf0 : c ≤ ‖f 0‖ := by
    have h0 : f 0 = (((1 + T ^ 2 : ℝ) : ℂ)) * ((riemannZeta ((2 : ℂ) + (T : ℂ) * I)).re : ℂ) := by
      have hr := hf_real 2
      have h20 : ((2 : ℝ) : ℂ) - 2 = 0 := by norm_num
      rw [h20] at hr
      convert hr using 2; norm_num
    rw [h0, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hre2 : (1 / 3 : ℝ) ≤ (riemannZeta ((2 : ℂ) + (T : ℂ) * I)).re :=
      re_riemannZeta_two_add_it_ge_third T
    have h1T2_pos : (0 : ℝ) < 1 + T ^ 2 := by positivity
    rw [abs_of_pos h1T2_pos,
      abs_of_pos (by linarith : (0 : ℝ) < (riemannZeta ((2 : ℂ) + (T : ℂ) * I)).re)]
    dsimp [c]
    nlinarith only [hre2, h1T2_pos]
  -- Rescaled exponentially-tilted entire detector `g u = f ((4/5) * u) * exp((1/8) * ((4/5) * u) * log T)`
  let g : ℂ → ℂ := fun u =>
    f ((4 / 5 : ℂ) * u) * Complex.exp ((1 / 8 : ℂ) * ((4 / 5 : ℂ) * u) * ((Real.log T : ℝ) : ℂ))
  have hg_diff : Differentiable ℂ g :=
    (hf_diff.comp (differentiable_id.const_mul (4 / 5 : ℂ))).mul
      ((((differentiable_id.const_mul (4 / 5 : ℂ)).const_mul (1 / 8 : ℂ)).mul_const _).cexp)
  have hg0 : c ≤ ‖g 0‖ := by simpa [g] using hf0
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  set M : ℝ := (4 / 3 : ℝ) * (1 + T ^ 2) * (63 * Real.exp ((1 / 4 : ℝ) * Real.log T) * Real.log T)
  have hM : 0 < M := by dsimp [M]; positivity
  have hgM : ∀ u : ℂ, ‖u‖ ≤ (5 / 2 : ℝ) → ‖g u‖ ≤ M :=
    backlund_detector_disk_bound hT f hf_eq
  -- Apply Step 68G's entire Blaschke factorization on `‖u‖ ≤ 5 / 2` and filter to `‖ρ‖ ≤ 15 / 8`
  obtain ⟨L, h, hL_norm, hL_zeros, _, _, hh_M, _, _, hfac⟩ :=
    Step67Spine.CompleteRiemannVerification.Stone7Step65Mobile.entire_blaschke_zero_count_and_bound hg_diff hc hM hg0 hgM
  let L₁ : List ℂ := L.filter (fun ρ => decide (‖ρ‖ ≤ (15 / 8 : ℝ)))
  have hBden0 := list_prod_blaschke_den_zero L
  have hL₁_pow : c * (4 / 3 : ℝ) ^ L₁.length ≤ M := by
    have h0 : ‖g 0‖ * (5 / 2 : ℝ) ^ L.length =
        ‖h 0‖ * ‖(L.map (fun ρ : ℂ => (0 : ℂ) - ρ)).prod‖ := by
      have hfac0 := congrArg norm (hfac 0)
      conv_lhs at hfac0 => rw [norm_mul, hBden0]
      conv_rhs at hfac0 => rw [norm_mul]
      exact hfac0
    have hh0 : ‖h 0‖ ≤ M := hh_M 0 (by norm_num)
    have hsub := list_prod_norm_mul_pow_four_thirds L hL_norm
    have h52_pos : (0 : ℝ) < (5 / 2 : ℝ) ^ L.length := by positivity
    have hstep : c * (5 / 2 : ℝ) ^ L.length * (4 / 3 : ℝ) ^ L₁.length ≤
        M * (5 / 2 : ℝ) ^ L.length := by
      calc c * (5 / 2 : ℝ) ^ L.length * (4 / 3 : ℝ) ^ L₁.length
          ≤ ‖g 0‖ * (5 / 2 : ℝ) ^ L.length * (4 / 3 : ℝ) ^ L₁.length :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg0 h52_pos.le) (by positivity)
        _ = ‖h 0‖ * (‖(L.map (fun ρ : ℂ => (0 : ℂ) - ρ)).prod‖ * (4 / 3 : ℝ) ^ L₁.length) := by
            rw [h0]; ring
        _ ≤ M * (5 / 2 : ℝ) ^ L.length :=
            mul_le_mul hh0 hsub (by positivity) hM.le
    have hstep' : (c * (4 / 3 : ℝ) ^ L₁.length) * (5 / 2 : ℝ) ^ L.length ≤
        M * (5 / 2 : ℝ) ^ L.length := by
      calc (c * (4 / 3 : ℝ) ^ L₁.length) * (5 / 2 : ℝ) ^ L.length
          = c * (5 / 2 : ℝ) ^ L.length * (4 / 3 : ℝ) ^ L₁.length := by ring
        _ ≤ M * (5 / 2 : ℝ) ^ L.length := hstep
    exact le_of_mul_le_mul_right hstep' h52_pos
  have hL₁_len : (L₁.length : ℝ) * Real.log (4 / 3 : ℝ) ≤ Real.log (M / c) := by
    have hdiv : (4 / 3 : ℝ) ^ L₁.length ≤ M / c :=
      (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hL₁_pow)
    have hlog := Real.log_le_log (by positivity) hdiv
    rwa [Real.log_pow] at hlog
  have hreal_in_L₁ : ∀ σ ∈ Set.Ioo (1 / 2 : ℝ) 2,
      (riemannZeta ((σ : ℂ) + (T : ℂ) * I)).re = 0 →
      σ ∈ L₁.map (fun u : ℂ => (4 / 5 : ℝ) * u.re + 2) := by
    intro σ hσ hre0
    set u₀ : ℂ := (((5 / 4 : ℝ) * (σ - 2) : ℝ) : ℂ)
    have hu₀_norm : ‖u₀‖ ≤ 15 / 8 := by
      dsimp [u₀]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hgu₀ : g u₀ = 0 := by
      dsimp [g, u₀]
      have harg : (4 / 5 : ℂ) * (((5 / 4 : ℝ) * (σ - 2) : ℝ) : ℂ) = (σ : ℂ) - 2 := by
        push_cast; ring
      rw [harg, hf_real σ, hre0]
      simp
    have hmemL := hL_zeros u₀ (by linarith) hgu₀
    have hmemL₁ : u₀ ∈ L₁ := List.mem_filter.mpr ⟨hmemL, decide_eq_true hu₀_norm⟩
    refine List.mem_map.mpr ⟨u₀, hmemL₁, ?_⟩
    dsimp [u₀]
    ring
  let S : Finset ℝ := (L₁.map (fun u : ℂ => (4 / 5 : ℝ) * u.re + 2)).toFinset.filter (fun x => 1 / 2 < x ∧ x < 2)
  let L_re : List ℝ := S.sort (· ≤ ·)
  have hL_re_len : L_re.length ≤ L₁.length := by
    calc L_re.length = S.card := Finset.length_sort _
      _ ≤ (L₁.map (fun u : ℂ => (4 / 5 : ℝ) * u.re + 2)).toFinset.card := Finset.card_filter_le _ _
      _ ≤ (L₁.map (fun u : ℂ => (4 / 5 : ℝ) * u.re + 2)).length := List.toFinset_card_le _
      _ = L₁.length := List.length_map _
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
      (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hreal_in_L₁ x hx h0), hx⟩))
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
  -- Sharpened explicit constant (v0.170.0): `(L₁.length + 1) ≤ (9 / 10) * log T + 36` for `T ≥ 5`
  obtain ⟨hlog43, hlog252, hlog140⟩ := backlund_log_constants
  have hMc_eq : M / c = (252 : ℝ) * (Real.exp ((1 / 4 : ℝ) * Real.log T) * Real.log T) := by
    dsimp [M, c]
    have h1T2_pos : 0 < 1 + T ^ 2 := by positivity
    field_simp [h1T2_pos.ne']
    ring
  have hloglog : Real.log (Real.log T) ≤ (1 / 140 : ℝ) * Real.log T + 4 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hlogT_pos (by norm_num : (0 : ℝ) < 140))
    rw [Real.log_div hlogT_pos.ne' (by norm_num)] at h1
    linarith only [h1, hlog140]
  have hlogMc : Real.log (M / c) ≤ 10 + (9 / 35 : ℝ) * Real.log T := by
    rw [hMc_eq, Real.log_mul (by norm_num) (mul_pos (Real.exp_pos _) hlogT_pos).ne',
      Real.log_mul (Real.exp_pos _).ne' hlogT_pos.ne', Real.log_exp]
    linarith only [hlog252, hloglog]
  have hL₁_le : (L₁.length : ℝ) ≤ 35 + (9 / 10 : ℝ) * Real.log T := by
    have h1 : (L₁.length : ℝ) * (2 / 7 : ℝ) ≤ (L₁.length : ℝ) * Real.log (4 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog43 (Nat.cast_nonneg _)
    linarith only [h1, hL₁_len, hlogMc]
  have hLre_cast : (L_re.length : ℝ) ≤ (L₁.length : ℝ) := by exact_mod_cast hL_re_len
  have hlen_le : (L_re.length : ℝ) + 1 ≤ (9 / 10 : ℝ) * Real.log T + 36 := by
    linarith only [hLre_cast, hL₁_le]
  rw [hhoriz_eq]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  calc |∫ σ in (1 / 2 : ℝ)..2,
          (deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) /
            riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im|
      ≤ ((L_re.length : ℝ) + 1) * Real.pi := hback
    _ ≤ ((9 / 10 : ℝ) * Real.log T + 36) * Real.pi := mul_le_mul_of_nonneg_right hlen_le hpi_pos.le

/-- **THEOREM 68H.2 (`backlund_riemannVonMangoldtS_bound`)**:
    EXPLICIT UNCONDITIONAL BACKLUND `S(T)` BOUND (v0.170.0):
    For every `T ≥ 5` with no zeros of `riemannZeta` on `[1/2, 2] + iT`,
      `|riemannVonMangoldtS T| ≤ 73 / 2 + (9 / 10) * log T`. -/
theorem backlund_riemannVonMangoldtS_bound {T : ℝ} (hT : 5 ≤ T)
    (hhoriz_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0) :
    |riemannVonMangoldtS T| ≤ 73 / 2 + (9 / 10 : ℝ) * Real.log T := by
  unfold riemannVonMangoldtS
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hvert : |verticalZetaArg T| ≤ Real.pi / 2 := le_of_lt (abs_verticalZetaArg_lt_half_pi T)
  have hhoriz : |horizontalZetaArg T| ≤ ((9 / 10 : ℝ) * Real.log T + 36) * Real.pi :=
    backlund_horizontalZetaArg_bound hT hhoriz_ne
  rw [abs_div, abs_of_pos hpi_pos, div_le_iff₀ hpi_pos]
  have htri := abs_add_le (verticalZetaArg T) (horizontalZetaArg T)
  have hmul : (73 / 2 + (9 / 10 : ℝ) * Real.log T) * Real.pi =
      Real.pi / 2 + ((9 / 10 : ℝ) * Real.log T + 36) * Real.pi := by
    ring
  linarith

/-- **THEOREM 68H.3 (`riemannVonMangoldt_O_log_error_unconditional`)**:
    UNCONDITIONAL `O(log T)` RIEMANN–VON MANGOLDT ZERO-COUNTING ERROR BOUND (v0.170.0):
    For every `T ≥ 5` with no zeros of `riemannZeta` on `[1/2, 2] + iT`,
      `|(xiUpperZeroCount T : ℝ) - rvmMain T| ≤ 73 / 2 + (9 / 10) * log T + 7 / (16 * π * T)`. -/
theorem riemannVonMangoldt_O_log_error_unconditional {T : ℝ} (hT : 5 ≤ T)
    (hhoriz_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0) :
    |(xiUpperZeroCount T : ℝ) - rvmMain T| ≤
      73 / 2 + (9 / 10 : ℝ) * Real.log T + 7 / (16 * Real.pi * T) := by
  have hrvm := riemannVonMangoldt_explicit_error_bound_unconditional (by linarith : 0 < T) hhoriz_ne
  have hS := backlund_riemannVonMangoldtS_bound hT hhoriz_ne
  have hsplit : (xiUpperZeroCount T : ℝ) - rvmMain T =
      ((xiUpperZeroCount T : ℝ) - (rvmMain T + riemannVonMangoldtS T)) + riemannVonMangoldtS T := by
    ring
  rw [hsplit]
  linarith [abs_add_le ((xiUpperZeroCount T : ℝ) - (rvmMain T + riemannVonMangoldtS T))
    (riemannVonMangoldtS T)]

/-- **THEOREM 68H.4 (`lambertW_predictor_actual_zero_bridge_backlund_unconditional`)**:
    SHARPENED UNCONDITIONAL EQUATION 2 (LAMBERT-`W₀`) PREDICTOR-TO-ACTUAL-ZERO BRIDGE (v0.170.0):
    Upgrades the Backlund `O(log(γ_k + 1) / log T₀)` error to `(9 / 10) * log(γ_k + 1) + 36` —
    cutting the asymptotic coefficient in half again (`36 → 19 → 17.5 → 6 → 3`). -/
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
        ((9 / 10 : ℝ) * Real.log (kthXiZero T_hi k hk1 hk2 + 1) + 36 +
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
  have hS_lo : |riemannVonMangoldtS t_minus| ≤ 73 / 2 + (9 / 10 : ℝ) * Real.log (γ + 1) := by
    have h1 := backlund_riemannVonMangoldtS_bound htm_ge5 htm_ne
    have hlog : Real.log t_minus ≤ Real.log (γ + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  have hS_hi : |riemannVonMangoldtS t_plus| ≤ 73 / 2 + (9 / 10 : ℝ) * Real.log (γ + 1) := by
    have h1 := backlund_riemannVonMangoldtS_bound htp_ge5 htp_ne
    have hlog : Real.log t_plus ≤ Real.log (γ + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  have hbridge := RiemannVonMangoldtStep68C.lambertW_predictor_actual_zero_bridge
    (T₀ := T₀) (k := (k : ℝ)) (γ := γ) (γ_hat := γ_hat)
    (t_minus := t_minus) (t_plus := t_plus) (Δ := 1)
    (N_minus := (xiUpperZeroCount t_minus : ℝ)) (N_plus := (xiUpperZeroCount t_plus : ℝ))
    (S_minus := riemannVonMangoldtS t_minus) (S_plus := riemannVonMangoldtS t_plus)
    (B := 73 / 2 + (9 / 10 : ℝ) * Real.log (γ + 1)) (ε := 7 / (16 * Real.pi * (γ - 1)))
    hT₀_gt hγ_ge hγ_hat_ge hpred htm_gt_2pi (by linarith) htp_lo.le zero_lt_one
    (by linarith) (by linarith) hN_lo hjump.2.2 hrvm_lo' hrvm_hi' hS_lo hS_hi
  refine ⟨by rw [← hγ_eq_tp]; exact hjump.1, ?_⟩
  convert hbridge using 2
  ring

/-- **THEOREM 68H.5 (`todaysFormula_actual_zero_bridge_backlund_unconditional`)**:
    SHARPENED UNCONDITIONAL EQUATION 1 ("TODAY'S FORMULA") PREDICTOR-TO-ACTUAL-ZERO BRIDGE (v0.170.0):
    Upgrades the Backlund `O(log(γ_k + 1) / log T₀)` error to `(9 / 10) * log(γ_k + 1) + 36` —
    cutting the asymptotic coefficient in half again (`36 → 19 → 17.5 → 6 → 3`). -/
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
        ((9 / 10 : ℝ) * Real.log (kthXiZero T_hi k hk1 hk2 + 1) + 36 +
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
  have hS_lo : |riemannVonMangoldtS t_minus| ≤ 73 / 2 + (9 / 10 : ℝ) * Real.log (γ + 1) := by
    have h1 := backlund_riemannVonMangoldtS_bound htm_ge5 htm_ne
    have hlog : Real.log t_minus ≤ Real.log (γ + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  have hS_hi : |riemannVonMangoldtS t_plus| ≤ 73 / 2 + (9 / 10 : ℝ) * Real.log (γ + 1) := by
    have h1 := backlund_riemannVonMangoldtS_bound htp_ge5 htp_ne
    have hlog : Real.log t_plus ≤ Real.log (γ + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  have hbridge := RiemannVonMangoldtStep68C.todaysFormula_actual_zero_bridge
    (T₀ := T₀) (X := X) (soul := soul) (γ := γ) (t_k := t_k)
    (t_minus := t_minus) (t_plus := t_plus) (Δ := 1) (k := k)
    (N_minus := (xiUpperZeroCount t_minus : ℝ)) (N_plus := (xiUpperZeroCount t_plus : ℝ))
    (S_minus := riemannVonMangoldtS t_minus) (S_plus := riemannVonMangoldtS t_plus)
    (B := 73 / 2 + (9 / 10 : ℝ) * Real.log (γ + 1)) (ε := 7 / (16 * Real.pi * (γ - 1)))
    hT₀_gt hγ_ge ht_ge heq1 htm_gt_2pi (by linarith) htp_lo.le zero_lt_one
    (by linarith) (by linarith) hN_lo hjump.2.2 hrvm_lo' hrvm_hi' hS_lo hS_hi
  refine ⟨by rw [← hγ_eq_tp]; exact hjump.1, ?_⟩
  convert hbridge using 2
  ring

/-- **THEOREM 68H.6 (`step68H_backlund_O1_master`)**:
    Grand parameter-free Step 68H master theorem (v0.170.0) bundling:
    (1) Explicit Backlund horizontal argument bound `|horizontalZetaArg T| ≤ ((9 / 10) log T + 36) π` (`T ≥ 5`),
    (2) Explicit Backlund `S(T)` bound `|riemannVonMangoldtS T| ≤ 73/2 + (9/5) log T` (`T ≥ 5`),
    (3) Unconditional `O(log T)` Riemann–von Mangoldt counting bound `|N(T) - N_main(T)| ≤ 73/2 + (9/5) log T + 7/(16πT)`,
    (4) Sharpened Equation 2 (Lambert-`W₀`) predictor-to-actual-zero bridge (`3 log(γ_k + 1) + 5`),
    (5) Sharpened Equation 1 ("Today's Formula") predictor-to-actual-zero bridge (`3 log(γ_k + 1) + 5`). -/
theorem step68H_backlund_O1_master :
    (∀ {T : ℝ}, 5 ≤ T →
      (∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0) →
      |horizontalZetaArg T| ≤ ((9 / 10 : ℝ) * Real.log T + 36) * Real.pi) ∧
    (∀ {T : ℝ}, 5 ≤ T →
      (∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0) →
      |riemannVonMangoldtS T| ≤ 73 / 2 + (9 / 10 : ℝ) * Real.log T) ∧
    (∀ {T : ℝ}, 5 ≤ T →
      (∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0) →
      |(xiUpperZeroCount T : ℝ) - rvmMain T| ≤
        73 / 2 + (9 / 10 : ℝ) * Real.log T + 7 / (16 * Real.pi * T)) ∧
    (∀ {T₀ T_hi γ_hat : ℝ} {k : ℕ}, 2 * Real.pi + 1 ≤ T₀ →
      ∀ (hk1 : 1 ≤ k) (hk2 : k ≤ xiUpperZeroCount T_hi),
      T₀ ≤ kthXiZero T_hi k hk1 hk2 →
      T₀ ≤ γ_hat →
      kthXiZero T_hi k hk1 hk2 + 1 ≤ T_hi →
      RiemannVonMangoldtStep68C.asymptoticZeroEq (11 / 8) (k : ℝ) γ_hat →
      |kthXiZero T_hi k hk1 hk2 - γ_hat| ≤
        (2 * Real.pi / Real.log (T₀ / (2 * Real.pi))) *
          ((9 / 10 : ℝ) * Real.log (kthXiZero T_hi k hk1 hk2 + 1) + 36 +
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
          ((9 / 10 : ℝ) * Real.log (kthXiZero T_hi k hk1 hk2 + 1) + 36 +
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
