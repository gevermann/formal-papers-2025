module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Göbel, Dario Dennstädt, Lukas Lanza,
   Karl Worthmann, Thomas Berger, Tobias Damm, "On Model Predictive Funnel Control with
   Equilibrium Endpoint Constraints", arXiv:2505.20090, https://arxiv.org/abs/2505.20090.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20090.ExactFunnelControl
public import Papers.arxiv_2505_20090.Feasibility

/-!
# Model Predictive Funnel Control (Algorithm 4, Theorem 5, Lemma 6, Corollary 7)

Formalizes the receding-horizon Model Predictive Funnel Control scheme (`alg:fmpc`) on top of
the exact finite-time funnel controller (`ExactFunnelControl.lean`) and feasibility/telescoping
lemmas (`Feasibility.lean`), under standard Lean axioms:

- Discrete sampling times `samplingTime h i = i * h`.
- Predicted funnel trajectories `IsPredictedFunnelSol`, their existence on `[0, H]`,
  `IntervalIntegrable` stage costs, and lower/non-negativity bounds on `mpfcCost`.
- Time-shift invariance (`isPredictedFunnelSol_shift`, `feasibleSet_shift`, `mpfcCost_shift_eq`,
  `mpfcCost_le_h_eq`).
- The optimal value function `mpfcValueFunction` (`V_H`) and its vanishing at the origin.
- The closed-loop algorithm predicate `IsMPFCClosedLoop`, Theorem 5 (`mpfc_initial_feasible`,
  `mpfc_recursive_step`, `mpfc_exists_closedLoop` with funnel containment `(11)`), Lemma 6
  (`mpfc_boundedCosts`), Corollary 7 (`mpfc_parametersBounded`), and the sharp repair of
  Theorem 5's universal maximal-solution containment under `UniqueZeroContinuation`
  (`exactFunnel_everySol_contained_of_lt` and `mpfc_everyMaximalSol_contained_of_uniqueZero`).
-/

namespace Papers.arxiv_2505_20090

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped InnerProductSpace Topology

public section

section SamplingAndPredictions

/-- Discrete MPC sampling times `t_i = i * h` (`i ∈ ℕ`, Section 3.2, line 320). -/
def samplingTime (h : ℝ) (i : ℕ) : ℝ := (i : ℝ) * h

theorem samplingTime_def (h : ℝ) : samplingTime h = fun i : ℕ ↦ (i : ℝ) * h := by rfl

@[simp]
theorem samplingTime_apply (h : ℝ) (i : ℕ) : samplingTime h i = (i : ℝ) * h := by rfl

theorem samplingTime_zero (h : ℝ) : samplingTime h 0 = 0 := by simp

theorem samplingTime_succ (h : ℝ) (i : ℕ) : samplingTime h (i + 1) = samplingTime h i + h := by
  simp [Nat.cast_add, add_mul]

theorem samplingTime_nonneg {h : ℝ} (hh : 0 ≤ h) (i : ℕ) : 0 ≤ samplingTime h i := by
  rw [samplingTime_apply]; exact mul_nonneg (Nat.cast_nonneg i) hh

/-- Predicted closed-loop funnel trajectory `y : ℝ → ℝ^m` on `[0, H]` starting from `ŷ`
under exact finite-time funnel feedback with parameters `(c, T)` (`T ≤ H`), satisfying
`ẏ = f(y, u)` on `[0, H]`, `‖y(τ)‖ < φ(τ; c, T)` on `[0, T)`, and `y(τ) = 0` on `[T, H]`
(Section 3.2, eq. `(7a)`–`(7c)`). -/
def IsPredictedFunnelSol {m : ℕ} (f : StateVec m × StateVec m → StateVec m)
    (α N : ℝ → ℝ) (c T H : ℝ) (y_hat : StateVec m) (y : ℝ → StateVec m) : Prop :=
  IsCaratheodorySolOn f (fun τ ↦ funnelFeedback N α c T τ (y τ)) 0 H y ∧
    y 0 = y_hat ∧ (∀ τ ∈ Ico 0 T, ‖y τ‖ < funnelBoundary c T τ) ∧ (∀ τ ∈ Icc T H, y τ = 0)

theorem isPredictedFunnelSol_def {m : ℕ} (f : StateVec m × StateVec m → StateVec m)
    (α N : ℝ → ℝ) (c T H : ℝ) (y_hat : StateVec m) :
    IsPredictedFunnelSol f α N c T H y_hat = fun y ↦
      IsCaratheodorySolOn f (fun τ ↦ funnelFeedback N α c T τ (y τ)) 0 H y ∧ y 0 = y_hat ∧
        (∀ τ ∈ Ico 0 T, ‖y τ‖ < funnelBoundary c T τ) ∧ (∀ τ ∈ Icc T H, y τ = 0) := by rfl

@[simp]
theorem isPredictedFunnelSol_iff {m : ℕ} {f : StateVec m × StateVec m → StateVec m}
    {α N : ℝ → ℝ} {c T H : ℝ} {y_hat : StateVec m} {y : ℝ → StateVec m} :
    IsPredictedFunnelSol f α N c T H y_hat y ↔
      IsCaratheodorySolOn f (fun τ ↦ funnelFeedback N α c T τ (y τ)) 0 H y ∧ y 0 = y_hat ∧
        (∀ τ ∈ Ico 0 T, ‖y τ‖ < funnelBoundary c T τ) ∧ (∀ τ ∈ Icc T H, y τ = 0) := by
  exact Iff.rfl

private lemma continuous_funnelBoundary (c T : ℝ) : Continuous (funnelBoundary c T) := by
  have heq : funnelBoundary c T = fun s ↦ c * (T - s) :=
    funext fun s ↦ funnelBoundary_apply c T s
  rw [heq]
  exact continuous_const.mul (continuous_const.sub continuous_id)

private lemma continuous_stageCost {m : ℕ} (Q R : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (fun p : StateVec m × StateVec m ↦ stageCost Q R p.1 p.2) := by
  have heq : (fun p : StateVec m × StateVec m ↦ stageCost Q R p.1 p.2) =
      fun p ↦ inner ℝ p.1 (Q.toEuclideanLin p.1) + inner ℝ p.2 (R.toEuclideanLin p.2) :=
    funext fun p ↦ stageCost_apply Q R p.1 p.2
  rw [heq]
  exact (continuous_fst.inner (Q.toEuclideanLin.toContinuousLinearMap.continuous.comp
    continuous_fst)).add
    (continuous_snd.inner (R.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_snd))

private lemma continuousOn_of_isCaratheodorySolIco {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} {u : ℝ → StateVec m}
    {ω : ℝ} {y : ℝ → StateVec m}
    (hy : IsCaratheodorySolIco f u 0 ω y) : ContinuousOn y (Ico 0 ω) := by
  rw [isCaratheodorySolIco_iff] at hy
  intro t ht
  obtain ⟨b, hb_gt, hb_lt⟩ := exists_between ht.2
  have hsol_b := hy b ⟨ht.1.trans_lt hb_gt, hb_lt⟩
  rw [isCaratheodorySolOn_iff] at hsol_b
  have hmem : Icc 0 b ∈ 𝓝[Ico 0 ω] t :=
    mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hb_gt, fun s hs ↦ ⟨hs.2.1, hs.1.le⟩⟩
  exact (hsol_b.1 t ⟨ht.1, hb_gt.le⟩).mono_of_mem_nhdsWithin hmem

private lemma isCaratheodorySolOn_sub {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} {u : ℝ → StateVec m}
    {a b a' b' : ℝ} {y : ℝ → StateVec m}
    (hsol : IsCaratheodorySolOn f u a b y) (ha : a ≤ a') (hab' : a' ≤ b') (hb : b' ≤ b) :
    IsCaratheodorySolOn f u a' b' y := by
  rw [isCaratheodorySolOn_iff] at hsol ⊢
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  refine ⟨hsol.1.mono hsub, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact (hsol.2.1 t (hsub ht)).mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le (ha.trans ht.1)]; exact Icc_subset_Icc_left ha)
  · have hta := hsol.2.2 t (hsub ht)
    have hba := hsol.2.2 a' ⟨ha, hab'.trans hb⟩
    have h_ab := hsol.2.1 a' ⟨ha, hab'.trans hb⟩
    have h_bt := (hsol.2.1 t (hsub ht)).mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le (ha.trans ht.1)]; exact Icc_subset_Icc_left ha)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h_ab h_bt
    rw [hta, hba, ← hadd, add_assoc]

private lemma continuousOn_funnelFeedback_of_bound {m : ℕ}
    {c T : ℝ} (hc : 0 < c) {α N : ℝ → ℝ}
    (hα : IsAdmissibleAlpha c α) (hN : IsAdmissibleNussbaum N)
    {y : ℝ → StateVec m} (hy_cont : ContinuousOn y (Ico 0 T))
    (hy_fun : ∀ τ ∈ Ico 0 T, ‖y τ‖ < funnelBoundary c T τ) :
    ContinuousOn (fun τ ↦ funnelFeedback N α c T τ (y τ)) (Ico 0 T) := by
  rw [isAdmissibleAlpha_iff] at hα
  rw [isAdmissibleNussbaum_iff] at hN
  have hφ_pos : ∀ s ∈ Ico 0 T, 0 < funnelBoundary c T s := fun s hs ↦
    (norm_nonneg (y s)).trans_lt (hy_fun s hs)
  have hφ_cont := continuous_funnelBoundary c T
  have hratio : ContinuousOn (fun s ↦ ‖y s‖ ^ 2 / funnelBoundary c T s ^ 2) (Ico 0 T) :=
    (hy_cont.norm.pow 2).div (hφ_cont.pow 2).continuousOn
      fun s hs ↦ pow_ne_zero 2 (hφ_pos s hs).ne'
  have hmaps : MapsTo (fun s ↦ ‖y s‖ ^ 2 / funnelBoundary c T s ^ 2) (Ico 0 T) (Ico 0 1) :=
    fun s hs ↦ ⟨div_nonneg (sq_nonneg _) (sq_nonneg _),
      (div_lt_one (sq_pos_of_pos (hφ_pos s hs))).mpr
        (sq_lt_sq' (by linarith [norm_nonneg (y s), hφ_pos s hs]) (hy_fun s hs))⟩
  have hα_c : ContinuousOn (fun s ↦ α (‖y s‖ ^ 2 / funnelBoundary c T s ^ 2)) (Ico 0 T) :=
    hα.1.comp hratio hmaps
  have hN_c : ContinuousOn
      (fun s ↦ N (α (‖y s‖ ^ 2 / funnelBoundary c T s ^ 2))) (Ico 0 T) :=
    hN.1.comp hα_c fun s hs ↦
      (hα.2.mapsTo (hmaps hs)).trans' (by linarith [hc] : (0 : ℝ) ≤ 2 * c)
  have he_c : ContinuousOn (fun s ↦ (funnelBoundary c T s)⁻¹ • y s) (Ico 0 T) :=
    (hφ_cont.continuousOn.inv₀ fun s hs ↦ (hφ_pos s hs).ne').smul hy_cont
  refine (hN_c.smul he_c).congr fun s hs ↦ ?_
  rw [funnelFeedback_apply_of_lt (c := c) N α hs.2 (y s), div_eq_mul_inv]
  change _ = N _ • ((funnelBoundary c T s)⁻¹ • y s)
  rw [smul_smul]

private lemma intervalIntegrable_zero_extend {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf_cont : Continuous f) (hf0 : f (0, 0) = 0)
    {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    {α N : ℝ → ℝ} (hα : IsAdmissibleAlpha c α) (hN : IsAdmissibleNussbaum N)
    {y_raw : ℝ → StateVec m} (hcont_raw : ContinuousOn y_raw (Ico 0 T))
    (hfun : ∀ t ∈ Ico 0 T, ‖y_raw t‖ < funnelBoundary c T t)
    {M₀ : ℝ} (hM₀ : ∀ t ∈ Icc 0 T, ‖funnelFeedback N α c T t (y_raw t)‖ ≤ M₀) :
    IntervalIntegrable (fun s ↦ f ((if s < T then y_raw s else 0),
      funnelFeedback N α c T s (if s < T then y_raw s else 0))) volume 0 T := by
  let y : ℝ → StateVec m := fun s ↦ if s < T then y_raw s else 0
  let g : ℝ → StateVec m := fun s ↦ f (y s, funnelFeedback N α c T s (y s))
  change IntervalIntegrable g volume 0 T
  have hy_lt : ∀ s, s < T → y s = y_raw s := fun _ hs ↦
    ite_eq_left_iff.mpr fun h ↦ (h hs).elim
  have hy_cont : ContinuousOn y (Ico 0 T) := hcont_raw.congr fun s hs ↦ hy_lt s hs.2
  have hu_cont : ContinuousOn (fun s ↦ funnelFeedback N α c T s (y s)) (Ico 0 T) :=
    continuousOn_funnelFeedback_of_bound hc hα hN hy_cont
      fun s hs ↦ by rw [hy_lt s hs.2]; exact hfun s hs
  have haesm : AEStronglyMeasurable g (volume.restrict (Ioc 0 T)) := by
    have hg_cont : ContinuousOn g (Ico 0 T) :=
      hf_cont.continuousOn.comp (hy_cont.prodMk hu_cont) fun _ _ ↦ mem_univ _
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (hg_cont.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo
  have hK_comp : IsCompact
      (closedBall (0 : StateVec m) (c * T) ×ˢ closedBall (0 : StateVec m) (max M₀ 0)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M_f, hM_f⟩ := hK_comp.exists_bound_of_continuousOn hf_cont.continuousOn
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
  refine IntegrableOn.of_bound measure_Ioc_lt_top haesm (max M_f 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rcases lt_or_eq_of_le hs.2 with hlt | hEq
  · have hval : g s = f (y_raw s, funnelFeedback N α c T s (y_raw s)) := by
      change f (y s, funnelFeedback N α c T s (y s)) = _; rw [hy_lt s hlt]
    have hy_mem : y_raw s ∈ closedBall (0 : StateVec m) (c * T) := by
      rw [mem_closedBall, dist_zero_right]
      have h2 : funnelBoundary c T s ≤ c * T := by
        rw [funnelBoundary_apply]; nlinarith [hs.1.le, hc]
      exact (hfun s ⟨hs.1.le, hlt⟩).le.trans h2
    have hu_mem :
        funnelFeedback N α c T s (y_raw s) ∈ closedBall (0 : StateVec m) (max M₀ 0) := by
      rw [mem_closedBall, dist_zero_right]
      exact (hM₀ s ⟨hs.1.le, hlt.le⟩).trans (le_max_left M₀ 0)
    have hle : ‖g s‖ ≤ M_f := by
      rw [hval]; exact hM_f (y_raw s, funnelFeedback N α c T s (y_raw s)) ⟨hy_mem, hu_mem⟩
    exact hle.trans (le_max_left M_f 0)
  · have hval : g s = 0 := by
      change f (y s, funnelFeedback N α c T s (y s)) = 0
      rw [hEq, show y T = 0 from ite_eq_right_iff.mpr fun h ↦ (lt_irrefl T h).elim,
        funnelFeedback_apply_of_ge (c := c) N α le_rfl, hf0]
    rw [hval, norm_zero]; exact le_max_right M_f 0

/-- **Existence of Predicted Funnel Trajectory** (Theorem 5 Step 2):
for any `f ∈ 𝒮`, `c > 0`, `0 < T ≤ H`, admissible `α` and `N`, and initial state `ŷ` inside
`‖ŷ‖ < φ(0; c, T)`, there exists a Carathéodory closed-loop solution `y` on `[0, H]` starting
at `ŷ` that stays strictly inside the funnel on `[0, T)` and vanishes identically on `[T, H]`. -/
theorem isPredictedFunnelSol_exists {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf : InSystemClassS f)
    {c T H : ℝ} (hc : 0 < c) (hT : 0 < T) (hTH : T ≤ H)
    {α N : ℝ → ℝ} (hα : IsAdmissibleAlpha c α) (hN : IsAdmissibleNussbaum N)
    {y_hat : StateVec m} (hy : ‖y_hat‖ < funnelBoundary c T 0) :
    ∃ y : ℝ → StateVec m, IsPredictedFunnelSol f α N c T H y_hat y := by
  obtain ⟨y_raw, hy0_eq, hcar, hfun, htend, M₀, hM₀⟩ :=
    exact_funnel_control hf hc hT hα hN hy
  have hcont_raw : ContinuousOn y_raw (Ico 0 T) := continuousOn_of_isCaratheodorySolIco hcar
  rw [inSystemClassS_iff, highGainProperty_iff] at hf
  rw [isCaratheodorySolIco_iff] at hcar
  let y : ℝ → StateVec m := fun t ↦ if t < T then y_raw t else 0
  let u : ℝ → StateVec m := fun t ↦ funnelFeedback N α c T t (y t)
  have hy_lt : ∀ t, t < T → y t = y_raw t := fun _ ht ↦ ite_eq_left_iff.mpr fun h ↦ (h ht).elim
  have hy_ge : ∀ t, T ≤ t → y t = 0 := fun _ ht ↦
    ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge ht h).elim
  have hy_cont_T : ContinuousAt y T := by
    rw [← continuousWithinAt_univ,
      show (Set.univ : Set ℝ) = Iio T ∪ Ici T from Iio_union_Ici.symm]
    refine ContinuousWithinAt.union ?_ ?_
    · change Tendsto y (𝓝[<] T) (𝓝 (y T))
      rw [hy_ge T le_rfl]
      exact Tendsto.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht; exact (hy_lt t ht).symm) htend
    · exact (continuousWithinAt_const (b := (0 : StateVec m))).congr
        (fun s hs ↦ hy_ge s hs) (hy_ge T le_rfl)
  have hy_cont_Icc : ContinuousOn y (Icc 0 H) := by
    intro t ht
    rcases lt_trichotomy t T with hlt | rfl | hgt
    · have hmem : Ico 0 T ∈ 𝓝[Icc 0 H] t :=
        mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, hlt, fun _ hs ↦ ⟨hs.2.1, hs.1⟩⟩
      exact ((hcont_raw t ⟨ht.1, hlt⟩).congr (fun _ hs ↦ hy_lt _ hs.2)
        (hy_lt t hlt)).mono_of_mem_nhdsWithin hmem
    · exact hy_cont_T.continuousWithinAt
    · have hmem : Ici T ∈ 𝓝[Icc 0 H] t :=
        mem_nhdsWithin.mpr ⟨Ioi T, isOpen_Ioi, hgt, fun _ hs ↦ hs.1.le⟩
      exact (continuousWithinAt_const.congr (fun s (hs : T ≤ s) ↦ hy_ge s hs)
        (hy_ge t hgt.le)).mono_of_mem_nhdsWithin hmem
  have hrhs_zero : ∀ t, T ≤ t → f (y t, u t) = 0 := fun t hge ↦ by
    rw [hy_ge t hge]; simp only [u, funnelFeedback_apply_of_ge (c := c) N α hge, hf.2]
  have hrhs_int_T : IntervalIntegrable (fun s ↦ f (y s, u s)) volume 0 T :=
    intervalIntegrable_zero_extend hf.1.1 hf.2 hc hT hα hN hcont_raw hfun hM₀
  have hcar_T : ∀ t ∈ Ico 0 T, y t = y 0 + ∫ s in (0 : ℝ)..t, f (y s, u s) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · obtain ⟨b, hb_gt, hb_lt⟩ := exists_between ht.2
      have hsol_b := hcar b ⟨ht_pos.trans hb_gt, hb_lt⟩
      rw [isCaratheodorySolOn_iff] at hsol_b
      have heq_b := hsol_b.2.2 t ⟨ht.1, hb_gt.le⟩
      rw [hy_lt t ht.2, hy_lt 0 hT, heq_b]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs; rw [hy_lt s (hs.2.trans_lt ht.2)]
      simp only [u, hy_lt s (hs.2.trans_lt ht.2)]
  have hy_T_int : y T = y 0 + ∫ s in (0 : ℝ)..T, f (y s, u s) := by
    have hpc := intervalIntegral.continuousOn_primitive_interval' hrhs_int_T left_mem_uIcc
    rw [uIcc_of_le hT.le] at hpc
    have hle_nhds : 𝓝[<] T ≤ 𝓝[Icc 0 T] T := le_inf inf_le_left
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hT) Ioo_subset_Icc_self))
    have hprim_tend : Tendsto (fun τ ↦ y 0 + ∫ s in (0 : ℝ)..τ, f (y s, u s)) (𝓝[<] T)
        (𝓝 (y 0 + ∫ s in (0 : ℝ)..T, f (y s, u s))) :=
      tendsto_const_nhds.add ((hpc T ⟨hT.le, le_rfl⟩).tendsto.mono_left hle_nhds)
    have hy_tend : Tendsto y (𝓝[<] T) (𝓝 (y T)) :=
      (hy_cont_T.continuousWithinAt.mono Iio_subset_Iic_self).tendsto
    exact tendsto_nhds_unique hy_tend (hprim_tend.congr' (by
      filter_upwards [Ioo_mem_nhdsLT hT] with τ hτ
      exact (hcar_T τ (Ioo_subset_Ico_self hτ)).symm))
  have hrhs_int_H : IntervalIntegrable (fun s ↦ f (y s, u s)) volume 0 H :=
    hrhs_int_T.trans ((intervalIntegrable_const (c := (0 : StateVec m))).congr fun s hs ↦ by
      rw [uIoc_of_le hTH] at hs; exact (hrhs_zero s hs.1.le).symm)
  refine ⟨y, ?_, by rw [hy_lt 0 hT, hy0_eq], fun t ht ↦ by rw [hy_lt t ht.2]; exact hfun t ht,
    fun t ht ↦ hy_ge t ht.1⟩
  rw [isCaratheodorySolOn_iff]
  refine ⟨hy_cont_Icc, fun t ht ↦ hrhs_int_H.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le (hT.le.trans hTH)]; exact Icc_subset_Icc_right ht.2),
    fun t ht ↦ ?_⟩
  rcases lt_or_ge t T with hlt | hge
  · exact hcar_T t ⟨ht.1, hlt⟩
  · have htail_int : IntervalIntegrable (fun s ↦ f (y s, u s)) volume T t :=
      (intervalIntegrable_const (c := (0 : StateVec m))).congr fun s hs ↦ by
        rw [uIoc_of_le hge] at hs; exact (hrhs_zero s hs.1.le).symm
    have htail_zero : (∫ s in T..t, f (y s, u s)) = 0 := by
      have hcongr : EqOn (fun s ↦ f (y s, u s)) (fun _ ↦ (0 : StateVec m)) (uIcc T t) :=
        fun s hs ↦ by rw [uIcc_of_le hge] at hs; exact hrhs_zero s hs.1
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals hrhs_int_T htail_int,
      htail_zero, add_zero, hy_ge t hge, (hy_ge T le_rfl).symm]
    exact hy_T_int

/-- Any predicted funnel solution satisfies a uniform sub-funnel bound and hence bounded
feedback control on `[0, H]`. -/
theorem isPredictedFunnelSol_funnelFeedback_bounded {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf : InSystemClassS f)
    {c T H : ℝ} (hc : 0 < c) (hT : 0 < T) (hTH : T ≤ H)
    {α N : ℝ → ℝ} (hα : IsAdmissibleAlpha c α) (hN : IsAdmissibleNussbaum N)
    {y_hat : StateVec m} {y : ℝ → StateVec m}
    (hy : IsPredictedFunnelSol f α N c T H y_hat y) :
    ∃ M : ℝ, ∀ τ ∈ Icc 0 H, ‖funnelFeedback N α c T τ (y τ)‖ ≤ M := by
  rw [isPredictedFunnelSol_iff] at hy
  have hico : IsCaratheodorySolIco f (fun τ ↦ funnelFeedback N α c T τ (y τ)) 0 T y := by
    rw [isCaratheodorySolIco_iff]
    intro b hb; exact isCaratheodorySolOn_sub hy.1 le_rfl hb.1.le (hb.2.le.trans hTH)
  obtain ⟨θ, hθ_lt, hθ_bd⟩ :=
    exactFunnel_subfunnel_bound hf hc hT le_rfl hα hN hico hy.2.2.1
  rw [isAdmissibleAlpha_iff] at hα; rw [isAdmissibleNussbaum_iff] at hN
  let θ₀ : ℝ := max θ 0
  have hsq_lt : θ₀ ^ 2 < 1 := by
    have : 0 ≤ θ₀ := le_max_right θ 0; have : θ₀ < 1 := max_lt hθ_lt zero_lt_one; nlinarith
  have hα_img_comp : IsCompact (α '' Icc 0 (θ₀ ^ 2)) :=
    IsCompact.image_of_continuousOn isCompact_Icc
      (hα.1.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt hsq_lt⟩)
  have hα_img_sub : α '' Icc 0 (θ₀ ^ 2) ⊆ Ici 0 := by
    rintro _ ⟨s, hs, rfl⟩
    exact (hα.2.mapsTo ⟨hs.1, hs.2.trans_lt hsq_lt⟩).trans' (by linarith [hc] : (0 : ℝ) ≤ 2 * c)
  obtain ⟨B_N, hB_N⟩ := hα_img_comp.exists_bound_of_continuousOn (hN.1.mono hα_img_sub)
  refine ⟨max B_N 0 * θ₀, fun τ hτ ↦ ?_⟩
  rcases lt_or_ge τ T with hτ_lt | hτ_ge
  · rw [funnelFeedback_apply_of_lt (c := c) N α hτ_lt (y τ), norm_smul, Real.norm_eq_abs]
    have hφ_pos : 0 < funnelBoundary c T τ := by
      rw [funnelBoundary_apply]; exact mul_pos hc (sub_pos.mpr hτ_lt)
    have h1 : ‖y τ‖ ≤ θ₀ * funnelBoundary c T τ :=
      (hθ_bd τ ⟨hτ.1, hτ_lt⟩).trans (mul_le_mul_of_nonneg_right (le_max_left θ 0) hφ_pos.le)
    have hratio_sq : ‖y τ‖ ^ 2 / funnelBoundary c T τ ^ 2 ≤ θ₀ ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hφ_pos)]; nlinarith [norm_nonneg (y τ)]
    have hN_le : |N (α (‖y τ‖ ^ 2 / funnelBoundary c T τ ^ 2))| ≤ max B_N 0 := by
      have hbd := hB_N _ ⟨_, ⟨div_nonneg (sq_nonneg _) (sq_nonneg _), hratio_sq⟩, rfl⟩
      rw [Real.norm_eq_abs] at hbd; exact hbd.trans (le_max_left B_N 0)
    have hdiv_abs : |N (α (‖y τ‖ ^ 2 / funnelBoundary c T τ ^ 2)) / funnelBoundary c T τ| =
        |N (α (‖y τ‖ ^ 2 / funnelBoundary c T τ ^ 2))| / funnelBoundary c T τ := by
      rw [abs_div, abs_of_pos hφ_pos]
    rw [hdiv_abs, div_mul_eq_mul_div, div_le_iff₀ hφ_pos]
    calc |N (α (‖y τ‖ ^ 2 / funnelBoundary c T τ ^ 2))| * ‖y τ‖
      _ ≤ max B_N 0 * (θ₀ * funnelBoundary c T τ) :=
          mul_le_mul hN_le h1 (norm_nonneg _) (le_max_right B_N 0)
      _ = (max B_N 0 * θ₀) * funnelBoundary c T τ := by ring
  · rw [funnelFeedback_apply_of_ge (c := c) N α hτ_ge (y τ), norm_zero]
    exact mul_nonneg (le_max_right B_N 0) (le_max_right θ 0)

/-- Stage cost along any predicted funnel solution is `IntervalIntegrable` on `[0, H]`. -/
theorem isPredictedFunnelSol_stageCost_integrable {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf : InSystemClassS f)
    (Q R : Matrix (Fin m) (Fin m) ℝ)
    {c T H : ℝ} (hc : 0 < c) (hT : 0 < T) (hTH : T ≤ H)
    {α N : ℝ → ℝ} (hα : IsAdmissibleAlpha c α) (hN : IsAdmissibleNussbaum N)
    {y_hat : StateVec m} {y : ℝ → StateVec m}
    (hy : IsPredictedFunnelSol f α N c T H y_hat y) :
    IntervalIntegrable
      (fun τ ↦ stageCost Q R (y τ) (funnelFeedback N α c T τ (y τ))) volume 0 H := by
  obtain ⟨M, hM⟩ := isPredictedFunnelSol_funnelFeedback_bounded hf hc hT hTH hα hN hy
  rw [isPredictedFunnelSol_iff] at hy
  have hy_cont : ContinuousOn y (Ico 0 T) := (isCaratheodorySolOn_iff.mp hy.1).1.mono
    (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hTH))
  have hu_cont : ContinuousOn (fun τ ↦ funnelFeedback N α c T τ (y τ)) (Ico 0 T) :=
    continuousOn_funnelFeedback_of_bound hc hα hN hy_cont hy.2.2.1
  have hsc_cont := continuous_stageCost Q R
  have hint_T : IntervalIntegrable
      (fun τ ↦ stageCost Q R (y τ) (funnelFeedback N α c T τ (y τ))) volume 0 T := by
    have hg_cont : ContinuousOn
        (fun τ ↦ stageCost Q R (y τ) (funnelFeedback N α c T τ (y τ))) (Ico 0 T) :=
      hsc_cont.continuousOn.comp (hy_cont.prodMk hu_cont) fun _ _ ↦ mem_univ _
    have haesm : AEStronglyMeasurable
        (fun τ ↦ stageCost Q R (y τ) (funnelFeedback N α c T τ (y τ)))
        (volume.restrict (Ioc 0 T)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (hg_cont.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo
    obtain ⟨B_g, hB_g⟩ :=
      ((isCompact_closedBall (0 : StateVec m) (c * T)).prod
        (isCompact_closedBall (0 : StateVec m) (max M 0))).exists_bound_of_continuousOn
        hsc_cont.continuousOn
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    refine IntegrableOn.of_bound measure_Ioc_lt_top haesm (max B_g 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hy_mem : y τ ∈ closedBall (0 : StateVec m) (c * T) := by
      rw [mem_closedBall, dist_zero_right]
      rcases lt_or_eq_of_le hτ.2 with hlt | hEq
      · have h2 : funnelBoundary c T τ ≤ c * T := by
          rw [funnelBoundary_apply]; nlinarith [hτ.1.le, hc]
        exact (hy.2.2.1 τ ⟨hτ.1.le, hlt⟩).le.trans h2
      · rw [hEq, hy.2.2.2 T ⟨le_rfl, hTH⟩, norm_zero]; exact mul_nonneg hc.le hT.le
    have hu_mem : funnelFeedback N α c T τ (y τ) ∈ closedBall (0 : StateVec m) (max M 0) := by
      rw [mem_closedBall, dist_zero_right]
      exact (hM τ ⟨hτ.1.le, hτ.2.trans hTH⟩).trans (le_max_left M 0)
    have hbd := hB_g (y τ, funnelFeedback N α c T τ (y τ)) ⟨hy_mem, hu_mem⟩
    exact hbd.trans (le_max_left B_g 0)
  refine hint_T.trans ((intervalIntegrable_const (c := (0 : ℝ))).congr fun τ hτ ↦ ?_)
  rw [uIoc_of_le hTH] at hτ
  rw [funnelFeedback_apply_of_ge (c := c) N α hτ.1.le (y τ), hy.2.2.2 τ ⟨hτ.1.le, hτ.2⟩,
    stageCost_zero]

/-- Non-negativity of `mpfcCost` whenever `Q, R` are positive semi-definite, `0 ≤ H`, and
`0 ≤ c`. -/
theorem mpfcCost_nonneg {m : ℕ} {Q R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (y u : ℝ → StateVec m)
    {H c : ℝ} (hH : 0 ≤ H) (hc : 0 ≤ c) (T : ℝ) :
    0 ≤ mpfcCost Q R y u H c T := by
  rcases le_or_gt T 0 with hT | hT
  · rw [mpfcCost_of_le_zero Q R y u H c hT]; exact hc
  · rw [mpfcCost_of_pos Q R y u H c hT]
    have hint : 0 ≤ ∫ τ in (0 : ℝ)..H, stageCost Q R (y τ) (u τ) :=
      intervalIntegral.integral_nonneg hH fun τ _ ↦ stageCost_nonneg hQ hR (y τ) (u τ)
    linarith

/-- Lower bound `c ≤ mpfcCost Q R y u H c T` for `T > 0` and `H ≥ 0` when `Q, R` are positive
semi-definite. -/
theorem le_mpfcCost_of_pos {m : ℕ} {Q R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (y u : ℝ → StateVec m)
    {H c T : ℝ} (hH : 0 ≤ H) (hT : 0 < T) :
    c ≤ mpfcCost Q R y u H c T := by
  rw [mpfcCost_of_pos Q R y u H c hT]
  have hint : 0 ≤ ∫ τ in (0 : ℝ)..H, stageCost Q R (y τ) (u τ) :=
    intervalIntegral.integral_nonneg hH fun τ _ ↦ stageCost_nonneg hQ hR (y τ) (u τ)
  linarith

end SamplingAndPredictions

section TimeShiftInvariance

private lemma isCaratheodorySolOn_shift {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} {u : ℝ → StateVec m}
    {a h : ℝ} {y : ℝ → StateVec m}
    (hsol : IsCaratheodorySolOn f u a (a + h) y) :
    IsCaratheodorySolOn f (fun τ ↦ u (τ + a)) 0 h (fun τ ↦ y (τ + a)) := by
  rw [isCaratheodorySolOn_iff] at hsol ⊢
  refine ⟨?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · refine hsol.1.comp (continuous_id.add continuous_const).continuousOn fun τ hτ ↦ ?_
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  · have ht_int := hsol.2.1 (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa only [sub_self, add_sub_cancel_right] using ht_int.comp_add_right a
  · have hta := hsol.2.2 (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [zero_add, hta]
    congr 1
    rw [intervalIntegral.integral_comp_add_right (fun s ↦ f (y s, u s)) a, zero_add]

private lemma funnelFeedback_shift_eq {m : ℕ} (N α : ℝ → ℝ) (c T h τ : ℝ) (z : StateVec m) :
    funnelFeedback N α c (T - h) τ z = funnelFeedback N α c T (τ + h) z := by
  rcases lt_or_ge τ (T - h) with hlt | hge
  · have hlt' : τ + h < T := by linarith
    rw [funnelFeedback_apply_of_lt (c := c) N α hlt z,
      funnelFeedback_apply_of_lt (c := c) N α hlt' z]
    have hbd : funnelBoundary c (T - h) τ = funnelBoundary c T (τ + h) := by
      simp only [funnelBoundary_apply]; ring
    rw [hbd]
  · have hge' : T ≤ τ + h := by linarith
    rw [funnelFeedback_apply_of_ge (c := c) N α hge z,
      funnelFeedback_apply_of_ge (c := c) N α hge' z]

private lemma isPredictedFunnelSol_shift_aux {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf0 : f (0, 0) = 0)
    {α N : ℝ → ℝ} {c T H h : ℝ} (hh : 0 ≤ h) (hhT : h < T) (hTH : T ≤ H)
    {y_hat : StateVec m} {y y_tail : ℝ → StateVec m}
    (hy : IsPredictedFunnelSol f α N c T H y_hat y)
    (hy_le : ∀ τ ≤ H - h, y_tail τ = y (τ + h))
    (hy_gt : ∀ τ, H - h < τ → y_tail τ = 0) :
    IsPredictedFunnelSol f α N c (T - h) H (y h) y_tail := by
  rw [isPredictedFunnelSol_iff] at hy ⊢
  rcases hy with ⟨hsol, _, hfun, hzero⟩
  have hH_sub : 0 ≤ H - h := by linarith
  have hTH_sub : T - h ≤ H - h := sub_le_sub_right hTH h
  have hy_end : y_tail (H - h) = 0 := by
    rw [hy_le (H - h) le_rfl, sub_add_cancel]; exact hzero H ⟨hTH, le_rfl⟩
  have hu_eq : ∀ τ ≤ H - h,
      funnelFeedback N α c (T - h) τ (y_tail τ) =
        funnelFeedback N α c T (τ + h) (y (τ + h)) := fun τ hτ ↦ by
    rw [hy_le τ hτ, funnelFeedback_shift_eq]
  have hrhs_zero : ∀ τ, H - h ≤ τ →
      f (y_tail τ, funnelFeedback N α c (T - h) τ (y_tail τ)) = 0 := fun τ hτ ↦ by
    rw [funnelFeedback_apply_of_ge (c := c) N α (hTH_sub.trans hτ)]
    rcases eq_or_lt_of_le hτ with rfl | hlt
    · rw [hy_end, hf0]
    · rw [hy_gt τ hlt, hf0]
  have hsol_sub : IsCaratheodorySolOn f (fun τ ↦ funnelFeedback N α c T τ (y τ))
      h (h + (H - h)) y := by
    have hsub := isCaratheodorySolOn_sub hsol hh (hhT.le.trans hTH) le_rfl
    rwa [add_sub_cancel]
  have hsol_shift := isCaratheodorySolOn_shift hsol_sub
  rw [isCaratheodorySolOn_iff] at hsol_shift
  refine ⟨?_, by rw [hy_le 0 hH_sub, zero_add], fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · rw [isCaratheodorySolOn_iff]
    have hcont_left : ContinuousOn y_tail (Icc 0 (H - h)) :=
      hsol_shift.1.congr fun τ hτ ↦ hy_le τ hτ.2
    have hcont_right : ContinuousOn y_tail (Icc (H - h) H) :=
      (continuousOn_const (c := (0 : StateVec m))).congr fun τ hτ ↦ by
        rcases eq_or_lt_of_le hτ.1 with rfl | hlt
        · exact hy_end
        · exact hy_gt τ hlt
    have hcont_all : ContinuousOn y_tail (Icc 0 H) := by
      rw [← Set.Icc_union_Icc_eq_Icc hH_sub (sub_le_self H hh)]
      exact hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Icc
    have hint_all : IntervalIntegrable
        (fun s ↦ f (y_tail s, funnelFeedback N α c (T - h) s (y_tail s))) volume 0 H := by
      have hint_left : IntervalIntegrable
          (fun s ↦ f (y_tail s, funnelFeedback N α c (T - h) s (y_tail s))) volume 0 (H - h) :=
        (hsol_shift.2.1 (H - h) ⟨hH_sub, le_rfl⟩).congr fun s hs ↦ by
          rw [uIoc_of_le hH_sub] at hs; rw [hu_eq s hs.2, hy_le s hs.2]
      have hint_right : IntervalIntegrable
          (fun s ↦ f (y_tail s, funnelFeedback N α c (T - h) s (y_tail s))) volume (H - h) H :=
        (intervalIntegrable_const (c := (0 : StateVec m))).congr fun s hs ↦ by
          rw [uIoc_of_le (sub_le_self H hh)] at hs; exact (hrhs_zero s hs.1.le).symm
      exact hint_left.trans hint_right
    refine ⟨hcont_all, fun t ht ↦ hint_all.mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le (hH_sub.trans (sub_le_self H hh))]
        exact Icc_subset_Icc_right ht.2), fun t ht ↦ ?_⟩
    rcases le_or_gt t (H - h) with hle | hgt
    · have h1 := hsol_shift.2.2 t ⟨ht.1, hle⟩
      rw [hy_le t hle, hy_le 0 hH_sub, h1, zero_add]
      congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs; rw [hu_eq s (hs.2.trans hle), hy_le s (hs.2.trans hle)]
    · have h_end : y_tail (H - h) = y_tail 0 + ∫ s in (0 : ℝ)..(H - h),
          f (y_tail s, funnelFeedback N α c (T - h) s (y_tail s)) := by
        have h1 := hsol_shift.2.2 (H - h) ⟨hH_sub, le_rfl⟩
        rw [hy_le (H - h) le_rfl, hy_le 0 hH_sub, h1, zero_add]
        congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hH_sub] at hs; rw [hu_eq s hs.2, hy_le s hs.2]
      have hint_left := hint_all.mono_set (by
        rw [uIcc_of_le hH_sub, uIcc_of_le (hH_sub.trans (sub_le_self H hh))]
        exact Icc_subset_Icc_right (sub_le_self H hh))
      have hint_right : IntervalIntegrable
          (fun s ↦ f (y_tail s, funnelFeedback N α c (T - h) s (y_tail s))) volume (H - h) t :=
        (intervalIntegrable_const (c := (0 : StateVec m))).congr fun s hs ↦ by
          rw [uIoc_of_le hgt.le] at hs; exact (hrhs_zero s hs.1.le).symm
      have hzero_int : (∫ s in (H - h)..t,
          f (y_tail s, funnelFeedback N α c (T - h) s (y_tail s))) = 0 := by
        have hcongr : EqOn (fun s ↦ f (y_tail s, funnelFeedback N α c (T - h) s (y_tail s)))
            (fun _ ↦ (0 : StateVec m)) (uIcc (H - h) t) := fun s hs ↦ by
          rw [uIcc_of_le hgt.le] at hs; exact hrhs_zero s hs.1
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_zero]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right,
        hzero_int, add_zero, ← h_end, hy_end, hy_gt t hgt]
  · rw [hy_le τ (hτ.2.le.trans hTH_sub)]
    have hbd : funnelBoundary c (T - h) τ = funnelBoundary c T (τ + h) := by
      simp only [funnelBoundary_apply]; ring
    rw [hbd]; exact hfun (τ + h) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  · rcases le_or_gt τ (H - h) with hle | hgt
    · rw [hy_le τ hle]; exact hzero (τ + h) ⟨by linarith [hτ.1], by linarith⟩
    · exact hy_gt τ hgt

/-- Time-shift invariance of `IsPredictedFunnelSol`: if `y` is a predicted funnel solution on
`[0, H]` with `T > h` (`0 ≤ h`, `T ≤ H`), then its shifted tail `τ ↦ if τ ≤ H - h then y (τ + h)
else 0` is a predicted funnel solution on `[0, H]` starting from `y h` with shifted horizon
`T - h`. -/
theorem isPredictedFunnelSol_shift {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf0 : f (0, 0) = 0)
    {α N : ℝ → ℝ} {c T H h : ℝ} (hh : 0 ≤ h) (hhT : h < T) (hTH : T ≤ H)
    {y_hat : StateVec m} {y : ℝ → StateVec m}
    (hy : IsPredictedFunnelSol f α N c T H y_hat y) :
    IsPredictedFunnelSol f α N c (T - h) H (y h)
      (fun τ ↦ if τ ≤ H - h then y (τ + h) else 0) :=
  isPredictedFunnelSol_shift_aux hf0 hh hhT hTH hy
    (fun _ hτ ↦ ite_eq_left_iff.mpr fun hnot ↦ (hnot hτ).elim)
    (fun _ hτ ↦ ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt hτ hle).elim)

/-- Membership shift invariance in `feasibleSet`: if `(c, T) ∈ ℱ_H(t, ŷ)`, `0 ≤ h < T`, and
`‖y_next‖ < φ(0; c, T - h)`, then `(c, T - h) ∈ ℱ_{H - h}(t + h, y_next)`. -/
theorem mem_feasibleSet_shift {m : ℕ} {ψ : OuterFunnel} {H t c T h : ℝ}
    {y_hat y_next : StateVec m} (hh : 0 ≤ h)
    (hp : (c, T) ∈ feasibleSet ψ H t y_hat) (hhT : h < T)
    (hy_next : ‖y_next‖ < funnelBoundary c (T - h) 0) :
    (c, T - h) ∈ feasibleSet ψ (H - h) (t + h) y_next := by
  rw [mem_feasibleSet_iff] at hp ⊢
  refine ⟨hp.1, sub_pos.mpr hhT, sub_le_sub_right hp.2.2.1 h, hy_next, fun τ hτ ↦ ?_⟩
  have hbd : funnelBoundary c (T - h) τ = funnelBoundary c T (τ + h) := by
    simp only [funnelBoundary_apply]; ring
  have htime : t + h + τ = t + (τ + h) := by ring
  rw [hbd, htime]
  exact hp.2.2.2.2 (τ + h) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩

/-- Combined feasible-set shift invariance (`Theorem 5 Step 3.2` and `Lemma 6`):
`(c, T - h) ∈ ℱ_{H - h}(t + h, y_next) ⊆ ℱ_H(t + h, y_next)`. -/
theorem feasibleSet_shift {m : ℕ} {ψ : OuterFunnel} {H t c T h : ℝ}
    {y_hat y_next : StateVec m} (hh : 0 ≤ h)
    (hp : (c, T) ∈ feasibleSet ψ H t y_hat) (hhT : h < T)
    (hy_next : ‖y_next‖ < funnelBoundary c (T - h) 0) :
    (c, T - h) ∈ feasibleSet ψ (H - h) (t + h) y_next ∧
      feasibleSet ψ (H - h) (t + h) y_next ⊆ feasibleSet ψ H (t + h) y_next :=
  ⟨mem_feasibleSet_shift hh hp hhT hy_next,
    feasibleSet_sub_of_le ψ (sub_le_self H hh) (t + h) y_next⟩

private lemma mpfcCost_shift_eq_aux {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf : InSystemClassS f)
    (Q R : Matrix (Fin m) (Fin m) ℝ)
    {α N : ℝ → ℝ} {c T H h : ℝ} (hc : 0 < c) (hh : 0 ≤ h) (hhT : h < T) (hTH : T ≤ H)
    (hα : IsAdmissibleAlpha c α) (hN : IsAdmissibleNussbaum N)
    {y_hat : StateVec m} {y y_tail : ℝ → StateVec m}
    (hy : IsPredictedFunnelSol f α N c T H y_hat y)
    (hy_le : ∀ τ ≤ H - h, y_tail τ = y (τ + h))
    (hy_gt : ∀ τ, H - h < τ → y_tail τ = 0) :
    mpfcCost Q R y (fun τ ↦ funnelFeedback N α c T τ (y τ)) H c T =
      (∫ τ in (0 : ℝ)..h, stageCost Q R (y τ) (funnelFeedback N α c T τ (y τ))) +
        mpfcCost Q R y_tail (fun τ ↦ funnelFeedback N α c (T - h) τ (y_tail τ)) H c (T - h) := by
  have hT : 0 < T := hh.trans_lt hhT; have hTh : 0 < T - h := sub_pos.mpr hhT
  have hhH : h ≤ H := hhT.le.trans hTH
  have hint_all := isPredictedFunnelSol_stageCost_integrable hf Q R hc hT hTH hα hN hy
  rw [isPredictedFunnelSol_iff] at hy
  rw [mpfcCost_of_pos Q R y _ H c hT, mpfcCost_of_pos Q R y_tail _ H c hTh]
  have hint_0h : IntervalIntegrable
      (fun τ ↦ stageCost Q R (y τ) (funnelFeedback N α c T τ (y τ))) volume 0 h :=
    hint_all.mono_set (by
      rw [uIcc_of_le hh, uIcc_of_le (hh.trans hhH)]; exact Icc_subset_Icc_right hhH)
  have hint_hH : IntervalIntegrable
      (fun τ ↦ stageCost Q R (y τ) (funnelFeedback N α c T τ (y τ))) volume h H :=
    hint_all.mono_set (by
      rw [uIcc_of_le hhH, uIcc_of_le (hh.trans hhH)]; exact Icc_subset_Icc_left hh)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_0h hint_hH
  have hH_sub : 0 ≤ H - h := sub_nonneg.mpr hhH
  have heq_left : EqOn
      (fun τ ↦ stageCost Q R (y_tail τ) (funnelFeedback N α c (T - h) τ (y_tail τ)))
      (fun τ ↦ stageCost Q R (y (τ + h)) (funnelFeedback N α c T (τ + h) (y (τ + h))))
      (Icc 0 (H - h)) := fun τ hτ ↦ by
    dsimp only; rw [hy_le τ hτ.2, funnelFeedback_shift_eq]
  have heq_right : EqOn
      (fun τ ↦ stageCost Q R (y_tail τ) (funnelFeedback N α c (T - h) τ (y_tail τ)))
      (fun _ ↦ (0 : ℝ)) (Icc (H - h) H) := fun τ hτ ↦ by
    dsimp only
    rw [funnelFeedback_apply_of_ge (c := c) N α (by linarith [hTH, hτ.1])]
    rcases eq_or_lt_of_le hτ.1 with rfl | hlt
    · rw [hy_le (H - h) le_rfl, sub_add_cancel, hy.2.2.2 H ⟨hTH, le_rfl⟩, stageCost_zero]
    · rw [hy_gt τ hlt, stageCost_zero]
  have hint_tail_left : IntervalIntegrable
      (fun τ ↦ stageCost Q R (y_tail τ) (funnelFeedback N α c (T - h) τ (y_tail τ)))
      volume 0 (H - h) := by
    have hint_shift : IntervalIntegrable
        (fun τ ↦ stageCost Q R (y (τ + h)) (funnelFeedback N α c T (τ + h) (y (τ + h))))
        volume 0 (H - h) := by simpa only [sub_self] using hint_hH.comp_add_right h
    exact hint_shift.congr fun τ hτ ↦ by
      rw [uIoc_of_le hH_sub] at hτ; exact (heq_left ⟨hτ.1.le, hτ.2⟩).symm
  have hint_tail_right : IntervalIntegrable
      (fun τ ↦ stageCost Q R (y_tail τ) (funnelFeedback N α c (T - h) τ (y_tail τ)))
      volume (H - h) H :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr fun τ hτ ↦ by
      rw [uIoc_of_le (sub_le_self H hh)] at hτ; exact (heq_right ⟨hτ.1.le, hτ.2⟩).symm
  have hint_left_val : (∫ τ in (0 : ℝ)..(H - h),
      stageCost Q R (y_tail τ) (funnelFeedback N α c (T - h) τ (y_tail τ))) =
      ∫ τ in h..H, stageCost Q R (y τ) (funnelFeedback N α c T τ (y τ)) := by
    rw [intervalIntegral.integral_congr (heq_left.mono (uIcc_of_le hH_sub).subset),
      intervalIntegral.integral_comp_add_right
        (fun τ ↦ stageCost Q R (y τ) (funnelFeedback N α c T τ (y τ))) h,
      zero_add, sub_add_cancel]
  have hint_right_val : (∫ τ in (H - h)..H,
      stageCost Q R (y_tail τ) (funnelFeedback N α c (T - h) τ (y_tail τ))) = 0 := by
    rw [intervalIntegral.integral_congr (heq_right.mono (uIcc_of_le (sub_le_self H hh)).subset),
      intervalIntegral.integral_const, smul_eq_mul, mul_zero]
  have htail_eq : (∫ τ in (0 : ℝ)..H,
      stageCost Q R (y_tail τ) (funnelFeedback N α c (T - h) τ (y_tail τ))) =
      ∫ τ in h..H, stageCost Q R (y τ) (funnelFeedback N α c T τ (y τ)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_tail_left hint_tail_right,
      hint_left_val, hint_right_val, add_zero]
  rw [← hsplit, htail_eq]; ring

/-- Cost shift identity for `h < T ≤ H` (Lemma 6, lines 526–531):
`J_H(ŷ, c, T) = ∫_0^h ℓ(y(τ), u(τ)) dτ + J_H(y(h), c, T - h)` for the shifted tail solution. -/
theorem mpfcCost_shift_eq {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf : InSystemClassS f)
    (Q R : Matrix (Fin m) (Fin m) ℝ)
    {α N : ℝ → ℝ} {c T H h : ℝ} (hc : 0 < c) (hh : 0 ≤ h) (hhT : h < T) (hTH : T ≤ H)
    (hα : IsAdmissibleAlpha c α) (hN : IsAdmissibleNussbaum N)
    {y_hat : StateVec m} {y : ℝ → StateVec m}
    (hy : IsPredictedFunnelSol f α N c T H y_hat y) :
    mpfcCost Q R y (fun τ ↦ funnelFeedback N α c T τ (y τ)) H c T =
      (∫ τ in (0 : ℝ)..h, stageCost Q R (y τ) (funnelFeedback N α c T τ (y τ))) +
        mpfcCost Q R (fun τ ↦ if τ ≤ H - h then y (τ + h) else 0)
          (fun τ ↦ funnelFeedback N α c (T - h) τ
            (if τ ≤ H - h then y (τ + h) else 0)) H c (T - h) :=
  mpfcCost_shift_eq_aux hf Q R hc hh hhT hTH hα hN hy
    (fun _ hτ ↦ ite_eq_left_iff.mpr fun hnot ↦ (hnot hτ).elim)
    (fun _ hτ ↦ ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt hτ hle).elim)

/-- Cost identity when `T ≤ h ≤ H`: the predicted trajectory already vanishes by time `h`, so
`y(h) = 0` and `J_H(ŷ, c, T) = ∫_0^h ℓ(y(τ), u(τ)) dτ + c`. -/
theorem mpfcCost_le_h_eq {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf : InSystemClassS f)
    (Q R : Matrix (Fin m) (Fin m) ℝ)
    {α N : ℝ → ℝ} {c T h H : ℝ} (hc : 0 < c) (hT : 0 < T) (hTh : T ≤ h) (hhH : h ≤ H)
    (hα : IsAdmissibleAlpha c α) (hN : IsAdmissibleNussbaum N)
    {y_hat : StateVec m} {y : ℝ → StateVec m}
    (hy : IsPredictedFunnelSol f α N c T H y_hat y) :
    y h = 0 ∧
      mpfcCost Q R y (fun τ ↦ funnelFeedback N α c T τ (y τ)) H c T =
        (∫ τ in (0 : ℝ)..h, stageCost Q R (y τ) (funnelFeedback N α c T τ (y τ))) + c := by
  have hint_all := isPredictedFunnelSol_stageCost_integrable hf Q R hc hT (hTh.trans hhH) hα hN hy
  rw [isPredictedFunnelSol_iff] at hy
  refine ⟨hy.2.2.2 h ⟨hTh, hhH⟩, ?_⟩
  rw [mpfcCost_of_pos Q R y _ H c hT]
  have hh0 : 0 ≤ h := hT.le.trans hTh
  have hint_0h : IntervalIntegrable
      (fun τ ↦ stageCost Q R (y τ) (funnelFeedback N α c T τ (y τ))) volume 0 h :=
    hint_all.mono_set (by
      rw [uIcc_of_le hh0, uIcc_of_le (hh0.trans hhH)]; exact Icc_subset_Icc_right hhH)
  have hint_hH : IntervalIntegrable
      (fun τ ↦ stageCost Q R (y τ) (funnelFeedback N α c T τ (y τ))) volume h H :=
    hint_all.mono_set (by
      rw [uIcc_of_le hhH, uIcc_of_le (hh0.trans hhH)]; exact Icc_subset_Icc_left hh0)
  have hzero_hH : EqOn (fun τ ↦ stageCost Q R (y τ) (funnelFeedback N α c T τ (y τ)))
      (fun _ ↦ (0 : ℝ)) (uIcc h H) := fun τ hτ ↦ by
    rw [uIcc_of_le hhH] at hτ
    dsimp only
    rw [funnelFeedback_apply_of_ge (c := c) N α (hTh.trans hτ.1) (y τ),
      hy.2.2.2 τ ⟨hTh.trans hτ.1, hτ.2⟩, stageCost_zero]
  have hint_val : (∫ τ in h..H, stageCost Q R (y τ) (funnelFeedback N α c T τ (y τ))) = 0 := by
    rw [intervalIntegral.integral_congr hzero_hH, intervalIntegral.integral_const,
      smul_eq_mul, mul_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_0h hint_hH, hint_val, add_zero]

end TimeShiftInvariance

section ValueFunction

/-- Optimal MPFC value function `V_H(t, ŷ) := inf_{(c, T) ∈ ℱ_H(t, ŷ)} J_H(ŷ, c, T)`
(Section 3.2, line 355). -/
noncomputable def mpfcValueFunction {m : ℕ} (ψ : OuterFunnel)
    (Q R : Matrix (Fin m) (Fin m) ℝ)
    (f : StateVec m × StateVec m → StateVec m)
    (α : ℝ → ℝ → ℝ) (N : ℝ → ℝ) (H t : ℝ) (y_hat : StateVec m) : ℝ :=
  sInf { J | ∃ p ∈ feasibleSet ψ H t y_hat, ∃ y,
    IsPredictedFunnelSol f (α p.1) N p.1 p.2 H y_hat y ∧
    J = mpfcCost Q R y (fun τ ↦ funnelFeedback N (α p.1) p.1 p.2 τ (y τ)) H p.1 p.2 }

theorem mpfcValueFunction_def {m : ℕ} (ψ : OuterFunnel)
    (Q R : Matrix (Fin m) (Fin m) ℝ)
    (f : StateVec m × StateVec m → StateVec m) (α : ℝ → ℝ → ℝ) (N : ℝ → ℝ) :
    mpfcValueFunction ψ Q R f α N = fun H t y_hat ↦
      sInf { J | ∃ p ∈ feasibleSet ψ H t y_hat, ∃ y,
        IsPredictedFunnelSol f (α p.1) N p.1 p.2 H y_hat y ∧
        J = mpfcCost Q R y (fun τ ↦ funnelFeedback N (α p.1) p.1 p.2 τ (y τ)) H p.1 p.2 } := by
  rfl

theorem mpfcValueFunction_apply {m : ℕ} (ψ : OuterFunnel)
    (Q R : Matrix (Fin m) (Fin m) ℝ) (f : StateVec m × StateVec m → StateVec m)
    (α : ℝ → ℝ → ℝ) (N : ℝ → ℝ) (H t : ℝ) (y_hat : StateVec m) :
    mpfcValueFunction ψ Q R f α N H t y_hat =
      sInf { J | ∃ p ∈ feasibleSet ψ H t y_hat, ∃ y,
        IsPredictedFunnelSol f (α p.1) N p.1 p.2 H y_hat y ∧
        J = mpfcCost Q R y (fun τ ↦ funnelFeedback N (α p.1) p.1 p.2 τ (y τ)) H p.1 p.2 } := by
  rfl

/-- Non-negativity of `mpfcValueFunction` when `Q, R` are positive semi-definite and `0 ≤ H`. -/
theorem mpfcValueFunction_nonneg {m : ℕ} {ψ : OuterFunnel}
    {Q R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (f : StateVec m × StateVec m → StateVec m) (α : ℝ → ℝ → ℝ) (N : ℝ → ℝ)
    {H : ℝ} (hH : 0 ≤ H) (t : ℝ) (y_hat : StateVec m) :
    0 ≤ mpfcValueFunction ψ Q R f α N H t y_hat := by
  rw [mpfcValueFunction_apply]
  refine Real.sInf_nonneg ?_
  rintro J ⟨p, hp, y, _, rfl⟩
  rw [show p = (p.1, p.2) from rfl, mem_feasibleSet_iff] at hp
  exact mpfcCost_nonneg hQ hR y _ hH hp.1.le p.2

/-- Any feasible `(p, y)` gives an upper bound `V_H(t, ŷ) ≤ J_H(ŷ, p.1, p.2)`. -/
theorem mpfcValueFunction_le_of_isPredictedFunnelSol {m : ℕ} {ψ : OuterFunnel}
    {Q R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    {f : StateVec m × StateVec m → StateVec m} {α : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
    {H t : ℝ} (hH : 0 ≤ H) {y_hat : StateVec m} {p : ℝ × ℝ}
    (hp : p ∈ feasibleSet ψ H t y_hat) {y : ℝ → StateVec m}
    (hy : IsPredictedFunnelSol f (α p.1) N p.1 p.2 H y_hat y) :
    mpfcValueFunction ψ Q R f α N H t y_hat ≤
      mpfcCost Q R y (fun τ ↦ funnelFeedback N (α p.1) p.1 p.2 τ (y τ)) H p.1 p.2 := by
  rw [mpfcValueFunction_apply]
  refine csInf_le ⟨0, ?_⟩ ⟨p, hp, y, hy, rfl⟩
  rintro J ⟨q, hq, z, _, rfl⟩
  rw [show q = (q.1, q.2) from rfl, mem_feasibleSet_iff] at hq
  exact mpfcCost_nonneg hQ hR z _ hH hq.1.le q.2

private lemma funnelFeedback_zero_eq {m : ℕ} (N α : ℝ → ℝ) (c T : ℝ) :
    (fun τ ↦ funnelFeedback N α c T τ (0 : StateVec m)) = fun _ ↦ 0 := by
  refine funext fun τ ↦ ?_
  rcases lt_or_ge τ T with h | h
  · rw [funnelFeedback_apply_of_lt (c := c) N α h, smul_zero]
  · exact funnelFeedback_apply_of_ge (c := c) N α h 0

/-- At equilibrium `ŷ = 0`, for any `t ≥ 0`, `H > 0`, and bound `b > 0`, there exists `c > 0`
such that `(c, H) ∈ ℱ_H(t, 0)`, the zero trajectory solves the predicted closed-loop system, and
`J_H(0, c, H) ≤ b` (Theorem 5 Step 3.2, lines 493–495). -/
theorem exists_feasible_zero_cost_le {m : ℕ} {ψ : OuterFunnel} (hψ : IsValidOuterFunnel ψ)
    (Q R : Matrix (Fin m) (Fin m) ℝ)
    {f : StateVec m × StateVec m → StateVec m} (hf0 : f (0, 0) = 0)
    (α : ℝ → ℝ → ℝ) (N : ℝ → ℝ)
    {H t b : ℝ} (hH : 0 < H) (ht : 0 ≤ t) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧
      (c, H) ∈ feasibleSet ψ H t (0 : StateVec m) ∧
      IsPredictedFunnelSol f (α c) N c H H (0 : StateVec m) (fun _ ↦ 0) ∧
      mpfcCost Q R (fun _ ↦ 0) (fun _ ↦ 0) H c H ≤ b := by
  have hc_exists : ∃ c : ℝ, 0 < c ∧ c ≤ b ∧ (c, H) ∈ feasibleSet ψ H t (0 : StateVec m) := by
    cases ψ with
    | none =>
      refine ⟨b, hb, le_rfl, ?_⟩
      rw [mem_feasibleSet_iff]
      refine ⟨hb, hH, le_rfl, ?_, fun _ _ ↦ OuterFunnel.le_none _ _⟩
      rw [norm_zero, funnelBoundary_zero]; exact mul_pos hb hH
    | some ψ₀ =>
      rw [isValidOuterFunnel_some_iff] at hψ
      rcases hψ with ⟨hdiff, _, hpos⟩
      have hcont : ContinuousOn ψ₀ (Icc t (t + H)) := fun s hs ↦
        (hdiff s (le_trans ht hs.1)).continuousWithinAt.mono fun _ hu ↦ le_trans ht hu.1
      have hne : (Icc t (t + H)).Nonempty :=
        ⟨t, left_mem_Icc.mpr (le_add_of_nonneg_right hH.le)⟩
      obtain ⟨s_min, hs_min, hs_isMin⟩ := isCompact_Icc.exists_isMinOn hne hcont
      have hm_pos : 0 < ψ₀ s_min := hpos s_min (le_trans ht hs_min.1)
      let c : ℝ := min (ψ₀ s_min / H) b
      have hc_pos : 0 < c := lt_min (div_pos hm_pos hH) hb
      refine ⟨c, hc_pos, min_le_right _ _, ?_⟩
      rw [mem_feasibleSet_iff]
      refine ⟨hc_pos, hH, le_rfl, ?_, fun τ hτ ↦ ?_⟩
      · rw [norm_zero, funnelBoundary_zero]; exact mul_pos hc_pos hH
      · rw [OuterFunnel.le_some, funnelBoundary_apply]
        have hcH : c * H ≤ ψ₀ s_min := (le_div_iff₀ hH).mp (min_le_left _ _)
        calc c * (H - τ)
          _ ≤ c * H := mul_le_mul_of_nonneg_left (by linarith [hτ.1]) hc_pos.le
          _ ≤ ψ₀ s_min := hcH
          _ ≤ ψ₀ (t + τ) := hs_isMin ⟨le_add_of_nonneg_right hτ.1, by linarith [hτ.2]⟩
  obtain ⟨c, hc_pos, hc_le, hmem⟩ := hc_exists
  have hsol : IsPredictedFunnelSol f (α c) N c H H (0 : StateVec m) (fun _ ↦ 0) := by
    rw [isPredictedFunnelSol_iff]
    refine ⟨?_, rfl, fun τ hτ ↦ ?_, fun _ _ ↦ rfl⟩
    · rw [funnelFeedback_zero_eq, isCaratheodorySolOn_iff]
      refine ⟨continuousOn_const, fun s _ ↦ by simp only [hf0]; exact intervalIntegrable_const,
        fun s _ ↦ by simp only [hf0, intervalIntegral.integral_zero, add_zero]⟩
    · rw [norm_zero, funnelBoundary_apply]; exact mul_pos hc_pos (sub_pos.mpr hτ.2)
  have hcost : mpfcCost Q R (fun _ ↦ (0 : StateVec m)) (fun _ ↦ 0) H c H ≤ b := by
    rw [mpfcCost_of_pos Q R _ _ H c hH]
    simpa only [stageCost_zero, intervalIntegral.integral_zero, zero_add] using hc_le
  exact ⟨c, hc_pos, hmem, hsol, hcost⟩

/-- Value function vanishes at equilibrium: `V_H(t, 0) = 0` for all `t ≥ 0` and `H > 0`
(Theorem 5 Step 3.2, line 494). -/
theorem mpfcValueFunction_zero_eq_zero {m : ℕ} {ψ : OuterFunnel} (hψ : IsValidOuterFunnel ψ)
    {Q R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    {f : StateVec m × StateVec m → StateVec m} (hf0 : f (0, 0) = 0)
    (α : ℝ → ℝ → ℝ) (N : ℝ → ℝ) {H t : ℝ} (hH : 0 < H) (ht : 0 ≤ t) :
    mpfcValueFunction ψ Q R f α N H t (0 : StateVec m) = 0 := by
  refine le_antisymm ?_ (mpfcValueFunction_nonneg hQ hR f α N hH.le t 0)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨c, _, hmem, hsol, _⟩ := exists_feasible_zero_cost_le hψ Q R hf0 α N hH ht hε
  have hle := mpfcValueFunction_le_of_isPredictedFunnelSol hQ hR hH.le hmem hsol
  rw [funnelFeedback_zero_eq] at hle
  linarith

end ValueFunction

section ClosedLoopAlgorithm

/-- Closed-loop MPFC sequence predicate (Algorithm 4, `alg:fmpc`, lines 360–393):
`(cStar, TStar, yPred)` records the sequence of optimal funnel parameters `(c_i^*, T_i^*)` and
predicted solutions `yPred i : ℝ → ℝ^m` on `[0, H]` starting at `ŷ_0 = y₀` and
`ŷ_{i+1} = yPred i h`, satisfying feasibility `(6)`, predicted funnel dynamics `(7)`, value
approximation `V_H(t_i, ŷ_i) < V̂_H(t_i, ŷ_i)`, initial cost bound `J_0 ≤ V̂_H(0, y₀)`,
and recursive cost descent `(9)`. -/
def IsMPFCClosedLoop {m : ℕ}
    (f : StateVec m × StateVec m → StateVec m) (ψ : OuterFunnel)
    (Q R : Matrix (Fin m) (Fin m) ℝ) (α : ℝ → ℝ → ℝ) (N : ℝ → ℝ)
    (h H : ℝ) (y₀ : StateVec m) (V_hat : ℝ → StateVec m → ℝ)
    (cStar TStar : ℕ → ℝ) (yPred : ℕ → ℝ → StateVec m) : Prop :=
  yPred 0 0 = y₀ ∧
    (∀ i : ℕ, yPred (i + 1) 0 = yPred i h) ∧
    (∀ i : ℕ, (cStar i, TStar i) ∈ feasibleSet ψ H (samplingTime h i) (yPred i 0)) ∧
    (∀ i : ℕ, IsPredictedFunnelSol f (α (cStar i)) N (cStar i) (TStar i) H
      (yPred i 0) (yPred i)) ∧
    (∀ i : ℕ, mpfcValueFunction ψ Q R f α N H (samplingTime h i) (yPred i 0) <
      V_hat (samplingTime h i) (yPred i 0)) ∧
    mpfcCost Q R (yPred 0)
      (fun τ ↦ funnelFeedback N (α (cStar 0)) (cStar 0) (TStar 0) τ (yPred 0 τ))
      H (cStar 0) (TStar 0) ≤ V_hat 0 y₀ ∧
    (∀ i : ℕ, mpfcCost Q R (yPred (i + 1))
      (fun τ ↦ funnelFeedback N (α (cStar (i + 1))) (cStar (i + 1)) (TStar (i + 1))
        τ (yPred (i + 1) τ))
      H (cStar (i + 1)) (TStar (i + 1)) ≤
      min (mpfcCost Q R (fun τ ↦ if τ ≤ H - h then yPred i (τ + h) else 0)
        (fun τ ↦ funnelFeedback N (α (cStar i)) (cStar i) (TStar i - h) τ
          (if τ ≤ H - h then yPred i (τ + h) else 0)) H (cStar i) (TStar i - h))
        (V_hat (samplingTime h (i + 1)) (yPred (i + 1) 0)))

theorem isMPFCClosedLoop_def {m : ℕ}
    (f : StateVec m × StateVec m → StateVec m) (ψ : OuterFunnel)
    (Q R : Matrix (Fin m) (Fin m) ℝ) (α : ℝ → ℝ → ℝ) (N : ℝ → ℝ)
    (h H : ℝ) (y₀ : StateVec m) (V_hat : ℝ → StateVec m → ℝ)
    (cStar TStar : ℕ → ℝ) (yPred : ℕ → ℝ → StateVec m) :
    IsMPFCClosedLoop f ψ Q R α N h H y₀ V_hat cStar TStar yPred =
      (yPred 0 0 = y₀ ∧ (∀ i : ℕ, yPred (i + 1) 0 = yPred i h) ∧
        (∀ i : ℕ, (cStar i, TStar i) ∈ feasibleSet ψ H (samplingTime h i) (yPred i 0)) ∧
        (∀ i : ℕ, IsPredictedFunnelSol f (α (cStar i)) N (cStar i) (TStar i) H
          (yPred i 0) (yPred i)) ∧
        (∀ i : ℕ, mpfcValueFunction ψ Q R f α N H (samplingTime h i) (yPred i 0) <
          V_hat (samplingTime h i) (yPred i 0)) ∧
        mpfcCost Q R (yPred 0)
          (fun τ ↦ funnelFeedback N (α (cStar 0)) (cStar 0) (TStar 0) τ (yPred 0 τ))
          H (cStar 0) (TStar 0) ≤ V_hat 0 y₀ ∧
        (∀ i : ℕ, mpfcCost Q R (yPred (i + 1))
          (fun τ ↦ funnelFeedback N (α (cStar (i + 1))) (cStar (i + 1)) (TStar (i + 1))
            τ (yPred (i + 1) τ))
          H (cStar (i + 1)) (TStar (i + 1)) ≤
          min (mpfcCost Q R (fun τ ↦ if τ ≤ H - h then yPred i (τ + h) else 0)
            (fun τ ↦ funnelFeedback N (α (cStar i)) (cStar i) (TStar i - h) τ
              (if τ ≤ H - h then yPred i (τ + h) else 0)) H (cStar i) (TStar i - h))
            (V_hat (samplingTime h (i + 1)) (yPred (i + 1) 0)))) := by rfl

@[simp]
theorem isMPFCClosedLoop_iff {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} {ψ : OuterFunnel}
    {Q R : Matrix (Fin m) (Fin m) ℝ} {α : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
    {h H : ℝ} {y₀ : StateVec m} {V_hat : ℝ → StateVec m → ℝ}
    {cStar TStar : ℕ → ℝ} {yPred : ℕ → ℝ → StateVec m} :
    IsMPFCClosedLoop f ψ Q R α N h H y₀ V_hat cStar TStar yPred ↔
      (yPred 0 0 = y₀ ∧ (∀ i : ℕ, yPred (i + 1) 0 = yPred i h) ∧
        (∀ i : ℕ, (cStar i, TStar i) ∈ feasibleSet ψ H (samplingTime h i) (yPred i 0)) ∧
        (∀ i : ℕ, IsPredictedFunnelSol f (α (cStar i)) N (cStar i) (TStar i) H
          (yPred i 0) (yPred i)) ∧
        (∀ i : ℕ, mpfcValueFunction ψ Q R f α N H (samplingTime h i) (yPred i 0) <
          V_hat (samplingTime h i) (yPred i 0)) ∧
        mpfcCost Q R (yPred 0)
          (fun τ ↦ funnelFeedback N (α (cStar 0)) (cStar 0) (TStar 0) τ (yPred 0 τ))
          H (cStar 0) (TStar 0) ≤ V_hat 0 y₀ ∧
        (∀ i : ℕ, mpfcCost Q R (yPred (i + 1))
          (fun τ ↦ funnelFeedback N (α (cStar (i + 1))) (cStar (i + 1)) (TStar (i + 1))
            τ (yPred (i + 1) τ))
          H (cStar (i + 1)) (TStar (i + 1)) ≤
          min (mpfcCost Q R (fun τ ↦ if τ ≤ H - h then yPred i (τ + h) else 0)
            (fun τ ↦ funnelFeedback N (α (cStar i)) (cStar i) (TStar i - h) τ
              (if τ ≤ H - h then yPred i (τ + h) else 0)) H (cStar i) (TStar i - h))
            (V_hat (samplingTime h (i + 1)) (yPred (i + 1) 0)))) := by exact Iff.rfl

private lemma outerFunnel_lt_of_lt_of_le {ψ : OuterFunnel} {a b t : ℝ}
    (hab : a < b) (hψ : ψ.Le b t) : ψ.Lt a t := by
  cases ψ with
  | none => exact OuterFunnel.lt_none a t
  | some ψ₀ =>
    rw [OuterFunnel.le_some] at hψ; rw [OuterFunnel.lt_some]; exact lt_of_lt_of_le hab hψ

private lemma outerFunnel_le_trans {ψ : OuterFunnel} {a b t : ℝ}
    (hab : a ≤ b) (hψ : ψ.Le b t) : ψ.Le a t := by
  cases ψ with
  | none => exact OuterFunnel.le_none _ _
  | some ψ₀ => rw [OuterFunnel.le_some] at hψ ⊢; exact hab.trans hψ

private lemma outerFunnel_lt_zero {ψ : OuterFunnel} (hψ : IsValidOuterFunnel ψ)
    {t : ℝ} (ht : 0 ≤ t) : ψ.Lt 0 t := by
  cases ψ with
  | none => exact OuterFunnel.lt_none 0 t
  | some ψ₀ => rw [isValidOuterFunnel_some_iff] at hψ; rw [OuterFunnel.lt_some]; exact hψ.2.2 t ht

private lemma outerFunnel_le_zero {ψ : OuterFunnel} (hψ : IsValidOuterFunnel ψ)
    {t : ℝ} (ht : 0 ≤ t) : ψ.Le 0 t := by
  cases ψ with
  | none => exact OuterFunnel.le_none 0 t
  | some ψ₀ =>
    rw [isValidOuterFunnel_some_iff] at hψ; rw [OuterFunnel.le_some]; exact (hψ.2.2 t ht).le

private lemma isPredictedFunnelSol_next_lt_outerFunnel {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} {ψ : OuterFunnel}
    (hψ : IsValidOuterFunnel ψ) {α N : ℝ → ℝ}
    {h H : ℝ} (hh : 0 < h) (hH : h ≤ H) {i : ℕ}
    {c_i T_i : ℝ} {yPred_i : ℝ → StateVec m}
    (hp_i : (c_i, T_i) ∈ feasibleSet ψ H (samplingTime h i) (yPred_i 0))
    (hy_i : IsPredictedFunnelSol f α N c_i T_i H (yPred_i 0) yPred_i) :
    ψ.Lt ‖yPred_i h‖ (samplingTime h (i + 1)) := by
  rw [mem_feasibleSet_iff] at hp_i
  rw [isPredictedFunnelSol_iff] at hy_i
  rcases lt_or_ge h T_i with hlt | hge
  · have h1 : ‖yPred_i h‖ < funnelBoundary c_i T_i h := hy_i.2.2.1 h ⟨hh.le, hlt⟩
    have h2 : ψ.Le (funnelBoundary c_i T_i h) (samplingTime h i + h) :=
      hp_i.2.2.2.2 h ⟨hh.le, hlt⟩
    rw [← samplingTime_succ h i] at h2
    exact outerFunnel_lt_of_lt_of_le h1 h2
  · rw [hy_i.2.2.2 h ⟨hge, hH⟩, norm_zero]
    exact outerFunnel_lt_zero hψ (samplingTime_nonneg hh.le (i + 1))

/-- **Theorem 5 (`lemma:FMPCAlgRecFeasible`), Step 3.1**: Initial feasibility of Algorithm 4 at
`t_0 = 0`. -/
theorem mpfc_initial_feasible {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf : InSystemClassS f)
    {ψ : OuterFunnel} (hψ : IsValidOuterFunnel ψ)
    {Q R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    {α : ℝ → ℝ → ℝ} {N : ℝ → ℝ} {H : ℝ} (hH : 0 < H)
    (hN : IsAdmissibleNussbaum N) (hα : ∀ c > 0, IsAdmissibleAlpha c (α c))
    {y₀ : StateVec m} (hy₀ : ψ.Lt ‖y₀‖ 0)
    {V_hat : ℝ → StateVec m → ℝ}
    (hV_hat : mpfcValueFunction ψ Q R f α N H 0 y₀ < V_hat 0 y₀) :
    ∃ c₀ T₀ : ℝ, ∃ yPred₀ : ℝ → StateVec m,
      (c₀, T₀) ∈ feasibleSet ψ H 0 y₀ ∧
      IsPredictedFunnelSol f (α c₀) N c₀ T₀ H y₀ yPred₀ ∧
      mpfcCost Q R yPred₀
        (fun τ ↦ funnelFeedback N (α c₀) c₀ T₀ τ (yPred₀ τ)) H c₀ T₀ ≤ V_hat 0 y₀ := by
  let S : Set ℝ :=
    { J | ∃ p ∈ feasibleSet ψ H 0 y₀, ∃ y,
      IsPredictedFunnelSol f (α p.1) N p.1 p.2 H y₀ y ∧
      J = mpfcCost Q R y (fun τ ↦ funnelFeedback N (α p.1) p.1 p.2 τ (y τ)) H p.1 p.2 }
  have hS_ne : S.Nonempty := by
    obtain ⟨p, hp⟩ := feasibleSet_nonempty_of_lt hψ hH le_rfl hy₀
    have hp' := hp
    rw [show p = (p.1, p.2) from rfl, mem_feasibleSet_iff] at hp'
    obtain ⟨y, hy⟩ := isPredictedFunnelSol_exists hf hp'.1 hp'.2.1 hp'.2.2.1
      (hα p.1 hp'.1) hN hp'.2.2.2.1
    exact ⟨_, p, hp, y, hy, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro J ⟨p, hp, y, _, rfl⟩
    rw [show p = (p.1, p.2) from rfl, mem_feasibleSet_iff] at hp
    exact mpfcCost_nonneg hQ hR y _ hH.le hp.1.le p.2
  rw [mpfcValueFunction_apply] at hV_hat
  obtain ⟨J, ⟨p, hp, y, hy, rfl⟩, hJ_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hV_hat
  exact ⟨p.1, p.2, y, hp, hy, hJ_lt.le⟩

/-- **Theorem 5 (`lemma:FMPCAlgRecFeasible`), Step 3.2**: Recursive feasibility step at `t_{i+1}`,
handling both `T_i ≤ h` and `h < T_i`. -/
theorem mpfc_recursive_step {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf : InSystemClassS f)
    {ψ : OuterFunnel} (hψ : IsValidOuterFunnel ψ)
    {Q R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    {α : ℝ → ℝ → ℝ} {N : ℝ → ℝ} {h H : ℝ} (hh : 0 < h) (hH : h ≤ H)
    {V_hat : ℝ → StateVec m → ℝ}
    (i : ℕ) {c_i T_i : ℝ} {yPred_i : ℝ → StateVec m}
    (hp_i : (c_i, T_i) ∈ feasibleSet ψ H (samplingTime h i) (yPred_i 0))
    (hy_i : IsPredictedFunnelSol f (α c_i) N c_i T_i H (yPred_i 0) yPred_i)
    (hV_hat :
      mpfcValueFunction ψ Q R f α N H (samplingTime h (i + 1)) (yPred_i h) <
        V_hat (samplingTime h (i + 1)) (yPred_i h)) :
    ∃ c_next T_next : ℝ, ∃ yPred_next : ℝ → StateVec m,
      (c_next, T_next) ∈ feasibleSet ψ H (samplingTime h (i + 1)) (yPred_i h) ∧
      IsPredictedFunnelSol f (α c_next) N c_next T_next H (yPred_i h) yPred_next ∧
      mpfcCost Q R yPred_next
        (fun τ ↦ funnelFeedback N (α c_next) c_next T_next τ (yPred_next τ))
        H c_next T_next ≤
      min
        (mpfcCost Q R (fun τ ↦ if τ ≤ H - h then yPred_i (τ + h) else 0)
          (fun τ ↦ funnelFeedback N (α c_i) c_i (T_i - h) τ
            (if τ ≤ H - h then yPred_i (τ + h) else 0))
          H c_i (T_i - h))
        (V_hat (samplingTime h (i + 1)) (yPred_i h)) := by
  have hH_pos : 0 < H := hh.trans_le hH
  have ht_nn : 0 ≤ samplingTime h (i + 1) := samplingTime_nonneg hh.le (i + 1)
  have hp_i' := hp_i
  rw [mem_feasibleSet_iff] at hp_i'
  have hc_pos : 0 < c_i := hp_i'.1
  have hf0 : f (0, 0) = 0 := (inSystemClassS_iff.mp hf).2
  rcases le_or_gt T_i h with hTi_le | hTi_gt
  · have hy_h_zero : yPred_i h = 0 :=
      (isPredictedFunnelSol_iff.mp hy_i).2.2.2 h ⟨hTi_le, hH⟩
    have hV_zero := mpfcValueFunction_zero_eq_zero hψ hQ hR hf0 α N hH_pos ht_nn
    rw [hy_h_zero, hV_zero] at hV_hat
    obtain ⟨c_next, _, hmem_next, hsol_next, hcost_next⟩ :=
      exists_feasible_zero_cost_le hψ Q R hf0 α N hH_pos ht_nn (lt_min hc_pos hV_hat)
    have hshift_cost :
        mpfcCost Q R (fun τ ↦ if τ ≤ H - h then yPred_i (τ + h) else 0)
          (fun τ ↦ funnelFeedback N (α c_i) c_i (T_i - h) τ
            (if τ ≤ H - h then yPred_i (τ + h) else 0))
          H c_i (T_i - h) = c_i :=
      mpfcCost_of_le_zero Q R _ _ H c_i (sub_nonpos.mpr hTi_le)
    refine ⟨c_next, H, fun _ ↦ 0, ?_, ?_, ?_⟩
    · rw [hy_h_zero]; exact hmem_next
    · rw [hy_h_zero]; exact hsol_next
    · rw [hy_h_zero, hshift_cost, funnelFeedback_zero_eq]; exact hcost_next
  · let y_tail : ℝ → StateVec m := fun τ ↦ if τ ≤ H - h then yPred_i (τ + h) else 0
    let u_tail : ℝ → StateVec m := fun τ ↦ funnelFeedback N (α c_i) c_i (T_i - h) τ (y_tail τ)
    have hsol_tail := isPredictedFunnelSol_shift hf0 hh.le hTi_gt hp_i'.2.2.1 hy_i
    have hy_tail_bd : ‖yPred_i h‖ < funnelBoundary c_i (T_i - h) 0 := by
      have h1 := (isPredictedFunnelSol_iff.mp hy_i).2.2.1 h ⟨hh.le, hTi_gt⟩
      have hbd : funnelBoundary c_i (T_i - h) 0 = funnelBoundary c_i T_i h := by
        simp only [funnelBoundary_apply]; ring
      rwa [hbd]
    have hmem_tail :
        (c_i, T_i - h) ∈ feasibleSet ψ H (samplingTime h (i + 1)) (yPred_i h) := by
      rw [samplingTime_succ h i]
      have hs := feasibleSet_shift hh.le hp_i hTi_gt hy_tail_bd
      exact hs.2 hs.1
    let J_shift : ℝ := mpfcCost Q R y_tail u_tail H c_i (T_i - h)
    rcases le_or_gt J_shift (V_hat (samplingTime h (i + 1)) (yPred_i h)) with hle | hlt
    · exact ⟨c_i, T_i - h, y_tail, hmem_tail, hsol_tail, le_min le_rfl hle⟩
    · let S : Set ℝ :=
        { J | ∃ p ∈ feasibleSet ψ H (samplingTime h (i + 1)) (yPred_i h), ∃ y,
          IsPredictedFunnelSol f (α p.1) N p.1 p.2 H (yPred_i h) y ∧
          J = mpfcCost Q R y (fun τ ↦ funnelFeedback N (α p.1) p.1 p.2 τ (y τ)) H p.1 p.2 }
      have hS_ne : S.Nonempty := ⟨J_shift, (c_i, T_i - h), hmem_tail, y_tail, hsol_tail, rfl⟩
      have hS_bdd : BddBelow S := by
        refine ⟨0, ?_⟩
        rintro J ⟨p, hp, y, _, rfl⟩
        rw [show p = (p.1, p.2) from rfl, mem_feasibleSet_iff] at hp
        exact mpfcCost_nonneg hQ hR y _ hH_pos.le hp.1.le p.2
      rw [mpfcValueFunction_apply] at hV_hat
      obtain ⟨J_next, ⟨p, hp_next, y_next, hy_next, rfl⟩, hJ_lt⟩ :=
        (csInf_lt_iff hS_bdd hS_ne).mp hV_hat
      exact ⟨p.1, p.2, y_next, hp_next, hy_next, le_min (hJ_lt.le.trans hlt.le) hJ_lt.le⟩

/-- Funnel containment eq. `(11)` for the predicted closed-loop trajectory `yPred i` of any
`IsMPFCClosedLoop` sequence on `[t_i, t_{i+1}]`. -/
theorem mpfc_predicted_funnel_containment {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} {ψ : OuterFunnel} (hψ : IsValidOuterFunnel ψ)
    {Q R : Matrix (Fin m) (Fin m) ℝ} {α : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
    {h H : ℝ} (hh : 0 < h) (hH : h ≤ H)
    {y₀ : StateVec m} {V_hat : ℝ → StateVec m → ℝ}
    {cStar TStar : ℕ → ℝ} {yPred : ℕ → ℝ → StateVec m}
    (hcl : IsMPFCClosedLoop f ψ Q R α N h H y₀ V_hat cStar TStar yPred) :
    ∀ i : ℕ, ∀ t ∈ Icc (samplingTime h i) (samplingTime h (i + 1)),
      ‖yPred i (t - samplingTime h i)‖ ≤
          max 0 (funnelBoundary (cStar i) (TStar i) (t - samplingTime h i)) ∧
        ψ.Le (max 0 (funnelBoundary (cStar i) (TStar i) (t - samplingTime h i))) t ∧
        ψ.Le ‖yPred i (t - samplingTime h i)‖ t := by
  rw [isMPFCClosedLoop_iff] at hcl
  intro i t ht
  have hτ_nn : 0 ≤ t - samplingTime h i := sub_nonneg.mpr ht.1
  have hτ_le_H : t - samplingTime h i ≤ H := by
    have hsucc := samplingTime_succ h i; linarith [ht.2]
  have hp_i := hcl.2.2.1 i; rw [mem_feasibleSet_iff] at hp_i
  have hy_i := hcl.2.2.2.1 i; rw [isPredictedFunnelSol_iff] at hy_i
  rcases lt_or_ge (t - samplingTime h i) (TStar i) with hlt | hge
  · have hnorm := hy_i.2.2.1 (t - samplingTime h i) ⟨hτ_nn, hlt⟩
    have hψ_bd : ψ.Le (funnelBoundary (cStar i) (TStar i) (t - samplingTime h i)) t := by
      have h1 := hp_i.2.2.2.2 (t - samplingTime h i) ⟨hτ_nn, hlt⟩
      rwa [add_sub_cancel] at h1
    rw [max_eq_right ((norm_nonneg _).trans hnorm.le)]
    exact ⟨hnorm.le, hψ_bd, outerFunnel_le_trans hnorm.le hψ_bd⟩
  · have hφ_np : funnelBoundary (cStar i) (TStar i) (t - samplingTime h i) ≤ 0 := by
      rw [funnelBoundary_apply]; exact mul_nonpos_of_nonneg_of_nonpos hp_i.1.le (by linarith)
    have h0 := outerFunnel_le_zero hψ ((samplingTime_nonneg hh.le i).trans ht.1)
    rw [hy_i.2.2.2 (t - samplingTime h i) ⟨hge, hτ_le_H⟩, norm_zero, max_eq_left hφ_np]
    exact ⟨le_rfl, h0, h0⟩

/-- **Theorem 5 (`lemma:FMPCAlgRecFeasible`)**: Full initial and recursive existence of a
closed-loop MPFC sequence `(cStar, TStar, yPred)` satisfying `IsMPFCClosedLoop` and eq. `(11)`
funnel containment on every sampling interval `[t_i, t_{i+1}]`. -/
theorem mpfc_exists_closedLoop {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf : InSystemClassS f)
    {ψ : OuterFunnel} (hψ : IsValidOuterFunnel ψ)
    {Q R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    {α : ℝ → ℝ → ℝ} {N : ℝ → ℝ} {h H : ℝ} (hh : 0 < h) (hH : h ≤ H)
    (hN : IsAdmissibleNussbaum N) (hα : ∀ c > 0, IsAdmissibleAlpha c (α c))
    {y₀ : StateVec m} (hy₀ : ψ.Lt ‖y₀‖ 0)
    {V_hat : ℝ → StateVec m → ℝ}
    (hV_hat : ∀ t : ℝ, ∀ y : StateVec m, 0 ≤ t → ψ.Lt ‖y‖ t →
      mpfcValueFunction ψ Q R f α N H t y < V_hat t y) :
    ∃ cStar TStar : ℕ → ℝ, ∃ yPred : ℕ → ℝ → StateVec m,
      IsMPFCClosedLoop f ψ Q R α N h H y₀ V_hat cStar TStar yPred ∧
      ∀ i : ℕ, ∀ t ∈ Icc (samplingTime h i) (samplingTime h (i + 1)),
        ‖yPred i (t - samplingTime h i)‖ ≤
            max 0 (funnelBoundary (cStar i) (TStar i) (t - samplingTime h i)) ∧
          ψ.Le (max 0 (funnelBoundary (cStar i) (TStar i) (t - samplingTime h i))) t ∧
          ψ.Le ‖yPred i (t - samplingTime h i)‖ t := by
  have hH_pos : 0 < H := hh.trans_le hH
  let State : ℕ → Type := fun i ↦
    { p : ℝ × ℝ × (ℝ → StateVec m) //
      (p.1, p.2.1) ∈ feasibleSet ψ H (samplingTime h i) (p.2.2 0) ∧
      IsPredictedFunnelSol f (α p.1) N p.1 p.2.1 H (p.2.2 0) p.2.2 ∧
      mpfcValueFunction ψ Q R f α N H (samplingTime h i) (p.2.2 0) <
        V_hat (samplingTime h i) (p.2.2 0) }
  have hinit_V : mpfcValueFunction ψ Q R f α N H 0 y₀ < V_hat 0 y₀ := hV_hat 0 y₀ le_rfl hy₀
  obtain ⟨c₀, T₀, yPred₀, hmem₀, hsol₀, hcost₀⟩ :=
    mpfc_initial_feasible hf hψ hQ hR hH_pos hN hα hy₀ hinit_V
  have hyPred₀_0 : yPred₀ 0 = y₀ := (isPredictedFunnelSol_iff.mp hsol₀).2.1
  let s₀ : State 0 := ⟨(c₀, T₀, yPred₀), by
    dsimp only; rw [samplingTime_zero, hyPred₀_0]; exact ⟨hmem₀, hsol₀, hinit_V⟩⟩
  have hstep_fn : ∀ (i : ℕ) (si : State i),
      { s : State (i + 1) // s.1.2.2 0 = si.1.2.2 h ∧
        mpfcCost Q R s.1.2.2
          (fun τ ↦ funnelFeedback N (α s.1.1) s.1.1 s.1.2.1 τ (s.1.2.2 τ))
          H s.1.1 s.1.2.1 ≤
        min (mpfcCost Q R (fun τ ↦ if τ ≤ H - h then si.1.2.2 (τ + h) else 0)
          (fun τ ↦ funnelFeedback N (α si.1.1) si.1.1 (si.1.2.1 - h) τ
            (if τ ≤ H - h then si.1.2.2 (τ + h) else 0)) H si.1.1 (si.1.2.1 - h))
          (V_hat (samplingTime h (i + 1)) (s.1.2.2 0)) } := by
    intro i si
    have hlt_next := isPredictedFunnelSol_next_lt_outerFunnel hψ hh hH si.2.1 si.2.2.1
    have hV_next :=
      hV_hat (samplingTime h (i + 1)) (si.1.2.2 h) (samplingTime_nonneg hh.le (i + 1)) hlt_next
    let hnext := mpfc_recursive_step hf hψ hQ hR hh hH i si.2.1 si.2.2.1 hV_next
    let c_n := Classical.choose hnext
    let hnext₁ := Classical.choose_spec hnext; let T_n := Classical.choose hnext₁
    let hnext₂ := Classical.choose_spec hnext₁; let y_n := Classical.choose hnext₂
    have hspec := Classical.choose_spec hnext₂
    have hy_n0 : y_n 0 = si.1.2.2 h := (isPredictedFunnelSol_iff.mp hspec.2.1).2.1
    refine ⟨⟨(c_n, T_n, y_n), ?_⟩, hy_n0, ?_⟩
    · dsimp only; rw [hy_n0]; exact ⟨hspec.1, hspec.2.1, hV_next⟩
    · dsimp only; rw [hy_n0]; exact hspec.2.2
  let seq : ∀ i : ℕ, State i := Nat.rec s₀ (fun i si ↦ (hstep_fn i si).1)
  let cStar : ℕ → ℝ := fun i ↦ (seq i).1.1; let TStar : ℕ → ℝ := fun i ↦ (seq i).1.2.1
  let yPred : ℕ → ℝ → StateVec m := fun i ↦ (seq i).1.2.2
  have hcl : IsMPFCClosedLoop f ψ Q R α N h H y₀ V_hat cStar TStar yPred := by
    rw [isMPFCClosedLoop_iff]
    exact ⟨hyPred₀_0, fun i ↦ (hstep_fn i (seq i)).2.1, fun i ↦ (seq i).2.1,
      fun i ↦ (seq i).2.2.1, fun i ↦ (seq i).2.2.2, hcost₀, fun i ↦ (hstep_fn i (seq i)).2.2⟩
  exact ⟨cStar, TStar, yPred, hcl, mpfc_predicted_funnel_containment hψ hh hH hcl⟩

private lemma mpfc_cost_descent {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf : InSystemClassS f)
    {ψ : OuterFunnel} {Q R : Matrix (Fin m) (Fin m) ℝ}
    {α : ℝ → ℝ → ℝ} {N : ℝ → ℝ} {h H : ℝ} (hh : 0 < h) (hH : h ≤ H)
    (hN : IsAdmissibleNussbaum N) (hα : ∀ c > 0, IsAdmissibleAlpha c (α c))
    {y₀ : StateVec m} {V_hat : ℝ → StateVec m → ℝ}
    {cStar TStar : ℕ → ℝ} {yPred : ℕ → ℝ → StateVec m}
    (hcl : IsMPFCClosedLoop f ψ Q R α N h H y₀ V_hat cStar TStar yPred) (i : ℕ) :
    (∫ t in (samplingTime h i)..(samplingTime h (i + 1)),
      stageCost Q R (yPred i (t - samplingTime h i))
        (funnelFeedback N (α (cStar i)) (cStar i) (TStar i)
          (t - samplingTime h i) (yPred i (t - samplingTime h i)))) ≤
      mpfcCost Q R (yPred i)
        (fun τ ↦ funnelFeedback N (α (cStar i)) (cStar i) (TStar i) τ (yPred i τ))
        H (cStar i) (TStar i) -
      mpfcCost Q R (yPred (i + 1))
        (fun τ ↦ funnelFeedback N (α (cStar (i + 1))) (cStar (i + 1)) (TStar (i + 1))
          τ (yPred (i + 1) τ))
        H (cStar (i + 1)) (TStar (i + 1)) := by
  rw [isMPFCClosedLoop_iff] at hcl
  have hp_i := hcl.2.2.1 i; rw [mem_feasibleSet_iff] at hp_i
  have hc_pos : 0 < cStar i := hp_i.1; have hT_pos : 0 < TStar i := hp_i.2.1
  have hTH : TStar i ≤ H := hp_i.2.2.1; have hy_i := hcl.2.2.2.1 i
  have hdesc := le_trans (hcl.2.2.2.2.2.2 i) (min_le_left _ _)
  have hint_shift :
      (∫ t in (samplingTime h i)..(samplingTime h (i + 1)),
        stageCost Q R (yPred i (t - samplingTime h i))
          (funnelFeedback N (α (cStar i)) (cStar i) (TStar i)
            (t - samplingTime h i) (yPred i (t - samplingTime h i)))) =
      ∫ τ in (0 : ℝ)..h, stageCost Q R (yPred i τ)
        (funnelFeedback N (α (cStar i)) (cStar i) (TStar i) τ (yPred i τ)) := by
    rw [intervalIntegral.integral_comp_sub_right (fun τ ↦ stageCost Q R (yPred i τ)
      (funnelFeedback N (α (cStar i)) (cStar i) (TStar i) τ (yPred i τ))) (samplingTime h i),
      sub_self, samplingTime_succ, add_sub_cancel_left]
  rw [hint_shift]
  rcases lt_or_ge h (TStar i) with hlt | hge
  · have heq := mpfcCost_shift_eq hf Q R hc_pos hh.le hlt hTH (hα (cStar i) hc_pos) hN hy_i
    linarith
  · have heq := (mpfcCost_le_h_eq hf Q R hc_pos hT_pos hge hH (hα (cStar i) hc_pos) hN hy_i).2
    have htail_eq :
        mpfcCost Q R (fun τ ↦ if τ ≤ H - h then yPred i (τ + h) else 0)
          (fun τ ↦ funnelFeedback N (α (cStar i)) (cStar i) (TStar i - h) τ
            (if τ ≤ H - h then yPred i (τ + h) else 0)) H (cStar i) (TStar i - h) = cStar i :=
      mpfcCost_of_le_zero Q R _ _ H (cStar i) (sub_nonpos.mpr hge)
    rw [htail_eq] at hdesc; linarith

/-- **Lemma 6 (`thm:boundedCosts`)**: For any closed-loop MPFC sequence, the stage-cost
integrals `∫_{t_i}^{t_{i+1}} ℓ(y_i(t), u_i(t)) dt` are summable and their infinite sum is bounded
by `V̂_H(0, y₀)`. -/
theorem mpfc_boundedCosts {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf : InSystemClassS f)
    {ψ : OuterFunnel} {Q R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    {α : ℝ → ℝ → ℝ} {N : ℝ → ℝ} {h H : ℝ} (hh : 0 < h) (hH : h ≤ H)
    (hN : IsAdmissibleNussbaum N) (hα : ∀ c > 0, IsAdmissibleAlpha c (α c))
    {y₀ : StateVec m} {V_hat : ℝ → StateVec m → ℝ}
    {cStar TStar : ℕ → ℝ} {yPred : ℕ → ℝ → StateVec m}
    (hcl : IsMPFCClosedLoop f ψ Q R α N h H y₀ V_hat cStar TStar yPred) :
    Summable (fun i : ℕ ↦
      ∫ t in (samplingTime h i)..(samplingTime h (i + 1)),
        stageCost Q R (yPred i (t - samplingTime h i))
          (funnelFeedback N (α (cStar i)) (cStar i) (TStar i)
            (t - samplingTime h i) (yPred i (t - samplingTime h i)))) ∧
      (∑' i : ℕ,
        ∫ t in (samplingTime h i)..(samplingTime h (i + 1)),
          stageCost Q R (yPred i (t - samplingTime h i))
            (funnelFeedback N (α (cStar i)) (cStar i) (TStar i)
              (t - samplingTime h i) (yPred i (t - samplingTime h i)))) ≤ V_hat 0 y₀ := by
  have hH_nn : 0 ≤ H := hh.le.trans hH
  have hL_nn : ∀ i : ℕ, 0 ≤ ∫ t in (samplingTime h i)..(samplingTime h (i + 1)),
      stageCost Q R (yPred i (t - samplingTime h i))
        (funnelFeedback N (α (cStar i)) (cStar i) (TStar i)
          (t - samplingTime h i) (yPred i (t - samplingTime h i))) := fun i ↦
    intervalIntegral.integral_nonneg (by rw [samplingTime_succ]; linarith)
      fun _ _ ↦ stageCost_nonneg hQ hR _ _
  have hJ_nn : ∀ i : ℕ, 0 ≤ mpfcCost Q R (yPred i)
      (fun τ ↦ funnelFeedback N (α (cStar i)) (cStar i) (TStar i) τ (yPred i τ))
      H (cStar i) (TStar i) := fun i ↦ by
    have hp := (isMPFCClosedLoop_iff.mp hcl).2.2.1 i; rw [mem_feasibleSet_iff] at hp
    exact mpfcCost_nonneg hQ hR _ _ hH_nn hp.1.le (TStar i)
  exact summable_stageCost_of_descent hL_nn hJ_nn (mpfc_cost_descent hf hh hH hN hα hcl)
    (isMPFCClosedLoop_iff.mp hcl).2.2.2.2.2.1

/-- **Corollary 7 (`cor:parametersBounded`)**: For any closed-loop MPFC sequence, the optimized
funnel slope parameters `{c_i^* | i ∈ ℕ}` are bounded in `(0, V̂_H(0, y₀)]`. -/
theorem mpfc_parametersBounded {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf : InSystemClassS f)
    {ψ : OuterFunnel} {Q R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    {α : ℝ → ℝ → ℝ} {N : ℝ → ℝ} {h H : ℝ} (hh : 0 < h) (hH : h ≤ H)
    (hN : IsAdmissibleNussbaum N) (hα : ∀ c > 0, IsAdmissibleAlpha c (α c))
    {y₀ : StateVec m} {V_hat : ℝ → StateVec m → ℝ}
    {cStar TStar : ℕ → ℝ} {yPred : ℕ → ℝ → StateVec m}
    (hcl : IsMPFCClosedLoop f ψ Q R α N h H y₀ V_hat cStar TStar yPred) :
    BddBelow (range cStar) ∧ BddAbove (range cStar) ∧
      ∀ i : ℕ, 0 < cStar i ∧ cStar i ≤ V_hat 0 y₀ := by
  have hH_nn : 0 ≤ H := hh.le.trans hH
  let J : ℕ → ℝ := fun i ↦ mpfcCost Q R (yPred i)
    (fun τ ↦ funnelFeedback N (α (cStar i)) (cStar i) (TStar i) τ (yPred i τ))
    H (cStar i) (TStar i)
  have hc_pos : ∀ i : ℕ, 0 < cStar i := fun i ↦ by
    have hp := (isMPFCClosedLoop_iff.mp hcl).2.2.1 i; rw [mem_feasibleSet_iff] at hp; exact hp.1
  have hc_le_J : ∀ i : ℕ, cStar i ≤ J i := fun i ↦ by
    have hp := (isMPFCClosedLoop_iff.mp hcl).2.2.1 i
    rw [mem_feasibleSet_iff] at hp; exact le_mpfcCost_of_pos hQ hR _ _ hH_nn hp.2.1
  have hJ_anti : Antitone J := antitone_nat_of_succ_le fun i ↦ by
    have hL_nn : 0 ≤ ∫ t in (samplingTime h i)..(samplingTime h (i + 1)),
        stageCost Q R (yPred i (t - samplingTime h i))
          (funnelFeedback N (α (cStar i)) (cStar i) (TStar i)
            (t - samplingTime h i) (yPred i (t - samplingTime h i))) :=
      intervalIntegral.integral_nonneg (by rw [samplingTime_succ]; linarith)
        fun _ _ ↦ stageCost_nonneg hQ hR _ _
    linarith [mpfc_cost_descent hf hh hH hN hα hcl i]
  exact parameter_bounded_of_descent hc_pos hc_le_J hJ_anti
    (isMPFCClosedLoop_iff.mp hcl).2.2.2.2.2.1

/-- Forward uniqueness of the zero equilibrium under zero control (`u ≡ 0`): every Carathéodory
solution starting at `y(a) = 0` with `u ≡ 0` on `[a, b]` remains identically `0` on `[a, b]`.
This hypothesis is both necessary and sufficient for Theorem 5's universal maximal-solution
funnel containment. -/
def UniqueZeroContinuation {m : ℕ} (f : StateVec m × StateVec m → StateVec m) : Prop :=
  ∀ (a b : ℝ) (y : ℝ → StateVec m),
    a ≤ b → IsCaratheodorySolOn f (fun _ ↦ 0) a b y → y a = 0 → ∀ t ∈ Icc a b, y t = 0

theorem uniqueZeroContinuation_def {m : ℕ} (f : StateVec m × StateVec m → StateVec m) :
    UniqueZeroContinuation f = ∀ (a b : ℝ) (y : ℝ → StateVec m),
      a ≤ b → IsCaratheodorySolOn f (fun _ ↦ 0) a b y → y a = 0 → ∀ t ∈ Icc a b, y t = 0 := by
  rfl

@[simp]
theorem uniqueZeroContinuation_iff {m : ℕ} {f : StateVec m × StateVec m → StateVec m} :
    UniqueZeroContinuation f ↔ ∀ (a b : ℝ) (y : ℝ → StateVec m),
      a ≤ b → IsCaratheodorySolOn f (fun _ ↦ 0) a b y → y a = 0 → ∀ t ∈ Icc a b, y t = 0 := by
  exact Iff.rfl

/-- Universal strict funnel invariance on `[a, a + h]` when `h < T`: EVERY Carathéodory
solution `y_sol` of the closed-loop funnel system starting inside `‖y_sol a‖ < c * T` remains
strictly inside `‖y_sol t‖ < φ(t - a; c, T)` for all `t ∈ [a, a + h]`. -/
theorem exactFunnel_everySol_contained_of_lt {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf : InSystemClassS f)
    {c T h : ℝ} (hc : 0 < c) (hhT : h < T)
    {α N : ℝ → ℝ} (hα : IsAdmissibleAlpha c α) (hN : IsAdmissibleNussbaum N)
    {a : ℝ} {y_sol : ℝ → StateVec m}
    (hsol : IsCaratheodorySolOn f
      (fun t ↦ funnelFeedback N α c T (t - a) (y_sol t)) a (a + h) y_sol)
    (hy_init : ‖y_sol a‖ < c * T) :
    ∀ t ∈ Icc a (a + h), ‖y_sol t‖ < funnelBoundary c T (t - a) := by
  let z : ℝ → StateVec m := fun τ ↦ y_sol (τ + a)
  have hz_sol : IsCaratheodorySolOn f (fun τ ↦ funnelFeedback N α c T τ (z τ)) 0 h z := by
    simpa only [z, add_sub_cancel_right] using isCaratheodorySolOn_shift hsol
  have hz_cont : ContinuousOn z (Icc 0 h) := (isCaratheodorySolOn_iff.mp hz_sol).1
  have hz_all : ∀ τ ∈ Icc 0 h, ‖z τ‖ < funnelBoundary c T τ := by
    by_contra hnot
    push Not at hnot
    let E : Set ℝ := {τ ∈ Icc 0 h | funnelBoundary c T τ ≤ ‖z τ‖}
    obtain ⟨τ₀, hτ₀_mem, hτ₀_le⟩ := hnot
    have hE_bdd : BddBelow E := ⟨0, fun _ hτ ↦ hτ.1.1⟩
    have hE_closed : IsClosed E := by
      have hdiff : ContinuousOn (fun τ ↦ ‖z τ‖ - funnelBoundary c T τ) (Icc 0 h) :=
        hz_cont.norm.sub (continuous_funnelBoundary c T).continuousOn
      rw [show E = Icc 0 h ∩ (fun τ ↦ ‖z τ‖ - funnelBoundary c T τ) ⁻¹' Ici 0 by
        ext τ; simp [E, sub_nonneg]]
      exact hdiff.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let τStar : ℝ := sInf E
    have hτStar_mem : τStar ∈ E := hE_closed.csInf_mem ⟨τ₀, hτ₀_mem, hτ₀_le⟩ hE_bdd
    have hτStar_pos : 0 < τStar := lt_of_le_of_ne hτStar_mem.1.1 fun h0 ↦ by
      have h1 : funnelBoundary c T 0 ≤ ‖z 0‖ := h0 ▸ hτStar_mem.2
      rw [funnelBoundary_zero, show z 0 = y_sol a by simp [z]] at h1; linarith
    have hτStar_le_h : τStar ≤ h := hτStar_mem.1.2
    have hτStar_lt_T : τStar < T := hτStar_le_h.trans_lt hhT
    have hz_ico : IsCaratheodorySolIco f (fun τ ↦ funnelFeedback N α c T τ (z τ)) 0 τStar z :=
      isCaratheodorySolIco_iff.mpr fun b hb ↦
        isCaratheodorySolOn_sub hz_sol le_rfl hb.1.le (hb.2.le.trans hτStar_le_h)
    have hz_fun : ∀ τ ∈ Ico 0 τStar, ‖z τ‖ < funnelBoundary c T τ := fun τ hτ ↦ by
      by_contra hge; push Not at hge
      exact absurd (csInf_le hE_bdd ⟨⟨hτ.1, hτ.2.le.trans hτStar_le_h⟩, hge⟩) (not_le.mpr hτ.2)
    obtain ⟨θ, hθ_lt, hθ_bd⟩ :=
      exactFunnel_subfunnel_bound hf hc hτStar_pos hτStar_lt_T.le hα hN hz_ico hz_fun
    have hlim_lhs : Tendsto (fun τ ↦ ‖z τ‖) (𝓝[<] τStar) (𝓝 ‖z τStar‖) := by
      have hle_nhds : 𝓝[<] τStar ≤ 𝓝[Icc 0 h] τStar :=
        le_inf inf_le_left (le_principal_iff.mpr
          (mem_of_superset (Ioo_mem_nhdsLT hτStar_pos) fun s hs ↦
            ⟨hs.1.le, hs.2.le.trans hτStar_le_h⟩))
      exact ((hz_cont.norm τStar hτStar_mem.1).tendsto).mono_left hle_nhds
    have hlim_rhs : Tendsto (fun τ ↦ θ * funnelBoundary c T τ) (𝓝[<] τStar)
        (𝓝 (θ * funnelBoundary c T τStar)) :=
      ((continuous_const.mul (continuous_funnelBoundary c T)).tendsto τStar).mono_left
        nhdsWithin_le_nhds
    have hle_at : ‖z τStar‖ ≤ θ * funnelBoundary c T τStar :=
      le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
        (eventually_of_mem (Ioo_mem_nhdsLT hτStar_pos) fun τ hτ ↦ hθ_bd τ ⟨hτ.1.le, hτ.2⟩)
    have hφ_pos : 0 < funnelBoundary c T τStar := by
      rw [funnelBoundary_apply]; exact mul_pos hc (sub_pos.mpr hτStar_lt_T)
    nlinarith [hτStar_mem.2]
  intro t ht
  simpa only [z, sub_add_cancel] using hz_all (t - a) ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩

/-- **Theorem 5 (`lemma:FMPCAlgRecFeasible`) — Universal Maximal-Solution Containment under
`UniqueZeroContinuation`**: for ANY closed-loop MPFC sequence and ANY Carathéodory solution `y_i`
on `[t_i, t_{i+1}]` starting from `yPred i 0` (`= y₀` for `i = 0`, `= yPred (i - 1) h` for
`i ≥ 1`), `y_i` satisfies eq. `(11)` funnel containment on `[t_i, t_{i+1}]` whenever `f` satisfies
`UniqueZeroContinuation`. -/
theorem mpfc_everyMaximalSol_contained_of_uniqueZero {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf : InSystemClassS f)
    (hf_uniq : UniqueZeroContinuation f)
    {ψ : OuterFunnel} (hψ : IsValidOuterFunnel ψ)
    {Q R : Matrix (Fin m) (Fin m) ℝ} {α : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
    {h H : ℝ} (hh : 0 < h)
    (hN : IsAdmissibleNussbaum N) (hα : ∀ c > 0, IsAdmissibleAlpha c (α c))
    {y₀ : StateVec m} {V_hat : ℝ → StateVec m → ℝ}
    {cStar TStar : ℕ → ℝ} {yPred : ℕ → ℝ → StateVec m}
    (hcl : IsMPFCClosedLoop f ψ Q R α N h H y₀ V_hat cStar TStar yPred)
    (i : ℕ) {y_i : ℝ → StateVec m}
    (hsol : IsCaratheodorySolOn f
      (fun t ↦ funnelFeedback N (α (cStar i)) (cStar i) (TStar i)
        (t - samplingTime h i) (y_i t))
      (samplingTime h i) (samplingTime h (i + 1)) y_i)
    (hinit : y_i (samplingTime h i) = yPred i 0) :
    ∀ t ∈ Icc (samplingTime h i) (samplingTime h (i + 1)),
      ‖y_i t‖ ≤ max 0 (funnelBoundary (cStar i) (TStar i) (t - samplingTime h i)) ∧
        ψ.Le (max 0 (funnelBoundary (cStar i) (TStar i) (t - samplingTime h i))) t ∧
        ψ.Le ‖y_i t‖ t := by
  let a : ℝ := samplingTime h i; let c : ℝ := cStar i; let T : ℝ := TStar i
  have hp_i := (isMPFCClosedLoop_iff.mp hcl).2.2.1 i; rw [mem_feasibleSet_iff] at hp_i
  have hc_pos : 0 < c := hp_i.1; have hT_pos : 0 < T := hp_i.2.1
  have hy_init : ‖y_i a‖ < c * T := by
    rw [hinit, ← funnelBoundary_zero c T]; exact hp_i.2.2.2.1
  have hsucc : samplingTime h (i + 1) = a + h := samplingTime_succ h i
  rw [hsucc] at hsol
  rcases lt_or_ge h T with hhT | hTh
  · have hbd := exactFunnel_everySol_contained_of_lt hf hc_pos hhT (hα c hc_pos) hN hsol hy_init
    intro t ht; rw [hsucc] at ht
    have hlt := hbd t ht
    have hψ_bd : ψ.Le (funnelBoundary c T (t - a)) t := by
      have h1 := hp_i.2.2.2.2 (t - a) ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
      rwa [add_sub_cancel] at h1
    rw [max_eq_right ((norm_nonneg _).trans hlt.le)]
    exact ⟨hlt.le, hψ_bd, outerFunnel_le_trans hlt.le hψ_bd⟩
  · let b : ℝ := a + T
    have hlt_ab : a < b := by linarith
    have hlt_sub : ∀ t ∈ Ico a b, ‖y_i t‖ < funnelBoundary c T (t - a) := fun t ht ↦ by
      have hsol' : IsCaratheodorySolOn f
          (fun s ↦ funnelFeedback N (α c) c T (s - a) (y_i s)) a (a + (t - a)) y_i :=
        isCaratheodorySolOn_sub hsol le_rfl (by linarith [ht.1]) (by linarith [ht.2, hTh])
      exact exactFunnel_everySol_contained_of_lt hf hc_pos (by linarith [ht.2])
        (hα c hc_pos) hN hsol' hy_init t ⟨ht.1, by linarith⟩
    have hy_b_zero : y_i b = 0 := by
      have hy_cont := (isCaratheodorySolOn_iff.mp hsol).1
      have hlim_lhs : Tendsto (fun t ↦ ‖y_i t‖) (𝓝[<] b) (𝓝 ‖y_i b‖) := by
        have hle_nhds : 𝓝[<] b ≤ 𝓝[Icc a (a + h)] b :=
          le_inf inf_le_left (le_principal_iff.mpr
            (mem_of_superset (Ioo_mem_nhdsLT hlt_ab) fun s hs ↦ ⟨hs.1.le, by linarith [hs.2]⟩))
        exact ((hy_cont.norm b ⟨hlt_ab.le, by linarith [hTh]⟩).tendsto).mono_left hle_nhds
      have hlim_rhs : Tendsto (fun t ↦ funnelBoundary c T (t - a)) (𝓝[<] b) (𝓝 0) := by
        have hφ_cont : Continuous (fun t ↦ funnelBoundary c T (t - a)) :=
          (continuous_funnelBoundary c T).comp (continuous_id.sub continuous_const)
        have h0 : funnelBoundary c T (b - a) = 0 := by
          simp only [b, add_sub_cancel_left, funnelBoundary_self]
        simpa only [h0] using (hφ_cont.tendsto b).mono_left nhdsWithin_le_nhds
      have hle0 : ‖y_i b‖ ≤ 0 := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
        (eventually_of_mem (Ioo_mem_nhdsLT hlt_ab) fun t ht ↦ (hlt_sub t ⟨ht.1.le, ht.2⟩).le)
      exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
    have hy_tail_zero : ∀ t ∈ Icc b (a + h), y_i t = 0 := by
      have hsol_tail : IsCaratheodorySolOn f (fun _ ↦ 0) b (a + h) y_i := by
        have hsub := isCaratheodorySolOn_sub hsol hlt_ab.le (by linarith [hTh]) le_rfl
        rw [isCaratheodorySolOn_iff] at hsub ⊢
        have hu0 : ∀ s ∈ Icc b (a + h), funnelFeedback N (α c) c T (s - a) (y_i s) = 0 :=
          fun s hs ↦ funnelFeedback_apply_of_ge (c := c) N (α c)
            (by linarith [hs.1] : T ≤ s - a) (y_i s)
        refine ⟨hsub.1, fun t ht ↦ (hsub.2.1 t ht).congr fun s hs ↦ ?_, fun t ht ↦ ?_⟩
        · rw [uIoc_of_le ht.1] at hs; rw [hu0 s ⟨hs.1.le, hs.2.trans ht.2⟩]
        · rw [hsub.2.2 t ht]; congr 1
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le ht.1] at hs; rw [hu0 s ⟨hs.1, hs.2.trans ht.2⟩]
      exact (uniqueZeroContinuation_iff.mp hf_uniq) b (a + h) y_i (by linarith [hTh]) hsol_tail
        hy_b_zero
    intro t ht; rw [hsucc] at ht
    rcases lt_or_ge t b with hlt | hge
    · have hbd := hlt_sub t ⟨ht.1, hlt⟩
      have hψ_bd : ψ.Le (funnelBoundary c T (t - a)) t := by
        have h1 := hp_i.2.2.2.2 (t - a) ⟨sub_nonneg.mpr ht.1, by linarith⟩
        rwa [add_sub_cancel] at h1
      rw [max_eq_right ((norm_nonneg _).trans hbd.le)]
      exact ⟨hbd.le, hψ_bd, outerFunnel_le_trans hbd.le hψ_bd⟩
    · have hφ_np : funnelBoundary c T (t - a) ≤ 0 := by
        rw [funnelBoundary_apply]; exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le (by linarith)
      have h0 := outerFunnel_le_zero hψ ((samplingTime_nonneg hh.le i).trans ht.1)
      rw [hy_tail_zero t ⟨hge, ht.2⟩, norm_zero, max_eq_left hφ_np]
      exact ⟨le_rfl, h0, h0⟩

end ClosedLoopAlgorithm

end

end Papers.arxiv_2505_20090
