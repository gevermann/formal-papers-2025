module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Ernesto A. Borrego
   Rodriguez, Adriana C. Briozzo, Colin Rogers, "A class of moving boundary problems with an
   exponential source term", arXiv:2501.08746v1, https://arxiv.org/abs/2501.08746v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08746.RobinNeumannParametric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Section 2.2 (Part 3): Convergence `(P_i^*) → (P_i)` as `h_n → +∞` (`arXiv:2501.08746`)

Formalizes Theorem 2.13 (`\label{epsilon-0}`, `main.tex:619-631`) under standard Lean axioms:
- `robin_fixed_face_tendsto_dirichlet`,
  `robin_fixed_face_tendsto_dirichlet_of_tendsto_partialSpace`
- `theorem_2_13_epsilon_0_P1`, `theorem_2_13_epsilon_0_P2`,
  `theorem_2_13_epsilon_0_P3`, `theorem_2_13_epsilon_0_P4`,
  `theorem_2_13_epsilon_0_nonvacuous`
-/

public section

noncomputable section

open MeasureTheory Filter Set Real intervalIntegral
open scoped Topology Interval

namespace Papers.arxiv_2501_08746

private theorem isOpen_movingDomain_rn {s : ℝ → ℝ}
    (hs : ∀ t, 0 < t → DifferentiableAt ℝ s t) : IsOpen (movingDomain s) :=
  isOpen_iff_mem_nhds.mpr fun ⟨z, t⟩ hp ↦ by
    rw [mem_movingDomain_iff] at hp
    exact ((continuousAt_snd.eventually (lt_mem_nhds hp.1)).and ((continuousAt_fst.eventually
      (lt_mem_nhds hp.2.1)).and ((((hs t hp.1).continuousAt.comp continuousAt_snd).sub
      continuousAt_fst).eventually (lt_mem_nhds (sub_pos.mpr hp.2.2))))).mono fun _ hq ↦
      mem_movingDomain_iff.mpr ⟨hq.1, hq.2.1, sub_pos.mp hq.2.2⟩

/-! ### 4. Theorem 2.13: Convergence `(P_i^*) → (P_i)` as `h_n → +∞` (`main.tex:619-631`) -/

/-- Under `w_z(0, t) = h_n(t) * (w_n(0, t) - v(t))`, `h_n(t) → +∞` and `|w_{n,z}(0, t)| ≤ C` imply
`w_n(0, t) → v(t)` (`main.tex:625`). -/
theorem robin_fixed_face_tendsto_dirichlet (h : ℕ → ℝ → ℝ) (v : ℝ → ℝ) (w_seq : ℕ → ℝ → ℝ → ℝ)
    (t : ℝ) (hh_pos : ∀ n, 0 < h n t) (hh_tend : Tendsto (fun n ↦ h n t) atTop atTop)
    (hrobin : ∀ n, partialSpace (w_seq n) 0 t = h n t * (w_seq n 0 t - v t))
    (hbd : ∃ C, ∀ n, |partialSpace (w_seq n) 0 t| ≤ C) :
    Tendsto (fun n ↦ w_seq n 0 t) atTop (𝓝 (v t)) := by
  rcases hbd with ⟨C, hC⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using (tendsto_inv_atTop_zero.comp hh_tend).const_mul C))
  rw [show w_seq n 0 t - v t = partialSpace (w_seq n) 0 t * (h n t)⁻¹ by
    rw [hrobin n]; field_simp [(hh_pos n).ne'], Real.norm_eq_abs, abs_mul, abs_inv,
    abs_of_pos (hh_pos n)]
  exact mul_le_mul_of_nonneg_right (hC n) (inv_nonneg.mpr (hh_pos n).le)

/-- Under `w_z(0, t) = h_n(t) * (w_n(0, t) - v(t))`, `h_n(t) → +∞` and `w_{n,z}(0, t) → g` imply
`w_n(0, t) → v(t)` (`main.tex:625`). -/
theorem robin_fixed_face_tendsto_dirichlet_of_tendsto_partialSpace (h : ℕ → ℝ → ℝ) (v : ℝ → ℝ)
    (w_seq : ℕ → ℝ → ℝ → ℝ) {t g : ℝ} (hh_pos : ∀ n, 0 < h n t)
    (hh_tend : Tendsto (fun n ↦ h n t) atTop atTop)
    (hrobin : ∀ n, partialSpace (w_seq n) 0 t = h n t * (w_seq n 0 t - v t))
    (hg : Tendsto (fun n ↦ partialSpace (w_seq n) 0 t) atTop (𝓝 g)) :
    Tendsto (fun n ↦ w_seq n 0 t) atTop (𝓝 (v t)) := by
  have h0 : Tendsto (fun n ↦ w_seq n 0 t - v t) atTop (𝓝 0) :=
    (by simpa using hg.mul (tendsto_inv_atTop_zero.comp hh_tend) : Tendsto (fun n ↦
      partialSpace (w_seq n) 0 t * (h n t)⁻¹) atTop (𝓝 0)).congr fun n ↦ by
      rw [hrobin n]; field_simp [(hh_pos n).ne']
  simpa using (tendsto_const_nhds (x := v t)).add h0

private theorem ps2_eq_deriv_ps (Φ : ℝ → ℝ → ℝ) (z t : ℝ) :
    deriv (fun ξ ↦ partialSpace Φ ξ t) z = partialSpace2 Φ z t := by
  rw [partialSpace2_apply, show deriv (fun ξ ↦ Φ ξ t) = fun ξ ↦ partialSpace Φ ξ t from
    funext fun ξ ↦ (partialSpace_apply Φ ξ t).symm]

private theorem tendsto_at_s {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f_seq : ℕ → ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → ℝ} {s_seq : ℕ → ℝ → ℝ} {s : ℝ → ℝ} {t : ℝ}
    (hc : ∀ n, ContinuousOn (Function.uncurry (f_seq n)) U)
    (ht : TendstoLocallyUniformlyOn (fun n q ↦ f_seq n q.1 q.2) (Function.uncurry f) atTop U)
    (hs_t : TendstoLocallyUniformlyOn s_seq s atTop (Ioi 0)) (ht0 : 0 < t) (hp : (s t, t) ∈ U) :
    Tendsto (fun n ↦ f_seq n (s_seq n t) t) atTop (𝓝 (f (s t) t)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨_, hVn, hV⟩ := (Metric.tendstoLocallyUniformlyOn_iff.mp ht) (ε / 2) (half_pos hε) _ hp
  rw [hU.nhdsWithin_eq hp] at hVn; refine Filter.eventually_atTop.mp ?_
  filter_upwards [((hs_t.tendsto_at ht0).prodMk_nhds tendsto_const_nhds).eventually
    (Filter.inter_mem hVn (((ht.continuousOn
      (Filter.Eventually.of_forall hc).frequently).continuousAt
      (hU.mem_nhds hp)).eventually (Metric.ball_mem_nhds _ (half_pos hε)))), hV] with n han hVn'
  have h1 := hVn' _ han.1; have h2 := han.2; dsimp [Function.uncurry] at h1 h2
  rw [dist_comm] at h1
  exact (dist_triangle _ (f (s_seq n t) t) (f (s t) t)).trans_lt (by linarith)

private theorem tendsto_exp_mul {m : ℝ} {Y : ℕ → ℝ → ℝ} {Yl : ℝ → ℝ}
    (hYt : TendstoLocallyUniformlyOn Y Yl atTop (Ioi 0)) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n ↦ Real.exp (m * Y n τ)) atTop (𝓝 (Real.exp (m * Yl τ))) :=
  Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul (hYt.tendsto_at hτ))

private theorem inv_eq_of_tendsto_inv {a b : ℕ → ℝ} {a₀ b₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    (hb : Tendsto b atTop (𝓝 b₀)) (hne : ∀ n, a n ≠ 0) (heq : ∀ n, a n = (b n)⁻¹) : a₀ = b₀⁻¹ :=
  eq_inv_of_mul_eq_one_left (tendsto_nhds_unique (ha.mul hb) (tendsto_const_nhds.congr fun n ↦ by
    rw [heq n, inv_mul_cancel₀ (fun h ↦ hne n (by rw [heq n, h, inv_zero]))]))

private theorem isOpen_reciprocalDomain_rn {X₀ X₁ : ℝ → ℝ} (h0 : ContinuousOn X₀ (Ioi 0))
    (h1 : ContinuousOn X₁ (Ioi 0)) : IsOpen (reciprocalDomain X₀ X₁) :=
  isOpen_iff_mem_nhds.mpr fun ⟨_, _⟩ hp ↦ by
    rw [mem_reciprocalDomain_iff] at hp; have ht : _ ∈ Ioi (0 : ℝ) := hp.1
    exact ((continuousAt_snd.eventually (lt_mem_nhds hp.1)).and (((continuousAt_fst.sub
      ((h0.continuousAt (isOpen_Ioi.mem_nhds ht)).comp continuousAt_snd)).eventually
      (lt_mem_nhds (sub_pos.mpr hp.2.1))).and ((((h1.continuousAt (isOpen_Ioi.mem_nhds
      ht)).comp continuousAt_snd).sub continuousAt_fst).eventually (lt_mem_nhds
      (sub_pos.mpr hp.2.2))))).mono fun _ hq ↦
      mem_reciprocalDomain_iff.mpr ⟨hq.1, sub_pos.mp hq.2.1, sub_pos.mp hq.2.2⟩

private theorem continuousOn_primitive_Ioi {f g : ℝ → ℝ}
    (h : ∀ t, 0 < t → IntervalIntegrable g volume 0 t ∧ f t = 0 + ∫ τ in (0 : ℝ)..t, g τ) :
    ContinuousOn f (Ioi 0) := fun t (ht : 0 < t) ↦ by
  have hint : IntegrableOn g (Icc 0 (t + 1)) volume :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      (h (t + 1) (by linarith)).1).union (integrableOn_singleton (hx := by simp))).mono_set
      fun _ hx ↦ hx.1.eq_or_lt.elim (fun h ↦ Or.inr (mem_singleton_iff.mpr h.symm))
        fun h ↦ Or.inl ⟨h, hx.2⟩
  exact (((intervalIntegral.continuousOn_primitive hint).congr fun x hx ↦
    intervalIntegral.integral_of_le hx.1).continuousAt (Icc_mem_nhds ht (by linarith))
    |>.congr_of_eventuallyEq ((isOpen_Ioi.eventually_mem ht).mono fun τ hτ ↦ by
      rw [(h τ hτ).2, zero_add])).continuousWithinAt

private theorem continuousOn_log_primitive_Ioi {a b : ℝ} {f g : ℝ → ℝ}
    (h : ∀ t, 0 < t → IntervalIntegrable g volume 0 t ∧ 0 < 1 + a * ∫ τ in (0 : ℝ)..t, g τ ∧
      f t = Real.log (1 + a * ∫ τ in (0 : ℝ)..t, g τ) / b) : ContinuousOn f (Ioi 0) := fun t ht ↦
  (((continuousAt_const.add (continuousAt_const.mul ((continuousOn_primitive_Ioi
    (fun τ hτ ↦ ⟨(h τ hτ).1, (zero_add _).symm⟩) t ht).continuousAt
    (isOpen_Ioi.mem_nhds ht)))).log (h t ht).2.1.ne').div_const b).continuousWithinAt.congr
    (fun τ hτ ↦ (h τ hτ).2.2) (h t ht).2.2

private theorem reciprocalDomain_subset_eventually {X₀_seq X₁_seq : ℕ → ℝ → ℝ} {X₀ X₁ : ℝ → ℝ}
    (h0_c : ∀ n, ContinuousOn (X₀_seq n) (Ioi 0)) (h1_c : ∀ n, ContinuousOn (X₁_seq n) (Ioi 0))
    (h0_t : TendstoLocallyUniformlyOn X₀_seq X₀ atTop (Ioi 0))
    (h1_t : TendstoLocallyUniformlyOn X₁_seq X₁ atTop (Ioi 0)) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKs : K ⊆ reciprocalDomain X₀ X₁) :
    ∀ᶠ n in atTop, K ⊆ reciprocalDomain (X₀_seq n) (X₁_seq n) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact Filter.Eventually.of_forall fun _ ↦ empty_subset _
  · have h0' := h0_t.continuousOn (Filter.Eventually.of_forall h0_c).frequently
    have h1' := h1_t.continuousOn (Filter.Eventually.of_forall h1_c).frequently
    have hKt : Prod.snd '' K ⊆ Ioi 0 :=
      by rintro _ ⟨p, hp, rfl⟩; exact (mem_reciprocalDomain_iff.mp (hKs hp)).1
    obtain ⟨p₀, hp₀, hp₀m⟩ := hK.exists_isMinOn hKne ((continuousOn_fst.sub (h0'.comp
      continuousOn_snd fun p hp ↦ (mem_reciprocalDomain_iff.mp (hKs hp)).1)).inf ((h1'.comp
      continuousOn_snd fun p hp ↦ (mem_reciprocalDomain_iff.mp (hKs hp)).1).sub continuousOn_fst))
    have hM₀ := mem_reciprocalDomain_iff.mp (hKs hp₀)
    have hδ := lt_min (sub_pos.mpr hM₀.2.1) (sub_pos.mpr hM₀.2.2)
    have hU {g_s : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (ht : TendstoLocallyUniformlyOn g_s g atTop (Ioi 0)) :=
      Metric.tendstoUniformlyOn_iff.mp ((tendstoLocallyUniformlyOn_iff_forall_isCompact
        isOpen_Ioi).mp ht _ hKt (hK.image continuous_snd)) _ hδ
    filter_upwards [hU h0_t, hU h1_t] with n hn0 hn1 p hp
    have hpM := mem_reciprocalDomain_iff.mp (hKs hp)
    have hd0 := (abs_lt.mp (Real.dist_eq .. ▸ hn0 p.2 ⟨p, hp, rfl⟩)).1
    have hd1 := (abs_lt.mp (Real.dist_eq .. ▸ hn1 p.2 ⟨p, hp, rfl⟩)).2
    have hm : min (p₀.1 - X₀ p₀.2) (X₁ p₀.2 - p₀.1) ≤ min (p.1 - X₀ p.2) (X₁ p.2 - p.1) := hp₀m hp
    exact mem_reciprocalDomain_iff.mpr ⟨hpM.1,
      by linarith [min_le_left (p.1 - X₀ p.2) (X₁ p.2 - p.1)],
      by linarith [min_le_right (p.1 - X₀ p.2) (X₁ p.2 - p.1)]⟩

private theorem tendsto_moving_intervalIntegral {S : Set ℝ} (hS : IsOpen S) {f_seq : ℕ → ℝ → ℝ}
    {f : ℝ → ℝ} (hc : ∀ n,
      ContinuousOn (f_seq n) S) (ht : TendstoLocallyUniformlyOn f_seq f atTop S)
    {b_seq : ℕ → ℝ} {b : ℝ} (hb_nn : 0 ≤
      b) (hsub : Icc 0 b ⊆ S) (hb_t : Tendsto b_seq atTop (𝓝 b)) :
    Tendsto (fun n ↦ ∫ ξ in (0 : ℝ)..(b_seq n), f_seq n ξ) atTop (𝓝 (∫ ξ in (0 : ℝ)..b, f ξ)) := by
  obtain ⟨δ, hδ, hδs⟩ := isCompact_Icc.exists_thickening_subset_open hS hsub
  let K : Set ℝ := Icc (-(δ / 2)) (b + δ / 2); have hKc : IsCompact K := isCompact_Icc
  have hKs : K ⊆ S := fun x hx ↦ hδs (Metric.mem_thickening_iff.mpr ⟨max 0 (min b x),
    ⟨le_max_left _ _, max_le hb_nn (min_le_left _ _)⟩, by
      rw [Real.dist_eq, abs_lt]; simp only [min_def, max_def]
      split_ifs <;> constructor <;> linarith [hx.1, hx.2, hδ]⟩)
  have hfc := ht.continuousOn (Filter.Eventually.of_forall hc).frequently
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hfc.mono hKs)
  have htu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hS).mp ht K hKs hKc
  have hK0 : (0 : ℝ) ∈ K := ⟨by linarith, by linarith⟩; have hKb : b ∈ K :=
    ⟨by linarith, by linarith⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  let R := b + δ / 2 + 1; have hR : 0 < R := by positivity
  let M' := max M 0 + 1; have hM' : 0 < M' := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hb_t.eventually (Icc_mem_nhds (a := -(δ / 2))
    (b := b + δ / 2) (by linarith) (by linarith))).and (((Metric.tendstoUniformlyOn_iff.mp htu)
    (ε / (2 * R)) (div_pos hε (by positivity))).and (hb_t.eventually (Metric.ball_mem_nhds b
    (div_pos hε (by positivity : 0 < 2 * M'))))))
  refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨hbn, hfn, hbd⟩ := hN n hn
  have h1 := intervalIntegral.integral_sub (μ := volume) (((hc n).mono hKs).mono
    (uIcc_subset_Icc hK0 hbn)).intervalIntegrable ((hfc.mono hKs).mono
    (uIcc_subset_Icc hK0 hbn)).intervalIntegrable
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) ((hfc.mono hKs).mono
    (uIcc_subset_Icc hK0 hKb)).intervalIntegrable ((hfc.mono hKs).mono
    (uIcc_subset_Icc hKb hbn)).intervalIntegrable
  have hB1 : ‖∫ ξ in (0 : ℝ)..(b_seq n), f_seq n ξ - f ξ‖ ≤ (ε / (2 * R)) * |b_seq n - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
      exact (hfn ξ (uIcc_subset_Icc hK0 hbn (Ioc_subset_Icc_self hξ))).le
  have hB2 : ‖∫ ξ in b..(b_seq n), f ξ‖ ≤ M' * |b_seq n - b| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦
      (hM ξ (uIcc_subset_Icc hKb hbn (Ioc_subset_Icc_self hξ))).trans
        (by dsimp [M']; linarith [le_max_left M 0])
  have hL1 : |b_seq n - 0| < R := by
    dsimp [R]; rw [sub_zero, abs_lt]; constructor <;> linarith [hbn.1, hbn.2]
  have hL2 : |b_seq n - b| < ε / (2 * M') := by simpa [Real.dist_eq] using hbd
  have hlt1 : (ε / (2 * R)) * |b_seq n - 0| < ε / 2 :=
    (mul_lt_mul_of_pos_left hL1 (div_pos hε (by positivity))).trans_eq (by field_simp [hR.ne'])
  have hlt2 : M' * |b_seq n - b| < ε / 2 :=
    (mul_lt_mul_of_pos_left hL2 hM').trans_eq (by field_simp [hM'.ne'])
  rw [Real.dist_eq, ← Real.norm_eq_abs, show (∫ ξ in (0 : ℝ)..(b_seq n), f_seq n ξ) -
    ∫ ξ in (0 : ℝ)..b, f ξ = (∫ ξ in (0 : ℝ)..(b_seq n), f_seq n ξ - f ξ) +
    ∫ ξ in b..(b_seq n), f ξ by linarith]
  exact (norm_add_le _ _).trans_lt (by linarith)

private theorem tendsto_intervalIntegral_of_dominated_Ioc {t : ℝ} (ht : 0 < t)
    {F : ℕ → ℝ → ℝ} {f bound : ℝ → ℝ} (hF_int : ∀ n, IntervalIntegrable (F n) volume 0 t)
    (hF_lim : ∀ τ ∈ Ioc 0 t, Tendsto (fun n ↦ F n τ) atTop (𝓝 (f τ)))
    (hbound_int : IntegrableOn bound (Ioc 0 t) volume)
    (hbound_le : ∀ n, ∀ τ ∈ Ioc 0 t, |F n τ| ≤ bound τ) : IntervalIntegrable f volume 0 t ∧
      Tendsto (fun n ↦ ∫ τ in (0 : ℝ)..t, F n τ) atTop (𝓝 (∫ τ in (0 : ℝ)..t, f τ)) := by
  have hFm (n) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp (hF_int n)).aestronglyMeasurable
  have hae : ∀ᵐ τ ∂volume.restrict (Ioc 0 t), Tendsto (fun n ↦ F n τ) atTop (𝓝 (f τ)) :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hF_lim)
  have hbd : ∀ᵐ τ ∂volume.restrict (Ioc 0 t), ‖f τ‖ ≤ bound τ :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun τ hτ ↦ by
      rw [Real.norm_eq_abs]
      exact le_of_tendsto ((hF_lim τ hτ).abs)
        (Filter.Eventually.of_forall fun n ↦ hbound_le n τ hτ))
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
    (hbound_int.mono' (aestronglyMeasurable_of_tendsto_ae atTop hFm hae) hbd), ?_⟩
  simpa only [intervalIntegral.integral_of_le ht.le] using
    MeasureTheory.tendsto_integral_of_dominated_convergence bound hFm hbound_int
      (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun τ hτ ↦ by
        rw [Real.norm_eq_abs]; exact hbound_le n τ hτ)) hae

private theorem classicalHeatRegOn_of_tendstoLocallyUniformlyOn {U Ω : Set (ℝ × ℝ)}
    {Ω_seq : ℕ → Set (ℝ × ℝ)} (hU : IsOpen U) (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ U)
    {u_seq : ℕ → ℝ → ℝ → ℝ} {u ux ut uxx : ℝ → ℝ → ℝ}
    (hu_c : ∀ n, ContinuousOn (Function.uncurry (u_seq n)) U)
    (hux_c : ∀ n, ContinuousOn (Function.uncurry (partialSpace (u_seq n))) U)
    (hux_d : ∀ n, ∀ q ∈ U, DifferentiableAt ℝ (fun ξ ↦ u_seq n ξ q.2) q.1)
    (hsub_ev : ∀ {K : Set (ℝ × ℝ)}, IsCompact K → K ⊆ Ω → ∀ᶠ n in atTop, K ⊆ Ω_seq n)
    (hreg_n : ∀ n, IsClassicalHeatRegOn (u_seq n) (Ω_seq n))
    (hu_t : TendstoLocallyUniformlyOn (fun n p ↦ u_seq n p.1 p.2) (Function.uncurry u) atTop U)
    (hux_t : TendstoLocallyUniformlyOn (fun n p ↦ partialSpace (u_seq n) p.1 p.2)
      (Function.uncurry ux) atTop U)
    (hut_t : TendstoLocallyUniformlyOn (fun n p ↦ partialTime (u_seq n) p.1 p.2)
      (Function.uncurry ut) atTop Ω)
    (huxx_t : TendstoLocallyUniformlyOn (fun n p ↦ partialSpace2 (u_seq n) p.1 p.2)
      (Function.uncurry uxx) atTop Ω) :
    IsClassicalHeatRegOn u Ω ∧
      (∀ q ∈ U, DifferentiableAt ℝ (fun ξ ↦ u ξ q.2) q.1 ∧ partialSpace u q.1 q.2 = ux q.1 q.2) ∧
      (∀ q ∈ Ω, partialTime u q.1 q.2 = ut q.1 q.2 ∧ partialSpace2 u q.1 q.2 = uxx q.1 q.2) := by
  have hrn (n : ℕ) := isClassicalHeatRegOn_iff.mp (hreg_n n)
  have contΩ {g_seq : ℕ → ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ}
      (hg_c : ∀ K ⊆ Ω, IsCompact K → ∀ᶠ n in atTop, ContinuousOn (Function.uncurry (g_seq n)) K)
      (hg_t : TendstoLocallyUniformlyOn (fun n p ↦ g_seq n p.1 p.2) (Function.uncurry g) atTop Ω) :
      ContinuousOn (Function.uncurry g) Ω := fun q hq ↦ by
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hΩ q hq
    have hK : Metric.closedBall q (r / 2) ⊆ Ω :=
      fun _ hp ↦ hr_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hp) (half_lt_self hr))
    exact ((((tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp hg_t _ hK
      (isCompact_closedBall q (r / 2))).continuousOn (hg_c _ hK
      (isCompact_closedBall q (r / 2))).frequently).continuousAt
      (Metric.closedBall_mem_nhds q (half_pos hr))).continuousWithinAt
  have hx_prop (q : ℝ × ℝ) (hq : q ∈ U) :
      DifferentiableAt ℝ (fun ξ ↦ u ξ q.2) q.1 ∧ partialSpace u q.1 q.2 = ux q.1 q.2 :=
    have hd := hasDerivAt_of_tendstoLocallyUniformlyOn
      (hU.preimage (continuous_id.prodMk continuous_const)) (hux_t.comp (fun ξ ↦ (ξ, q.2))
        (fun _ hξ ↦ hξ) (continuous_id.prodMk continuous_const).continuousOn)
      (Filter.Eventually.of_forall fun n ξ hξ ↦ hasDerivAt_partialSpace (hux_d n (ξ, q.2) hξ))
      (fun _ hξ ↦ hu_t.tendsto_at hξ) hq
    ⟨hd.differentiableAt, partialSpace_apply .. ▸ hd.deriv⟩
  have hΩ_deriv (q : ℝ × ℝ) (hq : q ∈ Ω) : HasDerivAt (fun τ ↦ u q.1 τ) (ut q.1 q.2) q.2 ∧
      HasDerivAt (fun ξ ↦ partialSpace u ξ q.2) (uxx q.1 q.2) q.1 := by
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hΩ q hq; let r' := r / 2; have hr' := half_pos hr
    have hr'_pos : 0 < r' := hr'
    have hCB : Metric.closedBall q r' ⊆ Ω :=
      fun _ hp ↦ hr_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hp) (half_lt_self hr))
    have hKt : ({q.1} ×ˢ Icc (q.2 - r') (q.2 + r')) ⊆ Ω := fun ⟨_, τ⟩ ⟨h1, h2⟩ ↦
      hCB (Metric.mem_closedBall.mpr <| by
        rw [Prod.dist_eq, mem_singleton_iff.mp h1, dist_self, Real.dist_eq]
        exact max_le hr'.le (abs_le.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩))
    have hKx : (Icc (q.1 - r') (q.1 + r') ×ˢ {q.2}) ⊆ Ω := fun ⟨ξ, _⟩ ⟨h1, h2⟩ ↦
      hCB (Metric.mem_closedBall.mpr <| by
        rw [Prod.dist_eq, mem_singleton_iff.mp h2, dist_self, Real.dist_eq]
        exact max_le (abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩) hr'.le)
    have hT : Ioo (q.2 - r') (q.2 + r') ⊆ {τ | (q.1, τ) ∈ Ω} :=
      fun _ hτ ↦ hKt ⟨rfl, Ioo_subset_Icc_self hτ⟩
    have hS : Ioo (q.1 - r') (q.1 + r') ⊆ {ξ | (ξ, q.2) ∈ Ω} :=
      fun _ hξ ↦ hKx ⟨Ioo_subset_Icc_self hξ, rfl⟩
    refine ⟨hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_Ioo (hut_t.comp (fun τ ↦ (q.1, τ)) hT
        (continuous_const.prodMk continuous_id).continuousOn)
        ((hsub_ev (isCompact_singleton.prod isCompact_Icc) hKt).mono fun n hn τ hτ ↦
          hasDerivAt_partialTime ((hrn n).2.2.2.2 (q.1, τ) (hn ⟨rfl, Ioo_subset_Icc_self hτ⟩)).2.1)
        (fun _ hτ ↦ hu_t.tendsto_at (hΩ_sub (hT hτ)))
        ⟨by linarith [hr'_pos], by linarith [hr'_pos]⟩,
      (hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_Ioo (huxx_t.comp (fun ξ ↦ (ξ, q.2)) hS
        (continuous_id.prodMk continuous_const).continuousOn)
        ((hsub_ev (isCompact_Icc.prod isCompact_singleton) hKx).mono fun n hn ξ hξ ↦
          hasDerivAt_partialSpace2 ((hrn n).2.2.2.2 (ξ, q.2) (hn ⟨Ioo_subset_Icc_self hξ,
            rfl⟩)).2.2)
        (fun _ hξ ↦ hux_t.tendsto_at (hΩ_sub (hS hξ))) ⟨by linarith [hr'_pos],
          by linarith [hr'_pos]⟩).congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ⟨by linarith [hr'_pos], by linarith [hr'_pos]⟩)
          fun ξ hξ ↦ (hx_prop (ξ, q.2) (hΩ_sub (hS hξ))).2)⟩
  have hΩ_prop (q : ℝ × ℝ) (hq : q ∈ Ω) :
      partialTime u q.1 q.2 = ut q.1 q.2 ∧ partialSpace2 u q.1 q.2 = uxx q.1 q.2 :=
    ⟨by rw [partialTime_apply, (hΩ_deriv q hq).1.deriv], by rw [← ps2_eq_deriv_ps,
      (hΩ_deriv q hq).2.deriv]⟩
  refine ⟨isClassicalHeatRegOn_iff.mpr
    ⟨(hu_t.continuousOn (Filter.Eventually.of_forall hu_c).frequently).mono hΩ_sub,
     ((hux_t.continuousOn (Filter.Eventually.of_forall hux_c).frequently).mono hΩ_sub).congr
       (fun q hq ↦ (hx_prop q (hΩ_sub hq)).2),
     (contΩ (fun _ hKs hK ↦ (hsub_ev hK hKs).mono fun n hn ↦ (hrn n).2.2.1.mono hn) hut_t).congr
       (fun q hq ↦ (hΩ_prop q hq).1),
     (contΩ (fun _ hKs hK ↦ (hsub_ev hK hKs).mono fun n hn ↦ (hrn n).2.2.2.1.mono hn)
       huxx_t).congr (fun q hq ↦ (hΩ_prop q hq).2),
     fun q hq ↦ ⟨(hx_prop q (hΩ_sub hq)).1, (hΩ_deriv q hq).1.differentiableAt,
       (hΩ_deriv q hq).2.differentiableAt⟩⟩, hx_prop, hΩ_prop⟩

private theorem partialSpace2_neg_inv_rn (Φ : ℝ → ℝ → ℝ) (y t : ℝ) :
    -partialSpace2 (fun η τ ↦ (Φ η τ)⁻¹) y t = partialSpace2 (fun η τ ↦ -(Φ η τ)⁻¹) y t := by
  rw [partialSpace2_apply, partialSpace2_apply, show deriv (fun ξ ↦ -(Φ ξ t)⁻¹) =
    fun ξ ↦ -deriv (fun η ↦ (Φ η t)⁻¹) ξ from funext fun _ ↦ deriv.fun_neg, deriv.fun_neg]

private theorem inv_partialSpace_rn {Φ : ℝ → ℝ → ℝ} {z t : ℝ} (hne : Φ z t ≠ 0)
    (hd : DifferentiableAt ℝ (fun ξ ↦ Φ ξ t) z) :
    partialSpace (fun η τ ↦ (Φ η τ)⁻¹) z t = -partialSpace Φ z t / (Φ z t) ^ 2 := by
  have hd' := (hd.hasDerivAt.inv hne).deriv; change deriv (fun ξ ↦ (Φ ξ t)⁻¹) z = _ at hd'
  rw [partialSpace_apply, partialSpace_apply, hd']

private theorem inv_partialSpace2_rn {Φ : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) (hne : ∀ q ∈ Ω, Φ q.1 q.2 ≠ 0)
    (hd1 : ∀ q ∈ Ω, DifferentiableAt ℝ (fun ξ ↦ Φ ξ q.2) q.1)
    (hd2 : DifferentiableAt ℝ (fun ξ ↦ partialSpace Φ ξ p.2) p.1) :
    DifferentiableAt ℝ (fun ξ ↦ partialSpace (fun η τ ↦ (Φ η τ)⁻¹) ξ p.2) p.1 ∧
    partialSpace2 (fun ξ τ ↦ -(Φ ξ τ)⁻¹) p.1 p.2 = partialSpace2 Φ p.1 p.2 / (Φ p.1 p.2) ^ 2 -
      2 * (partialSpace Φ p.1 p.2) ^ 2 / (Φ p.1 p.2) ^ 3 := by
  have hd' := ((hasDerivAt_partialSpace2 hd2).neg.div ((hasDerivAt_partialSpace (hd1 p hp)).pow 2)
    (pow_ne_zero 2 (hne p hp))).congr_of_eventuallyEq (((continuous_id.prodMk
    continuous_const).continuousAt.tendsto.eventually (hΩ.mem_nhds hp)).mono fun ξ hξ ↦
    inv_partialSpace_rn (hne (ξ, p.2) hξ) (hd1 (ξ, p.2) hξ))
  refine ⟨hd'.differentiableAt, ?_⟩; have hdv := hd'.deriv
  change deriv (fun ξ ↦ partialSpace (fun η τ ↦ (Φ η τ)⁻¹) ξ p.2) p.1 = _ at hdv
  simp only [Pi.pow_apply, Pi.neg_apply, Nat.cast_ofNat] at hdv
  rw [← partialSpace_apply, partialSpace_partialSpace] at hdv
  rw [← partialSpace2_neg_inv_rn, hdv]; field_simp [hne p hp]; ring

private theorem isClassicalReciprocalRegOn_to_heatRegOn {Φ : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hreg : IsClassicalReciprocalRegOn Φ Ω) : IsClassicalHeatRegOn Φ Ω := by
  rcases isClassicalReciprocalRegOn_iff.mp hreg with ⟨hc, hxc, htc, hic, hpt⟩
  have h_eq (p : ℝ × ℝ) (hp : p ∈ Ω) : DifferentiableAt ℝ (fun ξ ↦ partialSpace Φ ξ p.2) p.1 ∧
      partialSpace2 Φ p.1 p.2 = 2 * (partialSpace Φ p.1 p.2) ^ 2 / Φ p.1 p.2 -
        (Φ p.1 p.2) ^ 2 * partialSpace2 (fun η τ ↦ (Φ η τ)⁻¹) p.1 p.2 := by
    have hev : (fun ξ ↦ partialSpace Φ ξ p.2) =ᶠ[𝓝 p.1]
        fun ξ ↦ -(Φ ξ p.2) ^ 2 * partialSpace (fun η τ ↦ (Φ η τ)⁻¹) ξ p.2 :=
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually
        (hΩ.mem_nhds hp)).mono fun ξ hξ ↦ by
        dsimp only; rw [inv_partialSpace_rn (hpt (ξ, p.2) hξ).1 (hpt (ξ, p.2) hξ).2.1]
        field_simp [(hpt (ξ, p.2) hξ).1]
    have hd2 : HasDerivAt (fun ξ ↦ partialSpace (fun η τ ↦ (Φ η τ)⁻¹) ξ p.2)
        (partialSpace2 (fun η τ ↦ (Φ η τ)⁻¹) p.1 p.2) p.1 := by
      have h' := (hpt p hp).2.2.2.hasDerivAt; rwa [← partialSpace_apply,
        partialSpace_partialSpace] at h'
    have hd' := ((((hasDerivAt_partialSpace (hpt p hp).2.1).pow 2).neg).mul
      hd2).congr_of_eventuallyEq hev
    refine ⟨hd'.differentiableAt, ?_⟩; have hdv := hd'.deriv
    change deriv (fun ξ ↦ partialSpace Φ ξ p.2) p.1 = _ at hdv
    simp only [Pi.pow_apply, Pi.neg_apply, Nat.cast_ofNat] at hdv
    rw [ps2_eq_deriv_ps, inv_partialSpace_rn (hpt p hp).1 (hpt p hp).2.1] at hdv
    rw [hdv]; field_simp [(hpt p hp).1]; ring
  exact isClassicalHeatRegOn_iff.mpr ⟨hc, hxc, htc, ((((continuousOn_const (c := (2 : ℝ))).mul
    (hxc.pow 2)).div hc (fun p hp ↦ (hpt p hp).1)).sub ((hc.pow 2).mul hic)).congr
      fun p hp ↦ (h_eq p hp).2, fun p hp ↦ ⟨(hpt p hp).2.1, (hpt p hp).2.2.1, (h_eq p hp).1⟩⟩

private theorem classicalReciprocalRegOn_of_heatRegOn {Φ : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hreg : IsClassicalHeatRegOn Φ Ω) (hne : ∀ p ∈ Ω, Φ p.1 p.2 ≠ 0) :
    IsClassicalReciprocalRegOn Φ Ω := by
  rcases isClassicalHeatRegOn_iff.mp hreg with ⟨hc, hxc, htc, hxxc, hpt⟩
  have hinv (p) (hp : p ∈ Ω) :=
    inv_partialSpace2_rn hΩ hp hne (fun q hq ↦ (hpt q hq).1) (hpt p hp).2.2
  exact isClassicalReciprocalRegOn_iff.mpr ⟨hc, hxc, htc, (((hxxc.div (hc.pow 2) fun p hp ↦
    pow_ne_zero 2 (hne p hp)).sub (((continuousOn_const (c := (2 : ℝ))).mul (hxc.pow 2)).div
      (hc.pow 3) fun p hp ↦ pow_ne_zero 3 (hne p hp))).neg).congr fun p hp ↦ by
      dsimp only [Function.uncurry]; rw [← neg_inj, partialSpace2_neg_inv_rn, (hinv p hp).2]
      simp only [Function.uncurry_def, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply,
        Pi.neg_apply]; ring, fun p hp ↦ ⟨hne p hp, (hpt p hp).1, (hpt p hp).2.1, (hinv p hp).1⟩⟩

private theorem limit_moving_s_data {s_seq : ℕ → ℝ → ℝ} {s s' : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hs_pos_n : ∀ n t, 0 < t → 0 < s_seq n t) (hs_diff_n : ∀ n t, 0 < t →
      DifferentiableAt ℝ (s_seq n) t)
    (hs_zero_n : ∀ n, s_seq n 0 = 0) (hs0_t : Tendsto (fun n ↦ s_seq n 0) atTop (𝓝 (s 0)))
    (hs_t : TendstoLocallyUniformlyOn s_seq s atTop (Ioi 0))
    (hs'_t : TendstoLocallyUniformlyOn (fun n ↦ deriv (s_seq n)) s' atTop (Ioi 0))
    (hU_sub : ∀ z t, 0 < t → 0 ≤ z → z ≤ s t → (z, t) ∈ U) :
    (∀ t, 0 < t → 0 ≤ s t) ∧ (∀ t, 0 < t → DifferentiableAt ℝ s t) ∧
      (∀ t, 0 < t → deriv s t = s' t) ∧ s 0 = 0 ∧ IsOpen (movingDomain s) ∧ movingDomain s ⊆ U ∧
      (∀ {K : Set (ℝ × ℝ)}, IsCompact K → K ⊆ movingDomain s →
        ∀ᶠ n in atTop, K ⊆ movingDomain (s_seq n)) :=
  have hs_hd (t : ℝ) (ht : 0 < t) := hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_Ioi hs'_t
    (Filter.Eventually.of_forall fun n τ hτ ↦ (hs_diff_n n τ hτ).hasDerivAt)
    (fun _ hτ ↦ hs_t.tendsto_at hτ) ht
  have hs_diff (t : ℝ) (ht : 0 < t) := (hs_hd t ht).differentiableAt
  have hrec (s' : ℝ → ℝ) : movingDomain s' = reciprocalDomain (fun _ ↦ 0) s' := by
    ext ⟨z, t⟩; simp [mem_movingDomain_iff, mem_reciprocalDomain_iff]
  have h0_t : TendstoLocallyUniformlyOn (fun (_ : ℕ) (_ : ℝ) ↦ (0 : ℝ)) (fun _ ↦ 0) atTop (Ioi 0) :=
    Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε _ _ ↦
      ⟨Ioi 0, self_mem_nhdsWithin, Filter.Eventually.of_forall fun _ _ _ ↦ by simpa using hε⟩
  ⟨fun t ht ↦ ge_of_tendsto (hs_t.tendsto_at ht)
    (Filter.Eventually.of_forall fun n ↦ (hs_pos_n n t ht).le),
    hs_diff, fun t ht ↦ (hs_hd t ht).deriv, tendsto_nhds_unique hs0_t
      (tendsto_const_nhds.congr fun n ↦ (hs_zero_n n).symm), isOpen_movingDomain_rn hs_diff,
    fun p hp ↦ let hM := mem_movingDomain_iff.mp hp; hU_sub p.1 p.2 hM.1 hM.2.1.le hM.2.2.le,
    fun {K} hK hKs ↦ by
      simpa only [← hrec] using reciprocalDomain_subset_eventually
        (X₀_seq := fun _ _ ↦ 0) (X₁_seq := s_seq) (X₀ := fun _ ↦ 0) (X₁ := s)
        (fun _ ↦ continuousOn_const (c := (0 : ℝ)))
        (fun n _ ht ↦ (hs_diff_n n _ ht).continuousAt.continuousWithinAt)
        h0_t hs_t hK (hrec s ▸ hKs)⟩

private theorem limit_reciprocal_reg_data {Φ_seq : ℕ → ℝ → ℝ → ℝ} {X₀_seq X₁_seq : ℕ → ℝ → ℝ}
    {Φ Φx Φt Φxx : ℝ → ℝ → ℝ} {X₀ X₁ : ℝ → ℝ} {U : Set (ℝ × ℝ)} {m : ℝ} (R : ℝ → ℝ → ℝ)
    (hX₀_c_n : ∀ n, ContinuousOn (X₀_seq n) (Ioi 0))
    (hX₁_c_n : ∀ n, ContinuousOn (X₁_seq n) (Ioi 0))
    (hΦ_reg_n : ∀ n, IsClassicalReciprocalRegOn (Φ_seq n) (reciprocalDomain (X₀_seq n) (X₁_seq n)))
    (hX_lt : ∀ t, 0 < t → X₀ t < X₁ t) (hX₀_t : TendstoLocallyUniformlyOn X₀_seq X₀ atTop (Ioi 0))
    (hX₁_t : TendstoLocallyUniformlyOn X₁_seq X₁ atTop (Ioi 0)) (hU_open : IsOpen U)
    (hU_sub : ∀ x t, 0 < t → X₀ t ≤ x → x ≤ X₁ t → (x, t) ∈ U)
    (hΦ_ne : ∀ x t, 0 < t → X₀ t ≤ x → x ≤ X₁ t → Φ x t ≠ 0)
    (hΦ_cU : ∀ n, ContinuousOn (Function.uncurry (Φ_seq n)) U)
    (hΦx_cU : ∀ n, ContinuousOn (Function.uncurry (partialSpace (Φ_seq n))) U)
    (hΦ_dU : ∀ n, ∀ q ∈ U, DifferentiableAt ℝ (fun ξ ↦ Φ_seq n ξ q.2) q.1)
    (hΦ_t : TendstoLocallyUniformlyOn (fun n q ↦ Φ_seq n q.1 q.2) (Function.uncurry Φ) atTop U)
    (hΦx_t : TendstoLocallyUniformlyOn (fun n q ↦ partialSpace (Φ_seq n) q.1 q.2)
      (Function.uncurry Φx) atTop U)
    (hΦt_t : TendstoLocallyUniformlyOn (fun n q ↦ partialTime (Φ_seq n) q.1 q.2)
      (Function.uncurry Φt) atTop (reciprocalDomain X₀ X₁))
    (hΦxx_t : TendstoLocallyUniformlyOn (fun n q ↦ partialSpace2 (Φ_seq n) q.1 q.2)
      (Function.uncurry Φxx) atTop (reciprocalDomain X₀ X₁))
    (hpde_n : ∀ n, ∀ p ∈ reciprocalDomain (X₀_seq n) (X₁_seq n), partialTime (Φ_seq n) p.1 p.2 =
      partialSpace2 (fun ξ τ ↦ -(Φ_seq n ξ τ)⁻¹) p.1 p.2 -
        m * partialSpace (fun η τ ↦ (Φ_seq n η τ)⁻¹) p.1 p.2 + R p.1 p.2) :
    IsClassicalReciprocalRegOn Φ (reciprocalDomain X₀ X₁) ∧
      (∀ t, 0 < t → DifferentiableAt ℝ (fun ξ ↦ Φ ξ t) (X₀ t) ∧
        DifferentiableAt ℝ (fun ξ ↦ Φ ξ t) (X₁ t)) ∧
      (∀ x t, 0 < t → X₀ t < x → x < X₁ t → partialTime Φ x t =
        partialSpace2 (fun ξ τ ↦ -(Φ ξ τ)⁻¹) x t -
          m * partialSpace (fun η τ ↦ (Φ η τ)⁻¹) x t + R x t) ∧
      (∀ τ, 0 < τ → Tendsto (fun n ↦ Φ_seq n (X₀_seq n τ) τ) atTop (𝓝 (Φ (X₀ τ) τ))) ∧
      (∀ τ, 0 < τ → Tendsto (fun n ↦ Φ_seq n (X₁_seq n τ) τ) atTop (𝓝 (Φ (X₁ τ) τ))) ∧
      (∀ τ, 0 < τ → Tendsto (fun n ↦ partialSpace (Φ_seq n) (X₀_seq n τ) τ) atTop
        (𝓝 (partialSpace Φ (X₀ τ) τ))) ∧
      (∀ τ, 0 < τ → Tendsto (fun n ↦ partialSpace (Φ_seq n) (X₁_seq n τ) τ) atTop
        (𝓝 (partialSpace Φ (X₁ τ) τ))) := by
  have hΩ_open := isOpen_reciprocalDomain_rn
    (hX₀_t.continuousOn (Filter.Eventually.of_forall hX₀_c_n).frequently)
    (hX₁_t.continuousOn (Filter.Eventually.of_forall hX₁_c_n).frequently)
  have hΩ_sub : reciprocalDomain X₀ X₁ ⊆ U := fun p hp ↦
    let hM := mem_reciprocalDomain_iff.mp hp; hU_sub p.1 p.2 hM.1 hM.2.1.le hM.2.2.le
  have hsub_ev {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ reciprocalDomain X₀ X₁) :=
    reciprocalDomain_subset_eventually hX₀_c_n hX₁_c_n hX₀_t hX₁_t hK hKs
  obtain ⟨hΦ_heat, hx_prop, hΩ_prop⟩ := classicalHeatRegOn_of_tendstoLocallyUniformlyOn hU_open
    hΩ_open hΩ_sub hΦ_cU hΦx_cU hΦ_dU hsub_ev (fun n ↦ isClassicalReciprocalRegOn_to_heatRegOn
      (isOpen_reciprocalDomain_rn (hX₀_c_n n) (hX₁_c_n n)) (hΦ_reg_n n)) hΦ_t hΦx_t hΦt_t hΦxx_t
  refine ⟨classicalReciprocalRegOn_of_heatRegOn hΩ_open hΦ_heat fun p hp ↦
      let hM := mem_reciprocalDomain_iff.mp hp; hΦ_ne p.1 p.2 hM.1 hM.2.1.le hM.2.2.le,
    fun t ht ↦ ⟨(hx_prop (X₀ t, t) (hU_sub _ t ht le_rfl (hX_lt t ht).le)).1,
      (hx_prop (X₁ t, t) (hU_sub _ t ht (hX_lt t ht).le le_rfl)).1⟩, fun x t ht h0 h1 ↦ ?_,
    fun τ hτ ↦ tendsto_at_s hU_open hΦ_cU hΦ_t hX₀_t hτ (hU_sub _ τ hτ le_rfl (hX_lt τ hτ).le),
    fun τ hτ ↦ tendsto_at_s hU_open hΦ_cU hΦ_t hX₁_t hτ (hU_sub _ τ hτ (hX_lt τ hτ).le le_rfl),
    fun τ hτ ↦ (hx_prop (X₀ τ, τ) (hU_sub _ τ hτ le_rfl (hX_lt τ hτ).le)).2 ▸
      tendsto_at_s hU_open hΦx_cU hΦx_t hX₀_t hτ (hU_sub _ τ hτ le_rfl (hX_lt τ hτ).le),
    fun τ hτ ↦ (hx_prop (X₁ τ, τ) (hU_sub _ τ hτ (hX_lt τ hτ).le le_rfl)).2 ▸
      tendsto_at_s hU_open hΦx_cU hΦx_t hX₁_t hτ (hU_sub _ τ hτ (hX_lt τ hτ).le le_rfl)⟩
  have hp : (x, t) ∈ reciprocalDomain X₀ X₁ := mem_reciprocalDomain_iff.mpr ⟨ht, h0, h1⟩
  have hhr := isClassicalHeatRegOn_iff.mp hΦ_heat; have hne := hΦ_ne x t ht h0.le h1.le
  have hev := (hsub_ev isCompact_singleton (singleton_subset_iff.mpr hp)).mono fun n hn ↦ by
    have hΩn := isOpen_reciprocalDomain_rn (hX₀_c_n n) (hX₁_c_n n)
    have hrn :=
      isClassicalHeatRegOn_iff.mp (isClassicalReciprocalRegOn_to_heatRegOn hΩn (hΦ_reg_n n))
    have hptn := (isClassicalReciprocalRegOn_iff.mp (hΦ_reg_n n)).2.2.2.2
    have h := hpde_n n (x, t) (hn rfl)
    rwa [(inv_partialSpace2_rn hΩn (hn rfl) (fun q hq ↦ (hptn q hq).1)
        (fun q hq ↦ (hrn.2.2.2.2 q hq).1) (hrn.2.2.2.2 (x, t) (hn rfl)).2.2).2,
      inv_partialSpace_rn (hptn (x, t) (hn rfl)).1 (hptn (x, t) (hn rfl)).2.1] at h
  have hinv := (inv_partialSpace2_rn hΩ_open hp (fun q hq ↦ let hM := mem_reciprocalDomain_iff.mp hq
    hΦ_ne q.1 q.2 hM.1 hM.2.1.le hM.2.2.le) (fun q hq ↦ (hhr.2.2.2.2 q hq).1)
    (hhr.2.2.2.2 (x, t) hp).2.2).2
  rw [(hΩ_prop (x, t) hp).1, hinv, inv_partialSpace_rn hne (hhr.2.2.2.2 (x, t) hp).1,
    (hΩ_prop (x, t) hp).2, (hx_prop (x, t) (hΩ_sub hp)).2]
  exact tendsto_nhds_unique (hΦt_t.tendsto_at hp) ((((((hΦxx_t.tendsto_at hp).div
    ((hΦ_t.tendsto_at (hΩ_sub hp)).pow 2) (pow_ne_zero 2 hne)).sub ((tendsto_const_nhds.mul
    ((hΦx_t.tendsto_at (hΩ_sub hp)).pow 2)).div ((hΦ_t.tendsto_at (hΩ_sub hp)).pow 3)
    (pow_ne_zero 3 hne))).sub (tendsto_const_nhds.mul ((hΦx_t.tendsto_at (hΩ_sub hp)).neg.div
    ((hΦ_t.tendsto_at (hΩ_sub hp)).pow 2) (pow_ne_zero 2 hne)))).add tendsto_const_nhds).congr'
    (hev.mono fun _ h ↦ h.symm))

private theorem exp_integral_eq_of_robin_tendsto {hn : ℕ → ℝ} {c_seq I_seq : ℕ → ℝ} {c I vt w₀ : ℝ}
    (hh_pos : ∀ n, 0 < hn n) (hh_tend : Tendsto hn atTop atTop) (hc : Tendsto c_seq atTop (𝓝 c))
    (hI : Tendsto I_seq atTop (𝓝 I)) (hw₀ : w₀ ≠ 0)
    (heq : ∀ n, hn n * vt = (hn n * 1 + c_seq n) * w₀ * Real.exp (I_seq n)) : Real.exp I =
      vt / w₀ := by
  have h1 : Tendsto (fun n ↦ 1 + c_seq n / hn n) atTop (𝓝 1) := by
    have h0 := hc.mul (tendsto_inv_atTop_zero.comp hh_tend); rw [mul_zero] at h0
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  exact tendsto_nhds_unique
    (by simpa using h1.mul (Real.continuous_exp.continuousAt.tendsto.comp hI))
    (tendsto_const_nhds.congr fun n ↦ by
      have hhne := (hh_pos n).ne'
      rw [show 1 + c_seq n / hn n = (hn n * 1 + c_seq n) / hn n from by field_simp [hhne],
        div_mul_eq_mul_div, ← mul_div_mul_right _ (hn n) hw₀, mul_right_comm _ _ w₀, ← heq n,
        mul_div_mul_left _ _ hhne])

private theorem tendsto_robin_log_integral_Ioc {t w₀ vt : ℝ} (ht : 0 < t) (hw₀ : w₀ ≠ 0)
    {hn : ℕ → ℝ} {c_seq : ℕ → ℝ} {c : ℝ} {F_seq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hh_pos : ∀ n, 0 < hn n) (hh_tend : Tendsto hn atTop atTop) (hc : Tendsto c_seq atTop (𝓝 c))
    (hF : ∀ n, IntervalIntegrable (F_seq n) volume 0 t ∧
      hn n * vt = (hn n * 1 + c_seq n) * w₀ * Real.exp (∫ τ in (0 : ℝ)..t, F_seq n τ))
    (hF_lim : ∀ τ ∈ Ioc 0 t, Tendsto (fun n ↦ F_seq n τ) atTop (𝓝 (f τ)))
    (hb : ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 t) volume ∧
      ∀ n, ∀ τ ∈ Ioc 0 t, |F_seq n τ| ≤ bound τ) :
    IntervalIntegrable f volume 0 t ∧ ∫ τ in (0 : ℝ)..t, f τ = Real.log (vt / w₀) :=
  let ⟨_, hbi, hbl⟩ := hb
  let ⟨hii, hint⟩ := tendsto_intervalIntegral_of_dominated_Ioc ht (fun n ↦ (hF n).1) hF_lim hbi hbl
  ⟨hii, by simpa [Real.log_exp] using congrArg Real.log (exp_integral_eq_of_robin_tendsto
    hh_pos hh_tend hc hint hw₀ fun n ↦ (hF n).2)⟩

private theorem tendsto_bdry_eq_of_dominated_Ioc {t : ℝ} (ht : 0 < t) {F_seq : ℕ → ℝ → ℝ}
    {f : ℝ → ℝ} {X_seq : ℕ → ℝ → ℝ} {X : ℝ → ℝ}
    (hF : ∀ n, IntervalIntegrable (F_seq n) volume 0 t ∧
      X_seq n t = 0 + ∫ τ in (0 : ℝ)..t, F_seq n τ)
    (hF_lim : ∀ τ ∈ Ioc 0 t, Tendsto (fun n ↦ F_seq n τ) atTop (𝓝 (f τ)))
    (hX_lim : Tendsto (fun n ↦ X_seq n t) atTop (𝓝 (X t)))
    (hb : ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 t) volume ∧
      ∀ n, ∀ τ ∈ Ioc 0 t, |F_seq n τ| ≤ bound τ) :
    IntervalIntegrable f volume 0 t ∧ X t = 0 + ∫ τ in (0 : ℝ)..t, f τ :=
  let ⟨_, hbi, hbl⟩ := hb
  let ⟨hii, hint⟩ := tendsto_intervalIntegral_of_dominated_Ioc ht (fun n ↦ (hF n).1) hF_lim hbi hbl
  ⟨hii, tendsto_nhds_unique hX_lim ((tendsto_const_nhds.add hint).congr fun n ↦ (hF n).2.symm)⟩

private theorem tendsto_exp_log_eq_of_dominated_Ioc {t m sgn : ℝ} (ht : 0 < t) (hm : m ≠ 0)
    {F_seq : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {Y_seq : ℕ → ℝ → ℝ} {Y : ℝ → ℝ}
    (hF : ∀ n, IntervalIntegrable (F_seq n) volume 0 t ∧
      0 < 1 + m * (0 + sgn * ∫ τ in (0 : ℝ)..t, F_seq n τ) ∧
      Y_seq n t = Real.log (1 + m * (0 + sgn * ∫ τ in (0 : ℝ)..t, F_seq n τ)) / m)
    (hF_lim : ∀ τ ∈ Ioc 0 t, Tendsto (fun n ↦ F_seq n τ) atTop (𝓝 (f τ)))
    (hY_lim : Tendsto (fun n ↦ Y_seq n t) atTop (𝓝 (Y t)))
    (hb : ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 t) volume ∧
      ∀ n, ∀ τ ∈ Ioc 0 t, |F_seq n τ| ≤ bound τ) :
    IntervalIntegrable f volume 0 t ∧ 0 < 1 + m * (0 + sgn * ∫ τ in (0 : ℝ)..t, f τ) ∧
      Y t = Real.log (1 + m * (0 + sgn * ∫ τ in (0 : ℝ)..t, f τ)) / m := by
  obtain ⟨_, hbi, hbl⟩ := hb
  obtain ⟨hii, hint⟩ :=
    tendsto_intervalIntegral_of_dominated_Ioc ht (fun n ↦ (hF n).1) hF_lim hbi hbl
  have hexp : Real.exp (m * Y t) = 1 + m * (0 + sgn * ∫ τ in (0 : ℝ)..t, f τ) :=
    tendsto_nhds_unique (Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := m)).mul hY_lim)) ((tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hint)))).congr
        fun n ↦ by
        have h1 := Real.exp_log (hF n).2.1
        rw [← (show m * Y_seq n t = Real.log (1 + m * (0 + sgn * ∫ τ in (0 : ℝ)..t, F_seq n τ))
          from by rw [(hF n).2.2, mul_div_cancel₀ _ hm])] at h1; exact h1.symm)
  exact ⟨hii, hexp ▸ Real.exp_pos _, by rw [← hexp, Real.log_exp, mul_div_cancel_left₀ _ hm]⟩

private theorem p12_uniqueness_links {P : (ℝ → ℝ → ℝ) → (ℝ → ℝ) → Prop}
    {u_seq : ℕ → ℝ → ℝ → ℝ} {s_seq : ℕ → ℝ → ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hP : P u s) (hU_sub : ∀ z t, 0 < t → 0 ≤ z → z ≤ s t → (z, t) ∈ U)
    (hs0_t : Tendsto (fun n ↦ s_seq n 0) atTop (𝓝 (s 0)))
    (hs_t : TendstoLocallyUniformlyOn s_seq s atTop (Ioi 0))
    (hu_t : TendstoLocallyUniformlyOn (fun n q ↦ u_seq n q.1 q.2) (Function.uncurry u) atTop U) :
    ((∀ u' s', P u' s' → (∀ z t, 0 < t → 0 ≤ z → z ≤ s' t → u' z t = u z t) ∧
        (∀ t, 0 ≤ t → s' t = s t)) → ∀ u_u s_u, P u_u s_u →
      (∀ z t, 0 < t → 0 ≤ z → z ≤ s_u t → Tendsto (fun n ↦ u_seq n z t) atTop (𝓝 (u_u z t))) ∧
      (∀ t, 0 ≤ t → Tendsto (fun n ↦ s_seq n t) atTop (𝓝 (s_u t)))) ∧
    ((∃! sol : (ℝ → ℝ → ℝ) × (ℝ → ℝ), P sol.1 sol.2) → ∀ u_u s_u, P u_u s_u → u_u = u ∧
      s_u = s ∧ (∀ q ∈ U, Tendsto (fun n ↦ u_seq n q.1 q.2) atTop (𝓝 (u_u q.1 q.2))) ∧
      (∀ t, 0 ≤ t → Tendsto (fun n ↦ s_seq n t) atTop (𝓝 (s_u t)))) :=
  ⟨fun huniq u_u s_u hPu ↦ let ⟨huu, hsu⟩ := huniq u_u s_u hPu
    ⟨fun z t ht hz0 hzs ↦ huu z t ht hz0 hzs ▸
      hu_t.tendsto_at (hU_sub z t ht hz0 (hsu t ht.le ▸ hzs)),
      fun t ht ↦ hsu t ht ▸ ht.eq_or_lt.elim (fun h ↦ h ▸ hs0_t) (fun h ↦ hs_t.tendsto_at h)⟩,
   fun huniq u_u s_u hPu ↦ by
     obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (huniq.unique (y₁ := (u_u, s_u)) (y₂ := (u, s)) hPu hP)
     exact ⟨rfl, rfl, fun q hq ↦ hu_t.tendsto_at hq,
       fun t ht ↦ ht.eq_or_lt.elim (fun h ↦ h ▸ hs0_t) (fun h ↦ hs_t.tendsto_at h)⟩⟩

private theorem p34_uniqueness_links {P : (ℝ → ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop}
    {Φ_seq : ℕ → ℝ → ℝ → ℝ} {X₀_seq X₁_seq : ℕ → ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {X₀ X₁ : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hP : P Φ X₀ X₁)
    (hU_sub : ∀ x t, 0 < t → X₀ t ≤ x → x ≤ X₁ t → (x, t) ∈ U)
    (hX₀_t : TendstoLocallyUniformlyOn X₀_seq X₀ atTop (Ioi 0))
    (hX₁_t : TendstoLocallyUniformlyOn X₁_seq X₁ atTop (Ioi 0))
    (hΦ_t : TendstoLocallyUniformlyOn (fun n q ↦ Φ_seq n q.1 q.2) (Function.uncurry Φ) atTop U) :
    ((∀ Φ' X₀' X₁', P Φ' X₀' X₁' → (∀ x t, 0 < t → X₀' t ≤ x → x ≤ X₁' t → Φ' x t = Φ x t) ∧
        (∀ t, 0 < t → X₀' t = X₀ t ∧ X₁' t = X₁ t)) → ∀ Φ_u X₀_u X₁_u, P Φ_u X₀_u X₁_u →
      (∀ x t, 0 < t → X₀_u t ≤ x → x ≤ X₁_u t → Tendsto (fun n ↦ Φ_seq n x t) atTop (𝓝 (Φ_u x t))) ∧
      (∀ t, 0 < t → Tendsto (fun n ↦ X₀_seq n t) atTop (𝓝 (X₀_u t)) ∧
        Tendsto (fun n ↦ X₁_seq n t) atTop (𝓝 (X₁_u t)))) ∧
    ((∃! sol : (ℝ → ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ), P sol.1 sol.2.1 sol.2.2) →
      ∀ Φ_u X₀_u X₁_u, P Φ_u X₀_u X₁_u → Φ_u = Φ ∧ X₀_u = X₀ ∧ X₁_u = X₁ ∧
      (∀ q ∈ U, Tendsto (fun n ↦ Φ_seq n q.1 q.2) atTop (𝓝 (Φ_u q.1 q.2))) ∧
      (∀ t, 0 < t → Tendsto (fun n ↦ X₀_seq n t) atTop (𝓝 (X₀_u t)) ∧
        Tendsto (fun n ↦ X₁_seq n t) atTop (𝓝 (X₁_u t)))) :=
  ⟨fun huniq Φ_u X₀_u X₁_u hPu ↦ let ⟨hΦu, hX_u⟩ := huniq Φ_u X₀_u X₁_u hPu
    ⟨fun x t ht h0 h1 ↦ hΦu x t ht h0 h1 ▸
        hΦ_t.tendsto_at (hU_sub x t ht ((hX_u t ht).1 ▸ h0) ((hX_u t ht).2 ▸ h1)),
      fun t ht ↦ (hX_u t ht).1 ▸ (hX_u t ht).2 ▸ ⟨hX₀_t.tendsto_at ht, hX₁_t.tendsto_at ht⟩⟩,
   fun huniq Φ_u X₀_u X₁_u hPu ↦ by
     obtain ⟨rfl, hX⟩ := Prod.ext_iff.mp
       (huniq.unique (y₁ := (Φ_u, X₀_u, X₁_u)) (y₂ := (Φ, X₀, X₁)) hPu hP)
     obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hX
     exact ⟨rfl, rfl, rfl, fun q hq ↦ hΦ_t.tendsto_at hq,
       fun t ht ↦ ⟨hX₀_t.tendsto_at ht, hX₁_t.tendsto_at ht⟩⟩⟩


/-- **Theorem 2.13 (`P_1^* → P_1`)** (`\label{epsilon-0}`, `main.tex:619-631`): as `h_n(t) → +∞`
for `ε = 1`, locally uniformly `C^{2,1}`-convergent `(P_{1n}^*)` solutions converge to `(P_1)`. -/
theorem theorem_2_13_epsilon_0_P1 {h : ℕ → ℝ → ℝ} {L v w_m : ℝ → ℝ}
    {w_seq : ℕ → ℝ → ℝ → ℝ} {s_seq : ℕ → ℝ → ℝ} {w wz wt wzz : ℝ → ℝ → ℝ} {s s' : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (_hh_cont : ∀ n, ContinuousOn (h n) (Ioi 0))
    (hh_pos : ∀ n t, 0 < t → 0 < h n t)
    (hh_tend : ∀ t, 0 < t → Tendsto (fun n ↦ h n t) atTop atTop)
    (hAdm : IsAdmissibleStefanCoeffs L v w_m)
    (hP1_seq : ∀ n, IsProblemP1StarSolution 1 (h n) L v w_m (w_seq n) (s_seq n))
    (hs0_tend : Tendsto (fun n ↦ s_seq n 0) atTop (𝓝 (s 0)))
    (hs_tend : TendstoLocallyUniformlyOn s_seq s atTop (Ioi 0))
    (hs'_tend : TendstoLocallyUniformlyOn (fun n ↦ deriv (s_seq n)) s' atTop (Ioi 0))
    (hU_open : IsOpen U) (hU_sub : ∀ z t, 0 < t → 0 ≤ z → z ≤ s t → (z, t) ∈ U)
    (hw_cU : ∀ n, ContinuousOn (Function.uncurry (w_seq n)) U)
    (hwz_cU : ∀ n, ContinuousOn (Function.uncurry (partialSpace (w_seq n))) U)
    (hw_dU : ∀ n, ∀ q ∈ U, DifferentiableAt ℝ (fun ξ ↦ w_seq n ξ q.2) q.1)
    (hw_tend : TendstoLocallyUniformlyOn (fun n q ↦ w_seq n q.1 q.2) (Function.uncurry w) atTop U)
    (hwz_tend : TendstoLocallyUniformlyOn (fun n q ↦ partialSpace (w_seq n) q.1 q.2)
      (Function.uncurry wz) atTop U)
    (hwt_tend : TendstoLocallyUniformlyOn (fun n q ↦ partialTime (w_seq n) q.1 q.2)
      (Function.uncurry wt) atTop (movingDomain s))
    (hwzz_tend : TendstoLocallyUniformlyOn (fun n q ↦ partialSpace2 (w_seq n) q.1 q.2)
      (Function.uncurry wzz) atTop (movingDomain s)) :
    IsProblemP1Solution L v w_m w s ∧ ((∀ w' s', IsProblemP1Solution L v w_m w' s' →
      (∀ z t, 0 < t → 0 ≤ z → z ≤ s' t → w' z t = w z t) ∧ (∀ t, 0 ≤ t → s' t = s t)) →
      ∀ w_u s_u, IsProblemP1Solution L v w_m w_u s_u → (∀ z t, 0 < t → 0 ≤ z → z ≤ s_u t →
      Tendsto (fun n ↦ w_seq n z t) atTop (𝓝 (w_u z t))) ∧ (∀ t, 0 ≤ t →
      Tendsto (fun n ↦ s_seq n t) atTop (𝓝 (s_u t)))) ∧ ((∃! sol : (ℝ → ℝ → ℝ) × (ℝ → ℝ),
      IsProblemP1Solution L v w_m sol.1 sol.2) → ∀ w_u s_u, IsProblemP1Solution L v w_m w_u s_u →
      w_u = w ∧ s_u = s ∧ (∀ q ∈ U, Tendsto (fun n ↦ w_seq n q.1 q.2) atTop (𝓝 (w_u q.1 q.2))) ∧
      (∀ t, 0 ≤ t → Tendsto (fun n ↦ s_seq n t) atTop (𝓝 (s_u t)))) := by
  have hP1n (n : ℕ) := isProblemP1StarSolution_iff.mp (hP1_seq n)
  obtain ⟨hs_nn, hs_diff, hs_deriv, hs_zero, hΩ_open, hΩ_sub, hsub_ev⟩ := limit_moving_s_data
    (fun n t ht ↦ (hP1n n).1 t ht) (fun n t ht ↦ (hP1n n).2.1 t ht)
    (fun n ↦ (hP1n n).2.2.2.2.2.2.2) hs0_tend hs_tend hs'_tend hU_sub
  obtain ⟨hw_reg, hx_prop, hΩ_prop⟩ := classicalHeatRegOn_of_tendstoLocallyUniformlyOn hU_open
    hΩ_open hΩ_sub hw_cU hwz_cU hw_dU hsub_ev (fun n ↦ (hP1n n).2.2.1) hw_tend hwz_tend
    hwt_tend hwzz_tend
  have hws (t) (ht : 0 < t) : w (s t) t = w_m t := tendsto_nhds_unique
    (tendsto_at_s hU_open hw_cU hw_tend hs_tend ht (hU_sub _ t ht (hs_nn t ht) le_rfl))
    (tendsto_const_nhds.congr fun n ↦ ((hP1n n).2.2.2.2.2.1 t ht).symm)
  have hw0 (t) (ht : 0 < t) : w 0 t = v t := have hp := hU_sub 0 t ht le_rfl (hs_nn t ht)
    tendsto_nhds_unique (hw_tend.tendsto_at hp)
      (robin_fixed_face_tendsto_dirichlet_of_tendsto_partialSpace h v w_seq (hh_pos · t ht)
      (hh_tend t ht) (fun n ↦ by simpa using ((hP1n n).2.2.2.2.2.2.1 t ht).2)
      (hwz_tend.tendsto_at hp))
  have hP1 : IsProblemP1Solution L v w_m w s := isProblemP1Solution_iff.mpr
    ⟨fun t ht ↦ lt_of_le_of_ne (hs_nn t ht) fun h0 ↦
        (hAdm.wm_lt_v ht).ne (by rw [← hw0 t ht, h0, hws t ht]),
      hs_diff, hw_reg, fun z t ht hz0 hzs ↦ by
        have hp : (z, t) ∈ movingDomain s := mem_movingDomain_iff.mpr ⟨ht, hz0, hzs⟩
        rw [(hΩ_prop (z, t) hp).2, (hΩ_prop (z, t) hp).1]
        exact tendsto_nhds_unique (hwzz_tend.tendsto_at hp) ((hwt_tend.tendsto_at hp).congr'
          ((hsub_ev isCompact_singleton (singleton_subset_iff.mpr hp)).mono fun n hn ↦
            let hM := mem_movingDomain_iff.mp (hn rfl)
            ((hP1n n).2.2.2.1 z t hM.1 hM.2.1 hM.2.2).symm)),
      fun t ht ↦ have hp := hU_sub _ t ht (hs_nn t ht) le_rfl
        ⟨(hx_prop _ hp).1, (hx_prop _ hp).2.trans (tendsto_nhds_unique
          (tendsto_at_s hU_open hwz_cU hwz_tend hs_tend ht hp) ((hs_deriv t ht ▸
          tendsto_const_nhds.mul (hs'_tend.tendsto_at ht)).congr fun n ↦
          ((hP1n n).2.2.2.2.1 t ht).2.symm))⟩, hws, hw0, hs_zero⟩
  exact ⟨hP1, p12_uniqueness_links hP1 hU_sub hs0_tend hs_tend hw_tend⟩

/-- **Theorem 2.13 (`P_2^* → P_2`)** (`\label{epsilon-0}`, `main.tex:619-631`): as `h_n(t) → +∞`
for `ε = 1`, locally uniformly `C^{2,1}`-convergent `(P_{2n}^*)` solutions converge to `(P_2)`. -/
theorem theorem_2_13_epsilon_0_P2 {h : ℕ → ℝ → ℝ} {σ : ℝ} {L v w_m : ℝ → ℝ}
    {x_seq : ℕ → ℝ → ℝ → ℝ} {s_seq : ℕ → ℝ → ℝ} {x xz xt xzz : ℝ → ℝ → ℝ} {s s' : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hσ : σ ≠ 0) (_hh_cont : ∀ n, ContinuousOn (h n) (Ioi 0))
    (hh_pos : ∀ n t, 0 < t → 0 < h n t)
    (hh_tend : ∀ t, 0 < t → Tendsto (fun n ↦ h n t) atTop atTop)
    (hAdm : IsAdmissibleStefanCoeffs L v w_m)
    (hP2_seq : ∀ n, IsProblemP2StarSolution 1 σ (h n) L v w_m (x_seq n) (s_seq n))
    (hs0_tend : Tendsto (fun n ↦ s_seq n 0) atTop (𝓝 (s 0)))
    (hs_tend : TendstoLocallyUniformlyOn s_seq s atTop (Ioi 0))
    (hs'_tend : TendstoLocallyUniformlyOn (fun n ↦ deriv (s_seq n)) s' atTop (Ioi 0))
    (hU_open : IsOpen U) (hU_sub : ∀ z t, 0 < t → 0 ≤ z → z ≤ s t → (z, t) ∈ U)
    (hx_cU : ∀ n, ContinuousOn (Function.uncurry (x_seq n)) U)
    (hxz_cU : ∀ n, ContinuousOn (Function.uncurry (partialSpace (x_seq n))) U)
    (hx_dU : ∀ n, ∀ q ∈ U, DifferentiableAt ℝ (fun ξ ↦ x_seq n ξ q.2) q.1)
    (hx_tend : TendstoLocallyUniformlyOn (fun n q ↦ x_seq n q.1 q.2) (Function.uncurry x) atTop U)
    (hxz_tend : TendstoLocallyUniformlyOn (fun n q ↦ partialSpace (x_seq n) q.1 q.2)
      (Function.uncurry xz) atTop U)
    (hxt_tend : TendstoLocallyUniformlyOn (fun n q ↦ partialTime (x_seq n) q.1 q.2)
      (Function.uncurry xt) atTop (movingDomain s))
    (hxzz_tend : TendstoLocallyUniformlyOn (fun n q ↦ partialSpace2 (x_seq n) q.1 q.2)
      (Function.uncurry xzz) atTop (movingDomain s)) :
    IsProblemP2Solution σ L v w_m x s ∧ ((∀ x' s', IsProblemP2Solution σ L v w_m x' s' →
      (∀ z t, 0 < t → 0 ≤ z → z ≤ s' t → x' z t = x z t) ∧ (∀ t, 0 ≤ t → s' t = s t)) →
      ∀ x_u s_u, IsProblemP2Solution σ L v w_m x_u s_u → (∀ z t, 0 < t → 0 ≤ z → z ≤ s_u t →
      Tendsto (fun n ↦ x_seq n z t) atTop (𝓝 (x_u z t))) ∧ (∀ t, 0 ≤ t →
      Tendsto (fun n ↦ s_seq n t) atTop (𝓝 (s_u t)))) ∧ ((∃! sol : (ℝ → ℝ → ℝ) × (ℝ → ℝ),
      IsProblemP2Solution σ L v w_m sol.1 sol.2) →
        ∀ x_u s_u, IsProblemP2Solution σ L v w_m x_u s_u →
      x_u = x ∧ s_u = s ∧ (∀ q ∈ U, Tendsto (fun n ↦ x_seq n q.1 q.2) atTop (𝓝 (x_u q.1 q.2))) ∧
      (∀ t, 0 ≤ t → Tendsto (fun n ↦ s_seq n t) atTop (𝓝 (s_u t)))) := by
  have hP2n (n : ℕ) := isProblemP2StarSolution_iff.mp (hP2_seq n)
  obtain ⟨hs_nn, hs_diff, hs_deriv, hs_zero, hΩ_open, hΩ_sub, hsub_ev⟩ := limit_moving_s_data
    (fun n t ht ↦ (hP2n n).1 t ht) (fun n t ht ↦ (hP2n n).2.1 t ht)
    (fun n ↦ (hP2n n).2.2.2.2.2.2.2) hs0_tend hs_tend hs'_tend hU_sub
  obtain ⟨hx_reg, hx_prop, hΩ_prop⟩ := classicalHeatRegOn_of_tendstoLocallyUniformlyOn hU_open
    hΩ_open hΩ_sub hx_cU hxz_cU hx_dU hsub_ev (fun n ↦ (hP2n n).2.2.1) hx_tend hxz_tend
    hxt_tend hxzz_tend
  have hx_cU_lim := hx_tend.continuousOn (Filter.Eventually.of_forall hx_cU).frequently
  have hx_int (t) (ht : 0 < t) : IntervalIntegrable (fun ξ ↦ x ξ t) volume 0 (s t) ∧
      ∫ ξ in (0 : ℝ)..(s t), x ξ t = (2 / σ) * Real.log (v t / w_m t) := by
    refine ⟨(hx_cU_lim.comp (continuousOn_id.prodMk continuousOn_const) fun ξ
      (hξ : ξ ∈ Icc 0 (s t)) ↦ hU_sub ξ t ht hξ.1 hξ.2).intervalIntegrable_of_Icc (hs_nn t ht), ?_⟩
    have hint_t := tendsto_moving_intervalIntegral (hU_open.preimage (continuous_id.prodMk
      continuous_const))
        (fun n ↦ (hx_cU n).comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hξ ↦ hξ) (hx_tend.comp (fun ξ ↦ (ξ, t)) (fun _ hξ ↦ hξ)
      (continuous_id.prodMk continuous_const).continuousOn) (hs_nn t ht)
      (fun ξ hξ ↦ hU_sub ξ t ht hξ.1 hξ.2) (hs_tend.tendsto_at ht)
    have hlog := congrArg Real.log (exp_integral_eq_of_robin_tendsto (hh_pos · t ht) (hh_tend t ht)
      (tendsto_const_nhds.mul (hx_tend.tendsto_at (hU_sub 0 t ht le_rfl (hs_nn t ht))))
      (tendsto_const_nhds.mul hint_t) (hAdm.wm_ne_zero ht)
        (fun n ↦ ((hP2n n).2.2.2.2.2.2.1 t ht).2))
    rw [Real.log_exp] at hlog; dsimp [Function.comp, Function.uncurry] at hlog
    rw [← hlog]; field_simp [hσ]
  have hP2 : IsProblemP2Solution σ L v w_m x s := isProblemP2Solution_iff.mpr
    ⟨fun t ht ↦ lt_of_le_of_ne (hs_nn t ht) fun h0 ↦ by
        have hi := (hx_int t ht).2; rw [h0, intervalIntegral.integral_same] at hi
        exact mul_ne_zero (div_ne_zero two_ne_zero hσ)
          (Real.log_pos ((one_lt_div (hAdm.wm_pos ht)).mpr (hAdm.wm_lt_v ht))).ne' hi.symm,
     hs_diff, hx_reg, fun z t ht hz0 hzs ↦ by
       have hp : (z, t) ∈ movingDomain s := mem_movingDomain_iff.mpr ⟨ht, hz0, hzs⟩
       rw [(hΩ_prop (z, t) hp).1, (hΩ_prop (z, t) hp).2, (hx_prop (z, t) (hΩ_sub hp)).2]
       exact tendsto_nhds_unique (hxt_tend.tendsto_at hp) ((((hxzz_tend.tendsto_at hp).sub
         ((tendsto_const_nhds.mul (hx_tend.tendsto_at (hΩ_sub hp))).mul
           (hxz_tend.tendsto_at (hΩ_sub hp))))).congr' ((hsub_ev isCompact_singleton
         (singleton_subset_iff.mpr hp)).mono fun n hn ↦
           let hM := mem_movingDomain_iff.mp (hn rfl)
           ((hP2n n).2.2.2.1 z t hM.1 hM.2.1 hM.2.2).symm)),
     fun t ht ↦ tendsto_nhds_unique (tendsto_at_s hU_open hx_cU hx_tend hs_tend ht
       (hU_sub _ t ht (hs_nn t ht) le_rfl)) ((hs_deriv t ht ▸ tendsto_const_nhds.mul
       (hs'_tend.tendsto_at ht)).congr fun n ↦ ((hP2n n).2.2.2.2.1 t ht).symm),
     fun t ht ↦ have hp := hU_sub _ t ht (hs_nn t ht) le_rfl
       have h_s := tendsto_at_s hU_open hx_cU hx_tend hs_tend ht hp
       ⟨(hx_prop _ hp).1, (hx_prop _ hp).2.trans (tendsto_nhds_unique
         (tendsto_at_s hU_open hxz_cU hxz_tend hs_tend ht hp) ((tendsto_const_nhds.add
         ((tendsto_const_nhds.mul (h_s.pow 2)).mul tendsto_const_nhds)).congr fun n ↦
         ((hP2n n).2.2.2.2.2.1 t ht).2.symm))⟩, hx_int, hs_zero⟩
  exact ⟨hP2, p12_uniqueness_links hP2 hU_sub hs0_tend hs_tend hx_tend⟩

/-- **Theorem 2.13 (`P_3^* → P_3`)** (`\label{epsilon-0}`, `main.tex:619-631`): as `h_n(t) → +∞`
for `ε = 1`, locally uniformly `C^{2,1}`-convergent `(P_{3n}^*)` solutions converge to `(P_3)`. -/
theorem theorem_2_13_epsilon_0_P3 {h : ℕ → ℝ → ℝ} {σ : ℝ} {L v w_m : ℝ → ℝ}
    {Ψ_seq : ℕ → ℝ → ℝ → ℝ} {X₀_seq X₁_seq : ℕ → ℝ → ℝ} {Ψ Ψx Ψt Ψxx : ℝ → ℝ → ℝ}
    {X₀ X₁ : ℝ → ℝ} {U : Set (ℝ × ℝ)} (_hσ : σ ≠ 0) (_hh_cont : ∀ n, ContinuousOn (h n) (Ioi 0))
    (hh_pos : ∀ n t, 0 < t → 0 < h n t)
    (hh_tend : ∀ t, 0 < t → Tendsto (fun n ↦ h n t) atTop atTop)
    (_hAdm : IsAdmissibleStefanCoeffs L v w_m) (hwm0 : 0 < w_m 0)
    (hP3_seq : ∀ n, IsProblemP3StarSolution 1 σ (h n) L v w_m (Ψ_seq n) (X₀_seq n) (X₁_seq n))
    (hX_lt : ∀ t, 0 < t →
      X₀ t < X₁ t) (hX₀_tend : TendstoLocallyUniformlyOn X₀_seq X₀ atTop (Ioi 0))
    (hX₁_tend : TendstoLocallyUniformlyOn X₁_seq X₁ atTop (Ioi 0)) (hU_open : IsOpen U)
    (hU_sub : ∀ x t, 0 < t → X₀ t ≤ x → x ≤ X₁ t → (x, t) ∈ U)
    (hΨ_ne : ∀ x t, 0 < t → X₀ t ≤ x → x ≤ X₁ t → Ψ x t ≠ 0)
    (hΨ_cU : ∀ n, ContinuousOn (Function.uncurry (Ψ_seq n)) U)
    (hΨx_cU : ∀ n, ContinuousOn (Function.uncurry (partialSpace (Ψ_seq n))) U)
    (hΨ_dU : ∀ n, ∀ q ∈ U, DifferentiableAt ℝ (fun ξ ↦ Ψ_seq n ξ q.2) q.1)
    (hΨ_tend : TendstoLocallyUniformlyOn (fun n q ↦ Ψ_seq n q.1 q.2) (Function.uncurry Ψ) atTop U)
    (hΨx_tend : TendstoLocallyUniformlyOn (fun n q ↦ partialSpace (Ψ_seq n) q.1 q.2)
      (Function.uncurry Ψx) atTop U)
    (hΨt_tend : TendstoLocallyUniformlyOn (fun n q ↦ partialTime (Ψ_seq n) q.1 q.2)
      (Function.uncurry Ψt) atTop (reciprocalDomain X₀ X₁))
    (hΨxx_tend : TendstoLocallyUniformlyOn (fun n q ↦ partialSpace2 (Ψ_seq n) q.1 q.2)
      (Function.uncurry Ψxx) atTop (reciprocalDomain X₀ X₁))
    (hb1 : ∀ t, 0 < t → ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 t) volume ∧
      ∀ n, ∀ τ ∈ Ioc 0 t, |(σ * X₁_seq n τ / Ψ_seq n (X₁_seq n τ) τ) * (w_m τ / (2 * L τ) - 1) -
        partialSpace (Ψ_seq n) (X₁_seq n τ) τ / (Ψ_seq n (X₁_seq n τ) τ) ^ 3| ≤ bound τ)
    (hb_d : ∀ t, 0 < t → ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 t) volume ∧ ∀ n, ∀ τ ∈ Ioc 0 t,
      |(σ ^ 2 / 4) * (X₀_seq n τ) ^ 2 - (σ / 2) * (1 / Ψ_seq n (X₀_seq n τ) τ)| ≤ bound τ)
    (hb0 : ∀ t, 0 < t → ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 t) volume ∧
      ∀ n, ∀ τ ∈ Ioc 0 t, |-partialSpace (Ψ_seq n) (X₀_seq n τ) τ /
        (Ψ_seq n (X₀_seq n τ) τ) ^ 3 - σ * X₀_seq n τ / Ψ_seq n (X₀_seq n τ) τ| ≤ bound τ) :
    IsProblemP3Solution σ L v w_m Ψ X₀ X₁ ∧
      ((∀ Ψ' X₀' X₁', IsProblemP3Solution σ L v w_m Ψ' X₀' X₁' →
      (∀ x t, 0 < t → X₀' t ≤ x → x ≤ X₁' t → Ψ' x t = Ψ x t) ∧
      (∀ t, 0 < t → X₀' t = X₀ t ∧ X₁' t = X₁ t)) → ∀ Ψ_u X₀_u X₁_u,
      IsProblemP3Solution σ L v w_m Ψ_u X₀_u X₁_u → (∀ x t, 0 < t → X₀_u t ≤ x → x ≤ X₁_u t →
      Tendsto (fun n ↦ Ψ_seq n x t) atTop (𝓝 (Ψ_u x t))) ∧ (∀ t, 0 < t →
      Tendsto (fun n ↦ X₀_seq n t) atTop (𝓝 (X₀_u t)) ∧
      Tendsto (fun n ↦ X₁_seq n t) atTop (𝓝 (X₁_u t)))) ∧ ((∃! sol : (ℝ → ℝ → ℝ) × (ℝ → ℝ) ×
      (ℝ → ℝ), IsProblemP3Solution σ L v w_m sol.1 sol.2.1 sol.2.2) → ∀ Ψ_u X₀_u X₁_u,
      IsProblemP3Solution σ L v w_m Ψ_u X₀_u X₁_u → Ψ_u = Ψ ∧ X₀_u = X₀ ∧ X₁_u = X₁ ∧
      (∀ q ∈ U, Tendsto (fun n ↦ Ψ_seq n q.1 q.2) atTop (𝓝 (Ψ_u q.1 q.2))) ∧
      (∀ t, 0 < t → Tendsto (fun n ↦ X₀_seq n t) atTop (𝓝 (X₀_u t)) ∧
      Tendsto (fun n ↦ X₁_seq n t) atTop (𝓝 (X₁_u t)))) := by
  have hP3n (n : ℕ) :=
    isProblemP3StarSolutionWithInit_iff.mp (isProblemP3StarSolution_iff.mp (hP3_seq n))
  obtain ⟨hΨ_reg, hbdry, hpde, hΨ_ev0, hΨ_ev1, hΨx_ev0, hΨx_ev1⟩ :=
    limit_reciprocal_reg_data (m := 0) (fun _ _ ↦ σ)
      (fun n ↦ continuousOn_primitive_Ioi fun t ht ↦ (hP3n n).2.2.2.2.2.2.2.2 t ht)
      (fun n ↦ continuousOn_primitive_Ioi fun t ht ↦ (hP3n n).2.2.2.2.2.1 t ht)
      (fun n ↦ (hP3n n).2.2.1) hX_lt hX₀_tend hX₁_tend hU_open hU_sub hΨ_ne hΨ_cU hΨx_cU hΨ_dU
      hΨ_tend hΨx_tend hΨt_tend hΨxx_tend fun n p hp ↦ by
        have hM := mem_reciprocalDomain_iff.mp hp
        simpa using (hP3n n).2.2.2.2.1 p.1 p.2 hM.1 hM.2.1 hM.2.2
  have hP3 : IsProblemP3Solution σ L v w_m Ψ X₀ X₁ := isProblemP3Solution_iff.mpr <|
    isProblemP3Core_iff.mpr ⟨hX_lt, hΨ_ne, hΨ_reg, hbdry,
      fun x t ht h0 h1 ↦ by simpa using hpde x t ht h0 h1,
      fun t ht ↦ tendsto_bdry_eq_of_dominated_Ioc ht (fun n ↦ (hP3n n).2.2.2.2.2.1 t ht)
        (fun τ hτ ↦ have hne := hΨ_ne _ τ hτ.1 (hX_lt τ hτ.1).le le_rfl
          (((tendsto_const_nhds.mul (hX₁_tend.tendsto_at hτ.1)).div (hΨ_ev1 τ hτ.1) hne).mul
          tendsto_const_nhds).sub ((hΨx_ev1 τ hτ.1).div ((hΨ_ev1 τ hτ.1).pow 3)
          (pow_ne_zero 3 hne))) (hX₁_tend.tendsto_at ht) (hb1 t ht),
      fun t ht ↦ inv_eq_of_tendsto_inv (hΨ_ev1 t ht)
        (tendsto_const_nhds.add (((tendsto_const_nhds.mul
        ((hX₁_tend.tendsto_at ht).pow 2)).div_const 2).mul tendsto_const_nhds))
        (fun n ↦ (hP3n n).2.1 (X₁_seq n t) t ht ((hP3n n).1 t ht).le le_rfl)
        (fun n ↦ (hP3n n).2.2.2.2.2.2.1 t ht),
      fun t ht ↦ tendsto_robin_log_integral_Ioc ht hwm0.ne' (hh_pos · t ht) (hh_tend t ht)
        (tendsto_const_nhds.mul (hX₀_tend.tendsto_at ht)) (fun n ↦ (hP3n n).2.2.2.2.2.2.2.1 t ht)
        (fun τ hτ ↦ (tendsto_const_nhds.mul ((hX₀_tend.tendsto_at hτ.1).pow 2)).sub
          (tendsto_const_nhds.mul (tendsto_const_nhds.div (hΨ_ev0 τ hτ.1)
            (hΨ_ne _ τ hτ.1 le_rfl (hX_lt τ hτ.1).le)))) (hb_d t ht),
      fun t ht ↦ tendsto_bdry_eq_of_dominated_Ioc ht (fun n ↦ (hP3n n).2.2.2.2.2.2.2.2 t ht)
        (fun τ hτ ↦ have hne := hΨ_ne _ τ hτ.1 le_rfl (hX_lt τ hτ.1).le
          ((hΨx_ev0 τ hτ.1).neg.div ((hΨ_ev0 τ hτ.1).pow 3) (pow_ne_zero 3 hne)).sub
          ((tendsto_const_nhds.mul (hX₀_tend.tendsto_at hτ.1)).div (hΨ_ev0 τ hτ.1) hne))
        (hX₀_tend.tendsto_at ht) (hb0 t ht)⟩
  exact ⟨hP3, p34_uniqueness_links hP3 hU_sub hX₀_tend hX₁_tend hΨ_tend⟩

/-- **Theorem 2.13 (`P_4^* → P_4`)** (`\label{epsilon-0}`, `main.tex:619-631`): as `h_n(t) → +∞`
for `ε = 1`, locally uniformly `C^{2,1}`-convergent `(P_{4n}^*)` solutions converge to `(P_4)`. -/
theorem theorem_2_13_epsilon_0_P4 {h : ℕ → ℝ → ℝ} {σ m : ℝ} {L v w_m : ℝ → ℝ}
    {θ_seq : ℕ → ℝ → ℝ → ℝ} {Y₀_seq Y₁_seq : ℕ → ℝ → ℝ} {θ θy θt θyy : ℝ → ℝ → ℝ}
    {Y₀ Y₁ : ℝ → ℝ} {U : Set (ℝ × ℝ)} (_hσ : σ ≠ 0) (hm : m ≠ 0)
    (_hh_cont : ∀ n, ContinuousOn (h n) (Ioi 0)) (hh_pos : ∀ n t, 0 < t → 0 < h n t)
    (hh_tend : ∀ t, 0 < t → Tendsto (fun n ↦ h n t) atTop atTop)
    (_hAdm : IsAdmissibleStefanCoeffs L v w_m) (hwm0 : 0 < w_m 0)
    (hP4_seq : ∀ n, IsProblemP4StarSolution 1 σ m (h n) L v w_m (θ_seq n) (Y₀_seq n) (Y₁_seq n))
    (hY_lt : ∀ t, 0 < t →
      Y₀ t < Y₁ t) (hY₀_tend : TendstoLocallyUniformlyOn Y₀_seq Y₀ atTop (Ioi 0))
    (hY₁_tend : TendstoLocallyUniformlyOn Y₁_seq Y₁ atTop (Ioi 0)) (hU_open : IsOpen U)
    (hU_sub : ∀ y t, 0 < t → Y₀ t ≤ y → y ≤ Y₁ t → (y, t) ∈ U)
    (hθ_ne : ∀ y t, 0 < t → Y₀ t ≤ y → y ≤ Y₁ t → θ y t ≠ 0)
    (hθ_cU : ∀ n, ContinuousOn (Function.uncurry (θ_seq n)) U)
    (hθy_cU : ∀ n, ContinuousOn (Function.uncurry (partialSpace (θ_seq n))) U)
    (hθ_dU : ∀ n, ∀ q ∈ U, DifferentiableAt ℝ (fun η ↦ θ_seq n η q.2) q.1)
    (hθ_tend : TendstoLocallyUniformlyOn (fun n q ↦ θ_seq n q.1 q.2) (Function.uncurry θ) atTop U)
    (hθy_tend : TendstoLocallyUniformlyOn (fun n q ↦ partialSpace (θ_seq n) q.1 q.2)
      (Function.uncurry θy) atTop U)
    (hθt_tend : TendstoLocallyUniformlyOn (fun n q ↦ partialTime (θ_seq n) q.1 q.2)
      (Function.uncurry θt) atTop (reciprocalDomain Y₀ Y₁))
    (hθyy_tend : TendstoLocallyUniformlyOn (fun n q ↦ partialSpace2 (θ_seq n) q.1 q.2)
      (Function.uncurry θyy) atTop (reciprocalDomain Y₀ Y₁))
    (hb1 : ∀ t, 0 < t → ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 t) volume ∧
      ∀ n, ∀ τ ∈ Ioc 0 t, |Real.exp (m * Y₁_seq n τ) * ((σ * (Real.exp (m * Y₁_seq n τ) - 1) /
        (m * θ_seq n (Y₁_seq n τ) τ)) * (w_m τ / (2 * L τ) - 1) - (partialSpace (θ_seq n)
        (Y₁_seq n τ) τ - m * θ_seq n (Y₁_seq n τ) τ) / (θ_seq n (Y₁_seq n τ) τ) ^ 3)| ≤ bound τ)
    (hb_d : ∀ t, 0 < t → ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 t) volume ∧ ∀ n, ∀ τ ∈ Ioc 0 t,
      |σ ^ 2 * (Real.exp (m * Y₀_seq n τ) - 1) ^ 2 / (4 * m ^ 2) -
        σ * Real.exp (m * Y₀_seq n τ) / (2 * θ_seq n (Y₀_seq n τ) τ)| ≤ bound τ)
    (hb0 : ∀ t, 0 < t → ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 t) volume ∧
      ∀ n, ∀ τ ∈ Ioc 0 t, |Real.exp (m * Y₀_seq n τ) * (σ * (Real.exp (m * Y₀_seq n τ) - 1) /
        (m * θ_seq n (Y₀_seq n τ) τ) + (partialSpace (θ_seq n) (Y₀_seq n τ) τ -
        m * θ_seq n (Y₀_seq n τ) τ) / (θ_seq n (Y₀_seq n τ) τ) ^ 3)| ≤ bound τ) :
    IsProblemP4Solution σ m L v w_m θ Y₀ Y₁ ∧
      ((∀ θ' Y₀' Y₁', IsProblemP4Solution σ m L v w_m θ' Y₀' Y₁' →
      (∀ y t, 0 < t → Y₀' t ≤ y → y ≤ Y₁' t → θ' y t = θ y t) ∧
      (∀ t, 0 < t → Y₀' t = Y₀ t ∧ Y₁' t = Y₁ t)) → ∀ θ_u Y₀_u Y₁_u,
      IsProblemP4Solution σ m L v w_m θ_u Y₀_u Y₁_u → (∀ y t, 0 < t → Y₀_u t ≤ y → y ≤ Y₁_u t →
      Tendsto (fun n ↦ θ_seq n y t) atTop (𝓝 (θ_u y t))) ∧ (∀ t, 0 < t →
      Tendsto (fun n ↦ Y₀_seq n t) atTop (𝓝 (Y₀_u t)) ∧
      Tendsto (fun n ↦ Y₁_seq n t) atTop (𝓝 (Y₁_u t)))) ∧ ((∃! sol : (ℝ → ℝ → ℝ) × (ℝ → ℝ) ×
      (ℝ → ℝ), IsProblemP4Solution σ m L v w_m sol.1 sol.2.1 sol.2.2) → ∀ θ_u Y₀_u Y₁_u,
      IsProblemP4Solution σ m L v w_m θ_u Y₀_u Y₁_u → θ_u = θ ∧ Y₀_u = Y₀ ∧ Y₁_u = Y₁ ∧
      (∀ q ∈ U, Tendsto (fun n ↦ θ_seq n q.1 q.2) atTop (𝓝 (θ_u q.1 q.2))) ∧
      (∀ t, 0 < t → Tendsto (fun n ↦ Y₀_seq n t) atTop (𝓝 (Y₀_u t)) ∧
      Tendsto (fun n ↦ Y₁_seq n t) atTop (𝓝 (Y₁_u t)))) := by
  have hP4n (n : ℕ) := isProblemP4StarCore_iff.mp (isProblemP4StarSolution_iff.mp (hP4_seq n))
  obtain ⟨hθ_reg, hbdry, hpde, hθ_ev0, hθ_ev1, hθy_ev0, hθy_ev1⟩ :=
    limit_reciprocal_reg_data (m := m) (fun y _ ↦ σ * Real.exp (m * y))
      (fun n ↦ continuousOn_log_primitive_Ioi (a := -m) (b := m) fun t ht ↦
        ⟨((hP4n n).2.2.2.2.2.2.2.2 t ht).1, by simpa [expSourceIntegralI0_apply, zero_add,
          neg_mul, mul_neg] using ((hP4n n).2.2.2.2.2.2.2.2 t ht).2⟩)
      (fun n ↦ continuousOn_log_primitive_Ioi (a := m) (b := m) fun t ht ↦
        ⟨((hP4n n).2.2.2.2.2.1 t ht).1, by simpa [expSourceIntegralI1_apply, zero_add] using
          ((hP4n n).2.2.2.2.2.1 t ht).2⟩)
      (fun n ↦ (hP4n n).2.2.1) hY_lt hY₀_tend hY₁_tend hU_open hU_sub hθ_ne hθ_cU hθy_cU hθ_dU
      hθ_tend hθy_tend hθt_tend hθyy_tend fun n p hp ↦ by
        have hM := mem_reciprocalDomain_iff.mp hp
        have h13 := (hP4n n).2.2.2.2.1 p.1 p.2 hM.1 hM.2.1 hM.2.2
        rw [partialSpace2_neg_inv_rn] at h13; linarith
  have hP4 : IsProblemP4Solution σ m L v w_m θ Y₀ Y₁ := isProblemP4Solution_iff.mpr <|
    isProblemP4Core_iff.mpr ⟨hY_lt, hθ_ne, hθ_reg, hbdry,
      fun y t ht h0 h1 ↦ by simpa [← partialSpace2_neg_inv_rn] using hpde y t ht h0 h1,
      fun t ht ↦ by
        simp only [expSourceIntegralI1_apply]
        simpa only [one_mul] using tendsto_exp_log_eq_of_dominated_Ioc (sgn := 1) ht hm
          (fun n ↦ ⟨((hP4n n).2.2.2.2.2.1 t ht).1, by
            simpa [expSourceIntegralI1_apply] using ((hP4n n).2.2.2.2.2.1 t ht).2⟩)
          (fun τ hτ ↦ have he := tendsto_exp_mul (m := m) hY₁_tend hτ.1
            have hne := hθ_ne _ τ hτ.1 (hY_lt τ hτ.1).le le_rfl
            he.mul (((((tendsto_const_nhds.mul (he.sub tendsto_const_nhds)).div
              (tendsto_const_nhds.mul (hθ_ev1 τ hτ.1)) (mul_ne_zero hm hne)).mul
              tendsto_const_nhds)).sub (((hθy_ev1 τ hτ.1).sub
              (tendsto_const_nhds.mul (hθ_ev1 τ hτ.1))).div ((hθ_ev1 τ hτ.1).pow 3)
              (pow_ne_zero 3 hne)))) (hY₁_tend.tendsto_at ht) (hb1 t ht),
      fun t ht ↦ have he1 := tendsto_exp_mul (m := m) hY₁_tend ht
        (div_eq_iff (Real.exp_ne_zero _)).mp (inv_eq_of_tendsto_inv ((hθ_ev1 t ht).div he1
          (Real.exp_ne_zero _)) (tendsto_const_nhds.add (((tendsto_const_nhds.mul
          ((he1.sub tendsto_const_nhds).pow 2)).div_const (2 * m ^ 2)).mul tendsto_const_nhds))
          (fun n ↦ div_ne_zero ((hP4n n).2.1 (Y₁_seq n t) t ht ((hP4n n).1 t ht).le le_rfl)
            (Real.exp_ne_zero _)) fun n ↦ (div_eq_iff (Real.exp_ne_zero _)).mpr
            (((hP4n n).2.2.2.2.2.2.1 t ht).trans (mul_comm _ _))) |>.trans (mul_comm _ _),
      fun t ht ↦ tendsto_robin_log_integral_Ioc ht hwm0.ne' (hh_pos · t ht) (hh_tend t ht)
        ((tendsto_const_nhds.mul ((tendsto_exp_mul (m := m) hY₀_tend ht).sub
          tendsto_const_nhds)).div_const (2 * m)) (fun n ↦ (hP4n n).2.2.2.2.2.2.2.1 t ht)
        (fun τ hτ ↦ have he := tendsto_exp_mul (m := m) hY₀_tend hτ.1
          ((tendsto_const_nhds.mul ((he.sub tendsto_const_nhds).pow 2)).div_const _).sub
          ((tendsto_const_nhds.mul he).div (tendsto_const_nhds.mul (hθ_ev0 τ hτ.1))
            (mul_ne_zero two_ne_zero (hθ_ne _ τ hτ.1 le_rfl (hY_lt τ hτ.1).le)))) (hb_d t ht),
      fun t ht ↦ by
        simp only [expSourceIntegralI0_apply]
        simpa only [neg_one_mul] using tendsto_exp_log_eq_of_dominated_Ioc (sgn := -1) ht hm
          (fun n ↦ ⟨((hP4n n).2.2.2.2.2.2.2.2 t ht).1, by
            simpa [expSourceIntegralI0_apply] using ((hP4n n).2.2.2.2.2.2.2.2 t ht).2⟩)
          (fun τ hτ ↦ have he := tendsto_exp_mul (m := m) hY₀_tend hτ.1
            have hne := hθ_ne _ τ hτ.1 le_rfl (hY_lt τ hτ.1).le
            he.mul (((tendsto_const_nhds.mul (he.sub tendsto_const_nhds)).div
              (tendsto_const_nhds.mul (hθ_ev0 τ hτ.1)) (mul_ne_zero hm hne)).add
              (((hθy_ev0 τ hτ.1).sub (tendsto_const_nhds.mul (hθ_ev0 τ hτ.1))).div
              ((hθ_ev0 τ hτ.1).pow 3) (pow_ne_zero 3 hne)))) (hY₀_tend.tendsto_at ht) (hb0 t ht)⟩
  exact ⟨hP4, p34_uniqueness_links hP4 hU_sub hY₀_tend hY₁_tend hθ_tend⟩

private def nvW (z t : ℝ) : ℝ := 10 + Real.exp (-t) * Real.cos z
private def nvS (t : ℝ) : ℝ := (1 - Real.exp (-t)) / 2
private def nvH (n : ℕ) (_t : ℝ) : ℝ := (n : ℝ) + 1
private def nvV (t : ℝ) : ℝ := 10 + Real.exp (-t)
private def nvWm (t : ℝ) : ℝ := nvW (nvS t) t
private def nvL (t : ℝ) : ℝ := 2 * Real.sin (nvS t)

private theorem nvS_props (t : ℝ) :
    (0 < t → 0 < nvS t) ∧ nvS t < 1 / 2 ∧ HasDerivAt nvS ((1 / 2 : ℝ) * Real.exp (-t)) t :=
  ⟨fun ht ↦ by dsimp [nvS]; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)],
   by dsimp [nvS]; linarith [Real.exp_pos (-t)],
   (((hasDerivAt_const t 1).sub ((Real.hasDerivAt_exp (-t)).comp t
     (hasDerivAt_neg t))).div_const 2).congr_deriv (by ring)⟩

private theorem nvW_c4 : ContDiff ℝ 4 (Function.uncurry nvW) := by
  change ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ 10 + Real.exp (-p.2) * Real.cos p.1)
  exact contDiff_const.add
    ((Real.contDiff_exp.comp contDiff_snd.neg).mul (Real.contDiff_cos.comp contDiff_fst))

private theorem nvW_derivs (z t : ℝ) :
    HasDerivAt (fun ξ ↦ nvW ξ t) (-Real.exp (-t) * Real.sin z) z ∧
    HasDerivAt (fun ξ ↦ partialSpace nvW ξ t) (-Real.exp (-t) * Real.cos z) z ∧
    HasDerivAt (fun τ ↦ nvW z τ) (-Real.exp (-t) * Real.cos z) t ∧
    HasDerivAt (fun τ ↦ partialSpace nvW z τ) (Real.exp (-t) * Real.sin z) t := by
  have hdx (ξ τ : ℝ) : HasDerivAt (fun η ↦ nvW η τ) (-Real.exp (-τ) * Real.sin ξ) ξ :=
    ((hasDerivAt_const ξ 10).add ((Real.hasDerivAt_cos ξ).const_mul (Real.exp (-τ)))).congr_deriv
      (by ring)
  have hps (ξ τ : ℝ) : partialSpace nvW ξ τ = -Real.exp (-τ) * Real.sin ξ :=
    partialSpace_apply .. ▸ (hdx ξ τ).deriv
  have h1 : HasDerivAt (fun u ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-1 : ℝ)).exp
  refine ⟨hdx z t, ?_, ?_, ?_⟩
  · rw [show (fun ξ ↦ partialSpace nvW ξ t) = _ from funext fun ξ ↦ hps ξ t]
    exact ((Real.hasDerivAt_sin z).const_mul (-Real.exp (-t))).congr_deriv (by ring)
  · dsimp [nvW]
    exact ((hasDerivAt_const t 10).add (h1.mul_const (Real.cos z))).congr_deriv (by ring)
  · rw [show (fun τ ↦ partialSpace nvW z τ) = _ from funext fun τ ↦ hps z τ]
    exact (h1.neg.mul_const (Real.sin z)).congr_deriv (by ring)

private theorem nvWz_eq (z t : ℝ) : partialSpace nvW z t = -Real.exp (-t) * Real.sin z :=
  partialSpace_apply .. ▸ (nvW_derivs z t).1.deriv

private theorem nvWzz_eq (z t : ℝ) : partialSpace2 nvW z t = -Real.exp (-t) * Real.cos z := by
  rw [← partialSpace_partialSpace, partialSpace_apply, (nvW_derivs z t).2.1.deriv]

private theorem nvWt_eq (z t : ℝ) : partialTime nvW z t = -Real.exp (-t) * Real.cos z :=
  partialTime_apply .. ▸ (nvW_derivs z t).2.2.1.deriv

private theorem nvW_pos_band {z t : ℝ} (ht : -(1 / 2 : ℝ) < t) : 8 ≤ nvW z t := by
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h := Real.exp_bound' (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (n := 1) one_pos
    norm_num at h; exact h
  have he1 := (Real.exp_le_exp.mpr (by linarith : -t ≤ 1 / 2)).trans hexp
  have := abs_le.mp (Real.abs_cos_le_one z)
  dsimp [nvW]; nlinarith [Real.exp_pos (-t)]

private theorem nv_cd_x {u : ℝ → ℝ → ℝ} {p : ℝ × ℝ} {n : ℕ}
    (hu : ContDiffAt ℝ (n + 1 : ℕ) (Function.uncurry u) p) :
    ContDiffAt ℝ n (Function.uncurry (partialSpace u)) p :=
  ((hu.fderiv_right (by norm_cast)).clm_apply contDiffAt_const : ContDiffAt ℝ n
    (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) q (1, 0)) p).congr_of_eventuallyEq
    ((hu.eventually (by simp)).mono fun q hq ↦ by
      rw [Function.uncurry_apply_pair, partialSpace_apply]
      exact ((hq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.1
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv)

private theorem nv_cd_xx {u : ℝ → ℝ → ℝ} {p : ℝ × ℝ} {n : ℕ}
    (hu : ContDiffAt ℝ (n + 2 : ℕ) (Function.uncurry u) p) :
    ContDiffAt ℝ n (Function.uncurry (partialSpace2 u)) p :=
  (nv_cd_x (n := n) (nv_cd_x (n := n + 1) hu)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ⟨z, t⟩ ↦ (partialSpace_partialSpace u z t).symm)

private theorem nv_hAdm_hP1 :
    IsAdmissibleStefanCoeffs nvL nvV nvWm ∧ 0 < nvWm 0 ∧
      ∀ n, IsProblemP1StarSolution 1 (nvH n) nvL nvV nvWm nvW nvS := by
  have hpi2 : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.two_le_pi]
  have hSc : Continuous nvS := by
    rw [show nvS = fun t ↦ (1 - Real.exp (-t)) / 2 from rfl]
    exact (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).div_const 2
  have hL_pos {t : ℝ} (ht : 0 < t) : 0 < nvL t := by
    have hst := (nvS_props t).1 ht; have hslt := (nvS_props t).2.1
    dsimp [nvL]; linarith [Real.sin_pos_of_pos_of_lt_pi hst (by linarith)]
  have hAdm : IsAdmissibleStefanCoeffs nvL nvV nvWm := isAdmissibleStefanCoeffs_iff.mpr
    ⟨(continuous_const.mul (Real.continuous_sin.comp hSc)).continuousOn,
      (continuous_const.add (Real.continuous_exp.comp continuous_neg)).continuousOn,
      fun _ ↦ hL_pos,
      fun t _ ↦ (nvW_c4.differentiable (by norm_num)).differentiableAt.comp t
        ((nvS_props t).2.2.differentiableAt.prodMk differentiableAt_id),
      fun t ht ↦ ⟨by dsimp [nvWm]; linarith [nvW_pos_band (z := nvS t) (t := t) (by linarith)], by
        have hst := (nvS_props t).1 ht; have hslt := (nvS_props t).2.1
        have hcos := Real.strictAntiOn_cos (⟨le_rfl, by linarith⟩ : (0 : ℝ) ∈ Icc 0 Real.pi)
          (⟨hst.le, by linarith⟩ : nvS t ∈ Icc 0 Real.pi) hst
        rw [Real.cos_zero] at hcos
        dsimp [nvWm, nvW, nvV]
        nlinarith [Real.exp_pos (-t)]⟩,
      by dsimp [nvV, nvWm, nvW, nvS]; norm_num⟩
  have he1p : Continuous fun p : ℝ × ℝ ↦ Real.exp (-p.2) :=
    Real.continuous_exp.comp continuous_snd.neg
  have h_par_c : Continuous fun p : ℝ × ℝ ↦ -Real.exp (-p.2) * Real.cos p.1 :=
    he1p.neg.mul (Real.continuous_cos.comp continuous_fst)
  have hw_reg : IsClassicalHeatRegOn nvW (movingDomain nvS) := isClassicalHeatRegOn_iff.mpr
    ⟨nvW_c4.continuous.continuousOn,
      by
        rw [show Function.uncurry (partialSpace nvW) = fun p : ℝ × ℝ ↦ -Real.exp (-p.2) *
            Real.sin p.1 from funext fun ⟨z, t⟩ ↦ nvWz_eq z t]
        exact (he1p.neg.mul (Real.continuous_sin.comp continuous_fst)).continuousOn,
      by
        rw [show Function.uncurry (partialTime nvW) = fun p : ℝ × ℝ ↦ -Real.exp (-p.2) *
            Real.cos p.1 from funext fun ⟨z, t⟩ ↦ nvWt_eq z t]
        exact h_par_c.continuousOn,
      by
        rw [show Function.uncurry (partialSpace2 nvW) = fun p : ℝ × ℝ ↦ -Real.exp (-p.2) *
            Real.cos p.1 from funext fun ⟨z, t⟩ ↦ nvWzz_eq z t]
        exact h_par_c.continuousOn,
      fun p _ ↦ ⟨(nvW_derivs p.1 p.2).1.differentiableAt,
        (nvW_derivs p.1 p.2).2.2.1.differentiableAt,
        (nvW_derivs p.1 p.2).2.1.differentiableAt⟩⟩
  refine ⟨hAdm, by dsimp [nvWm, nvW, nvS]; norm_num, fun n ↦ isProblemP1StarSolution_iff.mpr
    ⟨fun t ↦ (nvS_props t).1, fun t _ ↦ (nvS_props t).2.2.differentiableAt, hw_reg,
      fun z t _ _ _ ↦ by rw [nvWzz_eq, nvWt_eq],
      fun t _ ↦ ⟨(nvW_derivs (nvS t) t).1.differentiableAt, by
        rw [nvWz_eq, (nvS_props t).2.2.deriv]; dsimp [nvL]; ring⟩,
      fun _ _ ↦ rfl,
      fun t _ ↦ ⟨(nvW_derivs 0 t).1.differentiableAt, by
        rw [nvWz_eq]; dsimp [nvV, nvW]; simp⟩,
      by dsimp [nvS]; norm_num⟩⟩

private theorem nv_hxz_pos {z t : ℝ} (ht0 : 0 ≤ t) (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    0 < partialSpace (coleHopfTransform 2 nvW) z t := by
  have hpi : (1 / 2 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hwp := nvW_pos_band (z := z) (t := t) (by linarith)
  have hcos1 := Real.strictAntiOn_cos.antitoneOn (⟨hz0, by linarith⟩ : z ∈ Icc 0 Real.pi)
    (⟨by norm_num, hpi⟩ : (1 / 2 : ℝ) ∈ Icc 0 Real.pi) hz1
  have hcos2 : (7 / 8 : ℝ) ≤ Real.cos (1 / 2 : ℝ) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := (1 / 2 : ℝ)); norm_num at h; linarith
  have hnum : partialSpace2 nvW z t * nvW z t - (partialSpace nvW z t) ^ 2 < 0 := by
    rw [nvWzz_eq, nvWz_eq]; dsimp [nvW]
    have hid : Real.cos z ^ 2 + Real.sin z ^ 2 = 1 := Real.cos_sq_add_sin_sq z
    have heq : (-Real.exp (-t) * Real.cos z) * (10 + Real.exp (-t) * Real.cos z) -
        (-Real.exp (-t) * Real.sin z) ^ 2 =
        -Real.exp (-t) * (10 * Real.cos z + Real.exp (-t) * (Real.cos z ^ 2 + Real.sin z ^ 2)) :=
      by ring
    rw [heq, hid, mul_one]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos (-t)))
      (by linarith [Real.exp_pos (-t)])
  rw [partialSpace_coleHopfTransform (nvW_derivs z t).1.differentiableAt
    (nvW_derivs z t).2.1.differentiableAt (by linarith)]
  exact mul_pos_of_neg_of_neg (by norm_num)
    (div_neg_of_neg_of_pos hnum (sq_pos_of_pos (by linarith)))

private theorem nv_tlu_const {α β : Type*} [TopologicalSpace α] [PseudoMetricSpace β]
    (f : α → β) (s : Set α) :
    TendstoLocallyUniformlyOn (fun (_ : ℕ) ↦ f) f atTop s :=
  Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε _ _ ↦
    ⟨s, self_mem_nhdsWithin, Filter.Eventually.of_forall fun _ _ _ ↦ by simpa using hε⟩

private theorem nv_tlu_const2 (f : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    TendstoLocallyUniformlyOn (fun (_ : ℕ) (q : ℝ × ℝ) ↦ f q.1 q.2) (Function.uncurry f) atTop U :=
  nv_tlu_const (Function.uncurry f) U

private theorem nv_hbd_all {ξ τ : ℝ} (hτ : 0 < τ) :
    ‖coleHopfTransform 2 nvW ξ τ‖ ≤ 100 ∧
      ‖partialSpace (coleHopfTransform 2 nvW) ξ τ‖ ≤ 100 ∧
      ‖partialTime (coleHopfTransform 2 nvW) ξ τ‖ ≤ 100 := by
  have hwp := nvW_pos_band (z := ξ) (t := τ) (by linarith)
  have he1 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hb {u : ℝ} (hu : |u| ≤ 1) : |Real.exp (-τ) * u| ≤ 1 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa only [one_mul] using mul_le_mul he1 hu (abs_nonneg _) zero_le_one
  have hdiv (a : ℝ) (ha : |a| ≤ 1) : |a / nvW ξ τ| ≤ 1 / 8 := by
    rw [abs_div, abs_of_pos (show 0 < nvW ξ τ by linarith),
      div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [le_trans (abs_nonneg a) ha, hwp]
  have h1 := hdiv (partialSpace nvW ξ τ)
    (by rw [nvWz_eq, neg_mul, abs_neg]; exact hb (Real.abs_sin_le_one ξ))
  have h2 := hdiv (partialSpace2 nvW ξ τ)
    (by rw [nvWzz_eq, neg_mul, abs_neg]; exact hb (Real.abs_cos_le_one ξ))
  have h3 := hdiv (partialTime nvW ξ τ)
    (by rw [nvWt_eq, neg_mul, abs_neg]; exact hb (Real.abs_cos_le_one ξ))
  have h4 := hdiv (partialTime (partialSpace nvW) ξ τ) (by
    rw [partialTime_apply, (nvW_derivs ξ τ).2.2.2.deriv]; exact hb (Real.abs_sin_le_one ξ))
  have hsq {a b : ℝ} (ha : |a / nvW ξ τ| ≤ 1 / 8) (hb' : |b / nvW ξ τ| ≤ 1 / 8) :
      |a * b / (nvW ξ τ) ^ 2| ≤ 1 / 64 := by
    rw [show a * b / (nvW ξ τ) ^ 2 = (a / nvW ξ τ) * (b / nvW ξ τ) by ring, abs_mul]
    exact (mul_le_mul ha hb' (abs_nonneg _) (le_trans (abs_nonneg _) ha)).trans (by norm_num)
  refine ⟨by
      rw [Real.norm_eq_abs, coleHopfTransform_apply, abs_mul, abs_neg, abs_div,
        abs_of_pos two_pos, div_self two_ne_zero, one_mul]
      linarith,
    by
      rw [Real.norm_eq_abs, coleHopfTransform_partialSpace 2 nvW ξ τ (by linarith)
          (nvW_derivs ξ τ).1.differentiableAt (nvW_derivs ξ τ).2.1.differentiableAt,
        abs_mul, abs_neg, abs_div, abs_of_pos two_pos, div_self two_ne_zero, one_mul]
      have := abs_sub (partialSpace2 nvW ξ τ / nvW ξ τ)
        ((partialSpace nvW ξ τ) ^ 2 / (nvW ξ τ) ^ 2)
      have := hsq h1 h1; rw [← sq] at this; linarith,
    by
      rw [Real.norm_eq_abs, coleHopfTransform_partialTime 2 nvW ξ τ (by linarith)
          (nvW_derivs ξ τ).2.2.1.differentiableAt (nvW_derivs ξ τ).2.2.2.differentiableAt,
        abs_mul, abs_neg, abs_div, abs_of_pos two_pos, div_self two_ne_zero, one_mul]
      have := abs_sub (partialTime (partialSpace nvW) ξ τ / nvW ξ τ)
        (partialSpace nvW ξ τ * partialTime nvW ξ τ / (nvW ξ τ) ^ 2)
      have := hsq h1 h3; linarith⟩

/-- Unconditional non-vacuity witness for Theorem 2.13 (`theorem_2_13_epsilon_0_P1` through
`theorem_2_13_epsilon_0_P4`), instantiating all four convergence theorems on the explicit
globally smooth solution `w(z, t) = 10 + exp(-t) cos z`, `s(t) = (1 - exp(-t)) / 2`,
`h_n(t) = n + 1`, `σ = 2`, `m = 1`. -/
theorem theorem_2_13_epsilon_0_nonvacuous :
    ∃ (h : ℕ → ℝ → ℝ) (σ m : ℝ) (L v w_m : ℝ → ℝ)
        (w_seq : ℕ → ℝ → ℝ → ℝ) (s_seq : ℕ → ℝ → ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ)
        (x_seq : ℕ → ℝ → ℝ → ℝ) (x : ℝ → ℝ → ℝ)
        (Ψ_seq : ℕ → ℝ → ℝ → ℝ) (X₀_seq X₁_seq : ℕ → ℝ → ℝ)
        (Ψ : ℝ → ℝ → ℝ) (X₀ X₁ : ℝ → ℝ)
        (θ_seq : ℕ → ℝ → ℝ → ℝ) (Y₀_seq Y₁_seq : ℕ → ℝ → ℝ)
        (θ : ℝ → ℝ → ℝ) (Y₀ Y₁ : ℝ → ℝ),
      σ ≠ 0 ∧ m ≠ 0 ∧
      (∀ n t, 0 < t → 0 < h n t) ∧
      (∀ t, 0 < t → Tendsto (fun n ↦ h n t) atTop atTop) ∧
      IsAdmissibleStefanCoeffs L v w_m ∧
      0 < w_m 0 ∧
      (∀ n, IsProblemP1StarSolution 1 (h n) L v w_m (w_seq n) (s_seq n)) ∧
      (∀ n, IsProblemP2StarSolution 1 σ (h n) L v w_m (x_seq n) (s_seq n)) ∧
      (∀ n, IsProblemP3StarSolution 1 σ (h n) L v w_m (Ψ_seq n) (X₀_seq n) (X₁_seq n)) ∧
      (∀ n, IsProblemP4StarSolution 1 σ m (h n) L v w_m (θ_seq n) (Y₀_seq n) (Y₁_seq n)) ∧
      IsProblemP1Solution L v w_m w s ∧
      IsProblemP2Solution σ L v w_m x s ∧
      IsProblemP3Solution σ L v w_m Ψ X₀ X₁ ∧
      IsProblemP4Solution σ m L v w_m θ Y₀ Y₁ := by
  obtain ⟨hAdm, hwm0, hP1_seq⟩ := nv_hAdm_hP1
  let x := coleHopfTransform 2 nvW
  let Ψ := hodographPsiFromW 2 nvW nvS
  let X₀ := reciprocalBoundaryX0 x
  let X₁ := reciprocalBoundaryX1 x nvS
  let θ := expSourceTransformTheta 1 Ψ
  let Y₀ := parametricY0FromW 2 1 nvW
  let Y₁ := parametricY1FromW 2 1 nvW nvS
  have hh_cont : ∀ n, ContinuousOn (nvH n) (Ioi 0) := fun _ ↦ continuousOn_const
  have hh_pos : ∀ n t, 0 < t → 0 < nvH n t := fun n _ _ ↦ by dsimp [nvH]; positivity
  have hh_tend : ∀ t, 0 < t → Tendsto (fun n ↦ nvH n t) atTop atTop := fun _ _ ↦
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hs_pos : ∀ t, 0 < t → 0 < nvS t := fun t ↦ (nvS_props t).1
  have hs_diff : ∀ t, 0 < t → DifferentiableAt ℝ nvS t :=
    fun t _ ↦ (nvS_props t).2.2.differentiableAt
  have hs_cont0 : ContinuousWithinAt nvS (Ici 0) 0 :=
    (nvS_props 0).2.2.differentiableAt.continuousAt.continuousWithinAt
  have hSc : Continuous nvS := by
    rw [show nvS = fun t ↦ (1 - Real.exp (-t)) / 2 from rfl]
    exact (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).div_const 2
  have hwm_cont0 : ContinuousWithinAt nvWm (Ici 0) 0 :=
    (nvW_c4.continuous.comp (hSc.prodMk continuous_id) : Continuous nvWm).continuousAt
      |>.continuousWithinAt
  have hw_pos : ∀ p ∈ closedMovingSlice nvS, 0 < nvW p.1 p.2 := fun p hp ↦
    lt_of_lt_of_le (by norm_num) (nvW_pos_band (by linarith [(mem_closedMovingSlice_iff.mp hp).1]))
  have hxz_pos : ∀ p ∈ closedMovingSlice nvS, 0 < partialSpace x p.1 p.2 := fun p hp ↦
    have hM := mem_closedMovingSlice_iff.mp hp
    nv_hxz_pos hM.1.le hM.2.1 (hM.2.2.trans (nvS_props p.2).2.1.le)
  have hx0_eq : ∀ τ, x 0 τ = 0 := fun τ ↦ by
    dsimp [x]; rw [coleHopfTransform_apply, nvWz_eq]; simp
  have hX0_eq : ∀ τ, X₀ τ = 0 := fun τ ↦ by
    dsimp only [X₀]; rw [reciprocalBoundaryX0_apply, hx0_eq τ]
  have hY0_eq : ∀ τ, Y₀ τ = 0 := fun τ ↦ by
    dsimp only [Y₀]; rw [parametricY0FromW_apply, parametricYFromW_apply, nvWz_eq]; simp
  have hx_s_cont0 : ContinuousWithinAt (fun τ ↦ x (nvS τ) τ) (Ici 0) 0 := by
    have hfn : (fun τ ↦ x (nvS τ) τ) =
        fun τ ↦ Real.exp (-τ) * Real.sin (nvS τ) / nvWm τ := funext fun τ ↦ by
      dsimp [x, nvWm]; rw [coleHopfTransform_apply, nvWz_eq]; ring
    rw [hfn]
    have hnum_c : Continuous fun τ ↦ Real.exp (-τ) * Real.sin (nvS τ) :=
      (Real.continuous_exp.comp continuous_neg).mul (Real.continuous_sin.comp hSc)
    have hden_c : Continuous nvWm := nvW_c4.continuous.comp (hSc.prodMk continuous_id)
    exact (hnum_c.continuousAt.div hden_c.continuousAt (by
      dsimp [nvWm, nvW, nvS]; norm_num)).continuousWithinAt
  have hx_bd0 : ∃ δ C, 0 < δ ∧
      (∀ ξ τ, 0 < τ → τ < δ → ξ ∈ uIcc 0 (nvS τ) → ‖x ξ τ‖ ≤ C) ∧
      ∀ τ, 0 < τ → τ < δ → ‖partialSpace x 0 τ‖ ≤ C ∧ ‖partialTime x 0 τ‖ ≤ C ∧
        ‖partialSpace x (nvS τ) τ‖ ≤ C ∧ ‖partialTime x (nvS τ) τ‖ ≤ C ∧ ‖deriv nvS τ‖ ≤ C :=
    ⟨1, 100, one_pos, fun ξ τ hτ _ _ ↦ (nv_hbd_all hτ).1, fun τ hτ _ ↦
      ⟨(nv_hbd_all hτ).2.1, (nv_hbd_all hτ).2.2, (nv_hbd_all hτ).2.1, (nv_hbd_all hτ).2.2, by
        rw [(nvS_props τ).2.2.deriv, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hτ)]⟩⟩
  have hchain (n : ℕ) := problemP1Star_to_P2Star_P3Star_P4Star (ε := 1) (σ := 2) (m := 1)
    two_pos one_pos hAdm hwm0 hwm_cont0 (hP1_seq n) hs_cont0 hw_pos
    (fun _ _ ↦ nvW_c4.contDiffAt.of_le (by norm_num))
    (fun p _ ↦ by
      rw [show (fun ξ ↦ partialSpace3 nvW ξ p.2) = fun ξ ↦ Real.exp (-p.2) * Real.sin ξ from
        funext fun ξ ↦ by
          rw [← partialSpace_partialSpace2, partialSpace_apply,
            show (fun η ↦ partialSpace2 nvW η p.2) = fun η ↦ -Real.exp (-p.2) * Real.cos η from
              funext (nvWzz_eq · p.2)]
          exact (((Real.hasDerivAt_cos ξ).const_mul (-Real.exp (-p.2))).congr_deriv
            (by ring)).deriv]
      exact ((Real.hasDerivAt_sin p.1).const_mul (Real.exp (-p.2))).differentiableAt)
    hxz_pos (fun t _ ↦ by rw [show coleHopfTransform 2 nvW 0 t = 0 from hx0_eq t]; norm_num)
    (hx0_eq 0) (continuousWithinAt_const.congr (fun τ _ ↦ hx0_eq τ) (hx0_eq 0))
    hx_s_cont0 hx_bd0
  have hP2_seq : ∀ n, IsProblemP2StarSolution 1 2 (nvH n) nvL nvV nvWm x nvS :=
    fun n ↦ (hchain n).1
  have hP3_seq : ∀ n, IsProblemP3StarSolution 1 2 (nvH n) nvL nvV nvWm Ψ X₀ X₁ :=
    fun n ↦ (hchain n).2.1
  have hP4_seq : ∀ n, IsProblemP4StarSolution 1 2 1 (nvH n) nvL nvV nvWm θ Y₀ Y₁ :=
    fun n ↦ (hchain n).2.2
  let Ω₀ : Set (ℝ × ℝ) := {q : ℝ × ℝ | -(1 / 2 : ℝ) < q.2}
  have hx_c3 : ∀ q ∈ Ω₀, ContDiffAt ℝ 3 (Function.uncurry x) q := fun q hq ↦ by
    have hfn : Function.uncurry x =
        fun p ↦ (-1 : ℝ) • (Function.uncurry (partialSpace nvW) p / Function.uncurry nvW p) :=
      funext fun ⟨z, t⟩ ↦ by simp [x, coleHopfTransform_apply, smul_eq_mul]
    rw [hfn]
    exact ((nv_cd_x (n := 3) nvW_c4.contDiffAt).div (nvW_c4.contDiffAt.of_le (by norm_num))
      (by
        rw [Function.uncurry_apply_pair]
        linarith [nvW_pos_band (z := q.1) (t := q.2) (mem_ofPred_eq.mp hq)])).const_smul _
  let U_w : Set (ℝ × ℝ) := Ioo (-(1 / 2 : ℝ)) 1 ×ˢ Ioi (0 : ℝ)
  have hUw_open : IsOpen U_w := isOpen_Ioo.prod isOpen_Ioi
  have hUw_sub : ∀ z t, 0 < t → 0 ≤ z → z ≤ nvS t → (z, t) ∈ U_w := fun z t ht hz0 hzs ↦
    ⟨⟨by linarith, by linarith [(nvS_props t).2.1]⟩, ht⟩
  have hUw_sub_Ω₀ : U_w ⊆ Ω₀ := fun q hq ↦ mem_ofPred_eq.mpr (by linarith [mem_Ioi.mp hq.2])
  have hw_cU : ContinuousOn (Function.uncurry nvW) U_w := nvW_c4.continuous.continuousOn
  have hwz_cU : ContinuousOn (Function.uncurry (partialSpace nvW)) U_w := fun q _ ↦
    (nv_cd_x (n := 0) (nvW_c4.contDiffAt.of_le (by norm_num))).continuousAt.continuousWithinAt
  have hx_cU : ContinuousOn (Function.uncurry x) U_w :=
    fun q hq ↦ (hx_c3 q (hUw_sub_Ω₀ hq)).continuousAt.continuousWithinAt
  have hxz_cU : ContinuousOn (Function.uncurry (partialSpace x)) U_w :=
    fun q hq ↦ (nv_cd_x (n := 2) (hx_c3 q (hUw_sub_Ω₀ hq))).continuousAt.continuousWithinAt
  have hx_dU : ∀ q ∈ U_w, DifferentiableAt ℝ (fun ξ ↦ x ξ q.2) q.1 := fun q hq ↦
    ((hx_c3 q (hUw_sub_Ω₀ hq)).differentiableAt (by simp)).comp (f := fun ξ ↦ (ξ, q.2)) q.1
      (differentiableAt_id.prodMk (differentiableAt_const q.2))
  have hP1 := (theorem_2_13_epsilon_0_P1 hh_cont hh_pos hh_tend hAdm hP1_seq tendsto_const_nhds
    (nv_tlu_const _ _) (nv_tlu_const _ _) hUw_open hUw_sub
    (fun _ ↦ hw_cU) (fun _ ↦ hwz_cU)
    (fun _ q _ ↦ (nvW_derivs q.1 q.2).1.differentiableAt)
    (nv_tlu_const2 _ _) (nv_tlu_const2 _ _)
    (nv_tlu_const2 _ _) (nv_tlu_const2 _ _)).1
  have hP2 := (theorem_2_13_epsilon_0_P2 two_ne_zero hh_cont hh_pos hh_tend hAdm hP2_seq
    tendsto_const_nhds (nv_tlu_const _ _) (nv_tlu_const _ _)
    hUw_open hUw_sub (fun _ ↦ hx_cU) (fun _ ↦ hxz_cU) (fun _ ↦ hx_dU)
    (nv_tlu_const2 _ _) (nv_tlu_const2 _ _)
    (nv_tlu_const2 _ _) (nv_tlu_const2 _ _)).1
  obtain ⟨U_Ψ, hU_Ψ_open, hU_Ψ_sub, hΨ_cU, hΨx_cU, hΨ_dU, hΨ_slice⟩ :=
    hodographPsi_open_reg_of_w two_pos hs_pos hs_diff hw_pos
      (fun _ _ ↦ nvW_c4.contDiffAt.of_le (by norm_num)) hxz_pos
  have hP3n := isProblemP3StarSolutionWithInit_iff.mp (isProblemP3StarSolution_iff.mp (hP3_seq 0))
  have hX_lt : ∀ t, 0 < t → X₀ t < X₁ t := hP3n.1
  have hΨ_ne : ∀ x' t, 0 < t → X₀ t ≤ x' → x' ≤ X₁ t → Ψ x' t ≠ 0 := hP3n.2.1
  have hX₁_nonneg : ∀ τ, 0 ≤ τ → 0 ≤ X₁ τ := fun τ hτ ↦ by
    dsimp only [X₁]; rw [reciprocalBoundaryX1_apply]
    dsimp [x]; rw [coleHopfTransform_apply, nvWz_eq]
    have hs_nn : 0 ≤ nvS τ := by
      dsimp [nvS]; linarith [Real.exp_le_one_iff.mpr (by linarith : -τ ≤ 0)]
    have hs_lt : nvS τ < Real.pi := by linarith [(nvS_props τ).2.1, Real.two_le_pi]
    have hsin : 0 ≤ Real.sin (nvS τ) := Real.sin_nonneg_of_nonneg_of_le_pi hs_nn hs_lt.le
    have hwp : 0 < nvW (nvS τ) τ := by
      linarith [nvW_pos_band (z := nvS τ) (t := τ) (by linarith)]
    rw [show -(2 / 2 : ℝ) * (-Real.exp (-τ) * Real.sin (nvS τ) / nvW (nvS τ) τ) =
      Real.exp (-τ) * Real.sin (nvS τ) / nvW (nvS τ) τ by ring]
    exact div_nonneg (mul_nonneg (Real.exp_pos (-τ)).le hsin) hwp.le
  have hG1_cont : ∀ t, 0 < t → ContinuousOn (fun τ ↦
      2 * partialSpace x (nvS τ) τ * (Real.exp (-τ) / 4 - X₁ τ) + partialSpace2 x (nvS τ) τ)
      (Icc 0 t) := fun t _ τ hτ ↦ by
    have hmem : (nvS τ, τ) ∈ Ω₀ := mem_ofPred_eq.mpr (by linarith [hτ.1])
    have hc_s : ContinuousAt (fun u : ℝ ↦ (nvS u, u)) τ := hSc.continuousAt.prodMk continuousAt_id
    have hx_at : ContinuousAt (fun u ↦ X₁ u) τ := by
      rw [show X₁ = fun u ↦ x (nvS u) u from funext fun u ↦ reciprocalBoundaryX1_apply x nvS u]
      exact (hx_c3 _ hmem).continuousAt.comp_of_eq hc_s rfl
    have hxz_at : ContinuousAt (fun u ↦ partialSpace x (nvS u) u) τ :=
      (nv_cd_x (n := 2) (hx_c3 _ hmem)).continuousAt.comp_of_eq hc_s rfl
    have hxzz_at : ContinuousAt (fun u ↦ partialSpace2 x (nvS u) u) τ :=
      (nv_cd_xx (n := 1) (hx_c3 _ hmem)).continuousAt.comp_of_eq hc_s rfl
    exact (((continuousAt_const.mul hxz_at).mul
      (((Real.continuous_exp.comp continuous_neg).continuousAt.div_const 4).sub hx_at)).add
      hxzz_at).continuousWithinAt
  have hG0_cont : ∀ t, 0 < t → ContinuousOn (fun τ ↦ partialSpace x 0 τ) (Icc 0 t) :=
    fun _ _ τ hτ ↦ ((nv_cd_x (n := 2) (hx_c3 (0, τ)
      (mem_ofPred_eq.mpr (by linarith [hτ.1])))).continuousAt.comp_of_eq
      (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  have hG02_cont : ∀ t, 0 < t → ContinuousOn (fun τ ↦ partialSpace2 x 0 τ) (Icc 0 t) :=
    fun _ _ τ hτ ↦ ((nv_cd_xx (n := 1) (hx_c3 (0, τ)
      (mem_ofPred_eq.mpr (by linarith [hτ.1])))).continuousAt.comp_of_eq
      (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  have hF1_eq : ∀ τ, 0 < τ →
      (2 * X₁ τ / Ψ (X₁ τ) τ) * (nvWm τ / (2 * nvL τ) - 1) -
        partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3 =
      2 * partialSpace x (nvS τ) τ * (Real.exp (-τ) / 4 - X₁ τ) + partialSpace2 x (nvS τ) τ :=
    fun τ hτ ↦ by
      have hst := (nvS_props τ).1 hτ
      have hsin_ne : Real.sin (nvS τ) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi hst (by linarith [(nvS_props τ).2.1, Real.two_le_pi])).ne'
      have hwm_ne : nvWm τ ≠ 0 := (hAdm.wm_pos hτ).ne'
      have hxz_ne : partialSpace x (nvS τ) τ ≠ 0 :=
        (nv_hxz_pos hτ.le hst.le (nvS_props τ).2.1.le).ne'
      have hX1_eq : X₁ τ = Real.exp (-τ) * Real.sin (nvS τ) / nvWm τ := by
        dsimp only [X₁]; rw [reciprocalBoundaryX1_apply]; dsimp [x, nvWm]
        rw [coleHopfTransform_apply, nvWz_eq]; ring
      obtain ⟨hΨ1, hΨx1⟩ := hΨ_slice (nvS τ) τ hτ hst.le le_rfl
      change Ψ (x (nvS τ) τ) τ = (partialSpace x (nvS τ) τ)⁻¹ at hΨ1
      change partialSpace Ψ (x (nvS τ) τ) τ =
        -partialSpace2 x (nvS τ) τ / (partialSpace x (nvS τ) τ) ^ 3 at hΨx1
      rw [← reciprocalBoundaryX1_apply x nvS τ] at hΨ1 hΨx1
      change Ψ (X₁ τ) τ = _ at hΨ1; change partialSpace Ψ (X₁ τ) τ = _ at hΨx1
      rw [hΨ1, hΨx1, hX1_eq]; dsimp [nvL]
      field_simp [hsin_ne, hwm_ne, hxz_ne]; ring
  have hΨ0_eq (τ : ℝ) (hτ : 0 < τ) : Ψ 0 τ = (partialSpace x 0 τ)⁻¹ ∧
      partialSpace Ψ 0 τ = -partialSpace2 x 0 τ / (partialSpace x 0 τ) ^ 3 := by
    obtain ⟨h1, h2⟩ := hΨ_slice 0 τ hτ le_rfl (hs_pos τ hτ).le
    change Ψ (x 0 τ) τ = _ at h1; change partialSpace Ψ (x 0 τ) τ = _ at h2
    rw [hx0_eq τ] at h1 h2; exact ⟨h1, h2⟩
  have hP3 := (theorem_2_13_epsilon_0_P3 two_ne_zero hh_cont hh_pos hh_tend hAdm hwm0 hP3_seq
    hX_lt (nv_tlu_const _ _) (nv_tlu_const _ _) hU_Ψ_open hU_Ψ_sub hΨ_ne
    (fun _ ↦ hΨ_cU) (fun _ ↦ hΨx_cU) (fun _ ↦ hΨ_dU)
    (nv_tlu_const2 _ _) (nv_tlu_const2 _ _) (nv_tlu_const2 _ _) (nv_tlu_const2 _ _)
    (fun t ht ↦ ⟨_, (hG1_cont t ht).abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self,
      fun _ τ hτ ↦ by rw [hF1_eq τ hτ.1]⟩)
    (fun t ht ↦ ⟨_, (hG0_cont t ht).abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self,
      fun _ τ hτ ↦ by rw [hX0_eq τ, (hΨ0_eq τ hτ.1).1]; norm_num⟩)
    (fun t ht ↦ ⟨_, (hG02_cont t ht).abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self,
      fun _ τ hτ ↦ by
        have hxz0_ne : partialSpace x 0 τ ≠ 0 := (nv_hxz_pos hτ.1.le le_rfl (by norm_num)).ne'
        rw [hX0_eq τ, (hΨ0_eq τ hτ.1).1, (hΨ0_eq τ hτ.1).2, show -(-partialSpace2 x 0 τ /
          partialSpace x 0 τ ^ 3) / (partialSpace x 0 τ)⁻¹ ^ 3 - 2 * 0 / (partialSpace x 0 τ)⁻¹ =
          partialSpace2 x 0 τ from by field_simp [hxz0_ne]; ring]⟩)).1
  let φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (expSourceCoordX 1 q.1, q.2)
  have hφ_c : Continuous φ := by
    change Continuous fun q : ℝ × ℝ ↦ (expSourceCoordX 1 q.1, q.2)
    simp only [expSourceCoordX_apply]
    simpa using ((Real.continuous_exp.comp
      (continuous_fst : Continuous fun q : ℝ × ℝ ↦ q.1)).sub continuous_const).prodMk
      continuous_snd
  let U_θ : Set (ℝ × ℝ) := φ ⁻¹' U_Ψ
  have hU_θ_open : IsOpen U_θ := hU_Ψ_open.preimage hφ_c
  have hU_θ_sub : ∀ y t, 0 < t → Y₀ t ≤ y → y ≤ Y₁ t → (y, t) ∈ U_θ := fun y t ht hy0 hy1 ↦ by
    have hY1_b : Y₁ t = expSourceBoundaryY 1 X₁ t :=
      parametricY1FromW_eq_expSourceBoundaryY 2 1 nvW nvS t
    rw [hY1_b, expSourceBoundaryY_apply, ← expSourceCoordY_apply] at hy1
    have hx_le0 : X₀ t ≤ expSourceCoordX 1 y := by
      rw [hX0_eq t, expSourceCoordX_apply]; rw [hY0_eq t] at hy0
      linarith [Real.one_le_exp (by linarith : 0 ≤ 1 * y)]
    have hx_le1 : expSourceCoordX 1 y ≤ X₁ t := by
      have h := (expSourceCoordX_strictMono one_pos).monotone hy1
      rwa [expSourceCoordX_expSourceCoordY one_ne_zero (by linarith [hX₁_nonneg t ht.le])] at h
    exact hU_Ψ_sub (expSourceCoordX 1 y) t ht hx_le0 hx_le1
  have hθ_eq : ∀ y t, θ y t = Real.exp y * Ψ (expSourceCoordX 1 y) t := fun y t ↦ by
    dsimp [θ]; rw [expSourceTransformTheta_apply, expSourceCoordX_apply]; ring
  have hθ_cU : ContinuousOn (Function.uncurry θ) U_θ :=
    ((Real.continuous_exp.comp continuous_fst).continuousOn.mul
      (hΨ_cU.comp hφ_c.continuousOn (mapsTo_preimage φ U_Ψ))).congr fun q _ ↦ hθ_eq q.1 q.2
  have hθ_hd : ∀ q ∈ U_θ, HasDerivAt (fun η ↦ θ η q.2)
      (θ q.1 q.2 + (Real.exp q.1) ^ 2 * partialSpace Ψ (expSourceCoordX 1 q.1) q.2) q.1 :=
    fun q hq ↦ by
      have hΨd : DifferentiableAt ℝ (fun ξ ↦ Ψ ξ q.2) (expSourceCoordX 1 q.1) := hΨ_dU (φ q) hq
      have hXd : HasDerivAt (expSourceCoordX 1) (Real.exp q.1) q.1 := by
        rw [expSourceCoordX_def]
        simpa using
          (((Real.hasDerivAt_exp q.1).comp q.1 (hasDerivAt_id q.1)).sub_const 1).div_const 1
      refine (((Real.hasDerivAt_exp q.1).mul
        ((hasDerivAt_partialSpace hΨd).comp q.1 hXd)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun η ↦ by
          dsimp only [Pi.mul_apply, Function.comp_def]; exact hθ_eq η q.2)).congr_deriv ?_
      dsimp only [Function.comp_def]; rw [hθ_eq q.1 q.2]; ring
  have hθ_dU : ∀ q ∈ U_θ, DifferentiableAt ℝ (fun η ↦ θ η q.2) q.1 :=
    fun q hq ↦ (hθ_hd q hq).differentiableAt
  have hθy_eq : ∀ q ∈ U_θ,
      partialSpace θ q.1 q.2 =
        θ q.1 q.2 + (Real.exp q.1) ^ 2 * partialSpace Ψ (expSourceCoordX 1 q.1) q.2 :=
    fun q hq ↦ partialSpace_apply .. ▸ (hθ_hd q hq).deriv
  have hθy_cU : ContinuousOn (Function.uncurry (partialSpace θ)) U_θ :=
    (hθ_cU.add (((Real.continuous_exp.comp continuous_fst).pow 2).continuousOn.mul
      (hΨx_cU.comp hφ_c.continuousOn (mapsTo_preimage φ U_Ψ)))).congr fun q hq ↦ hθy_eq q hq
  have hP4n := isProblemP4StarCore_iff.mp (isProblemP4StarSolution_iff.mp (hP4_seq 0))
  have hY_lt : ∀ t, 0 < t → Y₀ t < Y₁ t := hP4n.1
  have hθ_ne : ∀ y t, 0 < t → Y₀ t ≤ y → y ≤ Y₁ t → θ y t ≠ 0 := hP4n.2.1
  have hθ0' : ∀ τ, θ 0 τ = Ψ 0 τ := fun τ ↦ by
    rw [← hY0_eq τ, hθ_eq, hY0_eq τ, Real.exp_zero, one_mul]; simp [expSourceCoordX_apply]
  have hP4 := (theorem_2_13_epsilon_0_P4 two_ne_zero one_ne_zero hh_cont hh_pos hh_tend hAdm hwm0
    hP4_seq hY_lt (nv_tlu_const _ _) (nv_tlu_const _ _) hU_θ_open hU_θ_sub hθ_ne
    (fun _ ↦ hθ_cU) (fun _ ↦ hθy_cU) (fun _ ↦ hθ_dU)
    (nv_tlu_const2 _ _) (nv_tlu_const2 _ _) (nv_tlu_const2 _ _) (nv_tlu_const2 _ _)
    (fun t ht ↦ ⟨_, (hG1_cont t ht).abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self,
      fun _ τ hτ ↦ by
        have hY1_eq : Y₁ τ = Real.log (1 + X₁ τ) := by
          dsimp only [Y₁]
          rw [parametricY1FromW_eq_expSourceBoundaryY 2 1 nvW nvS τ, expSourceBoundaryY_apply]
          simp; rfl
        have hexp1 : Real.exp (1 * Y₁ τ) = 1 + X₁ τ := by
          rw [one_mul, hY1_eq, Real.exp_log (by linarith [hX₁_nonneg τ hτ.1.le])]
        have hX_coord : expSourceCoordX 1 (Y₁ τ) = X₁ τ := by
          rw [expSourceCoordX_apply, hexp1]; ring
        have hθ1 : θ (Y₁ τ) τ = (1 + X₁ τ) * Ψ (X₁ τ) τ := by
          rw [hθ_eq, hX_coord, ← one_mul (Y₁ τ), hexp1]
        have hθy1 : partialSpace θ (Y₁ τ) τ - 1 * θ (Y₁ τ) τ =
            (1 + X₁ τ) ^ 2 * partialSpace Ψ (X₁ τ) τ := by
          rw [hθy_eq (Y₁ τ, τ) (hU_θ_sub (Y₁ τ) τ hτ.1 (hY_lt τ hτ.1).le le_rfl),
            hX_coord, ← one_mul (Y₁ τ), hexp1]; ring
        have h1X_ne : 1 + X₁ τ ≠ 0 := by linarith [hX₁_nonneg τ hτ.1.le]
        have hΨ1_ne : Ψ (X₁ τ) τ ≠ 0 := hΨ_ne (X₁ τ) τ hτ.1 (hX_lt τ hτ.1).le le_rfl
        have hrew : Real.exp (1 * Y₁ τ) *
            ((2 * (Real.exp (1 * Y₁ τ) - 1) / (1 * θ (Y₁ τ) τ)) * (nvWm τ / (2 * nvL τ) - 1) -
              (partialSpace θ (Y₁ τ) τ - 1 * θ (Y₁ τ) τ) / (θ (Y₁ τ) τ) ^ 3) =
            (2 * X₁ τ / Ψ (X₁ τ) τ) * (nvWm τ / (2 * nvL τ) - 1) -
              partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3 := by
          rw [hθy1, hexp1, hθ1]; field_simp [h1X_ne, hΨ1_ne]; ring
        rw [hrew, hF1_eq τ hτ.1]⟩)
    (fun t ht ↦ ⟨_, (hG0_cont t ht).abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self,
      fun _ τ hτ ↦ by
        have hxz0_ne : partialSpace x 0 τ ≠ 0 := (nv_hxz_pos hτ.1.le le_rfl (by norm_num)).ne'
        rw [hY0_eq τ, hθ0' τ, (hΨ0_eq τ hτ.1).1, show 2 ^ 2 * (Real.exp (1 * 0) - 1) ^ 2 /
          (4 * 1 ^ 2) - 2 * Real.exp (1 * 0) / (2 * (partialSpace x 0 τ)⁻¹) =
          -partialSpace x 0 τ by simp; field_simp [hxz0_ne], abs_neg]⟩)
    (fun t ht ↦ ⟨_, (hG02_cont t ht).abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self,
      fun _ τ hτ ↦ by
        have hxz0_ne : partialSpace x 0 τ ≠ 0 := (nv_hxz_pos hτ.1.le le_rfl (by norm_num)).ne'
        have hθy0 : partialSpace θ (Y₀ τ) τ - 1 * θ (Y₀ τ) τ = partialSpace Ψ 0 τ := by
          rw [hθy_eq (Y₀ τ, τ) (hU_θ_sub (Y₀ τ) τ hτ.1 le_rfl (hY_lt τ hτ.1).le),
            hY0_eq τ, Real.exp_zero, one_pow, one_mul]; simp [expSourceCoordX_apply]
        rw [hθy0, hY0_eq τ, mul_zero, Real.exp_zero, sub_self, mul_zero, zero_div, zero_add,
          one_mul, hθ0' τ, (hΨ0_eq τ hτ.1).1, (hΨ0_eq τ hτ.1).2,
          show (-partialSpace2 x 0 τ / partialSpace x 0 τ ^ 3) / (partialSpace x 0 τ)⁻¹ ^ 3 =
            -partialSpace2 x 0 τ by field_simp [hxz0_ne], abs_neg]⟩)).1
  exact ⟨nvH, 2, 1, nvL, nvV, nvWm, fun _ ↦ nvW, fun _ ↦ nvS, nvW, nvS, fun _ ↦ x, x,
    fun _ ↦ Ψ, fun _ ↦ X₀, fun _ ↦ X₁, Ψ, X₀, X₁, fun _ ↦ θ, fun _ ↦ Y₀, fun _ ↦ Y₁, θ, Y₀, Y₁,
    two_ne_zero, one_ne_zero, hh_pos, hh_tend, hAdm, hwm0, hP1_seq, hP2_seq, hP3_seq, hP4_seq,
    hP1, hP2, hP3, hP4⟩

end Papers.arxiv_2501_08746

end
