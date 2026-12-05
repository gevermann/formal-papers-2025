module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Andrieu, J. M. Sanz-Serna, "On
   the unconventional Hug integrator", arXiv:2502.10199v2, https://arxiv.org/abs/2502.10199v2, DOI:
   https://doi.org/10.1093/imanum/drag027. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2502_10199.ConsistencyConvergence
public import Papers.arxiv_2502_10199.DiscreteHug
public import Papers.arxiv_2502_10199.HugODE
public import Papers.arxiv_2502_10199.ProjectorDeriv
public import Papers.arxiv_2502_10199.Projectors
public import Papers.arxiv_2502_10199.SymmetricFlow

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Second-Order Supraconvergence of the Hug Integrator

Formalization of Theorem 6 (`\label{th:convergence}`, second-order global convergence) and the
two-step local truncation error bound (`§5.6`, lines 913–919) of Andrieu and Sanz-Serna
("On the unconventional Hug integrator", `arXiv:2502.10199`), building on the even-order symmetry
results in `Papers.«arxiv-2502.10199».SymmetricFlow`.

## Main declarations

- `hugTwoStepRefError_bound`: `O(δ³)` two-step local truncation error (`§5.6`, lines 913–919).
- `hug_supraconvergence` & `hug_supraconvergence_isBigO` (**Theorem 6**): second-order global
  convergence `max_{kδ ≤ T} ‖x_k - x(kδ)‖ = O(δ²)` and
  `max_{kδ ≤ T} ‖v_k - (v_∥(kδ) + (-1)^k v_⊥(kδ))‖ = O(δ²)`.
-/

public section

noncomputable section

open Asymptotics Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2502_10199

section HugTwoStepConsistencyAndConvergence

variable {m n : ℕ}

private theorem norm_sub_le_of_hasDerivAt_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g g' : ℝ → E} {a b C : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hbound : ∀ t ∈ Set.Icc a b, ‖g' t‖ ≤ C) :
    ‖g b - g a‖ ≤ C * (b - a) := by
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hg t ht).hasDerivWithinAt) hbound
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rwa [Real.norm_of_nonneg (sub_nonneg.mpr hab)] at h

private theorem hugStep_zero (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y w : EuclideanSpace ℝ (Fin n)) :
    hugStep f 0 (y, w) = (y, hugReflect f y w) := by
  simp [hugStep_def, hugMidpoint_def]

private theorem norm_tangentProj_apply_le
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x w : EuclideanSpace ℝ (Fin n)) :
    ‖tangentProj f x w‖ ≤ ‖w‖ := by
  have hpyth : ‖w‖ ^ 2 = ‖tangentProj f x w‖ ^ 2 + ‖normalProj f x w‖ ^ 2 := by
    have hw : w = tangentProj f x w + normalProj f x w :=
      (tangentProj_apply_add_normalProj_apply f x w).symm
    conv_lhs => rw [hw]
    rw [norm_add_sq_real, normalProj_mul_tangentProj_inner]
    ring
  have hsq : ‖tangentProj f x w‖ ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [sq_nonneg ‖normalProj f x w‖]
  nlinarith [norm_nonneg (tangentProj f x w), norm_nonneg w]

private theorem norm_hugStep_snd
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (s : ℝ) (y w : EuclideanSpace ℝ (Fin n)) :
    ‖(hugStep f s (y, w)).2‖ = ‖w‖ := by
  rw [hugStep_def]
  exact norm_hugReflect f (hugMidpoint s y w) w

private noncomputable def hugTwoStepVecField
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  ((2 : ℝ) • tangentProj f p.1 p.2, (2 : ℝ) • hugODEVelRHS f p.1 p.2)

private theorem hugODE_Z_third_deriv_bound
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 4 f) {T : ℝ}
    {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsHugODESolutionOn f (Set.Icc 0 T) x v)
    (hrank : ∀ t ∈ Set.Icc 0 T, HasFullRowRankAt f (x t)) :
    ∃ M_Z ≥ 0,
      (∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun s : ℝ ↦ (x s, v s))
          ((1 / 2 : ℝ) • hugTwoStepVecField f (x t, v t)) t) ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) • hugTwoStepVecField f (x s, v s))
          ((1 / 4 : ℝ) • fderiv ℝ (hugTwoStepVecField f) (x t, v t)
            (hugTwoStepVecField f (x t, v t))) t) ∧
      ContinuousOn (fun t : ℝ ↦
        (1 / 4 : ℝ) • fderiv ℝ (hugTwoStepVecField f) (x t, v t)
          (hugTwoStepVecField f (x t, v t))) (Set.Icc 0 T) ∧
      (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → Set.Icc t₁ t₂ ⊆ Set.Icc 0 T →
        ‖(1 / 4 : ℝ) • fderiv ℝ (hugTwoStepVecField f) (x t₂, v t₂)
            (hugTwoStepVecField f (x t₂, v t₂)) -
          (1 / 4 : ℝ) • fderiv ℝ (hugTwoStepVecField f) (x t₁, v t₁)
            (hugTwoStepVecField f (x t₁, v t₁))‖ ≤ M_Z * (t₂ - t₁)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Z : ℝ → E × E := fun t ↦ (x t, v t)
  let Z' : ℝ → E × E := fun t ↦ (1 / 2 : ℝ) • hugTwoStepVecField f (Z t)
  let Z'' : ℝ → E × E := fun t ↦
    (1 / 4 : ℝ) • fderiv ℝ (hugTwoStepVecField f) (Z t) (hugTwoStepVecField f (Z t))
  have hopen : IsOpen {y | HasFullRowRankAt f y} :=
    isOpen_hasFullRowRankAt (hf.of_le (by norm_num))
  have hx_cont : ContinuousOn x (Set.Icc 0 T) :=
    fun t ht ↦ (hsol t ht).1.continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v (Set.Icc 0 T) :=
    fun t ht ↦ (hsol t ht).2.continuousAt.continuousWithinAt
  have hVG_c2 : ContDiffOn ℝ 2 (hugTwoStepVecField f) ({y | HasFullRowRankAt f y} ×ˢ Set.univ) := by
    have hT_c3 : ContDiffOn ℝ 3 (tangentProj f) {y | HasFullRowRankAt f y} :=
      contDiffOn_tangentProj (k := 3) hf
    have hfst : ContDiffOn ℝ 2 (Prod.fst : E × E → E) ({y | HasFullRowRankAt f y} ×ˢ Set.univ) :=
      contDiff_fst.contDiffOn
    have hsnd : ContDiffOn ℝ 2 (Prod.snd : E × E → E) ({y | HasFullRowRankAt f y} ×ˢ Set.univ) :=
      contDiff_snd.contDiffOn
    have hT_c2 : ContDiffOn ℝ 2 (fun p : E × E ↦ tangentProj f p.1 p.2)
        ({y | HasFullRowRankAt f y} ×ˢ Set.univ) :=
      ((hT_c3.of_le (by norm_num)).comp hfst (fun _ hp ↦ hp.1)).clm_apply hsnd
    have hR_c2 : ContDiffOn ℝ 2 (fun p : E × E ↦ hugODEVelRHS f p.1 p.2)
        ({y | HasFullRowRankAt f y} ×ˢ Set.univ) :=
      (contDiff_snd (𝕜 := ℝ) (E := E) (F := E)).contDiffOn.comp
        (contDiffOn_hugODERHS (k := 2) hf) (fun _ _ ↦ Set.mem_univ _)
    exact ((contDiffOn_const (c := (2 : ℝ))).smul hT_c2).prodMk
      ((contDiffOn_const (c := (2 : ℝ))).smul hR_c2)
  let Z''' : ℝ → E × E := fun t ↦
    (1 / 8 : ℝ) • (fderiv ℝ (fderiv ℝ (hugTwoStepVecField f)) (Z t)
        (hugTwoStepVecField f (Z t)) (hugTwoStepVecField f (Z t)) +
      fderiv ℝ (hugTwoStepVecField f) (Z t)
        (fderiv ℝ (hugTwoStepVecField f) (Z t) (hugTwoStepVecField f (Z t))))
  have hZ_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt Z (Z' t) t := by
    intro t ht
    have hp : HasDerivAt Z (tangentProj f (x t) (v t), hugODEVelRHS f (x t) (v t)) t :=
      (hsol t ht).1.prodMk (hsol t ht).2
    refine hp.congr_deriv ?_
    dsimp only [Z', Z, hugTwoStepVecField]
    rw [Prod.smul_mk, smul_smul, smul_smul, one_div_mul_cancel two_ne_zero, one_smul, one_smul]
  have hZ'_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt Z' (Z'' t) t := by
    intro t ht
    have hZt_open : Z t ∈ {y | HasFullRowRankAt f y} ×ˢ Set.univ := ⟨hrank t ht, Set.mem_univ _⟩
    have hdiff_V : DifferentiableAt ℝ (hugTwoStepVecField f) (Z t) :=
      (hVG_c2.differentiableOn (by norm_num) (Z t) hZt_open).differentiableAt
        ((hopen.prod isOpen_univ).mem_nhds hZt_open)
    have hc := (hdiff_V.hasFDerivAt.comp_hasDerivAt t (hZ_deriv t ht)).const_smul (1 / 2 : ℝ)
    refine hc.congr_deriv ?_
    dsimp only [Z', Z'']
    rw [map_smul, smul_smul]
    congr 1
    ring
  have hZ''_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt Z'' (Z''' t) t := by
    intro t ht
    have hZt_open : Z t ∈ {y | HasFullRowRankAt f y} ×ˢ Set.univ := ⟨hrank t ht, Set.mem_univ _⟩
    have hopen_V := hopen.prod (isOpen_univ (X := E))
    have hdV_c1 : ContDiffOn ℝ 1 (fderiv ℝ (hugTwoStepVecField f))
        ({y | HasFullRowRankAt f y} ×ˢ Set.univ) :=
      hVG_c2.fderiv_of_isOpen hopen_V (by norm_num)
    have hdiff_dV : DifferentiableAt ℝ (fderiv ℝ (hugTwoStepVecField f)) (Z t) :=
      (hdV_c1.differentiableOn one_ne_zero (Z t) hZt_open).differentiableAt
        (hopen_V.mem_nhds hZt_open)
    have hdiff_V : DifferentiableAt ℝ (hugTwoStepVecField f) (Z t) :=
      (hVG_c2.differentiableOn (by norm_num) (Z t) hZt_open).differentiableAt
        (hopen_V.mem_nhds hZt_open)
    have h1 := hdiff_dV.hasFDerivAt.comp_hasDerivAt t (hZ_deriv t ht)
    have h2 := hdiff_V.hasFDerivAt.comp_hasDerivAt t (hZ_deriv t ht)
    have hc := (h1.clm_apply h2).const_smul (1 / 4 : ℝ)
    refine hc.congr_deriv ?_
    dsimp only [Z', Z'', Z''', Function.comp_apply]
    rw [map_smul, smul_apply, map_smul, map_smul, smul_add, smul_smul, smul_smul, ← smul_add]
    congr 1
    ring
  have hZ'''_cont : ContinuousOn Z''' (Set.Icc 0 T) := by
    have hZ_cont : ContinuousOn Z (Set.Icc 0 T) := hx_cont.prodMk hv_cont
    have hZ_sub : ∀ t ∈ Set.Icc 0 T, Z t ∈ {y | HasFullRowRankAt f y} ×ˢ Set.univ :=
      fun t ht ↦ ⟨hrank t ht, Set.mem_univ _⟩
    have hopen_V := hopen.prod (isOpen_univ (X := E))
    have hdV_c1 : ContDiffOn ℝ 1 (fderiv ℝ (hugTwoStepVecField f))
        ({y | HasFullRowRankAt f y} ×ˢ Set.univ) :=
      hVG_c2.fderiv_of_isOpen hopen_V (by norm_num)
    have hddV_c0 := (hdV_c1.fderiv_of_isOpen (m := 0) hopen_V (by norm_num)).continuousOn
    have hV_c0 : ContinuousOn (fun t ↦ hugTwoStepVecField f (Z t)) (Set.Icc 0 T) :=
      hVG_c2.continuousOn.comp hZ_cont hZ_sub
    have hdV_c0 : ContinuousOn (fun t ↦ fderiv ℝ (hugTwoStepVecField f) (Z t)) (Set.Icc 0 T) :=
      hdV_c1.continuousOn.comp hZ_cont hZ_sub
    have hddV_Z : ContinuousOn (fun t ↦ fderiv ℝ (fderiv ℝ (hugTwoStepVecField f)) (Z t))
        (Set.Icc 0 T) :=
      hddV_c0.comp hZ_cont hZ_sub
    exact (continuousOn_const (c := (1 / 8 : ℝ))).smul
      (((hddV_Z.clm_apply hV_c0).clm_apply hV_c0).add (hdV_c0.clm_apply (hdV_c0.clm_apply hV_c0)))
  obtain ⟨M_Z0, hM_Z0⟩ :=
    (isCompact_Icc.image_of_continuousOn (continuous_norm.comp_continuousOn hZ'''_cont)).bddAbove
  let M_Z : ℝ := max M_Z0 0
  refine ⟨M_Z, le_max_right _ _, hZ_deriv, hZ'_deriv, HasDerivAt.continuousOn hZ''_deriv, ?_⟩
  intro t₁ t₂ ht₁₂ hsub
  refine norm_sub_le_of_hasDerivAt_le ht₁₂ (fun u hu ↦ hZ''_deriv u (hsub hu)) (fun u hu ↦ ?_)
  exact le_trans (hM_Z0 ⟨u, hsub hu, rfl⟩) (le_max_left M_Z0 0)

private noncomputable def hugTwoStepJet0
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (p : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  hugTwoStep f p.1 p.2

private noncomputable def hugTwoStepJet1
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (p : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (hugTwoStepJet0 f) p (1, 0)

private noncomputable def hugTwoStepJet2
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (p : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (hugTwoStepJet1 f) p (1, 0)

private theorem hugTwoStep_tube_third_deriv_bound
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 4 f) {T : ℝ} (hT : 0 ≤ T)
    {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsHugODESolutionOn f (Set.Icc 0 T) x v)
    (hrank : ∀ t ∈ Set.Icc 0 T, HasFullRowRankAt f (x t)) :
    ∃ (δ₁ : ℝ) (M_G : ℝ),
      0 < δ₁ ∧ 0 ≤ M_G ∧
      (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc (0 : ℝ) (δ₁ / 2),
        HasDerivAt (fun τ : ℝ ↦ hugTwoStepJet0 f (τ, (x t, v t)))
          (hugTwoStepJet1 f (s, (x t, v t))) s) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc (0 : ℝ) (δ₁ / 2),
        HasDerivAt (fun τ : ℝ ↦ hugTwoStepJet1 f (τ, (x t, v t)))
          (hugTwoStepJet2 f (s, (x t, v t))) s) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc (0 : ℝ) (δ₁ / 2),
        ‖hugTwoStepJet2 f (s, (x t, v t)) - hugTwoStepJet2 f (0, (x t, v t))‖ ≤ M_G * s) ∧
      (∀ t ∈ Set.Icc 0 T,
        ContinuousOn (fun s : ℝ ↦ hugTwoStepJet2 f (s, (x t, v t)))
          (Set.Icc (0 : ℝ) (δ₁ / 2))) ∧
      (∀ t ∈ Set.Icc 0 T, hugTwoStepJet1 f (0, (x t, v t)) = hugTwoStepVecField f (x t, v t)) ∧
      (∀ t ∈ Set.Icc 0 T, hugTwoStepJet2 f (0, (x t, v t)) =
        fderiv ℝ (hugTwoStepVecField f) (x t, v t) (hugTwoStepVecField f (x t, v t))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hopen : IsOpen {y | HasFullRowRankAt f y} :=
    isOpen_hasFullRowRankAt (hf.of_le (by norm_num))
  have hx_cont : ContinuousOn x (Set.Icc 0 T) :=
    fun t ht ↦ (hsol t ht).1.continuousAt.continuousWithinAt
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    (isCompact_Icc.image_of_continuousOn hx_cont).exists_thickening_subset_open hopen
      (by rintro _ ⟨t, ht, rfl⟩; exact hrank t ht)
  let B := Metric.cthickening (r / 2) (x '' Set.Icc 0 T)
  have hB_sub : B ⊆ {y | HasFullRowRankAt f y} :=
    (Metric.cthickening_subset_thickening (δ₁ := ⟨r / 2, (half_pos hr_pos).le⟩)
      (half_lt_self hr_pos) _).trans hr_sub
  have hv_norm : ∀ t ∈ Set.Icc 0 T, ‖v t‖ = ‖v 0‖ := fun t ht ↦
    norm_hugODESolution_eq_initial (convex_Icc 0 T) Set.Subset.rfl hsol hrank ⟨le_rfl, hT⟩ ht
  let U_tube : Set (E × E) :=
    Metric.thickening (r / 4) (x '' Set.Icc 0 T) ×ˢ Metric.ball (0 : E) (‖v 0‖ + 1)
  let K_tube : Set (E × E) :=
    Metric.cthickening (r / 8) (x '' Set.Icc 0 T) ×ˢ Metric.closedBall (0 : E) ‖v 0‖
  have hU_open : IsOpen U_tube := Metric.isOpen_thickening.prod Metric.isOpen_ball
  have hK_compact : IsCompact K_tube :=
    (isCompact_Icc.image_of_continuousOn hx_cont).cthickening.prod (isCompact_closedBall 0 ‖v 0‖)
  have hK_sub_U : K_tube ⊆ U_tube := by
    intro z hz
    have hδ_lt : ((⟨r / 8, by positivity⟩ : NNReal) : ℝ) < r / 4 := by
      change r / 8 < r / 4; linarith
    refine ⟨Metric.cthickening_subset_thickening (δ₁ := (⟨r / 8, by positivity⟩ : NNReal))
      hδ_lt _ hz.1, ?_⟩
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hz.2) (by linarith)
  have hZ_mem_K : ∀ t ∈ Set.Icc 0 T, (x t, v t) ∈ K_tube := by
    intro t ht
    refine ⟨Metric.self_subset_cthickening (x '' Set.Icc 0 T)
      (⟨t, ht, rfl⟩ : x t ∈ x '' Set.Icc 0 T), ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, hv_norm t ht]
  obtain ⟨hW₂_open, hG_c3⟩ := isOpen_and_contDiffOn_hugTwoStep (k := 3) hf
  let δ₁ : ℝ := min 1 (r / (8 * (‖v 0‖ + 2)))
  have hδ₁ : 0 < δ₁ := by positivity
  have htube_W₂ : Set.Ioo (-δ₁) δ₁ ×ˢ U_tube ⊆
      {p : ℝ × (E × E) |
        HasFullRowRankAt f (hugMidpoint p.1 p.2.1 p.2.2) ∧
        HasFullRowRankAt f (hugMidpoint p.1 (hugStep f p.1 p.2).1 (hugStep f p.1 p.2).2)} := by
    intro ⟨s, y, w⟩ ⟨hs, hy, hw⟩
    have hs_abs : |s| < r / (8 * (‖v 0‖ + 2)) :=
      lt_of_lt_of_le (abs_lt.mpr hs) (min_le_right _ _)
    have hw_lt : ‖w‖ < ‖v 0‖ + 1 := by simpa [dist_zero_right] using Metric.mem_ball.mp hw
    have hsw : |s| * ‖w‖ < r / 8 := by
      have hmul : |s| * (8 * (‖v 0‖ + 2)) < r := (lt_div_iff₀ (by positivity)).mp hs_abs
      nlinarith [norm_nonneg w, norm_nonneg (v 0)]
    obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp hy
    have hmid1_B : hugMidpoint s y w ∈ B := by
      refine Metric.mem_cthickening_of_dist_le (hugMidpoint s y w) z (r / 2)
        (x '' Set.Icc 0 T) hz ?_
      calc dist (hugMidpoint s y w) z
          ≤ dist (hugMidpoint s y w) y + dist y z := dist_triangle _ _ _
        _ ≤ (|s| / 2) * ‖w‖ + r / 4 := by
            rw [hugMidpoint_def, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_div,
              Real.norm_eq_abs, show ‖(2 : ℝ)‖ = 2 by norm_num]
            gcongr
        _ ≤ r / 2 := by linarith
    have hx1_dist : dist (hugStep f s (y, w)).1 z < 3 * r / 8 := by
      calc dist (hugStep f s (y, w)).1 z
          ≤ dist (hugStep f s (y, w)).1 y + dist y z := dist_triangle _ _ _
        _ ≤ |s| * ‖w‖ + r / 4 := by
            rw [hugStep_fst_eq_tangentProj, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs]
            have hT_le : ‖tangentProj f (hugMidpoint s y w) w‖ ≤ ‖w‖ :=
              norm_tangentProj_apply_le _ _ _
            gcongr
        _ < r / 8 + r / 4 := by linarith
        _ = 3 * r / 8 := by ring
    have hv1_norm : ‖(hugStep f s (y, w)).2‖ = ‖w‖ := norm_hugStep_snd f s y w
    have hmid2_B : hugMidpoint s (hugStep f s (y, w)).1 (hugStep f s (y, w)).2 ∈ B := by
      refine Metric.mem_cthickening_of_dist_le
        (hugMidpoint s (hugStep f s (y, w)).1 (hugStep f s (y, w)).2) z (r / 2)
        (x '' Set.Icc 0 T) hz ?_
      calc dist (hugMidpoint s (hugStep f s (y, w)).1 (hugStep f s (y, w)).2) z
          ≤ dist (hugMidpoint s (hugStep f s (y, w)).1 (hugStep f s (y, w)).2)
              (hugStep f s (y, w)).1 + dist (hugStep f s (y, w)).1 z :=
            dist_triangle _ _ _
        _ ≤ (|s| / 2) * ‖w‖ + 3 * r / 8 := by
            rw [hugMidpoint_def, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_div,
              Real.norm_eq_abs, show ‖(2 : ℝ)‖ = 2 by norm_num, hv1_norm]
            gcongr
        _ ≤ r / 2 := by linarith
    exact ⟨hB_sub hmid1_B, hB_sub hmid2_B⟩
  let G₃ : ℝ × (E × E) → E × E := fun p ↦ fderiv ℝ (hugTwoStepJet2 f) p (1, 0)
  have hG_tube : ContDiffOn ℝ 3 (hugTwoStepJet0 f) (Set.Ioo (-δ₁) δ₁ ×ˢ U_tube) :=
    hG_c3.mono htube_W₂
  have hopen_tube : IsOpen (Set.Ioo (-δ₁) δ₁ ×ˢ U_tube) := isOpen_Ioo.prod hU_open
  have hG₁_c2 : ContDiffOn ℝ 2 (hugTwoStepJet1 f) (Set.Ioo (-δ₁) δ₁ ×ˢ U_tube) :=
    (hG_tube.fderiv_of_isOpen hopen_tube (by norm_num)).clm_apply contDiffOn_const
  have hG₂_c1 : ContDiffOn ℝ 1 (hugTwoStepJet2 f) (Set.Ioo (-δ₁) δ₁ ×ˢ U_tube) :=
    (hG₁_c2.fderiv_of_isOpen hopen_tube (by norm_num)).clm_apply contDiffOn_const
  have hG₃_c0 : ContinuousOn G₃ (Set.Ioo (-δ₁) δ₁ ×ˢ U_tube) :=
    ((hG₂_c1.fderiv_of_isOpen (m := 0) hopen_tube (by norm_num)).clm_apply
      contDiffOn_const).continuousOn
  let K_prod := Set.Icc (-(δ₁ / 2)) (δ₁ / 2) ×ˢ K_tube
  have hK_prod_compact : IsCompact K_prod := isCompact_Icc.prod hK_compact
  have hK_prod_sub : K_prod ⊆ Set.Ioo (-δ₁) δ₁ ×ˢ U_tube :=
    Set.prod_mono (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩) hK_sub_U
  obtain ⟨M_G0, hM_G0⟩ :=
    (hK_prod_compact.image_of_continuousOn
      (continuous_norm.comp_continuousOn (hG₃_c0.mono hK_prod_sub))).bddAbove
  let M_G : ℝ := max M_G0 0
  have hseg_K : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc (0 : ℝ) (δ₁ / 2), (s, (x t, v t)) ∈ K_prod :=
    fun t ht s hs ↦ ⟨⟨by linarith [hs.1, hδ₁], hs.2⟩, hZ_mem_K t ht⟩
  have hd0 : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc (0 : ℝ) (δ₁ / 2),
      HasDerivAt (fun τ : ℝ ↦ hugTwoStepJet0 f (τ, (x t, v t)))
        (hugTwoStepJet1 f (s, (x t, v t))) s := by
    intro t ht s hs
    have hdG : DifferentiableAt ℝ (hugTwoStepJet0 f) (s, (x t, v t)) :=
      (hG_tube.differentiableOn (by norm_num) (s, (x t, v t))
        (hK_prod_sub (hseg_K t ht s hs))).differentiableAt
        (hopen_tube.mem_nhds (hK_prod_sub (hseg_K t ht s hs)))
    have hl : HasDerivAt (fun τ : ℝ ↦ (τ, (x t, v t))) ((1 : ℝ), (0 : E × E)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (x t, v t))
    exact hdG.hasFDerivAt.comp_hasDerivAt s hl
  have hd1 : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc (0 : ℝ) (δ₁ / 2),
      HasDerivAt (fun τ : ℝ ↦ hugTwoStepJet1 f (τ, (x t, v t)))
        (hugTwoStepJet2 f (s, (x t, v t))) s := by
    intro t ht s hs
    have hdG₁ : DifferentiableAt ℝ (hugTwoStepJet1 f) (s, (x t, v t)) :=
      (hG₁_c2.differentiableOn (by norm_num) (s, (x t, v t))
        (hK_prod_sub (hseg_K t ht s hs))).differentiableAt
        (hopen_tube.mem_nhds (hK_prod_sub (hseg_K t ht s hs)))
    have hl : HasDerivAt (fun τ : ℝ ↦ (τ, (x t, v t))) ((1 : ℝ), (0 : E × E)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (x t, v t))
    exact hdG₁.hasFDerivAt.comp_hasDerivAt s hl
  have hd2 : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc (0 : ℝ) (δ₁ / 2),
      HasDerivAt (fun τ : ℝ ↦ hugTwoStepJet2 f (τ, (x t, v t))) (G₃ (s, (x t, v t))) s := by
    intro t ht s hs
    have hdG₂ : DifferentiableAt ℝ (hugTwoStepJet2 f) (s, (x t, v t)) :=
      (hG₂_c1.differentiableOn one_ne_zero (s, (x t, v t))
        (hK_prod_sub (hseg_K t ht s hs))).differentiableAt
        (hopen_tube.mem_nhds (hK_prod_sub (hseg_K t ht s hs)))
    have hl : HasDerivAt (fun τ : ℝ ↦ (τ, (x t, v t))) ((1 : ℝ), (0 : E × E)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (x t, v t))
    exact hdG₂.hasFDerivAt.comp_hasDerivAt s hl
  have hG1_0 : ∀ t ∈ Set.Icc 0 T,
      hugTwoStepJet1 f (0, (x t, v t)) = hugTwoStepVecField f (x t, v t) := by
    intro t ht
    exact (hd0 t ht 0 ⟨le_rfl, (half_pos hδ₁).le⟩).unique
      (hasDerivAt_hugTwoStep_zero hf2 (hrank t ht) (v t))
  refine ⟨δ₁, M_G, hδ₁, le_max_right _ _, hd0, hd1, ?_,
    (fun t ht ↦ HasDerivAt.continuousOn fun s hs ↦ hd2 t ht s hs), hG1_0, ?_⟩
  · intro t ht s hs
    have h := norm_sub_le_of_hasDerivAt_le hs.1
      (fun τ hτ ↦ hd2 t ht τ ⟨hτ.1, hτ.2.trans hs.2⟩)
      (fun τ hτ ↦ le_trans (hM_G0 ⟨(τ, (x t, v t)), hseg_K t ht τ ⟨hτ.1, hτ.2.trans hs.2⟩, rfl⟩)
        (le_max_left M_G0 0))
    simpa only [sub_zero] using h
  · intro t ht
    let z₀ := (x t, v t)
    have hz₀_U : z₀ ∈ U_tube := hK_sub_U (hZ_mem_K t ht)
    have hsymm_eq := symmetric_flow_sndDeriv_eq (Φ := hugTwoStep f) hδ₁ hU_open hG_tube
      (fun w _ ↦ hugTwoStep_zero f w)
      (fun s _ w _ ↦ hugTwoStep_symmetric_inv f s w)
      hz₀_U
    have hV_congr : (fun w : E × E ↦ fderiv ℝ (fun s ↦ hugTwoStep f s w) 0 1) =ᶠ[𝓝 z₀]
        hugTwoStepVecField f := by
      refine Filter.Eventually.mono (hU_open.mem_nhds hz₀_U) fun w hw ↦ ?_
      have hw_rank : HasFullRowRankAt f w.1 := by
        obtain ⟨z_w, hz_w, hwt⟩ := Metric.mem_thickening_iff.mp hw.1
        exact hB_sub (Metric.mem_cthickening_of_dist_le w.1 z_w (r / 2)
          (x '' Set.Icc 0 T) hz_w (by linarith [hwt]))
      exact (hasDerivAt_hugTwoStep_zero hf2 hw_rank w.2).deriv
    have hd_congr : (fun s ↦ fderiv ℝ (fun τ ↦ hugTwoStep f τ z₀) s 1) =ᶠ[𝓝 (0 : ℝ)]
        (fun s ↦ hugTwoStepJet1 f (s, z₀)) := by
      refine Filter.Eventually.mono
        ((isOpen_Ioo (a := -δ₁) (b := δ₁)).mem_nhds ⟨by linarith [hδ₁], hδ₁⟩) fun s hs ↦ ?_
      have hs_mem : (s, z₀) ∈ Set.Ioo (-δ₁) δ₁ ×ˢ U_tube := ⟨hs, hz₀_U⟩
      have hdG : DifferentiableAt ℝ (hugTwoStepJet0 f) (s, z₀) :=
        (hG_tube.differentiableOn (by norm_num) (s, z₀) hs_mem).differentiableAt
          (hopen_tube.mem_nhds hs_mem)
      have hl : HasDerivAt (fun τ : ℝ ↦ (τ, z₀)) ((1 : ℝ), (0 : E × E)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s z₀)
      exact (hdG.hasFDerivAt.comp_hasDerivAt s hl).deriv
    have hg''_eq : hugTwoStepJet2 f (0, z₀) = fderiv ℝ (fun s ↦ hugTwoStepJet1 f (s, z₀)) 0 1 :=
      (hd1 t ht 0 ⟨le_rfl, (half_pos hδ₁).le⟩).deriv.symm
    have hV_z₀ : (fun w : E × E ↦ fderiv ℝ (fun s ↦ hugTwoStep f s w) 0 1) z₀ =
        hugTwoStepVecField f z₀ := hV_congr.eq_of_nhds
    rw [hg''_eq, ← hd_congr.fderiv_eq, hsymm_eq, hV_congr.fderiv_eq, hV_z₀]

private theorem hugTwoStepRefError_taylor_split
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) (j : ℕ) (tⱼ : ℝ)
    (htⱼ : ((2 * j : ℕ) : ℝ) * δ = tⱼ)
    (hG1_0 : hugTwoStepJet1 f (0, (x tⱼ, v tⱼ)) = hugTwoStepVecField f (x tⱼ, v tⱼ))
    (hG2_0 : hugTwoStepJet2 f (0, (x tⱼ, v tⱼ)) =
      fderiv ℝ (hugTwoStepVecField f) (x tⱼ, v tⱼ) (hugTwoStepVecField f (x tⱼ, v tⱼ))) :
    hugTwoStepRefError f x v δ j =
      ((x (((2 * j + 2 : ℕ) : ℝ) * δ), v (((2 * j + 2 : ℕ) : ℝ) * δ)) - (x tⱼ, v tⱼ) -
        (2 * δ) • ((1 / 2 : ℝ) • hugTwoStepVecField f (x tⱼ, v tⱼ)) -
        ((2 * δ) ^ 2 / 2) •
          ((1 / 4 : ℝ) • fderiv ℝ (hugTwoStepVecField f) (x tⱼ, v tⱼ)
            (hugTwoStepVecField f (x tⱼ, v tⱼ)))) -
      (hugTwoStepJet0 f (δ, (x tⱼ, v tⱼ)) - hugTwoStepJet0 f (0, (x tⱼ, v tⱼ)) -
        δ • hugTwoStepJet1 f (0, (x tⱼ, v tⱼ)) -
        (δ ^ 2 / 2) • hugTwoStepJet2 f (0, (x tⱼ, v tⱼ))) := by
  have hg0 : hugTwoStepJet0 f (0, (x tⱼ, v tⱼ)) = (x tⱼ, v tⱼ) :=
    hugTwoStep_zero f (x tⱼ, v tⱼ)
  have hmatch1 : (2 * δ) • ((1 / 2 : ℝ) • hugTwoStepVecField f (x tⱼ, v tⱼ)) =
      δ • hugTwoStepJet1 f (0, (x tⱼ, v tⱼ)) := by
    rw [hG1_0, smul_smul]
    congr 1
    ring
  have hmatch2 : ((2 * δ) ^ 2 / 2) •
      ((1 / 4 : ℝ) • fderiv ℝ (hugTwoStepVecField f) (x tⱼ, v tⱼ)
        (hugTwoStepVecField f (x tⱼ, v tⱼ))) =
      (δ ^ 2 / 2) • hugTwoStepJet2 f (0, (x tⱼ, v tⱼ)) := by
    rw [hG2_0, smul_smul]
    congr 1
    ring
  have hgrid0 : hugRefGrid f x v δ (2 * j) = (x tⱼ, v tⱼ) := by
    rw [hugRefGrid_even f x v δ (even_two_mul j), htⱼ]
  have hgrid2 : hugRefGrid f x v δ (2 * j + 2) =
      (x (((2 * j + 2 : ℕ) : ℝ) * δ), v (((2 * j + 2 : ℕ) : ℝ) * δ)) :=
    hugRefGrid_even f x v δ ⟨j + 1, by ring⟩
  have hjet0 : hugTwoStepJet0 f (δ, (x tⱼ, v tⱼ)) = hugTwoStep f δ (x tⱼ, v tⱼ) := rfl
  rw [hugTwoStepRefError_def, hgrid0, hgrid2, ← hjet0, hg0, hmatch1, hmatch2]
  have hvec_sub : ∀ a b c d e :
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      a - e = (a - b - c - d) - (e - b - c - d) := by
    intro a b c d e
    abel
  exact hvec_sub _ _ _ _ _

/-- **Two-step local truncation error (`§5.6`, lines 913–919)**:
along any Hug ODE solution `(x(t), v(t))` on `[0, T]` (`f` `C⁴`, full row rank along `x(t)`),
the two-step symmetric method `\widehat{\Psi}_{2\delta} = \Psi_\delta \circ \Psi_\delta` has
local truncation error `O(\delta^3)` at all even grid times `(2j)\delta`. -/
theorem hugTwoStepRefError_bound
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 4 f) {T : ℝ} (hT : 0 ≤ T)
    {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsHugODESolutionOn f (Set.Icc 0 T) x v)
    (hrank : ∀ t ∈ Set.Icc 0 T, HasFullRowRankAt f (x t)) :
    ∃ δ₀ > 0, ∃ C₂ ≥ 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀, ∀ j : ℕ,
      ((2 * j + 2 : ℕ) : ℝ) * δ ≤ T →
        ‖hugTwoStepRefError f x v δ j‖ ≤ C₂ * δ ^ 3 := by
  obtain ⟨δ₁, M_G, hδ₁, hM_G_nonneg, hg_d_all, hg'_d_all, hg''_lip_all, hg''_cont_all,
      hG1_0, hG2_0⟩ :=
    hugTwoStep_tube_third_deriv_bound hf hT hsol hrank
  obtain ⟨M_Z, hM_Z_nonneg, hZ_deriv, hZ'_deriv, hZ''_cont, hZ''_lip_all⟩ :=
    hugODE_Z_third_deriv_bound hf hsol hrank
  refine ⟨δ₁ / 2, half_pos hδ₁, (8 * M_Z + M_G) / 6, by positivity, ?_⟩
  intro δ hδ j hjT
  have hj_nonneg0 : 0 ≤ ((2 * j : ℕ) : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.1.le
  have hj2_eq0 : (((2 * j + 2 : ℕ) : ℝ) * δ) = ((2 * j : ℕ) : ℝ) * δ + 2 * δ := by
    push_cast; ring
  generalize htⱼ : ((2 * j : ℕ) : ℝ) * δ = tⱼ at hj_nonneg0 hj2_eq0 ⊢
  have htj_mem : tⱼ ∈ Set.Icc 0 T := ⟨hj_nonneg0, by linarith [hδ.1]⟩
  have hsub_j : Set.Icc tⱼ (((2 * j + 2 : ℕ) : ℝ) * δ) ⊆ Set.Icc 0 T :=
    fun t ht ↦ ⟨hj_nonneg0.trans ht.1, ht.2.trans hjT⟩
  have hZ_taylor3 :
      ‖(x (((2 * j + 2 : ℕ) : ℝ) * δ), v (((2 * j + 2 : ℕ) : ℝ) * δ)) - (x tⱼ, v tⱼ) -
        (2 * δ) • ((1 / 2 : ℝ) • hugTwoStepVecField f (x tⱼ, v tⱼ)) -
        ((2 * δ) ^ 2 / 2) •
          ((1 / 4 : ℝ) • fderiv ℝ (hugTwoStepVecField f) (x tⱼ, v tⱼ)
            (hugTwoStepVecField f (x tⱼ, v tⱼ)))‖ ≤ (M_Z / 6) * (2 * δ) ^ 3 := by
    have hdiff_2δ : (((2 * j + 2 : ℕ) : ℝ) * δ) - tⱼ = 2 * δ := by
      rw [hj2_eq0]; ring
    have h := norm_sub_taylor3_le (by linarith [hδ.1]) hM_Z_nonneg
      (fun t ht ↦ hZ_deriv t (hsub_j ht))
      (fun t ht ↦ hZ'_deriv t (hsub_j ht))
      (hZ''_cont.mono hsub_j)
      (fun t ht ↦ hZ''_lip_all _ _ ht.1 (fun u hu ↦ hsub_j ⟨hu.1, hu.2.trans ht.2⟩))
    rwa [hdiff_2δ] at h
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) δ,
      HasDerivAt (fun τ : ℝ ↦ hugTwoStepJet0 f (τ, (x tⱼ, v tⱼ)))
        (hugTwoStepJet1 f (s, (x tⱼ, v tⱼ))) s :=
    fun s hs ↦ hg_d_all tⱼ htj_mem s ⟨hs.1, hs.2.trans hδ.2.le⟩
  have hg'_deriv : ∀ s ∈ Set.Icc (0 : ℝ) δ,
      HasDerivAt (fun τ : ℝ ↦ hugTwoStepJet1 f (τ, (x tⱼ, v tⱼ)))
        (hugTwoStepJet2 f (s, (x tⱼ, v tⱼ))) s :=
    fun s hs ↦ hg'_d_all tⱼ htj_mem s ⟨hs.1, hs.2.trans hδ.2.le⟩
  have hg''_lip : ∀ s ∈ Set.Icc (0 : ℝ) δ,
      ‖hugTwoStepJet2 f (s, (x tⱼ, v tⱼ)) - hugTwoStepJet2 f (0, (x tⱼ, v tⱼ))‖ ≤
        M_G * (s - 0) := by
    intro s hs
    simpa only [sub_zero] using hg''_lip_all tⱼ htj_mem s ⟨hs.1, hs.2.trans hδ.2.le⟩
  have hg_taylor3 :
      ‖hugTwoStepJet0 f (δ, (x tⱼ, v tⱼ)) - hugTwoStepJet0 f (0, (x tⱼ, v tⱼ)) -
        δ • hugTwoStepJet1 f (0, (x tⱼ, v tⱼ)) -
        (δ ^ 2 / 2) • hugTwoStepJet2 f (0, (x tⱼ, v tⱼ))‖ ≤ (M_G / 6) * δ ^ 3 := by
    have h := norm_sub_taylor3_le hδ.1.le hM_G_nonneg hg_deriv hg'_deriv
      ((hg''_cont_all tⱼ htj_mem).mono fun s hs ↦ ⟨hs.1, hs.2.trans hδ.2.le⟩) hg''_lip
    simpa only [sub_zero] using h
  rw [hugTwoStepRefError_taylor_split f x v δ j tⱼ htⱼ (hG1_0 tⱼ htj_mem) (hG2_0 tⱼ htj_mem)]
  calc ‖((x (((2 * j + 2 : ℕ) : ℝ) * δ), v (((2 * j + 2 : ℕ) : ℝ) * δ)) - (x tⱼ, v tⱼ) -
          (2 * δ) • ((1 / 2 : ℝ) • hugTwoStepVecField f (x tⱼ, v tⱼ)) -
          ((2 * δ) ^ 2 / 2) •
            ((1 / 4 : ℝ) • fderiv ℝ (hugTwoStepVecField f) (x tⱼ, v tⱼ)
              (hugTwoStepVecField f (x tⱼ, v tⱼ)))) -
        (hugTwoStepJet0 f (δ, (x tⱼ, v tⱼ)) - hugTwoStepJet0 f (0, (x tⱼ, v tⱼ)) -
          δ • hugTwoStepJet1 f (0, (x tⱼ, v tⱼ)) -
          (δ ^ 2 / 2) • hugTwoStepJet2 f (0, (x tⱼ, v tⱼ)))‖
      ≤ ‖(x (((2 * j + 2 : ℕ) : ℝ) * δ), v (((2 * j + 2 : ℕ) : ℝ) * δ)) - (x tⱼ, v tⱼ) -
          (2 * δ) • ((1 / 2 : ℝ) • hugTwoStepVecField f (x tⱼ, v tⱼ)) -
          ((2 * δ) ^ 2 / 2) •
            ((1 / 4 : ℝ) • fderiv ℝ (hugTwoStepVecField f) (x tⱼ, v tⱼ)
              (hugTwoStepVecField f (x tⱼ, v tⱼ)))‖ +
        ‖hugTwoStepJet0 f (δ, (x tⱼ, v tⱼ)) - hugTwoStepJet0 f (0, (x tⱼ, v tⱼ)) -
          δ • hugTwoStepJet1 f (0, (x tⱼ, v tⱼ)) -
          (δ ^ 2 / 2) • hugTwoStepJet2 f (0, (x tⱼ, v tⱼ))‖ := norm_sub_le _ _
    _ ≤ (M_Z / 6) * (2 * δ) ^ 3 + (M_G / 6) * δ ^ 3 := add_le_add hZ_taylor3 hg_taylor3
    _ = ((8 * M_Z + M_G) / 6) * δ ^ 3 := by ring

private theorem hugStep_and_hugTwoStep_lipschitz_on_tube
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf3 : ContDiff ℝ 3 f) {T : ℝ}
    {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsHugODESolutionOn f (Set.Icc 0 T) x v)
    (hrank : ∀ t ∈ Set.Icc 0 T, HasFullRowRankAt f (x t)) :
    let E := EuclideanSpace ℝ (Fin n)
    ∃ r > 0, ∃ δ_half > 0, ∃ L_G ≥ 0, ∃ L_S ≥ 0,
      ∀ δ ∈ Set.Ioo (0 : ℝ) δ_half, ∀ t ∈ Set.Icc 0 T,
        ∀ z₁ z₂ : E × E,
          z₁ ∈ Metric.closedBall (x t) (r / 8) ×ˢ Metric.closedBall (0 : E) (‖v 0‖ + 1) →
          z₂ ∈ Metric.closedBall (x t) (r / 8) ×ˢ Metric.closedBall (0 : E) (‖v 0‖ + 1) →
          ‖hugTwoStep f δ z₁ - hugTwoStep f δ z₂‖ ≤ (1 + L_G * δ) * ‖z₁ - z₂‖ ∧
          ‖hugStep f δ z₁ - hugStep f δ z₂‖ ≤ L_S * ‖z₁ - z₂‖ := by
  intro E
  have hopen : IsOpen {y | HasFullRowRankAt f y} :=
    isOpen_hasFullRowRankAt (hf3.of_le (by norm_num))
  have hx_cont : ContinuousOn x (Set.Icc 0 T) :=
    fun t ht ↦ (hsol t ht).1.continuousAt.continuousWithinAt
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    (isCompact_Icc.image_of_continuousOn hx_cont).exists_thickening_subset_open hopen
      (by rintro _ ⟨t, ht, rfl⟩; exact hrank t ht)
  let B := Metric.cthickening (r / 2) (x '' Set.Icc 0 T)
  have hB_sub : B ⊆ {y | HasFullRowRankAt f y} :=
    (Metric.cthickening_subset_thickening (δ₁ := ⟨r / 2, (half_pos hr_pos).le⟩)
      (half_lt_self hr_pos) _).trans hr_sub
  let U_tube : Set (E × E) :=
    Metric.thickening (r / 4) (x '' Set.Icc 0 T) ×ˢ Metric.ball (0 : E) (‖v 0‖ + 2)
  let K_tube : Set (E × E) :=
    Metric.cthickening (r / 8) (x '' Set.Icc 0 T) ×ˢ Metric.closedBall (0 : E) (‖v 0‖ + 1)
  have hU_open : IsOpen U_tube := Metric.isOpen_thickening.prod Metric.isOpen_ball
  have hK_compact : IsCompact K_tube :=
    (isCompact_Icc.image_of_continuousOn hx_cont).cthickening.prod
      (isCompact_closedBall 0 (‖v 0‖ + 1))
  have hK_sub_U : K_tube ⊆ U_tube := by
    intro z hz
    have hδ_lt : ((⟨r / 8, by positivity⟩ : NNReal) : ℝ) < r / 4 := by
      change r / 8 < r / 4; linarith
    refine ⟨Metric.cthickening_subset_thickening (δ₁ := (⟨r / 8, by positivity⟩ : NNReal))
      hδ_lt _ hz.1, ?_⟩
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hz.2) (by linarith)
  obtain ⟨hW₁_open, hS1_c2⟩ := isOpen_and_contDiffOn_hugStep (k := 2) hf3
  obtain ⟨hW₂_open, hG_c2⟩ := isOpen_and_contDiffOn_hugTwoStep (k := 2) hf3
  let δ₁ : ℝ := min 1 (r / (8 * (‖v 0‖ + 3)))
  have hδ₁ : 0 < δ₁ := by positivity
  have htube_W₂ : Set.Ioo (-δ₁) δ₁ ×ˢ U_tube ⊆
      {p : ℝ × (E × E) |
        HasFullRowRankAt f (hugMidpoint p.1 p.2.1 p.2.2) ∧
        HasFullRowRankAt f (hugMidpoint p.1 (hugStep f p.1 p.2).1 (hugStep f p.1 p.2).2)} := by
    intro ⟨s, y, w⟩ ⟨hs, hy, hw⟩
    have hs_abs : |s| < r / (8 * (‖v 0‖ + 3)) :=
      lt_of_lt_of_le (abs_lt.mpr hs) (min_le_right _ _)
    have hw_lt : ‖w‖ < ‖v 0‖ + 2 := by simpa [dist_zero_right] using Metric.mem_ball.mp hw
    have hsw : |s| * ‖w‖ < r / 8 := by
      have hmul : |s| * (8 * (‖v 0‖ + 3)) < r := (lt_div_iff₀ (by positivity)).mp hs_abs
      nlinarith [norm_nonneg w, norm_nonneg (v 0)]
    obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp hy
    have hmid1_B : hugMidpoint s y w ∈ B := by
      refine Metric.mem_cthickening_of_dist_le (hugMidpoint s y w) z (r / 2)
        (x '' Set.Icc 0 T) hz ?_
      calc dist (hugMidpoint s y w) z
          ≤ dist (hugMidpoint s y w) y + dist y z := dist_triangle _ _ _
        _ ≤ (|s| / 2) * ‖w‖ + r / 4 := by
            rw [hugMidpoint_def, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_div,
              Real.norm_eq_abs, show ‖(2 : ℝ)‖ = 2 by norm_num]
            gcongr
        _ ≤ r / 2 := by linarith
    have hx1_dist : dist (hugStep f s (y, w)).1 z < 3 * r / 8 := by
      calc dist (hugStep f s (y, w)).1 z
          ≤ dist (hugStep f s (y, w)).1 y + dist y z := dist_triangle _ _ _
        _ ≤ |s| * ‖w‖ + r / 4 := by
            rw [hugStep_fst_eq_tangentProj, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs]
            have hT_le : ‖tangentProj f (hugMidpoint s y w) w‖ ≤ ‖w‖ :=
              norm_tangentProj_apply_le _ _ _
            gcongr
        _ < r / 8 + r / 4 := by linarith
        _ = 3 * r / 8 := by ring
    have hv1_norm : ‖(hugStep f s (y, w)).2‖ = ‖w‖ := norm_hugStep_snd f s y w
    have hmid2_B : hugMidpoint s (hugStep f s (y, w)).1 (hugStep f s (y, w)).2 ∈ B := by
      refine Metric.mem_cthickening_of_dist_le
        (hugMidpoint s (hugStep f s (y, w)).1 (hugStep f s (y, w)).2) z (r / 2)
        (x '' Set.Icc 0 T) hz ?_
      calc dist (hugMidpoint s (hugStep f s (y, w)).1 (hugStep f s (y, w)).2) z
          ≤ dist (hugMidpoint s (hugStep f s (y, w)).1 (hugStep f s (y, w)).2)
              (hugStep f s (y, w)).1 + dist (hugStep f s (y, w)).1 z :=
            dist_triangle _ _ _
        _ ≤ (|s| / 2) * ‖w‖ + 3 * r / 8 := by
            rw [hugMidpoint_def, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_div,
              Real.norm_eq_abs, show ‖(2 : ℝ)‖ = 2 by norm_num, hv1_norm]
            gcongr
        _ ≤ r / 2 := by linarith
    exact ⟨hB_sub hmid1_B, hB_sub hmid2_B⟩
  have htube_W₁ : Set.Ioo (-δ₁) δ₁ ×ˢ U_tube ⊆
      {p : ℝ × (E × E) | HasFullRowRankAt f (hugMidpoint p.1 p.2.1 p.2.2)} :=
    fun _ hp ↦ (htube_W₂ hp).1
  let hopen_tube : IsOpen (Set.Ioo (-δ₁) δ₁ ×ˢ U_tube) := isOpen_Ioo.prod hU_open
  let S1 : ℝ × (E × E) → E × E := fun p ↦ hugStep f p.1 p.2
  let G : ℝ × (E × E) → E × E := fun p ↦ hugTwoStep f p.1 p.2
  let dG_z : ℝ × (E × E) → ((E × E) →L[ℝ] (E × E)) := fun p ↦
    (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ (E × E))
  let ddG_sz : ℝ × (E × E) → ((E × E) →L[ℝ] (E × E)) := fun p ↦
    fderiv ℝ dG_z p (1, 0)
  let dS1_z : ℝ × (E × E) → ((E × E) →L[ℝ] (E × E)) := fun p ↦
    (fderiv ℝ S1 p).comp (ContinuousLinearMap.inr ℝ ℝ (E × E))
  have hG_tube : ContDiffOn ℝ 2 G (Set.Ioo (-δ₁) δ₁ ×ˢ U_tube) := hG_c2.mono htube_W₂
  have hS1_tube : ContDiffOn ℝ 2 S1 (Set.Ioo (-δ₁) δ₁ ×ˢ U_tube) := hS1_c2.mono htube_W₁
  have hdG_c1 : ContDiffOn ℝ 1 dG_z (Set.Ioo (-δ₁) δ₁ ×ˢ U_tube) :=
    (hG_tube.fderiv_of_isOpen hopen_tube (by norm_num)).clm_comp contDiffOn_const
  have hddG_c0 : ContinuousOn ddG_sz (Set.Ioo (-δ₁) δ₁ ×ˢ U_tube) :=
    ((hdG_c1.fderiv_of_isOpen (m := 0) hopen_tube (by norm_num)).clm_apply
      contDiffOn_const).continuousOn
  have hdS1_c0 : ContinuousOn dS1_z (Set.Ioo (-δ₁) δ₁ ×ˢ U_tube) :=
    ((hS1_tube.fderiv_of_isOpen (m := 1) hopen_tube (by norm_num)).clm_comp
      contDiffOn_const).continuousOn
  let K_prod := Set.Icc (-(δ₁ / 2)) (δ₁ / 2) ×ˢ K_tube
  have hK_prod_compact : IsCompact K_prod := isCompact_Icc.prod hK_compact
  have hK_prod_sub : K_prod ⊆ Set.Ioo (-δ₁) δ₁ ×ˢ U_tube :=
    Set.prod_mono (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩) hK_sub_U
  obtain ⟨L_G0, hL_G0⟩ :=
    (hK_prod_compact.image_of_continuousOn
      (continuous_norm.comp_continuousOn (hddG_c0.mono hK_prod_sub))).bddAbove
  obtain ⟨L_S0, hL_S0⟩ :=
    (hK_prod_compact.image_of_continuousOn
      (continuous_norm.comp_continuousOn (hdS1_c0.mono hK_prod_sub))).bddAbove
  let L_G : ℝ := max L_G0 0
  let L_S : ℝ := max L_S0 0
  refine ⟨r, hr_pos, δ₁ / 2, half_pos hδ₁, L_G, le_max_right _ _, L_S, le_max_right _ _, ?_⟩
  intro δ hδ t ht z₁ z₂ hz₁ hz₂
  let C_cyl := Metric.closedBall (x t) (r / 8) ×ˢ Metric.closedBall (0 : E) (‖v 0‖ + 1)
  have hC_conv : Convex ℝ C_cyl := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hC_sub_K : C_cyl ⊆ K_tube := fun w hw ↦
    ⟨Metric.mem_cthickening_of_dist_le w.1 (x t) (r / 8) (x '' Set.Icc 0 T)
      ⟨t, ht, rfl⟩ (Metric.mem_closedBall.mp hw.1), hw.2⟩
  have hG_slice : (G ∘ fun u : E × E ↦ (δ, u)) = hugTwoStep f δ := rfl
  have hS1_slice : (S1 ∘ fun u : E × E ↦ (δ, u)) = hugStep f δ := rfl
  refine ⟨?_, ?_⟩
  · rw [← hG_slice]
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := G ∘ fun u : E × E ↦ (δ, u)) (f' := fun w : E × E ↦ dG_z (δ, w))
      (fun w hw ↦ ?_) (fun w hw ↦ ?_) hC_conv hz₂ hz₁
    · have hw_U : (δ, w) ∈ Set.Ioo (-δ₁) δ₁ ×ˢ U_tube :=
        hK_prod_sub ⟨⟨by linarith [hδ.1, hδ₁], by linarith [hδ.2]⟩, hC_sub_K hw⟩
      have hdG : DifferentiableAt ℝ G (δ, w) :=
        (hG_tube.differentiableOn (by norm_num) (δ, w) hw_U).differentiableAt
          (hopen_tube.mem_nhds hw_U)
      have hl : HasFDerivAt (fun u : E × E ↦ (δ, u)) (ContinuousLinearMap.inr ℝ ℝ (E × E)) w :=
        (hasFDerivAt_const δ w).prodMk (hasFDerivAt_id w)
      exact (hdG.hasFDerivAt.comp w hl).hasFDerivWithinAt
    · have hw_K : w ∈ K_tube := hC_sub_K hw
      have hdG_0 : dG_z (0, w) = ContinuousLinearMap.id ℝ (E × E) := by
        have hw_U0 : (0, w) ∈ Set.Ioo (-δ₁) δ₁ ×ˢ U_tube :=
          ⟨⟨by linarith, hδ₁⟩, hK_sub_U hw_K⟩
        have hdG0 : DifferentiableAt ℝ G (0, w) :=
          (hG_tube.differentiableOn (by norm_num) (0, w) hw_U0).differentiableAt
            (hopen_tube.mem_nhds hw_U0)
        have hl0 : HasFDerivAt (fun u : E × E ↦ (0, u)) (ContinuousLinearMap.inr ℝ ℝ (E × E)) w :=
          (hasFDerivAt_const (0 : ℝ) w).prodMk (hasFDerivAt_id w)
        have hcongr : (G ∘ fun u : E × E ↦ (0, u)) =ᶠ[𝓝 w] id :=
          Filter.Eventually.of_forall fun u ↦ hugTwoStep_zero f u
        dsimp only [dG_z]
        calc (fderiv ℝ G (0, w)).comp (ContinuousLinearMap.inr ℝ ℝ (E × E))
              = fderiv ℝ (G ∘ fun u : E × E ↦ (0, u)) w :=
                (hdG0.hasFDerivAt.comp w hl0).fderiv.symm
          _ = fderiv ℝ id w := hcongr.fderiv_eq
          _ = ContinuousLinearMap.id ℝ (E × E) := fderiv_id
      have hdiff_s : ‖dG_z (δ, w) - dG_z (0, w)‖ ≤ L_G * (δ - 0) := by
        have hseg_K' : ∀ s ∈ Set.Icc (0 : ℝ) δ, (s, w) ∈ K_prod := fun s hs ↦
          ⟨⟨by linarith [hs.1, hδ₁], by linarith [hs.2, hδ.2]⟩, hw_K⟩
        have hs_deriv : ∀ s ∈ Set.Icc (0 : ℝ) δ,
            HasDerivAt (fun τ : ℝ ↦ dG_z (τ, w)) (ddG_sz (s, w)) s := by
          intro s hs
          have hd_dG : DifferentiableAt ℝ dG_z (s, w) :=
            (hdG_c1.differentiableOn one_ne_zero (s, w)
              (hK_prod_sub (hseg_K' s hs))).differentiableAt
              (hopen_tube.mem_nhds (hK_prod_sub (hseg_K' s hs)))
          have hl_s : HasDerivAt (fun τ : ℝ ↦ (τ, w)) ((1 : ℝ), (0 : E × E)) s :=
            (hasDerivAt_id s).prodMk (hasDerivAt_const s w)
          dsimp only [ddG_sz]
          exact hd_dG.hasFDerivAt.comp_hasDerivAt s hl_s
        have h := norm_sub_le_of_hasDerivAt_le hδ.1.le hs_deriv
          (fun s hs ↦ le_trans (hL_G0 ⟨(s, w), hseg_K' s hs, rfl⟩) (le_max_left L_G0 0))
        exact h
      rw [hdG_0, sub_zero] at hdiff_s
      calc ‖dG_z (δ, w)‖
          = ‖ContinuousLinearMap.id ℝ (E × E) + (dG_z (δ, w) - ContinuousLinearMap.id ℝ (E × E))‖ :=
            congrArg norm (add_sub_cancel _ _).symm
        _ ≤ ‖ContinuousLinearMap.id ℝ (E × E)‖ +
              ‖dG_z (δ, w) - ContinuousLinearMap.id ℝ (E × E)‖ := norm_add_le _ _
        _ ≤ 1 + L_G * δ := by
            gcongr
            exact ContinuousLinearMap.norm_id_le
  · rw [← hS1_slice]
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := S1 ∘ fun u : E × E ↦ (δ, u)) (f' := fun w : E × E ↦ dS1_z (δ, w))
      (fun w hw ↦ ?_) (fun w hw ↦ ?_) hC_conv hz₂ hz₁
    · have hw_U : (δ, w) ∈ Set.Ioo (-δ₁) δ₁ ×ˢ U_tube :=
        hK_prod_sub ⟨⟨by linarith [hδ.1, hδ₁], by linarith [hδ.2]⟩, hC_sub_K hw⟩
      have hdS1 : DifferentiableAt ℝ S1 (δ, w) :=
        (hS1_tube.differentiableOn (by norm_num) (δ, w) hw_U).differentiableAt
          (hopen_tube.mem_nhds hw_U)
      have hl : HasFDerivAt (fun u : E × E ↦ (δ, u)) (ContinuousLinearMap.inr ℝ ℝ (E × E)) w :=
        (hasFDerivAt_const δ w).prodMk (hasFDerivAt_id w)
      exact (hdS1.hasFDerivAt.comp w hl).hasFDerivWithinAt
    · exact le_trans (hL_S0 ⟨(δ, w), ⟨⟨by linarith [hδ.1, hδ₁], by linarith [hδ.2]⟩,
        hC_sub_K hw⟩, rfl⟩) (le_max_left L_S0 0)

/-- **Theorem 6 (`\label{th:convergence}`, second-order supraconvergence, quantitative form)**:
for any `C⁴` constraint map `f`, any Hug ODE solution `(x(t), v(t))` on `[0, T]` with
`HasFullRowRankAt f (x(t))`, and the discrete Hug iterates `(x_k, v_k) = hugIter f δ (x 0, v 0) k`,
there exist `δ₀ > 0` and `C ≥ 0` (depending only on `f, x, v, T`) such that for all `0 < δ < δ₀`
and all `k` with `k δ ≤ T`,
`‖x_k - x(kδ)‖ ≤ C δ²` and `‖v_k - (v_∥(kδ) + (-1)^k v_⊥(kδ))‖ ≤ C δ²`. -/
theorem hug_supraconvergence
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 4 f) {T : ℝ} (hT : 0 ≤ T)
    {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsHugODESolutionOn f (Set.Icc 0 T) x v)
    (hrank : ∀ t ∈ Set.Icc 0 T, HasFullRowRankAt f (x t)) :
    ∃ δ₀ > 0, ∃ C ≥ 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀, ∀ k : ℕ,
      (k : ℝ) * δ ≤ T →
        ‖hugPos f δ (x 0) (v 0) k - x ((k : ℝ) * δ)‖ ≤ C * δ ^ 2 ∧
        ‖hugVel f δ (x 0) (v 0) k -
          hugRefVel f (x ((k : ℝ) * δ)) (v ((k : ℝ) * δ)) k‖ ≤ C * δ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hf3 : ContDiff ℝ 3 f := hf.of_le (by norm_num)
  have hv_norm : ∀ t ∈ Set.Icc 0 T, ‖v t‖ = ‖v 0‖ := fun t ht ↦
    norm_hugODESolution_eq_initial (convex_Icc 0 T) Set.Subset.rfl hsol hrank ⟨le_rfl, hT⟩ ht
  obtain ⟨δ_1step, hδ_1step, C₁, hC₁, h1step⟩ := hugTruncationError_bound hf3 hT hsol hrank
  obtain ⟨δ_2step, hδ_2step, C₂, hC₂, h2step⟩ := hugTwoStepRefError_bound hf hT hsol hrank
  obtain ⟨r, hr_pos, δ_half, hδ_half_pos, L_G, hL_G_nonneg, L_S, hL_S_nonneg, hlip_tube⟩ :=
    hugStep_and_hugTwoStep_lipschitz_on_tube hf3 hsol hrank
  have hG_lip : ∀ δ ∈ Set.Ioo (0 : ℝ) δ_half, ∀ t ∈ Set.Icc 0 T,
      ∀ z₁ z₂ : E × E,
        z₁ ∈ Metric.closedBall (x t) (r / 8) ×ˢ Metric.closedBall (0 : E) (‖v 0‖ + 1) →
        z₂ ∈ Metric.closedBall (x t) (r / 8) ×ˢ Metric.closedBall (0 : E) (‖v 0‖ + 1) →
        ‖hugTwoStep f δ z₁ - hugTwoStep f δ z₂‖ ≤ (1 + L_G * δ) * ‖z₁ - z₂‖ :=
    fun δ hδ t ht z₁ z₂ hz₁ hz₂ ↦ (hlip_tube δ hδ t ht z₁ z₂ hz₁ hz₂).1
  have hS1_lip : ∀ δ ∈ Set.Ioo (0 : ℝ) δ_half, ∀ t ∈ Set.Icc 0 T,
      ∀ z₁ z₂ : E × E,
        z₁ ∈ Metric.closedBall (x t) (r / 8) ×ˢ Metric.closedBall (0 : E) (‖v 0‖ + 1) →
        z₂ ∈ Metric.closedBall (x t) (r / 8) ×ˢ Metric.closedBall (0 : E) (‖v 0‖ + 1) →
        ‖hugStep f δ z₁ - hugStep f δ z₂‖ ≤ L_S * ‖z₁ - z₂‖ :=
    fun δ hδ t ht z₁ z₂ hz₁ hz₂ ↦ (hlip_tube δ hδ t ht z₁ z₂ hz₁ hz₂).2
  -- Choose `δ₀ > 0` small enough that even-step Gronwall bound stays inside `min (r / 8) 1`.
  let C_even : ℝ := (C₂ * T / 2) * Real.exp (L_G * T / 2)
  have hC_even_nonneg : 0 ≤ C_even := by positivity
  let bound_rad : ℝ := min (r / 8) 1
  have hbound_rad : 0 < bound_rad := by positivity
  let δ_rad : ℝ := Real.sqrt (bound_rad / (C_even + 1))
  have hδ_rad : 0 < δ_rad := Real.sqrt_pos.mpr (by positivity)
  let δ₀ : ℝ := min (min δ_1step δ_2step) (min δ_half δ_rad)
  have hδ₀ : 0 < δ₀ := by positivity
  let C : ℝ := max C_even (L_S * C_even + C₁)
  refine ⟨δ₀, hδ₀, C, le_trans hC_even_nonneg (le_max_left _ _), ?_⟩
  intro δ hδ
  have hδ_1 : δ ∈ Set.Ioo (0 : ℝ) δ_1step :=
    ⟨hδ.1, lt_of_lt_of_le hδ.2 ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hδ_2 : δ ∈ Set.Ioo (0 : ℝ) δ_2step :=
    ⟨hδ.1, lt_of_lt_of_le hδ.2 ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hδ_half : δ ∈ Set.Ioo (0 : ℝ) δ_half :=
    ⟨hδ.1, lt_of_lt_of_le hδ.2 ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hδ_sq_rad : C_even * δ ^ 2 ≤ bound_rad := by
    have hδ_lt : δ < δ_rad := lt_of_lt_of_le hδ.2 ((min_le_right _ _).trans (min_le_right _ _))
    have hsq : δ ^ 2 ≤ bound_rad / (C_even + 1) := by
      calc δ ^ 2 ≤ δ_rad ^ 2 := sq_le_sq' (by linarith [hδ.1, hδ_rad]) hδ_lt.le
        _ = bound_rad / (C_even + 1) := Real.sq_sqrt (by positivity)
    have hmul : δ ^ 2 * (C_even + 1) ≤ bound_rad := (le_div_iff₀ (by positivity)).mp hsq
    nlinarith [sq_nonneg δ]
  -- Even-step Gronwall envelope `B_even j = C₂ δ³ j exp(L_G δ j) ≤ C_even δ²`.
  let B_even : ℕ → ℝ := fun j ↦
    (C₂ * δ ^ 3) * (j : ℝ) * Real.exp ((L_G * δ) * (j : ℝ))
  have hB_even_le : ∀ j : ℕ, ((2 * j : ℕ) : ℝ) * δ ≤ T → B_even j ≤ C_even * δ ^ 2 := by
    intro j hjT
    have hj_half : (j : ℝ) * δ ≤ T / 2 := by
      have : ((2 * j : ℕ) : ℝ) = 2 * (j : ℝ) := by push_cast; ring
      rw [this] at hjT
      linarith
    have hexp : Real.exp ((L_G * δ) * (j : ℝ)) ≤ Real.exp (L_G * T / 2) := by
      apply Real.exp_le_exp.mpr
      have : (L_G * δ) * (j : ℝ) = L_G * ((j : ℝ) * δ) := by ring
      rw [this]
      nlinarith
    calc B_even j
        = (C₂ * ((j : ℝ) * δ) * Real.exp ((L_G * δ) * (j : ℝ))) * δ ^ 2 := by
            dsimp only [B_even]; ring
      _ ≤ (C₂ * (T / 2) * Real.exp (L_G * T / 2)) * δ ^ 2 := by
            gcongr
      _ = C_even * δ ^ 2 := by dsimp only [C_even]; ring
  have heven_err : ∀ j : ℕ, ((2 * j : ℕ) : ℝ) * δ ≤ T →
      ‖hugIter f δ (x 0) (v 0) (2 * j) - hugRefGrid f x v δ (2 * j)‖ ≤ B_even j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [hugIter_def, hugRefGrid_zero, B_even]
    | succ j ih =>
      intro hj2T
      have hjT : ((2 * j : ℕ) : ℝ) * δ ≤ T := by
        have : ((2 * j : ℕ) : ℝ) ≤ ((2 * (j + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ 2
        nlinarith [hδ.1]
      have hih : ‖hugIter f δ (x 0) (v 0) (2 * j) - hugRefGrid f x v δ (2 * j)‖ ≤ B_even j :=
        ih hjT
      have hih_rad : ‖hugIter f δ (x 0) (v 0) (2 * j) - hugRefGrid f x v δ (2 * j)‖ ≤ bound_rad :=
        hih.trans ((hB_even_le j hjT).trans hδ_sq_rad)
      have htj_mem : ((2 * j : ℕ) : ℝ) * δ ∈ Set.Icc 0 T :=
        ⟨mul_nonneg (Nat.cast_nonneg _) hδ.1.le, hjT⟩
      have hgrid_even : hugRefGrid f x v δ (2 * j) =
          (x (((2 * j : ℕ) : ℝ) * δ), v (((2 * j : ℕ) : ℝ) * δ)) :=
        hugRefGrid_even f x v δ (even_two_mul j)
      have hz_mem : hugIter f δ (x 0) (v 0) (2 * j) ∈
          Metric.closedBall (x (((2 * j : ℕ) : ℝ) * δ)) (r / 8) ×ˢ
            Metric.closedBall (0 : E) (‖v 0‖ + 1) := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_eq_norm]
          calc ‖(hugIter f δ (x 0) (v 0) (2 * j)).1 - x (((2 * j : ℕ) : ℝ) * δ)‖
              = ‖(hugIter f δ (x 0) (v 0) (2 * j) - hugRefGrid f x v δ (2 * j)).1‖ := by
                  rw [hgrid_even]; rfl
            _ ≤ ‖hugIter f δ (x 0) (v 0) (2 * j) - hugRefGrid f x v δ (2 * j)‖ := norm_fst_le _
            _ ≤ bound_rad := hih_rad
            _ ≤ r / 8 := min_le_left _ _
        · rw [Metric.mem_closedBall, dist_zero_right]
          calc ‖(hugIter f δ (x 0) (v 0) (2 * j)).2‖
              = ‖v (((2 * j : ℕ) : ℝ) * δ) +
                  ((hugIter f δ (x 0) (v 0) (2 * j)).2 - v (((2 * j : ℕ) : ℝ) * δ))‖ := by
                  congr 1; abel
            _ ≤ ‖v (((2 * j : ℕ) : ℝ) * δ)‖ +
                  ‖(hugIter f δ (x 0) (v 0) (2 * j)).2 - v (((2 * j : ℕ) : ℝ) * δ)‖ :=
                  norm_add_le _ _
            _ ≤ ‖v 0‖ + ‖hugIter f δ (x 0) (v 0) (2 * j) - hugRefGrid f x v δ (2 * j)‖ := by
                  rw [hv_norm _ htj_mem, hgrid_even]
                  gcongr
                  exact norm_snd_le (hugIter f δ (x 0) (v 0) (2 * j) -
                    (x (((2 * j : ℕ) : ℝ) * δ), v (((2 * j : ℕ) : ℝ) * δ)))
            _ ≤ ‖v 0‖ + bound_rad := by gcongr
            _ ≤ ‖v 0‖ + 1 := by linarith [min_le_right (r / 8) (1 : ℝ)]
      have hZ_mem : hugRefGrid f x v δ (2 * j) ∈
          Metric.closedBall (x (((2 * j : ℕ) : ℝ) * δ)) (r / 8) ×ˢ
            Metric.closedBall (0 : E) (‖v 0‖ + 1) := by
        rw [hgrid_even]
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_self]; positivity
        · rw [Metric.mem_closedBall, dist_zero_right, hv_norm _ htj_mem]; linarith
      have hiter_two : hugIter f δ (x 0) (v 0) (2 * (j + 1)) =
          hugTwoStep f δ (hugIter f δ (x 0) (v 0) (2 * j)) := by
        have hidx : 2 * (j + 1) = (2 * j + 1) + 1 := by ring
        rw [hidx, hugIter_def, hugIter_def, hugTwoStep_def,
          Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hsplit : hugIter f δ (x 0) (v 0) (2 * (j + 1)) - hugRefGrid f x v δ (2 * (j + 1)) =
          (hugTwoStep f δ (hugIter f δ (x 0) (v 0) (2 * j)) -
            hugTwoStep f δ (hugRefGrid f x v δ (2 * j))) - hugTwoStepRefError f x v δ j := by
        have hidx : 2 * (j + 1) = 2 * j + 2 := by ring
        rw [hiter_two, hidx, hugTwoStepRefError_def]
        abel
      have hlip_step := hG_lip δ hδ_half (((2 * j : ℕ) : ℝ) * δ) htj_mem
        (hugIter f δ (x 0) (v 0) (2 * j)) (hugRefGrid f x v δ (2 * j)) hz_mem hZ_mem
      have hloc_step := h2step δ hδ_2 j (by
        have hidx : ((2 * j + 2 : ℕ) : ℝ) = ((2 * (j + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by ring : 2 * j + 2 = 2 * (j + 1))
        rw [hidx]
        exact hj2T)
      have ha_nonneg : 0 ≤ L_G * δ := mul_nonneg hL_G_nonneg hδ.1.le
      have hb_nonneg : 0 ≤ C₂ * δ ^ 3 := mul_nonneg hC₂ (pow_nonneg hδ.1.le 3)
      have h1_le_exp : 1 + L_G * δ ≤ Real.exp (L_G * δ) := by
        linarith [Real.add_one_le_exp (L_G * δ)]
      calc ‖hugIter f δ (x 0) (v 0) (2 * (j + 1)) - hugRefGrid f x v δ (2 * (j + 1))‖
          ≤ ‖hugTwoStep f δ (hugIter f δ (x 0) (v 0) (2 * j)) -
              hugTwoStep f δ (hugRefGrid f x v δ (2 * j))‖ + ‖hugTwoStepRefError f x v δ j‖ := by
              rw [hsplit]; exact norm_sub_le _ _
        _ ≤ (1 + L_G * δ) * ‖hugIter f δ (x 0) (v 0) (2 * j) - hugRefGrid f x v δ (2 * j)‖ +
              C₂ * δ ^ 3 := add_le_add hlip_step hloc_step
        _ ≤ (1 + L_G * δ) * B_even j + C₂ * δ ^ 3 := by gcongr
        _ ≤ Real.exp (L_G * δ) * B_even j +
              C₂ * δ ^ 3 * Real.exp ((L_G * δ) * ((j + 1 : ℕ) : ℝ)) := by
              have hexp_ge1 : 1 ≤ Real.exp ((L_G * δ) * ((j + 1 : ℕ) : ℝ)) :=
                Real.one_le_exp (by positivity)
              have hB_nonneg : 0 ≤ B_even j := by dsimp only [B_even]; positivity
              nlinarith
        _ = B_even (j + 1) := by
              dsimp only [B_even]
              push_cast
              have hexp_mul : Real.exp (L_G * δ) * Real.exp ((L_G * δ) * (j : ℝ)) =
                  Real.exp ((L_G * δ) * ((j : ℝ) + 1)) := by
                rw [← Real.exp_add]
                congr 1; ring
              calc Real.exp (L_G * δ) * ((C₂ * δ ^ 3) * (j : ℝ) * Real.exp ((L_G * δ) * (j : ℝ))) +
                    C₂ * δ ^ 3 * Real.exp ((L_G * δ) * ((j : ℝ) + 1))
                  = (C₂ * δ ^ 3) * (j : ℝ) *
                      (Real.exp (L_G * δ) * Real.exp ((L_G * δ) * (j : ℝ))) +
                    C₂ * δ ^ 3 * Real.exp ((L_G * δ) * ((j : ℝ) + 1)) := by ring
                _ = (C₂ * δ ^ 3) * ((j : ℝ) + 1) * Real.exp ((L_G * δ) * ((j : ℝ) + 1)) := by
                      rw [hexp_mul]; ring
  have hcombined_err : ∀ k : ℕ, (k : ℝ) * δ ≤ T →
      ‖hugIter f δ (x 0) (v 0) k - hugRefGrid f x v δ k‖ ≤ C * δ ^ 2 := by
    intro k hkT
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have h2j : j + j = 2 * j := by omega
      rw [h2j] at hkT ⊢
      exact (heven_err j hkT).trans ((hB_even_le j hkT).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg δ)))
    · have hjT : ((2 * j : ℕ) : ℝ) * δ ≤ T := by
        have : ((2 * j : ℕ) : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (2 * j)
        nlinarith [hδ.1]
      have htj_mem : ((2 * j : ℕ) : ℝ) * δ ∈ Set.Icc 0 T :=
        ⟨mul_nonneg (Nat.cast_nonneg _) hδ.1.le, hjT⟩
      have hgrid_even : hugRefGrid f x v δ (2 * j) =
          (x (((2 * j : ℕ) : ℝ) * δ), v (((2 * j : ℕ) : ℝ) * δ)) :=
        hugRefGrid_even f x v δ (even_two_mul j)
      have hev_bound : ‖hugIter f δ (x 0) (v 0) (2 * j) - hugRefGrid f x v δ (2 * j)‖ ≤
          C_even * δ ^ 2 :=
        (heven_err j hjT).trans (hB_even_le j hjT)
      have hih_rad : ‖hugIter f δ (x 0) (v 0) (2 * j) - hugRefGrid f x v δ (2 * j)‖ ≤ bound_rad :=
        hev_bound.trans hδ_sq_rad
      have hz_mem : hugIter f δ (x 0) (v 0) (2 * j) ∈
          Metric.closedBall (x (((2 * j : ℕ) : ℝ) * δ)) (r / 8) ×ˢ
            Metric.closedBall (0 : E) (‖v 0‖ + 1) := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_eq_norm]
          calc ‖(hugIter f δ (x 0) (v 0) (2 * j)).1 - x (((2 * j : ℕ) : ℝ) * δ)‖
              = ‖(hugIter f δ (x 0) (v 0) (2 * j) - hugRefGrid f x v δ (2 * j)).1‖ := by
                  rw [hgrid_even]; rfl
            _ ≤ ‖hugIter f δ (x 0) (v 0) (2 * j) - hugRefGrid f x v δ (2 * j)‖ := norm_fst_le _
            _ ≤ bound_rad := hih_rad
            _ ≤ r / 8 := min_le_left _ _
        · rw [Metric.mem_closedBall, dist_zero_right]
          calc ‖(hugIter f δ (x 0) (v 0) (2 * j)).2‖
              = ‖v (((2 * j : ℕ) : ℝ) * δ) +
                  ((hugIter f δ (x 0) (v 0) (2 * j)).2 - v (((2 * j : ℕ) : ℝ) * δ))‖ := by
                  congr 1; abel
            _ ≤ ‖v (((2 * j : ℕ) : ℝ) * δ)‖ +
                  ‖(hugIter f δ (x 0) (v 0) (2 * j)).2 - v (((2 * j : ℕ) : ℝ) * δ)‖ :=
                  norm_add_le _ _
            _ ≤ ‖v 0‖ + ‖hugIter f δ (x 0) (v 0) (2 * j) - hugRefGrid f x v δ (2 * j)‖ := by
                  rw [hv_norm _ htj_mem, hgrid_even]
                  gcongr
                  exact norm_snd_le (hugIter f δ (x 0) (v 0) (2 * j) -
                    (x (((2 * j : ℕ) : ℝ) * δ), v (((2 * j : ℕ) : ℝ) * δ)))
            _ ≤ ‖v 0‖ + bound_rad := by gcongr
            _ ≤ ‖v 0‖ + 1 := by linarith [min_le_right (r / 8) (1 : ℝ)]
      have hZ_mem : hugRefGrid f x v δ (2 * j) ∈
          Metric.closedBall (x (((2 * j : ℕ) : ℝ) * δ)) (r / 8) ×ˢ
            Metric.closedBall (0 : E) (‖v 0‖ + 1) := by
        rw [hgrid_even]
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_self]; positivity
        · rw [Metric.mem_closedBall, dist_zero_right, hv_norm _ htj_mem]; linarith
      have hsplit_odd : hugIter f δ (x 0) (v 0) (2 * j + 1) - hugRefGrid f x v δ (2 * j + 1) =
          (hugStep f δ (hugIter f δ (x 0) (v 0) (2 * j)) -
            hugStep f δ (hugRefGrid f x v δ (2 * j))) -
          (hugPosTruncationError f x v δ (2 * j), hugVelTruncationError f x v δ (2 * j)) := by
        have hstep_iter : hugIter f δ (x 0) (v 0) (2 * j + 1) =
            hugStep f δ (hugIter f δ (x 0) (v 0) (2 * j)) := by
          rw [hugIter_succ]; rfl
        rw [hstep_iter, ← hugRefGrid_succ_sub_hugStep]
        abel
      have hS_lip := hS1_lip δ hδ_half (((2 * j : ℕ) : ℝ) * δ) htj_mem
        (hugIter f δ (x 0) (v 0) (2 * j)) (hugRefGrid f x v δ (2 * j)) hz_mem hZ_mem
      obtain ⟨hσ_2j, hτ_2j⟩ := h1step δ hδ_1 (2 * j) hkT
      have herr_pair : ‖(hugPosTruncationError f x v δ (2 * j),
          hugVelTruncationError f x v δ (2 * j))‖ ≤ C₁ * δ ^ 2 := by
        rw [Prod.norm_def]
        exact max_le hσ_2j hτ_2j
      calc ‖hugIter f δ (x 0) (v 0) (2 * j + 1) - hugRefGrid f x v δ (2 * j + 1)‖
          ≤ ‖hugStep f δ (hugIter f δ (x 0) (v 0) (2 * j)) -
              hugStep f δ (hugRefGrid f x v δ (2 * j))‖ +
            ‖(hugPosTruncationError f x v δ (2 * j),
              hugVelTruncationError f x v δ (2 * j))‖ := by
              rw [hsplit_odd]; exact norm_sub_le _ _
        _ ≤ L_S * ‖hugIter f δ (x 0) (v 0) (2 * j) - hugRefGrid f x v δ (2 * j)‖ +
              C₁ * δ ^ 2 := add_le_add hS_lip herr_pair
        _ ≤ L_S * (C_even * δ ^ 2) + C₁ * δ ^ 2 := by gcongr
        _ = (L_S * C_even + C₁) * δ ^ 2 := by ring
        _ ≤ C * δ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg δ)
  intro k hkT
  have hk := hcombined_err k hkT
  refine ⟨?_, ?_⟩
  · calc ‖hugPos f δ (x 0) (v 0) k - x ((k : ℝ) * δ)‖
        = ‖(hugIter f δ (x 0) (v 0) k - hugRefGrid f x v δ k).1‖ := rfl
      _ ≤ ‖hugIter f δ (x 0) (v 0) k - hugRefGrid f x v δ k‖ := norm_fst_le _
      _ ≤ C * δ ^ 2 := hk
  · calc ‖hugVel f δ (x 0) (v 0) k - hugRefVel f (x ((k : ℝ) * δ)) (v ((k : ℝ) * δ)) k‖
        = ‖(hugIter f δ (x 0) (v 0) k - hugRefGrid f x v δ k).2‖ := rfl
      _ ≤ ‖hugIter f δ (x 0) (v 0) k - hugRefGrid f x v δ k‖ := norm_snd_le _
      _ ≤ C * δ ^ 2 := hk

/-- **Theorem 6 (`\label{th:convergence}`, asymptotic `IsBigO` form, §5.6)**:
along the filter of pairs `(δ, k)` with `δ → 0⁺` and `k δ ≤ T`, the global discretization error
`(x_k - x(kδ), v_k - (v_∥(kδ) + (-1)^k v_⊥(kδ)))` is `O(δ²)`. -/
theorem hug_supraconvergence_isBigO
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 4 f) {T : ℝ} (hT : 0 ≤ T)
    {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsHugODESolutionOn f (Set.Icc 0 T) x v)
    (hrank : ∀ t ∈ Set.Icc 0 T, HasFullRowRankAt f (x t)) :
    IsBigO
      (comap Prod.fst (𝓝[>] (0 : ℝ)) ⊓ 𝓟 {p : ℝ × ℕ | (p.2 : ℝ) * p.1 ≤ T})
      (fun p : ℝ × ℕ ↦
        (hugPos f p.1 (x 0) (v 0) p.2 - x ((p.2 : ℝ) * p.1),
         hugVel f p.1 (x 0) (v 0) p.2 -
           hugRefVel f (x ((p.2 : ℝ) * p.1)) (v ((p.2 : ℝ) * p.1)) p.2))
      (fun p : ℝ × ℕ ↦ p.1 ^ 2) := by
  obtain ⟨δ₀, hδ₀, C, hC, hbound⟩ := hug_supraconvergence hf hT hsol hrank
  refine IsBigO.of_bound C ?_
  rw [eventually_inf_principal]
  have hev : ∀ᶠ p : ℝ × ℕ in comap Prod.fst (𝓝[>] (0 : ℝ)), p.1 ∈ Set.Ioo (0 : ℝ) δ₀ :=
    eventually_comap.mpr
      (Filter.Eventually.mono (Ioo_mem_nhdsGT hδ₀) fun δ hδ p hp ↦ hp ▸ hδ)
  refine hev.mono fun p hp hkT ↦ ?_
  obtain ⟨hx_err, hv_err⟩ := hbound p.1 hp p.2 hkT
  rw [Prod.norm_def, Real.norm_of_nonneg (sq_nonneg p.1)]
  exact max_le hx_err hv_err

end HugTwoStepConsistencyAndConvergence

end Papers.arxiv_2502_10199
