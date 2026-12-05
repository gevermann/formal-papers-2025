module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zineb Sabbagh, Ahmad Z. Fino, Mokhtar
   Kirane, "The Fujita exponent for a heat equation with mixed local and nonlocal nonlinearities
   on the Heisenberg group", arXiv:2507.16411, https://arxiv.org/abs/2507.16411. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_16411/README.md.
-/

public import Papers.arxiv_2507_16411.HorizontalIntegration
public import Papers.arxiv_2507_16411.MildSolution

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weak Formulation of Mild Solutions

Space-time weak formulation of continuous mild solutions of `arXiv:2507.16411` (`\eqref{1}`,
Section 4 line 643) on $[0, T] \times \mathbf{H}_n$, reusing horizontal integration by parts for
$\Delta_{\mathbf{H}}$ from `Papers.arxiv_2507_16411.HorizontalIntegration`.

## Main declarations

* `Papers.arxiv_2507_16411.IsSpaceTimeTestFunOn`,
  `Papers.arxiv_2507_16411.IsWeakSolutionOn`,
  `Papers.arxiv_2507_16411.weak_formulation_of_isMildSolutionOn`.

## Source correspondence

Source file: `FK22072025.tex` (`arXiv:2507.16411`):
* Section 1 (`\eqref{1}`, lines 122–130) & Section 4 (line 643): space-time weak formulation.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2507_16411

open HeisenbergGroupN HeisenbergMixedHeat

/-! ### Weak Formulation of Mild Solutions -/

section WeakFormulation

private abbrev ProdSpace (n : ℕ) := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ

private instance instSigmaFiniteVolume (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) := haarMeasure_eq_volume ▸ inferInstance

private instance instIsHaarMeasureVolume (n : ℕ) :
    (volume : Measure (HeisenbergGroupN n)).IsHaarMeasure := haarMeasure_eq_volume ▸ inferInstance

private theorem abs_zeroAtInfty_le_norm {n : ℕ} (g : C₀(HeisenbergGroupN n, ℝ))
    (η : HeisenbergGroupN n) : |g η| ≤ ‖g‖ :=
  (ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := g)).symm ▸
    by simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm g.toBCF η

private theorem continuous_heisenbergMk {n : ℕ} {fx fy : ℝ → EuclideanSpace ℝ (Fin n)} {fτ : ℝ → ℝ}
    (hfx : Continuous fx) (hfy : Continuous fy) (hfτ : Continuous fτ) :
    Continuous (fun a : ℝ ↦ (⟨fx a, fy a, fτ a⟩ : HeisenbergGroupN n)) :=
  homeomorphProd.isEmbedding.continuous_iff.mpr (hfx.prodMk (hfy.prodMk hfτ))

private theorem continuous_of_contDiff_prodSpace {n : ℕ} {m : WithTop ℕ∞}
    {f : HeisenbergGroupN n → ℝ} (hf : ContDiff ℝ m (f ∘ equivProd.symm)) : Continuous f :=
  (show f = (f ∘ equivProd.symm) ∘ homeomorphProd from funext fun η ↦ by simp) ▸
    hf.continuous.comp homeomorphProd.continuous

private theorem hasCompactSupport_of_koranyiBound {n : ℕ} {f : HeisenbergGroupN n → ℝ} {R : ℝ}
    (hR : ∀ η : HeisenbergGroupN n, R < koranyiNorm η → f η = 0) :
    HasCompactSupport f ∧ tsupport f ⊆ closedBall 1 (max R 0) := by
  have hsub : Function.support f ⊆ closedBall 1 (max R 0) := fun η hη ↦ by
    rw [Function.mem_support] at hη; by_contra hnot
    exact hη (hR η ((le_max_left R 0).trans_lt
      (by simpa [mem_closedBall, dist_eq, inv_one, one_mul, not_le] using hnot)))
  exact ⟨HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall_one (n := n) (max R 0)) hsub, closure_minimal hsub isClosed_closedBall⟩

private theorem integrable_of_compact_bound {n : ℕ} {K : Set (HeisenbergGroupN n)}
    (hK_comp : IsCompact K) (hK_fin : volume K < ⊤) {f : HeisenbergGroupN n → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (C : ℝ)
    (h_in : ∀ η ∈ K, |f η| ≤ C) (h_out : ∀ η ∉ K, f η = 0) : Integrable f := by
  refine ((integrableOn_const (hs := hK_fin.ne)).integrable_indicator hK_comp.measurableSet).mono'
    hf_meas (Eventually.of_forall fun η ↦ ?_)
  by_cases hη : η ∈ K
  · rw [Set.indicator_of_mem hη, Real.norm_eq_abs]; exact h_in η hη
  · rw [Set.indicator_of_notMem hη, h_out η hη, norm_zero]

private theorem integrable_mul_of_compact_support {n : ℕ} {f g : HeisenbergGroupN n → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Integrable (fun η ↦ f η * g η) := by
  obtain ⟨Cf, hCf⟩ := hg_supp.exists_bound_of_continuousOn hf_cont.continuousOn
  obtain ⟨Cg, hCg⟩ := hg_cont.bounded_above_of_compact_support hg_supp
  refine integrable_of_compact_bound hg_supp hg_supp.measure_lt_top
    (hf_cont.mul hg_cont).aestronglyMeasurable (max Cf 0 * max Cg 0) (fun η hη ↦ ?_)
    (fun η hη ↦ by rw [image_eq_zero_of_notMem_tsupport hη, mul_zero])
  rw [abs_mul]; exact mul_le_mul
    ((by simpa [Real.norm_eq_abs] using hCf η hη : |f η| ≤ Cf).trans (le_max_left _ _))
    ((by simpa [Real.norm_eq_abs] using hCg η : |g η| ≤ Cg).trans (le_max_left _ _))
    (abs_nonneg _) (le_max_right _ _)

private noncomputable abbrev vecX {n : ℕ} (j : Fin n) (p : ProdSpace n) : ProdSpace n :=
  (EuclideanSpace.single j 1, 0, -2 * p.2.1 j)

private noncomputable abbrev vecY {n : ℕ} (j : Fin n) (p : ProdSpace n) : ProdSpace n :=
  (0, EuclideanSpace.single j 1, 2 * p.1 j)

private theorem contDiff_vecX {n : ℕ} (j : Fin n) : ContDiff ℝ 1 (vecX (n := n) j) :=
  contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.mul
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
      (contDiff_fst.comp contDiff_snd))))

private theorem contDiff_vecY {n : ℕ} (j : Fin n) : ContDiff ℝ 1 (vecY (n := n) j) :=
  contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.mul
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp contDiff_fst)))

private theorem contDiff_fderiv_vec {n : ℕ} {m : WithTop ℕ∞} {f : HeisenbergGroupN n → ℝ}
    (hf : ContDiff ℝ (m + 1) (f ∘ equivProd.symm)) {v : ProdSpace n → ProdSpace n}
    (hv : ContDiff ℝ m v) :
    ContDiff ℝ m (fun p : ProdSpace n ↦ fderiv ℝ (f ∘ equivProd.symm) p (v p)) :=
  (hf.fderiv_right le_rfl).clm_apply hv

private theorem leftFieldX_apply_fderiv {n : ℕ} (j : Fin n) {g : HeisenbergGroupN n → ℝ}
    (hg : ContDiff ℝ 1 (g ∘ equivProd.symm)) (η : HeisenbergGroupN n) :
    leftFieldX j g η = fderiv ℝ (g ∘ equivProd.symm) (equivProd η) (vecX j (equivProd η)) := by
  have hd := (hg.contDiffAt (x := equivProd η)).differentiableAt one_ne_zero
  rw [leftFieldX_eq_fderiv j hd, centralDeriv_eq_fderiv hd,
    show vecX j (equivProd η) =
      (EuclideanSpace.single j 1, 0, 0) + (-2 * η.y j) • ((0, 0, 1) : ProdSpace n) by
        ext <;> simp,
    map_add, map_smul, smul_eq_mul]; ring

private theorem leftFieldY_apply_fderiv {n : ℕ} (j : Fin n) {g : HeisenbergGroupN n → ℝ}
    (hg : ContDiff ℝ 1 (g ∘ equivProd.symm)) (η : HeisenbergGroupN n) :
    leftFieldY j g η = fderiv ℝ (g ∘ equivProd.symm) (equivProd η) (vecY j (equivProd η)) := by
  have hd := (hg.contDiffAt (x := equivProd η)).differentiableAt one_ne_zero
  rw [leftFieldY_eq_fderiv j hd, centralDeriv_eq_fderiv hd,
    show vecY j (equivProd η) =
      (0, EuclideanSpace.single j 1, 0) + (2 * η.x j) • ((0, 0, 1) : ProdSpace n) by
        ext <;> simp,
    map_add, map_smul, smul_eq_mul]

private theorem continuousOn_eval_zeroAtInfty {n : ℕ} {α : Type*} [TopologicalSpace α]
    {s : Set α} {F : α → C₀(HeisenbergGroupN n, ℝ)} (hF : ContinuousOn F s)
    (η : HeisenbergGroupN n) : ContinuousOn (fun a ↦ F a η) s :=
  (zeroAtInftyEvalCLM n η).continuous.comp_continuousOn hF

private theorem contDiff_leftFieldX {n : ℕ} (j : Fin n) {f : HeisenbergGroupN n → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ equivProd.symm)) :
    ContDiff ℝ 1 ((leftFieldX j f) ∘ equivProd.symm) :=
  (funext fun p ↦ by rw [Function.comp_apply, leftFieldX_apply_fderiv j (hf.of_le one_le_two),
    equivProd.apply_symm_apply] : (leftFieldX j f) ∘ equivProd.symm = _) ▸
    contDiff_fderiv_vec (m := 1) hf (contDiff_vecX j)

private theorem contDiff_leftFieldY {n : ℕ} (j : Fin n) {f : HeisenbergGroupN n → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ equivProd.symm)) :
    ContDiff ℝ 1 ((leftFieldY j f) ∘ equivProd.symm) :=
  (funext fun p ↦ by rw [Function.comp_apply, leftFieldY_apply_fderiv j (hf.of_le one_le_two),
    equivProd.apply_symm_apply] : (leftFieldY j f) ∘ equivProd.symm = _) ▸
    contDiff_fderiv_vec (m := 1) hf (contDiff_vecY j)

private theorem continuous_leftFieldX_sq {n : ℕ} (j : Fin n) {f : HeisenbergGroupN n → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ equivProd.symm)) : Continuous (leftFieldX j (leftFieldX j f)) :=
  (funext (leftFieldX_apply_fderiv j (contDiff_leftFieldX j hf)) :
    leftFieldX j (leftFieldX j f) = _) ▸
    ((contDiff_fderiv_vec (m := 0) (contDiff_leftFieldX j hf)
      ((contDiff_vecX j).of_le zero_le_one)).continuous.comp homeomorphProd.continuous)

private theorem continuous_leftFieldY_sq {n : ℕ} (j : Fin n) {f : HeisenbergGroupN n → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ equivProd.symm)) : Continuous (leftFieldY j (leftFieldY j f)) :=
  (funext (leftFieldY_apply_fderiv j (contDiff_leftFieldY j hf)) :
    leftFieldY j (leftFieldY j f) = _) ▸
    ((contDiff_fderiv_vec (m := 0) (contDiff_leftFieldY j hf)
      ((contDiff_vecY j).of_le zero_le_one)).continuous.comp homeomorphProd.continuous)

private theorem hasCompactSupport_curve_deriv {n : ℕ} {γ : ℝ → HeisenbergGroupN n}
    (hγ_cont : Continuous γ) (hγ_zero : γ 0 = 1) {φ : HeisenbergGroupN n → ℝ}
    (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun η : HeisenbergGroupN n ↦ deriv (fun s : ℝ ↦ φ (η * γ s)) 0) := by
  refine HasCompactSupport.of_support_subset_isCompact hφ fun η hη ↦ ?_
  rw [Function.mem_support] at hη; by_contra hnot
  have hmem' : (tsupport φ)ᶜ ∈ 𝓝 (η * γ 0) := by
    rw [hγ_zero, mul_one]; exact (isClosed_tsupport φ).isOpen_compl.mem_nhds hnot
  have hev : (fun s : ℝ ↦ φ (η * γ s)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [(continuousAt_const.mul hγ_cont.continuousAt) hmem'] with s hs
    exact image_eq_zero_of_notMem_tsupport hs
  exact hη (by rw [hev.deriv_eq]; simp)

private theorem hasCompactSupport_leftFieldX {n : ℕ} (j : Fin n) {φ : HeisenbergGroupN n → ℝ}
    (hφ : HasCompactSupport φ) : HasCompactSupport (leftFieldX j φ) :=
  (funext (leftFieldX_def j φ) : leftFieldX j φ = _) ▸ hasCompactSupport_curve_deriv
    (continuous_heisenbergMk (by fun_prop) continuous_const continuous_const)
    (by ext <;> simp) hφ

private theorem hasCompactSupport_leftFieldY {n : ℕ} (j : Fin n) {φ : HeisenbergGroupN n → ℝ}
    (hφ : HasCompactSupport φ) : HasCompactSupport (leftFieldY j φ) :=
  (funext (leftFieldY_def j φ) : leftFieldY j φ = _) ▸ hasCompactSupport_curve_deriv
    (continuous_heisenbergMk continuous_const (by fun_prop) continuous_const)
    (by ext <;> simp) hφ

/-- Admissible $C^{1,2}$ space-time test functions $\psi(t, \eta)$ on $[0, T] \times \mathbf{H}_n$
with uniform compact spatial support and terminal vanishing $\psi(T, \cdot) = 0$. -/
@[expose] def IsSpaceTimeTestFunOn {n : ℕ} (T : ℝ) (ψ : ℝ → HeisenbergGroupN n → ℝ) : Prop :=
  ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
    ψ q.1 (equivProd.symm q.2)) ∧
  (∃ R : ℝ, 0 < R ∧ ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n, R < koranyiNorm η → ψ t η = 0) ∧
  (∀ η : HeisenbergGroupN n, ψ T η = 0)

private theorem testFun_joint_continuous {n : ℕ} {T : ℝ} {ψ : ℝ → HeisenbergGroupN n → ℝ}
    (hψ : IsSpaceTimeTestFunOn T ψ) :
    Continuous (fun p : ℝ × HeisenbergGroupN n ↦ ψ p.1 p.2) :=
  (show (fun p : ℝ × HeisenbergGroupN n ↦ ψ p.1 p.2) =
    (fun q : ℝ × ProdSpace n ↦ ψ q.1 (equivProd.symm q.2)) ∘
      fun p ↦ (p.1, homeomorphProd p.2) from funext fun p ↦ by simp) ▸
    hψ.1.continuous.comp (continuous_fst.prodMk (homeomorphProd.continuous.comp continuous_snd))

private theorem testFun_space_contDiff {n : ℕ} {T : ℝ} {ψ : ℝ → HeisenbergGroupN n → ℝ}
    (hψ : IsSpaceTimeTestFunOn T ψ) (t : ℝ) :
    ContDiff ℝ 2 (ψ t ∘ equivProd.symm) :=
  hψ.1.comp (contDiff_const.prodMk contDiff_id)

private theorem testFun_time_deriv_eq {n : ℕ} {T : ℝ} {ψ : ℝ → HeisenbergGroupN n → ℝ}
    (hψ : IsSpaceTimeTestFunOn T ψ) (t : ℝ) (η : HeisenbergGroupN n) :
    HasDerivAt (fun s : ℝ ↦ ψ s η) (deriv (fun s ↦ ψ s η) t) t :=
  (((hψ.1.comp (contDiff_id.prodMk (contDiff_const (c := equivProd η)))).contDiffAt
    (x := t)).differentiableAt two_ne_zero).hasDerivAt

private theorem continuous_testFun_dt_add_subLaplacian {n : ℕ} {T : ℝ}
    {ψ : ℝ → HeisenbergGroupN n → ℝ} (hψ : IsSpaceTimeTestFunOn T ψ) :
    Continuous (fun p : ℝ × HeisenbergGroupN n ↦
      deriv (fun s ↦ ψ s p.2) p.1 + subLaplacian (ψ p.1) p.2) := by
  let F : ℝ × ProdSpace n → ℝ := fun q ↦ ψ q.1 (equivProd.symm q.2)
  have hF := hψ.1
  have hF' := (hF.fderiv_right (m := 1) (by norm_num)).continuous
  have hF'' := ((hF.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) le_rfl).continuous
  have hq : Continuous (fun p : ℝ × HeisenbergGroupN n ↦ (p.1, equivProd p.2)) :=
    continuous_fst.prodMk (homeomorphProd.continuous.comp continuous_snd)
  have hdt : Continuous (fun p : ℝ × HeisenbergGroupN n ↦ deriv (fun s ↦ ψ s p.2) p.1) := by
    have hdt_eq : (fun p : ℝ × HeisenbergGroupN n ↦ deriv (fun s ↦ ψ s p.2) p.1) =
        fun p ↦ fderiv ℝ F (p.1, equivProd p.2) (1, 0) := by
      ext p
      have hd0 : HasDerivAt (fun s : ℝ ↦ (s, equivProd p.2)) ((1 : ℝ), (0 : ProdSpace n)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 (equivProd p.2))
      have hd1 : HasDerivAt (fun s : ℝ ↦ F (s, equivProd p.2))
          (fderiv ℝ F (p.1, equivProd p.2) (1, 0)) p.1 := by
        have hcomp := (((hF.contDiffAt (x := (p.1, equivProd p.2))).differentiableAt
          two_ne_zero).hasFDerivAt.comp_hasDerivAt p.1 hd0)
        exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
          simp [Function.comp_apply, F, equivProd_symm_apply])
      simpa [F] using hd1.deriv
    rw [hdt_eq]
    exact (hF'.comp hq).clm_apply continuous_const
  have hvec_sq : ∀ (V : ProdSpace n → ProdSpace n), ContDiff ℝ 1 V →
      Continuous (fun p : ℝ × HeisenbergGroupN n ↦
        fderiv ℝ (fun z : ProdSpace n ↦ fderiv ℝ F (p.1, z) (0, V z))
          (equivProd p.2) (V (equivProd p.2))) := by
    intro V hV; let W : ProdSpace n → ℝ × ProdSpace n := fun z ↦ (0, V z)
    have hW : ContDiff ℝ 1 W := contDiff_const.prodMk hV
    rw [show (fun p : ℝ × HeisenbergGroupN n ↦
        fderiv ℝ (fun z : ProdSpace n ↦ fderiv ℝ F (p.1, z) (0, V z))
          (equivProd p.2) (V (equivProd p.2))) =
      fun p ↦ (fderiv ℝ (fderiv ℝ F) (p.1, equivProd p.2) (W (equivProd p.2))) (W (equivProd p.2)) +
        fderiv ℝ F (p.1, equivProd p.2) (fderiv ℝ W (equivProd p.2) (V (equivProd p.2))) from
      funext fun p ↦ by
        set z₀ := equivProd p.2
        have hdF : HasFDerivAt (fun z : ProdSpace n ↦ fderiv ℝ F (p.1, z))
            ((fderiv ℝ (fderiv ℝ F) (p.1, z₀)).comp
              (ContinuousLinearMap.inr ℝ ℝ (ProdSpace n))) z₀ :=
          (((hF.fderiv_right (m := 1) (by norm_num)).contDiffAt (x := (p.1, z₀))).differentiableAt
            one_ne_zero).hasFDerivAt.comp z₀ ((hasFDerivAt_const p.1 z₀).prodMk (hasFDerivAt_id z₀))
        have hdW : HasFDerivAt W (fderiv ℝ W z₀) z₀ :=
          ((hW.contDiffAt (x := z₀)).differentiableAt one_ne_zero).hasFDerivAt
        rw [(hdF.clm_apply hdW).fderiv]; simp [W]; ring]
    exact (((hF''.comp hq).clm_apply
          (hW.continuous.comp (homeomorphProd.continuous.comp continuous_snd))).clm_apply
        (hW.continuous.comp (homeomorphProd.continuous.comp continuous_snd))).add
      ((hF'.comp hq).clm_apply (((hW.fderiv_right (m := 0) (by norm_num)).continuous.comp
        (homeomorphProd.continuous.comp continuous_snd)).clm_apply
        (hV.continuous.comp (homeomorphProd.continuous.comp continuous_snd))))
  have hsub : Continuous (fun p : ℝ × HeisenbergGroupN n ↦ subLaplacian (ψ p.1) p.2) := by
    have hfd1 : ∀ (t : ℝ) (z : ProdSpace n), fderiv ℝ (ψ t ∘ equivProd.symm) z =
        (fderiv ℝ F (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ (ProdSpace n)) := fun t z ↦ by
      have h1 := (((hF.contDiffAt (x := (t, z))).differentiableAt two_ne_zero).hasFDerivAt.comp
        z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))).fderiv
      change fderiv ℝ (F ∘ Prod.mk t) z = _
      change fderiv ℝ (F ∘ Prod.mk t) z =
        (fderiv ℝ F (t, z)).comp (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ _)) at h1
      rw [h1]; ext <;> simp
    rw [show (fun p : ℝ × HeisenbergGroupN n ↦ subLaplacian (ψ p.1) p.2) = fun p ↦ ∑ j : Fin n,
      (fderiv ℝ (fun z : ProdSpace n ↦ fderiv ℝ F (p.1, z) (0, vecX j z))
        (equivProd p.2) (vecX j (equivProd p.2)) +
       fderiv ℝ (fun z : ProdSpace n ↦ fderiv ℝ F (p.1, z) (0, vecY j z))
        (equivProd p.2) (vecY j (equivProd p.2))) from funext fun p ↦ by
      rw [subLaplacian_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsp := testFun_space_contDiff hψ p.1
      rw [leftFieldX_apply_fderiv j (contDiff_leftFieldX j hsp),
        leftFieldY_apply_fderiv j (contDiff_leftFieldY j hsp),
        show ((leftFieldX j (ψ p.1)) ∘ equivProd.symm) = fun z ↦ fderiv ℝ F (p.1, z) (0, vecX j z)
          from funext fun z ↦ by
            rw [Function.comp_apply, leftFieldX_apply_fderiv j (hsp.of_le one_le_two),
              equivProd.apply_symm_apply, hfd1]; simp,
        show ((leftFieldY j (ψ p.1)) ∘ equivProd.symm) = fun z ↦ fderiv ℝ F (p.1, z) (0, vecY j z)
          from funext fun z ↦ by
            rw [Function.comp_apply, leftFieldY_apply_fderiv j (hsp.of_le one_le_two),
              equivProd.apply_symm_apply, hfd1]; simp]]
    generalize (Finset.univ : Finset (Fin n)) = S
    refine Finset.induction_on S continuous_const fun j s hj ih ↦ ?_; simp_rw [Finset.sum_insert hj]
    exact ((hvec_sq (vecX j) (contDiff_vecX j)).add (hvec_sq (vecY j) (contDiff_vecY j))).add ih
  exact hdt.add hsub

/-- Space-time weak formulation of the mixed local–nonlocal semilinear heat equation `\eqref{1}`
on $[0, T] \times \mathbf{H}_n$ (`FK22072025.tex`, Section 1 `\eqref{1}` and Section 4 line 643).
-/
@[expose] def IsWeakSolutionOn {n : ℕ} (p₁ p₂ γ : ℝ)
    (u₀ : C₀(HeisenbergGroupN n, ℝ)) (T : ℝ)
    (u : ℝ → C₀(HeisenbergGroupN n, ℝ)) : Prop :=
  ContinuousOn u (Icc 0 T) ∧
    ∀ ψ : ℝ → HeisenbergGroupN n → ℝ, IsSpaceTimeTestFunOn T ψ →
      (∫ η : HeisenbergGroupN n, u₀ η * ψ 0 η) +
        (∫ t in (0 : ℝ)..T, ∫ η : HeisenbergGroupN n,
          u t η * (deriv (fun s ↦ ψ s η) t + subLaplacian (ψ t) η)) +
        (∫ t in (0 : ℝ)..T, ∫ η : HeisenbergGroupN n,
          ((∫ τ in (0 : ℝ)..t, (t - τ) ^ (-γ) * signedPower p₁ (u τ η)) +
            signedPower p₂ (u t η)) * ψ t η) = 0

private theorem testFun_compact_bounds {n : ℕ} {T : ℝ}
    {ψ : ℝ → HeisenbergGroupN n → ℝ} (hψ : IsSpaceTimeTestFunOn T ψ) :
    ∃ R Mψ MD : ℝ, 0 < R ∧ 0 ≤ Mψ ∧ 0 ≤ MD ∧
      (∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n, R < koranyiNorm η → ψ t η = 0) ∧
      (∀ t ∈ Icc 0 T, ∀ η ∈ closedBall (1 : HeisenbergGroupN n) R, |ψ t η| ≤ Mψ) ∧
      (∀ t ∈ Icc 0 T, ∀ η ∈ closedBall (1 : HeisenbergGroupN n) R,
        |deriv (fun s ↦ ψ s η) t + subLaplacian (ψ t) η| ≤ MD) := by
  obtain ⟨R, hR_pos, hR_van⟩ := hψ.2.1
  have hcomp : IsCompact (Icc 0 T ×ˢ closedBall (1 : HeisenbergGroupN n) R) :=
    isCompact_Icc.prod (isCompact_closedBall_one (n := n) R)
  obtain ⟨Mψ₀, hMψ₀⟩ :=
    hcomp.exists_bound_of_continuousOn (testFun_joint_continuous hψ).continuousOn
  obtain ⟨MD₀, hMD₀⟩ := hcomp.exists_bound_of_continuousOn
    (continuous_testFun_dt_add_subLaplacian hψ).continuousOn
  exact ⟨R, max Mψ₀ 0, max MD₀ 0, hR_pos, le_max_right _ _, le_max_right _ _, hR_van,
    fun t ht η hη ↦
      le_trans (by simpa [Real.norm_eq_abs] using hMψ₀ (t, η) ⟨ht, hη⟩) (le_max_left _ _),
    fun t ht η hη ↦
      le_trans (by simpa [Real.norm_eq_abs] using hMD₀ (t, η) ⟨ht, hη⟩) (le_max_left _ _)⟩

private theorem testFun_dt_add_subLaplacian_vanish {n : ℕ} {T R : ℝ} (hT : 0 < T)
    {ψ : ℝ → HeisenbergGroupN n → ℝ} (hψ : IsSpaceTimeTestFunOn T ψ)
    (hR : ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n, R < koranyiNorm η → ψ t η = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) {η : HeisenbergGroupN n} (hη : R < koranyiNorm η) :
    deriv (fun s ↦ ψ s η) t + subLaplacian (ψ t) η = 0 := by
  have hopen : {ζ : HeisenbergGroupN n | R < koranyiNorm ζ} ∈ 𝓝 η :=
    (isOpen_lt continuous_const continuous_koranyiNorm).mem_nhds hη
  have hdir_ev : ∀ (γ : ℝ → HeisenbergGroupN n), Continuous γ → γ 0 = 1 →
      ∀ (f : HeisenbergGroupN n → ℝ) (ζ : HeisenbergGroupN n),
        f =ᶠ[𝓝 ζ] (0 : HeisenbergGroupN n → ℝ) → deriv (fun s : ℝ ↦ f (ζ * γ s)) 0 = 0 := by
    intro γ hγ_c hγ_0 f ζ hf
    have hf' : ∀ᶠ w in 𝓝 (ζ * γ 0), f w = 0 := by rw [hγ_0, mul_one]; exact hf
    have hev : (fun s : ℝ ↦ f (ζ * γ s)) =ᶠ[𝓝 (0 : ℝ)] 0 :=
      (continuousAt_const.mul hγ_c.continuousAt) hf'
    rw [hev.deriv_eq]; simp
  have hsub0 : subLaplacian (ψ t) η = 0 := by
    simp only [subLaplacian_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hcx : Continuous (fun s : ℝ ↦
        (⟨s • EuclideanSpace.single j (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)⟩ :
          HeisenbergGroupN n)) :=
      continuous_heisenbergMk (continuous_id.smul continuous_const) continuous_const
        continuous_const
    have hcy : Continuous (fun s : ℝ ↦
        (⟨(0 : EuclideanSpace ℝ (Fin n)), s • EuclideanSpace.single j (1 : ℝ), (0 : ℝ)⟩ :
          HeisenbergGroupN n)) :=
      continuous_heisenbergMk continuous_const (continuous_id.smul continuous_const)
        continuous_const
    have hz : ∀ ζ : HeisenbergGroupN n, R < koranyiNorm ζ →
        leftFieldX j (ψ t) ζ = 0 ∧ leftFieldY j (ψ t) ζ = 0 := fun ζ hζ ↦
      have hnb := Filter.eventually_of_mem
        ((isOpen_lt continuous_const continuous_koranyiNorm).mem_nhds hζ) fun w hw ↦ hR t ht w hw
      ⟨leftFieldX_def j (ψ t) ζ ▸ hdir_ev _ hcx (by ext <;> simp) _ ζ hnb,
       leftFieldY_def j (ψ t) ζ ▸ hdir_ev _ hcy (by ext <;> simp) _ ζ hnb⟩
    rw [leftFieldX_def j _ η, hdir_ev _ hcx (by ext <;> simp) _ η
        (Filter.eventually_of_mem hopen fun ζ hζ ↦ (hz ζ hζ).1),
      leftFieldY_def j _ η, hdir_ev _ hcy (by ext <;> simp) _ η
        (Filter.eventually_of_mem hopen fun ζ hζ ↦ (hz ζ hζ).2), add_zero]
  have hdt0 : deriv (fun s ↦ ψ s η) t = 0 := by
    have hev_t : (fun s ↦ ψ s η) =ᶠ[𝓝[Icc 0 T] t] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hR s hs η hη
    have h1 := ((testFun_time_deriv_eq hψ t η).hasDerivWithinAt (s := Icc 0 T)).derivWithin
      ((uniqueDiffOn_Icc hT) t ht)
    have h2 := ((hasDerivWithinAt_const t (Icc 0 T) (0 : ℝ)).congr_of_eventuallyEq
      hev_t (hR t ht η hη)).derivWithin ((uniqueDiffOn_Icc hT) t ht)
    exact h1.symm.trans h2
  rw [hdt0, hsub0, add_zero]

private theorem integrable_kernel_mul_indicator_ball {n : ℕ} (hn : 1 ≤ n)
    {r₀ T R : ℝ} (hr₀ : 0 < r₀) (hr₀T : r₀ ≤ T) (hR : 0 < R) :
    ∃ bound : HeisenbergGroupN n → ℝ, Integrable bound ∧
      ∀ {r : ℝ}, r₀ ≤ r → r ≤ T → ∀ (ξ η : HeisenbergGroupN n),
        heisenbergHeatKernel n r (ξ⁻¹ * η) * (closedBall 1 R).indicator (fun _ ↦ (1 : ℝ)) η ≤
          bound ξ := by
  have hT : 0 < T := hr₀.trans_le hr₀T
  obtain ⟨c₁, C₁, hc₁, hC₁, hbounds⟩ := exists_heisenbergHeatKernel_two_sided_rpow_bounds hn
  let t_up : ℝ := (2 * C₁ * T) / c₁
  have ht_up : 0 < t_up := by dsimp [t_up]; positivity
  let A : ℝ := C₁ * r₀ ^ (-homDim n / 2) * Real.exp (c₁ * R ^ 2 / r₀) *
    (c₁⁻¹ * t_up ^ (homDim n / 2))
  have hA_nn : 0 ≤ A := by
    have := Real.rpow_nonneg hr₀.le (-homDim n / 2)
    have := Real.rpow_nonneg ht_up.le (homDim n / 2); dsimp [A]; positivity
  refine ⟨fun ξ ↦ A * heisenbergHeatKernel n t_up ξ,
    (integrable_heisenbergHeatKernel hn ht_up).const_mul A, fun {r} hr_lo hr_hi ξ η ↦ ?_⟩
  have hr_pos : 0 < r := hr₀.trans_le hr_lo
  by_cases hη : η ∈ closedBall 1 R
  · rw [Set.indicator_of_mem hη, mul_one]
    have hη_norm : koranyiNorm η ≤ R := by simpa [mem_closedBall, dist_eq] using hη
    have hξ_tri : koranyiNorm ξ ≤ koranyiNorm (ξ⁻¹ * η) + R := by
      have h1 := koranyiNorm_mul_le (ξ⁻¹ * η) η⁻¹
      rw [mul_inv_cancel_right, koranyiNorm_inv, koranyiNorm_inv] at h1; linarith
    have hsq : koranyiNorm ξ ^ 2 ≤ 2 * koranyiNorm (ξ⁻¹ * η) ^ 2 + 2 * R ^ 2 := by
      have := pow_le_pow_left₀ (koranyiNorm_nonneg _) hξ_tri 2
      nlinarith [sq_nonneg (koranyiNorm (ξ⁻¹ * η) - R)]
    have hexp_le : -c₁ * koranyiNorm (ξ⁻¹ * η) ^ 2 / r ≤
        c₁ * R ^ 2 / r₀ - C₁ * koranyiNorm ξ ^ 2 / t_up := by
      have h1 : (-c₁ * koranyiNorm (ξ⁻¹ * η) ^ 2) / r ≤ -(c₁ * koranyiNorm (ξ⁻¹ * η) ^ 2 / T) := by
        rw [neg_mul, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (mul_nonneg hc₁.le (sq_nonneg _)) hr_pos hr_hi
      have h2a := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hc₁.le)
        (by positivity : (0 : ℝ) ≤ 2 * T)
      have h2b := div_le_div_of_nonneg_left (mul_nonneg hc₁.le (sq_nonneg R)) hr₀ hr_lo
      have h2c : c₁ * (2 * koranyiNorm (ξ⁻¹ * η) ^ 2 + 2 * R ^ 2) / (2 * T) =
          c₁ * koranyiNorm (ξ⁻¹ * η) ^ 2 / T + c₁ * R ^ 2 / T := by field_simp [hT.ne']
      have h2d := div_le_div_of_nonneg_left (mul_nonneg hc₁.le (sq_nonneg R)) hr_pos hr_hi
      have h3 : C₁ * koranyiNorm ξ ^ 2 / t_up = c₁ * koranyiNorm ξ ^ 2 / (2 * T) := by
        dsimp [t_up]; field_simp [hc₁.ne', hT.ne']
      linarith
    have hQ : (0 : ℝ) < homDim n := by rw [homDim_def]; positivity
    have hr_pow : r ^ (-homDim n / 2) ≤ r₀ ^ (-homDim n / 2) :=
      Real.rpow_le_rpow_of_nonpos hr₀ hr_lo (by linarith)
    have ht_cancel : (c₁⁻¹ * t_up ^ (homDim n / 2)) * (c₁ * t_up ^ (-homDim n / 2)) = 1 := by
      rw [show (c₁⁻¹ * t_up ^ (homDim n / 2)) * (c₁ * t_up ^ (-homDim n / 2)) =
        (c₁⁻¹ * c₁) * (t_up ^ (homDim n / 2) * t_up ^ (-homDim n / 2)) by ring,
        inv_mul_cancel₀ hc₁.ne', ← Real.rpow_add ht_up,
        show homDim n / 2 + -homDim n / 2 = 0 by ring, Real.rpow_zero, mul_one]
    calc heisenbergHeatKernel n r (ξ⁻¹ * η)
        ≤ C₁ * r ^ (-homDim n / 2) * Real.exp (-c₁ * koranyiNorm (ξ⁻¹ * η) ^ 2 / r) :=
          (hbounds hr_pos (ξ⁻¹ * η)).2
      _ ≤ C₁ * r₀ ^ (-homDim n / 2) * Real.exp (c₁ * R ^ 2 / r₀ - C₁ * koranyiNorm ξ ^ 2 / t_up) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr_pow hC₁.le) (Real.exp_le_exp.mpr hexp_le)
            (Real.exp_pos _).le (mul_nonneg hC₁.le (Real.rpow_nonneg hr₀.le _))
      _ = A * (c₁ * t_up ^ (-homDim n / 2) * Real.exp (-C₁ * koranyiNorm ξ ^ 2 / t_up)) := by
          rw [Real.exp_sub, show Real.exp (-C₁ * koranyiNorm ξ ^ 2 / t_up) =
            (Real.exp (C₁ * koranyiNorm ξ ^ 2 / t_up))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
          dsimp [A]
          calc C₁ * r₀ ^ (-homDim n / 2) *
                (Real.exp (c₁ * R ^ 2 / r₀) / Real.exp (C₁ * koranyiNorm ξ ^ 2 / t_up))
              = (C₁ * r₀ ^ (-homDim n / 2) * Real.exp (c₁ * R ^ 2 / r₀)) *
                  ((c₁⁻¹ * t_up ^ (homDim n / 2)) * (c₁ * t_up ^ (-homDim n / 2))) *
                  (Real.exp (C₁ * koranyiNorm ξ ^ 2 / t_up))⁻¹ := by rw [ht_cancel]; ring
            _ = _ := by ring
      _ ≤ A * heisenbergHeatKernel n t_up ξ := mul_le_mul_of_nonneg_left (hbounds ht_up ξ).1 hA_nn
  · rw [Set.indicator_of_notMem hη, mul_zero]
    exact mul_nonneg hA_nn (heisenbergHeatKernel_nonneg hn t_up ξ)

private theorem integrable_kernel_mul_ball_bound {n : ℕ} (hn : 1 ≤ n)
    {r R C : ℝ} (hr : 0 < r) {f : HeisenbergGroupN n → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_in : ∀ η ∈ closedBall (1 : HeisenbergGroupN n) R, |f η| ≤ C)
    (hf_out : ∀ η ∉ closedBall (1 : HeisenbergGroupN n) R, f η = 0)
    (ξ : HeisenbergGroupN n) :
    Integrable (fun η : HeisenbergGroupN n ↦ heisenbergHeatKernel n r (ξ⁻¹ * η) * f η) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hbounds⟩ := exists_heisenbergHeatKernel_two_sided_rpow_bounds hn
  exact integrable_of_compact_bound (isCompact_closedBall_one (n := n) R)
    (volume_closedBall_lt_top (1 : HeisenbergGroupN n) R)
    ((((continuous_heisenbergHeatKernel hn hr).comp
      (continuous_const.inv.mul continuous_id)).aestronglyMeasurable).mul hf_meas)
    ((C₁ * r ^ (-homDim n / 2)) * C) (fun η hη ↦ by
      have hexp : Real.exp (-c₁ * koranyiNorm (ξ⁻¹ * η) ^ 2 / r) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (by nlinarith [hc₁.le, sq_nonneg (ξ⁻¹ * η).koranyiNorm]) hr.le)
      rw [abs_mul, abs_of_nonneg (heisenbergHeatKernel_nonneg hn r _)]
      exact mul_le_mul ((hbounds hr (ξ⁻¹ * η)).2.trans (mul_le_of_le_one_right
        (mul_nonneg hC₁.le (Real.rpow_nonneg hr.le _)) hexp))
        (hf_in η hη) (abs_nonneg _) (mul_nonneg hC₁.le (Real.rpow_nonneg hr.le _)))
    (fun η hη ↦ by rw [hf_out η hη, mul_zero])

private theorem contDiffOn_heisenbergHeatKernel_shift {n : ℕ} (hn : 1 ≤ n)
    (s : ℝ) (ξ : HeisenbergGroupN n) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ProdSpace n ↦
      heisenbergHeatKernel n (q.1 - s) (ξ⁻¹ * equivProd.symm q.2)) (Ioi s ×ˢ univ) := by
  have heq : (fun q : ℝ × ProdSpace n ↦
      heisenbergHeatKernel n (q.1 - s) (ξ⁻¹ * equivProd.symm q.2)) =
      (fun z : ℝ × ProdSpace n ↦ heisenbergHeatKernel n z.1 (equivProd.symm z.2)) ∘
        fun q ↦ (q.1 - s, equivProd (ξ⁻¹ * equivProd.symm q.2)) := by
    ext q; simp only [Function.comp_apply, equivProd.symm_apply_apply]
  rw [heq]; refine (contDiffOn_heisenbergHeatKernel hn).comp
    ((contDiff_fst.sub contDiff_const).prodMk ?_).contDiffOn
    fun q hq ↦ ⟨sub_pos.mpr (mem_Ioi.mp hq.1), mem_univ _⟩
  have hlin : (fun q : ℝ × ProdSpace n ↦ equivProd (ξ⁻¹ * equivProd.symm q.2)) =
      fun q ↦ (-ξ.x + q.2.1, -ξ.y + q.2.2.1,
        -ξ.τ + q.2.2.2 + 2 * (inner ℝ (-ξ.x) q.2.2.1 - inner ℝ (-ξ.y) q.2.1)) := by
    ext q
    · rfl
    · rfl
    · simp only [equivProd_apply, mul_τ, inv_τ, inv_x, inv_y, equivProd_symm_apply]
      rw [real_inner_comm (-ξ.y)]
  rw [hlin]; exact ((contDiff_const.add (contDiff_fst.comp contDiff_snd)).prodMk
    ((contDiff_const.add (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).prodMk
      ((contDiff_const.add (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).add
        (contDiff_const.mul (((innerSL ℝ (-ξ.x)).contDiff.comp
          (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).sub
          ((innerSL ℝ (-ξ.y)).contDiff.comp (contDiff_fst.comp contDiff_snd)))))))

private theorem continuousOn_semigroup_mul_test {n : ℕ} (hn : 1 ≤ n)
    {s T R : ℝ} (hs₀ : 0 ≤ s) (_hsT : s ≤ T) (_hR : 0 < R)
    (g : C₀(HeisenbergGroupN n, ℝ)) {φ : ℝ → HeisenbergGroupN n → ℝ}
    (hφ_cont : Continuous (fun p : ℝ × HeisenbergGroupN n ↦ φ p.1 p.2))
    (hφ_van : ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n, R < koranyiNorm η → φ t η = 0) :
    ContinuousOn (fun t : ℝ ↦ ∫ η, heisenbergHeatSemigroupZeroAtInfty n hn (t - s) g η * φ t η)
      (Icc s T) := by
  let K : Set (HeisenbergGroupN n) := closedBall 1 R
  obtain ⟨Mφ, hMφ⟩ := ((isCompact_Icc.prod (isCompact_closedBall_one (n := n) R) :
    IsCompact (Icc 0 T ×ˢ K))).exists_bound_of_continuousOn hφ_cont.continuousOn
  refine continuousOn_of_dominated (bound := K.indicator fun _ ↦ ‖g‖ * max Mφ 0)
    (fun t _ ↦ ((continuous_heisenbergHeatSemigroup_zeroAtInfty hn (t - s) g).mul
      (hφ_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (fun t ht ↦ Eventually.of_forall fun η ↦ ?_)
    ((integrableOn_const (hs := (volume_closedBall_lt_top (1 : HeisenbergGroupN n) R).ne))
      |>.integrable_indicator isClosed_closedBall.measurableSet)
    (Eventually.of_forall fun η ↦ ContinuousOn.mul
      (continuousOn_eval_zeroAtInfty ((continuous_heisenbergHeatSemigroupZeroAtInfty n hn g).comp
        (continuous_id.sub continuous_const)).continuousOn η)
      (hφ_cont.comp (continuous_id.prodMk (continuous_const (y := η)))).continuousOn)
  have ht0T : t ∈ Icc 0 T := ⟨hs₀.trans ht.1, ht.2⟩
  by_cases hη : η ∈ K
  · rw [Set.indicator_of_mem hη, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul
      ((abs_zeroAtInfty_le_norm _ η).trans (norm_heisenbergHeatSemigroupZeroAtInfty_le n hn _ g))
      (le_trans (by simpa [Real.norm_eq_abs] using hMφ (t, η) ⟨ht0T, hη⟩) (le_max_left _ _))
      (abs_nonneg _) (norm_nonneg _)
  · rw [Set.indicator_of_notMem hη, hφ_van t ht0T η (by
      simpa [K, mem_closedBall, dist_eq, inv_one, one_mul, not_le] using hη), mul_zero, norm_zero]

private theorem integrable_kernel_mul_test_prod {n : ℕ} (hn : 1 ≤ n)
    {r R C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (g : C₀(HeisenbergGroupN n, ℝ))
    {φ : HeisenbergGroupN n → ℝ} (hφ_cont : Continuous φ)
    (hφ_in : ∀ η ∈ closedBall (1 : HeisenbergGroupN n) R, |φ η| ≤ C)
    (hφ_van : ∀ η : HeisenbergGroupN n, R < koranyiNorm η → φ η = 0) :
    Integrable (Function.uncurry fun η ξ : HeisenbergGroupN n ↦
      g ξ * heisenbergHeatKernel n r (ξ⁻¹ * η) * φ η) := by
  let K : Set (HeisenbergGroupN n) := closedBall 1 R
  have hK_meas : MeasurableSet K := isClosed_closedBall.measurableSet
  have hinv_int : ∀ η : HeisenbergGroupN n,
      Integrable (fun ξ ↦ heisenbergHeatKernel n r (ξ⁻¹ * η)) ∧
      ∫ ξ, heisenbergHeatKernel n r (ξ⁻¹ * η) = 1 := fun η ↦ by
    let e : HeisenbergGroupN n ≃ᵐ HeisenbergGroupN n :=
      ((Homeomorph.inv (HeisenbergGroupN n)).trans (Homeomorph.mulRight η)).toMeasurableEquiv
    have hinv : MeasurePreserving e volume volume :=
      (measurePreserving_mul_right volume η).comp (Measure.measurePreserving_inv volume)
    refine ⟨(hinv.integrable_comp_emb e.measurableEmbedding).mpr
        (integrable_heisenbergHeatKernel hn hr), ?_⟩
    exact (by simpa [e, Function.comp_apply] using
      hinv.integral_comp' (g := fun x : HeisenbergGroupN n ↦ heisenbergHeatKernel n r x) :
      ∫ ξ, heisenbergHeatKernel n r (ξ⁻¹ * η) = ∫ x, heisenbergHeatKernel n r x).trans
      (integral_heisenbergHeatKernel hn hr)
  have hdom : Integrable (fun p : HeisenbergGroupN n × HeisenbergGroupN n ↦
      K.indicator (fun _ ↦ ‖g‖ * C) p.1 * heisenbergHeatKernel n r (p.2⁻¹ * p.1)) := by
    rw [Measure.volume_eq_prod, integrable_prod_iff]
    · refine ⟨Eventually.of_forall fun η ↦
        (hinv_int η).1.const_mul (K.indicator (fun _ ↦ ‖g‖ * C) η), ?_⟩
      have heq_f : (fun η ↦ ∫ ξ, ‖K.indicator (fun _ ↦ ‖g‖ * C) η *
          heisenbergHeatKernel n r (ξ⁻¹ * η)‖) = K.indicator fun _ ↦ ‖g‖ * C := funext fun η ↦ by
        by_cases hη : η ∈ K
        · rw [Set.indicator_of_mem hη]; simp_rw [Real.norm_eq_abs, abs_mul, abs_norm,
            abs_of_nonneg hC, abs_of_nonneg (heisenbergHeatKernel_nonneg hn r _)]
          rw [integral_const_mul, (hinv_int η).2, mul_one]
        · rw [Set.indicator_of_notMem hη]; simp only [zero_mul, norm_zero, integral_zero]
      rw [heq_f]; exact (integrableOn_const
        (hs := (volume_closedBall_lt_top (1 : HeisenbergGroupN n) R).ne)).integrable_indicator
        hK_meas
    · exact (((aestronglyMeasurable_const.indicator hK_meas).comp_aemeasurable
        continuous_fst.aemeasurable).mul
        ((continuous_heisenbergHeatKernel hn hr).comp
          (continuous_snd.inv.mul continuous_fst)).aestronglyMeasurable)
  refine hdom.mono' ((((map_continuous g).comp continuous_snd).mul
      ((continuous_heisenbergHeatKernel hn hr).comp (continuous_snd.inv.mul continuous_fst))).mul
      (hφ_cont.comp continuous_fst) |>.aestronglyMeasurable) (Eventually.of_forall fun ⟨η, ξ⟩ ↦ ?_)
  dsimp only [Function.uncurry]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (heisenbergHeatKernel_nonneg hn r _)]
  by_cases hη : η ∈ K
  · rw [Set.indicator_of_mem hη]; have hk_nn := heisenbergHeatKernel_nonneg hn r (ξ⁻¹ * η)
    have h3 := mul_le_mul (mul_le_mul_of_nonneg_right (abs_zeroAtInfty_le_norm g ξ) hk_nn)
      (hφ_in η hη) (abs_nonneg _) (mul_nonneg (norm_nonneg _) hk_nn)
    linarith [show ‖g‖ * heisenbergHeatKernel n r (ξ⁻¹ * η) * C =
      (‖g‖ * C) * heisenbergHeatKernel n r (ξ⁻¹ * η) by ring]
  · rw [Set.indicator_of_notMem hη, hφ_van η (by
      simpa [K, mem_closedBall, dist_eq, inv_one, one_mul, not_le] using hη),
      abs_zero, mul_zero, zero_mul]

private theorem intervalIntegrable_pairing_zero {n : ℕ} {T R : ℝ} (hT : 0 < T) (_hR : 0 < R)
    {ψ : ℝ → HeisenbergGroupN n → ℝ}
    (hR_van : ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n, R < koranyiNorm η → ψ t η = 0)
    {g : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hg : ContinuousOn g (Icc 0 T))
    (hψ : IsSpaceTimeTestFunOn T ψ) :
    IntervalIntegrable (fun s : ℝ ↦ ∫ η, g s η * ψ s η) volume 0 T := by
  let K : Set (HeisenbergGroupN n) := closedBall 1 R; have hψ_c := testFun_joint_continuous hψ
  obtain ⟨Mψ, hMψ⟩ := ((isCompact_Icc.prod (isCompact_closedBall_one (n := n) R) :
    IsCompact (Icc 0 T ×ˢ K))).exists_bound_of_continuousOn hψ_c.continuousOn
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hT.le]
  refine continuousOn_of_dominated (bound := K.indicator fun _ ↦ max Mg 0 * max Mψ 0)
    (fun s _ ↦ ((map_continuous (g s)).mul
      (hψ_c.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (fun s hs ↦ Eventually.of_forall fun η ↦ ?_)
    ((integrableOn_const (hs := (volume_closedBall_lt_top (1 : HeisenbergGroupN n) R).ne))
      |>.integrable_indicator isClosed_closedBall.measurableSet)
    (Eventually.of_forall fun η ↦ ((continuousOn_eval_zeroAtInfty hg η).mul
      (hψ_c.comp (continuous_id.prodMk (continuous_const (y := η)))).continuousOn))
  by_cases hη : η ∈ K
  · rw [Set.indicator_of_mem hη, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((abs_zeroAtInfty_le_norm (g s) η).trans ((hMg s hs).trans (le_max_left _ _)))
      (le_trans (by simpa [Real.norm_eq_abs] using hMψ (s, η) ⟨hs, hη⟩) (le_max_left _ _))
      (abs_nonneg _) (by positivity)
  · rw [Set.indicator_of_notMem hη, hR_van s hs η (by
      simpa [K, mem_closedBall, dist_eq, inv_one, one_mul, not_le] using hη), mul_zero, norm_zero]

private theorem heatSemigroup_test_pairing {n : ℕ} (hn : 1 ≤ n) {T : ℝ}
    (g : C₀(HeisenbergGroupN n, ℝ)) {s : ℝ} (hs₀ : 0 ≤ s) (hsT : s < T)
    {ψ : ℝ → HeisenbergGroupN n → ℝ} (hψ : IsSpaceTimeTestFunOn T ψ) :
    (∫ η, g η * ψ s η) + (∫ t in s..T, ∫ η, heisenbergHeatSemigroupZeroAtInfty n hn (t - s) g η *
      (deriv (fun r ↦ ψ r η) t + subLaplacian (ψ t) η)) = 0 := by
  have hT_pos : 0 < T := hs₀.trans_lt hsT
  obtain ⟨R, Mψ, MD, hR_pos, hMψ_nn, hMD_nn, hR_van, hMψ, hMD⟩ := testFun_compact_bounds hψ
  let K : Set (HeisenbergGroupN n) := closedBall 1 R
  have hK_comp : IsCompact K := isCompact_closedBall_one (n := n) R
  have hK_meas : MeasurableSet K := isClosed_closedBall.measurableSet
  have hK_fin : volume K < ⊤ := volume_closedBall_lt_top (1 : HeisenbergGroupN n) R
  have hψ_cont := testFun_joint_continuous hψ
  have hD_cont := continuous_testFun_dt_add_subLaplacian hψ
  let F : ℝ → ℝ := fun t ↦ ∫ η, heisenbergHeatSemigroupZeroAtInfty n hn (t - s) g η * ψ t η
  let F' : ℝ → ℝ := fun t ↦ ∫ η, heisenbergHeatSemigroupZeroAtInfty n hn (t - s) g η *
    (deriv (fun r ↦ ψ r η) t + subLaplacian (ψ t) η)
  have hF_cont := continuousOn_semigroup_mul_test hn hs₀ hsT.le hR_pos g hψ_cont hR_van
  have hF'_cont := continuousOn_semigroup_mul_test hn hs₀ hsT.le hR_pos g hD_cont
    fun t ht _ hη ↦ testFun_dt_add_subLaplacian_vanish hT_pos hψ hR_van ht hη
  have hF_deriv : ∀ t ∈ Ioo s T, HasDerivAt F (F' t) t := by
    intro t₀ ht₀
    let r₀ : ℝ := (t₀ - s) / 2; have hr₀ : 0 < r₀ := half_pos (sub_pos.mpr ht₀.1)
    let δ : ℝ := min r₀ (T - t₀); have hδ : 0 < δ := lt_min hr₀ (sub_pos.mpr ht₀.2)
    have hδ1 : δ ≤ (t₀ - s) / 2 := min_le_left _ _
    have hδ2 : δ ≤ T - t₀ := min_le_right _ _
    have ht_dom : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), r₀ ≤ t - s ∧ t - s ≤ T ∧ t ∈ Icc 0 T := fun t ht ↦
      ⟨by dsimp [r₀]; linarith [ht.1, hδ1],
        by linarith [ht.1, ht.2, hδ1, hδ2, hs₀],
        ⟨by linarith [ht.1, hδ1, hs₀, ht₀.1], by linarith [ht.2, hδ2]⟩⟩
    obtain ⟨bK, hbK_int, hbK_le⟩ := integrable_kernel_mul_indicator_ball (T := T) hn hr₀
      (by dsimp [r₀]; linarith [ht₀.2, hs₀]) hR_pos
    have hjoint_int : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
        Integrable (Function.uncurry fun η ξ : HeisenbergGroupN n ↦
          g ξ * heisenbergHeatKernel n (t - s) (ξ⁻¹ * η) *
            (deriv (fun r ↦ ψ r η) t + subLaplacian (ψ t) η)) ∧
        Integrable (Function.uncurry fun η ξ : HeisenbergGroupN n ↦
          g ξ * heisenbergHeatKernel n (t - s) (ξ⁻¹ * η) * ψ t η) := fun t ht ↦
      ⟨integrable_kernel_mul_test_prod hn (hr₀.trans_le (ht_dom t ht).1) hMD_nn g
          (hD_cont.comp (continuous_const.prodMk continuous_id)) (hMD t (ht_dom t ht).2.2)
          (fun _ hη ↦ testFun_dt_add_subLaplacian_vanish hT_pos hψ hR_van (ht_dom t ht).2.2 hη),
        integrable_kernel_mul_test_prod hn (hr₀.trans_le (ht_dom t ht).1) hMψ_nn g
          (hψ_cont.comp (continuous_const.prodMk continuous_id)) (hMψ t (ht_dom t ht).2.2)
          (fun _ hη ↦ hR_van t (ht_dom t ht).2.2 _ hη)⟩
    let G : ℝ → HeisenbergGroupN n → ℝ := fun t ξ ↦
      ∫ η : HeisenbergGroupN n, heisenbergHeatKernel n (t - s) (ξ⁻¹ * η) * ψ t η
    let G' : ℝ → HeisenbergGroupN n → ℝ := fun t ξ ↦
      ∫ η : HeisenbergGroupN n, heisenbergHeatKernel n (t - s) (ξ⁻¹ * η) *
        (deriv (fun r ↦ ψ r η) t + subLaplacian (ψ t) η)
    have hF_fubini : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
        F t = ∫ ξ : HeisenbergGroupN n, g ξ * G t ξ := by
      intro t ht; have hr_pos : 0 < t - s := hr₀.trans_le (ht_dom t ht).1; dsimp [F, G]
      have hrew : (fun η ↦ heisenbergHeatSemigroup n (t - s) (⇑g) η * ψ t η) = fun η ↦
          ∫ ξ : HeisenbergGroupN n, g ξ * heisenbergHeatKernel n (t - s) (ξ⁻¹ * η) * ψ t η := by
        ext η; rw [heisenbergHeatSemigroup_of_pos (v := ⇑g) hr_pos, ← integral_mul_const]
      change ∫ η, heisenbergHeatSemigroup n (t - s) (⇑g) η * ψ t η = _
      rw [hrew, integral_integral_swap (hjoint_int t ht).2]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      simp_rw [mul_assoc]; rw [integral_const_mul]
    have hG_deriv : ∀ (ξ : HeisenbergGroupN n) (t : ℝ), t ∈ Ioo (t₀ - δ) (t₀ + δ) →
        HasDerivAt (fun r ↦ G r ξ) (G' t ξ) t := by
      intro ξ t ht; obtain ⟨hr_lo, _, ht0T⟩ := ht_dom t ht
      have hr_pos : 0 < t - s := hr₀.trans_le hr_lo
      let P : ℝ × ProdSpace n → ℝ := fun q ↦
        heisenbergHeatKernel n (q.1 - s) (ξ⁻¹ * equivProd.symm q.2) * ψ q.1 (equivProd.symm q.2)
      have hP_c2 : ContDiffOn ℝ 2 P (Ioi s ×ˢ univ) :=
        ((contDiffOn_heisenbergHeatKernel_shift hn s ξ).of_le
          (by norm_num : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).mul hψ.1.contDiffOn
      let dP : ℝ × HeisenbergGroupN n → ℝ := fun p ↦ fderiv ℝ P (p.1, equivProd p.2) (1, 0)
      have hdP_cont : ContinuousOn dP (Ioi s ×ˢ univ) := by
        have hopen : IsOpen (Ioi s ×ˢ (univ : Set (ProdSpace n))) := isOpen_Ioi.prod isOpen_univ
        have hf1 : ContDiffOn ℝ 1 (fderiv ℝ P) (Ioi s ×ˢ univ) :=
          (hP_c2.fderivWithin hopen.uniqueDiffOn le_rfl).congr
            fun q hq ↦ (fderivWithin_of_isOpen hopen hq).symm
        exact (hf1.continuousOn.clm_apply continuousOn_const).comp
          (continuous_fst.prodMk (homeomorphProd.continuous.comp continuous_snd)).continuousOn
          fun p hp ↦ ⟨hp.1, mem_univ _⟩
      let ε : ℝ := min (t - (t₀ - δ)) ((t₀ + δ) - t)
      have hε : 0 < ε := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
      have hsub_I : closedBall t (ε / 2) ⊆ Ioo (t₀ - δ) (t₀ + δ) := fun r hr ↦ by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hr; dsimp [ε] at hr
        exact ⟨by linarith [min_le_left (t - (t₀ - δ)) ((t₀ + δ) - t)],
          by linarith [min_le_right (t - (t₀ - δ)) ((t₀ + δ) - t)]⟩
      obtain ⟨MP, hMP⟩ :=
        ((isCompact_closedBall t (ε / 2)).prod hK_comp).exists_bound_of_continuousOn
          (hdP_cont.mono fun p hp ↦ ⟨mem_Ioi.mpr (by linarith [(ht_dom p.1 (hsub_I hp.1)).1]),
            mem_univ _⟩)
      have hdP_eq : ∀ r ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ η : HeisenbergGroupN n,
          HasDerivAt (fun u : ℝ ↦ heisenbergHeatKernel n (u - s) (ξ⁻¹ * η) * ψ u η)
            (dP (r, η)) r := fun r hr η ↦
        (funext fun u ↦ by simp [P] :
          (fun u : ℝ ↦ heisenbergHeatKernel n (u - s) (ξ⁻¹ * η) * ψ u η) =
            fun u ↦ P (u, equivProd η)) ▸
          ((((hP_c2.contDiffAt (x := (r, equivProd η)) ((isOpen_Ioi.prod isOpen_univ).mem_nhds
            ⟨mem_Ioi.mpr (by linarith [(ht_dom r hr).1]), mem_univ _⟩)).differentiableAt
            two_ne_zero).hasFDerivAt.comp_hasDerivAt r
            ((((hasDerivAt_id r).hasFDerivAt.prodMk
              (hasDerivAt_const r (equivProd η)).hasFDerivAt).hasDerivAt).congr_deriv (by simp) :
              HasDerivAt (fun u : ℝ ↦ (u, equivProd η)) ((1 : ℝ), (0 : ProdSpace n)) r)
            ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))
      have hψt_supp := (hasCompactSupport_of_koranyiBound (hR_van t ht0T)).1
      have hψt_cont := continuous_of_contDiff_prodSpace (testFun_space_contDiff hψ t)
      have hraw := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball t (ε / 2))
        (F := fun r η ↦ heisenbergHeatKernel n (r - s) (ξ⁻¹ * η) * ψ r η)
        (F' := fun r η ↦ dP (r, η)) (bound := K.indicator fun _ ↦ max MP 0)
        (isOpen_ball.mem_nhds (mem_ball_self (half_pos hε)))
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (half_pos hε))) fun r hr ↦
          (((continuous_heisenbergHeatKernel hn
            (hr₀.trans_le (ht_dom r (hsub_I (ball_subset_closedBall hr))).1)).comp
            (continuous_const.inv.mul continuous_id)).mul
            (hψ_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
        (integrable_kernel_mul_ball_bound hn hr_pos hψt_cont.aestronglyMeasurable
          (hMψ t ht0T) (fun η hη ↦ hR_van t ht0T η (by
            simpa [K, mem_closedBall, dist_eq, inv_one, one_mul, not_le] using hη)) ξ)
        ((continuous_iff_continuousAt.mpr fun η ↦ (hdP_cont.continuousAt
          ((isOpen_Ioi.prod isOpen_univ).mem_nhds
            ⟨mem_Ioi.mpr (by linarith [hr_pos] : s < t), mem_univ _⟩)).comp
          (continuousAt_const.prodMk continuousAt_id)).aestronglyMeasurable)
        (Eventually.of_forall fun η r hr ↦ by
          have hr_in := hsub_I (ball_subset_closedBall hr)
          by_cases hη : η ∈ K
          · have hm := hMP (r, η) (Set.mk_mem_prod (ball_subset_closedBall hr) hη)
            rw [Set.indicator_of_mem hη, Real.norm_eq_abs]
            exact (Real.norm_eq_abs _ ▸ hm).trans (le_max_left _ _)
          · rw [Set.indicator_of_notMem hη]
            have hgt : R < koranyiNorm η := by
              simpa [K, mem_closedBall, dist_eq, inv_one, one_mul, not_le] using hη
            have hev_u : (fun u : ℝ ↦
                heisenbergHeatKernel n (u - s) (ξ⁻¹ * η) * ψ u η) =ᶠ[𝓝 r] 0 := by
              filter_upwards [Ioo_mem_nhds hr_in.1 hr_in.2] with u hu
              simp [hR_van u (ht_dom u hu).2.2 η hgt]
            have h1 := (hdP_eq r hr_in η).deriv
            rw [hev_u.deriv_eq, Pi.zero_def, deriv_const'] at h1; rw [← h1, norm_zero])
        ((integrableOn_const (hs := hK_fin.ne)).integrable_indicator hK_meas)
        (Eventually.of_forall fun η r hr ↦ hdP_eq r (hsub_I (ball_subset_closedBall hr)) η)
      refine hraw.2.congr_deriv ?_
      have hprod_d : ∀ η : HeisenbergGroupN n, dP (t, η) =
          subLaplacian (fun w ↦ heisenbergHeatKernel n (t - s) (ξ⁻¹ * w)) η * ψ t η +
            heisenbergHeatKernel n (t - s) (ξ⁻¹ * η) * deriv (fun r ↦ ψ r η) t := fun η ↦ by
        have hk_t : HasDerivAt (fun u : ℝ ↦ heisenbergHeatKernel n (u - s) (ξ⁻¹ * η))
            (subLaplacian (fun w ↦ heisenbergHeatKernel n (t - s) (ξ⁻¹ * w)) η) t := by
          have h1 : HasDerivAt (fun u : ℝ ↦ heisenbergHeatKernel n u (ξ⁻¹ * η))
              (deriv (fun u ↦ heisenbergHeatKernel n u (ξ⁻¹ * η)) (t - s)) (t - s) :=
            (((contDiffOn_heisenbergHeatKernel_time hn (ξ⁻¹ * η)).contDiffAt
              (x := t - s) (isOpen_Ioi.mem_nhds hr_pos)).differentiableAt
              (by simp)).hasDerivAt
          rw [heatEq_heisenbergHeatKernel hn hr_pos,
            ← subLaplacian_comp_mul_left (heisenbergHeatKernel n (t - s)) ξ⁻¹ η] at h1
          exact (h1.comp t ((hasDerivAt_id t).sub_const s)).congr_deriv (mul_one _)
        exact (hdP_eq t ht η).unique (hk_t.mul (testFun_time_deriv_eq hψ t η))
      simp_rw [hprod_d]
      have hhk_c2 : ContDiff ℝ 2
          ((fun w : HeisenbergGroupN n ↦ heisenbergHeatKernel n (t - s) (ξ⁻¹ * w)) ∘
            equivProd.symm) := by
        have h1 := (contDiffOn_heisenbergHeatKernel_shift hn s ξ).comp
          (((contDiff_const (c := t)).prodMk contDiff_id).contDiffOn (s := univ))
          fun p _ ↦ ⟨mem_Ioi.mpr (by linarith [hr_pos] : s < t), mem_univ _⟩
        exact (contDiff_iff_contDiffAt.mpr fun p ↦ h1.contDiffAt (x := p) univ_mem).of_le
          (by norm_num : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
      have hsub_c2 : ∀ {f : HeisenbergGroupN n → ℝ}, ContDiff ℝ 2 (f ∘ equivProd.symm) →
          Continuous (subLaplacian f) := fun {f} hf2 ↦
        (funext (subLaplacian_def f) : subLaplacian f = _) ▸
          Finset.induction_on (Finset.univ : Finset (Fin n)) continuous_const fun j _ hj ih ↦ by
            simp_rw [Finset.sum_insert hj]
            exact ((continuous_leftFieldX_sq j hf2).add (continuous_leftFieldY_sq j hf2)).add ih
      have hsub_cont : Continuous (subLaplacian (ψ t)) := hsub_c2 (testFun_space_contDiff hψ t)
      have hsub_supp : HasCompactSupport (subLaplacian (ψ t)) :=
        (show subLaplacian (ψ t) = ∑ j : Fin n, fun η ↦
          leftFieldX j (leftFieldX j (ψ t)) η + leftFieldY j (leftFieldY j (ψ t)) η from
          funext fun η ↦ by simp [subLaplacian_def]) ▸ HasCompactSupport.finset_sum fun j _ ↦
            (hasCompactSupport_leftFieldX j (hasCompactSupport_leftFieldX j hψt_supp)).add
              (hasCompactSupport_leftFieldY j (hasCompactSupport_leftFieldY j hψt_supp))
      have hdt_eq : (fun η ↦ deriv (fun r ↦ ψ r η) t) =
          (fun η ↦ deriv (fun r ↦ ψ r η) t + subLaplacian (ψ t) η) - subLaplacian (ψ t) :=
        funext fun η ↦ by simp [Pi.sub_apply]
      have hker_cont : Continuous (fun η : HeisenbergGroupN n ↦
          heisenbergHeatKernel n (t - s) (ξ⁻¹ * η)) :=
        (continuous_heisenbergHeatKernel hn hr_pos).comp (continuous_const.inv.mul continuous_id)
      have hint1 := integrable_mul_of_compact_support (hsub_c2 hhk_c2) hψt_cont hψt_supp
      have hint2 := integrable_mul_of_compact_support hker_cont
        (hdt_eq ▸ (hD_cont.comp (continuous_const.prodMk continuous_id)).sub hsub_cont)
        (hdt_eq ▸ (hasCompactSupport_of_koranyiBound fun η hη ↦
          testFun_dt_add_subLaplacian_vanish hT_pos hψ hR_van ht0T hη).1.sub hsub_supp)
      rw [integral_add hint1 hint2,
        integral_subLaplacian_mul_eq hhk_c2 (testFun_space_contDiff hψ t) hψt_supp, add_comm,
        ← integral_add hint2 (integrable_mul_of_compact_support hker_cont hsub_cont hsub_supp)]
      refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_); ring
    have ht₀_in : t₀ ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
    have hi_G : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), Integrable (fun ξ ↦ g ξ * G t ξ) := fun t ht ↦
      ((hjoint_int t ht).2.integral_prod_right).congr (Eventually.of_forall fun ξ ↦ by
        dsimp [G, Function.uncurry]; simp_rw [mul_assoc]; rw [integral_const_mul])
    have hi_G' : Integrable (fun ξ ↦ g ξ * G' t₀ ξ) :=
      ((hjoint_int t₀ ht₀_in).1.integral_prod_right).congr (Eventually.of_forall fun ξ ↦ by
        dsimp [G', Function.uncurry]; simp_rw [mul_assoc]; rw [integral_const_mul])
    have houter := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (t₀ - δ) (t₀ + δ))
      (F := fun t ξ ↦ g ξ * G t ξ) (F' := fun t ξ ↦ g ξ * G' t ξ)
      (bound := fun ξ ↦ (‖g‖ * MD * (volume K).toReal) * bK ξ) (isOpen_Ioo.mem_nhds ht₀_in)
      (by filter_upwards [isOpen_Ioo.mem_nhds ht₀_in] with t ht
          exact (hi_G t ht).aestronglyMeasurable)
      (hi_G t₀ ht₀_in) hi_G'.aestronglyMeasurable
      (Eventually.of_forall fun ξ t ht ↦ by
        obtain ⟨hr_lo, hr_hi, ht0T⟩ := ht_dom t ht
        have hr_pos : 0 < t - s := hr₀.trans_le hr_lo
        rw [Real.norm_eq_abs, abs_mul]
        have hG'_bd : |G' t ξ| ≤ MD * (volume K).toReal * bK ξ := by
          dsimp [G']
          calc |∫ η : HeisenbergGroupN n, heisenbergHeatKernel n (t - s) (ξ⁻¹ * η) *
                  (deriv (fun r ↦ ψ r η) t + subLaplacian (ψ t) η)|
              ≤ ∫ η : HeisenbergGroupN n,
                  ‖heisenbergHeatKernel n (t - s) (ξ⁻¹ * η) *
                    (deriv (fun r ↦ ψ r η) t + subLaplacian (ψ t) η)‖ :=
                (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
            _ ≤ ∫ η : HeisenbergGroupN n, K.indicator (fun _ ↦ MD * bK ξ) η := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                  ((integrableOn_const (hs := hK_fin.ne)).integrable_indicator hK_meas)
                  (Eventually.of_forall fun η ↦ ?_)
                dsimp only; rw [Real.norm_eq_abs, abs_mul,
                  abs_of_nonneg (heisenbergHeatKernel_nonneg hn (t - s) _)]
                by_cases hη : η ∈ K
                · rw [Set.indicator_of_mem hη]
                  have hb := hbK_le hr_lo hr_hi ξ η; rw [Set.indicator_of_mem hη, mul_one] at hb
                  calc heisenbergHeatKernel n (t - s) (ξ⁻¹ * η) *
                        |deriv (fun r ↦ ψ r η) t + subLaplacian (ψ t) η|
                      ≤ bK ξ * MD := mul_le_mul hb (hMD t ht0T η hη) (abs_nonneg _)
                        ((heisenbergHeatKernel_nonneg hn (t - s) _).trans hb)
                    _ = MD * bK ξ := mul_comm _ _
                · rw [Set.indicator_of_notMem hη, testFun_dt_add_subLaplacian_vanish hT_pos hψ
                    hR_van ht0T
                    (by simpa [K, mem_closedBall, dist_eq, inv_one, one_mul, not_le] using hη),
                    abs_zero, mul_zero]
            _ = MD * (volume K).toReal * bK ξ := by
                rw [integral_indicator hK_meas, setIntegral_const, smul_eq_mul, Measure.real]; ring
        calc |g ξ| * |G' t ξ| ≤ ‖g‖ * (MD * (volume K).toReal * bK ξ) :=
              mul_le_mul (abs_zeroAtInfty_le_norm g ξ) hG'_bd (abs_nonneg _) (norm_nonneg _)
          _ = (‖g‖ * MD * (volume K).toReal) * bK ξ := by ring)
      (hbK_int.const_mul _) (Eventually.of_forall fun ξ t ht ↦ (hG_deriv ξ t ht).const_mul (g ξ))
    refine (houter.2.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ioo (t₀ - δ) (t₀ + δ), isOpen_Ioo.mem_nhds ht₀_in, hF_fubini⟩)).congr_deriv ?_
    dsimp [F', G']; simp_rw [← integral_const_mul, ← mul_assoc]
    rw [← integral_integral_swap (hjoint_int t₀ ht₀_in).1]
    refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
    dsimp only [Function.uncurry]; rw [integral_mul_const]
    have hr0_pos : 0 < t₀ - s := hr₀.trans_le (ht_dom t₀ ht₀_in).1
    change _ = heisenbergHeatSemigroup n (t₀ - s) (⇑g) η *
      (deriv (fun r ↦ ψ r η) t₀ + subLaplacian (ψ t₀) η)
    rw [heisenbergHeatSemigroup_of_pos (v := ⇑g) hr0_pos]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsT.le hF_cont hF_deriv
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hsT.le]))
  have hFT : F T = 0 := by dsimp [F]; simp [hψ.2.2]
  have hFs : F s = ∫ η : HeisenbergGroupN n, g η * ψ s η := by dsimp [F]; simp
  change (∫ η : HeisenbergGroupN n, g η * ψ s η) + (∫ t in s..T, F' t) = 0
  linarith [hftc, hFT, hFs]

private theorem duhamel_test_pairing {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T)
    {g : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hg : ContinuousOn g (Icc 0 T))
    {ψ : ℝ → HeisenbergGroupN n → ℝ} (hψ : IsSpaceTimeTestFunOn T ψ) :
    (∫ s in (0 : ℝ)..T, ∫ η : HeisenbergGroupN n, g s η * ψ s η) +
      (∫ t in (0 : ℝ)..T, ∫ η : HeisenbergGroupN n,
        (∫ s in (0 : ℝ)..t,
          heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (g s) η) *
          (deriv (fun r ↦ ψ r η) t + subLaplacian (ψ t) η)) = 0 := by
  obtain ⟨R, _, MD, hR_pos, _, hMD_nn, hR_van, _, hMD⟩ := testFun_compact_bounds hψ
  let K : Set (HeisenbergGroupN n) := closedBall 1 R
  have hK_meas : MeasurableSet K := isClosed_closedBall.measurableSet
  have hK_fin : volume K < ⊤ := volume_closedBall_lt_top (1 : HeisenbergGroupN n) R
  have hD_cont := continuous_testFun_dt_add_subLaplacian hψ
  obtain ⟨Mg₀, hMg₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let Mg : ℝ := max Mg₀ 0
  have hMg_bdd : ∀ s ∈ Icc 0 T, ‖g s‖ ≤ Mg := fun s hs ↦ (hMg₀ s hs).trans (le_max_left _ _)
  let H : ℝ → ℝ → ℝ := fun s t ↦ ∫ η : HeisenbergGroupN n,
    heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (g s) η *
      (deriv (fun r ↦ ψ r η) t + subLaplacian (ψ t) η)
  let H_tri : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ p.2 then H p.1 p.2 else 0
  have hH_pt_le : ∀ (s t : ℝ), s ∈ Icc 0 T → t ∈ Icc 0 T → ∀ η : HeisenbergGroupN n,
      ‖heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (g s) η *
        (deriv (fun r ↦ ψ r η) t + subLaplacian (ψ t) η)‖ ≤
      K.indicator (fun _ ↦ Mg * MD) η := fun s t hs ht η ↦ by
    by_cases hη : η ∈ K
    · rw [Set.indicator_of_mem hη, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (((abs_zeroAtInfty_le_norm _ η).trans
        (norm_heisenbergHeatSemigroupZeroAtInfty_le n hn _ _)).trans (hMg_bdd s hs))
        (hMD t ht η hη) (abs_nonneg _) (by dsimp [Mg]; positivity)
    · rw [Set.indicator_of_notMem hη, testFun_dt_add_subLaplacian_vanish hT hψ hR_van ht (by
        simpa [K, mem_closedBall, dist_eq, inv_one, one_mul, not_le] using hη),
        mul_zero, norm_zero]
  have hH_cont : ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 p.2) (Icc 0 T ×ˢ Icc 0 T) := by
    refine continuousOn_of_dominated (bound := K.indicator fun _ ↦ Mg * MD)
      (fun _ _ ↦ ((continuous_heisenbergHeatSemigroup_zeroAtInfty hn _ _).mul
        (hD_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (fun p hp ↦ Eventually.of_forall fun η ↦ hH_pt_le p.1 p.2 hp.1 hp.2 η)
      ((integrableOn_const (hs := hK_fin.ne)).integrable_indicator hK_meas)
      (Eventually.of_forall fun η ↦ ?_)
    have hpair : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 - p.1, g p.1)) (Icc 0 T ×ˢ Icc 0 T) :=
      ((continuous_snd.sub continuous_fst).continuousOn).prodMk
        (hg.comp continuous_fst.continuousOn fun _ hp ↦ hp.1)
    exact (continuousOn_eval_zeroAtInfty
      ((continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn hpair) η).mul
      (hD_cont.comp (continuous_snd.prodMk (continuous_const (y := η)))).continuousOn
  have hH_tri_int : Integrable H_tri
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) := by
    rw [Measure.prod_restrict]
    have hfin_box : IsFiniteMeasure (volume.restrict (Ioc 0 T ×ˢ Ioc 0 T)) :=
      ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top⟩
    have haesm : AEStronglyMeasurable H_tri (volume.restrict (Ioc 0 T ×ˢ Ioc 0 T)) := by
      have hIcc : AEStronglyMeasurable H_tri (volume.restrict (Icc 0 T ×ˢ Icc 0 T)) := by
        have hdiag_m : @MeasurableSet (ℝ × ℝ) Prod.instMeasurableSpace {p : ℝ × ℝ | p.1 ≤ p.2} :=
          measurableSet_le measurable_fst measurable_snd
        have hpw : AEStronglyMeasurable ({p : ℝ × ℝ | p.1 ≤ p.2}.piecewise
            (fun p ↦ H p.1 p.2) (fun _ ↦ 0)) (volume.restrict (Icc 0 T ×ˢ Icc 0 T)) :=
          AEStronglyMeasurable.piecewise hdiag_m.nullMeasurableSet
            ((hH_cont.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)).mono_measure
              Measure.restrict_le_self)
            aestronglyMeasurable_const
        exact hpw.congr (Eventually.of_forall fun p ↦ by
          by_cases hle : p.1 ≤ p.2 <;> simp [Set.piecewise, H_tri, hle])
      exact hIcc.mono_measure (Measure.restrict_mono
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) le_rfl)
    refine (integrable_const (Mg * MD * (volume K).toReal)
      (μ := volume.restrict (Ioc 0 T ×ˢ Ioc 0 T))).mono' haesm
      (ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ ?_)
    have hp_icc : p ∈ Icc 0 T ×ˢ Icc 0 T := ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
    dsimp only [H_tri]; split_ifs with hle
    · rw [Real.norm_eq_abs]
      calc |H p.1 p.2| ≤ ∫ η : HeisenbergGroupN n, K.indicator (fun _ ↦ Mg * MD) η :=
            (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              ((integrableOn_const (hs := hK_fin.ne)).integrable_indicator hK_meas)
              (Eventually.of_forall fun η ↦ hH_pt_le p.1 p.2 hp_icc.1 hp_icc.2 η))
        _ = Mg * MD * (volume K).toReal := by
            rw [integral_indicator hK_meas, setIntegral_const, smul_eq_mul, Measure.real]; ring
    · simp only [norm_zero]; dsimp [Mg]; positivity
  have hswap : (∫ s in (0 : ℝ)..T, ∫ t in s..T, H s t) =
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, H s t := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    have h1 : (∫ s in Ioc 0 T, ∫ t in s..T, H s t) =
        ∫ s in Ioc 0 T, ∫ t in Ioc 0 T, H_tri (s, t) :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [intervalIntegral.integral_of_le hs.2, ← integral_Icc_eq_integral_Ioc,
          show Icc s T = Ioc 0 T ∩ Ici s from Set.ext fun t ↦
            ⟨fun h ↦ ⟨⟨hs.1.trans_le h.1, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩,
          ← setIntegral_indicator measurableSet_Ici]
        exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
          by_cases hst : s ≤ t <;> simp [H_tri, hst]
    have h2 : (∫ t in Ioc 0 T, ∫ s in (0 : ℝ)..t, H s t) =
        ∫ t in Ioc 0 T, ∫ s in Ioc 0 T, H_tri (s, t) :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [intervalIntegral.integral_of_le ht.1.le,
          show Ioc 0 t = Ioc 0 T ∩ Iic t from Set.ext fun s ↦
            ⟨fun h ↦ ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩,
          ← setIntegral_indicator measurableSet_Iic]
        exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
          by_cases hst : s ≤ t <;> simp [H_tri, hst]
    rw [h1, h2]; exact integral_integral_swap hH_tri_int
  have hinner_fubini : ∀ t ∈ Icc 0 T,
      (∫ η : HeisenbergGroupN n,
        (∫ s in (0 : ℝ)..t, heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (g s) η) *
          (deriv (fun r ↦ ψ r η) t + subLaplacian (ψ t) η)) =
      ∫ s in (0 : ℝ)..t, H s t := by
    intro t ht; rw [intervalIntegral.integral_of_le ht.1]; dsimp [H]
    simp_rw [intervalIntegral.integral_of_le ht.1, ← integral_mul_const]
    have hsg_c : ContinuousOn
        (fun q : HeisenbergGroupN n × ℝ ↦
          heisenbergHeatSemigroupZeroAtInfty n hn (t - q.2) (g q.2) q.1) (univ ×ˢ Icc 0 t) := by
      have hF := (continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
        ((((continuous_const (y := t)).sub continuous_snd).continuousOn).prodMk
          (hg.comp continuous_snd.continuousOn
            (fun (q : HeisenbergGroupN n × ℝ) (hq : q ∈ univ ×ˢ Icc 0 t) ↦
              ⟨hq.2.1, hq.2.2.trans ht.2⟩)))
      rw [Metric.continuousOn_iff] at hF ⊢; intro q₀ hq₀ ε hε
      obtain ⟨δ₁, hδ₁, hF_lt⟩ := hF q₀ hq₀ (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, hq₀_lt⟩ := Metric.continuous_iff.mp
        (map_continuous (heisenbergHeatSemigroupZeroAtInfty n hn (t - q₀.2) (g q₀.2))) q₀.1
        (ε / 2) (half_pos hε)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq hd ↦ ?_⟩; rw [Real.dist_eq]
      have h1 := (abs_zeroAtInfty_le_norm _ q.1).trans_lt
        (by simpa [dist_eq_norm] using hF_lt q hq (lt_of_lt_of_le hd (min_le_left _ _)))
      have h2 : dist (heisenbergHeatSemigroupZeroAtInfty n hn (t - q₀.2) (g q₀.2) q.1)
          (heisenbergHeatSemigroupZeroAtInfty n hn (t - q₀.2) (g q₀.2) q₀.1) < ε / 2 :=
        hq₀_lt q.1 ((le_max_left (dist q.1 q₀.1) (dist q.2 q₀.2)).trans_lt
          ((Prod.dist_eq (x := q) (y := q₀) ▸ hd).trans_le (min_le_right _ _)))
      rw [Real.dist_eq] at h2
      simp only [FunLike.coe_sub, Pi.sub_apply] at h1
      linarith [abs_sub_le (heisenbergHeatSemigroupZeroAtInfty n hn (t - q.2) (g q.2) q.1)
        (heisenbergHeatSemigroupZeroAtInfty n hn (t - q₀.2) (g q₀.2) q.1)
        (heisenbergHeatSemigroupZeroAtInfty n hn (t - q₀.2) (g q₀.2) q₀.1)]
    have hres_eq : ((volume (α := HeisenbergGroupN n)).prod (volume.restrict (Ioc 0 t))).restrict
        (univ ×ˢ Ioc 0 t) =
        (volume (α := HeisenbergGroupN n)).prod (volume.restrict (Ioc 0 t)) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ,
        Measure.restrict_restrict measurableSet_Ioc, inter_self]
    have haesm := ((hsg_c.mono (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)).mul
      ((hD_cont.comp ((continuous_const (y := t)).prodMk continuous_fst)).continuousOn
        )).aestronglyMeasurable (μ := volume.prod (volume.restrict (Ioc 0 t)))
      (MeasurableSet.univ.prod measurableSet_Ioc)
    rw [hres_eq] at haesm
    have hdom_p : Integrable (fun q : HeisenbergGroupN n × ℝ ↦ K.indicator (fun _ ↦ Mg * MD) q.1)
        (volume.prod (volume.restrict (Ioc 0 t))) := by
      have : IsFiniteMeasure (volume.restrict (Ioc 0 t)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      rw [integrable_prod_iff]
      · refine ⟨Eventually.of_forall fun x ↦ integrable_const (μ := volume.restrict (Ioc 0 t))
            (K.indicator (fun _ ↦ Mg * MD) x), ?_⟩
        simp only [Real.norm_eq_abs, integral_const, MeasurableSet.univ, measureReal_restrict_apply,
          univ_inter, smul_eq_mul]
        have hrew : (fun x : HeisenbergGroupN n ↦
            volume.real (Ioc 0 t) * |K.indicator (fun _ ↦ Mg * MD) x|) =
            K.indicator fun _ ↦ volume.real (Ioc 0 t) * (Mg * MD) := by
          ext x; by_cases hx : x ∈ K
          · simp only [hx, Set.indicator_of_mem, abs_mul, abs_of_nonneg hMD_nn]
            rw [abs_of_nonneg (le_max_right Mg₀ 0)]
          · simp only [hx, not_false_eq_true, Set.indicator_of_notMem, abs_zero, mul_zero]
        rw [hrew]
        exact (integrableOn_const (C := volume.real (Ioc 0 t) * (Mg * MD))
          (hs := hK_fin.ne)).integrable_indicator hK_meas
      · exact (aestronglyMeasurable_const.indicator hK_meas).comp_aemeasurable
          continuous_fst.aemeasurable
    exact integral_integral_swap (hdom_p.mono' haesm ((hres_eq ▸ ae_restrict_mem
      (MeasurableSet.univ.prod measurableSet_Ioc)).mono fun ⟨η, s⟩ hq ↦
      hH_pt_le s t ⟨hq.2.1.le, hq.2.2.trans ht.2⟩ ht η))
  have hae : ∀ᵐ s ∂volume, s ∈ uIoc 0 T → s ∈ Ioo 0 T := by
    rw [uIoc_of_le hT.le, ae_iff]; refine measure_mono_null (fun s hs ↦ ?_) (measure_singleton T)
    simp only [not_imp, mem_Ioc, mem_Ioo, not_and_or, not_lt] at hs
    exact mem_singleton_iff.mpr (le_antisymm hs.1.2 (hs.2.resolve_left (not_le.mpr hs.1.1)))
  have h1_int := intervalIntegrable_pairing_zero hT hR_pos hR_van hg hψ
  have hpair_ae : ∀ᵐ s ∂volume, s ∈ uIoc 0 T →
      (∫ η, g s η * ψ s η) + (∫ t in s..T, H s t) = 0 := by
    filter_upwards [hae] with s hs h_ioc
    exact heatSemigroup_test_pairing hn (g s) (hs h_ioc).1.le (hs h_ioc).2 hψ
  have h2_int : IntervalIntegrable (fun s : ℝ ↦ ∫ t in s..T, H s t) volume 0 T :=
    h1_int.neg.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (by
      filter_upwards [hpair_ae] with s hs h_ioc
      exact (eq_neg_of_add_eq_zero_right (hs h_ioc)).symm))
  have hsum_zero : (∫ s in (0 : ℝ)..T, ((∫ η, g s η * ψ s η) + (∫ t in s..T, H s t))) = 0 := by
    rw [intervalIntegral.integral_congr_ae hpair_ae, intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_add h1_int h2_int, hswap,
    intervalIntegral.integral_congr fun t ht ↦ (hinner_fubini t (uIcc_of_le hT.le ▸ ht)).symm]
    at hsum_zero
  exact hsum_zero

private theorem heatDuhamel_eval_continuousOn {n : ℕ} (hn : 1 ≤ n) {T : ℝ}
    {g : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t,
      heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (g s)) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n,
      (∫ s in (0 : ℝ)..t, heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (g s)) η =
        ∫ s in (0 : ℝ)..t, heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (g s) η :=
  ⟨continuousOn_heatDuhamel hn hg, fun _ ht η ↦ zeroAtInfty_intervalIntegral_apply
    (ContinuousOn.intervalIntegrable (uIcc_of_le ht.1 ▸
      (continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
        (((continuous_const.sub continuous_id).continuousOn).prodMk
          (hg.mono (Icc_subset_Icc_right ht.2))))) η⟩

/-- **Weak formulation of mild solutions (`FK22072025.tex`, Section 4, line 643)**: every continuous
mild solution $u \in C([0, T], C_0(\mathbf{H}_n))$ of `\eqref{1}` is a space-time weak solution
on $[0, T] \times \mathbf{H}_n$. -/
theorem weak_formulation_of_isMildSolutionOn {n : ℕ} (hn : 1 ≤ n)
    {p₁ p₂ γ T : ℝ} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hγ : γ < 1) (hT : 0 < T)
    {u₀ : C₀(HeisenbergGroupN n, ℝ)} {u : ℝ → C₀(HeisenbergGroupN n, ℝ)}
    (hu : IsMildSolutionOn hn hp₁ hp₂ γ u₀ T u) : IsWeakSolutionOn p₁ p₂ γ u₀ T u := by
  refine ⟨hu.1, fun ψ hψ ↦ ?_⟩
  obtain ⟨R, _, MD, hR_pos, _, hMD_nn, hR_van, _, hMD⟩ := testFun_compact_bounds hψ
  let K : Set (HeisenbergGroupN n) := closedBall 1 R
  have hK_meas : MeasurableSet K := isClosed_closedBall.measurableSet
  have hK_fin : volume K < ⊤ := volume_closedBall_lt_top (1 : HeisenbergGroupN n) R
  have hD_cont := continuous_testFun_dt_add_subLaplacian hψ
  let hf := isPowerLipschitz_signedPower hp₁; let hg := isPowerLipschitz_signedPower hp₂
  let g₁ : ℝ → C₀(HeisenbergGroupN n, ℝ) := memoryTerm hf hp₁ (signedPower_zero p₁) γ u
  let g₂ : ℝ → C₀(HeisenbergGroupN n, ℝ) :=
    fun s ↦ hg.compZeroAtInfty hp₂ (signedPower_zero p₂) (u s)
  have hg₁_cont : ContinuousOn g₁ (Icc 0 T) :=
    continuousOn_memoryTerm hf hp₁ (signedPower_zero p₁) hγ hu.1
  have hg₂_cont : ContinuousOn g₂ (Icc 0 T) := by
    obtain ⟨Mu₀, hMu₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.1
    let Mu : ℝ := max Mu₀ 0; let L : ℝ := 2 * p₂ * (Mu + 1) ^ (p₂ - 1) + 1
    have hL : 0 < L := by dsimp [L]; positivity
    have hu1 := hu.1; rw [Metric.continuousOn_iff] at hu1 ⊢; intro s₀ hs₀ ε hε
    obtain ⟨δ, hδ, hδ_lt⟩ := hu1 s₀ hs₀ (min 1 (ε / L)) (lt_min zero_lt_one (div_pos hε hL))
    refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩; have hsd := hδ_lt s hs hdist; rw [dist_eq_norm] at hsd ⊢
    have hns₀ : ‖u s₀‖ ≤ Mu := (hMu₀ s₀ hs₀).trans (le_max_left _ _)
    have hns : ‖u s‖ ≤ Mu + 1 := by
      have htri := norm_add_le (u s₀) (u s - u s₀); rw [add_sub_cancel] at htri
      linarith [hns₀, (lt_of_lt_of_le hsd (min_le_left _ _)).le]
    have hpow := add_le_add (Real.rpow_le_rpow (norm_nonneg _) hns (sub_nonneg.mpr hp₂.le))
      (Real.rpow_le_rpow (norm_nonneg _) (by linarith : ‖u s₀‖ ≤ Mu + 1) (sub_nonneg.mpr hp₂.le))
    calc ‖g₂ s - g₂ s₀‖ ≤ p₂ * ‖u s - u s₀‖ * (‖u s‖ ^ (p₂ - 1) + ‖u s₀‖ ^ (p₂ - 1)) :=
          hg.norm_compZeroAtInfty_sub_le hp₂ (signedPower_zero p₂) (u s) (u s₀)
      _ ≤ L * ‖u s - u s₀‖ := by
          have := mul_le_mul_of_nonneg_left hpow (mul_nonneg hg.1 (norm_nonneg (u s - u s₀)))
          dsimp [L]; nlinarith [norm_nonneg (u s - u s₀)]
      _ < ε := (mul_lt_mul_of_pos_left (lt_of_lt_of_le hsd (min_le_right _ _)) hL).trans_eq
          (mul_div_cancel₀ ε hL.ne')
  let D : ℝ → HeisenbergGroupN n → ℝ := fun t η ↦ deriv (fun s ↦ ψ s η) t + subLaplacian (ψ t) η
  let J₀ : ℝ → ℝ := fun t ↦ ∫ η, heisenbergHeatSemigroupZeroAtInfty n hn (t - 0) u₀ η * D t η
  let J₁ : ℝ → ℝ := fun t ↦ ∫ η,
    (∫ s in (0 : ℝ)..t, heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (g₁ s) η) * D t η
  let J₂ : ℝ → ℝ := fun t ↦ ∫ η,
    (∫ s in (0 : ℝ)..t, heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (g₂ s) η) * D t η
  have hJ₀_int : IntervalIntegrable J₀ volume 0 T :=
    (continuousOn_semigroup_mul_test hn le_rfl hT.le hR_pos u₀ hD_cont
      fun t ht _ hη ↦ testFun_dt_add_subLaplacian_vanish hT hψ hR_van ht hη)
      |>.intervalIntegrable_of_Icc hT.le
  have hJ_int_of : ∀ (g : ℝ → C₀(HeisenbergGroupN n, ℝ)), ContinuousOn g (Icc 0 T) →
      IntervalIntegrable (fun t : ℝ ↦ ∫ η,
        (∫ s in (0 : ℝ)..t, heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (g s) η) * D t η)
        volume 0 T := by
    intro g hg_c; obtain ⟨Mg₀, hMg₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_c
    let Mg : ℝ := max Mg₀ 0; refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hT.le]
    obtain ⟨hIg_cont, hIg_eq⟩ := heatDuhamel_eval_continuousOn hn hg_c
    refine continuousOn_of_dominated (bound := K.indicator fun _ ↦ (T * Mg) * MD)
      (fun t ht ↦ by simp_rw [← hIg_eq t ht]; exact ((map_continuous _).mul
        (hD_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (fun t ht ↦ Eventually.of_forall fun η ↦ ?_)
      ((integrableOn_const (hs := hK_fin.ne)).integrable_indicator hK_meas)
      (Eventually.of_forall fun η ↦
        ((continuousOn_eval_zeroAtInfty hIg_cont η).congr fun t ht ↦ (hIg_eq t ht η).symm).mul
          (hD_cont.comp (continuous_id.prodMk (continuous_const (y := η)))).continuousOn)
    rw [← hIg_eq t ht η]; by_cases hη : η ∈ K
    · rw [Set.indicator_of_mem hη, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ((abs_zeroAtInfty_le_norm _ η).trans
        ((intervalIntegral.norm_integral_le_of_norm_le ht.1
          (Eventually.of_forall fun s hs ↦
            (norm_heisenbergHeatSemigroupZeroAtInfty_le n hn _ _).trans
              ((hMg₀ s ⟨hs.1.le, hs.2.trans ht.2⟩).trans (le_max_left Mg₀ 0)))
          intervalIntegrable_const).trans
          (by simpa using mul_le_mul_of_nonneg_right ht.2 (le_max_right Mg₀ 0))))
        (hMD t ht η hη) (abs_nonneg _) (by positivity)
    · dsimp [D]; rw [Set.indicator_of_notMem hη, testFun_dt_add_subLaplacian_vanish hT hψ hR_van ht
        (by simpa [K, mem_closedBall, dist_eq, inv_one, one_mul, not_le] using hη),
        mul_zero, abs_zero]
  have hJ₁_int := hJ_int_of g₁ hg₁_cont; have hJ₂_int := hJ_int_of g₂ hg₂_cont
  have hsplit_u : (∫ t in (0 : ℝ)..T, ∫ η, u t η * D t η) =
      (∫ t in (0 : ℝ)..T, J₀ t) + (∫ t in (0 : ℝ)..T, J₁ t) + (∫ t in (0 : ℝ)..T, J₂ t) := by
    rw [← intervalIntegral.integral_add hJ₀_int hJ₁_int,
      ← intervalIntegral.integral_add (hJ₀_int.add hJ₁_int) hJ₂_int]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_; rw [uIcc_of_le hT.le] at ht
    have hD_supp := (hasCompactSupport_of_koranyiBound fun η hη ↦
      testFun_dt_add_subLaplacian_vanish hT hψ hR_van ht hη).1
    have hDt_cont : Continuous (D t) := hD_cont.comp (continuous_const.prodMk continuous_id)
    have hcont_duhamel : ∀ (g : ℝ → C₀(HeisenbergGroupN n, ℝ)), ContinuousOn g (Icc 0 T) →
        Continuous (fun η : HeisenbergGroupN n ↦
          ∫ s in (0 : ℝ)..t, heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (g s) η) :=
      fun g hg_c ↦ (funext fun η ↦ ((heatDuhamel_eval_continuousOn hn hg_c).2 t ht η).symm :
        (fun η ↦ ∫ s in (0 : ℝ)..t, heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (g s) η) =
          _) ▸ map_continuous _
    have hi₀ := integrable_mul_of_compact_support
      (map_continuous (heisenbergHeatSemigroupZeroAtInfty n hn (t - 0) u₀)) hDt_cont hD_supp
    have hi₁ := integrable_mul_of_compact_support (hcont_duhamel g₁ hg₁_cont) hDt_cont hD_supp
    have hi₂ := integrable_mul_of_compact_support (hcont_duhamel g₂ hg₂_cont) hDt_cont hD_supp
    have hpt : (∫ η, u t η * D t η) = ∫ η,
        (heisenbergHeatSemigroupZeroAtInfty n hn (t - 0) u₀ η * D t η +
          (∫ s in (0 : ℝ)..t,
            heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (g₁ s) η) * D t η) +
          (∫ s in (0 : ℝ)..t,
            heisenbergHeatSemigroupZeroAtInfty n hn (t - s) (g₂ s) η) * D t η := by
      refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
      have hu_t := hu.2 t ht; rw [duhamelOperator_def] at hu_t
      have he1 := (heatDuhamel_eval_continuousOn hn hg₁_cont).2 t ht η
      have he2 := (heatDuhamel_eval_continuousOn hn hg₂_cont).2 t ht η
      rw [hu_t, sub_zero]; simp only [FunLike.coe_add, Pi.add_apply]; rw [he1, he2]
      dsimp [g₁, g₂]; ring
    dsimp only [J₀, J₁, J₂]; rw [hpt]
    exact (integral_add (hi₀.add hi₁) hi₂).trans (congrArg (· + _) (integral_add hi₀ hi₁))
  have hnonlin_eq : (∫ t in (0 : ℝ)..T, ∫ η,
      ((∫ τ in (0 : ℝ)..t, (t - τ) ^ (-γ) * signedPower p₁ (u τ η)) +
        signedPower p₂ (u t η)) * ψ t η) =
      (∫ s in (0 : ℝ)..T, ∫ η, g₁ s η * ψ s η) + (∫ s in (0 : ℝ)..T, ∫ η, g₂ s η * ψ s η) := by
    rw [← intervalIntegral.integral_add
      (intervalIntegrable_pairing_zero hT hR_pos hR_van hg₁_cont hψ)
      (intervalIntegrable_pairing_zero hT hR_pos hR_van hg₂_cont hψ)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_; rw [uIcc_of_le hT.le] at ht
    have hψt_supp := (hasCompactSupport_of_koranyiBound (hR_van t ht)).1
    have hψt_cont := continuous_of_contDiff_prodSpace (testFun_space_contDiff hψ t)
    rw [← integral_add (integrable_mul_of_compact_support (map_continuous (g₁ t)) hψt_cont hψt_supp)
      (integrable_mul_of_compact_support (map_continuous (g₂ t)) hψt_cont hψt_supp)]
    refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_); dsimp only
    rw [← memoryTerm_apply hf hp₁ (signedPower_zero p₁) γ
      (intervalIntegrable_memory_integrand hf hp₁ (signedPower_zero p₁) hγ ht.1 ht.2 hu.1) η]
    dsimp [g₁, g₂]; simp [add_mul]
  linarith [hsplit_u, heatSemigroup_test_pairing hn u₀ le_rfl hT hψ,
    duhamel_test_pairing hn hT hg₁_cont hψ, duhamel_test_pairing hn hT hg₂_cont hψ, hnonlin_eq]

end WeakFormulation

end Papers.arxiv_2507_16411
