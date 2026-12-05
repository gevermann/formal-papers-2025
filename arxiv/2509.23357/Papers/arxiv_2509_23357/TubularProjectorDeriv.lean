module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, Zebang Shen, Riccardo de
   Santi, Niao He, Florian Doerfler, "Landing with the Score: Riemannian Optimization through
   Denoising", arXiv:2509.23357 (v2), https://arxiv.org/abs/2509.23357. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23357.TubularProjector

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Second Derivative of the Tubular Projector (Lemma 12) and $\mathbb{S}^1$ Witnesses

Formalizes Lemma 12 (`lem:projectorSecondDerivativeNorm`) from Appendix B.1
(`sec:manifoldConcepts`) and concrete $\mathbb{S}^1$ projector witnesses of `arXiv:2509.23357v2`
under standard Lean axioms
inside `namespace Papers.«arxiv-2509.23357»`:

- `norm_fderiv_projJacobian_le`, `bddAbove_norm_fderiv_projJacobian_tubularNhbd`,
  `norm_projJacobian_sub_le_of_segment`: Lemma 12 pointwise, uniform, and segment-Lipschitz bounds
  on $\|P_0'(x)\|$ over $\mathcal{T}(\tau)$.
- `projJacobian_unitCircle_of_mem`, `erratum_norm_projJacobian_unitCircle_ne`: $\mathbb{S}^1$
  tangent-projector identity and Lemma 10 spectral-norm counterexample at
  $x = \frac{3}{2} e_1 \in \mathcal{T}(3/4)$ giving $\|P_0(x)\| = 2/3 \ne 1$.
-/

public section

namespace Papers.arxiv_2509_23357

open Filter Function Manifold MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient Manifold Matrix NNReal RealInnerProductSpace Topology

noncomputable section

variable {d k r : ℕ} {τ M_bound : ℝ} {M : Set (EuclideanSpace ℝ (Fin d))}

/-! ### 1. Lemma 12: Second Derivative Bound on $P_0'(x)$ -/

private theorem fderiv_fderiv_inner_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {A B : E → F} {x : E} (hA : ContDiffAt ℝ 2 A x) (hB : ContDiffAt ℝ 2 B x) (w₁ w₂ : E) :
    fderiv ℝ (fderiv ℝ fun y ↦ ⟪A y, B y⟫) x w₂ w₁ =
      ⟪A x, fderiv ℝ (fderiv ℝ B) x w₂ w₁⟫ + ⟪fderiv ℝ A x w₂, fderiv ℝ B x w₁⟫ +
        (⟪fderiv ℝ (fderiv ℝ A) x w₂ w₁, B x⟫ + ⟪fderiv ℝ A x w₁, fderiv ℝ B x w₂⟫) := by
  let g₁ : E → ℝ := fun y ↦ ⟪A y, fderiv ℝ B y w₁⟫
  let g₂ : E → ℝ := fun y ↦ ⟪fderiv ℝ A y w₁, B y⟫
  have hev : (fun y ↦ fderiv ℝ (fun t ↦ ⟪A t, B t⟫) y w₁) =ᶠ[𝓝 x] g₁ + g₂ := by
    filter_upwards [(hA.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp),
      (hB.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp)] with y hyA hyB
    exact DFunLike.congr_fun
      (((innerSL ℝ).hasFDerivAt.comp y hyA.hasFDerivAt).clm_apply hyB.hasFDerivAt).fderiv w₁
  have h12 := (((innerSL ℝ).hasFDerivAt.comp x
    (hA.differentiableAt (by simp)).hasFDerivAt).clm_apply
    (hB.hasFDerivAt_fderiv_apply (by norm_num) w₁)).add
    (((innerSL ℝ).hasFDerivAt.comp x (hA.hasFDerivAt_fderiv_apply (by norm_num) w₁)).clm_apply
      (hB.differentiableAt (by simp)).hasFDerivAt)
  have heval := DFunLike.congr_fun ((h12.congr_of_eventuallyEq hev).unique
    ((((innerSL ℝ).contDiff.contDiffAt.comp x hA).clm_apply hB).hasFDerivAt_fderiv_apply
      (by norm_num) w₁)).symm w₂
  change fderiv ℝ (fderiv ℝ fun y ↦ ⟪A y, B y⟫) x w₂ w₁ =
    (⟪A x, fderiv ℝ (fderiv ℝ B) x w₂ w₁⟫ + ⟪fderiv ℝ A x w₂, fderiv ℝ B x w₁⟫) +
      (⟪fderiv ℝ A x w₁, fderiv ℝ B x w₂⟫ + ⟪fderiv ℝ (fderiv ℝ A) x w₂ w₁, B x⟫) at heval
  linarith

private lemma abs_inner_d2_apply_le {T E : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : T →L[ℝ] T →L[ℝ] E} {z' : E →L[ℝ] T}
    {C A : ℝ} (hC : ‖B‖ ≤ C) (hA : ‖z'‖ ≤ A) (w₁ w₂ : E) (v : T) :
    |⟪w₂, B (z' w₁) v⟫| ≤ C * A * ‖w₁‖ * ‖w₂‖ * ‖v‖ :=
  have hC0 : 0 ≤ C := (norm_nonneg B).trans hC
  have h2 := (z'.le_opNorm w₁).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg w₁))
  have h3 : ‖B (z' w₁) v‖ ≤ C * (A * ‖w₁‖) * ‖v‖ :=
    (opNorm_bilin_le hC (z' w₁) v).trans (by gcongr)
  (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left h3 (norm_nonneg w₂)).trans_eq (by ring))

private theorem norm_fderiv_projJacobian_apply_le (hM : InManifoldClass k r τ M_bound M)
    (hr : 3 ≤ r) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tubularNhbd M τ)
    (w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    let A := (1 - τ * invReach M)⁻¹
    ‖fderiv ℝ (projJacobian M) x w₂ w₁‖ ≤
      A ^ 2 * (3 * invReach M + τ * M_bound * A) * ‖w₁‖ * ‖w₂‖ := by
  intro A; let p := Metric.nearestPointProj M x; let T := tangentSubspace M p
  let E := EuclideanSpace ℝ (Fin d); let ψ := mongeChart M p
  have hx_tube := ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 hM.2.2.2.2.1.le hx
  have hpM := (nearestPointProj_mem_and_norm_eq_of_lt hM.1 hM.2.1.isClosed hx_tube).1
  have hpx_lt : ‖p - x‖ < τ := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact dist_nearestPointProj_lt_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hM.2.2.2.2.1.le hx
  have hτ_pos : 0 < τ := lt_of_le_of_lt (norm_nonneg _) hpx_lt
  have hA_pos : 0 < A := inv_pos.mpr (sub_pos.mpr (mul_invReach_lt_one hτ_pos.le hM.2.2.2.2.1))
  have hr2 : 2 ≤ r := le_trans (by decide : 2 ≤ 3) hr
  obtain ⟨z_map, hz_cd, hz_x, hπ_eq, horth, hz_fd⟩ := localMongeImplicit hM hr2 hx_tube
  have hz_cd2 : ContDiffAt ℝ 2 z_map x := hz_cd.of_le (by exact_mod_cast (show 2 ≤ r - 1 by omega))
  have hψ_cd3 := mongeChart_cdAt0 hM hr hpM
  have hψ_cd2 : ContDiffAt ℝ 2 ψ 0 := hψ_cd3.of_le (by norm_num)
  have hd3_ψ : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) 0‖ ≤ M_bound := by
    rw [← norm_iteratedFDeriv_one (f := fderiv ℝ (fderiv ℝ ψ)),
      norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact (hM.2.2.2.2.2.2 p hpM).2 3 (by decide) hr 0 (Metric.mem_ball_self (mongeRadius_pos hM))
  have hd2_ψ := norm_secondFDeriv_mongeChart_zero_le_invReach hM hr2 hpM
  have hd2_orth_left : ∀ a b t : T, ⟪(t : E), fderiv ℝ (fderiv ℝ ψ) 0 a b⟫ = 0 := fun a b t ↦ by
    have hN : fderiv ℝ (fderiv ℝ ψ) 0 a b ∈ normalSubspace M p := by
      dsimp only [p]; rw [(secondFDeriv_mongeChart_zero_eq_secondFundamentalForm hM hr2 hpM).2]
      have h1 := TauCeti.secondFundamentalForm_apply_mem_orthogonal (𝕜 := ℝ) ψ 0 a b
      rw [fderiv_mongeChart_zero hM hr2 hpM] at h1
      simpa [normalSubspace_def, Submodule.mem_orthogonal] using h1
    exact (mem_normalSubspace_iff.mp hN) _ t.2
  have hz'_norm : ‖fderiv ℝ z_map x‖ ≤ A := by
    rw [hz_fd]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul
      (norm_sqDistHessianEquiv_symm_le_of_mem_tubularNhbd hM hr2 hM.2.2.2.2.1 hx)
      T.orthogonalProjectionOnto_norm_le (norm_nonneg _) hA_pos.le).trans_eq (mul_one A))
  let z' := fderiv ℝ z_map x; let z'' := fderiv ℝ (fderiv ℝ z_map) x
  let v := sqDistHessian M x (z'' w₂ w₁); let φ_v : T → E := fun z ↦ fderiv ℝ ψ z v
  have hA_cd : ContDiffAt ℝ 2 (fun y : E ↦ ψ (z_map y) - y) x :=
    ((hz_x ▸ hψ_cd2).comp x hz_cd2).sub contDiffAt_id
  have hφv_cd : ContDiffAt ℝ 2 φ_v 0 := (ContinuousLinearMap.apply ℝ E v).contDiff.contDiffAt.comp 0
    (hψ_cd3.fderiv_right (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3))
  have hB_cd : ContDiffAt ℝ 2 (fun y : E ↦ fderiv ℝ ψ (z_map y) v) x :=
    (hz_x ▸ hφv_cd).comp x hz_cd2
  have h1_eval := fderiv_fderiv_inner_apply hA_cd hB_cd w₁ w₂
  have h0_inner : fderiv ℝ (fderiv ℝ fun y : E ↦ ⟪ψ (z_map y) - y, fderiv ℝ ψ (z_map y) v⟫)
      x w₂ w₁ = 0 := by
    rw [(Filter.EventuallyEq.fderiv (show (fun y : E ↦ ⟪ψ (z_map y) - y, fderiv ℝ ψ (z_map y) v⟫)
      =ᶠ[𝓝 x] 0 from horth.mono fun y hy ↦ hy v)).fderiv_eq]; simp
  rw [h0_inner] at h1_eval
  have hAx : ψ (z_map x) - x = p - x := by
    dsimp [ψ]; rw [hz_x, mongeChart_apply_zero hM hr2 hpM]
  have hBx : fderiv ℝ ψ (z_map x) v = (v : E) := by
    rw [hz_x, fderiv_mongeChart_zero hM hr2 hpM]; rfl
  have hfA : ∀ w : E, fderiv ℝ (fun y : E ↦ ψ (z_map y) - y) x w = (z' w : E) - w := fun w ↦ by
    change fderiv ℝ ((ψ ∘ z_map) - id) x w = _
    have hψ_diff : DifferentiableAt ℝ ψ (z_map x) := by
      rw [hz_x]; exact hψ_cd2.differentiableAt (by simp)
    rw [((hψ_diff.hasFDerivAt.comp x
      (hz_cd2.differentiableAt (by simp)).hasFDerivAt).sub (hasFDerivAt_id x)).fderiv, hz_x,
      fderiv_mongeChart_zero hM hr2 hpM]; simp [z']
  have hf2A : fderiv ℝ (fderiv ℝ fun y : E ↦ ψ (z_map y) - y) x w₂ w₁ =
      fderiv ℝ (fderiv ℝ ψ) 0 (z' w₂) (z' w₁) + (z'' w₂ w₁ : E) := by
    have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (ψ ∘ z_map) y :=
      (((hz_x ▸ hψ_cd2).comp x hz_cd2).eventually (by simp)).mono fun _ h ↦
        h.differentiableAt (by simp)
    change fderiv ℝ (fderiv ℝ fun y ↦ (ψ ∘ z_map) y - (ContinuousLinearMap.id ℝ E) y) x
      w₂ w₁ = _
    rw [TauCeti.fderiv_fderiv_sub_clm hev (ContinuousLinearMap.id ℝ E),
      TauCeti.fderiv_fderiv_comp_apply (hz_x ▸ hψ_cd2) hz_cd2 w₂ w₁, hz_x,
      fderiv_mongeChart_zero hM hr2 hpM]; rfl
  have hφv_fd : ∀ u : T, fderiv ℝ φ_v 0 u = fderiv ℝ (fderiv ℝ ψ) 0 u v := fun u ↦ by
    simpa [φ_v, ContinuousLinearMap.flip_apply] using DFunLike.congr_fun
      ((hψ_cd3.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).hasFDerivAt_fderiv_apply
        (by norm_num) v).fderiv u
  have hfB : ∀ w : E, fderiv ℝ (fun y : E ↦ fderiv ℝ ψ (z_map y) v) x w =
      fderiv ℝ (fderiv ℝ ψ) 0 (z' w) v := fun w ↦ by
    change fderiv ℝ (φ_v ∘ z_map) x w = _
    have hφv_diff : DifferentiableAt ℝ φ_v (z_map x) := by
      rw [hz_x]; exact hφv_cd.differentiableAt (by simp)
    rw [(hφv_diff.hasFDerivAt.comp x
      (hz_cd2.differentiableAt (by simp)).hasFDerivAt).fderiv, hz_x,
      ContinuousLinearMap.comp_apply, hφv_fd]
  have hf2B : fderiv ℝ (fderiv ℝ fun y : E ↦ fderiv ℝ ψ (z_map y) v) x w₂ w₁ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) 0 (z' w₂) (z' w₁) v +
        fderiv ℝ (fderiv ℝ ψ) 0 (z'' w₂ w₁) v := by
    change fderiv ℝ (fderiv ℝ (φ_v ∘ z_map)) x w₂ w₁ = _
    rw [TauCeti.fderiv_fderiv_comp_apply (hz_x ▸ hφv_cd) hz_cd2 w₂ w₁, hz_x, hφv_fd,
      TauCeti.fderiv_fderiv_fderiv_apply hψ_cd3 v (z' w₂) (z' w₁)]
  have hd2_orth_r : ∀ a w : E,
      ⟪(z' a : E) - a, fderiv ℝ (fderiv ℝ ψ) 0 (z' w) v⟫ = -⟪a, fderiv ℝ (fderiv ℝ ψ) 0 (z' w) v⟫ :=
    fun a w ↦ by rw [inner_sub_left, hd2_orth_left _ _ (z' a), zero_sub]
  rw [hAx, hBx, hfA w₁, hfA w₂, hf2A, hfB w₁, hfB w₂, hf2B, inner_add_right,
    inner_add_left (fderiv ℝ (fderiv ℝ ψ) 0 (z' w₂) (z' w₁)),
    show ⟪fderiv ℝ (fderiv ℝ ψ) 0 (z' w₂) (z' w₁), (v : E)⟫ = 0 from
      by rw [real_inner_comm]; exact hd2_orth_left _ _ v,
    hd2_orth_r w₂ w₁, hd2_orth_r w₁ w₂, zero_add] at h1_eval
  have hv_sq : ‖v‖ ^ 2 =
      ⟪(z'' w₂ w₁ : E), (v : E)⟫ + ⟪p - x, fderiv ℝ (fderiv ℝ ψ) 0 (z'' w₂ w₁) v⟫ := by
    rw [← real_inner_self_eq_norm_sq v]; change ⟪sqDistHessian M x (z'' w₂ w₁), v⟫ = _
    rw [sqDistHessian_apply, inner_add_left, inner_weingartenMap_apply hM hr2 hpM (p - x) _ v]; rfl
  have hv_eq : ‖v‖ ^ 2 = ⟪w₂, fderiv ℝ (fderiv ℝ ψ) 0 (z' w₁) v⟫ +
      ⟪w₁, fderiv ℝ (fderiv ℝ ψ) 0 (z' w₂) v⟫ -
      ⟪p - x, fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) 0 (z' w₂) (z' w₁) v⟫ := by linarith
  have hb1 := abs_inner_d2_apply_le hd2_ψ hz'_norm w₁ w₂ v
  have hb2 : |⟪w₁, fderiv ℝ (fderiv ℝ ψ) 0 (z' w₂) v⟫| ≤ invReach M * A * ‖w₁‖ * ‖w₂‖ * ‖v‖ :=
    (abs_inner_d2_apply_le hd2_ψ hz'_norm w₂ w₁ v).trans_eq (by ring)
  have hzw₁ := (z'.le_opNorm w₁).trans (mul_le_mul_of_nonneg_right hz'_norm (norm_nonneg w₁))
  have hzw₂ := (z'.le_opNorm w₂).trans (mul_le_mul_of_nonneg_right hz'_norm (norm_nonneg w₂))
  have hb3 : |⟪p - x, fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) 0 (z' w₂) (z' w₁) v⟫| ≤
      τ * M_bound * A ^ 2 * ‖w₁‖ * ‖w₂‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hpx_lt.le
      ((opNorm_trilin_le hd3_ψ (z' w₂) (z' w₁) v).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hzw₂ hM.2.2.2.2.2.1.le) hzw₁ (norm_nonneg _)
          (mul_nonneg hM.2.2.2.2.2.1.le (mul_nonneg hA_pos.le (norm_nonneg w₂)))) (norm_nonneg v)))
      (norm_nonneg _) hτ_pos.le).trans_eq (by ring))
  have hv_norm : ‖v‖ ≤ (2 * invReach M * A + τ * M_bound * A ^ 2) * ‖w₁‖ * ‖w₂‖ := by
    by_cases hv0 : v = 0
    · rw [hv0, norm_zero]; have := hM.2.2.2.2.2.1.le; have := invReach_nonneg M; positivity
    have hsq : ‖v‖ * ‖v‖ ≤ ((2 * invReach M * A + τ * M_bound * A ^ 2) * ‖w₁‖ * ‖w₂‖) * ‖v‖ := by
      rw [← sq]; linarith [le_abs_self ⟪w₂, fderiv ℝ (fderiv ℝ ψ) 0 (z' w₁) v⟫,
        le_abs_self ⟪w₁, fderiv ℝ (fderiv ℝ ψ) 0 (z' w₂) v⟫,
        neg_le_abs ⟪p - x, fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) 0 (z' w₂) (z' w₁) v⟫]
    exact le_of_mul_le_mul_right hsq (norm_pos_iff.mpr hv0)
  have hz''_norm : ‖z'' w₂ w₁‖ ≤ A * (2 * invReach M * A + τ * M_bound * A ^ 2) * ‖w₁‖ * ‖w₂‖ := by
    have h1 : ‖z'' w₂ w₁‖ = ‖((sqDistHessianEquiv hM hr2 hx_tube).symm : T →L[ℝ] T) v‖ := by
      dsimp only [v]
      rw [← sqDistHessianEquiv_apply hM hr2 hx_tube (z'' w₂ w₁), ContinuousLinearEquiv.coe_coe,
        (sqDistHessianEquiv hM hr2 hx_tube).symm_apply_apply]
    exact (h1.trans_le (ContinuousLinearMap.le_opNorm _ v)).trans ((mul_le_mul
      (norm_sqDistHessianEquiv_symm_le_of_mem_tubularNhbd hM hr2 hM.2.2.2.2.1 hx)
      hv_norm (norm_nonneg v) hA_pos.le).trans_eq (by ring))
  have hP0_eq : fderiv ℝ (projJacobian M) x = fderiv ℝ (fderiv ℝ (ψ ∘ z_map)) x :=
    (Filter.EventuallyEq.fderiv (show Metric.nearestPointProj M =ᶠ[𝓝 x] ψ ∘ z_map from
      hπ_eq)).fderiv_eq
  rw [hP0_eq, TauCeti.fderiv_fderiv_comp_apply (hz_x ▸ hψ_cd2) hz_cd2 w₂ w₁, hz_x,
    fderiv_mongeChart_zero hM hr2 hpM]
  have hd2_bd : ‖fderiv ℝ (fderiv ℝ ψ) 0 (z' w₂) (z' w₁)‖ ≤
      invReach M * (A * ‖w₂‖) * (A * ‖w₁‖) :=
    (opNorm_bilin_le hd2_ψ (z' w₂) (z' w₁)).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hzw₂ (invReach_nonneg M)) hzw₁ (norm_nonneg _)
      (mul_nonneg (invReach_nonneg M) (mul_nonneg hA_pos.le (norm_nonneg w₂))))
  exact (norm_add_le _ _).trans ((add_le_add hd2_bd hz''_norm).trans_eq (by ring))

/-- Lemma 12 (`lem:projectorSecondDerivativeNorm`): pointwise bound on $\|P_0'(x)\|$ for
$\mathcal{M} \in \mathbf{\mathcal{M}}_r(\tau, M_{\mathrm{bound}})$ ($3 \le r$) and
$x \in \mathcal{T}(\tau)$. -/
theorem norm_fderiv_projJacobian_le (hM : InManifoldClass k r τ M_bound M) (hr : 3 ≤ r)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tubularNhbd M τ) :
    let A := (1 - τ * invReach M)⁻¹
    ‖fderiv ℝ (projJacobian M) x‖ ≤ A ^ 2 * (3 * invReach M + τ * M_bound * A) ∧
    A ^ 2 * (3 * invReach M + τ * M_bound * A) ≤
      A ^ 2 * ((3 * invReach M + τ * M_bound) * A ^ 2 + 2 * invReach M) := by
  intro A; have hτ_inv := mul_invReach_lt_one hM.2.2.2.1 hM.2.2.2.2.1
  have hA_pos : 0 < A := inv_pos.mpr (sub_pos.mpr hτ_inv)
  have hA_ge1 : 1 ≤ A := (one_le_inv₀ (sub_pos.mpr hτ_inv)).mpr
    (by linarith [mul_nonneg hM.2.2.2.1 (invReach_nonneg M)])
  have hC0 : 0 ≤ A ^ 2 * (3 * invReach M + τ * M_bound * A) := by
    have := hM.2.2.2.1; have := hM.2.2.2.2.2.1.le; have := invReach_nonneg M; positivity
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ hC0 fun w₂ ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (norm_nonneg w₂)) fun w₁ ↦
      (norm_fderiv_projJacobian_apply_le hM hr hx w₁ w₂).trans_eq (by ring), ?_⟩
  have h1 : 3 * invReach M ≤ 3 * invReach M * A ^ 2 + 2 * invReach M := by
    linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hA_ge1 : 1 ≤ A ^ 2)
      (mul_nonneg zero_le_three (invReach_nonneg M)), invReach_nonneg M]
  have h2 : τ * M_bound * A ≤ τ * M_bound * A ^ 2 := mul_le_mul_of_nonneg_left
    (by rw [sq]; exact le_mul_of_one_le_left hA_pos.le hA_ge1)
    (mul_nonneg hM.2.2.2.1 hM.2.2.2.2.2.1.le)
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg A)

/-- Uniform bound and `BddAbove` for $\|P_0'(x)\|$ over $x \in \mathcal{T}(\tau)$. -/
theorem bddAbove_norm_fderiv_projJacobian_tubularNhbd (hM : InManifoldClass k r τ M_bound M)
    (hr : 3 ≤ r) :
    let A := (1 - τ * invReach M)⁻¹
    let L := A ^ 2 * ((3 * invReach M + τ * M_bound) * A ^ 2 + 2 * invReach M)
    BddAbove ((fun x ↦ ‖fderiv ℝ (projJacobian M) x‖) '' tubularNhbd M τ) ∧
      sSup ((fun x ↦ ‖fderiv ℝ (projJacobian M) x‖) '' tubularNhbd M τ) ≤ L := by
  intro A L
  have hL0 : 0 ≤ L := by
    have := mul_nonneg hM.2.2.2.1 hM.2.2.2.2.2.1.le; have := invReach_nonneg M; positivity
  have hpt : ∀ x ∈ tubularNhbd M τ, ‖fderiv ℝ (projJacobian M) x‖ ≤ L := fun x hx ↦
    (norm_fderiv_projJacobian_le hM hr hx).1.trans (norm_fderiv_projJacobian_le hM hr hx).2
  exact ⟨⟨L, by rintro _ ⟨x, hx, rfl⟩; exact hpt x hx⟩,
    Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hpt x hx) hL0⟩

/-- Mean-value Lipschitz bound on $P_0$ along any segment inside $\mathcal{T}(\tau)$. -/
theorem norm_projJacobian_sub_le_of_segment (hM : InManifoldClass k r τ M_bound M) (hr : 3 ≤ r)
    {x y : EuclideanSpace ℝ (Fin d)} (hseg : segment ℝ x y ⊆ tubularNhbd M τ) :
    let A := (1 - τ * invReach M)⁻¹
    ‖projJacobian M y - projJacobian M x‖ ≤
      A ^ 2 * ((3 * invReach M + τ * M_bound) * A ^ 2 + 2 * invReach M) * ‖y - x‖ := by
  intro A; have hr2 : 2 ≤ r := le_trans (by decide : 2 ≤ 3) hr
  refine (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le (fun z hz ↦
    (((contDiffAt_nearestPointProj hM hr2 (ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd
      hM.1 hM.2.2.2.2.1.le (hseg hz))).fderiv_right (by exact_mod_cast (show (1 : ℕ) + 1 ≤ r - 1 by
      omega))).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz ↦ (norm_fderiv_projJacobian_le hM hr (hseg hz)).1.trans
      (norm_fderiv_projJacobian_le hM hr (hseg hz)).2)
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

/-! ### 2. Unit Circle Projector Witnesses and Lemma 10 Erratum Counterexample -/

/-- On $\mathbb{S}^1$, `projJacobian unitCircle p = tangentProj unitCircle p` at $p \in
\mathbb{S}^1$. -/
theorem projJacobian_unitCircle_of_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitCircle) :
    projJacobian unitCircle p = tangentProj unitCircle p := by
  obtain ⟨_, _, hUC⟩ := unitCircle_inManifold; exact projJacobian_of_mem hUC le_rfl hp

/-- Lemma 10 erratum counterexample on $\mathbb{S}^1$: at $x = \frac{3}{2} e_1 \in
\mathcal{T}(3/4)$, $\|P_0(x)\| = 2/3$ whereas $(1 - \|\pi(x) - x\| / \rho(\pi(x), x - \pi(x)))^{-1}
= 1$. -/
theorem erratum_norm_projJacobian_unitCircle_ne :
    let x := (3 / 2 : ℝ) • unitCircleBase
    x ∈ tubularNhbd unitCircle (3 / 4 : ℝ) ∧
    Metric.nearestPointProj unitCircle x = unitCircleBase ∧
    ‖projJacobian unitCircle x‖ = 2 / 3 ∧
    (1 - ‖Metric.nearestPointProj unitCircle x - x‖ * invCurvatureRadius unitCircle
      (Metric.nearestPointProj unitCircle x) (x - Metric.nearestPointProj unitCircle x))⁻¹ = 1 ∧
    ‖projJacobian unitCircle x‖ ≠ (1 - ‖Metric.nearestPointProj unitCircle x - x‖ *
      invCurvatureRadius unitCircle (Metric.nearestPointProj unitCircle x)
        (x - Metric.nearestPointProj unitCircle x))⁻¹ := by
  intro x; obtain ⟨_, _, hUC⟩ := unitCircle_inManifold
  have hx_ne0 : x ≠ 0 := fun h0 ↦ by
    have := congrArg norm h0
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitCircleBase, mul_one, norm_zero]
      at this; norm_num at this
  have hπx : Metric.nearestPointProj unitCircle x = unitCircleBase := by
    rw [nearestPointProj_unitCircle hx_ne0, norm_smul, Real.norm_of_nonneg (by norm_num),
      norm_unitCircleBase, mul_one, smul_smul]; norm_num
  have hx_tub : x ∈ tubularNhbd unitCircle (3 / 4 : ℝ) := by
    rw [tubularNhbd_eq_biUnion_ball, mem_iUnion₂]
    refine ⟨unitCircleBase, unitCircleBase_mem_unitCircle, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, show x - unitCircleBase = (1 / 2 : ℝ) • unitCircleBase by
      dsimp [x]; module, norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitCircleBase, mul_one]
    norm_num
  have hx_tube := ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd unitCircle_nonempty
    (by rw [federerReachEdist_unitCircle]; exact ENNReal.ofReal_le_one.mpr (by norm_num)) hx_tub
  have hrhs : (1 - ‖Metric.nearestPointProj unitCircle x - x‖ * invCurvatureRadius unitCircle
      (Metric.nearestPointProj unitCircle x) (x - Metric.nearestPointProj unitCircle x))⁻¹ = 1 := by
    rw [show x - Metric.nearestPointProj unitCircle x = (1 / 2 : ℝ) • unitCircleBase by
      rw [hπx]; dsimp [x]; module, hπx, invCurvatureRadius_smul_pos _ _ _ (by norm_num),
      invCurvatureRadius_unitCircle_outward unitCircleBase_mem_unitCircle,
      mul_zero, sub_zero, inv_one]
  have hlhs : ‖projJacobian unitCircle x‖ = 2 / 3 := by
    have hH : sqDistHessian unitCircle x = (3 / 2 : ℝ) • ContinuousLinearMap.id ℝ
        (tangentSubspace unitCircle (Metric.nearestPointProj unitCircle x)) := by
      rw [sqDistHessian_def, hπx, show unitCircleBase - x = (-1 / 2 : ℝ) • unitCircleBase by
        dsimp [x]; module, weingartenMap_unitCircle unitCircleBase_mem_unitCircle,
        real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitCircleBase, one_pow]
      ext1 v; simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply]; module
    have hinv_eq : ((sqDistHessianEquiv hUC le_rfl hx_tube).symm :
        tangentSubspace unitCircle (Metric.nearestPointProj unitCircle x) →L[ℝ]
          tangentSubspace unitCircle (Metric.nearestPointProj unitCircle x)) =
        (2 / 3 : ℝ) • ContinuousLinearMap.id ℝ _ := by
      ext1 v; apply (sqDistHessianEquiv hUC le_rfl hx_tube).injective
      change (sqDistHessianEquiv hUC le_rfl hx_tube)
        ((sqDistHessianEquiv hUC le_rfl hx_tube).symm v) = _
      rw [(sqDistHessianEquiv hUC le_rfl hx_tube).apply_symm_apply, sqDistHessianEquiv_apply, hH,
        smul_apply, smul_apply, ContinuousLinearMap.id_apply, smul_smul]; norm_num
    rw [norm_projJacobian_eq_norm_sqDistHessian_inv hUC le_rfl hx_tube, hinv_eq, norm_smul,
      Real.norm_of_nonneg (by norm_num),
      unitCircle_tangent_norm_id (hπx ▸ unitCircleBase_mem_unitCircle), mul_one]
  refine ⟨hx_tub, hπx, hlhs, hrhs, ?_⟩; rw [hlhs, hrhs]; norm_num

end

end Papers.arxiv_2509_23357
