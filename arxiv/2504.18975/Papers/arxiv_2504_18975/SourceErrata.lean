module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni da Silva Nunes, Jaime Ripoll, "A
   lower bound of the energy functional of a class of vector fields and a characterization of
   the sphere", arXiv:2504.18975 (v1), https://arxiv.org/abs/2504.18975. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.SharpFractionalTrace
public import PaperLib.Analysis.Sobolev.SharpSobolev.SphereVolume
public import Papers.arxiv_2504_18975.MainTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature

import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Source Erratum Counterexample and Sharp Repair for Lemma `\ref{gradiente}`

This module formalizes the counterexample and sharp repair documented in
`README.md#formalization-notes` for Lemma `\ref{gradiente}` (`arXiv:2504.18975v1`, Section 2):

1. **Counterexample (`lemma_gradiente_counterexample_unitTwoSphere`)**:
   On the unit round $2$-sphere $\mathbb{S}_1^2 \subset \mathbb{R}^3$ ($n = 2$), the height
   function $h(q) = \langle e_0, q \rangle$ has smooth nonzero gradient vector field
   $V = \mathrm{grad}\, h$ satisfying $F(V) = 1$, whereas
   $$\frac{1}{2 - 1} \int_{\mathbb{S}_1^2} \mathrm{Ric}_{\mathbb{S}_1^2}(V, V)\, dV =
     \frac{8\pi}{3} > 1.$$
2. **Sharp repair (`lemma_gradiente_repaired_unitTwoSphere`)**:
   Dividing the right-hand side by $\int_{\mathbb{S}_1^2} \|V\|^2\, dV$ restores the sharp bound
   (attained with equality by $V = \mathrm{grad}\, h$).
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold MeasureTheory Metric Module
  Riemannian Set TauCeti TauCeti.Manifold Topology VectorField
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2504_18975

section LemmaGradienteErratum

/-- Ambient Euclidean $3$-space $\mathbb{R}^3$ containing the unit $2$-sphere. -/
abbrev Amb2 := EuclideanSpace ℝ (Fin 3)

/-- The unit round $2$-sphere $\mathbb{S}_1^2 \subset \mathbb{R}^3$. -/
abbrev Sphere2 := Metric.sphere (0 : Amb2) 1

private instance instFactFinrankAmb2 : Fact (Module.finrank ℝ Amb2 = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- First standard basis vector $e_0 = (1, 0, 0) \in \mathbb{R}^3$. -/
@[expose] def e0 : Amb2 := EuclideanSpace.single 0 1

/-- Definitional characterization of `e0`. -/
lemma e0_def : e0 = EuclideanSpace.single 0 1 := rfl

/-- The height function $h(q) = \langle e_0, q \rangle$ on the unit $2$-sphere $\mathbb{S}_1^2$. -/
@[expose] def height0 (q : Sphere2) : ℝ := inner ℝ e0 (q : Amb2)

/-- Definitional characterization of `height0`. -/
lemma height0_def (q : Sphere2) : height0 q = inner ℝ e0 (q : Amb2) := rfl

private def coordSwapLIE (i : Fin 3) : Amb2 ≃ₗᵢ[ℝ] Amb2 where
  toFun x := (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun j ↦ x (Equiv.swap 0 i j))
  map_add' x y := by ext j; simp
  map_smul' c x := by ext j; simp
  invFun x := (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun j ↦ x (Equiv.swap 0 i j))
  left_inv x := by ext j; simp
  right_inv x := by ext j; simp
  norm_map' x := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    congr 1
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
    exact Equiv.sum_comp (Equiv.swap 0 i) (fun j : Fin 3 ↦ x j * x j)

private lemma coordSwapLIE_single_zero (i : Fin 3) :
    coordSwapLIE i e0 = EuclideanSpace.single i 1 := by
  ext j
  have hlhs : (coordSwapLIE i e0).ofLp j =
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp (Equiv.swap 0 i j) := rfl
  rw [hlhs]
  by_cases hij : j = i
  · subst hij
    simp
  · have hswap : Equiv.swap 0 i j ≠ 0 := fun h0 ↦ hij (Equiv.swap_apply_eq_iff.mp h0)
    simp [hij, hswap]

private def coordSwapSphereIsom (i : Fin 3) : TauCeti.Isom (𝓡 2) Sphere2 :=
  LinearIsometryEquiv.unitSphereRiemannianIsometry (n := 2) (k := 2) (coordSwapLIE i)

private lemma mpullback_coordSwap_unitSphereConstProjField (i : Fin 3) :
    VectorField.mpullback (𝓡 2) (𝓡 2) (coordSwapSphereIsom i)
      (unitSphereConstProjField (EuclideanSpace.single i 1)) =
    unitSphereConstProjField e0 := by
  ext q
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [← (coordSwapSphereIsom i).isLocalRiemannianIsometry.inner_mfderiv,
    (coordSwapSphereIsom i).isLocalRiemannianIsometry.mfderiv_apply_mpullback]
  simp only [unitSphereConstProjField_def, inner_mgradient]
  have hcomp : ((fun r : Sphere2 ↦ inner ℝ (EuclideanSpace.single i 1) (r : Amb2)) ∘
      ⇑(coordSwapSphereIsom i)) = fun r : Sphere2 ↦ inner ℝ e0 (r : Amb2) := by
    ext r
    simp only [Function.comp_apply, coordSwapSphereIsom,
      LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply]
    rw [← coordSwapLIE_single_zero i, (coordSwapLIE i).inner_map_map]
  have hmd1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ)
      (fun r : Sphere2 ↦ inner ℝ (EuclideanSpace.single i 1) (r : Amb2))
      (coordSwapSphereIsom i q) :=
    ((innerSL ℝ (EuclideanSpace.single i 1)).contDiff.contMDiff.comp
      (contMDiff_coe_sphere (m := ∞) (n := 2))).mdifferentiableAt (by simp)
  have hd := DFunLike.congr_fun
    (mfderiv_comp (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓘(ℝ)) q hmd1
      ((coordSwapSphereIsom i).isLocalRiemannianIsometry.mdifferentiableAt q)) w
  rw [hcomp] at hd
  rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
    ← ContinuousLinearMap.comp_apply]
  exact hd.symm

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add ha_int (integrable_finset_sum_real s hs_int), ih hs_int]

private lemma vectorFieldL2NormSq_gradHeight0 :
    Riemannian.vectorFieldL2NormSq (𝓡 2)
      (TauCeti.Manifold.mgradient (𝓡 2) height0) = 8 * Real.pi / 3 := by
  have hgrad_eq : TauCeti.Manifold.mgradient (𝓡 2) height0 = unitSphereConstProjField e0 := rfl
  rw [hgrad_eq]
  have hsymm (i : Fin 3) :
      Riemannian.vectorFieldL2NormSq (𝓡 2)
        (unitSphereConstProjField (EuclideanSpace.single i 1)) =
      Riemannian.vectorFieldL2NormSq (𝓡 2) (unitSphereConstProjField e0) := by
    rw [← mpullback_coordSwap_unitSphereConstProjField i,
      ← Riemannian.vectorFieldL2Inner_self (I := 𝓡 2)
        (X := VectorField.mpullback (𝓡 2) (𝓡 2) (coordSwapSphereIsom i)
          (unitSphereConstProjField (EuclideanSpace.single i 1))),
      ← Riemannian.vectorFieldL2Inner_self (I := 𝓡 2)
        (X := unitSphereConstProjField (EuclideanSpace.single i 1)),
      Riemannian.vectorFieldL2Inner_mpullback]
  have hpt (q : Sphere2) :
      (∑ i : Fin 3, ‖unitSphereConstProjField (EuclideanSpace.single i 1) q‖ ^ 2) = 2 := by
    simp only [norm_unitSphereConstProjField_sq, EuclideanSpace.inner_single_left,
      RCLike.conj_to_real, one_mul]
    have hsingle_norm (i : Fin 3) : ‖(EuclideanSpace.single i (1 : ℝ) : Amb2)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]
      simp
    simp_rw [hsingle_norm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← EuclideanSpace.real_norm_sq_eq, norm_eq_of_mem_sphere q]
    norm_num
  have hint (i : Fin 3) :
      Integrable (fun q : Sphere2 ↦ ‖unitSphereConstProjField (EuclideanSpace.single i 1) q‖ ^ 2)
        (TauCeti.riemannianVolume (𝓡 2) Sphere2) :=
    ((contMDiff_unitSphereConstProjField _).continuous.norm_bundle.pow 2)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum_int :
      (∑ i : Fin 3, Riemannian.vectorFieldL2NormSq (𝓡 2)
        (unitSphereConstProjField (EuclideanSpace.single i 1))) =
      2 * TauCeti.riemannianTotalVolume (𝓡 2) Sphere2 := by
    simp_rw [vectorFieldL2NormSq_def]
    rw [← integral_finset_sum_real Finset.univ (fun i _ ↦ hint i)]
    simp_rw [hpt]
    rw [integral_const, smul_eq_mul, ← riemannianTotalVolume_def, mul_comm]
  simp_rw [hsymm] at hsum_int
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_int
  have hvol : TauCeti.riemannianTotalVolume (𝓡 2) Sphere2 = 4 * Real.pi := by
    rw [TauCeti.riemannianTotalVolume_sphere (by norm_num), TauCeti.Sobolev.roundSphereVolume_two]
  rw [hvol] at hsum_int
  norm_num at hsum_int
  linarith

/-- **Counterexample to Lemma `\ref{gradiente}` (`arXiv:2504.18975v1`, Section 2, lines 181–189)**:
On the unit round $2$-sphere $\mathbb{S}_1^2 \subset \mathbb{R}^3$ ($n = 2$, compact, connected,
boundaryless, constant sectional curvature $1$), the height function $h(q) = \langle e_0, q \rangle$
has smooth nonzero gradient vector field $V = \mathrm{grad}\, h$ with $F(V) = 1$, while
$$\frac{1}{2 - 1} \int_{\mathbb{S}_1^2} \mathrm{Ric}_{\mathbb{S}_1^2}(V, V)\, dV =
  \frac{8\pi}{3} > 1.$$ -/
theorem lemma_gradiente_counterexample_unitTwoSphere :
    let V := TauCeti.Manifold.mgradient (𝓡 2) height0
    ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% V) ∧
      (∃ q : Sphere2, V q ≠ 0) ∧
      Riemannian.vectorFieldEnergy (𝓡 2) V = 1 ∧
      (1 / ((2 : ℝ) - 1)) *
          ∫ q : Sphere2,
            (leviCivitaConnection (𝓡 2) Sphere2).ricciTensor q (V q) (V q)
              ∂TauCeti.riemannianVolume (𝓡 2) Sphere2 =
        8 * Real.pi / 3 ∧
      Riemannian.vectorFieldEnergy (𝓡 2) V <
        (1 / ((2 : ℝ) - 1)) *
          ∫ q : Sphere2,
            (leviCivitaConnection (𝓡 2) Sphere2).ricciTensor q (V q) (V q)
              ∂TauCeti.riemannianVolume (𝓡 2) Sphere2 := by
  intro V
  have hV_eq : V = unitSphereConstProjField e0 := rfl
  have he0 : e0 ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg WithLp.ofLp h0) 0
    simp [e0] at h1
  have hV_cd : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% V) :=
    hV_eq ▸ contMDiff_unitSphereConstProjField e0
  have hV_ne : ∃ q : Sphere2, V q ≠ 0 :=
    hV_eq ▸ unitSphereConstProjField_ne_zero (d := 1) le_rfl he0
  have hE : Riemannian.vectorFieldEnergy (𝓡 2) V = 1 :=
    hV_eq ▸ vectorFieldEnergy_unitSphereConstProjField_eq_one he0
  have hRic_int :
      (1 / ((2 : ℝ) - 1)) *
          ∫ q : Sphere2,
            (leviCivitaConnection (𝓡 2) Sphere2).ricciTensor q (V q) (V q)
              ∂TauCeti.riemannianVolume (𝓡 2) Sphere2 =
        8 * Real.pi / 3 := by
    have hpt (q : Sphere2) :
        (leviCivitaConnection (𝓡 2) Sphere2).ricciTensor q (V q) (V q) = ‖V q‖ ^ 2 := by
      rw [TauCeti.ricciTensor_sphere, real_inner_self_eq_norm_sq]
      norm_num
    simp_rw [hpt]
    rw [← vectorFieldL2NormSq_def, vectorFieldL2NormSq_gradHeight0]
    norm_num
  refine ⟨hV_cd, hV_ne, hE, hRic_int, ?_⟩
  rw [hE, hRic_int]
  linarith [Real.two_le_pi]

/-- **Sharp repair of Lemma `\ref{gradiente}` (`arXiv:2504.18975v1`, Section 2)**:
Dividing the right-hand side by $\int_{\mathbb{S}_1^2} \|V\|^2 \, dV$ yields the valid sharp
inequality (attained with equality by $V = \mathrm{grad}\, h$). -/
theorem lemma_gradiente_repaired_unitTwoSphere :
    let V := TauCeti.Manifold.mgradient (𝓡 2) height0
    1 / (((2 : ℝ) - 1) * Riemannian.vectorFieldL2NormSq (𝓡 2) V) *
        ∫ q : Sphere2,
          (leviCivitaConnection (𝓡 2) Sphere2).ricciTensor q (V q) (V q)
            ∂TauCeti.riemannianVolume (𝓡 2) Sphere2 ≤
      Riemannian.vectorFieldEnergy (𝓡 2) V := by
  intro V
  have he0 : e0 ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg WithLp.ofLp h0) 0
    simp [e0] at h1
  have hh_cd : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ height0 :=
    (innerSL ℝ e0).contDiff.contMDiff.comp (contMDiff_coe_sphere (m := ∞) (n := 2))
  have hV_ne : ∃ q : Sphere2, V q ≠ 0 :=
    unitSphereConstProjField_ne_zero (d := 1) le_rfl he0
  have h := Riemannian.vectorFieldEnergy_mgradient_ge (𝓡 2) (by simp) hh_cd hV_ne
  simpa using h

end LemmaGradienteErratum

end Papers.arxiv_2504_18975
end
