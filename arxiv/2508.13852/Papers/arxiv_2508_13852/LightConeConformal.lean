module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis J. Alias, Josue Melendez, Matias
   Navarro, Didier A. Solis, "Codimension two spacelike submanifolds into null hypersurfaces of
   generalized Robertson-Walker spacetimes", arXiv:2508.13852, https://arxiv.org/abs/2508.13852v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Hyperbolic.HyperboloidManifold
public import PaperLib.Geometry.Riemannian.ConformalCompleteness
public import Papers.arxiv_2508_13852.LightlikeCylinder
public import Papers.arxiv_2508_13852.LorentzMinkowski
public import Papers.arxiv_2508_13852.SpacelikeImmersion
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Conformal

/-!
# Conformal Classification through the Future Light Cone (`arXiv:2508.13852`, Section 4.1)

Conformal completeness and covering-map criteria (`lem_complete`, `lem_coveringmap`), conformal
classification of complete spacelike submanifolds factoring through the future light cone `Λ⁺`
(`thm_4_3_lightCone_conformal_hyperbolic`, `cor_4_4_noncompact`), canonical hyperbolic-space
light-cone embeddings (`lightConeHypMap`, `ex_4_5_lightConeHypMap`,
`ex_4_5_isSpacelikeIsometricImmersion`), and the Erratum 1 disproof and sharp repairs for
Theorem 4.6 (`thm_4_6_counterexample_witness`, `thm_4_6_literal_false`, `thm_4_6_of_last`,
`thm_4_6_up_to_isometry`).
-/

public section

noncomputable section

open Bundle Filter Function Manifold Module Set TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff EuclideanSpace InnerProductSpace Manifold TauCeti Topology

namespace Papers.arxiv_2508_13852

section CoordSwap

/-- Linear equivalence on `EuclideanSpace ℝ (Fin (n + 1))` swapping coordinates `i` and `j`. -/
def swapCoordLE (n : ℕ) (i j : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun x := WithLp.toLp 2 (x ∘ Equiv.swap i j)
  invFun x := WithLp.toLp 2 (x ∘ Equiv.swap i j)
  map_add' x y := by ext k; simp
  map_smul' c x := by ext k; simp
  left_inv x := by ext k; simp
  right_inv x := by ext k; simp

/-- Unfolding lemma for `swapCoordLE`. -/
lemma swapCoordLE_def (n : ℕ) (i j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    swapCoordLE n i j x = WithLp.toLp 2 (x ∘ Equiv.swap i j) := by rfl

/-- Continuous linear equivalence on `EuclideanSpace ℝ (Fin (n + 1))` swapping coordinates
`i` and `j`. -/
def swapCoordCLE (n : ℕ) (i j : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toLinearEquiv := swapCoordLE n i j
  continuous_toFun := (swapCoordLE n i j).toLinearMap.continuous_of_finiteDimensional
  continuous_invFun := (swapCoordLE n i j).symm.toLinearMap.continuous_of_finiteDimensional

/-- Unfolding lemma for `swapCoordCLE`. -/
lemma swapCoordCLE_def (n : ℕ) (i j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    swapCoordCLE n i j x = WithLp.toLp 2 (x ∘ Equiv.swap i j) := by rfl

/-- Coordinate evaluation of `swapCoordCLE`. -/
@[simp, grind =]
lemma swapCoordCLE_apply (n : ℕ) (i j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (k : Fin (n + 1)) :
    swapCoordCLE n i j x k = x (Equiv.swap i j k) := by rfl

/-- Coordinate evaluation of `(swapCoordCLE n i j).symm`. -/
@[simp, grind =]
lemma swapCoordCLE_symm_apply (n : ℕ) (i j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (k : Fin (n + 1)) :
    (swapCoordCLE n i j).symm x k = x (Equiv.swap i j k) := by rfl

/-- Swapping `i` and `Fin.last n` sends the last coordinate to coordinate `i`. -/
lemma swapCoordCLE_apply_last (n : ℕ) (i : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    swapCoordCLE n i (Fin.last n) x (Fin.last n) = x i := by
  simp

/-- `swapCoordCLE` preserves the Euclidean inner product. -/
lemma inner_swapCoordCLE (n : ℕ) (i j : Fin (n + 1)) (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    inner ℝ (swapCoordCLE n i j x) (swapCoordCLE n i j y) = inner ℝ x y := by
  simp only [PiLp.inner_apply, swapCoordCLE_apply, RCLike.inner_apply, conj_trivial]
  exact Equiv.sum_comp (Equiv.swap i j) fun k ↦ y k * x k

/-- Spatial coordinate swap preserves `TauCeti.lorentzForm`. -/
lemma lorentzForm_prodMap_swapCoordCLE (n : ℕ) (i j : Fin (n + 1))
    (u v : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    TauCeti.lorentzForm (Prod.map id (swapCoordCLE n i j) u)
      (Prod.map id (swapCoordCLE n i j) v) = TauCeti.lorentzForm u v := by
  simp only [TauCeti.lorentzForm_apply, Prod.map_fst, Prod.map_snd, id_eq, inner_swapCoordCLE]

/-- Spatial coordinate swap preserves `futureLightCone`. -/
lemma prodMap_swapCoordCLE_mem_futureLightCone (n : ℕ) (i j : Fin (n + 1))
    (u : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    Prod.map id (swapCoordCLE n i j) u ∈ futureLightCone (EuclideanSpace ℝ (Fin (n + 1))) ↔
      u ∈ futureLightCone (EuclideanSpace ℝ (Fin (n + 1))) := by
  simp only [mem_futureLightCone, lorentzForm_prodMap_swapCoordCLE, Prod.map_fst, id_eq]

private def prodSwapCoordCLE (n : ℕ) (i j : Fin (n + 1)) :
    (ℝ × EuclideanSpace ℝ (Fin (n + 1))) ≃L[ℝ] (ℝ × EuclideanSpace ℝ (Fin (n + 1))) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (swapCoordCLE n i j)

private lemma prodSwapCoordCLE_coe (n : ℕ) (i j : Fin (n + 1)) :
    ⇑(prodSwapCoordCLE n i j) = Prod.map id (swapCoordCLE n i j) := by
  ext x <;> rfl

end CoordSwap

section MvfderivHelpers

private lemma mvfderiv_prod_fst
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S]
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : S → A × B} {p : S} (hf : MDifferentiableAt I_S 𝓘(ℝ, A × B) f p)
    (ξ : TangentSpace I_S p) :
    (mvfderiv I_S f p ξ).1 = mvfderiv I_S (fun q ↦ (f q).1) p ξ :=
  ((ContinuousLinearMap.fst ℝ A B).mvfderiv_comp_apply hf ξ).symm

private lemma mvfderiv_prod_snd
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S]
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : S → A × B} {p : S} (hf : MDifferentiableAt I_S 𝓘(ℝ, A × B) f p)
    (ξ : TangentSpace I_S p) :
    (mvfderiv I_S f p ξ).2 = mvfderiv I_S (fun q ↦ (f q).2) p ξ :=
  ((ContinuousLinearMap.snd ℝ A B).mvfderiv_comp_apply hf ξ).symm

private lemma mvfderiv_prodMk_apply
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S]
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {a : S → A} {b : S → B} {p : S} (ha : MDifferentiableAt I_S 𝓘(ℝ, A) a p)
    (hb : MDifferentiableAt I_S 𝓘(ℝ, B) b p) (ξ : TangentSpace I_S p) :
    mvfderiv I_S (fun q ↦ (a q, b q)) p ξ = (mvfderiv I_S a p ξ, mvfderiv I_S b p ξ) :=
  Prod.ext (mvfderiv_prod_fst (ha.prodMk_space hb) ξ)
    (mvfderiv_prod_snd (ha.prodMk_space hb) ξ)

private lemma mvfderiv_mul_self_apply
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S]
    {a : S → ℝ} {p : S} (ha : MDifferentiableAt I_S 𝓘(ℝ) a p) (ξ : TangentSpace I_S p) :
    mvfderiv I_S (fun q ↦ a q * a q) p ξ = 2 * a p * mvfderiv I_S a p ξ := by
  have h := DFunLike.congr_fun (mvfderiv_mul ha ha) ξ
  change mvfderiv I_S (fun q ↦ a q * a q) p ξ = _ at h
  rw [add_apply, smul_apply, smul_eq_mul] at h
  linarith

private lemma mvfderiv_inv_apply
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S]
    {w : S → ℝ} {p : S} (hw : MDifferentiableAt I_S 𝓘(ℝ) w p) (hw0 : w p ≠ 0)
    (ξ : TangentSpace I_S p) :
    mvfderiv I_S (fun q ↦ (w q)⁻¹) p ξ = -(mvfderiv I_S w p ξ) / w p ^ 2 := by
  have h := DFunLike.congr_fun
    (TauCeti.mvfderiv_scalar_comp hw (hasDerivAt_inv hw0).differentiableAt) ξ
  rw [smul_apply, smul_eq_mul, (hasDerivAt_inv hw0).deriv] at h
  exact h.trans (by ring)

private lemma mvfderiv_inner_self_mdiff
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S]
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {x : S → A} {p : S} (hx : MDifferentiableAt I_S 𝓘(ℝ, A) x p) :
    MDifferentiableAt I_S 𝓘(ℝ) (fun q ↦ inner ℝ (x q) (x q)) p := by
  change MDifferentiableAt I_S 𝓘(ℝ)
    ((fun v : A × A ↦ inner ℝ v.1 v.2) ∘ fun q ↦ (x q, x q)) p
  exact ((differentiable_inner (𝕜 := ℝ) (E := A) (x p, x p)).mdifferentiableAt).comp p
    (hx.prodMk_space hx)

end MvfderivHelpers

section TechnicalLemmas

/-- **Lemma 4.1 (`lem:complete`)**: Conformal completeness under the Aviles–McOwen growth bound
`u(p)^{2/(n-2)} ≥ C / (r(p) log r(p))` for `r(p) ≥ R₀ > 1` (`n ≠ 2`). -/
theorem lem_complete
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [PreconnectedSpace M] [CompleteSpace M]
    (hn : Module.finrank ℝ E ≠ 2) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ x : M, 0 < u x)
    (o : M) {C R₀ : ℝ} (hC : 0 < C) (hR₀ : 1 < R₀)
    (hbound : ∀ p : M, R₀ ≤ dist o p →
      C / (dist o p * Real.log (dist o p)) ≤
        u p ^ (2 / ((Module.finrank ℝ E : ℝ) - 2))) :
    let n : ℝ := Module.finrank ℝ E
    let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    let g_conf := g.rescale (fun x ↦ u x ^ (4 / (n - 2)))
      (fun x ↦ (Real.contDiffAt_rpow_const_of_ne (hu_pos x).ne').contMDiffAt.comp x (hu x))
      (fun x ↦ Real.rpow_pos_of_pos (hu_pos x) _)
    let _ := RiemannianGeometry.withMetricMetricSpace g_conf
    CompleteSpace (TauCeti.WithMetric g_conf) :=
  RiemannianGeometry.completeSpace_withMetric_rescale_yamabe_of_inv_mul_log_le
    hn hu hu_pos o hC hR₀ hbound

/-- **Lemma 4.2 (`lem:coveringmap`)**: A smooth distance-nondecreasing map between connected
Riemannian manifolds of the same dimension from a complete domain is a surjective covering map,
and the target is also complete. -/
theorem lem_coveringmap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [ConnectedSpace M] [CompleteSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    [IsRiemannianManifold J N] [ConnectedSpace N]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : M → N} (hf : ContMDiff I J ∞ f)
    (hnorm : ∀ (p : M) (v : TangentSpace I p), ‖v‖ ≤ ‖mfderiv I J f p v‖) :
    IsCoveringMap f ∧ Function.Surjective f ∧ CompleteSpace N :=
  ⟨RiemannianGeometry.isCoveringMap_of_norm_le_norm_mfderiv hdim hf hnorm,
   RiemannianGeometry.surjective_of_norm_le_norm_mfderiv hdim hf hnorm,
   RiemannianGeometry.completeSpace_of_norm_le_norm_mfderiv hdim hf hnorm⟩

end TechnicalLemmas

section Theorem43AndCorollary44

private lemma thm_4_3_aux
    (n : ℕ)
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
    {S : Type*} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun p : S ↦ TangentSpace I_S p)]
    [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompleteSpace S]
    (hdim : Module.finrank ℝ E_S = n)
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 1))}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 1)))) ψ)
    (hcone : ∀ p : S, ψ p ∈ futureLightCone (EuclideanSpace ℝ (Fin (n + 1))))
    (hw_pos : ∀ p : S, 0 < (ψ p).2 (Fin.last n))
    (o : S) {C R₀ : ℝ} (hC : 0 < C) (hR₀ : 1 < R₀)
    (hbound : ∀ p : S, R₀ ≤ dist o p →
      (ψ p).2 (Fin.last n) ≤ C * dist o p * Real.log (dist o p)) :
    ∃ Φ : S ≃ₘ^∞⟮I_S, 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯
        (HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n))),
      (∀ p : S, (Φ p).time = (ψ p).1 / (ψ p).2 (Fin.last n) ∧
        (Φ p).space = ((ψ p).2 (Fin.last n))⁻¹ • ((snocCLE n).symm (ψ p).2).1) ∧
      ∀ (p : S) (ξ₁ ξ₂ : TangentSpace I_S p),
        inner ℝ (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Φ p ξ₁)
          (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Φ p ξ₂) =
          ((ψ p).2 (Fin.last n))⁻¹ ^ 2 * inner ℝ ξ₁ ξ₂ := by
  let E_n := EuclideanSpace ℝ (Fin (n + 1))
  let u : S → ℝ := fun p ↦ (ψ p).1
  let xHyp : S → EuclideanSpace ℝ (Fin n) := fun p ↦ ((snocCLE n).symm (ψ p).2).1
  let w : S → ℝ := fun p ↦ ((snocCLE n).symm (ψ p).2).2
  let B : S → ℝ × EuclideanSpace ℝ (Fin n) := fun p ↦ (u p, xHyp p)
  have hw_eq : ∀ p : S, w p = (ψ p).2 (Fin.last n) := fun p ↦
    snocCLE_symm_apply_snd n (ψ p).2
  have hu_pos : ∀ p : S, 0 < u p := fun p ↦ ((mem_futureLightCone _).mp (hcone p)).2
  have hw_pos' : ∀ p : S, 0 < w p := fun p ↦ (hw_eq p) ▸ hw_pos p
  have hw_ne : ∀ p : S, w p ≠ 0 := fun p ↦ (hw_pos' p).ne'
  have hB_norm : ∀ p : S, TauCeti.lorentzForm (B p) (B p) = -(w p ^ 2) := fun p ↦ by
    have hc := ((mem_futureLightCone _).mp (hcone p)).1
    rw [TauCeti.lorentzForm_apply, inner_snocCLE_symm n] at hc
    rw [TauCeti.lorentzForm_apply]
    dsimp only [B]; linarith [sq (w p), sq (u p)]
  have hu_sm : ContMDiff I_S 𝓘(ℝ) ∞ u :=
    (ContinuousLinearMap.fst ℝ ℝ E_n).contDiff.contMDiff.comp hψ.contMDiff
  have hψ2_sm : ContMDiff I_S 𝓘(ℝ, E_n) ∞ (fun p ↦ (ψ p).2) :=
    (ContinuousLinearMap.snd ℝ ℝ E_n).contDiff.contMDiff.comp hψ.contMDiff
  have hxHyp_sm : ContMDiff I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ xHyp :=
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (snocCLE n).symm.toContinuousLinearMap).contDiff.contMDiff.comp hψ2_sm
  have hw_sm : ContMDiff I_S 𝓘(ℝ) ∞ w :=
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (snocCLE n).symm.toContinuousLinearMap).contDiff.contMDiff.comp hψ2_sm
  let hypMap : S → HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) :=
    fun p ↦ HyperbolicGeometry.HyperboloidManifold.paramEquiv ((w p)⁻¹ • xHyp p)
  have hval_hyp : ∀ p : S,
      HyperbolicGeometry.HyperboloidManifold.val (hypMap p) = (w p)⁻¹ • B p := fun p ↦ by
    rw [HyperbolicGeometry.HyperboloidManifold.val_paramEquiv]
    have hB := hB_norm p
    rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hB
    have h1_eq : 1 + ‖(w p)⁻¹ • xHyp p‖ ^ 2 = (u p / w p) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hw_pos' p), mul_pow]
      have hxsq : ‖xHyp p‖ ^ 2 = u p ^ 2 - w p ^ 2 := by dsimp only [B] at hB; linarith [sq (u p)]
      rw [hxsq]; have hw0 := hw_ne p; field_simp [hw0]; ring
    have hsqrt : Real.sqrt (1 + ‖(w p)⁻¹ • xHyp p‖ ^ 2) = u p / w p := by
      rw [h1_eq, Real.sqrt_sq (div_pos (hu_pos p) (hw_pos' p)).le]
    ext <;> simp [B, hsqrt, div_eq_inv_mul]
  have hhyp_sm : ContMDiff I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ hypMap := by
    refine HyperbolicGeometry.HyperboloidManifold.contMDiff_of_contMDiff_val ?_
    rw [show HyperbolicGeometry.HyperboloidManifold.val ∘ hypMap = fun p ↦ (w p)⁻¹ • B p from
      funext hval_hyp]
    exact (hw_sm.inv₀ hw_ne).smul (hu_sm.prodMk_space hxHyp_sm)
  have hconf : ∀ (p : S) (ξ₁ ξ₂ : TangentSpace I_S p),
      inner ℝ (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) hypMap p ξ₁)
        (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) hypMap p ξ₂) =
        ((w p)⁻¹) ^ 2 * inner ℝ ξ₁ ξ₂ := by
    intro p ξ₁ ξ₂
    have hB_d : MDifferentiableAt I_S 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) B p :=
      ((hu_sm.prodMk_space hxHyp_sm) p).mdifferentiableAt (by simp)
    have hu_d : MDifferentiableAt I_S 𝓘(ℝ) u p := (hu_sm p).mdifferentiableAt (by simp)
    have hxHyp_d : MDifferentiableAt I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) xHyp p :=
      (hxHyp_sm p).mdifferentiableAt (by simp)
    have hw_d : MDifferentiableAt I_S 𝓘(ℝ) w p := (hw_sm p).mdifferentiableAt (by simp)
    have hψ_d : MDifferentiableAt I_S 𝓘(ℝ, ℝ × E_n) ψ p := hψ.mdifferentiableAt p
    have hψ2_d : MDifferentiableAt I_S 𝓘(ℝ, E_n) (fun q ↦ (ψ q).2) p :=
      (hψ2_sm p).mdifferentiableAt (by simp)
    have hinv_d : MDifferentiableAt I_S 𝓘(ℝ) (fun q ↦ (w q)⁻¹) p :=
      ((hw_sm.inv₀ hw_ne) p).mdifferentiableAt (by simp)
    have hhyp_d : MDifferentiableAt I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) hypMap p :=
      (hhyp_sm p).mdifferentiableAt (by simp)
    have hval_d : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) HyperbolicGeometry.HyperboloidManifold.val
        (hypMap p) :=
      (HyperbolicGeometry.HyperboloidManifold.contMDiff_val (n := 1) (hypMap p)).mdifferentiableAt
        one_ne_zero
    have h_lorentz_dB : ∀ ξ : TangentSpace I_S p,
        TauCeti.lorentzForm (mvfderiv I_S B p ξ) (B p) = -(w p * mvfderiv I_S w p ξ) := by
      intro ξ
      have heq : (fun q ↦ inner ℝ (xHyp q) (xHyp q) - u q * u q) = fun q ↦ -(w q ^ 2) :=
        funext fun q ↦ by simpa [TauCeti.lorentzForm_apply, B] using hB_norm q
      have hl : mvfderiv I_S (fun q ↦ inner ℝ (xHyp q) (xHyp q) - u q * u q) p ξ =
          2 * TauCeti.lorentzForm (mvfderiv I_S B p ξ) (B p) := by
        have hsub := DFunLike.congr_fun
          (mvfderiv_sub (mvfderiv_inner_self_mdiff hxHyp_d) (hu_d.mul hu_d)) ξ
        change mvfderiv I_S (fun q ↦ inner ℝ (xHyp q) (xHyp q) - u q * u q) p ξ = _ at hsub
        have huu : mvfderiv I_S (u * u) p ξ = 2 * u p * mvfderiv I_S u p ξ :=
          mvfderiv_mul_self_apply hu_d ξ
        rw [hsub, sub_apply, TauCeti.mvfderiv_inner_apply (𝕜 := ℝ) hxHyp_d hxHyp_d ξ,
          huu, TauCeti.lorentzForm_apply, mvfderiv_prod_fst hB_d ξ,
          mvfderiv_prod_snd hB_d ξ, real_inner_comm (mvfderiv I_S xHyp p ξ) (xHyp p)]
        ring
      have hr : mvfderiv I_S (fun q ↦ -(w q ^ 2)) p ξ = -(2 * w p * mvfderiv I_S w p ξ) := by
        have h := DFunLike.congr_fun (TauCeti.mvfderiv_scalar_comp hw_d
          (hasDerivAt_pow 2 (w p)).neg.differentiableAt) ξ
        rw [smul_apply, smul_eq_mul, (hasDerivAt_pow 2 (w p)).neg.deriv] at h
        exact h.trans (by ring)
      have htot := congrArg (fun f : S → ℝ ↦ mvfderiv I_S f p ξ) heq
      rw [hl, hr] at htot; linarith
    have h_dval : ∀ ξ : TangentSpace I_S p,
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) HyperbolicGeometry.HyperboloidManifold.val
          (hypMap p) (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) hypMap p ξ) =
          (w p)⁻¹ • mvfderiv I_S B p ξ - (mvfderiv I_S w p ξ / w p ^ 2) • B p := fun ξ ↦ by
      have hc := mfderiv_comp_apply p hval_d hhyp_d ξ
      have hval_eq : HyperbolicGeometry.HyperboloidManifold.val ∘ hypMap =
          (fun q ↦ (w q)⁻¹) • B := funext hval_hyp
      have hd : mvfderiv I_S ((fun q ↦ (w q)⁻¹) • B) p ξ =
          (w p)⁻¹ • mvfderiv I_S B p ξ - (mvfderiv I_S w p ξ / w p ^ 2) • B p := by
        rw [mvfderiv_smul hinv_d hB_d]
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          mvfderiv_inv_apply hw_d (hw_ne p) ξ, neg_div, neg_smul, sub_eq_add_neg]
      have hmvf : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          HyperbolicGeometry.HyperboloidManifold.val (hypMap p)
          (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) hypMap p ξ) =
          mvfderiv I_S (HyperbolicGeometry.HyperboloidManifold.val ∘ hypMap) p ξ := by
        rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply, ← hc]
      exact hmvf.trans ((DFunLike.congr_fun (congrArg (mvfderiv I_S · p) hval_eq) ξ).trans hd)
    have h_dψ : ∀ ξ : TangentSpace I_S p,
        (mvfderiv I_S B p ξ).1 = (mvfderiv I_S ψ p ξ).1 ∧
        (snocCLE n).symm (mvfderiv I_S ψ p ξ).2 =
          ((mvfderiv I_S B p ξ).2, mvfderiv I_S w p ξ) := fun ξ ↦ by
      refine ⟨(mvfderiv_prod_fst hB_d ξ).trans (mvfderiv_prod_fst hψ_d ξ).symm, ?_⟩
      rw [mvfderiv_prod_snd hψ_d ξ, mvfderiv_prod_snd hB_d ξ]
      have hcomp := (snocCLE n).symm.toContinuousLinearMap.mvfderiv_comp_apply hψ2_d ξ
      have hf : ((snocCLE n).symm ∘ fun q ↦ (ψ q).2) = fun q ↦ (xHyp q, w q) := by
        ext q <;> rfl
      exact hcomp.symm.trans ((DFunLike.congr_fun (congrArg (mvfderiv I_S · p) hf) ξ).trans
        (mvfderiv_prodMk_apply hxHyp_d hw_d ξ))
    have h_imm : inner ℝ ξ₁ ξ₂ =
        TauCeti.lorentzForm (mvfderiv I_S B p ξ₁) (mvfderiv I_S B p ξ₂) +
          mvfderiv I_S w p ξ₁ * mvfderiv I_S w p ξ₂ := by
      rw [← hψ.inner_mfderiv p ξ₁ ξ₂, minkowskiMetric_apply]
      change minkowskiBilinCLM E_n (mvfderiv I_S ψ p ξ₁) (mvfderiv I_S ψ p ξ₂) = _
      rw [minkowskiBilinCLM_apply, inner_snocCLE_symm n]
      obtain ⟨h1, hs1⟩ := h_dψ ξ₁; obtain ⟨h2, hs2⟩ := h_dψ ξ₂
      rw [hs1, hs2, ← h1, ← h2, TauCeti.lorentzForm_apply]; ring
    rw [HyperbolicGeometry.HyperboloidManifold.inner_tangentSpace_eq_lorentzForm,
      h_dval ξ₁, h_dval ξ₂]
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, hB_norm p, h_lorentz_dB ξ₁]
    rw [TauCeti.lorentzForm_comm (B p) (mvfderiv I_S B p ξ₂), h_lorentz_dB ξ₂, h_imm]
    have hw0 := hw_ne p; field_simp [hw0]; ring
  have hdim_target : Module.finrank ℝ E_S = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin, hdim]
  obtain ⟨Φ, hΦ⟩ := RiemannianGeometry.conformalDiffeomorph_of_pullback_eq_sq hdim_target hhyp_sm
    (hw_sm.inv₀ hw_ne) (fun p ↦ inv_pos.mpr (hw_pos' p)) hconf o (inv_pos.mpr hC) hR₀
    fun p hp ↦ by
      have hb : w p ≤ C * (dist o p * Real.log (dist o p)) := by
        simpa only [hw_eq p, mul_assoc] using hbound p hp
      rw [div_eq_mul_inv, ← mul_inv]
      exact inv_anti₀ (hw_pos' p) hb
  refine ⟨Φ, fun p ↦ ⟨?_, ?_⟩, fun p ξ₁ ξ₂ ↦ ?_⟩
  · have hv := congrArg HyperbolicGeometry.HyperboloidManifold.val (congrFun hΦ p)
    rw [hval_hyp p] at hv
    have hv1 := congrArg Prod.fst hv
    rw [HyperbolicGeometry.HyperboloidManifold.fst_val] at hv1
    exact hv1.trans (by simp [B, u, hw_eq p, div_eq_inv_mul])
  · have hv := congrArg HyperbolicGeometry.HyperboloidManifold.val (congrFun hΦ p)
    rw [hval_hyp p] at hv
    have hv2 := congrArg Prod.snd hv
    rw [HyperbolicGeometry.HyperboloidManifold.snd_val] at hv2
    exact hv2.trans (by simp [B, xHyp, hw_eq p])
  · have hderiv := congrArg (fun f : S →
        HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) ↦
        inner ℝ (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f p ξ₁)
          (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f p ξ₂)) hΦ
    exact hderiv.trans (by simpa [hw_eq p] using hconf p ξ₁ ξ₂)

private lemma isSpacelikeIsometricImmersion_prodMap_swapCoordCLE
    (n : ℕ)
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 1))}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 1)))) ψ)
    (i j : Fin (n + 1)) :
    IsSpacelikeIsometricImmersion I_S (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 1))))
      (Prod.map id (swapCoordCLE n i j) ∘ ψ) := by
  rw [isSpacelikeIsometricImmersion_iff]
  refine ⟨?_, fun p v w ↦ ?_⟩
  · rw [← prodSwapCoordCLE_coe n i j]
    exact (prodSwapCoordCLE n i j).toContinuousLinearMap.contDiff.contMDiff.comp hψ.contMDiff
  · have hd : ∀ ξ : TangentSpace I_S p,
        mfderiv I_S 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1)))
          (Prod.map id (swapCoordCLE n i j) ∘ ψ) p ξ =
          Prod.map id (swapCoordCLE n i j)
            (mfderiv I_S 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1))) ψ p ξ) := fun ξ ↦ by
      have hc := (prodSwapCoordCLE n i j).toContinuousLinearMap.mvfderiv_comp_apply
        (hψ.mdifferentiableAt p) ξ
      rw [← prodSwapCoordCLE_coe n i j]; exact hc
    have hmb1 := minkowskiBilinCLM_eq_lorentzForm (EuclideanSpace ℝ (Fin (n + 1)))
      (mfderiv I_S 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1)))
        (Prod.map id (swapCoordCLE n i j) ∘ ψ) p v)
      (mfderiv I_S 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1)))
        (Prod.map id (swapCoordCLE n i j) ∘ ψ) p w)
    have hswap := lorentzForm_prodMap_swapCoordCLE n i j
      (mfderiv I_S 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1))) ψ p v)
      (mfderiv I_S 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1))) ψ p w)
    rw [minkowskiMetric_apply, hmb1, hd v, hd w, hswap]
    have hi := hψ.inner_mfderiv p v w
    have hmb2 := minkowskiBilinCLM_eq_lorentzForm (EuclideanSpace ℝ (Fin (n + 1)))
      (mfderiv I_S 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1))) ψ p v)
      (mfderiv I_S 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1))) ψ p w)
    rw [minkowskiMetric_apply, hmb2] at hi
    exact hi

/-- **Theorem 4.3 (`thm:02`)**: A complete connected spacelike `n`-submanifold
`ψ : S → Λ⁺ ⊂ L^{n+2}` admitting a positive spacelike coordinate function `w(p) = (ψ p).2 i`
satisfying `w(p) ≤ C r(p) log r(p)` for large distance is conformally diffeomorphic to `ℍⁿ`
with conformal factor `w⁻²`. -/
theorem thm_4_3_lightCone_conformal_hyperbolic
    (n : ℕ)
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
    {S : Type*} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun p : S ↦ TangentSpace I_S p)]
    [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompleteSpace S]
    (hdim : Module.finrank ℝ E_S = n)
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 1))}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 1)))) ψ)
    (hcone : ∀ p : S, ψ p ∈ futureLightCone (EuclideanSpace ℝ (Fin (n + 1))))
    (i : Fin (n + 1))
    (hw_pos : ∀ p : S, 0 < (ψ p).2 i)
    (o : S) {C R₀ : ℝ} (hC : 0 < C) (hR₀ : 1 < R₀)
    (hbound : ∀ p : S, R₀ ≤ dist o p → (ψ p).2 i ≤ C * dist o p * Real.log (dist o p)) :
    ∃ Φ : S ≃ₘ^∞⟮I_S, 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯
        (HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n))),
      ∀ (p : S) (ξ₁ ξ₂ : TangentSpace I_S p),
        inner ℝ (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Φ p ξ₁)
          (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Φ p ξ₂) =
          ((ψ p).2 i)⁻¹ ^ 2 * inner ℝ ξ₁ ξ₂ := by
  have hψ' := isSpacelikeIsometricImmersion_prodMap_swapCoordCLE n hψ i (Fin.last n)
  have hcone' : ∀ p : S, (Prod.map id (swapCoordCLE n i (Fin.last n)) ∘ ψ) p ∈
      futureLightCone (EuclideanSpace ℝ (Fin (n + 1))) := fun p ↦
    (prodMap_swapCoordCLE_mem_futureLightCone n i (Fin.last n) (ψ p)).mpr (hcone p)
  have hw' : ∀ p : S,
      ((Prod.map id (swapCoordCLE n i (Fin.last n)) ∘ ψ) p).2 (Fin.last n) = (ψ p).2 i :=
    fun p ↦ swapCoordCLE_apply_last n i (ψ p).2
  obtain ⟨Φ, _, hconf⟩ := thm_4_3_aux n hdim hψ' hcone'
    (fun p ↦ (hw' p) ▸ hw_pos p) o hC hR₀ (fun p hp ↦ (hw' p) ▸ hbound p hp)
  exact ⟨Φ, fun p ξ₁ ξ₂ ↦ (hconf p ξ₁ ξ₂).trans (by rw [hw' p])⟩

/-- **Corollary 4.4**: For `1 ≤ n`, a complete connected spacelike `n`-submanifold
`ψ : S → Λ⁺ ⊂ L^{n+2}` satisfying the hypotheses of `thm_4_3_lightCone_conformal_hyperbolic`
cannot be compact. -/
theorem cor_4_4_noncompact
    (n : ℕ) (hn : 1 ≤ n)
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
    {S : Type*} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun p : S ↦ TangentSpace I_S p)]
    [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompleteSpace S]
    (hdim : Module.finrank ℝ E_S = n)
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 1))}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 1)))) ψ)
    (hcone : ∀ p : S, ψ p ∈ futureLightCone (EuclideanSpace ℝ (Fin (n + 1))))
    (i : Fin (n + 1))
    (hw_pos : ∀ p : S, 0 < (ψ p).2 i)
    (o : S) {C R₀ : ℝ} (hC : 0 < C) (hR₀ : 1 < R₀)
    (hbound : ∀ p : S, R₀ ≤ dist o p → (ψ p).2 i ≤ C * dist o p * Real.log (dist o p)) :
    ¬ CompactSpace S := by
  intro _
  obtain ⟨Φ, _⟩ :=
    thm_4_3_lightCone_conformal_hyperbolic n hdim hψ hcone i hw_pos o hC hR₀ hbound
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have _ : CompactSpace (HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n))) :=
    Φ.toHomeomorph.compactSpace
  exact noncompact_univ (HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)))
    isCompact_univ

end Theorem43AndCorollary44

section Example45

/-- Canonical light-cone embedding `ψ_f(p) = (f(p) p, f(p))` of `ℍⁿ` into `Λ⁺ ⊂ L^{n+2}`. -/
def lightConeHypMap (n : ℕ)
    (f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n))) :
    ℝ × EuclideanSpace ℝ (Fin (n + 1)) :=
  (f p * p.time, snocCLE n (f p • p.space, f p))

/-- Unfolding lemma for `lightConeHypMap`. -/
lemma lightConeHypMap_def (n : ℕ)
    (f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n))) :
    lightConeHypMap n f p = (f p * p.time, snocCLE n (f p • p.space, f p)) := by rfl

/-- Time coordinate of `lightConeHypMap`. -/
@[simp, grind =]
lemma lightConeHypMap_fst (n : ℕ)
    (f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n))) :
    (lightConeHypMap n f p).1 = f p * p.time := by rfl

/-- Spatial part of `lightConeHypMap`. -/
@[simp, grind =]
lemma lightConeHypMap_snd (n : ℕ)
    (f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n))) :
    (lightConeHypMap n f p).2 = snocCLE n (f p • p.space, f p) := by rfl

/-- Last spatial coordinate of `lightConeHypMap`. -/
lemma lightConeHypMap_snd_last (n : ℕ)
    (f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n))) :
    (lightConeHypMap n f p).2 (Fin.last n) = f p := by
  simp [lightConeHypMap_snd]

/-- Initial `n` spatial coordinates of `lightConeHypMap`. -/
lemma lightConeHypMap_snd_castSucc (n : ℕ)
    (f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    (lightConeHypMap n f p).2 i.castSucc = f p * p.space i := by
  simp [lightConeHypMap_snd]

/-- If `0 < f p`, then `lightConeHypMap n f p` lies in the future light cone `Λ⁺`. -/
lemma lightConeHypMap_mem_futureLightCone (n : ℕ)
    {f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hf_pos : ∀ p, 0 < f p)
    (p : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n))) :
    lightConeHypMap n f p ∈ futureLightCone (EuclideanSpace ℝ (Fin (n + 1))) := by
  rw [mem_futureLightCone, TauCeti.lorentzForm_apply, lightConeHypMap_fst, lightConeHypMap_snd,
    inner_snocCLE]
  dsimp only
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  refine ⟨?_, mul_pos (hf_pos p) p.time_pos⟩
  have htsq := p.time_sq
  calc f p * (f p * ‖p.space‖ ^ 2) + f p * f p - f p * p.time * (f p * p.time)
      = f p ^ 2 * (1 + ‖p.space‖ ^ 2 - p.time ^ 2) := by ring
    _ = 0 := by rw [← htsq, sub_self, mul_zero]

/-- Smoothness of `lightConeHypMap`. -/
lemma lightConeHypMap_contMDiff (n : ℕ) {k : ℕ∞ω}
    {f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) k f) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1))) k
      (lightConeHypMap n f) :=
  (hf.mul HyperbolicGeometry.HyperboloidManifold.contMDiff_time).prodMk_space
    ((snocCLE n).toContinuousLinearMap.contDiff.contMDiff.comp
      ((hf.smul HyperbolicGeometry.HyperboloidManifold.contMDiff_space).prodMk_space hf))

/-- When `f` is continuous and positive, `lightConeHypMap n f` is a topological embedding. -/
lemma lightConeHypMap_isEmbedding (n : ℕ)
    {f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hf_cont : Continuous f) (hf_pos : ∀ p, 0 < f p) :
    Topology.IsEmbedding (lightConeHypMap n f) := by
  let g : ℝ × EuclideanSpace ℝ (Fin (n + 1)) →
      HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) :=
    fun q ↦ HyperbolicGeometry.HyperboloidManifold.paramEquiv
      ((q.2 (Fin.last n))⁻¹ • ((snocCLE n).symm q.2).1)
  have hleft : LeftInverse g (lightConeHypMap n f) := fun p ↦ by
    dsimp only [g]
    rw [lightConeHypMap_snd_last, lightConeHypMap_snd, ContinuousLinearEquiv.symm_apply_apply]
    simp [(hf_pos p).ne']
  have hcont : Continuous (lightConeHypMap n f) :=
    (hf_cont.mul HyperbolicGeometry.HyperboloidManifold.continuous_time).prodMk
      ((snocCLE n).continuous.comp
        ((hf_cont.smul HyperbolicGeometry.HyperboloidManifold.continuous_space).prodMk hf_cont))
  have hg_cont : ∀ p, ContinuousAt g (lightConeHypMap n f p) := fun p ↦ by
    have hlast : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) ↦ q.2 (Fin.last n) :=
      (EuclideanSpace.proj (Fin.last n)).continuous.comp continuous_snd
    have hhead : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) ↦
        ((snocCLE n).symm q.2).1 :=
      continuous_fst.comp ((snocCLE n).symm.continuous.comp continuous_snd)
    have hinv : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) ↦ (q.2 (Fin.last n))⁻¹)
        (lightConeHypMap n f p) :=
      hlast.continuousAt.inv₀ (by rw [lightConeHypMap_snd_last]; exact (hf_pos p).ne')
    exact HyperbolicGeometry.HyperboloidManifold.paramEquiv.continuous.continuousAt.comp
      (hinv.smul hhead.continuousAt)
  refine Topology.IsEmbedding.mk ?_ hleft.injective
  rw [Topology.isInducing_iff_nhds]
  intro p
  refine le_antisymm hcont.continuousAt.tendsto.le_comap ?_
  have ht : Filter.Tendsto (g ∘ lightConeHypMap n f)
      (Filter.comap (lightConeHypMap n f) (𝓝 (lightConeHypMap n f p))) (𝓝 p) := by
    simpa only [Function.comp_def, hleft p] using (hg_cont p).tendsto.comp Filter.tendsto_comap
  rw [show g ∘ lightConeHypMap n f = id from funext hleft] at ht
  exact Filter.tendsto_id'.mp ht

private lemma lorentzForm_val_mvfderiv_val {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : HyperbolicGeometry.HyperboloidManifold E)
    (v : TangentSpace 𝓘(ℝ, E) p) :
    TauCeti.lorentzForm p.val (mvfderiv 𝓘(ℝ, E) HyperbolicGeometry.HyperboloidManifold.val p v) =
      0 := by
  let val := HyperbolicGeometry.HyperboloidManifold.val (E := E)
  have hval_d : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) val p :=
    (HyperbolicGeometry.HyperboloidManifold.contMDiff_val (n := 1) p).mdifferentiableAt one_ne_zero
  have htime_d : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) HyperbolicGeometry.HyperboloidManifold.time p :=
    (HyperbolicGeometry.HyperboloidManifold.contMDiff_time (n := 1) p).mdifferentiableAt
      one_ne_zero
  have hspace_d : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E)
      HyperbolicGeometry.HyperboloidManifold.space p :=
    (HyperbolicGeometry.HyperboloidManifold.contMDiff_space (n := 1) p).mdifferentiableAt
      one_ne_zero
  have heq : (fun q : HyperbolicGeometry.HyperboloidManifold E ↦
      inner ℝ q.space q.space - q.time * q.time) = fun _ ↦ (-1 : ℝ) := funext fun q ↦ by
    have h := HyperbolicGeometry.HyperboloidManifold.lorentzForm_val_self q
    rwa [TauCeti.lorentzForm_apply, HyperbolicGeometry.HyperboloidManifold.fst_val,
      HyperbolicGeometry.HyperboloidManifold.snd_val] at h
  have htot := congrArg (fun g : HyperbolicGeometry.HyperboloidManifold E → ℝ ↦
      mvfderiv 𝓘(ℝ, E) g p v) heq
  have hsub := DFunLike.congr_fun
    (mvfderiv_sub (mvfderiv_inner_self_mdiff hspace_d) (htime_d.mul htime_d)) v
  change mvfderiv 𝓘(ℝ, E)
    (fun q : HyperbolicGeometry.HyperboloidManifold E ↦ inner ℝ q.space q.space - q.time * q.time)
    p v = _ at hsub
  have htt : mvfderiv 𝓘(ℝ, E)
      (HyperbolicGeometry.HyperboloidManifold.time * HyperbolicGeometry.HyperboloidManifold.time)
      p v = 2 * p.time * mvfderiv 𝓘(ℝ, E) HyperbolicGeometry.HyperboloidManifold.time p v :=
    mvfderiv_mul_self_apply htime_d v
  rw [mvfderiv_const, zero_apply, hsub, sub_apply,
    TauCeti.mvfderiv_inner_apply (𝕜 := ℝ) hspace_d hspace_d v, htt] at htot
  have hf1 : (mvfderiv 𝓘(ℝ, E) val p v).1 =
      mvfderiv 𝓘(ℝ, E) HyperbolicGeometry.HyperboloidManifold.time p v := by
    have he : (ContinuousLinearMap.fst ℝ ℝ E ∘ val) = HyperbolicGeometry.HyperboloidManifold.time :=
      funext fun q ↦ q.fst_val
    rw [← he]; exact ((ContinuousLinearMap.fst ℝ ℝ E).mvfderiv_comp_apply hval_d v).symm
  have hf2 : (mvfderiv 𝓘(ℝ, E) val p v).2 =
      mvfderiv 𝓘(ℝ, E) HyperbolicGeometry.HyperboloidManifold.space p v := by
    have he :
        (ContinuousLinearMap.snd ℝ ℝ E ∘ val) = HyperbolicGeometry.HyperboloidManifold.space :=
      funext fun q ↦ q.snd_val
    rw [← he]; exact ((ContinuousLinearMap.snd ℝ ℝ E).mvfderiv_comp_apply hval_d v).symm
  rw [TauCeti.lorentzForm_apply, HyperbolicGeometry.HyperboloidManifold.fst_val,
    HyperbolicGeometry.HyperboloidManifold.snd_val, hf1, hf2]
  have hcom := real_inner_comm
    (mvfderiv 𝓘(ℝ, E) HyperbolicGeometry.HyperboloidManifold.space p v) p.space
  linarith

/-- Pullback of the ambient Minkowski metric along `lightConeHypMap n f` equals `f² g_{ℍⁿ}`. -/
lemma lightConeHypMap_pullback (n : ℕ)
    {f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ f)
    (p : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p) :
    minkowskiMetric (EuclideanSpace ℝ (Fin (n + 1))) (lightConeHypMap n f p)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1)))
        (lightConeHypMap n f) p v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1)))
        (lightConeHypMap n f) p w) =
      f p ^ 2 * inner ℝ v w := by
  let E := EuclideanSpace ℝ (Fin n)
  let E_n := EuclideanSpace ℝ (Fin (n + 1))
  let ψf := lightConeHypMap n f
  have hψf_d : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E_n) ψf p :=
    ((lightConeHypMap_contMDiff n hf) p).mdifferentiableAt (by simp)
  have hf_d : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f p := (hf p).mdifferentiableAt (by simp)
  have ht_d : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) HyperbolicGeometry.HyperboloidManifold.time p :=
    (HyperbolicGeometry.HyperboloidManifold.contMDiff_time (n := 1) p).mdifferentiableAt
      one_ne_zero
  have hx_d : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) HyperbolicGeometry.HyperboloidManifold.space p :=
    (HyperbolicGeometry.HyperboloidManifold.contMDiff_space (n := 1) p).mdifferentiableAt
      one_ne_zero
  have hval_d : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E)
      HyperbolicGeometry.HyperboloidManifold.val p :=
    (HyperbolicGeometry.HyperboloidManifold.contMDiff_val (n := 1) p).mdifferentiableAt
      one_ne_zero
  have hval1 : ∀ ξ : TangentSpace 𝓘(ℝ, E) p,
      (mvfderiv 𝓘(ℝ, E) HyperbolicGeometry.HyperboloidManifold.val p ξ).1 =
        mvfderiv 𝓘(ℝ, E) HyperbolicGeometry.HyperboloidManifold.time p ξ := fun ξ ↦ by
    have he : (ContinuousLinearMap.fst ℝ ℝ E ∘ HyperbolicGeometry.HyperboloidManifold.val) =
        HyperbolicGeometry.HyperboloidManifold.time := funext fun q ↦ q.fst_val
    rw [← he]; exact ((ContinuousLinearMap.fst ℝ ℝ E).mvfderiv_comp_apply hval_d ξ).symm
  have hval2 : ∀ ξ : TangentSpace 𝓘(ℝ, E) p,
      (mvfderiv 𝓘(ℝ, E) HyperbolicGeometry.HyperboloidManifold.val p ξ).2 =
        mvfderiv 𝓘(ℝ, E) HyperbolicGeometry.HyperboloidManifold.space p ξ := fun ξ ↦ by
    have he : (ContinuousLinearMap.snd ℝ ℝ E ∘ HyperbolicGeometry.HyperboloidManifold.val) =
        HyperbolicGeometry.HyperboloidManifold.space := funext fun q ↦ q.snd_val
    rw [← he]; exact ((ContinuousLinearMap.snd ℝ ℝ E).mvfderiv_comp_apply hval_d ξ).symm
  have h_dψf : ∀ ξ : TangentSpace 𝓘(ℝ, E) p,
      (mvfderiv 𝓘(ℝ, E) ψf p ξ).1 =
        mvfderiv 𝓘(ℝ, E) f p ξ * p.time +
          f p * mvfderiv 𝓘(ℝ, E) HyperbolicGeometry.HyperboloidManifold.time p ξ ∧
      (snocCLE n).symm (mvfderiv 𝓘(ℝ, E) ψf p ξ).2 =
        (mvfderiv 𝓘(ℝ, E) f p ξ • p.space +
          f p • mvfderiv 𝓘(ℝ, E) HyperbolicGeometry.HyperboloidManifold.space p ξ,
          mvfderiv 𝓘(ℝ, E) f p ξ) := fun ξ ↦ by
    have h1 : (mvfderiv 𝓘(ℝ, E) ψf p ξ).1 = mvfderiv 𝓘(ℝ, E) (fun q ↦ f q * q.time) p ξ :=
      mvfderiv_prod_fst hψf_d ξ
    have h1' : mvfderiv 𝓘(ℝ, E) (fun q ↦ f q * q.time) p ξ =
        mvfderiv 𝓘(ℝ, E) f p ξ * p.time +
          f p * mvfderiv 𝓘(ℝ, E) HyperbolicGeometry.HyperboloidManifold.time p ξ := by
      have h := DFunLike.congr_fun (mvfderiv_mul hf_d ht_d) ξ
      change mvfderiv 𝓘(ℝ, E) (fun q ↦ f q * q.time) p ξ = _ at h
      rw [add_apply, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul] at h
      linarith
    have h2 : (mvfderiv 𝓘(ℝ, E) ψf p ξ).2 =
        mvfderiv 𝓘(ℝ, E) (fun q ↦ snocCLE n (f q • q.space, f q)) p ξ :=
      mvfderiv_prod_snd hψf_d ξ
    refine ⟨h1.trans h1', ?_⟩
    rw [h2]
    have hs := (snocCLE n).symm.toContinuousLinearMap.mvfderiv_comp_apply
      ((snocCLE n).toContinuousLinearMap.differentiableAt.mdifferentiableAt.comp p
        ((hf_d.smul hx_d).prodMk_space hf_d)) ξ
    have hcomp : ((snocCLE n).symm ∘ fun q ↦ snocCLE n (f q • q.space, f q)) =
        fun q ↦ (f q • q.space, f q) := funext fun q ↦ (snocCLE n).symm_apply_apply _
    have hsm : mvfderiv 𝓘(ℝ, E) (fun q ↦ f q • q.space) p ξ =
        mvfderiv 𝓘(ℝ, E) f p ξ • p.space +
          f p • mvfderiv 𝓘(ℝ, E) HyperbolicGeometry.HyperboloidManifold.space p ξ := by
      have h := DFunLike.congr_fun (mvfderiv_smul hf_d hx_d) ξ
      change mvfderiv 𝓘(ℝ, E) (fun q ↦ f q • q.space) p ξ = _ at h
      rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at h
      exact h.trans (add_comm _ _)
    refine hs.symm.trans ((DFunLike.congr_fun (congrArg (mvfderiv 𝓘(ℝ, E) · p) hcomp) ξ).trans ?_)
    have hpm := mvfderiv_prodMk_apply (hf_d.smul hx_d) hf_d ξ
    change mvfderiv 𝓘(ℝ, E) (fun q ↦ (f q • q.space, f q)) p ξ =
      (mvfderiv 𝓘(ℝ, E) (fun q ↦ f q • q.space) p ξ, mvfderiv 𝓘(ℝ, E) f p ξ) at hpm
    rw [hpm, hsm]
  have hval_ortho : ∀ ξ : TangentSpace 𝓘(ℝ, E) p,
      inner ℝ p.space (mvfderiv 𝓘(ℝ, E) HyperbolicGeometry.HyperboloidManifold.space p ξ) =
        p.time * mvfderiv 𝓘(ℝ, E) HyperbolicGeometry.HyperboloidManifold.time p ξ := fun ξ ↦ by
    have h := lorentzForm_val_mvfderiv_val p ξ
    rw [TauCeti.lorentzForm_apply, HyperbolicGeometry.HyperboloidManifold.fst_val,
      HyperbolicGeometry.HyperboloidManifold.snd_val, hval1 ξ, hval2 ξ] at h
    linarith
  have hval_ortho' : ∀ ξ : TangentSpace 𝓘(ℝ, E) p,
      inner ℝ (mvfderiv 𝓘(ℝ, E) HyperbolicGeometry.HyperboloidManifold.space p ξ) p.space =
        p.time * mvfderiv 𝓘(ℝ, E) HyperbolicGeometry.HyperboloidManifold.time p ξ := fun ξ ↦ by
    rw [real_inner_comm]; exact hval_ortho ξ
  have hinner_vw : inner ℝ v w =
      inner ℝ (mvfderiv 𝓘(ℝ, E) HyperbolicGeometry.HyperboloidManifold.space p v)
          (mvfderiv 𝓘(ℝ, E) HyperbolicGeometry.HyperboloidManifold.space p w) -
        mvfderiv 𝓘(ℝ, E) HyperbolicGeometry.HyperboloidManifold.time p v *
          mvfderiv 𝓘(ℝ, E) HyperbolicGeometry.HyperboloidManifold.time p w := by
    rw [HyperbolicGeometry.HyperboloidManifold.inner_tangentSpace_eq_lorentzForm,
      TauCeti.lorentzForm_apply, hval1 v, hval2 v, hval1 w, hval2 w]
  rw [minkowskiMetric_apply]
  change minkowskiBilinCLM E_n (mvfderiv 𝓘(ℝ, E) ψf p v) (mvfderiv 𝓘(ℝ, E) ψf p w) = _
  rw [minkowskiBilinCLM_apply, inner_snocCLE_symm n]
  obtain ⟨hv1, hv2⟩ := h_dψf v; obtain ⟨hw1, hw2⟩ := h_dψf w
  rw [hv1, hv2, hw1, hw2]
  dsimp only
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  rw [hval_ortho' v, hval_ortho w, hinner_vw]
  have htsq := p.time_sq
  linear_combination -(mvfderiv 𝓘(ℝ, E) f p v * mvfderiv 𝓘(ℝ, E) f p w) * htsq

/-- **Example 4.5 (`ex:hyperbolic`)**: For any positive smooth `f : ℍⁿ → (0, +∞)`,
`lightConeHypMap n f` is a smooth topological embedding into `Λ⁺` whose Minkowski pullback is
`f² g_{ℍⁿ}`. -/
theorem ex_4_5_lightConeHypMap (n : ℕ)
    {f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ p, 0 < f p) :
    (∀ p, lightConeHypMap n f p ∈ futureLightCone (EuclideanSpace ℝ (Fin (n + 1)))) ∧
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1))) ∞
      (lightConeHypMap n f) ∧
    Topology.IsEmbedding (lightConeHypMap n f) ∧
    ∀ (p : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)))
      (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p),
      minkowskiMetric (EuclideanSpace ℝ (Fin (n + 1))) (lightConeHypMap n f p)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1)))
          (lightConeHypMap n f) p v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1)))
          (lightConeHypMap n f) p w) =
        f p ^ 2 * inner ℝ v w :=
  ⟨lightConeHypMap_mem_futureLightCone n hf_pos,
   lightConeHypMap_contMDiff n hf,
   lightConeHypMap_isEmbedding n hf.continuous hf_pos,
   fun p v w ↦ lightConeHypMap_pullback n hf p v w⟩

/-- On `(ℍⁿ, f² g_{ℍⁿ})`, `lightConeHypMap n f` is a spacelike isometric immersion into
Minkowski spacetime `L^{n+2}`. -/
theorem ex_4_5_isSpacelikeIsometricImmersion (n : ℕ)
    {f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ p, 0 < f p) :
    let g_conf :=
      (HyperbolicGeometry.HyperboloidManifold.hyperboloidMetric
        (EuclideanSpace ℝ (Fin n))).rescale (fun p ↦ f p ^ 2) (hf.pow 2)
        (fun p ↦ sq_pos_of_pos (hf_pos p))
    IsSpacelikeIsometricImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 1))))
      (lightConeHypMap n f ∘ TauCeti.WithMetric.ofWithMetric (g := g_conf)) := by
  intro g_conf
  have hsm := lightConeHypMap_contMDiff n hf
  rw [isSpacelikeIsometricImmersion_iff]
  refine ⟨hsm.comp TauCeti.WithMetric.contMDiff_ofWithMetric, fun p v w ↦ ?_⟩
  rw [TauCeti.WithMetric.mfderiv_comp_ofWithMetric,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  dsimp only [Function.comp_def]
  rw [lightConeHypMap_pullback n hf p.ofWithMetric, TauCeti.WithMetric.inner_rescale,
    HyperbolicGeometry.HyperboloidManifold.hyperboloidMetric_inner,
    ← HyperbolicGeometry.HyperboloidManifold.inner_tangentSpace_eq_lorentzForm]

end Example45

section Theorem46Erratum

private def consZeroCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := fun x ↦ WithLp.toLp 2 (Fin.cons 0 x)
      map_add' := fun x y ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
      map_smul' := fun c x ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp }
  { toLinearMap := f, cont := f.continuous_of_finiteDimensional }

private lemma consZeroCLM_apply_zero (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    consZeroCLM n x 0 = 0 := by simp [consZeroCLM]

private lemma consZeroCLM_apply_succ (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    consZeroCLM n x i.succ = x i := by simp [consZeroCLM]

private lemma inner_consZeroCLM (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (consZeroCLM n x) (consZeroCLM n y) = inner ℝ x y := by
  simp only [PiLp.inner_apply, Fin.sum_univ_succ, consZeroCLM_apply_zero,
    consZeroCLM_apply_succ, RCLike.inner_apply, conj_trivial, mul_zero, zero_add]

private def consOneVec (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons 1 0)

private lemma consOneVec_zero (n : ℕ) : consOneVec n 0 = 1 := by rfl

private lemma consOneVec_succ (n : ℕ) (i : Fin n) : consOneVec n i.succ = 0 := by rfl

private def counterexamplePsi
    (p : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin 2))) :
    ℝ × EuclideanSpace ℝ (Fin 3) :=
  (p.time, consOneVec 2 + consZeroCLM 2 p.space)

/-- **Erratum 1 (standing-hypotheses witness & counterexample to Theorem 4.6)**:
On `ℍ²`, `ψ(p) = (p.time, WithLp.toLp 2 (Fin.cons 1 p.space))` satisfies all standing and
local hypotheses of Theorem 4.6 for `i = 0` (`ψ₂` in 1-based indexing, `w ≡ 1`, `C = 1`, `R₀ = 2`),
yet cannot factor as `lightConeHypMap 2 f ∘ Ψ` for any `Ψ : ℍ² → ℍ²` and `f > 0` because
`(ψ (paramEquiv (WithLp.toLp 2 ![0, -1]))).2 (Fin.last 2) = -1 < 0`. -/
theorem thm_4_6_counterexample_witness :
    let E_S := EuclideanSpace ℝ (Fin 2)
    let S := HyperbolicGeometry.HyperboloidManifold E_S
    let o : S := HyperbolicGeometry.HyperboloidManifold.basepoint
    ∃ ψ : S → ℝ × EuclideanSpace ℝ (Fin 3),
      Module.finrank ℝ E_S = 2 ∧
      IsSpacelikeIsometricImmersion 𝓘(ℝ, E_S)
        (minkowskiMetric (EuclideanSpace ℝ (Fin 3))) ψ ∧
      (∀ p : S, ψ p ∈ futureLightCone (EuclideanSpace ℝ (Fin 3))) ∧
      (∀ p : S, 0 < (ψ p).2 0) ∧
      (∀ p : S, (2 : ℝ) ≤ dist o p → (ψ p).2 0 ≤ (1 : ℝ) * dist o p * Real.log (dist o p)) ∧
      ∀ (Ψ : S → S) (f : S → ℝ), (∀ q : S, 0 < f q) → ψ ≠ lightConeHypMap 2 f ∘ Ψ := by
  intro E_S S o
  let L : (ℝ × E_S) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3)) :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap (consZeroCLM 2)
  have hpsi_eq : counterexamplePsi =
      (fun v : ℝ × E_S ↦ (0, consOneVec 2) + L v) ∘
        HyperbolicGeometry.HyperboloidManifold.val := by
    ext p
    · simp [counterexamplePsi, L, HyperbolicGeometry.HyperboloidManifold.fst_val]
    · simp [counterexamplePsi, L, HyperbolicGeometry.HyperboloidManifold.snd_val]
  have haff_sm : ContMDiff 𝓘(ℝ, ℝ × E_S) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
      (fun v : ℝ × E_S ↦ (0, consOneVec 2) + L v) :=
    (contDiff_const.add L.contDiff).contMDiff
  have himm : IsSpacelikeIsometricImmersion 𝓘(ℝ, E_S)
      (minkowskiMetric (EuclideanSpace ℝ (Fin 3))) counterexamplePsi := by
    rw [isSpacelikeIsometricImmersion_iff]
    refine ⟨?_, fun p ξ₁ ξ₂ ↦ ?_⟩
    · rw [hpsi_eq]; exact haff_sm.comp HyperbolicGeometry.HyperboloidManifold.contMDiff_val
    · have hd : ∀ ξ : TangentSpace 𝓘(ℝ, E_S) p,
          mfderiv 𝓘(ℝ, E_S) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) counterexamplePsi p ξ =
            L (mvfderiv 𝓘(ℝ, E_S) HyperbolicGeometry.HyperboloidManifold.val p ξ) := fun ξ ↦ by
        have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × E_S) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
            (fun v : ℝ × E_S ↦ (0, consOneVec 2) + L v) p.val :=
          (haff_sm p.val).mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt 𝓘(ℝ, E_S) 𝓘(ℝ, ℝ × E_S)
            HyperbolicGeometry.HyperboloidManifold.val p :=
          (HyperbolicGeometry.HyperboloidManifold.contMDiff_val (n := 1) p).mdifferentiableAt
            one_ne_zero
        have hf : mfderiv 𝓘(ℝ, ℝ × E_S) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
            (fun v : ℝ × E_S ↦ (0, consOneVec 2) + L v) p.val = L := by
          rw [mfderiv_eq_fderiv]
          exact ((hasFDerivAt_const (0, consOneVec 2) p.val).add L.hasFDerivAt).congr_fderiv
            (zero_add L) |>.fderiv
        rw [hpsi_eq, mfderiv_comp_apply p h1 h2 ξ, hf]; rfl
      rw [minkowskiMetric_apply]
      change minkowskiBilinCLM (EuclideanSpace ℝ (Fin 3)) _ _ = _
      rw [hd ξ₁, hd ξ₂, minkowskiBilinCLM_apply]
      change inner ℝ (consZeroCLM 2 _) (consZeroCLM 2 _) - _ = _
      rw [inner_consZeroCLM,
        HyperbolicGeometry.HyperboloidManifold.inner_tangentSpace_eq_lorentzForm,
        TauCeti.lorentzForm_apply]
      rfl
  refine ⟨counterexamplePsi, finrank_euclideanSpace_fin, himm, fun p ↦ ?_, fun p ↦ ?_,
      fun p hp ↦ ?_, fun Ψ f hf hEq ↦ ?_⟩
  · rw [mem_futureLightCone, TauCeti.lorentzForm_apply]
    have hin : inner ℝ (consOneVec 2 + consZeroCLM 2 p.space)
        (consOneVec 2 + consZeroCLM 2 p.space) = 1 + ‖p.space‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
      simp [consOneVec_zero, consOneVec_succ, consZeroCLM_apply_zero, consZeroCLM_apply_succ]
    refine ⟨?_, p.time_pos⟩
    dsimp only [counterexamplePsi]
    rw [hin, ← sq, p.time_sq, sub_self]
  · simp [counterexamplePsi, consOneVec_zero, consZeroCLM_apply_zero]
  · have hcoord : (counterexamplePsi p).2 0 = 1 := by
      simp [counterexamplePsi, consOneVec_zero, consZeroCLM_apply_zero]
    rw [hcoord, one_mul]
    have hexp_bd := Real.exp_bound (x := 1) (by norm_num) (n := 3) (by norm_num)
    have hexp4 : Real.exp 1 < 4 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial] at hexp_bd
      linarith [abs_le.mp hexp_bd]
    have hlog2 : 1 < 2 * Real.log 2 := by
      have h4 : (1 : ℝ) < Real.log ((2 : ℝ) ^ 2) := by
        rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
        linarith
      rwa [Real.log_pow] at h4
    have hlog_pos : 0 < Real.log 2 := by linarith
    have hlog_le : Real.log 2 ≤ Real.log (dist o p) := Real.log_le_log (by norm_num) hp
    nlinarith
  · let p₀ : S := HyperbolicGeometry.HyperboloidManifold.paramEquiv (WithLp.toLp 2 ![0, -1])
    have hval := congrArg (fun g : S → ℝ × EuclideanSpace ℝ (Fin 3) ↦ (g p₀).2 (Fin.last 2)) hEq
    have hl : (counterexamplePsi p₀).2 (Fin.last 2) = -1 := by
      have hlast : Fin.last 2 = (1 : Fin 2).succ := rfl
      dsimp only [counterexamplePsi]
      rw [PiLp.add_apply, hlast, consOneVec_succ, consZeroCLM_apply_succ, zero_add,
        HyperbolicGeometry.HyperboloidManifold.space_paramEquiv]
      rfl
    have hr : (lightConeHypMap 2 f (Ψ p₀)).2 (Fin.last 2) = f (Ψ p₀) :=
      lightConeHypMap_snd_last 2 f (Ψ p₀)
    dsimp only at hval
    rw [hl, Function.comp_apply, hr] at hval
    linarith [hf (Ψ p₀)]

/-- **Erratum 1 (literal disproof of Theorem 4.6)**: The literal universal statement of
Theorem 4.6 (assuming an arbitrary positive spacelike coordinate `ψᵢ` without permuting `i` to
`n + 2` in the factorization) is false even for `n = 2`. -/
theorem thm_4_6_literal_false :
    ¬ ∀ (n : ℕ) (_ : 2 ≤ n)
      {E_S : Type} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
      {H_S : Type} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
      {S : Type} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
      [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
      [IsContMDiffRiemannianBundle I_S ∞ E_S (fun p : S ↦ TangentSpace I_S p)]
      [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompleteSpace S],
      Module.finrank ℝ E_S = n →
      ∀ {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 1))},
        IsSpacelikeIsometricImmersion I_S
          (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 1)))) ψ →
        (∀ p : S, ψ p ∈ futureLightCone (EuclideanSpace ℝ (Fin (n + 1)))) →
        ∀ (i : Fin (n + 1)),
          (∀ p : S, 0 < (ψ p).2 i) →
          ∀ (o : S) {C R₀ : ℝ}, 0 < C → 1 < R₀ →
            (∀ p : S, R₀ ≤ dist o p → (ψ p).2 i ≤ C * dist o p * Real.log (dist o p)) →
            ∃ (Ψ : S ≃ₘ^∞⟮I_S, 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯
                  (HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n))))
              (f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ),
              ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ f ∧
              (∀ q, 0 < f q) ∧
              (∀ (p : S) (ξ₁ ξ₂ : TangentSpace I_S p),
                inner ℝ (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Ψ p ξ₁)
                  (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Ψ p ξ₂) =
                  ((ψ p).2 i)⁻¹ ^ 2 * inner ℝ ξ₁ ξ₂) ∧
              ψ = lightConeHypMap n f ∘ Ψ := by
  intro H
  obtain ⟨_, hdim, himm, hcone, hpos, hbound, hne⟩ := thm_4_6_counterexample_witness
  obtain ⟨Ψ, f, _, hf_pos, _, hfac⟩ :=
    H 2 le_rfl hdim himm hcone 0 hpos HyperbolicGeometry.HyperboloidManifold.basepoint
      one_pos one_lt_two hbound
  exact hne Ψ f hf_pos hfac

/-- **Sharp Repair 1 of Theorem 4.6 (`i = Fin.last n`)**: When the distinguished positive
spacelike coordinate is the last coordinate `w(p) = (ψ p).2 (Fin.last n)`, `ψ` factors directly
as `ψ = lightConeHypMap n f ∘ Ψ` and is a topological embedding. -/
theorem thm_4_6_of_last
    (n : ℕ)
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
    {S : Type*} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun p : S ↦ TangentSpace I_S p)]
    [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompleteSpace S]
    (hdim : Module.finrank ℝ E_S = n)
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 1))}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 1)))) ψ)
    (hcone : ∀ p : S, ψ p ∈ futureLightCone (EuclideanSpace ℝ (Fin (n + 1))))
    (hw_pos : ∀ p : S, 0 < (ψ p).2 (Fin.last n))
    (o : S) {C R₀ : ℝ} (hC : 0 < C) (hR₀ : 1 < R₀)
    (hbound : ∀ p : S, R₀ ≤ dist o p →
      (ψ p).2 (Fin.last n) ≤ C * dist o p * Real.log (dist o p)) :
    ∃ (Ψ : S ≃ₘ^∞⟮I_S, 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯
          (HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n))))
      (f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ),
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ f ∧
      (∀ q, 0 < f q) ∧
      (∀ (p : S) (ξ₁ ξ₂ : TangentSpace I_S p),
        inner ℝ (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Ψ p ξ₁)
          (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Ψ p ξ₂) =
          ((ψ p).2 (Fin.last n))⁻¹ ^ 2 * inner ℝ ξ₁ ξ₂) ∧
      ψ = lightConeHypMap n f ∘ Ψ ∧
      Topology.IsEmbedding ψ := by
  obtain ⟨Ψ, hΨ_coords, hconf⟩ := thm_4_3_aux n hdim hψ hcone hw_pos o hC hR₀ hbound
  let f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun q ↦ (ψ (Ψ.symm q)).2 (Fin.last n)
  have hf_sm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ f :=
    (EuclideanSpace.proj (Fin.last n)).contDiff.contMDiff.comp
      ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (n + 1)))).contDiff.contMDiff.comp
        (hψ.contMDiff.comp Ψ.symm.contMDiff))
  have hf_pos : ∀ q, 0 < f q := fun q ↦ hw_pos (Ψ.symm q)
  have hfac : ψ = lightConeHypMap n f ∘ Ψ := by
    funext p
    obtain ⟨htime, hspace⟩ := hΨ_coords p
    have hf_val : f (Ψ p) = (ψ p).2 (Fin.last n) := by simp [f]
    have hw0 : (ψ p).2 (Fin.last n) ≠ 0 := (hw_pos p).ne'
    apply Prod.ext
    · simp only [Function.comp_apply, lightConeHypMap_fst, hf_val, htime]
      field_simp [hw0]
    · simp only [Function.comp_apply, lightConeHypMap_snd, hf_val, hspace,
        smul_smul, mul_inv_cancel₀ hw0, one_smul]
      change _ = snocCLE n (((snocCLE n).symm (ψ p).2).1, (ψ p).2 (Fin.last n))
      rw [← snocCLE_symm_apply_snd n (ψ p).2, Prod.mk.eta,
        ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨Ψ, f, hf_sm, hf_pos, hconf, hfac, hfac ▸
    (lightConeHypMap_isEmbedding n hf_sm.continuous hf_pos).comp Ψ.toHomeomorph.isEmbedding⟩

/-- **Sharp Repair 2 of Theorem 4.6 (arbitrary `i : Fin (n + 1)`)**: Under the full hypotheses of
Theorem 4.6 for an arbitrary positive spacelike coordinate `i`, `ψ` is a topological embedding and
factors through `lightConeHypMap n f ∘ Ψ` up to the ambient Lorentz coordinate swap
`Prod.map id (swapCoordCLE n i (Fin.last n))`. -/
theorem thm_4_6_up_to_isometry
    (n : ℕ)
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
    {S : Type*} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun p : S ↦ TangentSpace I_S p)]
    [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompleteSpace S]
    (hdim : Module.finrank ℝ E_S = n)
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 1))}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 1)))) ψ)
    (hcone : ∀ p : S, ψ p ∈ futureLightCone (EuclideanSpace ℝ (Fin (n + 1))))
    (i : Fin (n + 1))
    (hw_pos : ∀ p : S, 0 < (ψ p).2 i)
    (o : S) {C R₀ : ℝ} (hC : 0 < C) (hR₀ : 1 < R₀)
    (hbound : ∀ p : S, R₀ ≤ dist o p → (ψ p).2 i ≤ C * dist o p * Real.log (dist o p)) :
    ∃ (Ψ : S ≃ₘ^∞⟮I_S, 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯
          (HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n))))
      (f : HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin n)) → ℝ),
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ f ∧
      (∀ q, 0 < f q) ∧
      (∀ (p : S) (ξ₁ ξ₂ : TangentSpace I_S p),
        inner ℝ (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Ψ p ξ₁)
          (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Ψ p ξ₂) =
          ((ψ p).2 i)⁻¹ ^ 2 * inner ℝ ξ₁ ξ₂) ∧
      Prod.map id (swapCoordCLE n i (Fin.last n)) ∘ ψ = lightConeHypMap n f ∘ Ψ ∧
      Topology.IsEmbedding ψ := by
  have hψ' := isSpacelikeIsometricImmersion_prodMap_swapCoordCLE n hψ i (Fin.last n)
  have hcone' : ∀ p : S, (Prod.map id (swapCoordCLE n i (Fin.last n)) ∘ ψ) p ∈
      futureLightCone (EuclideanSpace ℝ (Fin (n + 1))) := fun p ↦
    (prodMap_swapCoordCLE_mem_futureLightCone n i (Fin.last n) (ψ p)).mpr (hcone p)
  have hw' : ∀ p : S,
      ((Prod.map id (swapCoordCLE n i (Fin.last n)) ∘ ψ) p).2 (Fin.last n) = (ψ p).2 i :=
    fun p ↦ swapCoordCLE_apply_last n i (ψ p).2
  obtain ⟨Ψ, f, hf_sm, hf_pos, hconf, hfac, hemb'⟩ := thm_4_6_of_last n hdim hψ' hcone'
    (fun p ↦ (hw' p) ▸ hw_pos p) o hC hR₀ (fun p hp ↦ (hw' p) ▸ hbound p hp)
  have hcomp : ψ = (prodSwapCoordCLE n i (Fin.last n)).symm ∘
      (Prod.map id (swapCoordCLE n i (Fin.last n)) ∘ ψ) := by
    funext p
    rw [Function.comp_apply, Function.comp_apply, ← prodSwapCoordCLE_coe n i (Fin.last n)]
    exact ((prodSwapCoordCLE n i (Fin.last n)).symm_apply_apply (ψ p)).symm
  exact ⟨Ψ, f, hf_sm, hf_pos, fun p ξ₁ ξ₂ ↦ (hconf p ξ₁ ξ₂).trans (by rw [hw' p]), hfac,
    hcomp ▸ (prodSwapCoordCLE n i (Fin.last n)).symm.toHomeomorph.isEmbedding.comp hemb'⟩

end Theorem46Erratum

end Papers.arxiv_2508_13852

end
