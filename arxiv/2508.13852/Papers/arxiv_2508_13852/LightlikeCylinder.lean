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
public import Papers.arxiv_2508_13852.LorentzMinkowski
public import Papers.arxiv_2508_13852.SpacelikeImmersion
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import PaperLib.Geometry.Riemannian.ConformalCompleteness
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Submanifolds through the Lightlike Cylinder `Λ⁺ × ℝ` (`arXiv:2508.13852`, Section 5)

Conformal classification of complete spacelike submanifolds factoring through the lightlike
cylinder `Λ⁺ × ℝ ⊂ L^{n+2}` (`Theorem 5.1`, `Theorem 5.4`). See `LightlikeCylinderWarped`
for the warped-product realizations (`Example 5.2`) and `Remark 5.3`.

## Main declarations

- `snocLE`, `snocCLE`, `inner_snocCLE`, `inner_snocCLE_symm`: coordinate-splitting linear
  equivalences on `EuclideanSpace ℝ (Fin (n + 1))`.
- `lightlikeCylinder`, `mem_lightlikeCylinder`, `sum_sq_castSucc_eq_of_mem_lightlikeCylinder`,
  `fst_pos_of_mem_lightlikeCylinder`, `norm_snocCLE_symm_fst_of_mem_lightlikeCylinder`.
- `thm_5_1_lightlikeCylinder_conformal_sphere_prod_real`: conformal diffeomorphism onto
  `𝕊^{n-1} × ℝ` for `n ≥ 3`.
- `thm_5_4_lightlikeCylinder_conformal_hyperbolic_prod_real`: conformal diffeomorphism onto
  `ℍ^{n-1} × ℝ` for `n ≥ 2`.
-/

public section

noncomputable section

open Bundle Filter Function Manifold Module Set TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff EuclideanSpace InnerProductSpace Manifold TauCeti Topology

namespace Papers.arxiv_2508_13852

section EuclideanSnocHelpers

/-- Linear equivalence splitting `EuclideanSpace ℝ (Fin (n + 1))` as
`EuclideanSpace ℝ (Fin n) × ℝ` by appending the last coordinate. -/
def snocLE (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun p := WithLp.toLp 2 (Fin.snoc p.1 p.2)
  invFun y := (WithLp.toLp 2 (fun i : Fin n ↦ y i.castSucc), y (Fin.last n))
  map_add' p q := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
  map_smul' c p := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
  left_inv p := by ext <;> simp
  right_inv y := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp

/-- Unfolding lemma for `snocLE`. -/
lemma snocLE_def (n : ℕ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    snocLE n p = WithLp.toLp 2 (Fin.snoc p.1 p.2) := by rfl

/-- Unfolding lemma for `(snocLE n).symm`. -/
lemma snocLE_symm_def (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (snocLE n).symm y = (WithLp.toLp 2 (fun i : Fin n ↦ y i.castSucc), y (Fin.last n)) := by rfl

/-- Continuous linear equivalence splitting `EuclideanSpace ℝ (Fin (n + 1))` as
`EuclideanSpace ℝ (Fin n) × ℝ` by appending the last coordinate. -/
def snocCLE (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toLinearEquiv := snocLE n
  continuous_toFun := (snocLE n).toLinearMap.continuous_of_finiteDimensional
  continuous_invFun := (snocLE n).symm.toLinearMap.continuous_of_finiteDimensional

/-- Unfolding lemma for `snocCLE`. -/
lemma snocCLE_def (n : ℕ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    snocCLE n p = WithLp.toLp 2 (Fin.snoc p.1 p.2) := by rfl

/-- Unfolding lemma for `(snocCLE n).symm`. -/
lemma snocCLE_symm_def (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (snocCLE n).symm y = (WithLp.toLp 2 (fun i : Fin n ↦ y i.castSucc), y (Fin.last n)) := by rfl

/-- Evaluation of `snocCLE` on the initial `n` coordinates. -/
@[simp]
lemma snocCLE_apply_castSucc (n : ℕ) (p : EuclideanSpace ℝ (Fin n) × ℝ) (i : Fin n) :
    snocCLE n p i.castSucc = p.1 i := by
  simp [snocCLE, snocLE]

/-- Evaluation of `snocCLE` on the last coordinate. -/
@[simp]
lemma snocCLE_apply_last (n : ℕ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    snocCLE n p (Fin.last n) = p.2 := by
  simp [snocCLE, snocLE]

/-- Evaluation of the first component of `(snocCLE n).symm`. -/
@[simp]
lemma snocCLE_symm_apply_fst (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    ((snocCLE n).symm y).1 i = y i.castSucc := by rfl

/-- Evaluation of the second component of `(snocCLE n).symm`. -/
@[simp]
lemma snocCLE_symm_apply_snd (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ((snocCLE n).symm y).2 = y (Fin.last n) := by rfl

/-- Inner product formula under `snocCLE`. -/
lemma inner_snocCLE (n : ℕ) (p q : EuclideanSpace ℝ (Fin n) × ℝ) :
    inner ℝ (snocCLE n p) (snocCLE n q) = inner ℝ p.1 q.1 + p.2 * q.2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_castSucc, snocCLE_apply_castSucc, snocCLE_apply_last,
    RCLike.inner_apply, conj_trivial, mul_comm]

/-- Inner product formula under `(snocCLE n).symm`. -/
lemma inner_snocCLE_symm (n : ℕ) (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    inner ℝ x y =
      inner ℝ ((snocCLE n).symm x).1 ((snocCLE n).symm y).1 +
        ((snocCLE n).symm x).2 * ((snocCLE n).symm y).2 := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    inner_snocCLE n ((snocCLE n).symm x) ((snocCLE n).symm y)

end EuclideanSnocHelpers

section LightlikeCylinderDef

/-- The lightlike cylinder `Λ⁺ × ℝ ⊂ ℝ × EuclideanSpace ℝ (Fin (n + 1))` over the future light
cone `Λ⁺ ⊂ ℝ × EuclideanSpace ℝ (Fin n)`. -/
def lightlikeCylinder (n : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin (n + 1))) :=
  {p | (p.1, WithLp.toLp 2 (fun i : Fin n ↦ p.2 i.castSucc)) ∈
    futureLightCone (EuclideanSpace ℝ (Fin n))}

/-- Unfolding lemma for `lightlikeCylinder`. -/
lemma lightlikeCylinder_def (n : ℕ) :
    lightlikeCylinder n =
      {p | (p.1, WithLp.toLp 2 (fun i : Fin n ↦ p.2 i.castSucc)) ∈
        futureLightCone (EuclideanSpace ℝ (Fin n))} := by rfl

/-- Membership characterization for `lightlikeCylinder`. -/
@[simp, grind =]
lemma mem_lightlikeCylinder {n : ℕ} {p : ℝ × EuclideanSpace ℝ (Fin (n + 1))} :
    p ∈ lightlikeCylinder n ↔
      ∑ i : Fin n, (p.2 i.castSucc) ^ 2 = p.1 ^ 2 ∧ 0 < p.1 := by
  rw [lightlikeCylinder_def, Set.mem_ofPred_eq, mem_futureLightCone, TauCeti.lorentzForm_apply,
    real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  simp only [sub_eq_zero, sq]

/-- Along `lightlikeCylinder n`, the sum of squares of the first `n` spatial coordinates equals
the square of the time coordinate. -/
lemma sum_sq_castSucc_eq_of_mem_lightlikeCylinder {n : ℕ}
    {p : ℝ × EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ lightlikeCylinder n) :
    ∑ i : Fin n, (p.2 i.castSucc) ^ 2 = p.1 ^ 2 :=
  (mem_lightlikeCylinder.mp hp).1

/-- Along `lightlikeCylinder n`, the time coordinate is strictly positive. -/
lemma fst_pos_of_mem_lightlikeCylinder {n : ℕ}
    {p : ℝ × EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ lightlikeCylinder n) :
    0 < p.1 :=
  (mem_lightlikeCylinder.mp hp).2

/-- Along `lightlikeCylinder n`, the Euclidean norm of the first `n` spatial coordinates equals
the time coordinate `p.1`. -/
lemma norm_snocCLE_symm_fst_of_mem_lightlikeCylinder {n : ℕ}
    {p : ℝ × EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ lightlikeCylinder n) :
    ‖((snocCLE n).symm p.2).1‖ = p.1 := by
  have hsq : ‖((snocCLE n).symm p.2).1‖ ^ 2 = p.1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [snocCLE_symm_apply_fst] using sum_sq_castSucc_eq_of_mem_lightlikeCylinder hp
  exact (sq_eq_sq₀ (norm_nonneg _) (fst_pos_of_mem_lightlikeCylinder hp).le).mp hsq

end LightlikeCylinderDef

section Theorem51

/-- **Theorem 5.1 (`thm:01`)**: A complete connected spacelike `n`-submanifold
`ψ : S → Λ⁺ × ℝ ⊂ L^{n+2}` with `n = m + 1 ≥ 3`, whose positive time function `u = ψ₁`
satisfies the Aviles–McOwen growth bound `u(p) ≤ C r(p) log r(p)` for large distance and for
which `dw / u` is exact (`w = ψ_{n+2}`), is conformally diffeomorphic to the Riemannian cylinder
`𝕊^{n-1} × ℝ` with conformal factor `u⁻²`. -/
theorem thm_5_1_lightlikeCylinder_conformal_sphere_prod_real
    (m : ℕ) (hm : 2 ≤ m)
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
    {S : Type*} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun p : S ↦ TangentSpace I_S p)]
    [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompleteSpace S]
    (hdim : Module.finrank ℝ E_S = m + 1)
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (m + 2))}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (minkowskiMetric (EuclideanSpace ℝ (Fin (m + 2)))) ψ)
    (hcyl : ∀ p : S, ψ p ∈ lightlikeCylinder (m + 1))
    (o : S) {C R₀ : ℝ} (hC : 0 < C) (hR₀ : 1 < R₀)
    (hbound : ∀ p : S, R₀ ≤ dist o p → (ψ p).1 ≤ C * dist o p * Real.log (dist o p))
    (hex : ∃ g : S → ℝ, ContMDiff I_S 𝓘(ℝ) ∞ g ∧
      ∀ (p : S) (ξ : TangentSpace I_S p),
        mvfderiv I_S g p ξ =
          ((ψ p).1)⁻¹ * mvfderiv I_S (fun q ↦ (ψ q).2 (Fin.last (m + 1))) p ξ) :
    ∃ Φ : S ≃ₘ^∞⟮I_S, (𝓡 m).prod 𝓘(ℝ, ℝ)⟯
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ),
      ∀ (p : S) (ξ₁ ξ₂ : TangentSpace I_S p),
        inner ℝ (mfderiv I_S ((𝓡 m).prod 𝓘(ℝ, ℝ)) Φ p ξ₁)
          (mfderiv I_S ((𝓡 m).prod 𝓘(ℝ, ℝ)) Φ p ξ₂) =
          ((ψ p).1)⁻¹ ^ 2 * inner ℝ ξ₁ ξ₂ := by
  obtain ⟨g, hg, hdg⟩ := hex
  let E_n := EuclideanSpace ℝ (Fin (m + 2))
  let u : S → ℝ := fun p ↦ (ψ p).1
  let xHead : S → EuclideanSpace ℝ (Fin (m + 1)) := fun p ↦ ((snocCLE (m + 1)).symm (ψ p).2).1
  let w : S → ℝ := fun p ↦ ((snocCLE (m + 1)).symm (ψ p).2).2
  have hu_pos : ∀ p : S, 0 < u p := fun p ↦ fst_pos_of_mem_lightlikeCylinder (hcyl p)
  have hu_ne : ∀ p : S, u p ≠ 0 := fun p ↦ (hu_pos p).ne'
  have hx_norm : ∀ p : S, ‖xHead p‖ = u p := fun p ↦
    norm_snocCLE_symm_fst_of_mem_lightlikeCylinder (hcyl p)
  have hu_sm : ContMDiff I_S 𝓘(ℝ) ∞ u :=
    (ContinuousLinearMap.fst ℝ ℝ E_n).contDiff.contMDiff.comp hψ.contMDiff
  have hψ2_sm : ContMDiff I_S 𝓘(ℝ, E_n) ∞ (fun p ↦ (ψ p).2) :=
    (ContinuousLinearMap.snd ℝ ℝ E_n).contDiff.contMDiff.comp hψ.contMDiff
  have hx_sm : ContMDiff I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ xHead :=
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ).comp
      (snocCLE (m + 1)).symm.toContinuousLinearMap).contDiff.contMDiff.comp hψ2_sm
  have hw_sm : ContMDiff I_S 𝓘(ℝ) ∞ w :=
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ).comp
      (snocCLE (m + 1)).symm.toContinuousLinearMap).contDiff.contMDiff.comp hψ2_sm
  let rawSph : S → EuclideanSpace ℝ (Fin (m + 1)) := fun p ↦ (u p)⁻¹ • xHead p
  have hraw_mem : ∀ p : S, rawSph p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    fun p ↦ by
      rw [Metric.mem_sphere, dist_zero_right]
      dsimp only [rawSph]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hu_pos p), hx_norm p,
        inv_mul_cancel₀ (hu_ne p)]
  have hraw_sm : ContMDiff I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ rawSph :=
    (hu_sm.inv₀ hu_ne).smul hx_sm
  let sphMap : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    Set.codRestrict rawSph _ hraw_mem
  have hsph_sm : ContMDiff I_S (𝓡 m) ∞ sphMap := hraw_sm.codRestrict_sphere hraw_mem
  let Ψ : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ := fun p ↦ (sphMap p, g p)
  have hΨ_sm : ContMDiff I_S ((𝓡 m).prod 𝓘(ℝ, ℝ)) ∞ Ψ := hsph_sm.prodMk hg
  have hconf : ∀ (p : S) (ξ₁ ξ₂ : TangentSpace I_S p),
      inner ℝ (mfderiv I_S ((𝓡 m).prod 𝓘(ℝ, ℝ)) Ψ p ξ₁)
        (mfderiv I_S ((𝓡 m).prod 𝓘(ℝ, ℝ)) Ψ p ξ₂) =
        ((u p)⁻¹) ^ 2 * inner ℝ ξ₁ ξ₂ := by
    intro p ξ₁ ξ₂
    have hu_d : MDifferentiableAt I_S 𝓘(ℝ) u p := (hu_sm p).mdifferentiableAt (by simp)
    have hx_d : MDifferentiableAt I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) xHead p :=
      (hx_sm p).mdifferentiableAt (by simp)
    have hw_d : MDifferentiableAt I_S 𝓘(ℝ) w p := (hw_sm p).mdifferentiableAt (by simp)
    have hψ_d : MDifferentiableAt I_S 𝓘(ℝ, ℝ × E_n) ψ p := hψ.mdifferentiableAt p
    have hψ2_d : MDifferentiableAt I_S 𝓘(ℝ, E_n) (fun q ↦ (ψ q).2) p :=
      (hψ2_sm p).mdifferentiableAt (by simp)
    have hinv_d : MDifferentiableAt I_S 𝓘(ℝ) (fun q ↦ (u q)⁻¹) p :=
      ((hu_sm.inv₀ hu_ne) p).mdifferentiableAt (by simp)
    have hΨ_d : MDifferentiableAt I_S ((𝓡 m).prod 𝓘(ℝ, ℝ)) Ψ p :=
      (hΨ_sm p).mdifferentiableAt (by simp)
    have hsph_d : MDifferentiableAt I_S (𝓡 m) sphMap p :=
      (hsph_sm p).mdifferentiableAt (by simp)
    have hval_d : MDifferentiableAt (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
          EuclideanSpace ℝ (Fin (m + 1))) (sphMap p) :=
      (contMDiff_coe_sphere (m := 1) (sphMap p)).mdifferentiableAt one_ne_zero
    have h_inner_x : ∀ ξ : TangentSpace I_S p,
        inner ℝ (mvfderiv I_S xHead p ξ) (xHead p) = u p * mvfderiv I_S u p ξ := by
      intro ξ
      have heq : (fun q ↦ inner ℝ (xHead q) (xHead q)) = fun q ↦ u q ^ 2 := funext fun q ↦ by
        rw [real_inner_self_eq_norm_sq, hx_norm q]
      have hl : mvfderiv I_S (fun q ↦ inner ℝ (xHead q) (xHead q)) p ξ =
          2 * inner ℝ (mvfderiv I_S xHead p ξ) (xHead p) := by
        rw [TauCeti.mvfderiv_inner_apply hx_d hx_d ξ, real_inner_comm (xHead p)]; ring
      have hr : mvfderiv I_S (fun q ↦ u q ^ 2) p ξ = 2 * u p * mvfderiv I_S u p ξ := by
        have h := DFunLike.congr_fun (TauCeti.mvfderiv_scalar_comp hu_d
          (hasDerivAt_pow 2 (u p)).differentiableAt) ξ
        rw [smul_apply, smul_eq_mul, (hasDerivAt_pow 2 (u p)).deriv] at h
        exact h.trans (by ring)
      have := congrArg (fun f : S → ℝ ↦ mvfderiv I_S f p ξ) heq
      rw [hl, hr] at this
      linarith
    have h_dinv : ∀ ξ : TangentSpace I_S p,
        mvfderiv I_S (fun q ↦ (u q)⁻¹) p ξ = -(mvfderiv I_S u p ξ) / u p ^ 2 := fun ξ ↦ by
      have h := DFunLike.congr_fun (TauCeti.mvfderiv_scalar_comp hu_d
        (hasDerivAt_inv (hu_ne p)).differentiableAt) ξ
      rw [smul_apply, smul_eq_mul, (hasDerivAt_inv (hu_ne p)).deriv] at h
      exact h.trans (by ring)
    have h_draw : ∀ ξ : TangentSpace I_S p,
        mvfderiv I_S rawSph p ξ =
          (u p)⁻¹ • mvfderiv I_S xHead p ξ - (mvfderiv I_S u p ξ / u p ^ 2) • xHead p := by
      intro ξ
      change mvfderiv I_S ((fun q ↦ (u q)⁻¹) • xHead) p ξ = _
      rw [mvfderiv_smul hinv_d hx_d]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, h_dinv ξ]
      rw [neg_div, neg_smul, sub_eq_add_neg]
    have h_dsph : ∀ ξ : TangentSpace I_S p,
        mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
            EuclideanSpace ℝ (Fin (m + 1))) (sphMap p)
          (mfderiv I_S (𝓡 m) sphMap p ξ) = mvfderiv I_S rawSph p ξ := fun ξ ↦ by
      have hc := mfderiv_comp_apply p hval_d hsph_d ξ
      rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply, ← hc]
      rfl
    have h_dψ : ∀ ξ : TangentSpace I_S p,
        (mvfderiv I_S ψ p ξ).1 = mvfderiv I_S u p ξ ∧
        (snocCLE (m + 1)).symm (mvfderiv I_S ψ p ξ).2 =
          (mvfderiv I_S xHead p ξ, mvfderiv I_S w p ξ) := fun ξ ↦ by
      have hfst : (mvfderiv I_S ψ p ξ).1 = mvfderiv I_S u p ξ := by
        have hc := (ContinuousLinearMap.fst ℝ ℝ E_n).mvfderiv_comp_apply hψ_d ξ
        simpa [u, Function.comp_def] using hc.symm
      have hsnd : (mvfderiv I_S ψ p ξ).2 = mvfderiv I_S (fun q ↦ (ψ q).2) p ξ := by
        have hc := (ContinuousLinearMap.snd ℝ ℝ E_n).mvfderiv_comp_apply hψ_d ξ
        simpa [Function.comp_def] using hc.symm
      refine ⟨hfst, ?_⟩
      rw [hsnd]
      have hcomp := (snocCLE (m + 1)).symm.toContinuousLinearMap.mvfderiv_comp_apply hψ2_d ξ
      have hf : ((snocCLE (m + 1)).symm ∘ fun q ↦ (ψ q).2) = fun q ↦ (xHead q, w q) := by
        ext q <;> rfl
      have h_pair : mvfderiv I_S (fun q ↦ (xHead q, w q)) p ξ =
          (mvfderiv I_S xHead p ξ, mvfderiv I_S w p ξ) := by
        have hx1 := (ContinuousLinearMap.fst ℝ
          (EuclideanSpace ℝ (Fin (m + 1))) ℝ).mvfderiv_comp_apply (hx_d.prodMk_space hw_d) ξ
        have hw1 := (ContinuousLinearMap.snd ℝ
          (EuclideanSpace ℝ (Fin (m + 1))) ℝ).mvfderiv_comp_apply (hx_d.prodMk_space hw_d) ξ
        exact Prod.ext hx1.symm hw1.symm
      exact hcomp.symm.trans
        ((DFunLike.congr_fun (congrArg (mvfderiv I_S · p) hf) ξ).trans h_pair)
    have h_imm : inner ℝ ξ₁ ξ₂ =
        inner ℝ (mvfderiv I_S xHead p ξ₁) (mvfderiv I_S xHead p ξ₂) +
          mvfderiv I_S w p ξ₁ * mvfderiv I_S w p ξ₂ -
          mvfderiv I_S u p ξ₁ * mvfderiv I_S u p ξ₂ := by
      rw [← hψ.inner_mfderiv p ξ₁ ξ₂, minkowskiMetric_apply]
      change minkowskiBilinCLM E_n (mvfderiv I_S ψ p ξ₁) (mvfderiv I_S ψ p ξ₂) = _
      rw [minkowskiBilinCLM_apply, inner_snocCLE_symm (m + 1)]
      obtain ⟨h1, hs1⟩ := h_dψ ξ₁
      obtain ⟨h2, hs2⟩ := h_dψ ξ₂
      rw [hs1, hs2, h1, h2]
    rw [TauCeti.Manifold.inner_tangentSpace_prod]
    have hp1 : (tangentSpaceProdEquiv (Ψ p) (mfderiv I_S ((𝓡 m).prod 𝓘(ℝ, ℝ)) Ψ p ξ₁)).1 =
        mfderiv I_S (𝓡 m) sphMap p ξ₁ := by
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]
      exact (hΨ_d.mfderiv_fst_apply ξ₁).symm
    have hp2 : (tangentSpaceProdEquiv (Ψ p) (mfderiv I_S ((𝓡 m).prod 𝓘(ℝ, ℝ)) Ψ p ξ₂)).1 =
        mfderiv I_S (𝓡 m) sphMap p ξ₂ := by
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]
      exact (hΨ_d.mfderiv_fst_apply ξ₂).symm
    have hq1 : (tangentSpaceProdEquiv (Ψ p) (mfderiv I_S ((𝓡 m).prod 𝓘(ℝ, ℝ)) Ψ p ξ₁)).2 =
        mfderiv I_S 𝓘(ℝ, ℝ) g p ξ₁ := by
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]
      exact (hΨ_d.mfderiv_snd_apply ξ₁).symm
    have hq2 : (tangentSpaceProdEquiv (Ψ p) (mfderiv I_S ((𝓡 m).prod 𝓘(ℝ, ℝ)) Ψ p ξ₂)).2 =
        mfderiv I_S 𝓘(ℝ, ℝ) g p ξ₂ := by
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]
      exact (hΨ_d.mfderiv_snd_apply ξ₂).symm
    rw [hp1, hp2, hq1, hq2, TauCeti.inner_tangentSpace_sphere, h_dsph ξ₁, h_dsph ξ₂,
      h_draw ξ₁, h_draw ξ₂]
    have hr_inner : inner ℝ (mfderiv I_S 𝓘(ℝ, ℝ) g p ξ₁) (mfderiv I_S 𝓘(ℝ, ℝ) g p ξ₂) =
        ((u p)⁻¹) ^ 2 * (mvfderiv I_S w p ξ₁ * mvfderiv I_S w p ξ₂) := by
      change inner ℝ (mvfderiv I_S g p ξ₁) (mvfderiv I_S g p ξ₂) = _
      have hw_eq : (fun q ↦ (ψ q).2 (Fin.last (m + 1))) = w := rfl
      rw [Real.inner_apply, hdg p ξ₁, hdg p ξ₂, hw_eq]
      dsimp only [u]
      ring
    rw [hr_inner]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hx_norm p]
    rw [h_inner_x ξ₁, real_inner_comm (mvfderiv I_S xHead p ξ₂) (xHead p), h_inner_x ξ₂, h_imm]
    have hu0 : u p ≠ 0 := hu_ne p
    field_simp [hu0]
    ring
  have _ : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace hm
  have hdim_target : Module.finrank ℝ E_S = Module.finrank ℝ (EuclideanSpace ℝ (Fin m) × ℝ) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self, hdim]
  obtain ⟨Φ, hΦ⟩ := RiemannianGeometry.conformalDiffeomorph_of_pullback_eq_sq hdim_target hΨ_sm
    (hu_sm.inv₀ hu_ne) (fun p ↦ inv_pos.mpr (hu_pos p)) hconf o (inv_pos.mpr hC) hR₀
    fun p hp ↦ by
      rw [div_eq_mul_inv, ← mul_inv]
      exact inv_anti₀ (hu_pos p) ((hbound p hp).trans_eq (by ring))
  refine ⟨Φ, fun p ξ₁ ξ₂ ↦ ?_⟩
  have hderiv := congrArg (fun f : S →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ ↦
      inner ℝ (mfderiv I_S ((𝓡 m).prod 𝓘(ℝ, ℝ)) f p ξ₁)
        (mfderiv I_S ((𝓡 m).prod 𝓘(ℝ, ℝ)) f p ξ₂)) hΦ
  exact hderiv.trans (hconf p ξ₁ ξ₂)

end Theorem51

section Theorem54

/-- **Theorem 5.4**: A complete connected spacelike `(m + 1)`-submanifold
`ψ : S → Λ⁺ × ℝ ⊂ L^{m+3}` (stated in the source for `n = m + 1 ≥ 2`, i.e., `m ≥ 1`, and
valid for all `m : ℕ`), whose spatial coordinate `v = ψ_{n+1}` is strictly positive and
satisfies `v(p) ≤ C r(p) log r(p)` for large distance and for which `dw / v` is exact
(`w = ψ_{n+2}`), is conformally diffeomorphic to `ℍ^{n-1} × ℝ` with conformal factor `v⁻²`. -/
theorem thm_5_4_lightlikeCylinder_conformal_hyperbolic_prod_real
    (m : ℕ)
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
    {S : Type*} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun p : S ↦ TangentSpace I_S p)]
    [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompleteSpace S]
    (hdim : Module.finrank ℝ E_S = m + 1)
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (m + 2))}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (minkowskiMetric (EuclideanSpace ℝ (Fin (m + 2)))) ψ)
    (hcyl : ∀ p : S, ψ p ∈ lightlikeCylinder (m + 1))
    (hv_pos : ∀ p : S, 0 < (ψ p).2 (Fin.last m).castSucc)
    (o : S) {C R₀ : ℝ} (hC : 0 < C) (hR₀ : 1 < R₀)
    (hbound : ∀ p : S, R₀ ≤ dist o p →
      (ψ p).2 (Fin.last m).castSucc ≤ C * dist o p * Real.log (dist o p))
    (hex : ∃ g : S → ℝ, ContMDiff I_S 𝓘(ℝ) ∞ g ∧
      ∀ (p : S) (ξ : TangentSpace I_S p),
        mvfderiv I_S g p ξ =
          ((ψ p).2 (Fin.last m).castSucc)⁻¹ *
            mvfderiv I_S (fun q ↦ (ψ q).2 (Fin.last (m + 1))) p ξ) :
    ∃ Φ : S ≃ₘ^∞⟮I_S, 𝓘(ℝ, EuclideanSpace ℝ (Fin m)).prod 𝓘(ℝ, ℝ)⟯
        (HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin m)) × ℝ),
      ∀ (p : S) (ξ₁ ξ₂ : TangentSpace I_S p),
        inner ℝ (mfderiv I_S (𝓘(ℝ, EuclideanSpace ℝ (Fin m)).prod 𝓘(ℝ, ℝ)) Φ p ξ₁)
          (mfderiv I_S (𝓘(ℝ, EuclideanSpace ℝ (Fin m)).prod 𝓘(ℝ, ℝ)) Φ p ξ₂) =
          ((ψ p).2 (Fin.last m).castSucc)⁻¹ ^ 2 * inner ℝ ξ₁ ξ₂ := by
  obtain ⟨g, hg, hdg⟩ := hex
  let u : S → ℝ := fun p ↦ (ψ p).1
  let xHead : S → EuclideanSpace ℝ (Fin (m + 1)) := fun p ↦ ((snocCLE (m + 1)).symm (ψ p).2).1
  let w : S → ℝ := fun p ↦ ((snocCLE (m + 1)).symm (ψ p).2).2
  let xHyp : S → EuclideanSpace ℝ (Fin m) := fun p ↦ ((snocCLE m).symm (xHead p)).1
  let v : S → ℝ := fun p ↦ ((snocCLE m).symm (xHead p)).2
  have hv_eq : ∀ p : S, v p = (ψ p).2 (Fin.last m).castSucc := fun p ↦ by
    simp [v, xHead]
  have hu_pos : ∀ p : S, 0 < u p := fun p ↦ fst_pos_of_mem_lightlikeCylinder (hcyl p)
  have hv_pos' : ∀ p : S, 0 < v p := fun p ↦ (hv_eq p) ▸ hv_pos p
  have hv_ne : ∀ p : S, v p ≠ 0 := fun p ↦ (hv_pos' p).ne'
  have hB_norm : ∀ p : S, TauCeti.lorentzForm (u p, xHyp p) (u p, xHyp p) = -(v p ^ 2) :=
    fun p ↦ by
      have hx := norm_snocCLE_symm_fst_of_mem_lightlikeCylinder (hcyl p)
      have hsq : u p ^ 2 = ‖xHyp p‖ ^ 2 + v p ^ 2 := by
        calc u p ^ 2 = ‖xHead p‖ ^ 2 := (congrArg (· ^ 2) hx).symm
          _ = inner ℝ (xHead p) (xHead p) := (real_inner_self_eq_norm_sq _).symm
          _ = inner ℝ (xHyp p) (xHyp p) + v p * v p := inner_snocCLE_symm m (xHead p) (xHead p)
          _ = ‖xHyp p‖ ^ 2 + v p ^ 2 := by rw [real_inner_self_eq_norm_sq, ← sq (v p)]
      rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]
      dsimp only
      rw [← sq (u p), hsq]
      ring
  have hu_sm : ContMDiff I_S 𝓘(ℝ) ∞ u :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (m + 2)))).contDiff.contMDiff.comp
      hψ.contMDiff
  have hψ2_sm : ContMDiff I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 2))) ∞ (fun p ↦ (ψ p).2) :=
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (m + 2)))).contDiff.contMDiff.comp
      hψ.contMDiff
  have hxHead_sm : ContMDiff I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ xHead :=
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ).comp
      (snocCLE (m + 1)).symm.toContinuousLinearMap).contDiff.contMDiff.comp hψ2_sm
  have hw_sm : ContMDiff I_S 𝓘(ℝ) ∞ w :=
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ).comp
      (snocCLE (m + 1)).symm.toContinuousLinearMap).contDiff.contMDiff.comp hψ2_sm
  have hxHyp_sm : ContMDiff I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ xHyp :=
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
      (snocCLE m).symm.toContinuousLinearMap).contDiff.contMDiff.comp hxHead_sm
  have hv_sm : ContMDiff I_S 𝓘(ℝ) ∞ v :=
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
      (snocCLE m).symm.toContinuousLinearMap).contDiff.contMDiff.comp hxHead_sm
  let hypMap : S → HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin m)) :=
    fun p ↦ HyperbolicGeometry.HyperboloidManifold.paramEquiv ((v p)⁻¹ • xHyp p)
  have hval_hyp : ∀ p : S,
      HyperbolicGeometry.HyperboloidManifold.val (hypMap p) = (v p)⁻¹ • (u p, xHyp p) :=
    fun p ↦ by
      rw [HyperbolicGeometry.HyperboloidManifold.val_paramEquiv]
      have hB := hB_norm p
      rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hB
      have h1_eq : 1 + ‖(v p)⁻¹ • xHyp p‖ ^ 2 = (u p / v p) ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hv_pos' p), mul_pow]
        have : ‖xHyp p‖ ^ 2 = u p ^ 2 - v p ^ 2 := by linarith
        rw [this]
        have hv0 : v p ≠ 0 := hv_ne p
        field_simp [hv0]
        ring
      have hsqrt : Real.sqrt (1 + ‖(v p)⁻¹ • xHyp p‖ ^ 2) = u p / v p := by
        rw [h1_eq, Real.sqrt_sq (div_pos (hu_pos p) (hv_pos' p)).le]
      ext <;> simp [hsqrt, div_eq_inv_mul]
  have hhyp_sm : ContMDiff I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ hypMap := by
    refine HyperbolicGeometry.HyperboloidManifold.contMDiff_of_contMDiff_val ?_
    have hval_eq : (HyperbolicGeometry.HyperboloidManifold.val ∘ hypMap) =
        fun p ↦ (v p)⁻¹ • (u p, xHyp p) := funext hval_hyp
    rw [hval_eq]
    exact (hv_sm.inv₀ hv_ne).smul (hu_sm.prodMk_space hxHyp_sm)
  let Ψ : S → HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin m)) × ℝ :=
    fun p ↦ (hypMap p, g p)
  have hΨ_sm : ContMDiff I_S (𝓘(ℝ, EuclideanSpace ℝ (Fin m)).prod 𝓘(ℝ, ℝ)) ∞ Ψ :=
    hhyp_sm.prodMk hg
  have hconf : ∀ (p : S) (ξ₁ ξ₂ : TangentSpace I_S p),
      inner ℝ (mfderiv I_S (𝓘(ℝ, EuclideanSpace ℝ (Fin m)).prod 𝓘(ℝ, ℝ)) Ψ p ξ₁)
        (mfderiv I_S (𝓘(ℝ, EuclideanSpace ℝ (Fin m)).prod 𝓘(ℝ, ℝ)) Ψ p ξ₂) =
        ((v p)⁻¹) ^ 2 * inner ℝ ξ₁ ξ₂ := by
    intro p ξ₁ ξ₂
    let B : S → ℝ × EuclideanSpace ℝ (Fin m) := fun q ↦ (u q, xHyp q)
    have hB_sm : ContMDiff I_S 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞ B :=
      hu_sm.prodMk_space hxHyp_sm
    have hB_d : MDifferentiableAt I_S 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) B p :=
      (hB_sm p).mdifferentiableAt (by simp)
    have hu_d : MDifferentiableAt I_S 𝓘(ℝ) u p := (hu_sm p).mdifferentiableAt (by simp)
    have hxHead_d : MDifferentiableAt I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) xHead p :=
      (hxHead_sm p).mdifferentiableAt (by simp)
    have hxHyp_d : MDifferentiableAt I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) xHyp p :=
      (hxHyp_sm p).mdifferentiableAt (by simp)
    have hv_d : MDifferentiableAt I_S 𝓘(ℝ) v p := (hv_sm p).mdifferentiableAt (by simp)
    have hw_d : MDifferentiableAt I_S 𝓘(ℝ) w p := (hw_sm p).mdifferentiableAt (by simp)
    have hψ_d : MDifferentiableAt I_S 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (m + 2))) ψ p :=
      hψ.mdifferentiableAt p
    have hψ2_d : MDifferentiableAt I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 2)))
        (fun q ↦ (ψ q).2) p := (hψ2_sm p).mdifferentiableAt (by simp)
    have hinv_d : MDifferentiableAt I_S 𝓘(ℝ) (fun q ↦ (v q)⁻¹) p :=
      ((hv_sm.inv₀ hv_ne) p).mdifferentiableAt (by simp)
    have hΨ_d : MDifferentiableAt I_S (𝓘(ℝ, EuclideanSpace ℝ (Fin m)).prod 𝓘(ℝ, ℝ)) Ψ p :=
      (hΨ_sm p).mdifferentiableAt (by simp)
    have hhyp_d : MDifferentiableAt I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) hypMap p :=
      (hhyp_sm p).mdifferentiableAt (by simp)
    have hval_d : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
        𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m))
        HyperbolicGeometry.HyperboloidManifold.val (hypMap p) :=
      (HyperbolicGeometry.HyperboloidManifold.contMDiff_val (n := 1) (hypMap p)).mdifferentiableAt
        one_ne_zero
    have h_lorentz_dB : ∀ ξ : TangentSpace I_S p,
        TauCeti.lorentzForm (mvfderiv I_S B p ξ) (B p) = -(v p * mvfderiv I_S v p ξ) := by
      intro ξ
      have heq : (fun q ↦ TauCeti.lorentzForm (B q) (B q)) = fun q ↦ -(v q ^ 2) :=
        funext hB_norm
      have hl_eq : (fun q ↦ TauCeti.lorentzForm (B q) (B q)) =
          fun q ↦ inner ℝ (xHyp q) (xHyp q) - u q * u q := funext fun q ↦ by
        rw [TauCeti.lorentzForm_apply]
      have hl : mvfderiv I_S (fun q ↦ TauCeti.lorentzForm (B q) (B q)) p ξ =
          2 * TauCeti.lorentzForm (mvfderiv I_S B p ξ) (B p) := by
        rw [hl_eq]
        have hdiff_sub := TauCeti.mvfderiv_inner_apply (𝕜 := ℝ) hxHyp_d hxHyp_d ξ
        have h_iu : mvfderiv I_S (fun q ↦ u q * u q) p ξ = 2 * u p * mvfderiv I_S u p ξ := by
          have h := DFunLike.congr_fun (mvfderiv_mul hu_d hu_d) ξ
          change mvfderiv I_S (fun q ↦ u q * u q) p ξ = _ at h
          rw [add_apply, smul_apply, smul_eq_mul] at h
          linarith
        have hB1 : (mvfderiv I_S B p ξ).1 = mvfderiv I_S u p ξ :=
          ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m))).mvfderiv_comp_apply
            hB_d ξ).symm
        have hB2 : (mvfderiv I_S B p ξ).2 = mvfderiv I_S xHyp p ξ :=
          ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m))).mvfderiv_comp_apply
            hB_d ξ).symm
        have h_sub : mvfderiv I_S (fun q ↦ inner ℝ (xHyp q) (xHyp q) - u q * u q) p ξ =
            mvfderiv I_S (fun q ↦ inner ℝ (xHyp q) (xHyp q)) p ξ -
              mvfderiv I_S (fun q ↦ u q * u q) p ξ := by
          have h1 : MDifferentiableAt I_S 𝓘(ℝ) (fun q ↦ inner ℝ (xHyp q) (xHyp q)) p := by
            change MDifferentiableAt I_S 𝓘(ℝ)
              ((fun v : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
                inner ℝ v.1 v.2) ∘ fun q ↦ (xHyp q, xHyp q)) p
            exact ((differentiable_inner (𝕜 := ℝ)
              (E := EuclideanSpace ℝ (Fin m)) (xHyp p, xHyp p)).mdifferentiableAt).comp p
              (hxHyp_d.prodMk_space hxHyp_d)
          have h2 : MDifferentiableAt I_S 𝓘(ℝ) (fun q ↦ u q * u q) p := hu_d.mul hu_d
          exact DFunLike.congr_fun (mvfderiv_sub h1 h2) ξ
        rw [h_sub, hdiff_sub, h_iu, TauCeti.lorentzForm_apply, hB1, hB2,
          real_inner_comm (mvfderiv I_S xHyp p ξ) (xHyp p)]
        ring
      have hr : mvfderiv I_S (fun q ↦ -(v q ^ 2)) p ξ = -(2 * v p * mvfderiv I_S v p ξ) := by
        have h := DFunLike.congr_fun (TauCeti.mvfderiv_scalar_comp hv_d
          (hasDerivAt_pow 2 (v p)).neg.differentiableAt) ξ
        rw [smul_apply, smul_eq_mul, (hasDerivAt_pow 2 (v p)).neg.deriv] at h
        exact h.trans (by ring)
      have htot := congrArg (fun f : S → ℝ ↦ mvfderiv I_S f p ξ) heq
      rw [hl, hr] at htot
      linarith
    have h_dinv : ∀ ξ : TangentSpace I_S p,
        mvfderiv I_S (fun q ↦ (v q)⁻¹) p ξ = -(mvfderiv I_S v p ξ) / v p ^ 2 := fun ξ ↦ by
      have h := DFunLike.congr_fun (TauCeti.mvfderiv_scalar_comp hv_d
        (hasDerivAt_inv (hv_ne p)).differentiableAt) ξ
      rw [smul_apply, smul_eq_mul, (hasDerivAt_inv (hv_ne p)).deriv] at h
      exact h.trans (by ring)
    have h_dval : ∀ ξ : TangentSpace I_S p,
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) HyperbolicGeometry.HyperboloidManifold.val
          (hypMap p) (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) hypMap p ξ) =
          (v p)⁻¹ • mvfderiv I_S B p ξ - (mvfderiv I_S v p ξ / v p ^ 2) • B p := fun ξ ↦ by
      have hc := mfderiv_comp_apply p hval_d hhyp_d ξ
      have hval_eq : (HyperbolicGeometry.HyperboloidManifold.val ∘ hypMap) =
          (fun q ↦ (v q)⁻¹) • B := funext hval_hyp
      have hd : mvfderiv I_S ((fun q ↦ (v q)⁻¹) • B) p ξ =
          (v p)⁻¹ • mvfderiv I_S B p ξ - (mvfderiv I_S v p ξ / v p ^ 2) • B p := by
        rw [mvfderiv_smul hinv_d hB_d]
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, h_dinv ξ]
        rw [neg_div, neg_smul, sub_eq_add_neg]
      have hmvf : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
          HyperbolicGeometry.HyperboloidManifold.val (hypMap p)
          (mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) hypMap p ξ) =
          mvfderiv I_S (HyperbolicGeometry.HyperboloidManifold.val ∘ hypMap) p ξ := by
        rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply, ← hc]
      exact hmvf.trans ((DFunLike.congr_fun (congrArg (mvfderiv I_S · p) hval_eq) ξ).trans hd)
    have h_dψ : ∀ ξ : TangentSpace I_S p,
        (mvfderiv I_S B p ξ).1 = (mvfderiv I_S ψ p ξ).1 ∧
        (snocCLE (m + 1)).symm (mvfderiv I_S ψ p ξ).2 =
          (snocCLE m ((mvfderiv I_S B p ξ).2, mvfderiv I_S v p ξ), mvfderiv I_S w p ξ) :=
      fun ξ ↦ by
        have hu1 : mvfderiv I_S u p ξ = (mvfderiv I_S ψ p ξ).1 := by
          have hc :=
            (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (m + 2)))).mvfderiv_comp_apply
              hψ_d ξ
          simpa [u, Function.comp_def] using hc
        have hB1 : (mvfderiv I_S B p ξ).1 = mvfderiv I_S u p ξ :=
          ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m))).mvfderiv_comp_apply
            hB_d ξ).symm
        have hB2 : (mvfderiv I_S B p ξ).2 = mvfderiv I_S xHyp p ξ :=
          ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m))).mvfderiv_comp_apply
            hB_d ξ).symm
        have hsnd : (mvfderiv I_S ψ p ξ).2 = mvfderiv I_S (fun q ↦ (ψ q).2) p ξ := by
          have hc :=
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (m + 2)))).mvfderiv_comp_apply
              hψ_d ξ
          simpa [Function.comp_def] using hc.symm
        refine ⟨hB1.trans hu1, ?_⟩
        rw [hsnd, hB2]
        have hcomp1 := (snocCLE (m + 1)).symm.toContinuousLinearMap.mvfderiv_comp_apply hψ2_d ξ
        have hf1 : ((snocCLE (m + 1)).symm ∘ fun q ↦ (ψ q).2) = fun q ↦ (xHead q, w q) := by
          ext q <;> rfl
        have h_pair1 : mvfderiv I_S (fun q ↦ (xHead q, w q)) p ξ =
            (mvfderiv I_S xHead p ξ, mvfderiv I_S w p ξ) := by
          have hx1 :=
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ).mvfderiv_comp_apply
              (hxHead_d.prodMk_space hw_d) ξ
          have hw1 :=
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ).mvfderiv_comp_apply
              (hxHead_d.prodMk_space hw_d) ξ
          exact Prod.ext hx1.symm hw1.symm
        have hxHead_eq : mvfderiv I_S xHead p ξ =
            snocCLE m (mvfderiv I_S xHyp p ξ, mvfderiv I_S v p ξ) := by
          have hcomp2 := (snocCLE m).symm.toContinuousLinearMap.mvfderiv_comp_apply hxHead_d ξ
          have hf2 : ((snocCLE m).symm ∘ xHead) = fun q ↦ (xHyp q, v q) := by
            ext q <;> rfl
          have h_pair2 : mvfderiv I_S (fun q ↦ (xHyp q, v q)) p ξ =
              (mvfderiv I_S xHyp p ξ, mvfderiv I_S v p ξ) := by
            have hx2 :=
              (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ).mvfderiv_comp_apply
                (hxHyp_d.prodMk_space hv_d) ξ
            have hv2 :=
              (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).mvfderiv_comp_apply
                (hxHyp_d.prodMk_space hv_d) ξ
            exact Prod.ext hx2.symm hv2.symm
          have hsym : (snocCLE m).symm (mvfderiv I_S xHead p ξ) =
              (mvfderiv I_S xHyp p ξ, mvfderiv I_S v p ξ) :=
            hcomp2.symm.trans
              ((DFunLike.congr_fun (congrArg (mvfderiv I_S · p) hf2) ξ).trans h_pair2)
          exact ((snocCLE m).apply_symm_apply _).symm.trans (congrArg (snocCLE m) hsym)
        exact hcomp1.symm.trans
          ((DFunLike.congr_fun (congrArg (mvfderiv I_S · p) hf1) ξ).trans
            (h_pair1.trans (by rw [hxHead_eq])))
    have h_imm : inner ℝ ξ₁ ξ₂ =
        TauCeti.lorentzForm (mvfderiv I_S B p ξ₁) (mvfderiv I_S B p ξ₂) +
          mvfderiv I_S v p ξ₁ * mvfderiv I_S v p ξ₂ +
          mvfderiv I_S w p ξ₁ * mvfderiv I_S w p ξ₂ := by
      rw [← hψ.inner_mfderiv p ξ₁ ξ₂, minkowskiMetric_apply]
      change minkowskiBilinCLM (EuclideanSpace ℝ (Fin (m + 2)))
        (mvfderiv I_S ψ p ξ₁) (mvfderiv I_S ψ p ξ₂) = _
      rw [minkowskiBilinCLM_apply, inner_snocCLE_symm (m + 1)]
      obtain ⟨h1, hs1⟩ := h_dψ ξ₁
      obtain ⟨h2, hs2⟩ := h_dψ ξ₂
      rw [hs1, hs2, ← h1, ← h2]
      dsimp only
      rw [inner_snocCLE m, TauCeti.lorentzForm_apply]
      ring
    rw [TauCeti.Manifold.inner_tangentSpace_prod]
    have hp1 : (tangentSpaceProdEquiv (Ψ p)
        (mfderiv I_S (𝓘(ℝ, EuclideanSpace ℝ (Fin m)).prod 𝓘(ℝ, ℝ)) Ψ p ξ₁)).1 =
        mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) hypMap p ξ₁ := by
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]
      exact (hΨ_d.mfderiv_fst_apply ξ₁).symm
    have hp2 : (tangentSpaceProdEquiv (Ψ p)
        (mfderiv I_S (𝓘(ℝ, EuclideanSpace ℝ (Fin m)).prod 𝓘(ℝ, ℝ)) Ψ p ξ₂)).1 =
        mfderiv I_S 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) hypMap p ξ₂ := by
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]
      exact (hΨ_d.mfderiv_fst_apply ξ₂).symm
    have hq1 : (tangentSpaceProdEquiv (Ψ p)
        (mfderiv I_S (𝓘(ℝ, EuclideanSpace ℝ (Fin m)).prod 𝓘(ℝ, ℝ)) Ψ p ξ₁)).2 =
        mfderiv I_S 𝓘(ℝ, ℝ) g p ξ₁ := by
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]
      exact (hΨ_d.mfderiv_snd_apply ξ₁).symm
    have hq2 : (tangentSpaceProdEquiv (Ψ p)
        (mfderiv I_S (𝓘(ℝ, EuclideanSpace ℝ (Fin m)).prod 𝓘(ℝ, ℝ)) Ψ p ξ₂)).2 =
        mfderiv I_S 𝓘(ℝ, ℝ) g p ξ₂ := by
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]
      exact (hΨ_d.mfderiv_snd_apply ξ₂).symm
    rw [hp1, hp2, hq1, hq2,
      HyperbolicGeometry.HyperboloidManifold.inner_tangentSpace_eq_lorentzForm,
      h_dval ξ₁, h_dval ξ₂]
    have hr_inner : inner ℝ (mfderiv I_S 𝓘(ℝ, ℝ) g p ξ₁) (mfderiv I_S 𝓘(ℝ, ℝ) g p ξ₂) =
        ((v p)⁻¹) ^ 2 * (mvfderiv I_S w p ξ₁ * mvfderiv I_S w p ξ₂) := by
      change inner ℝ (mvfderiv I_S g p ξ₁) (mvfderiv I_S g p ξ₂) = _
      have hw_eq : (fun q ↦ (ψ q).2 (Fin.last (m + 1))) = w := rfl
      rw [Real.inner_apply, hdg p ξ₁, hdg p ξ₂, hw_eq, ← hv_eq p]
      ring
    rw [hr_inner]
    have hB_lorentz : TauCeti.lorentzForm (B p) (B p) = -(v p ^ 2) := hB_norm p
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, hB_lorentz,
      h_lorentz_dB ξ₁]
    rw [TauCeti.lorentzForm_comm (B p) (mvfderiv I_S B p ξ₂), h_lorentz_dB ξ₂, h_imm]
    have hv0 : v p ≠ 0 := hv_ne p
    field_simp [hv0]
    ring
  have hdim_target : Module.finrank ℝ E_S = Module.finrank ℝ (EuclideanSpace ℝ (Fin m) × ℝ) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self, hdim]
  obtain ⟨Φ, hΦ⟩ := RiemannianGeometry.conformalDiffeomorph_of_pullback_eq_sq hdim_target hΨ_sm
    (hv_sm.inv₀ hv_ne) (fun p ↦ inv_pos.mpr (hv_pos' p)) hconf o (inv_pos.mpr hC) hR₀
    fun p hp ↦ by
      rw [div_eq_mul_inv, ← mul_inv]
      have hb : v p ≤ C * dist o p * Real.log (dist o p) := by
        simpa only [hv_eq p] using hbound p hp
      exact inv_anti₀ (hv_pos' p) (hb.trans_eq (by ring))
  refine ⟨Φ, fun p ξ₁ ξ₂ ↦ ?_⟩
  have hderiv := congrArg (fun f : S → HyperbolicGeometry.HyperboloidManifold
      (EuclideanSpace ℝ (Fin m)) × ℝ ↦
      inner ℝ (mfderiv I_S (𝓘(ℝ, EuclideanSpace ℝ (Fin m)).prod 𝓘(ℝ, ℝ)) f p ξ₁)
        (mfderiv I_S (𝓘(ℝ, EuclideanSpace ℝ (Fin m)).prod 𝓘(ℝ, ℝ)) f p ξ₂)) hΦ
  exact hderiv.trans (by simpa only [hv_eq p] using hconf p ξ₁ ξ₂)

end Theorem54

end Papers.arxiv_2508_13852

end
