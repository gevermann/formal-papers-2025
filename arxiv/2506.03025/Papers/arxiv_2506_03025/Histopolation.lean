module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovico Bruni Bruno, Francesco Dell'Accio,
   Wolfgang Erb, Federico Nudo, "Bivariate polynomial histopolation techniques on Padua, Fekete
   and Leja triangles", arXiv:2506.03025, https://arxiv.org/abs/2506.03025v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03025.PaduaNodes
public import Papers.arxiv_2506_03025.Triangulation
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.TietzeExtension

/-!
# General Bivariate Polynomial Histopolation Operators and Lebesgue Constants

Formalization of triangle cell-average histopolation on compact planar domains `Ω ⊂ ℝ²` from
Sections 2 and 4 of Ludovico Bruni Bruno, Francesco Dell'Accio, Wolfgang Erb, and Federico Nudo,
*Bivariate polynomial histopolation techniques on Padua, Fekete and Leja triangles*
(`arXiv:2506.03025v1`).

## Main declarations

* `histopolationFunctional`, `IsHistopolationUnisolvent`: triangle cell-average functional and
  histopolation unisolvence on `ℙ_m(ℝ²)`.
* `generalizedVandermonde`, `isHistopolationUnisolvent_iff_isUnit_generalizedVandermonde`,
  `histopolationLagrangeBasis`, `histopolationLagrangeBasis_eq_sum_inv_generalizedVandermonde`:
  generalized Vandermonde invertibility and inverse-Vandermonde Lagrange basis formula.
* `histopolationPolyOp`, `histopolationCLM`, `histopolationLebesgueFunction`,
  `histopolationLebesgueConst`, `histopolationLebesgueSupTri`, `one_le_histopolationLebesgueConst`:
  polynomial and continuous linear histopolation operators and Lebesgue constants.
* `histopolationLebesgueConst_eq_short_vandermonde`,
  `histopolationLebesgueSupTri_eq_const_of_triangulation`, `norm_histopolationCLM_eq_lebesgueConst`:
  compact Vandermonde Lebesgue formula, supremum equivalence, and operator-norm equality.

## Source correspondence

* `paper.tex` (`arXiv:2506.03025v1`):
  * Eq. `\eqref{eq:LebConst}`: `histopolationLebesgueSupTri_eq_const_of_triangulation`.
  * Proposition `\ref{prop:intnorm}`: `norm_histopolationCLM_eq_lebesgueConst`.
  * Eq. `\eqref{eq:VandermondeMatrix}`, `\eqref{eq:shortLeb}`:
    `isHistopolationUnisolvent_iff_isUnit_generalizedVandermonde`,
    `histopolationLebesgueConst_eq_short_vandermonde`.
-/

public section

namespace Papers.arxiv_2506_03025

open MeasureTheory Set
open scoped BigOperators

/-- Applying a unisolvent functional `σ i` to a linear combination of `huni.nodalBasis` recovers
its `i`-th coefficient. -/
theorem apply_sum_nodalBasis {ι : Type*} [Fintype ι]
    {P : Submodule ℝ (MvPolynomial (Fin 2) ℝ)} {σ : ι → (MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)}
    (huni : P.IsUnisolvent σ) (c : ι → ℝ) (i : ι) :
    σ i (∑ j : ι, c j • huni.nodalBasis j : P) = c i := by
  classical
  rw [Submodule.coe_sum, map_sum]
  calc
    ∑ j : ι, σ i (c j • huni.nodalBasis j : P)
        = ∑ j : ι, c j * if j = i then 1 else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Submodule.coe_smul, map_smul, smul_eq_mul]; congr 1
          by_cases hj : j = i
          · subst hj; rw [ite_eq_left_iff.mpr fun h' ↦ (h' rfl).elim]
            exact huni.apply_nodalBasis_self j
          · rw [ite_eq_right_iff.mpr fun h' ↦ (hj h').elim]
            exact huni.apply_nodalBasis_of_ne hj
    _ = c i := by simp

/-- Reindexing a degree-of-freedom family by an equivalence preserves unisolvence. -/
theorem isUnisolvent_comp_equiv_iff {R M ι κ : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (P : Submodule R M) (σ : ι → (M →ₗ[R] R)) (e : κ ≃ ι) :
    P.IsUnisolvent (σ ∘ e) ↔ P.IsUnisolvent σ := by
  let Φ : (ι → R) ≃ₗ[R] (κ → R) := LinearEquiv.funCongrLeft R R e
  have hcomp : P.nodalEvalMap (σ ∘ e) = Φ.toLinearMap.comp (P.nodalEvalMap σ) := by
    ext p k; rfl
  rw [Submodule.isUnisolvent_iff, Submodule.isUnisolvent_iff, hcomp]
  exact Function.Bijective.of_comp_iff' Φ.bijective (P.nodalEvalMap σ)

/-- Triangle cell-average functional `p ↦ (1 / |t|) ∫_t p` on `MvPolynomial (Fin 2) ℝ`. -/
@[expose] noncomputable def histopolationFunctional (t : Tri2) :
    MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ where
  toFun p := triangleAvg t (evalVec2 p)
  map_add' p q := by
    have hadd : evalVec2 (p + q) = fun x ↦ evalVec2 p x + evalVec2 q x :=
      funext (evalVec2_add p q)
    rw [hadd]
    exact triangleAvg_add t
      ((continuous_evalVec2 p).continuousOn.integrableOn_compact
        (FiniteElement.isCompact_closedInterior t))
      ((continuous_evalVec2 q).continuousOn.integrableOn_compact
        (FiniteElement.isCompact_closedInterior t))
  map_smul' c p := by
    have hsmul : evalVec2 (c • p) = fun x ↦ c * evalVec2 p x := funext (evalVec2_smul c p)
    rw [hsmul, triangleAvg_smul, RingHom.id_apply, smul_eq_mul]

@[simp, grind =]
theorem histopolationFunctional_apply (t : Tri2) (p : MvPolynomial (Fin 2) ℝ) :
    histopolationFunctional t p = triangleAvg t (evalVec2 p) :=
  rfl

/-- Histopolation unisolvence predicate: the cell averages on `t : Fin (paduaDim m) → Tri2` form
a unisolvent degree-of-freedom family on `ℙ_m(ℝ²)`. -/
@[expose] def IsHistopolationUnisolvent (m : ℕ) (t : Fin (paduaDim m) → Tri2) : Prop :=
  (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m).IsUnisolvent
    fun i ↦ histopolationFunctional (t i)

theorem isHistopolationUnisolvent_def (m : ℕ) (t : Fin (paduaDim m) → Tri2) :
    IsHistopolationUnisolvent m t =
      (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m).IsUnisolvent
        (fun i ↦ histopolationFunctional (t i)) :=
  rfl

@[grind =]
theorem isHistopolationUnisolvent_iff {m : ℕ} {t : Fin (paduaDim m) → Tri2} :
    IsHistopolationUnisolvent m t ↔
      (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m).IsUnisolvent
        fun i ↦ histopolationFunctional (t i) :=
  Iff.rfl

theorem isHistopolationUnisolvent_iff_forall_eq_zero {m : ℕ} {t : Fin (paduaDim m) → Tri2} :
    IsHistopolationUnisolvent m t ↔
      ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ m,
        (∀ i : Fin (paduaDim m), triangleAvg (t i) (evalVec2 p) = 0) → p = 0 := by
  have hdim : Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m) =
      Fintype.card (Fin (paduaDim m)) := by
    rw [finrank_restrictTotalDegree_eq_paduaDim, Fintype.card_fin]
  rw [isHistopolationUnisolvent_def, Submodule.isUnisolvent_iff_forall_eq_zero _ hdim]
  simp_rw [histopolationFunctional_apply]

/-- The generalized Vandermonde matrix `V_{i,j} = μ_i(p_j)` for a polynomial family `p` and
triangles `t`. -/
@[expose] noncomputable def generalizedVandermonde {M : ℕ} (p : Fin M → MvPolynomial (Fin 2) ℝ)
    (t : Fin M → Tri2) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ triangleAvg (t i) (evalVec2 (p j))

theorem generalizedVandermonde_def {M : ℕ} (p : Fin M → MvPolynomial (Fin 2) ℝ)
    (t : Fin M → Tri2) :
    generalizedVandermonde p t = Matrix.of fun i j ↦ triangleAvg (t i) (evalVec2 (p j)) :=
  rfl

@[simp, grind =]
theorem generalizedVandermonde_apply {M : ℕ} (p : Fin M → MvPolynomial (Fin 2) ℝ)
    (t : Fin M → Tri2) (i j : Fin M) :
    generalizedVandermonde p t i j = triangleAvg (t i) (evalVec2 (p j)) :=
  rfl

/-- Histopolation unisolvence is equivalent to invertibility (`IsUnit det`) of the generalized
Vandermonde matrix relative to any basis `B` of `ℙ_m(ℝ²)`. -/
theorem isHistopolationUnisolvent_iff_isUnit_generalizedVandermonde {m : ℕ}
    (B : Module.Basis (Fin (paduaDim m)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m))
    (t : Fin (paduaDim m) → Tri2) :
    IsHistopolationUnisolvent m t ↔
      IsUnit (generalizedVandermonde (fun j ↦ (B j).1) t).det := by
  let V := generalizedVandermonde (fun j ↦ (B j).1) t
  let T := (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m).nodalEvalMap
    fun i ↦ histopolationFunctional (t i)
  have hcomp : T.comp B.equivFun.symm.toLinearMap = Matrix.toLin' V := by
    refine LinearMap.ext fun c ↦ funext fun i ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, B.equivFun_symm_apply,
      map_sum, map_smul, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, V,
      generalizedVandermonde_apply]
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, T, Submodule.nodalEvalMap_apply,
      histopolationFunctional_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hbij : Function.Bijective T ↔ Function.Bijective (Matrix.toLin' V) := by
    rw [← hcomp]
    exact (Function.Bijective.of_comp_iff _ B.equivFun.symm.bijective).symm
  rw [isHistopolationUnisolvent_iff, Submodule.isUnisolvent_iff, hbij]
  constructor
  · intro hV
    let e := LinearEquiv.ofBijective (Matrix.toLin' V) hV
    let W := LinearMap.toMatrix' e.symm.toLinearMap
    have hW : W.mulVecLin = e.symm.toLinearMap := Matrix.toLin'_toMatrix' _
    have hWV : W * V = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_apply', Matrix.mulVecLin_mul, hW, ← Matrix.toLin'_apply',
        Matrix.toLin'_apply' 1, Matrix.mulVecLin_one]
      refine LinearMap.ext fun c ↦ ?_
      simpa [e] using e.symm_apply_apply c
    exact isUnit_iff_exists_inv.mpr ⟨W.det, by rw [mul_comm, ← Matrix.det_mul, hWV, Matrix.det_one]⟩
  · intro hdet
    have h1 : Matrix.toLin' V⁻¹ ∘ₗ Matrix.toLin' V = LinearMap.id := by
      rw [Matrix.toLin'_apply', Matrix.toLin'_apply', ← Matrix.mulVecLin_mul,
        Matrix.nonsing_inv_mul V hdet, Matrix.mulVecLin_one]
    have h2 : Matrix.toLin' V ∘ₗ Matrix.toLin' V⁻¹ = LinearMap.id := by
      rw [Matrix.toLin'_apply', Matrix.toLin'_apply', ← Matrix.mulVecLin_mul,
        Matrix.mul_nonsing_inv V hdet, Matrix.mulVecLin_one]
    exact ⟨Function.HasLeftInverse.injective ⟨Matrix.toLin' V⁻¹, fun c ↦ by
        simpa using LinearMap.congr_fun h1 c⟩,
      Function.HasRightInverse.surjective ⟨Matrix.toLin' V⁻¹, fun c ↦ by
        simpa using LinearMap.congr_fun h2 c⟩⟩

theorem isHistopolationUnisolvent_iff_det_ne_zero_generalizedVandermonde {m : ℕ}
    (B : Module.Basis (Fin (paduaDim m)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m))
    (t : Fin (paduaDim m) → Tri2) :
    IsHistopolationUnisolvent m t ↔
      (generalizedVandermonde (fun j ↦ (B j).1) t).det ≠ 0 := by
  rw [isHistopolationUnisolvent_iff_isUnit_generalizedVandermonde B t, isUnit_iff_ne_zero]

/-- Dual Lagrange basis `ℓ_{t_i} ∈ ℙ_m(ℝ²)` for a unisolvent triangle family `t`. -/
@[expose] noncomputable def histopolationLagrangeBasis {m : ℕ} {t : Fin (paduaDim m) → Tri2}
    (huni : IsHistopolationUnisolvent m t) (i : Fin (paduaDim m)) :
    MvPolynomial.restrictTotalDegree (Fin 2) ℝ m :=
  huni.nodalBasis i

theorem histopolationLagrangeBasis_def {m : ℕ} {t : Fin (paduaDim m) → Tri2}
    (huni : IsHistopolationUnisolvent m t) (i : Fin (paduaDim m)) :
    histopolationLagrangeBasis huni i = huni.nodalBasis i :=
  rfl

@[simp]
theorem triangleAvg_histopolationLagrangeBasis_self {m : ℕ} {t : Fin (paduaDim m) → Tri2}
    (huni : IsHistopolationUnisolvent m t) (i : Fin (paduaDim m)) :
    triangleAvg (t i) (evalVec2 (histopolationLagrangeBasis huni i).1) = 1 := by
  rw [histopolationLagrangeBasis_def, ← histopolationFunctional_apply]
  exact huni.apply_nodalBasis_self i

theorem triangleAvg_histopolationLagrangeBasis_of_ne {m : ℕ} {t : Fin (paduaDim m) → Tri2}
    (huni : IsHistopolationUnisolvent m t) {i j : Fin (paduaDim m)} (hij : i ≠ j) :
    triangleAvg (t j) (evalVec2 (histopolationLagrangeBasis huni i).1) = 0 := by
  rw [histopolationLagrangeBasis_def, ← histopolationFunctional_apply]
  exact huni.apply_nodalBasis_of_ne hij

/-- Explicit expansion `ℓ_j = ∑ k, (V⁻¹)_{k,j} p_k` of the histopolation Lagrange basis in
terms of the inverse generalized Vandermonde matrix. -/
theorem histopolationLagrangeBasis_eq_sum_inv_generalizedVandermonde {m : ℕ}
    (B : Module.Basis (Fin (paduaDim m)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m))
    {t : Fin (paduaDim m) → Tri2} (huni : IsHistopolationUnisolvent m t)
    (j : Fin (paduaDim m)) :
    (histopolationLagrangeBasis huni j : MvPolynomial (Fin 2) ℝ) =
      ∑ k : Fin (paduaDim m), (generalizedVandermonde (fun r ↦ (B r).1) t)⁻¹ k j • (B k).1 := by
  let V := generalizedVandermonde (fun r ↦ (B r).1) t
  have hdet : IsUnit V.det :=
    (isHistopolationUnisolvent_iff_isUnit_generalizedVandermonde B t).mp huni
  have hVV : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hdet
  let q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ m :=
    ∑ k : Fin (paduaDim m), V⁻¹ k j • B k
  have happly : ∀ i : Fin (paduaDim m), histopolationFunctional (t i) q.1 = (V * V⁻¹) i j := by
    intro i
    rw [Submodule.coe_sum, map_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Submodule.coe_smul, map_smul, smul_eq_mul, histopolationFunctional_apply,
      ← generalizedVandermonde_apply (fun r ↦ (B r).1) t i k, mul_comm]
  have hkronecker : q = huni.nodalBasis j := by
    refine huni.eq_nodalBasis_of_kronecker ?_ fun i hji ↦ ?_
    · rw [happly j, hVV, Matrix.one_apply_eq]
    · rw [happly i, hVV, Matrix.one_apply_ne hji.symm]
  rw [histopolationLagrangeBasis_def, ← hkronecker, Submodule.coe_sum]
  rfl

/-- Polynomial-valued histopolation operator `C(Ω, ℝ) →ₗ[ℝ] ℙ_m(ℝ²)`. -/
@[expose] noncomputable def histopolationPolyOp {Ω : Set Vec2} {m : ℕ}
    {t : Fin (paduaDim m) → Tri2} (huni : IsHistopolationUnisolvent m t)
    (ht_sub : ∀ i : Fin (paduaDim m), (t i).closedInterior ⊆ Ω) :
    C(Ω, ℝ) →ₗ[ℝ] MvPolynomial.restrictTotalDegree (Fin 2) ℝ m where
  toFun f := ∑ i : Fin (paduaDim m),
    triangleAvgLinearMap (t i) (ht_sub i) f • histopolationLagrangeBasis huni i
  map_add' _ _ := by simp [map_add, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [map_smul, mul_smul, Finset.smul_sum]

theorem histopolationPolyOp_def {Ω : Set Vec2} {m : ℕ} {t : Fin (paduaDim m) → Tri2}
    (huni : IsHistopolationUnisolvent m t)
    (ht_sub : ∀ i : Fin (paduaDim m), (t i).closedInterior ⊆ Ω) (f : C(Ω, ℝ)) :
    histopolationPolyOp huni ht_sub f =
      ∑ i : Fin (paduaDim m),
        triangleAvgLinearMap (t i) (ht_sub i) f • histopolationLagrangeBasis huni i :=
  rfl

@[simp]
theorem triangleAvg_histopolationPolyOp {Ω : Set Vec2} {m : ℕ} {t : Fin (paduaDim m) → Tri2}
    (huni : IsHistopolationUnisolvent m t)
    (ht_sub : ∀ i : Fin (paduaDim m), (t i).closedInterior ⊆ Ω)
    (f : C(Ω, ℝ)) (j : Fin (paduaDim m)) :
    triangleAvg (t j) (evalVec2 (histopolationPolyOp huni ht_sub f).1) =
      triangleAvgLinearMap (t j) (ht_sub j) f := by
  rw [histopolationPolyOp_def, ← histopolationFunctional_apply]
  have h1 := apply_sum_nodalBasis huni (fun i ↦ triangleAvgLinearMap (t i) (ht_sub i) f) j
  simpa only [histopolationLagrangeBasis_def] using h1

@[simp]
theorem histopolationPolyOp_polyToContinuousMap {Ω : Set Vec2} {m : ℕ}
    {t : Fin (paduaDim m) → Tri2} (huni : IsHistopolationUnisolvent m t)
    (ht_sub : ∀ i : Fin (paduaDim m), (t i).closedInterior ⊆ Ω)
    (p : MvPolynomial.restrictTotalDegree (Fin 2) ℝ m) :
    histopolationPolyOp huni ht_sub (polyToContinuousMap Ω p) = p := by
  apply Subtype.ext
  refine huni.eq_of_forall_apply_eq (histopolationPolyOp huni ht_sub _).2 p.2 fun j ↦ ?_
  rw [histopolationFunctional_apply, histopolationFunctional_apply, triangleAvg_histopolationPolyOp]
  exact triangleAvgLinearMap_eq_of_eqOn (t j) (ht_sub j) _ fun _ _ ↦ rfl

/-- Histopolation Lebesgue function `x ↦ ∑_i |ℓ_{t_i}(x)|`. -/
@[expose] noncomputable def histopolationLebesgueFunction (m : ℕ)
    (t : Fin (paduaDim m) → Tri2) (huni : IsHistopolationUnisolvent m t) (x : Vec2) : ℝ :=
  ∑ i : Fin (paduaDim m), |evalVec2 (histopolationLagrangeBasis huni i).1 x|

theorem histopolationLebesgueFunction_def (m : ℕ) (t : Fin (paduaDim m) → Tri2)
    (huni : IsHistopolationUnisolvent m t) (x : Vec2) :
    histopolationLebesgueFunction m t huni x =
      ∑ i : Fin (paduaDim m), |evalVec2 (histopolationLagrangeBasis huni i).1 x| :=
  rfl

theorem continuous_histopolationLebesgueFunction (m : ℕ) (t : Fin (paduaDim m) → Tri2)
    (huni : IsHistopolationUnisolvent m t) :
    Continuous (histopolationLebesgueFunction m t huni) := by
  change Continuous fun x : Vec2 ↦
    ∑ i : Fin (paduaDim m), |evalVec2 (histopolationLagrangeBasis huni i).1 x|
  induction (Finset.univ : Finset (Fin (paduaDim m))) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_evalVec2 (histopolationLagrangeBasis huni a).1).abs).add ih

/-- Nodal-form histopolation Lebesgue constant `sup_{ξ ∈ Ω} ∑_i |ℓ_{t_i}(ξ)|`. -/
@[expose] noncomputable def histopolationLebesgueConst (Ω : Set Vec2) (m : ℕ)
    (t : Fin (paduaDim m) → Tri2) (huni : IsHistopolationUnisolvent m t) : ℝ :=
  sSup (Set.image (histopolationLebesgueFunction m t huni) Ω)

theorem histopolationLebesgueConst_def (Ω : Set Vec2) (m : ℕ)
    (t : Fin (paduaDim m) → Tri2) (huni : IsHistopolationUnisolvent m t) :
    histopolationLebesgueConst Ω m t huni =
      sSup (Set.image (histopolationLebesgueFunction m t huni) Ω) :=
  rfl

/-- Average-form histopolation Lebesgue constant `sup_{s ⊂ Ω} ∑_i |μ_s(ℓ_{t_i})|`. -/
@[expose] noncomputable def histopolationLebesgueSupTri (Ω : Set Vec2) (m : ℕ)
    (t : Fin (paduaDim m) → Tri2) (huni : IsHistopolationUnisolvent m t) : ℝ :=
  sSup {r : ℝ | ∃ s : Tri2, s.closedInterior ⊆ Ω ∧
    r = ∑ i : Fin (paduaDim m), |triangleAvg s (evalVec2 (histopolationLagrangeBasis huni i).1)|}

theorem histopolationLebesgueSupTri_def (Ω : Set Vec2) (m : ℕ)
    (t : Fin (paduaDim m) → Tri2) (huni : IsHistopolationUnisolvent m t) :
    histopolationLebesgueSupTri Ω m t huni =
      sSup {r : ℝ | ∃ s : Tri2, s.closedInterior ⊆ Ω ∧ r = ∑ i : Fin (paduaDim m),
        |triangleAvg s (evalVec2 (histopolationLagrangeBasis huni i).1)|} :=
  rfl

theorem histopolationLebesgueFunction_le_const {Ω : Set Vec2} (hΩ : IsCompact Ω) {m : ℕ}
    {t : Fin (paduaDim m) → Tri2} (huni : IsHistopolationUnisolvent m t) {x : Vec2}
    (hx : x ∈ Ω) :
    histopolationLebesgueFunction m t huni x ≤ histopolationLebesgueConst Ω m t huni :=
  le_csSup (hΩ.image (continuous_histopolationLebesgueFunction m t huni)).bddAbove ⟨x, hx, rfl⟩

/-- Every histopolation Lebesgue constant on a nonempty compact domain `Ω` is at least `1`. -/
theorem one_le_histopolationLebesgueConst {Ω : Set Vec2} (hΩ : IsCompact Ω) (hΩn : Ω.Nonempty)
    {m : ℕ} {t : Fin (paduaDim m) → Tri2} (huni : IsHistopolationUnisolvent m t) :
    1 ≤ histopolationLebesgueConst Ω m t huni := by
  obtain ⟨x, hx⟩ := hΩn
  have h1_mem : (1 : MvPolynomial (Fin 2) ℝ) ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ m := by
    rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_one]; exact Nat.zero_le m
  have huni' : (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m).IsUnisolvent
      (fun i ↦ histopolationFunctional (t i)) := huni
  have hrep := huni'.nodalInterpolant_of_mem h1_mem
  have heval : (1 : ℝ) = ∑ i : Fin (paduaDim m),
      evalVec2 (histopolationLagrangeBasis huni i).1 x := by
    have h1fn : evalVec2 (1 : MvPolynomial (Fin 2) ℝ) = fun _ ↦ 1 := funext evalVec2_one
    have hfun : ∀ i : Fin (paduaDim m),
        histopolationFunctional (t i) (1 : MvPolynomial (Fin 2) ℝ) = 1 := fun i ↦ by
      rw [histopolationFunctional_apply, h1fn]; exact triangleAvg_const (t i) 1
    have hsum1 : (1 : MvPolynomial (Fin 2) ℝ) =
        ∑ i : Fin (paduaDim m), (histopolationLagrangeBasis huni i).1 := by
      have hsub := hrep.symm
      rw [Submodule.IsUnisolvent.nodalInterpolant_def] at hsub
      simpa [hfun, histopolationLagrangeBasis_def] using hsub
    conv_lhs => rw [← evalVec2_one x, hsum1, evalVec2_def, map_sum]
    rfl
  calc
    (1 : ℝ) = ∑ i : Fin (paduaDim m), evalVec2 (histopolationLagrangeBasis huni i).1 x := heval
    _ ≤ ∑ i : Fin (paduaDim m), |evalVec2 (histopolationLagrangeBasis huni i).1 x| :=
        Finset.sum_le_sum fun i _ ↦ le_abs_self _
    _ ≤ histopolationLebesgueConst Ω m t huni :=
        histopolationLebesgueFunction_le_const hΩ huni hx

/-- The absolute cell average of `f ∈ C(Ω, ℝ)` over `t ⊆ Ω` is bounded by `‖f‖`. -/
theorem abs_triangleAvgLinearMap_le_norm {Ω : Set Vec2} [CompactSpace Ω] (t : Tri2)
    (ht : t.closedInterior ⊆ Ω) (f : C(Ω, ℝ)) :
    |triangleAvgLinearMap t ht f| ≤ ‖f‖ := by
  classical
  rw [triangleAvgLinearMap_apply]
  refine abs_triangleAvg_le_of_le t ?_ fun x hx ↦ ?_
  · have heq : Set.EqOn (fun x ↦ if hx' : x ∈ Ω then f ⟨x, hx'⟩ else 0)
        (fun x ↦ if hx' : x ∈ Ω then f ⟨x, hx'⟩ else 0) t.closedInterior := fun _ _ ↦ rfl
    refine ContinuousOn.congr (f := fun x ↦ if hx' : x ∈ Ω then f ⟨x, hx'⟩ else 0) ?_ heq
    rw [continuousOn_iff_continuous_domRestrict]
    have hd : t.closedInterior.domRestrict (fun x ↦ if hx' : x ∈ Ω then f ⟨x, hx'⟩ else 0) =
        fun x : t.closedInterior ↦ f ⟨x.1, ht x.2⟩ := by
      ext x; simp [Set.domRestrict_apply, ht x.2]
    rw [hd]
    exact f.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
  · split_ifs with hxΩ
    · rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm f ⟨x, hxΩ⟩
    · exact absurd (ht hx) hxΩ

/-- Continuous linear histopolation operator `Π_m : C(Ω, ℝ) →L[ℝ] C(Ω, ℝ)`. -/
@[expose] noncomputable def histopolationCLM {Ω : Set Vec2} [CompactSpace Ω] {m : ℕ}
    {t : Fin (paduaDim m) → Tri2} (huni : IsHistopolationUnisolvent m t)
    (ht_sub : ∀ i : Fin (paduaDim m), (t i).closedInterior ⊆ Ω) :
    C(Ω, ℝ) →L[ℝ] C(Ω, ℝ) :=
  LinearMap.mkContinuous ((polyToContinuousMapLinear Ω m).comp (histopolationPolyOp huni ht_sub))
    (histopolationLebesgueConst Ω m t huni) fun f ↦ by
      have hΩ : IsCompact Ω := isCompact_iff_compactSpace.mpr inferInstance
      have hΩn : Ω.Nonempty := by
        obtain ⟨x, hx⟩ := (t ⟨0, paduaDim_pos m⟩).nonempty_closedInterior
        exact ⟨x, ht_sub ⟨0, paduaDim_pos m⟩ hx⟩
      change ‖polyToContinuousMap Ω (histopolationPolyOp huni ht_sub f)‖ ≤ _
      rw [norm_polyToContinuousMap_eq_supNormOn hΩn]
      refine supNormOn_le hΩn fun x hx ↦ ?_
      rw [histopolationPolyOp_def, Submodule.coe_sum, evalVec2_eq_leval, map_sum]
      calc
        |∑ i : Fin (paduaDim m), MvPolynomial.leval (fun k ↦ x k)
              (triangleAvgLinearMap (t i) (ht_sub i) f • histopolationLagrangeBasis huni i :
                MvPolynomial.restrictTotalDegree (Fin 2) ℝ m)|
            ≤ ∑ i : Fin (paduaDim m), |triangleAvgLinearMap (t i) (ht_sub i) f| *
                |evalVec2 (histopolationLagrangeBasis huni i).1 x| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
              rw [Submodule.coe_smul, map_smul, smul_eq_mul, ← evalVec2_eq_leval, abs_mul]
        _ ≤ ∑ i : Fin (paduaDim m), ‖f‖ * |evalVec2 (histopolationLagrangeBasis huni i).1 x| :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (abs_triangleAvgLinearMap_le_norm _ _ f) (abs_nonneg _)
        _ = histopolationLebesgueFunction m t huni x * ‖f‖ := by
            rw [← Finset.mul_sum, mul_comm, histopolationLebesgueFunction_def]
        _ ≤ histopolationLebesgueConst Ω m t huni * ‖f‖ :=
            mul_le_mul_of_nonneg_right (histopolationLebesgueFunction_le_const hΩ huni hx)
              (norm_nonneg f)

@[simp, grind =]
theorem histopolationCLM_apply {Ω : Set Vec2} [CompactSpace Ω] {m : ℕ}
    {t : Fin (paduaDim m) → Tri2} (huni : IsHistopolationUnisolvent m t)
    (ht_sub : ∀ i : Fin (paduaDim m), (t i).closedInterior ⊆ Ω) (f : C(Ω, ℝ)) (x : Ω) :
    histopolationCLM huni ht_sub f x = evalVec2 (histopolationPolyOp huni ht_sub f).1 x.1 :=
  rfl

theorem norm_histopolationCLM_le {Ω : Set Vec2} [CompactSpace Ω] {m : ℕ}
    {t : Fin (paduaDim m) → Tri2} (huni : IsHistopolationUnisolvent m t)
    (ht_sub : ∀ i : Fin (paduaDim m), (t i).closedInterior ⊆ Ω) :
    ‖histopolationCLM huni ht_sub‖ ≤ histopolationLebesgueConst Ω m t huni := by
  have hΩ : IsCompact Ω := isCompact_iff_compactSpace.mpr inferInstance
  have hΩn : Ω.Nonempty := by
    obtain ⟨x, hx⟩ := (t ⟨0, paduaDim_pos m⟩).nonempty_closedInterior
    exact ⟨x, ht_sub ⟨0, paduaDim_pos m⟩ hx⟩
  have hle_nn : 0 ≤ histopolationLebesgueConst Ω m t huni :=
    zero_le_one.trans (one_le_histopolationLebesgueConst hΩ hΩn huni)
  exact LinearMap.mkContinuous_norm_le _ hle_nn _

/-- Compact inverse-Vandermonde formula `ℒ_m(𝒯_M) = sup_{ξ ∈ Ω} ‖p(ξ) V⁻¹‖₁`. -/
theorem histopolationLebesgueConst_eq_short_vandermonde (Ω : Set Vec2) {m : ℕ}
    (B : Module.Basis (Fin (paduaDim m)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m))
    {t : Fin (paduaDim m) → Tri2} (huni : IsHistopolationUnisolvent m t) :
    histopolationLebesgueConst Ω m t huni =
      sSup (Set.image (fun ξ : Vec2 ↦ ∑ j : Fin (paduaDim m),
        |∑ k : Fin (paduaDim m),
          evalVec2 (B k).1 ξ * (generalizedVandermonde (fun r ↦ (B r).1) t)⁻¹ k j|) Ω) := by
  rw [histopolationLebesgueConst_def]
  congr 1; ext r; simp only [Set.mem_image]
  refine ⟨fun ⟨ξ, hξ, hEq⟩ ↦ ⟨ξ, hξ, ?_⟩, fun ⟨ξ, hξ, hEq⟩ ↦ ⟨ξ, hξ, ?_⟩⟩ <;>
  · rw [← hEq]; dsimp [histopolationLebesgueFunction]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [histopolationLagrangeBasis_eq_sum_inv_generalizedVandermonde B huni j, evalVec2_eq_leval,
      map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← evalVec2_eq_leval, mul_comm]

/-- Any triangle `t₀` and point `ξ ∈ t₀.closedInterior` admit an arbitrarily small subtriangle
`s ⊆ t₀.closedInterior ∩ Metric.ball ξ ε`. -/
theorem exists_subtriangle_subset_ball_of_mem_closedInterior (t₀ : Tri2) {ξ : Vec2}
    (hξ : ξ ∈ t₀.closedInterior) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Tri2, s.closedInterior ⊆ t₀.closedInterior ∧ s.closedInterior ⊆ Metric.ball ξ ε := by
  set R : ℝ := triMaxEdgeLength t₀
  have hR : 0 < R := triMaxEdgeLength_pos t₀
  set r : ℝ := min 1 (ε / (2 * R))
  have hr_pos : 0 < r := lt_min zero_lt_one (by positivity)
  have hr_le_one : r ≤ 1 := min_le_left _ _
  let φ : Vec2 →ᵃ[ℝ] Vec2 :=
    { toFun := fun x ↦ (1 - r) • ξ + r • x
      linear := r • LinearMap.id
      map_vadd' := fun p v ↦ by
        change (1 - r) • ξ + r • (v + p) = r • v + ((1 - r) • ξ + r • p)
        rw [smul_add]; abel }
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    have hsmul : r • x = r • y := by
      have := congrArg (fun u ↦ u - (1 - r) • ξ) hxy
      simpa [φ] using this
    have h2 := congrArg (fun v : Vec2 ↦ r⁻¹ • v) hsmul
    simpa [smul_smul, hr_pos.ne'] using h2
  refine ⟨t₀.map φ hφ_inj, ?_, ?_⟩
  · rw [Affine.Simplex.closedInterior_map]
    rintro _ ⟨x, hx, rfl⟩
    have hconv : Convex ℝ t₀.closedInterior := by
      rw [← t₀.convexHull_eq_closedInterior]; exact convex_convexHull ℝ _
    exact hconv hξ hx (sub_nonneg.mpr hr_le_one) hr_pos.le (by ring)
  · rw [Affine.Simplex.closedInterior_map]
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : φ x - ξ = r • (x - ξ) := by
      change (1 - r) • ξ + r • x - ξ = r • (x - ξ)
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hr_pos.le]
    calc
      r * ‖x - ξ‖ ≤ (ε / (2 * R)) * R :=
          mul_le_mul (min_le_right _ _) (norm_sub_le_triMaxEdgeLength t₀ hx hξ)
            (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [hR.ne']
      _ < ε := half_lt_self hε

/-- Lebesgue constant equivalence: under arbitrary local triangle approximability around every
point of `Ω`, the triangle-average supremum equals the pointwise supremum. -/
theorem histopolationLebesgueSupTri_eq_const_of_exists_subtriangle {Ω : Set Vec2}
    (hΩ : IsCompact Ω) (hΩn : Ω.Nonempty)
    (hlocal : ∀ ξ ∈ Ω, ∀ ε > 0,
      ∃ s : Tri2, s.closedInterior ⊆ Ω ∧ s.closedInterior ⊆ Metric.ball ξ ε)
    {m : ℕ} {t : Fin (paduaDim m) → Tri2} (huni : IsHistopolationUnisolvent m t) :
    histopolationLebesgueSupTri Ω m t huni = histopolationLebesgueConst Ω m t huni := by
  have hM_pos : (0 : ℝ) < (paduaDim m : ℝ) := Nat.cast_pos.mpr (paduaDim_pos m)
  obtain ⟨ξ₀, hξ₀⟩ := id hΩn
  obtain ⟨s₀, hs₀_sub, _⟩ := hlocal ξ₀ hξ₀ 1 zero_lt_one
  have hset_ne : {r : ℝ | ∃ s : Tri2, s.closedInterior ⊆ Ω ∧ r = ∑ i : Fin (paduaDim m),
      |triangleAvg s (evalVec2 (histopolationLagrangeBasis huni i).1)|}.Nonempty :=
    ⟨_, ⟨s₀, hs₀_sub, rfl⟩⟩
  have hle_const : ∀ s : Tri2, s.closedInterior ⊆ Ω →
      ∑ i : Fin (paduaDim m), |triangleAvg s (evalVec2 (histopolationLagrangeBasis huni i).1)| ≤
        histopolationLebesgueConst Ω m t huni := fun s hs ↦ by
    have hcomp := FiniteElement.isCompact_closedInterior s
    have hterm : ∀ i : Fin (paduaDim m),
        |triangleAvg s (evalVec2 (histopolationLagrangeBasis huni i).1)| ≤
          triangleAvg s (fun x ↦ |evalVec2 (histopolationLagrangeBasis huni i).1 x|) := fun i ↦ by
      rw [triangleAvg_def, triangleAvg_def, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (triangleArea_nonneg s))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (triangleArea_nonneg s))
      exact (norm_integral_le_integral_norm
        (fun x ↦ evalVec2 (histopolationLagrangeBasis huni i).1 x)).trans_eq'
        (by simp only [Real.norm_eq_abs])
    have hint : ∀ i : Fin (paduaDim m),
        IntegrableOn (fun x ↦ |evalVec2 (histopolationLagrangeBasis huni i).1 x|)
          s.closedInterior volume := fun i ↦
      ((continuous_evalVec2 _).abs.continuousOn).integrableOn_compact hcomp
    have hsum_int : ∀ S : Finset (Fin (paduaDim m)),
        IntegrableOn (fun x ↦ ∑ i ∈ S, |evalVec2 (histopolationLagrangeBasis huni i).1 x|)
          s.closedInterior volume ∧
        ∑ i ∈ S, ∫ x in s.closedInterior, |evalVec2 (histopolationLagrangeBasis huni i).1 x| =
          ∫ x in s.closedInterior, ∑ i ∈ S, |evalVec2 (histopolationLagrangeBasis huni i).1 x| := by
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
          have hi_sum : IntegrableOn (fun x ↦
              |evalVec2 (histopolationLagrangeBasis huni a).1 x| +
                ∑ i ∈ S, |evalVec2 (histopolationLagrangeBasis huni i).1 x|)
              s.closedInterior volume := (hint a).add ih.1
          have hcongr : (fun x ↦ ∑ i ∈ insert a S,
              |evalVec2 (histopolationLagrangeBasis huni i).1 x|) =
              (fun x ↦ |evalVec2 (histopolationLagrangeBasis huni a).1 x| +
                ∑ i ∈ S, |evalVec2 (histopolationLagrangeBasis huni i).1 x|) := by
            ext x; exact Finset.sum_insert ha
          refine ⟨hcongr ▸ hi_sum, ?_⟩
          rw [Finset.sum_insert ha, ih.2, ← integral_add (hint a) ih.1, hcongr]
    calc
      ∑ i : Fin (paduaDim m), |triangleAvg s (evalVec2 (histopolationLagrangeBasis huni i).1)|
          ≤ ∑ i : Fin (paduaDim m),
              triangleAvg s (fun x ↦ |evalVec2 (histopolationLagrangeBasis huni i).1 x|) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
      _ = triangleAvg s (histopolationLebesgueFunction m t huni) := by
          simp_rw [triangleAvg_def, ← Finset.mul_sum, histopolationLebesgueFunction_def]
          rw [(hsum_int Finset.univ).2]
      _ ≤ triangleAvg s (fun _ ↦ histopolationLebesgueConst Ω m t huni) := by
          refine triangleAvg_mono_on s
            ((continuous_histopolationLebesgueFunction m t huni).continuousOn.integrableOn_compact
              hcomp)
            (integrableOn_const hcomp.measure_lt_top.ne) fun x hx ↦ ?_
          exact histopolationLebesgueFunction_le_const hΩ huni (hs hx)
      _ = histopolationLebesgueConst Ω m t huni := triangleAvg_const s _
  have hBdd : BddAbove {r : ℝ | ∃ s : Tri2, s.closedInterior ⊆ Ω ∧ r = ∑ i : Fin (paduaDim m),
      |triangleAvg s (evalVec2 (histopolationLagrangeBasis huni i).1)|} :=
    ⟨histopolationLebesgueConst Ω m t huni, by rintro _ ⟨s, hs, rfl⟩; exact hle_const s hs⟩
  apply le_antisymm
  · exact csSup_le hset_ne (by rintro _ ⟨s, hs, rfl⟩; exact hle_const s hs)
  · refine csSup_le (hΩn.image _) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hcont_i : ∀ i : Fin (paduaDim m), ∃ εᵢ > 0, ∀ y ∈ Metric.ball ξ εᵢ,
        |evalVec2 (histopolationLagrangeBasis huni i).1 y -
          evalVec2 (histopolationLagrangeBasis huni i).1 ξ| ≤ δ / (paduaDim m : ℝ) := fun i ↦ by
      have hca := Metric.continuousAt_iff.mp
        ((continuous_evalVec2 (histopolationLagrangeBasis huni i).1).continuousAt (x := ξ))
        (δ / (paduaDim m : ℝ)) (div_pos hδ hM_pos)
      obtain ⟨εᵢ, hεᵢ, hball⟩ := hca
      exact ⟨εᵢ, hεᵢ, fun y hy ↦ by simpa [Real.dist_eq] using (hball hy).le⟩
    choose εᵢ hεᵢ_pos hεᵢ_bd using hcont_i
    let ε : ℝ := (Finset.univ : Finset (Fin (paduaDim m))).inf'
      ⟨⟨0, paduaDim_pos m⟩, Finset.mem_univ _⟩ εᵢ
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hεᵢ_pos i
    obtain ⟨s, hs_sub, hs_ball⟩ := hlocal ξ hξ ε hε_pos
    have hterm_le : ∀ i : Fin (paduaDim m),
        |evalVec2 (histopolationLagrangeBasis huni i).1 ξ| ≤
          |triangleAvg s (evalVec2 (histopolationLagrangeBasis huni i).1)| +
            δ / (paduaDim m : ℝ) := fun i ↦ by
      have havg_diff : |triangleAvg s (evalVec2 (histopolationLagrangeBasis huni i).1) -
          evalVec2 (histopolationLagrangeBasis huni i).1 ξ| ≤ δ / (paduaDim m : ℝ) := by
        have hcomp_s := FiniteElement.isCompact_closedInterior s
        have hsub_eq : triangleAvg s (evalVec2 (histopolationLagrangeBasis huni i).1) -
            evalVec2 (histopolationLagrangeBasis huni i).1 ξ =
            triangleAvg s (fun x ↦ evalVec2 (histopolationLagrangeBasis huni i).1 x -
              evalVec2 (histopolationLagrangeBasis huni i).1 ξ) := by
          have hadd := triangleAvg_add s
            ((continuous_evalVec2 _).continuousOn.integrableOn_compact hcomp_s)
            (integrableOn_const hcomp_s.measure_lt_top.ne)
            (f := evalVec2 (histopolationLagrangeBasis huni i).1)
            (g := fun _ ↦ -evalVec2 (histopolationLagrangeBasis huni i).1 ξ)
          rw [triangleAvg_const] at hadd
          simpa [sub_eq_add_neg] using hadd.symm
        rw [hsub_eq]
        refine abs_triangleAvg_le_of_le s
          (((continuous_evalVec2 _).sub continuous_const).continuousOn) fun y hy ↦ ?_
        have hy_ball : y ∈ Metric.ball ξ (εᵢ i) :=
          Metric.ball_subset_ball (Finset.inf'_le εᵢ (Finset.mem_univ i)) (hs_ball hy)
        exact hεᵢ_bd i y hy_ball
      have htri : |evalVec2 (histopolationLagrangeBasis huni i).1 ξ| ≤
          |triangleAvg s (evalVec2 (histopolationLagrangeBasis huni i).1)| +
            |triangleAvg s (evalVec2 (histopolationLagrangeBasis huni i).1) -
              evalVec2 (histopolationLagrangeBasis huni i).1 ξ| := by
        rw [abs_sub_comm (triangleAvg s _)]
        simpa [sub_add_cancel] using abs_add_le
          (triangleAvg s (evalVec2 (histopolationLagrangeBasis huni i).1))
          (evalVec2 (histopolationLagrangeBasis huni i).1 ξ -
            triangleAvg s (evalVec2 (histopolationLagrangeBasis huni i).1))
      linarith
    have hsum_bd : histopolationLebesgueFunction m t huni ξ ≤
        (∑ i : Fin (paduaDim m),
          |triangleAvg s (evalVec2 (histopolationLagrangeBasis huni i).1)|) + δ := by
      calc
        histopolationLebesgueFunction m t huni ξ
            ≤ ∑ i : Fin (paduaDim m),
                (|triangleAvg s (evalVec2 (histopolationLagrangeBasis huni i).1)| +
                  δ / (paduaDim m : ℝ)) :=
              Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = (∑ i : Fin (paduaDim m),
              |triangleAvg s (evalVec2 (histopolationLagrangeBasis huni i).1)|) + δ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              mul_div_cancel₀ _ hM_pos.ne']
    rw [histopolationLebesgueSupTri_def]
    exact hsum_bd.trans (add_le_add (le_csSup hBdd ⟨s, hs_sub, rfl⟩) le_rfl)

/-- Equality between the triangle-average and pointwise histopolation Lebesgue constants on any
triangulated domain `Ω`. -/
theorem histopolationLebesgueSupTri_eq_const_of_triangulation {Ω : Set Vec2} {N : ℕ}
    (𝒯 : PlanarTriangulation Ω N) (hΩn : Ω.Nonempty) {m : ℕ} {t : Fin (paduaDim m) → Tri2}
    (huni : IsHistopolationUnisolvent m t) :
    histopolationLebesgueSupTri Ω m t huni = histopolationLebesgueConst Ω m t huni :=
  histopolationLebesgueSupTri_eq_const_of_exists_subtriangle 𝒯.isCompact hΩn
    (fun ξ hξ ε hε ↦ by
      obtain ⟨i, hi⟩ := 𝒯.exists_mem_cell hξ
      obtain ⟨s, hs_sub, hs_ball⟩ := exists_subtriangle_subset_ball_of_mem_closedInterior
        (𝒯.cells i) hi hε
      exact ⟨s, hs_sub.trans (𝒯.closedInterior_subset i), hs_ball⟩)
    huni

/-- Measure-zero triangle intersection is equivalent to disjointness of topological interiors. -/
theorem pairwise_disjoint_interior_iff_volume_inter_eq_zero {ι : Type*} (t : ι → Tri2) :
    (Pairwise fun i j ↦
        Disjoint (interior (t i).closedInterior) (interior (t j).closedInterior)) ↔
      Pairwise fun i j ↦ volume ((t i).closedInterior ∩ (t j).closedInterior) = 0 := by
  constructor
  · intro h i j hij
    have hsub : (t i).closedInterior ∩ (t j).closedInterior ⊆
        frontier (t i).closedInterior ∪ frontier (t j).closedInterior := by
      intro x ⟨hxi, hxj⟩
      by_cases h1 : x ∈ interior (t i).closedInterior
      · right; rw [(FiniteElement.isClosed_closedInterior (t j)).frontier_eq]
        exact ⟨hxj, fun h2 ↦ Set.disjoint_left.mp (h hij) h1 h2⟩
      · left; rw [(FiniteElement.isClosed_closedInterior (t i)).frontier_eq]; exact ⟨hxi, h1⟩
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff]
    exact ⟨FiniteElement.volume_frontier_closedInterior_eq_zero (t i),
      FiniteElement.volume_frontier_closedInterior_eq_zero (t j)⟩
  · intro h i j hij
    rw [Set.disjoint_iff]
    intro x ⟨hxi, hxj⟩
    have hopen : IsOpen (interior (t i).closedInterior ∩ interior (t j).closedInterior) :=
      isOpen_interior.inter isOpen_interior
    have hpos : 0 < volume (interior (t i).closedInterior ∩ interior (t j).closedInterior) :=
      hopen.measure_pos volume ⟨x, hxi, hxj⟩
    have hle : volume (interior (t i).closedInterior ∩ interior (t j).closedInterior) ≤
        volume ((t i).closedInterior ∩ (t j).closedInterior) :=
      measure_mono (Set.inter_subset_inter interior_subset interior_subset)
    rw [h hij] at hle
    exact absurd hpos (not_lt_of_ge (le_trans hle (le_refl 0)))

private noncomputable def shrinkAffine (t : Tri2) (r : ℝ) : Vec2 →ᵃ[ℝ] Vec2 :=
  let c := FiniteElement.simplexBarycenter t
  { toFun := fun x ↦ (1 - r) • c + r • x
    linear := r • LinearMap.id
    map_vadd' := fun p v ↦ by
      change (1 - r) • c + r • (v + p) = r • v + ((1 - r) • c + r • p)
      rw [smul_add]; abel }

private lemma shrinkAffine_injective (t : Tri2) {r : ℝ} (hr0 : 0 < r) :
    Function.Injective (shrinkAffine t r) := fun x y hxy ↦ by
  have h1 : r • x = r • y := by
    have := congrArg (fun u ↦ u - (1 - r) • FiniteElement.simplexBarycenter t) hxy
    simpa [shrinkAffine] using this
  have h2 := congrArg (fun v : Vec2 ↦ r⁻¹ • v) h1
  simpa [smul_smul, hr0.ne'] using h2

private noncomputable def shrinkTri (t : Tri2) {r : ℝ} (hr0 : 0 < r) : Tri2 :=
  t.map (shrinkAffine t r) (shrinkAffine_injective t hr0)

private lemma shrinkTri_subset_interior (t : Tri2) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (shrinkTri t hr0).closedInterior ⊆ interior t.closedInterior := by
  rw [shrinkTri, Affine.Simplex.closedInterior_map]
  rintro _ ⟨x, hx, rfl⟩
  rw [FiniteElement.interior_closedInterior_eq_openPolyhedron, TauCeti.mem_openPolyhedron_iff]
  intro k
  have hbar_pos : 0 < FiniteElement.barycentricCoord t k (FiniteElement.simplexBarycenter t) := by
    rw [FiniteElement.barycentricCoord_apply_simplexBarycenter]; positivity
  have hx_nn : 0 ≤ FiniteElement.barycentricCoord t k x :=
    (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg t x).mp hx k
  have haff : FiniteElement.barycentricCoord t k (shrinkAffine t r x) =
      (1 - r) * FiniteElement.barycentricCoord t k (FiniteElement.simplexBarycenter t) +
        r * FiniteElement.barycentricCoord t k x := by
    have hpt : shrinkAffine t r x =
        r • (x -ᵥ FiniteElement.simplexBarycenter t) +ᵥ FiniteElement.simplexBarycenter t := by
      change (1 - r) • FiniteElement.simplexBarycenter t + r • x = _
      simp only [vadd_eq_add, vsub_eq_sub, smul_sub, sub_smul, one_smul]; abel
    rw [hpt, AffineMap.map_vadd, vadd_eq_add, LinearMap.map_smul, smul_eq_mul]
    have hdiff := AffineMap.linear_apply_vsub (FiniteElement.barycentricCoord t k)
      x (FiniteElement.simplexBarycenter t)
    rw [hdiff, vsub_eq_sub]; ring
  have hpos : 0 < FiniteElement.barycentricCoord t k (shrinkAffine t r x) := by
    rw [haff]; nlinarith
  have hnp : 0 < ‖FiniteElement.affineGrad (FiniteElement.barycentricCoord t k)‖ :=
    norm_pos_iff.mpr (FiniteElement.affineGrad_barycentricCoord_ne_zero t k)
  rwa [FiniteElement.barycentricCoord_apply_eq_norm_mul_sub, mul_pos_iff_of_pos_left hnp,
    sub_pos] at hpos

private lemma triangleArea_shrinkTri (t : Tri2) {r : ℝ} (hr0 : 0 < r) :
    triangleArea (shrinkTri t hr0) = r ^ 2 * triangleArea t := by
  rw [triangleArea_eq_rawTriangleArea, triangleArea_eq_rawTriangleArea, rawTriangleArea_def,
    rawTriangleArea_def, shrinkTri]
  have hdiff : ∀ j : Fin 3,
      (t.map (shrinkAffine t r) (shrinkAffine_injective t hr0)).points j -
        (t.map (shrinkAffine t r) (shrinkAffine_injective t hr0)).points 2 =
        r • (t.points j - t.points 2) := fun j ↦ by
    ext c
    simp only [Affine.Simplex.map_points, Function.comp_apply, shrinkAffine, AffineMap.coe_mk,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hdiff 0, hdiff 1]
  have hcross : cross2D (r • (t.points 0 - t.points 2)) (r • (t.points 1 - t.points 2)) =
      r ^ 2 * cross2D (t.points 0 - t.points 2) (t.points 1 - t.points 2) := by
    simp only [cross2D_def, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hcross, abs_mul, abs_of_nonneg (sq_nonneg r)]; ring

private lemma exists_tietze_sign_approx {Ω : Set Vec2} [CompactSpace Ω] {M : ℕ}
    (t : Fin M → Tri2) (ht_sub : ∀ i : Fin M, (t i).closedInterior ⊆ Ω)
    (hdisj : Pairwise fun i j ↦
      Disjoint (interior (t i).closedInterior) (interior (t j).closedInterior))
    (sgn : Fin M → ℝ) (hsgn : ∀ i : Fin M, sgn i ∈ Set.Icc (-1 : ℝ) 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ g : C(Ω, ℝ), ‖g‖ ≤ 1 ∧
      ∀ i : Fin M, |triangleAvgLinearMap (t i) (ht_sub i) g - sgn i| ≤ η := by
  set r : ℝ := max (1 / 2 : ℝ) (1 - min (1 / 2 : ℝ) (η / 8))
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr_lt : r < 1 :=
    max_lt (by norm_num)
      (by linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < η / 8)])
  have hr_err : 2 * (1 - r ^ 2) < η := by
    have h1r : 1 - r ≤ η / 8 := by
      linarith [le_max_right (1 / 2 : ℝ) (1 - min (1 / 2 : ℝ) (η / 8)),
        min_le_right (1 / 2 : ℝ) (η / 8)]
    have h1 : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
    nlinarith [le_max_left (1 / 2 : ℝ) (1 - min (1 / 2 : ℝ) (η / 8))]
  let K : Fin M → Set Vec2 := fun i ↦ (shrinkTri (t i) hr_pos).closedInterior
  have hK_sub : ∀ i, K i ⊆ (t i).closedInterior :=
    fun i ↦ (shrinkTri_subset_interior (t i) hr_pos hr_lt).trans interior_subset
  have hK_disj : Pairwise fun i j ↦ Disjoint (K i) (K j) :=
    fun i j hij ↦ (hdisj hij).mono (shrinkTri_subset_interior (t i) hr_pos hr_lt)
      (shrinkTri_subset_interior (t j) hr_pos hr_lt)
  have hK_closed : ∀ i, IsClosed (K i) := fun _ ↦ FiniteElement.isClosed_closedInterior _
  let S : Set Ω := ⋃ i : Fin M, Subtype.val ⁻¹' K i
  have hS_closed : IsClosed S :=
    isClosed_iUnion_of_finite fun i ↦ (hK_closed i).preimage continuous_subtype_val
  classical
  let f₀Fun : S → ℝ := fun x ↦ ∑ i : Fin M, if x.1.1 ∈ K i then sgn i else 0
  have hf₀_val : ∀ (x : S) (i₀ : Fin M), x.1.1 ∈ K i₀ → f₀Fun x = sgn i₀ := fun x i₀ hi₀ ↦ by
    dsimp [f₀Fun]
    have hsum : ∀ j : Fin M, (if x.1.1 ∈ K j then sgn j else 0) =
        if j = i₀ then sgn i₀ else 0 := fun j ↦ by
      by_cases hji : j = i₀
      · subst hji; simp [hi₀]
      · have hnot : x.1.1 ∉ K j := fun hj ↦ Set.disjoint_left.mp (hK_disj hji) hj hi₀
        simp [hji, hnot]
    simp_rw [hsum]; simp
  have hf₀_cont : Continuous f₀Fun := by
    rw [continuous_iff_isClosed]
    intro C hC
    have hpre : f₀Fun ⁻¹' C = ⋃ i : Fin M, {x : S | x.1.1 ∈ K i ∧ sgn i ∈ C} := by
      ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
      obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp x.2
      rw [hf₀_val x i₀ hi₀]
      refine ⟨fun hxC ↦ ⟨i₀, hi₀, hxC⟩, fun ⟨j, hj, hjC⟩ ↦ ?_⟩
      have hji : j = i₀ := by by_contra hne; exact Set.disjoint_left.mp (hK_disj hne) hj hi₀
      rwa [← hji]
    rw [hpre]
    refine isClosed_iUnion_of_finite fun i ↦ ?_
    by_cases hsi : sgn i ∈ C
    · have : {x : S | x.1.1 ∈ K i ∧ sgn i ∈ C} = (fun x : S ↦ x.1.1) ⁻¹' K i := by
        ext x; simp [hsi]
      rw [this]; exact (hK_closed i).preimage (continuous_subtype_val.comp continuous_subtype_val)
    · have : {x : S | x.1.1 ∈ K i ∧ sgn i ∈ C} = ∅ := by ext x; simp [hsi]
      rw [this]; exact isClosed_empty
  let f₀ : C(S, ℝ) := ⟨f₀Fun, hf₀_cont⟩
  have hf₀_mem : ∀ x : S, f₀ x ∈ Set.Icc (-1 : ℝ) 1 := fun x ↦ by
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp x.2
    change f₀Fun x ∈ Set.Icc (-1 : ℝ) 1
    rw [hf₀_val x i₀ hi₀]
    exact hsgn i₀
  obtain ⟨g, hg_mem, hg_ext⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed f₀ hf₀_mem
    ⟨0, by norm_num⟩ hS_closed
  refine ⟨g, (ContinuousMap.norm_le g zero_le_one).mpr fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact hg_mem x, fun i ↦ ?_⟩
  let gExt : Vec2 → ℝ := fun x ↦ if hx : x ∈ Ω then g ⟨x, hx⟩ else 0
  have hg_cont : ContinuousOn gExt (t i).closedInterior := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hd : (t i).closedInterior.domRestrict gExt =
        fun x : (t i).closedInterior ↦ g ⟨x.1, ht_sub i x.2⟩ := by
      ext x; simp [Set.domRestrict_apply, gExt, ht_sub i x.2]
    rw [hd]; exact g.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
  have hcomp_t := FiniteElement.isCompact_closedInterior (t i)
  have hdiff_eq : triangleAvgLinearMap (t i) (ht_sub i) g - sgn i =
      triangleAvg (t i) (fun x ↦ gExt x - sgn i) := by
    rw [triangleAvgLinearMap_apply]
    have hadd := triangleAvg_add (t i) (hg_cont.integrableOn_compact hcomp_t)
      (integrableOn_const hcomp_t.measure_lt_top.ne) (f := gExt) (g := fun _ ↦ -sgn i)
    rw [triangleAvg_const] at hadd
    simpa [gExt, sub_eq_add_neg] using hadd.symm
  rw [hdiff_eq, triangleAvg_def, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (triangleArea_nonneg (t i)))]
  have hint_abs : IntegrableOn (fun x ↦ |gExt x - sgn i|) (t i).closedInterior volume :=
    (hg_cont.sub continuousOn_const).abs.integrableOn_compact hcomp_t
  have hsplit : ∫ x in (t i).closedInterior, |gExt x - sgn i| =
      (∫ x in K i, |gExt x - sgn i|) +
        ∫ x in (t i).closedInterior \ K i, |gExt x - sgn i| := by
    rw [← setIntegral_union disjoint_sdiff_self_right
      (hcomp_t.measurableSet.diff (hK_closed i).measurableSet)
      (hint_abs.mono_set (hK_sub i)) (hint_abs.mono_set Set.sdiff_subset),
      Set.union_sdiff_cancel (hK_sub i)]
  have hK_zero : ∫ x in K i, |gExt x - sgn i| = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hxS : (⟨x, ht_sub i (hK_sub i hx)⟩ : Ω) ∈ S := Set.mem_iUnion.mpr ⟨i, hx⟩
    have hgx : g ⟨x, ht_sub i (hK_sub i hx)⟩ = sgn i := by
      have hrest := congrArg (fun φ : C(S, ℝ) ↦ φ ⟨⟨x, ht_sub i (hK_sub i hx)⟩, hxS⟩) hg_ext
      simpa [ContinuousMap.restrict_apply, f₀] using hrest.trans (hf₀_val ⟨_, hxS⟩ i hx)
    dsimp [gExt]; split_ifs with hxΩ
    · simp [hgx]
    · exact absurd (ht_sub i (hK_sub i hx)) hxΩ
  have hdiff_le : ∫ x in (t i).closedInterior \ K i, |gExt x - sgn i| ≤
      ∫ _ in (t i).closedInterior \ K i, (2 : ℝ) := by
    have hlt : volume ((t i).closedInterior \ K i) < ⊤ :=
      (measure_mono Set.sdiff_subset).trans_lt hcomp_t.measure_lt_top
    refine setIntegral_mono_on (hint_abs.mono_set Set.sdiff_subset) (integrableOn_const hlt.ne)
      (hcomp_t.measurableSet.diff (hK_closed i).measurableSet) fun x hx ↦ ?_
    have hg_bd : |gExt x| ≤ 1 := by
      dsimp [gExt]; split_ifs with hxΩ
      · exact abs_le.mpr (hg_mem ⟨x, hxΩ⟩)
      · exact absurd (ht_sub i hx.1) hxΩ
    exact (abs_sub _ _).trans (by linarith [abs_le.mpr (hsgn i)])
  have hvol_diff : volume.real ((t i).closedInterior \ K i) =
      (1 - r ^ 2) * triangleArea (t i) := by
    rw [measureReal_sdiff (hK_sub i) (hK_closed i).measurableSet hcomp_t.measure_lt_top.ne]
    have hvolK : volume.real (K i) = r ^ 2 * triangleArea (t i) := by
      rw [← triangleArea_shrinkTri (t i) hr_pos]; rfl
    rw [hvolK, ← triangleArea_def]; ring
  have hnorm_le : |∫ x in (t i).closedInterior, gExt x - sgn i| ≤
      ∫ x in (t i).closedInterior, |gExt x - sgn i| :=
    (norm_integral_le_integral_norm (fun x ↦ gExt x - sgn i)).trans_eq'
      (by simp only [Real.norm_eq_abs])
  have hconst_eq : ∫ _ in (t i).closedInterior \ K i, (2 : ℝ) =
      2 * (1 - r ^ 2) * triangleArea (t i) := by
    rw [setIntegral_const, smul_eq_mul, hvol_diff]; ring
  calc
    (triangleArea (t i))⁻¹ * |∫ x in (t i).closedInterior, gExt x - sgn i|
        ≤ (triangleArea (t i))⁻¹ * ∫ x in (t i).closedInterior, |gExt x - sgn i| :=
          mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr (triangleArea_nonneg (t i)))
    _ ≤ (triangleArea (t i))⁻¹ * (2 * (1 - r ^ 2) * triangleArea (t i)) := by
        rw [hsplit, hK_zero, zero_add]
        exact mul_le_mul_of_nonneg_left (hdiff_le.trans_eq hconst_eq)
          (inv_nonneg.mpr (triangleArea_nonneg (t i)))
    _ = 2 * (1 - r ^ 2) := by
        rw [mul_comm (triangleArea (t i))⁻¹, mul_assoc,
          mul_inv_cancel₀ (triangleArea_ne_zero (t i)), mul_one]
    _ ≤ η := hr_err.le

/-- Operator norm identity for histopolation: if the unisolvent triangles `t i ⊆ Ω` have pairwise
measure-zero intersections (`volume (t_i ∩ t_j) = 0`), then the operator norm of
`histopolationCLM` equals `histopolationLebesgueConst Ω m t huni`. -/
theorem norm_histopolationCLM_eq_lebesgueConst {Ω : Set Vec2} [CompactSpace Ω] {m : ℕ}
    {t : Fin (paduaDim m) → Tri2} (huni : IsHistopolationUnisolvent m t)
    (ht_sub : ∀ i : Fin (paduaDim m), (t i).closedInterior ⊆ Ω)
    (hdisj : Pairwise fun i j ↦ volume ((t i).closedInterior ∩ (t j).closedInterior) = 0) :
    ‖histopolationCLM huni ht_sub‖ = histopolationLebesgueConst Ω m t huni := by
  refine le_antisymm (norm_histopolationCLM_le huni ht_sub) ?_
  have hΩn : Ω.Nonempty := by
    obtain ⟨x, hx⟩ := (t ⟨0, paduaDim_pos m⟩).nonempty_closedInterior
    exact ⟨x, ht_sub ⟨0, paduaDim_pos m⟩ hx⟩
  have hdisj_int := (pairwise_disjoint_interior_iff_volume_inter_eq_zero t).mpr hdisj
  rw [histopolationLebesgueConst_def]
  refine csSup_le (hΩn.image _) ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let sgn : Fin (paduaDim m) → ℝ := fun i ↦
    if 0 ≤ evalVec2 (histopolationLagrangeBasis huni i).1 ξ then 1 else -1
  set L : ℝ := ∑ i : Fin (paduaDim m), |evalVec2 (histopolationLagrangeBasis huni i).1 ξ|
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set η : ℝ := ε / (L + 1)
  obtain ⟨g, hg_norm, havg_err⟩ := exists_tietze_sign_approx t ht_sub hdisj_int sgn
    (fun i ↦ by dsimp [sgn]; split_ifs <;> simp) (η := η) (div_pos hε (by linarith))
  have hsum_id : evalVec2 (histopolationPolyOp huni ht_sub g).1 ξ =
      ∑ i : Fin (paduaDim m), triangleAvgLinearMap (t i) (ht_sub i) g *
        evalVec2 (histopolationLagrangeBasis huni i).1 ξ := by
    rw [histopolationPolyOp_def, Submodule.coe_sum, evalVec2_eq_leval, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Submodule.coe_smul, map_smul, smul_eq_mul, ← evalVec2_eq_leval]
  have hL_eq : L = ∑ i : Fin (paduaDim m),
      sgn i * evalVec2 (histopolationLagrangeBasis huni i).1 ξ :=
    Finset.sum_congr rfl fun i _ ↦ by
      dsimp [sgn]; split_ifs with hnn
      · rw [abs_of_nonneg hnn, one_mul]
      · rw [abs_of_neg (lt_of_not_ge hnn), neg_one_mul]
  have hdiff_bd : L - evalVec2 (histopolationPolyOp huni ht_sub g).1 ξ ≤ η * L := by
    conv_lhs => rw [hL_eq, hsum_id, ← Finset.sum_sub_distrib]
    calc
      ∑ i : Fin (paduaDim m), (sgn i * evalVec2 (histopolationLagrangeBasis huni i).1 ξ -
            triangleAvgLinearMap (t i) (ht_sub i) g *
              evalVec2 (histopolationLagrangeBasis huni i).1 ξ)
          ≤ ∑ i : Fin (paduaDim m), |(sgn i - triangleAvgLinearMap (t i) (ht_sub i) g) *
              evalVec2 (histopolationLagrangeBasis huni i).1 ξ| :=
            Finset.sum_le_sum fun i _ ↦ by rw [← sub_mul]; exact le_abs_self _
      _ ≤ ∑ i : Fin (paduaDim m), η * |evalVec2 (histopolationLagrangeBasis huni i).1 ξ| :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_sub_comm]
            exact mul_le_mul_of_nonneg_right (havg_err i) (abs_nonneg _)
      _ = η * L := by rw [← Finset.mul_sum]
  have hηL : η * L ≤ ε := by
    dsimp [η]; rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by linarith : (0 : ℝ) < L + 1)).mpr (by nlinarith)
  have hnorm_clm : evalVec2 (histopolationPolyOp huni ht_sub g).1 ξ ≤
      ‖histopolationCLM huni ht_sub‖ := by
    have h1 : evalVec2 (histopolationPolyOp huni ht_sub g).1 ξ ≤
        ‖histopolationCLM huni ht_sub g‖ :=
      (le_abs_self _).trans (by
        rw [← Real.norm_eq_abs, ← histopolationCLM_apply huni ht_sub g ⟨ξ, hξ⟩]
        exact ContinuousMap.norm_coe_le_norm (histopolationCLM huni ht_sub g) ⟨ξ, hξ⟩)
    exact h1.trans ((ContinuousLinearMap.le_opNorm _ g).trans
      (mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _) hg_norm))
  change L ≤ ‖histopolationCLM huni ht_sub‖ + ε
  linarith

end Papers.arxiv_2506_03025
end

