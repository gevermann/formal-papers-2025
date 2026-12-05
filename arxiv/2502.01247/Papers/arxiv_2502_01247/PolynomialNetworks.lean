module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Khalfaoui-Hassani, Stefan
   Kesselheim, "Polynomial, trigonometric, and tropical activations", arXiv:2502.01247 (v3),
   https://arxiv.org/abs/2502.01247v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.SiLUActivation
public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import PaperLib.NumericalAnalysis.NeuralNetwork.KolmogorovArnold.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.UnitInterval
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
public import TauCeti.Geometry.Neuromanifold.MLP.Polynomial
public import TauCeti.Geometry.Neuromanifold.Polynomial.Basic

import PaperLib.Analysis.Approximation.KolmogorovSuperposition.Superposition
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Deep Polynomial Networks, Three-Layer Collapse, KART, and KAN Layers

This module formalizes Appendix F (`appendix:mapping`, "Deep Polynomially Activated Neural Networks
are Multivariate Polynomial Mappings") and Appendix J (`appendix:kan`, "A brief digression on
Kolmogorov Arnold Networks (KANs)") of *Polynomial, trigonometric, and tropical activations*
(`arXiv:2502.01247v3`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2502_01247.IsPolynomialMapping`: multivariate polynomial mappings
  `ℝ^n → ℝ^m`.
* `Papers.arxiv_2502_01247.IsPolynomialMappingOfDegree`: multivariate polynomial mappings of
  uniform total degree at most `d`.
* `Papers.arxiv_2502_01247.silu`: the Sigmoid Linear Unit `x ↦ x / (1 + exp (-x))`.
* `Papers.arxiv_2502_01247.kanLiuLayer`: the Liu-style KAN layer combining a `SiLU` linear
  branch and a Cox–de Boor B-spline branch of order `d + 1` (degree `d`).

## Main results

* `Papers.arxiv_2502_01247.polynomialInputDegree_polynomialRealize_succ_le` and
  `Papers.arxiv_2502_01247.mlp_polynomial_realization_degree_le`: an MLP with `L` hidden
  polynomial activations of degree at most `d` (`L + 1` affine layers) realizes a polynomial
  mapping of total degree at most `d ^ L`, both symbolically and for every parameter tuple.
* `Papers.arxiv_2502_01247.mlp_polynomial_realization_degree_le_of_pos` and
  `Papers.arxiv_2502_01247.prop_mapping_layer_indexing_counterexample`: the `L`-affine /
  `(L - 1)`-activation variant has sharp bound `d ^ (L - 1)`, together with the `L = 1, d = 0`
  counterexample to the `d ^ L` bound under the `L`-affine indexing.
* `Papers.arxiv_2502_01247.mlp_collapse_three_layer`: 3-layer collapse of any `L`-hidden-layer
  polynomial MLP into an input affine map, a middle polynomial mapping of degree `≤ d ^ L`, and
  an output affine map.
* `Papers.arxiv_2502_01247.mlp_exponential_degree_growth`: exponential degree growth
  `d ^ L → ∞` for `2 ≤ d`, witnessed by an explicit 1D degree-`d` polynomial network realizing
  `t ↦ t ^ (d ^ L)`.
* `Papers.arxiv_2502_01247.monomial_count_restrictTotalDegree`: dimension
  `Nat.choose (d ^ L + n) (d ^ L)` of the space of `n`-variate polynomials of total degree at
  most `d ^ L`.
* `Papers.arxiv_2502_01247.kolmogorov_arnold_representation` and
  `Papers.arxiv_2502_01247.kolmogorov_arnold_representation_unitCube`: unconditional
  Kolmogorov–Arnold representation theorem via `PaperLib`'s Baire-category proof.
-/

public section

namespace Papers.arxiv_2502_01247

open Filter Matrix MvPolynomial
open TauCeti.Neuromanifold

/-! ### 1. Multivariate Polynomial Mappings (Appendix F) -/

/-- A function `F : (Fin n → ℝ) → (Fin m → ℝ)` is a *polynomial mapping* if each coordinate
`x ↦ F x i` is given by evaluating an `n`-variate real polynomial (`appendix:mapping`). -/
def IsPolynomialMapping {n m : ℕ} (F : (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  ∃ P : Fin m → MvPolynomial (Fin n) ℝ, ∀ i x, F x i = MvPolynomial.eval x (P i)

/-- Definitional characterization of `IsPolynomialMapping`. -/
theorem isPolynomialMapping_def {n m : ℕ} (F : (Fin n → ℝ) → (Fin m → ℝ)) :
    IsPolynomialMapping F ↔
      ∃ P : Fin m → MvPolynomial (Fin n) ℝ, ∀ i x, F x i = MvPolynomial.eval x (P i) :=
  Iff.rfl

/-- Explicit multi-index finite-sum form of a polynomial mapping matching the component expansion
`F_i(x) = ∑_{|α| ≤ d_i} c_{i, α} x^α`. -/
theorem isPolynomialMapping_iff_exists_monomial_sum {n m : ℕ}
    (F : (Fin n → ℝ) → (Fin m → ℝ)) :
    IsPolynomialMapping F ↔
      ∀ i : Fin m, ∃ (d : ℕ) (s : Finset (Fin n →₀ ℕ)) (c : (Fin n →₀ ℕ) → ℝ),
        (∀ α ∈ s, α.sum (fun _ k => k) ≤ d) ∧
        ∀ x : Fin n → ℝ, F x i = ∑ α ∈ s, c α * ∏ k : Fin n, x k ^ α k := by
  constructor
  · rintro ⟨P, hP⟩ i
    refine ⟨(P i).totalDegree, (P i).support, (P i).coeff,
      fun α hα => MvPolynomial.le_totalDegree hα, fun x => ?_⟩
    rw [hP i x, MvPolynomial.eval_eq']
  · intro h
    choose d s c hdeg heval using h
    refine ⟨fun i => ∑ α ∈ s i, MvPolynomial.monomial α (c i α), fun i x => ?_⟩
    rw [heval i x, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

/-- A function `F : (Fin n → ℝ) → (Fin m → ℝ)` is a *polynomial mapping of degree at most `d`* if
each coordinate is represented by an `n`-variate polynomial of total degree at most `d`. -/
def IsPolynomialMappingOfDegree {n m : ℕ} (d : ℕ)
    (F : (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  ∃ P : Fin m → MvPolynomial (Fin n) ℝ,
    (∀ i, (P i).totalDegree ≤ d) ∧ ∀ i x, F x i = MvPolynomial.eval x (P i)

/-- Definitional characterization of `IsPolynomialMappingOfDegree`. -/
theorem isPolynomialMappingOfDegree_def {n m : ℕ} (d : ℕ)
    (F : (Fin n → ℝ) → (Fin m → ℝ)) :
    IsPolynomialMappingOfDegree d F ↔
      ∃ P : Fin m → MvPolynomial (Fin n) ℝ,
        (∀ i, (P i).totalDegree ≤ d) ∧ ∀ i x, F x i = MvPolynomial.eval x (P i) :=
  Iff.rfl

/-- Every polynomial mapping of bounded degree is a polynomial mapping. -/
theorem IsPolynomialMappingOfDegree.isPolynomialMapping {n m d : ℕ}
    {F : (Fin n → ℝ) → (Fin m → ℝ)} (hF : IsPolynomialMappingOfDegree d F) :
    IsPolynomialMapping F :=
  let ⟨P, _, hP⟩ := hF
  ⟨P, hP⟩

/-- Monotonicity of `IsPolynomialMappingOfDegree` in the degree bound. -/
theorem IsPolynomialMappingOfDegree.mono {n m d d' : ℕ} {F : (Fin n → ℝ) → (Fin m → ℝ)}
    (hdd' : d ≤ d') (hF : IsPolynomialMappingOfDegree d F) :
    IsPolynomialMappingOfDegree d' F :=
  let ⟨P, hdeg, hP⟩ := hF
  ⟨P, fun i => (hdeg i).trans hdd', hP⟩

/-- The identity map on `Fin n → ℝ` is a polynomial mapping of degree at most `1`. -/
theorem isPolynomialMappingOfDegree_id (n : ℕ) :
    IsPolynomialMappingOfDegree 1 (id : (Fin n → ℝ) → (Fin n → ℝ)) := by
  refine ⟨fun i => MvPolynomial.X i, fun i => ?_, fun i x => by simp⟩
  exact (MvPolynomial.totalDegree_X i).le

/-- An affine map `x ↦ W *ᵥ x + b` is a polynomial mapping of degree at most `1`. -/
theorem isPolynomialMappingOfDegree_affine {n m : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    IsPolynomialMappingOfDegree 1 (fun x => W *ᵥ x + b) := by
  refine ⟨fun i => (∑ j, MvPolynomial.C (W i j) * MvPolynomial.X j) + MvPolynomial.C (b i),
    fun i => ?_, fun i x => ?_⟩
  · refine (MvPolynomial.totalDegree_add _ _).trans ?_
    rw [MvPolynomial.totalDegree_C]
    refine max_le ?_ (Nat.zero_le _)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_X j).le)
  · simp [Matrix.mulVec, dotProduct]

private theorem totalDegree_aeval_mv_le {σ R K : Type*} [CommSemiring R] [CommSemiring K]
    [Algebra K R] (g : MvPolynomial σ R) (q : Polynomial K) :
    (Polynomial.aeval g q).totalDegree ≤ q.natDegree * g.totalDegree := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  have hk_le : k ≤ q.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
  have h1 : (algebraMap K (MvPolynomial σ R) (q.coeff k) * g ^ k).totalDegree ≤
      (algebraMap K (MvPolynomial σ R) (q.coeff k)).totalDegree + (g ^ k).totalDegree :=
    MvPolynomial.totalDegree_mul _ _
  have h2 : (algebraMap K (MvPolynomial σ R) (q.coeff k)).totalDegree = 0 := by
    change (MvPolynomial.C (algebraMap K R (q.coeff k))).totalDegree = 0
    exact MvPolynomial.totalDegree_C _
  have h3 : (g ^ k).totalDegree ≤ k * g.totalDegree := MvPolynomial.totalDegree_pow _ _
  exact h1.trans (by rw [h2, zero_add]; exact h3.trans (Nat.mul_le_mul_right _ hk_le))

private theorem isPolynomialMappingOfDegree_comp_affine_poly {n m k deg_p deg_F : ℕ}
    {F : (Fin n → ℝ) → (Fin m → ℝ)} (hF : IsPolynomialMappingOfDegree deg_F F)
    (W : Matrix (Fin k) (Fin m) ℝ) (b : Fin k → ℝ)
    (p : Fin k → Polynomial ℝ) (hp : ∀ o, (p o).natDegree ≤ deg_p) :
    IsPolynomialMappingOfDegree (deg_p * deg_F)
      (fun x => fun o => (p o).eval ((W *ᵥ F x + b) o)) := by
  obtain ⟨P, hP_deg, hP_eval⟩ := hF
  let aff : Fin k → MvPolynomial (Fin n) ℝ :=
    fun o => (∑ j, MvPolynomial.C (W o j) * P j) + MvPolynomial.C (b o)
  have haff_deg : ∀ o, (aff o).totalDegree ≤ deg_F := fun o => by
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    rw [MvPolynomial.totalDegree_C]
    refine max_le ?_ (Nat.zero_le _)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact hP_deg j)
  refine ⟨fun o => Polynomial.aeval (aff o) (p o), fun o => ?_, fun o x => ?_⟩
  · exact (totalDegree_aeval_mv_le (aff o) (p o)).trans
      (Nat.mul_le_mul (hp o) (haff_deg o))
  · simp [aff, hP_eval, Matrix.mulVec, dotProduct]

/-! ### 2. Degree Bound for Deep Polynomial MLPs (`prop:mapping`) -/

private noncomputable def separateVars {K W X : Type*} [CommSemiring K] :
    MvPolynomial (W ⊕ X) K →ₐ[K] MvPolynomial X (MvPolynomial W K) :=
  (MvPolynomial.sumAlgEquiv K X W).toAlgHom.comp (MvPolynomial.rename Sum.swap)

private theorem separateVars_apply {K W X : Type*} [CommSemiring K]
    (P : MvPolynomial (W ⊕ X) K) :
    separateVars P = MvPolynomial.sumAlgEquiv K X W (MvPolynomial.rename Sum.swap P) := rfl

private theorem inputPolynomial_eq_separateVars {K W X J : Type*} [CommSemiring K]
    (P : J → MvPolynomial (W ⊕ X) K) (j : J) :
    inputPolynomial P j = separateVars (P j) := by
  rw [inputPolynomial_def, separateVars_apply]

private theorem separateVars_X_inl {K W X : Type*} [CommSemiring K] (w : W) :
    separateVars (MvPolynomial.X (Sum.inl w) : MvPolynomial (W ⊕ X) K) =
      MvPolynomial.C (MvPolynomial.X w) := by
  simp [separateVars_apply]

private theorem separateVars_X_inr {K W X : Type*} [CommSemiring K] (x : X) :
    separateVars (MvPolynomial.X (Sum.inr x) : MvPolynomial (W ⊕ X) K) =
      MvPolynomial.X x := by
  simp [separateVars_apply]

private theorem totalDegree_inputPolynomial_polynomialPrefix_le {K : Type*} [CommSemiring K]
    {L : ℕ} (A : MLPSpec K L) (q : Fin (L - 1) → Polynomial K) {d : ℕ}
    (hq : ∀ j, (q j).natDegree ≤ d) (i : Fin (L + 1)) (o : Fin (A.width i)) :
    (inputPolynomial (A.polynomialPrefix q i) o).totalDegree ≤
      if i.val < L then d ^ i.val else d ^ (L - 1) := by
  induction i using Fin.induction with
  | zero =>
    rw [MLPSpec.polynomialPrefix_zero, inputPolynomial_eq_separateVars, separateVars_X_inr]
    have hX : (MvPolynomial.X o : MvPolynomial (Fin (A.width 0))
        (MvPolynomial A.ParameterIndex K)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_monomial_le (Finsupp.single o 1)
        (1 : MvPolynomial A.ParameterIndex K)).trans (by simp)
    by_cases hL : 0 < L
    · simpa [hL] using hX
    · have hL0 : L = 0 := Nat.eq_zero_of_not_pos hL
      simpa [hL, hL0] using hX
  | succ i ih =>
    let g : MvPolynomial (Fin (A.width 0)) (MvPolynomial A.ParameterIndex K) :=
      (∑ j, MvPolynomial.C (MvPolynomial.X ⟨i, Sum.inl (o, j)⟩) *
          inputPolynomial (A.polynomialPrefix q i.castSucc) j) +
        MvPolynomial.C (MvPolynomial.X ⟨i, Sum.inr o⟩)
    have hsep : inputPolynomial (A.polynomialPrefix q i.succ) o =
        Polynomial.aeval g (MLPSpec.layerPolynomial q i) := by
      rw [inputPolynomial_eq_separateVars, MLPSpec.polynomialPrefix_succ,
        ← Polynomial.aeval_algHom_apply]
      congr 1
      simp only [g, map_add, map_sum, map_mul, separateVars_X_inl, inputPolynomial_eq_separateVars]
    rw [hsep]
    have hinner : g.totalDegree ≤ d ^ i.val := by
      refine (MvPolynomial.totalDegree_add _ _).trans ?_
      rw [MvPolynomial.totalDegree_C]
      refine max_le ?_ (Nat.zero_le _)
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      have hij := ih j
      have hi_lt : i.val < L := i.isLt
      simp only [Fin.val_castSucc, hi_lt, ↓reduceIte] at hij
      exact hij
    by_cases hlt : i.val + 1 < L
    · have hi_succ_lt : i.succ.val < L := by simp [hlt]
      rw [MLPSpec.layerPolynomial_of_lt q i hlt]
      split_ifs
      refine (totalDegree_aeval_mv_le g _).trans ?_
      have hmul : (q ⟨i.val, by omega⟩).natDegree * g.totalDegree ≤ d * d ^ i.val :=
        Nat.mul_le_mul (hq ⟨i.val, by omega⟩) hinner
      simpa [pow_succ'] using hmul
    · have heq : i.val + 1 = L := by omega
      have hnot : ¬ (i.succ.val < L) := by simp [heq]
      rw [MLPSpec.layerPolynomial_of_val_add_one_eq q i heq]
      split_ifs
      refine (totalDegree_aeval_mv_le g _).trans ?_
      refine (Nat.mul_le_mul_right _ Polynomial.natDegree_X_le).trans ?_
      rw [one_mul]
      refine hinner.trans ?_
      have hi_eq : i.val = L - 1 := by omega
      rw [hi_eq]

/-- Symbolic uniform input-degree bound for any depth-`L` MLP (`L` affine layers and `L - 1`
hidden polynomial activations of degree at most `d`): `polynomialInputDegree ≤ d ^ (L - 1)`. -/
theorem polynomialInputDegree_polynomialRealize_le {K : Type*} [CommSemiring K] {L d : ℕ}
    (A : MLPSpec K L) (q : Fin (L - 1) → Polynomial K) (hq : ∀ j, (q j).natDegree ≤ d) :
    polynomialInputDegree (A.polynomialRealize q) ≤ d ^ (L - 1) := by
  rw [MLPSpec.polynomialRealize_def, polynomialInputDegree_le_iff]
  intro o
  have h := totalDegree_inputPolynomial_polynomialPrefix_le A q hq (Fin.last L) o
  have hnot : ¬ ((Fin.last L : Fin (L + 1)).val < L) := by simp
  simpa [hnot] using h

/-- Symbolic uniform input-degree bound for an MLP with `L` hidden polynomial activations of
degree at most `d` (`L + 1` affine layers, matching the proof convention at
`iclr2026_conference.tex:1063` of `appendix:mapping`): `polynomialInputDegree ≤ d ^ L`. -/
theorem polynomialInputDegree_polynomialRealize_succ_le {K : Type*} [CommSemiring K] {L d : ℕ}
    (A : MLPSpec K (L + 1)) (q : Fin L → Polynomial K) (hq : ∀ j, (q j).natDegree ≤ d) :
    polynomialInputDegree (A.polynomialRealize q) ≤ d ^ L := by
  simpa using polynomialInputDegree_polynomialRealize_le A q hq

/-- `L`-affine / `(L - 1)`-activation variant of `prop:mapping` (`iclr2026_conference.tex:1049`)
for `1 ≤ L`: the realized map is a polynomial mapping of degree at most `d ^ (L - 1)`. -/
theorem mlp_polynomial_realization_degree_le_of_pos {L d : ℕ} {width : Fin (L + 1) → ℕ}
    {p : Fin (L - 1) → Polynomial ℝ} (hp : ∀ j : Fin (L - 1), (p j).natDegree ≤ d)
    (θ : (MLPSpec.polynomial width p : MLPSpec ℝ L).Parameters) :
    IsPolynomialMappingOfDegree (d ^ (L - 1))
      ((MLPSpec.polynomial width p : MLPSpec ℝ L).realize θ) := by
  let A : MLPSpec ℝ L := MLPSpec.polynomial width p
  have hsym := polynomialInputDegree_polynomialRealize_le A p hp
  let v : A.ParameterIndex → ℝ := A.parameterEquiv.symm θ
  refine ⟨fun o => MvPolynomial.map (MvPolynomial.eval v)
      (inputPolynomial (A.polynomialRealize p) o),
    fun o => (totalDegree_map_inputPolynomial_le (A.polynomialRealize p) v o).trans hsym,
    fun o x => ?_⟩
  have hreal := congrFun (congrFun (A.polynomialRealization_polynomialRealize (q := p)
    fun j t => by simp [A]) v) x
  have hcoord := congrFun hreal o
  rw [Function.comp_apply, Equiv.apply_symm_apply] at hcoord
  rw [← hcoord, ← eval₂_inputPolynomial, MvPolynomial.eval_map]

/-- **Proposition (`prop:mapping`, `iclr2026_conference.tex:1054-1057`)**: An MLP with `L` hidden
degree-`≤ d` activations (`L + 1` affine layers, base `W₁ σ(W₀ x + b₀) + b₁` at
`iclr2026_conference.tex:1063`) realizes a polynomial mapping of degree at most `d ^ L`. -/
theorem mlp_polynomial_realization_degree_le {L d : ℕ} {width : Fin (L + 2) → ℕ}
    {p : Fin L → Polynomial ℝ} (hp : ∀ j : Fin L, (p j).natDegree ≤ d)
    (θ : (MLPSpec.polynomial width p : MLPSpec ℝ (L + 1)).Parameters) :
    IsPolynomialMappingOfDegree (d ^ L)
      ((MLPSpec.polynomial width p : MLPSpec ℝ (L + 1)).realize θ) := by
  simpa using mlp_polynomial_realization_degree_le_of_pos (L := L + 1) hp θ

/-- If `1 ≤ d` or `2 ≤ L`, the sharp bound `d ^ (L - 1)` under the `L`-affine-layer indexing
also implies the stated bound `d ^ L`. -/
theorem mlp_polynomial_realization_degree_le_of_pos_bound {L d : ℕ} {width : Fin (L + 1) → ℕ}
    {p : Fin (L - 1) → Polynomial ℝ} (hp : ∀ j : Fin (L - 1), (p j).natDegree ≤ d)
    (hbound : 1 ≤ d ∨ 2 ≤ L)
    (θ : (MLPSpec.polynomial width p : MLPSpec ℝ L).Parameters) :
    IsPolynomialMappingOfDegree (d ^ L)
      ((MLPSpec.polynomial width p : MLPSpec ℝ L).realize θ) := by
  refine (mlp_polynomial_realization_degree_le_of_pos hp θ).mono ?_
  rcases hbound with hd | hL
  · exact Nat.pow_le_pow_right hd (Nat.sub_le L 1)
  · by_cases hd0 : d = 0
    · subst hd0
      rw [zero_pow (by omega), zero_pow (by omega)]
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hd0) (Nat.sub_le L 1)

/-- Counterexample for `L = 1, d = 0` under the `L`-affine-layer indexing
(`iclr2026_conference.tex:1049`): with positive widths `1`, `0` hidden activations (vacuously of
degree `≤ 0`), and `W₁ = 1, b₁ = 0`, the network realizes `x ↦ x`, which has total degree
`1 > 0 ^ 1 = 0`. (The proof at `iclr2026_conference.tex:1063` implicitly shifts to `L + 1` affine
layers and `L` activations.) -/
theorem prop_mapping_layer_indexing_counterexample :
    let width : Fin 2 → ℕ := fun _ => 1
    let p : Fin (1 - 1) → Polynomial ℝ := Fin.elim0
    let A : MLPSpec ℝ 1 := MLPSpec.polynomial width p
    let θ : A.Parameters := fun _ => (Matrix.of fun _ _ => (1 : ℝ), 0)
    (∀ i, 0 < A.width i) ∧ (∀ j, (p j).natDegree ≤ 0) ∧
      ¬ IsPolynomialMappingOfDegree (0 ^ 1) (A.realize θ) := by
  intro width p A θ
  refine ⟨fun _ => Nat.one_pos, fun j => Fin.elim0 j, ?_⟩
  rintro ⟨P, hdeg, heval⟩
  let o0 : Fin (A.width (Fin.last 1)) := ⟨0, by simp [A, width]⟩
  let j0 : Fin (A.width 0) := ⟨0, by simp [A, width]⟩
  have hdeg0 : (P o0).totalDegree ≤ 0 := by simpa using hdeg o0
  have hP0 : P o0 = MvPolynomial.C ((P o0).coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hdeg0)
  have hev : ∀ x : Fin (A.width 0) → ℝ, x j0 = MvPolynomial.eval x (P o0) := fun x => by
    have h0 := heval o0 x
    rw [← h0, MLPSpec.realize_depth_one]
    simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, θ,
      Matrix.of_apply, one_mul]
    have hsub : ∀ j : Fin (A.width 0), j = j0 := fun j => by
      have hj : j.val < 1 := j.isLt
      have hj0 : j0.val = 0 := rfl
      exact Fin.ext (by omega)
    exact (Finset.sum_eq_single_of_mem j0 (Finset.mem_univ j0)
      fun j _ hne => absurd (hsub j) hne).symm
  have h0 : (0 : ℝ) = (P o0).coeff 0 := by
    have h := hev (fun _ => 0); rw [hP0, MvPolynomial.eval_C] at h; exact h
  have h1 : (1 : ℝ) = (P o0).coeff 0 := by
    have h := hev (fun _ => 1); rw [hP0, MvPolynomial.eval_C] at h; exact h
  linarith

/-! ### 3. Three-Layer Collapse, Exponential Growth, and Monomial Count (Appendix F) -/

private noncomputable def mlpHiddenCore {L' : ℕ} (A : MLPSpec ℝ (L' + 2))
    (p : Fin (L' + 1) → Polynomial ℝ) (θ : A.Parameters) (y : Fin (A.width 1) → ℝ) :
    (k : Fin (L' + 1)) → Fin (A.width k.succ.castSucc) → ℝ :=
  Fin.induction (fun j => (p 0).eval (y j)) fun k h o =>
    (p k.succ).eval (((θ k.succ.castSucc).1 *ᵥ h + (θ k.succ.castSucc).2) o)

private theorem mlpHiddenCore_zero {L' : ℕ} (A : MLPSpec ℝ (L' + 2))
    (p : Fin (L' + 1) → Polynomial ℝ) (θ : A.Parameters) (y : Fin (A.width 1) → ℝ) :
    mlpHiddenCore A p θ y 0 = fun j => (p 0).eval (y j) :=
  Fin.induction_zero ..

private theorem mlpHiddenCore_succ {L' : ℕ} (A : MLPSpec ℝ (L' + 2))
    (p : Fin (L' + 1) → Polynomial ℝ) (θ : A.Parameters)
    (y : Fin (A.width 1) → ℝ) (k : Fin L') :
    mlpHiddenCore A p θ y k.succ =
      fun o => (p k.succ).eval (((θ k.succ.castSucc).1 *ᵥ mlpHiddenCore A p θ y k.castSucc +
        (θ k.succ.castSucc).2) o) :=
  Fin.induction_succ ..

private theorem mlpHiddenCore_eq_evalPrefix {L' : ℕ} {width : Fin (L' + 3) → ℕ}
    (p : Fin (L' + 1) → Polynomial ℝ)
    (θ : (MLPSpec.polynomial width p : MLPSpec ℝ (L' + 2)).Parameters)
    (x : Fin ((MLPSpec.polynomial width p : MLPSpec ℝ (L' + 2)).width 0) → ℝ)
    (k : Fin (L' + 1)) :
    mlpHiddenCore (MLPSpec.polynomial width p) p θ ((θ 0).1 *ᵥ x + (θ 0).2) k =
      (MLPSpec.polynomial width p : MLPSpec ℝ (L' + 2)).evalPrefix θ x k.succ.castSucc := by
  let A : MLPSpec ℝ (L' + 2) := MLPSpec.polynomial width p
  induction k using Fin.induction with
  | zero =>
    rw [mlpHiddenCore_zero A p θ ((θ 0).1 *ᵥ x + (θ 0).2)]
    have hpref : A.evalPrefix θ x (0 : Fin (L' + 2)).succ =
        fun j => (p 0).eval (((θ 0).1 *ᵥ x + (θ 0).2) j) := by
      rw [MLPSpec.evalPrefix_succ]
      funext j
      have hact : A.layerActivation 0 = fun t => (p 0).eval t := by
        change A.layerActivation (0 : Fin (L' + 1)).castSucc = _
        rw [MLPSpec.layerActivation_castSucc]; rfl
      have hzero : A.evalPrefix θ x (Fin.castSucc 0) = x := MLPSpec.evalPrefix_zero A θ x
      rw [hact, hzero]
      rfl
    exact hpref.symm
  | succ k ih =>
    rw [mlpHiddenCore_succ A p θ ((θ 0).1 *ᵥ x + (θ 0).2) k, ih]
    have hpref : A.evalPrefix θ x k.succ.castSucc.succ =
        fun o => (p k.succ).eval (((θ k.succ.castSucc).1 *ᵥ
          A.evalPrefix θ x k.succ.castSucc.castSucc + (θ k.succ.castSucc).2) o) := by
      rw [MLPSpec.evalPrefix_succ]
      funext o
      have hact : A.layerActivation k.succ.castSucc = fun t => (p k.succ).eval t := by
        rw [MLPSpec.layerActivation_castSucc]; rfl
      rw [hact]; rfl
    exact hpref.symm

private theorem isPolynomialMappingOfDegree_mlpHiddenCore {L' d : ℕ}
    (A : MLPSpec ℝ (L' + 2)) {p : Fin (L' + 1) → Polynomial ℝ}
    (hp : ∀ j, (p j).natDegree ≤ d) (θ : A.Parameters) (k : Fin (L' + 1)) :
    IsPolynomialMappingOfDegree (d ^ (k.val + 1)) (fun y => mlpHiddenCore A p θ y k) := by
  induction k using Fin.induction with
  | zero =>
    have h1 := isPolynomialMappingOfDegree_comp_affine_poly
      (isPolynomialMappingOfDegree_id (A.width 1))
      (1 : Matrix (Fin (A.width 1)) (Fin (A.width 1)) ℝ) 0
      (fun _ => p 0) (fun _ => hp 0)
    have heq : (fun y => mlpHiddenCore A p θ y 0) =
        fun y => fun o => (p 0).eval
          (((1 : Matrix (Fin (A.width 1)) (Fin (A.width 1)) ℝ) *ᵥ id y + 0) o) := by
      funext y o
      rw [mlpHiddenCore_zero]
      simp
    rw [heq]
    simpa [pow_one, mul_one] using h1
  | succ k ih =>
    have h1 := isPolynomialMappingOfDegree_comp_affine_poly ih
      (θ k.succ.castSucc).1 (θ k.succ.castSucc).2 (fun _ => p k.succ) (fun _ => hp k.succ)
    have heq : (fun y => mlpHiddenCore A p θ y k.succ) =
        fun y => fun o => (p k.succ).eval
          (((θ k.succ.castSucc).1 *ᵥ mlpHiddenCore A p θ y k.castSucc +
            (θ k.succ.castSucc).2) o) := by
      funext y o
      rw [mlpHiddenCore_succ]
    rw [heq]
    have hpow : d * d ^ ((k.castSucc : Fin (L' + 1)).val + 1) = d ^ (k.succ.val + 1) := by
      simp [pow_succ']
    rwa [hpow] at h1

/-- **Three-layer collapse (`prop:mapping`, second sentence,
`iclr2026_conference.tex:1054-1057`)** for `L + 1` hidden layers (`L + 2` affine layers):
`A.realize θ` factors through the actual input affine layer `θ 0`, a polynomial middle mapping of
degree at most `d ^ (L + 1)`, and the actual output affine layer `θ (Fin.last (L + 1))`. -/
theorem mlp_collapse_three_layer_succ {L d : ℕ} {width : Fin (L + 3) → ℕ}
    {p : Fin (L + 1) → Polynomial ℝ} (hp : ∀ j : Fin (L + 1), (p j).natDegree ≤ d)
    (θ : (MLPSpec.polynomial width p : MLPSpec ℝ (L + 2)).Parameters) :
    ∃ M : (Fin (width 1) → ℝ) → (Fin (width (Fin.last (L + 1)).castSucc) → ℝ),
      IsPolynomialMappingOfDegree (d ^ (L + 1)) M ∧
      (MLPSpec.polynomial width p : MLPSpec ℝ (L + 2)).realize θ =
        (fun z => (θ (Fin.last (L + 1))).1 *ᵥ z + (θ (Fin.last (L + 1))).2) ∘
          M ∘ (fun x => (θ 0).1 *ᵥ x + (θ 0).2) := by
  let A : MLPSpec ℝ (L + 2) := MLPSpec.polynomial width p
  refine ⟨fun y => mlpHiddenCore A p θ y (Fin.last L), ?_, ?_⟩
  · have hdeg := isPolynomialMappingOfDegree_mlpHiddenCore A hp θ (Fin.last L)
    rw [show (Fin.last L : Fin (L + 1)).val + 1 = L + 1 by simp] at hdeg
    exact hdeg
  · funext x
    have heq := congrArg (fun v => (θ (Fin.last (L + 1))).1 *ᵥ v + (θ (Fin.last (L + 1))).2)
      (mlpHiddenCore_eq_evalPrefix p θ x (Fin.last L))
    have hreal : A.realize θ x =
        (θ (Fin.last (L + 1))).1 *ᵥ A.evalPrefix θ x (Fin.last L).succ.castSucc +
          (θ (Fin.last (L + 1))).2 :=
      MLPSpec.realize_succ A θ x
    exact hreal.trans heq.symm

/-- **Three-layer collapse (`prop:mapping`, `iclr2026_conference.tex:1054-1057`)**: any
`L`-hidden-layer polynomial MLP of degree `≤ d` collapses into a 3-layer network with middle
polynomial mapping of degree at most `d ^ L`. -/
theorem mlp_collapse_three_layer {L d : ℕ} {width : Fin (L + 2) → ℕ}
    {p : Fin L → Polynomial ℝ} (hp : ∀ j : Fin L, (p j).natDegree ≤ d)
    (θ : (MLPSpec.polynomial width p : MLPSpec ℝ (L + 1)).Parameters) :
    ∃ (k₁ k₂ : ℕ)
      (W_in : Matrix (Fin k₁) (Fin (width 0)) ℝ) (b_in : Fin k₁ → ℝ)
      (M : (Fin k₁ → ℝ) → (Fin k₂ → ℝ))
      (W_out : Matrix (Fin (width (Fin.last (L + 1)))) (Fin k₂) ℝ)
      (b_out : Fin (width (Fin.last (L + 1))) → ℝ),
      IsPolynomialMappingOfDegree (d ^ L) M ∧
      (MLPSpec.polynomial width p : MLPSpec ℝ (L + 1)).realize θ =
        (fun z => W_out *ᵥ z + b_out) ∘ M ∘ (fun x => W_in *ᵥ x + b_in) := by
  cases L with
  | zero =>
    refine ⟨width 0, width 0, 1, 0, id, (θ 0).1, (θ 0).2,
      isPolynomialMappingOfDegree_id (width 0), ?_⟩
    funext x
    simp [MLPSpec.realize_depth_one]
    rfl
  | succ L' =>
    obtain ⟨M, hM, heq⟩ := mlp_collapse_three_layer_succ hp θ
    exact ⟨width 1, width (Fin.last (L' + 1)).castSucc, (θ 0).1, (θ 0).2, M,
      (θ (Fin.last (L' + 1))).1, (θ (Fin.last (L' + 1))).2, hM, heq⟩

/-- Explicit 1-dimensional `L`-hidden-layer monomial MLP of degree `d` realizing `t ↦ t ^ (d ^ L)`
on unit-weight, zero-bias parameters. -/
theorem mlp_monomial_1d_realize (d L : ℕ) (t : ℝ)
    (o : Fin ((MLPSpec.polynomial (fun _ : Fin (L + 2) => 1)
      (fun _ : Fin L => Polynomial.X ^ d) : MLPSpec ℝ (L + 1)).width (Fin.last (L + 1)))) :
    (MLPSpec.polynomial (fun _ : Fin (L + 2) => 1)
      (fun _ : Fin L => Polynomial.X ^ d) : MLPSpec ℝ (L + 1)).realize
      (fun _ => (Matrix.of fun _ _ => 1, 0)) (fun _ => t) o = t ^ (d ^ L) := by
  let A : MLPSpec ℝ (L + 1) :=
    MLPSpec.polynomial (fun _ : Fin (L + 2) => 1) (fun _ : Fin L => Polynomial.X ^ d)
  let θ : A.Parameters := fun _ => (Matrix.of fun _ _ => 1, 0)
  have hmulVec_one : ∀ {k₁ k₂ : Fin (L + 2)} (_h1 : A.width k₁ = 1)
      (v : Fin (A.width k₁) → ℝ) (i : Fin (A.width k₂)) (c : ℝ)
      (_hv : ∀ j, v j = c), ((Matrix.of fun _ _ => (1 : ℝ)) *ᵥ v) i = c := by
    intro k₁ k₂ h1 v i c hv
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul]
    let j0 : Fin (A.width k₁) := ⟨0, by omega⟩
    have hsub : ∀ j : Fin (A.width k₁), j = j0 := fun j => Fin.ext (by omega)
    rw [Finset.sum_eq_single_of_mem j0 (Finset.mem_univ j0) fun j _ hne => absurd (hsub j) hne]
    exact hv j0
  have hpref : ∀ (i : Fin (L + 2)), i.val ≤ L →
      ∀ j : Fin (A.width i), A.evalPrefix θ (fun _ => t) i j = t ^ (d ^ i.val) := by
    intro i hi
    induction i using Fin.induction with
    | zero => intro j; simp [A]
    | succ i ih =>
      intro j
      have hi' : i.val < L := by simp only [Fin.val_succ] at hi; omega
      have ih' := ih (by simp only [Fin.val_castSucc]; omega)
      let i' : Fin L := ⟨i.val, hi'⟩
      have hact : A.layerActivation i'.castSucc =
          fun u => (Polynomial.X ^ d : Polynomial ℝ).eval u := by
        rw [MLPSpec.layerActivation_castSucc]; rfl
      have hsuc := MLPSpec.evalPrefix_succ A θ (fun _ => t) i'.castSucc
      change (A.evalPrefix θ (fun _ => t) i'.castSucc.succ) j = t ^ (d ^ i.succ.val)
      rw [hsuc, hact]
      dsimp only
      have hicast : A.evalPrefix θ (fun _ => t) i'.castSucc.castSucc =
          A.evalPrefix θ (fun _ => t) i.castSucc := rfl
      have hmul : ((θ i'.castSucc).1 *ᵥ A.evalPrefix θ (fun _ => t) i'.castSucc.castSucc) j +
          (θ i'.castSucc).2 j = t ^ (d ^ i.val) := by
        rw [hicast]
        change ((Matrix.of fun _ _ => (1 : ℝ)) *ᵥ A.evalPrefix θ (fun _ => t) i.castSucc) j + 0 =
          t ^ (d ^ i.val)
        rw [add_zero]
        exact hmulVec_one (by simp [A]) _ j (t ^ (d ^ i.val)) ih'
      rw [hmul, Polynomial.eval_X_pow, ← pow_mul, ← pow_succ]; rfl
  rw [MLPSpec.realize_succ]
  have hlast := hpref (Fin.last L).castSucc (by simp)
  change ((Matrix.of fun _ _ => (1 : ℝ)) *ᵥ
      A.evalPrefix θ (fun _ => t) (Fin.last L).castSucc) o + 0 = t ^ (d ^ L)
  rw [add_zero]
  exact hmulVec_one (by simp [A]) _ o (t ^ (d ^ L)) hlast

/-- Over `ℝ`, any multivariate polynomial representing the 1-dimensional `L`-hidden-layer monomial
MLP `t ↦ t ^ (d ^ L)` has exact total degree `d ^ L`. -/
theorem mlp_monomial_1d_totalDegree (d L : ℕ) (P : MvPolynomial (Fin 1) ℝ)
    (o : Fin ((MLPSpec.polynomial (fun _ : Fin (L + 2) => 1)
      (fun _ : Fin L => Polynomial.X ^ d) : MLPSpec ℝ (L + 1)).width (Fin.last (L + 1))))
    (hP : ∀ x : Fin 1 → ℝ,
      (MLPSpec.polynomial (fun _ : Fin (L + 2) => 1)
        (fun _ : Fin L => Polynomial.X ^ d) : MLPSpec ℝ (L + 1)).realize
        (fun _ => (Matrix.of fun _ _ => 1, 0)) (fun _ => x 0) o = MvPolynomial.eval x P) :
    P.totalDegree = d ^ L := by
  have heq : P = (MvPolynomial.X (0 : Fin 1)) ^ (d ^ L) := by
    apply MvPolynomial.funext
    intro x
    rw [← hP x, mlp_monomial_1d_realize d L (x 0) o]
    simp
  rw [heq, MvPolynomial.totalDegree_X_pow]

/-- **Corollary (`iclr2026_conference.tex:1074-1076`)**: For `2 ≤ d`, the maximal degree `d ^ L`
grows exponentially (`Tendsto (fun L => (d : ℝ) ^ L) atTop atTop`), witnessed for every `L` by
an explicit 1-dimensional network. -/
theorem mlp_exponential_degree_growth {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto (fun L : ℕ => (d : ℝ) ^ L) Filter.atTop Filter.atTop ∧
      ∀ L : ℕ, ∃ (p : Fin L → Polynomial ℝ)
        (θ : (MLPSpec.polynomial (fun _ : Fin (L + 2) => 1) p :
          MLPSpec ℝ (L + 1)).Parameters),
        (∀ j, (p j).natDegree ≤ d) ∧
        (∀ (t : ℝ) (o), (MLPSpec.polynomial (fun _ : Fin (L + 2) => 1) p :
          MLPSpec ℝ (L + 1)).realize θ (fun _ => t) o = t ^ (d ^ L)) ∧
        (MvPolynomial.X (0 : Fin 1) ^ (d ^ L) : MvPolynomial (Fin 1) ℝ).totalDegree = d ^ L := by
  refine ⟨tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (by omega : 1 < d)), fun L => ?_⟩
  refine ⟨fun _ => Polynomial.X ^ d, fun _ => (Matrix.of fun _ _ => 1, 0),
    fun _ => Polynomial.natDegree_X_pow_le d,
    fun t o => mlp_monomial_1d_realize d L t o,
    MvPolynomial.totalDegree_X_pow _ _⟩

/-- **Remark (`iclr2026_conference.tex:1078-1080`)**: Dimension of `n`-variate polynomials of
total degree ≤ `d ^ L` (number of monomial terms) is `Nat.choose (d ^ L + n) (d ^ L)`. -/
theorem monomial_count_restrictTotalDegree (n d L : ℕ) :
    Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin n) ℝ (d ^ L)) =
      (d ^ L + n).choose (d ^ L) := by
  rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin, Nat.choose_symm_add]

/-! ### 4. Kolmogorov–Arnold Representation Theorem and KAN Layer (Appendix J) -/

/-- **Kolmogorov–Arnold Representation Theorem (`thm:KART`, `eq:KART`,
`iclr2026_conference.tex:1357-1365`)**: For every dimension `n : ℕ`, there exist `(2 * n + 1) * n`
universal continuous inner functions `ψ : Fin (2 * n + 1) → Fin n → C(unitInterval, ℝ)`
(independent of `f`) such that every continuous function `f : C(Fin n → unitInterval, ℝ)` is
represented as `f x = ∑ q, Φ q (∑ p, ψ q p (x p))` with continuous outer functions
`Φ : Fin (2 * n + 1) → C(ℝ, ℝ)`. Proved unconditionally under standard Lean axioms. -/
theorem kolmogorov_arnold_representation (n : ℕ) :
    ∃ ψ : Fin (2 * n + 1) → Fin n → C(unitInterval, ℝ),
      ∀ f : C(Fin n → unitInterval, ℝ),
        ∃ Φ : Fin (2 * n + 1) → C(ℝ, ℝ),
          ∀ x : Fin n → unitInterval,
            f x = ∑ q : Fin (2 * n + 1), Φ q (∑ p : Fin n, ψ q p (x p)) := by
  obtain ⟨ψ, _, hψ⟩ := ContinuousMap.exists_universal_inner_kolmogorovSuperposition n
  refine ⟨ψ, fun f => ?_⟩
  obtain ⟨Φ, hf⟩ := hψ f
  refine ⟨Φ, fun x => ?_⟩
  have hx := congrArg (fun g : C(Fin n → unitInterval, ℝ) => g x) hf
  simpa [ContinuousMap.kolmogorovSuperposition_apply] using hx

/-- Real-domain Kolmogorov–Arnold representation on the unit cube `[0, 1]^n ⊆ Fin n → ℝ` for any
function `f : (Fin n → ℝ) → ℝ` continuous on `[0, 1]^n`. -/
theorem kolmogorov_arnold_representation_unitCube {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f {x : Fin n → ℝ | ∀ p, x p ∈ Set.Icc (0 : ℝ) 1}) :
    ∃ (Φ : Fin (2 * n + 1) → ℝ → ℝ) (ψ : Fin (2 * n + 1) → Fin n → ℝ → ℝ),
      (∀ q, Continuous (Φ q)) ∧ (∀ q p, Continuous (ψ q p)) ∧
      ∀ x : Fin n → ℝ, (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) →
        f x = ∑ q : Fin (2 * n + 1), Φ q (∑ p : Fin n, ψ q p (x p)) := by
  obtain ⟨Φ, ψ, hΦ, hψ, hfeq⟩ := ContinuousMap.exists_kolmogorovEval_eq_on_unitCube hf
  refine ⟨Φ, ψ, hΦ, hψ, fun x hx => ?_⟩
  simpa [ContinuousMap.kolmogorovEval_apply] using hfeq x hx

/-- Sigmoid Linear Unit `SiLU(x) = x / (1 + exp (-x))` (`iclr2026_conference.tex:1398-1402`). -/
noncomputable abbrev silu (x : ℝ) : ℝ := Real.silu x

/-- Definitional formula for `silu`. -/
theorem silu_def : silu = fun x => x / (1 + Real.exp (-x)) := funext Real.silu_eq_div

/-- Pointwise evaluation of `silu`. -/
theorem silu_apply (x : ℝ) : silu x = x / (1 + Real.exp (-x)) := Real.silu_eq_div x

/-- `silu 0 = 0`. -/
theorem silu_zero : silu 0 = 0 := Real.silu_zero

/-- `silu` is continuous on `ℝ`. -/
theorem continuous_silu : Continuous silu := Real.continuous_silu

/-- Liu-style KAN layer (`iclr2026_conference.tex:1398-1402`): `SiLU` branch `W_b *ᵥ silu(x)` +
Cox–de Boor B-spline branch `W_s *ᵥ (∑ i, c_i B_i(x))` of order `d + 1` (degree `d`). -/
noncomputable def kanLiuLayer {n m d : ℕ} (knots : ℕ → ℝ)
    (W_b W_s : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin n → Fin (d + 1) → ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  W_b *ᵥ (fun j => silu (x j)) +
    W_s *ᵥ (fun j => ∑ i : Fin (d + 1), c j i * BSpline.basis knots d i (x j))

/-- Definitional formula for `kanLiuLayer`. -/
theorem kanLiuLayer_def {n m d : ℕ} (knots : ℕ → ℝ)
    (W_b W_s : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → Fin (d + 1) → ℝ) :
    kanLiuLayer knots W_b W_s c = fun x =>
      W_b *ᵥ (fun j => silu (x j)) +
        W_s *ᵥ (fun j => ∑ i : Fin (d + 1), c j i * BSpline.basis knots d i (x j)) := by rfl

/-- Pointwise evaluation of `kanLiuLayer`. -/
@[simp]
theorem kanLiuLayer_apply {n m d : ℕ} (knots : ℕ → ℝ)
    (W_b W_s : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → Fin (d + 1) → ℝ) (x : Fin n → ℝ) :
    kanLiuLayer knots W_b W_s c x =
      W_b *ᵥ (fun j => silu (x j)) +
        W_s *ᵥ (fun j => ∑ i : Fin (d + 1), c j i * BSpline.basis knots d i (x j)) := by rfl

/-- Coordinatewise formula for `kanLiuLayer`. -/
theorem kanLiuLayer_apply_coord {n m d : ℕ} (knots : ℕ → ℝ)
    (W_b W_s : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → Fin (d + 1) → ℝ)
    (x : Fin n → ℝ) (k : Fin m) :
    kanLiuLayer knots W_b W_s c x k =
      (∑ j : Fin n, W_b k j * silu (x j)) +
        (∑ j : Fin n, W_s k j * ∑ i : Fin (d + 1), c j i * BSpline.basis knots d i (x j)) := by
  simp [kanLiuLayer_apply, Matrix.mulVec, dotProduct]

/-- Setting the spline weight matrix `W_s = 0` reduces `kanLiuLayer` to the linear `SiLU` branch
`W_b *ᵥ (silu ∘ x)`. -/
theorem kanLiuLayer_zero_spline {n m d : ℕ} (knots : ℕ → ℝ)
    (W_b : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → Fin (d + 1) → ℝ) (x : Fin n → ℝ) :
    kanLiuLayer knots W_b 0 c x = W_b *ᵥ (fun j => silu (x j)) := by
  simp [kanLiuLayer_apply]

/-- When `W_s = 0`, `kanLiuLayer` is realized by a 2-layer `MLPSpec` with `silu` hidden
activation, identity input layer, and output weight matrix `W_b`. -/
theorem kanLiuLayer_zero_spline_eq_mlp {n m d : ℕ} (knots : ℕ → ℝ)
    (W_b : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → Fin (d + 1) → ℝ) :
    let A : MLPSpec ℝ 2 := ⟨![n, n, m], fun _ => silu⟩
    let θ : A.Parameters :=
      Fin.cons (Matrix.of fun i j => if i.val = j.val then (1 : ℝ) else 0, 0)
        (Fin.cons (W_b, 0) finZeroElim)
    ∀ x : Fin n → ℝ, kanLiuLayer knots W_b 0 c x = A.realize θ x := by
  intro A θ x
  have hreal := MLPSpec.realize_succ A θ x
  rw [kanLiuLayer_zero_spline, hreal]
  have hact : A.layerActivation 0 = silu := by
    change A.layerActivation (0 : Fin 1).castSucc = silu
    rw [MLPSpec.layerActivation_castSucc]
  have hev : A.evalPrefix θ x (Fin.last 1).castSucc = fun j => silu (x j) := by
    have hsuc := MLPSpec.evalPrefix_succ A θ x 0
    have hzero : A.evalPrefix θ x (Fin.castSucc 0) = x := MLPSpec.evalPrefix_zero A θ x
    change A.evalPrefix θ x (0 : Fin 2).succ = _
    rw [hsuc, hact, hzero]
    change (fun j : Fin n => silu (((θ 0).1 *ᵥ x) j + (θ 0).2 j)) = fun j : Fin n => silu (x j)
    funext j
    congr 1
    change (∑ k : Fin n, (if j.val = k.val then (1 : ℝ) else 0) * x k) + 0 = x j
    rw [add_zero, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp
    · intro k _ hne
      have hne' : j.val ≠ k.val := fun he => hne (Fin.ext he.symm)
      simp [hne']
  have hθ1 : θ (Fin.last 1) = (W_b, 0) := rfl
  rw [hev, hθ1, add_zero]
  rfl

/-- Setting the base weight matrix `W_b = 0` reduces `kanLiuLayer` to the pure B-spline branch. -/
theorem kanLiuLayer_zero_base {n m d : ℕ} (knots : ℕ → ℝ)
    (W_s : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → Fin (d + 1) → ℝ) (x : Fin n → ℝ) :
    kanLiuLayer knots 0 W_s c x =
      W_s *ᵥ (fun j => ∑ i : Fin (d + 1), c j i * BSpline.basis knots d i (x j)) := by
  simp [kanLiuLayer_apply]

/-- `kanLiuLayer` is additive in the weight matrix pair `(W_b, W_s)`. -/
theorem kanLiuLayer_add_weights {n m d : ℕ} (knots : ℕ → ℝ)
    (W_b₁ W_b₂ W_s₁ W_s₂ : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin n → Fin (d + 1) → ℝ) (x : Fin n → ℝ) :
    kanLiuLayer knots (W_b₁ + W_b₂) (W_s₁ + W_s₂) c x =
      kanLiuLayer knots W_b₁ W_s₁ c x + kanLiuLayer knots W_b₂ W_s₂ c x := by
  simp only [kanLiuLayer_apply, Matrix.add_mulVec]
  abel

/-- `kanLiuLayer` is homogeneous in the weight matrix pair `(W_b, W_s)`. -/
theorem kanLiuLayer_smul_weights {n m d : ℕ} (knots : ℕ → ℝ) (a : ℝ)
    (W_b W_s : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → Fin (d + 1) → ℝ) (x : Fin n → ℝ) :
    kanLiuLayer knots (a • W_b) (a • W_s) c x = a • kanLiuLayer knots W_b W_s c x := by
  simp only [kanLiuLayer_apply, Matrix.smul_mulVec, smul_add]

/-- On the spline support interval `[knots d, knots (d + 1))` for a monotone knot sequence, if
all spline coefficients equal a constant `a`, the B-spline branch evaluates to `W_s *ᵥ (fun _ => a)`
by the Cox–de Boor partition of unity (`BSpline.sum_basis_fin_eq_one`). -/
theorem kanLiuLayer_const_spline_on_Ico {n m d : ℕ} {knots : ℕ → ℝ} (hk : Monotone knots)
    (W_b W_s : Matrix (Fin m) (Fin n) ℝ) (a : ℝ) {x : Fin n → ℝ}
    (hx : ∀ j, x j ∈ Set.Ico (knots d) (knots (d + 1))) :
    kanLiuLayer knots W_b W_s (fun _ (_ : Fin (d + 1)) => a) x =
      W_b *ᵥ (fun j => silu (x j)) + W_s *ᵥ (fun _ => a) := by
  simp only [kanLiuLayer_apply, ← Finset.mul_sum]
  congr 2
  funext j
  rw [BSpline.sum_basis_fin_eq_one hk le_rfl (hx j), mul_one]

/-- The `SiLU` linear branch `kanLiuLayer knots W_b 0 c` is continuous on `Fin n → ℝ`. -/
theorem continuous_kanLiuLayer_zero_spline {n m d : ℕ} (knots : ℕ → ℝ)
    (W_b : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → Fin (d + 1) → ℝ) :
    Continuous (kanLiuLayer knots W_b 0 c) := by
  have h : kanLiuLayer knots W_b 0 c = fun x => W_b *ᵥ (fun j => silu (x j)) :=
    funext (kanLiuLayer_zero_spline knots W_b c)
  rw [h]
  refine continuous_pi fun k => ?_
  simp only [Matrix.mulVec, dotProduct]
  have hsilu : Continuous silu := continuous_silu
  fun_prop

/-- Realization of `kanLiuLayer` via `PaperLib`'s canonical `NeuralNetwork.ScaledKANLayer`
with edge-wise B-spline activations and residual base activation `silu`. -/
theorem kanLiuLayer_eq_scaledKANLayer_eval {n m d : ℕ} (knots : ℕ → ℝ)
    (W_b W_s : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → Fin (d + 1) → ℝ) (x : Fin n → ℝ) :
    kanLiuLayer knots W_b W_s c x =
      (PaperLib.NeuralNetwork.ScaledKANLayer.mk
        (fun _ j t => ∑ i : Fin (d + 1), c j i * BSpline.basis knots d i t) W_s W_b).eval
        silu x := by
  ext k
  rw [kanLiuLayer_apply_coord, PaperLib.NeuralNetwork.ScaledKANLayer.eval_def]
  dsimp only
  ring

end Papers.arxiv_2502_01247
