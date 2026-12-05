module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan L. Merzel, Ján Mináč, Tung T.
   Nguyen, Nguyễn Duy Tân, "On divisibility relation graphs", arXiv:2507.06873,
   https://arxiv.org/abs/2507.06873v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2507_06873.Defs
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Characteristic Polynomial Variation and Intertwining Criterion

This file formalizes Section 3.1 of *On divisibility relation graphs* (`arXiv:2507.06873v1`)
under standard Lean axioms, built on `Papers.arxiv_2507_06873.Defs` and
`Order.comparabilityGraph`.

We establish:
* basic characteristic polynomial and eigenvalue characterizations for finite simple graphs,
  poset comparability graphs, and divisibility relation graphs `divisibilityGraph n`;
* the block-triangular matrix intertwining criterion (`charpoly_dvd_of_intertwining`);
* the tensor-product lifting construction with the special vector `s0SpecialVec` on
  `S × (Fin 2 × Fin 2)` and the characteristic polynomial divisibility theorems
  `comparabilityCharpoly_dvd_prod_s0`, `comparabilityCharpoly_dvd_iterated_fin2`, and
  `comparabilityCharpoly_sq_dvd_iterated_fin2`;
* order isomorphisms decomposing `DivisorPoset (m * k)` and `DivisorPoset p`, yielding
  `divisibilityCharpoly_dvd_mul_primes`,
  `divisibilityCharpoly_sq_dvd_mul_primes_of_exact_prime_dvd`, and
  `divisibilityCharpoly_sq_dvd_mul_primes_of_squarefree`.
-/

public section

namespace Papers.arxiv_2507_06873

open Finset BigOperators
open scoped Matrix Polynomial Papers.arxiv_2507_06873

/-! ### 1. Characteristic polynomials and graph eigenvalues -/

section CharpolyAndEigenvalues

/-- Sign-convention bridge between $\det(A_{D_n} - X I)$ and `divisibilityCharpoly R n`. -/
theorem det_sub_scalar_eq_sign_mul_divisibilityCharpoly (R : Type*) [CommRing R] (n : ℕ) :
    ((Polynomial.C : R →+* R[X]).mapMatrix ((divisibilityGraph n).adjMatrix R) -
        Matrix.scalar n.divisors Polynomial.X).det =
      (-1 : R[X]) ^ n.divisors.card * divisibilityCharpoly R n := by
  have hneg : (Polynomial.C : R →+* R[X]).mapMatrix ((divisibilityGraph n).adjMatrix R) -
      Matrix.scalar n.divisors Polynomial.X = -((divisibilityGraph n).adjMatrix R).charmatrix := by
    rw [Matrix.charmatrix, neg_sub]
  rw [hneg, Matrix.det_neg, Fintype.card_coe, divisibilityCharpoly_eq, Matrix.charpoly]

namespace Iso

/-- Graph-isomorphic finite simple graphs have identical adjacency characteristic polynomials. -/
theorem charpoly_adjMatrix_eq (R : Type*) [CommRing R] {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    (G.adjMatrix R).charpoly = (H.adjMatrix R).charpoly := by
  rw [← e.reindex_adjMatrix R, Matrix.charpoly_reindex]

end Iso

/-- Order-isomorphic finite posets have identical comparability characteristic polynomials. -/
theorem comparabilityCharpoly_congr (R : Type*) [CommRing R] {P Q : Type*} [PartialOrder P]
    [PartialOrder Q] [Fintype P] [Fintype Q] (e : P ≃o Q) :
    comparabilityCharpoly R P = comparabilityCharpoly R Q := by
  classical
  rw [comparabilityCharpoly_eq_adjMatrix_charpoly, comparabilityCharpoly_eq_adjMatrix_charpoly]
  exact Iso.charpoly_adjMatrix_eq R (comparabilityGraphIsoOfOrderIso e)

/-- `divisibilityCharpoly R n` equals `comparabilityCharpoly R (DivisorPoset n)`. -/
theorem divisibilityCharpoly_eq_comparabilityCharpoly (R : Type*) [CommRing R] (n : ℕ) :
    divisibilityCharpoly R n = comparabilityCharpoly R (DivisorPoset n) := by
  rw [divisibilityCharpoly_eq, comparabilityCharpoly_eq_adjMatrix_charpoly]
  exact Iso.charpoly_adjMatrix_eq R (divisibilityGraphIsoComparability n)

/-- Matrix-vector characterization of `HasGraphEigenvalue`. -/
theorem hasGraphEigenvalue_iff_exists_mulVec {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : ℝ) :
    HasGraphEigenvalue G μ ↔ ∃ v : V → ℝ, v ≠ 0 ∧ (G.adjMatrix ℝ) *ᵥ v = μ • v := by
  classical
  rw [hasGraphEigenvalue_iff_hasEigenvalue]
  refine ⟨fun h ↦ ?_, fun ⟨v, hv0, hmul⟩ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, by simpa [Matrix.toLin'_apply] using hv.apply_eq_smul⟩
  · exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨(Module.End.mem_eigenspace_iff.mpr <| by simpa [Matrix.toLin'_apply] using hmul), hv0⟩

/-- Neighborhood-sum characterization of `HasGraphEigenvalue`. -/
theorem hasGraphEigenvalue_iff_exists_sum_neighborFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    HasGraphEigenvalue G μ ↔
      ∃ v : V → ℝ, v ≠ 0 ∧ ∀ x : V, ∑ w ∈ G.neighborFinset x, v w = μ * v x := by
  rw [hasGraphEigenvalue_iff_exists_mulVec]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by
    simp [funext_iff, SimpleGraph.adjMatrix_mulVec_apply]

/-- Characteristic-polynomial root characterization of `HasGraphEigenvalue`. -/
theorem hasGraphEigenvalue_iff_isRoot_charpoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    HasGraphEigenvalue G μ ↔ ((G.adjMatrix ℝ).charpoly).IsRoot μ := by
  rw [hasGraphEigenvalue_iff_hasEigenvalue, Module.End.hasEigenvalue_iff_mem_spectrum,
    Matrix.spectrum_toLin', Matrix.mem_spectrum_iff_isRoot_charpoly]

/-- Real eigenvalues of `G` coincide with complex eigenvalues of `G.adjMatrix ℂ`. -/
theorem hasGraphEigenvalue_iff_hasEigenvalue_complex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    HasGraphEigenvalue G μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' (G.adjMatrix ℂ)) (μ : ℂ) := by
  rw [hasGraphEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff_mem_spectrum,
    Matrix.spectrum_toLin', Matrix.mem_spectrum_iff_isRoot_charpoly]
  have hmat : G.adjMatrix ℂ = (G.adjMatrix ℝ).map Complex.ofRealHom := by
    ext i j
    simp [SimpleGraph.adjMatrix_apply]
  rw [hmat, Matrix.charpoly_map]
  exact (Polynomial.isRoot_map_iff Complex.ofReal_injective).symm

/-- `μ` is an eigenvalue of `divisibilityGraph n` iff `(divisibilityCharpoly ℝ n).IsRoot μ`. -/
theorem hasGraphEigenvalue_divisibilityGraph_iff_isRoot {n : ℕ} (μ : ℝ) :
    HasGraphEigenvalue (divisibilityGraph n) μ ↔ (divisibilityCharpoly ℝ n).IsRoot μ := by
  rw [hasGraphEigenvalue_iff_isRoot_charpoly, divisibilityCharpoly_eq]

namespace Iso

/-- Graph isomorphisms preserve and reflect graph eigenvalues. -/
theorem hasGraphEigenvalue_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (μ : ℝ) :
    HasGraphEigenvalue G μ ↔ HasGraphEigenvalue H μ := by
  classical
  rw [hasGraphEigenvalue_iff_isRoot_charpoly, hasGraphEigenvalue_iff_isRoot_charpoly,
    Iso.charpoly_adjMatrix_eq ℝ e]

end Iso

/-- Characteristic-polynomial divisibility transfers real graph eigenvalues. -/
theorem hasGraphEigenvalue_of_charpoly_dvd {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hdvd : (G.adjMatrix ℝ).charpoly ∣ (H.adjMatrix ℝ).charpoly) {μ : ℝ}
    (hμ : HasGraphEigenvalue G μ) : HasGraphEigenvalue H μ := by
  rw [hasGraphEigenvalue_iff_isRoot_charpoly] at hμ ⊢
  rcases hdvd with ⟨q, hq⟩
  rw [Polynomial.IsRoot.def, hq, Polynomial.eval_mul, hμ.eq_zero, zero_mul]

/-- Pulling back a vector along a graph isomorphism commutes with the adjacency matrix action. -/
theorem adjMatrix_mulVec_comp_iso {R V W : Type*} [CommRing R] [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : G ≃g H) (v : W → R) (p : V) :
    ((G.adjMatrix R) *ᵥ (v ∘ g)) p = ((H.adjMatrix R) *ᵥ v) (g p) := by
  change ∑ q : V, G.adjMatrix R p q * v (g q) = ∑ r : W, H.adjMatrix R (g p) r * v r
  rw [← g.toEquiv.sum_comp (fun r ↦ H.adjMatrix R (g p) r * v r)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [SimpleGraph.adjMatrix_apply, g.map_adj_iff]

end CharpolyAndEigenvalues

/-! ### 2. Block-triangular intertwining criterion for characteristic-polynomial divisibility -/

section IntertwiningCriterion

/-- Block-triangular intertwining criterion: if `A * E = E * M` and the top block `D` of `E`
under `e : U ⊕ W ≃ V` satisfies `D * D = 1`, then `M.charpoly ∣ A.charpoly`. -/
theorem charpoly_dvd_of_intertwining {R : Type*} [CommRing R] {U W V : Type*}
    [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (e : U ⊕ W ≃ V) {A : Matrix V V R} {M : Matrix U U R} {E : Matrix V U R}
    (hinter : A * E = E * M)
    (hD : (Matrix.of fun u₁ u₂ ↦ E (e (.inl u₁)) u₂) *
        (Matrix.of fun u₁ u₂ ↦ E (e (.inl u₁)) u₂) = 1) :
    M.charpoly ∣ A.charpoly := by
  classical
  have _ : Finite W :=
    Finite.of_injective (fun w ↦ e (.inr w)) fun _ _ h ↦ Sum.inr_injective (e.injective h)
  let _ : Fintype W := Fintype.ofFinite W
  let A' : Matrix (U ⊕ W) (U ⊕ W) R := A.reindex e.symm e.symm
  let D : Matrix U U R := Matrix.of fun u₁ u₂ ↦ E (e (.inl u₁)) u₂
  let J : Matrix W U R := Matrix.of fun w u₂ ↦ E (e (.inr w)) u₂
  have hDD : D * D = 1 := hD
  have hinter' : ∀ x : U ⊕ W, ∀ u₂ : U,
      (∑ u : U, A' x (.inl u) * D u u₂) + (∑ w : W, A' x (.inr w) * J w u₂) =
        (E * M) (e x) u₂ := fun x u₂ ↦ by
    change (∑ u : U, A (e x) (e (.inl u)) * E (e (.inl u)) u₂) +
        (∑ w : W, A (e x) (e (.inr w)) * E (e (.inr w)) u₂) = (E * M) (e x) u₂
    rw [← Fintype.sum_sum_type fun y ↦ A (e x) (e y) * E (e y) u₂,
      e.sum_comp (fun v ↦ A (e x) v * E v u₂), ← Matrix.mul_apply, hinter]
  have htop : A'.toBlocks₁₁ * D + A'.toBlocks₁₂ * J = D * M := by
    ext u₁ u₂
    simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, D] using
      hinter' (.inl u₁) u₂
  have hbot : A'.toBlocks₂₁ * D + A'.toBlocks₂₂ * J = J * M := by
    ext w u₂
    simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, J] using
      hinter' (.inr w) u₂
  let P : Matrix (U ⊕ W) (U ⊕ W) R := Matrix.fromBlocks D 0 J 1
  let Pinv : Matrix (U ⊕ W) (U ⊕ W) R := Matrix.fromBlocks D 0 (-(J * D)) 1
  have hPPinv : P * Pinv = 1 := by
    simp [P, Pinv, Matrix.fromBlocks_multiply, hDD, Matrix.fromBlocks_one]
  have hconj : Pinv * A' * P =
      Matrix.fromBlocks M (D * A'.toBlocks₁₂) 0 (-(J * D) * A'.toBlocks₁₂ + A'.toBlocks₂₂) := by
    rw [Matrix.mul_assoc]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks A']
    simp only [P, Pinv, Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.mul_one,
      zero_add, Matrix.zero_mul, Matrix.one_mul, htop, hbot]
    have h11 : D * (D * M) = M := by rw [← Matrix.mul_assoc, hDD, Matrix.one_mul]
    have h21 : -(J * D) * (D * M) + J * M = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_assoc J D (D * M), ← Matrix.mul_assoc D D M, hDD,
        Matrix.one_mul, neg_add_cancel]
    rw [h11, h21]
  have hunit_char : (Pinv * A' * P).charpoly = A'.charpoly := by
    rw [Matrix.charpoly_mul_comm (Pinv * A') P, ← Matrix.mul_assoc, hPPinv, Matrix.one_mul]
  rw [← Matrix.charpoly_reindex e.symm A, ← hunit_char, hconj, Matrix.charpoly_fromBlocks_zero₂₁]
  exact dvd_mul_right _ _

end IntertwiningCriterion

/-! ### 3. Variation of spectra on poset products and divisibility graphs (Section 3.1) -/

section SpectralVariation

/-- Pointwise tensor product $(g \otimes h)(s_1, s_2) = g(s_1) h(s_2)$ on `S₁ × S₂`. -/
@[expose] def funcTensorProd {S₁ S₂ R : Type*} [Mul R] (g : S₁ → R) (h : S₂ → R) : S₁ × S₂ → R :=
  fun p ↦ g p.1 * h p.2

/-- Explicit definition of `funcTensorProd`. -/
theorem funcTensorProd_def {S₁ S₂ R : Type*} [Mul R] (g : S₁ → R) (h : S₂ → R) :
    funcTensorProd g h = fun p ↦ g p.1 * h p.2 := rfl

@[simp, grind =]
theorem funcTensorProd_apply {S₁ S₂ R : Type*} [Mul R] (g : S₁ → R) (h : S₂ → R)
    (p : S₁ × S₂) : funcTensorProd g h p = g p.1 * h p.2 := rfl

/-- The special vector $h : \{0, 1\}^2 \to R$ with $h(0, 1) = 1$, $h(1, 0) = -1$, and
$h(0, 0) = h(1, 1) = 0$. -/
@[expose] def s0SpecialVec (R : Type*) [Ring R] : Fin 2 × Fin 2 → R
  | (0, 0) => 0 | (0, 1) => 1 | (1, 0) => -1 | (1, 1) => 0

/-- Explicit definition of `s0SpecialVec`. -/
theorem s0SpecialVec_def (R : Type*) [Ring R] :
    s0SpecialVec R = fun | (0, 0) => 0 | (0, 1) => 1 | (1, 0) => -1 | (1, 1) => 0 := rfl

@[simp] theorem s0SpecialVec_zero_zero (R : Type*) [Ring R] : s0SpecialVec R (0, 0) = 0 := rfl
@[simp] theorem s0SpecialVec_zero_one (R : Type*) [Ring R] : s0SpecialVec R (0, 1) = 1 := rfl
@[simp] theorem s0SpecialVec_one_zero (R : Type*) [Ring R] : s0SpecialVec R (1, 0) = -1 := rfl
@[simp] theorem s0SpecialVec_one_one (R : Type*) [Ring R] : s0SpecialVec R (1, 1) = 0 := rfl

/-- For every `γ : Fin 2 × Fin 2`, the strict upper sum of `s0SpecialVec R` above `γ` vanishes. -/
theorem sum_lt_s0SpecialVec (R : Type*) [Ring R] (γ : Fin 2 × Fin 2) :
    (∑ ε with γ < ε, s0SpecialVec R ε) = 0 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  rcases γ with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two, Prod.lt_iff]

/-- For every `γ : Fin 2 × Fin 2`, the strict lower sum of `s0SpecialVec R` below `γ` vanishes. -/
theorem sum_gt_s0SpecialVec (R : Type*) [Ring R] (γ : Fin 2 × Fin 2) :
    (∑ ε with ε < γ, s0SpecialVec R ε) = 0 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  rcases γ with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two, Prod.lt_iff]

private theorem sum_filter_le_eq_sum_filter_lt_add {P R : Type*} [PartialOrder P] [Fintype P]
    [DecidableLE P] [DecidableLT P] [AddCommMonoid R] (f : P → R) (a : P) :
    (∑ x with x ≤ a, f x) = (∑ x with x < a, f x) + f a := by
  classical
  have hset : ({x : P | x ≤ a} : Finset P) = insert a ({x : P | x < a} : Finset P) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h ↦ (eq_or_lt_of_le h).imp_right id,
      fun h ↦ h.elim (fun h1 ↦ h1 ▸ le_rfl) le_of_lt⟩
  rw [hset, Finset.sum_insert (by simp), add_comm]

/-- Strict lower sum of `funcTensorProd g h` below `(α, γ)` when the strict lower sum of `h`
below `γ` vanishes. -/
theorem sum_lt_funcTensorProd_of_sum_gt_eq_zero {S₁ S₂ R : Type*} [PartialOrder S₁]
    [PartialOrder S₂] [Fintype S₁] [Fintype S₂] [DecidableLE S₁] [DecidableLT S₁]
    [DecidableLE S₂] [DecidableLT S₂] [Ring R] (g : S₁ → R) (h : S₂ → R)
    (α : S₁) (γ : S₂) (hγ : (∑ ε with ε < γ, h ε) = 0) :
    (∑ p : S₁ × S₂ with p < (α, γ), funcTensorProd g h p) = (∑ β with β < α, g β) * h γ := by
  have hprod : ({p : S₁ × S₂ | p ≤ (α, γ)} : Finset (S₁ × S₂)) =
      ({β : S₁ | β ≤ α} : Finset S₁) ×ˢ ({ε : S₂ | ε ≤ γ} : Finset S₂) := by
    ext ⟨β, ε⟩; simp [Prod.le_def]
  have hle : (∑ p : S₁ × S₂ with p ≤ (α, γ), funcTensorProd g h p) =
      (∑ β with β ≤ α, g β) * (∑ ε with ε ≤ γ, h ε) := by
    rw [hprod, Finset.sum_product]
    simp_rw [funcTensorProd_apply, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_filter_le_eq_sum_filter_lt_add (funcTensorProd g h) (α, γ),
    sum_filter_le_eq_sum_filter_lt_add g α,
    sum_filter_le_eq_sum_filter_lt_add h γ, hγ, zero_add, add_mul] at hle
  exact add_right_cancel hle

/-- Strict upper sum of `funcTensorProd g h` above `(α, γ)` when the strict upper sum of `h`
above `γ` vanishes. -/
theorem sum_gt_funcTensorProd_of_sum_lt_eq_zero {S₁ S₂ R : Type*} [PartialOrder S₁]
    [PartialOrder S₂] [Fintype S₁] [Fintype S₂] [DecidableLE S₁] [DecidableLT S₁]
    [DecidableLE S₂] [DecidableLT S₂] [Ring R] (g : S₁ → R) (h : S₂ → R)
    (α : S₁) (γ : S₂) (hγ : (∑ ε with γ < ε, h ε) = 0) :
    (∑ p : S₁ × S₂ with (α, γ) < p, funcTensorProd g h p) = (∑ β with α < β, g β) * h γ :=
  sum_lt_funcTensorProd_of_sum_gt_eq_zero (S₁ := S₁ᵒᵈ) (S₂ := S₂ᵒᵈ) g h α γ hγ

/-- Adjacency action of `Order.comparabilityGraph P` as the sum of strict lower and strict upper
sums. -/
theorem comparabilityGraph_adjMatrix_mulVec_apply {P R : Type*} [PartialOrder P] [Fintype P]
    [DecidableLT P] [NonAssocSemiring R] (f : P → R) (a : P) :
    (((Order.comparabilityGraph P).adjMatrix R) *ᵥ f) a =
      (∑ b with b < a, f b) + (∑ b with a < b, f b) := by
  let _ : DecidableEq P := Classical.decEq P
  rw [SimpleGraph.adjMatrix_mulVec_apply]
  have hset : (Order.comparabilityGraph P).neighborFinset a =
      ({b : P | b < a} : Finset P) ∪ ({b : P | a < b} : Finset P) := by
    ext b; simp [SimpleGraph.mem_neighborFinset, Order.comparabilityGraph_adj, or_comm]
  have hdisj : Disjoint ({b : P | b < a} : Finset P) ({b : P | a < b} : Finset P) := by
    rw [Finset.disjoint_left]; intro b hb1 hb2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2; exact lt_asymm hb1 hb2
  rw [hset, Finset.sum_union hdisj]

/-- Adjacency-intertwining formula on $S \times \{0, 1\}^2$ over any ring `R`. -/
theorem adjMatrix_mulVec_funcTensorProd_s0SpecialVec (R : Type*) [Ring R] {S : Type*}
    [PartialOrder S] [Fintype S] [DecidableLE S] [DecidableLT S] (g : S → R) :
    ((Order.comparabilityGraph (S × (Fin 2 × Fin 2))).adjMatrix R) *ᵥ
        funcTensorProd g (s0SpecialVec R) =
      funcTensorProd (((Order.comparabilityGraph S).adjMatrix R) *ᵥ g) (s0SpecialVec R) := by
  ext ⟨α, γ⟩
  rw [comparabilityGraph_adjMatrix_mulVec_apply, funcTensorProd_apply,
    comparabilityGraph_adjMatrix_mulVec_apply, add_mul,
    sum_lt_funcTensorProd_of_sum_gt_eq_zero g (s0SpecialVec R) α γ (sum_gt_s0SpecialVec R γ),
    sum_gt_funcTensorProd_of_sum_lt_eq_zero g (s0SpecialVec R) α γ (sum_lt_s0SpecialVec R γ)]

/-- Tensoring with `s0SpecialVec R` preserves nonzero vectors over any ring `R`. -/
theorem funcTensorProd_s0SpecialVec_ne_zero {R : Type*} [Ring R] {S : Type*}
    {g : S → R} (hg : g ≠ 0) : funcTensorProd g (s0SpecialVec R) ≠ 0 := fun hzero ↦
  hg (funext fun s ↦ by simpa [funcTensorProd_apply] using congr_fun hzero (s, (0, 1)))

/-- Eigenvector lifting along $S \times \{0, 1\}^2$ over any commutative ring `R`. -/
theorem hasEigenvector_funcTensorProd_s0SpecialVec {R : Type*} [CommRing R]
    {S : Type*} [PartialOrder S] [Fintype S] [DecidableEq S] [DecidableLE S] [DecidableLT S]
    {g : S → R} {μ : R}
    (hg : Module.End.HasEigenvector
      (Matrix.toLin' ((Order.comparabilityGraph S).adjMatrix R)) μ g) :
    Module.End.HasEigenvector
      (Matrix.toLin' ((Order.comparabilityGraph (S × (Fin 2 × Fin 2))).adjMatrix R)) μ
      (funcTensorProd g (s0SpecialVec R)) := by
  refine ⟨?_, funcTensorProd_s0SpecialVec_ne_zero hg.2⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply,
    adjMatrix_mulVec_funcTensorProd_s0SpecialVec,
    show ((Order.comparabilityGraph S).adjMatrix R) *ᵥ g = μ • g by
      simpa [Matrix.toLin'_apply] using hg.apply_eq_smul]
  ext ⟨s, γ⟩; simp [funcTensorProd_apply, mul_assoc]

/-- Complex eigenvector lifting along $S \times \{0, 1\}^2$. -/
theorem hasEigenvector_funcTensorProd_s0SpecialVec_complex {S : Type*} [PartialOrder S]
    [Fintype S] [DecidableEq S] [DecidableLE S] [DecidableLT S] {g : S → ℂ} {μ : ℂ}
    (hg : Module.End.HasEigenvector
      (Matrix.toLin' ((Order.comparabilityGraph S).adjMatrix ℂ)) μ g) :
    Module.End.HasEigenvector
      (Matrix.toLin' ((Order.comparabilityGraph (S × (Fin 2 × Fin 2))).adjMatrix ℂ)) μ
      (funcTensorProd g (s0SpecialVec ℂ)) := hasEigenvector_funcTensorProd_s0SpecialVec hg

private def s0SplitEquiv (S : Type*) :
    S ⊕ (S × {x : Fin 2 × Fin 2 // x ≠ (0, 1)}) ≃ S × (Fin 2 × Fin 2) where
  toFun | .inl s => (s, (0, 1)) | .inr (s, x) => (s, x.1)
  invFun p := if h : p.2 = (0, 1) then .inl p.1 else .inr (p.1, ⟨p.2, h⟩)
  left_inv | .inl _ => by simp | .inr (_, ⟨_, hx⟩) => by simp [hx]
  right_inv := fun ⟨_, x⟩ ↦ by by_cases hx : x = (0, 1) <;> simp [hx]

/-- For every finite poset `S` and commutative ring `R`, `comparabilityCharpoly R S` divides
`comparabilityCharpoly R (S × (Fin 2 × Fin 2))`. -/
theorem comparabilityCharpoly_dvd_prod_s0 (R : Type*) [CommRing R] (S : Type*) [PartialOrder S]
    [Fintype S] :
    comparabilityCharpoly R S ∣ comparabilityCharpoly R (S × (Fin 2 × Fin 2)) := by
  let _ := Classical.decEq S; let _ : DecidableLE S := Classical.decRel (· ≤ ·)
  let _ : DecidableLT S := decidableLTOfDecidableLE
  rw [comparabilityCharpoly_eq_adjMatrix_charpoly, comparabilityCharpoly_eq_adjMatrix_charpoly]
  let A := (Order.comparabilityGraph (S × (Fin 2 × Fin 2))).adjMatrix R
  let M := (Order.comparabilityGraph S).adjMatrix R
  let E : Matrix (S × (Fin 2 × Fin 2)) S R :=
    Matrix.of fun p s ↦ funcTensorProd (Pi.single s (1 : R)) (s0SpecialVec R) p
  have hinter : A * E = E * M := by
    ext ⟨s', γ⟩ s
    change (A *ᵥ funcTensorProd (Pi.single s (1 : R)) (s0SpecialVec R)) (s', γ) = (E * M) (s', γ) s
    rw [adjMatrix_mulVec_funcTensorProd_s0SpecialVec, funcTensorProd_apply,
      show (M *ᵥ Pi.single s (1 : R)) s' = M s' s by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply],
      Matrix.mul_apply, Finset.sum_eq_single s']
    · simp [E, mul_comm]
    · intro t _ hts; simp [E, Pi.single_eq_of_ne hts.symm]
    · simp
  have h1 : (Matrix.of fun s₁ s₂ ↦ E (s0SplitEquiv S (.inl s₁)) s₂) = (1 : Matrix S S R) := by
    ext s₁ s₂; simp [E, s0SplitEquiv, Matrix.one_apply, Pi.single_apply, eq_comm]
  exact charpoly_dvd_of_intertwining (s0SplitEquiv S) hinter (by rw [h1, Matrix.mul_one])

private def prodAssocOrderIso (P Q T : Type*) [PartialOrder P] [PartialOrder Q]
    [PartialOrder T] : (P × Q) × T ≃o P × (Q × T) where
  toEquiv := Equiv.prodAssoc P Q T
  map_rel_iff' := by simp [Prod.le_def, and_assoc]

private def orderIsoProdCongr {P₁ Q₁ P₂ Q₂ : Type*} [PartialOrder P₁] [PartialOrder Q₁]
    [PartialOrder P₂] [PartialOrder Q₂] (e₁ : P₁ ≃o Q₁) (e₂ : P₂ ≃o Q₂) :
    P₁ × P₂ ≃o Q₁ × Q₂ where
  toEquiv := e₁.toEquiv.prodCongr e₂.toEquiv
  map_rel_iff' := by simp [Prod.le_def]

/-- Iterated chain-step formulation: `comparabilityCharpoly R S` divides
`comparabilityCharpoly R ((S × Fin 2) × Fin 2)`. -/
theorem comparabilityCharpoly_dvd_iterated_fin2 (R : Type*) [CommRing R] (S : Type*)
    [PartialOrder S] [Fintype S] :
    comparabilityCharpoly R S ∣ comparabilityCharpoly R ((S × Fin 2) × Fin 2) := by
  rw [comparabilityCharpoly_congr R (prodAssocOrderIso S (Fin 2) (Fin 2))]
  exact comparabilityCharpoly_dvd_prod_s0 R S

private def cubeSwap12OrderIso (S : Type*) [PartialOrder S] :
    S × (Fin 2 × Fin 2 × Fin 2) ≃o (S × Fin 2) × (Fin 2 × Fin 2) where
  toEquiv :=
    { toFun := fun ⟨s, x₁, x₂, x₃⟩ ↦ ((s, x₂), (x₁, x₃))
      invFun := fun ⟨⟨s, x₂⟩, ⟨x₁, x₃⟩⟩ ↦ (s, x₁, x₂, x₃)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  map_rel_iff' := by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩; simp only [Equiv.coe_fn_mk, Prod.le_def]; tauto

private def cubePosetSplitEquiv (S : Type*) :
    ((S × Fin 2) ⊕ (S × Fin 2)) ⊕ (S × {q : Fin 2 × Fin 2 × Fin 2 // q.1 = q.2.1}) ≃
      S × (Fin 2 × Fin 2 × Fin 2) where
  toFun
    | .inl (.inl (s, b)) => (s, if b = 0 then (0, 1, 0) else (1, 0, 1))
    | .inl (.inr (s, b)) => (s, if b = 0 then (1, 0, 0) else (0, 1, 1))
    | .inr (s, q) => (s, q.1)
  invFun := fun ⟨s, q⟩ ↦
    if h : q.1 = q.2.1 then .inr (s, ⟨q, h⟩)
    else if q.1 = q.2.2 then .inl (.inl (s, q.1))
    else .inl (.inr (s, q.2.1))
  left_inv := by
    rintro ((⟨s, b⟩ | ⟨s, b⟩) | ⟨s, ⟨⟨x₁, x₂, x₃⟩, h⟩⟩)
    · fin_cases b <;> rfl
    · fin_cases b <;> rfl
    · dsimp only at h ⊢; revert h
      fin_cases x₁ <;> fin_cases x₂ <;> fin_cases x₃ <;> intro h <;> first | contradiction | rfl
  right_inv := by rintro ⟨_, x₁, x₂, x₃⟩; fin_cases x₁ <;> fin_cases x₂ <;> fin_cases x₃ <;> rfl

/-- Square-divisibility for iterated poset products: `(comparabilityCharpoly R (S × Fin 2)) ^ 2`
divides `comparabilityCharpoly R (((S × Fin 2) × Fin 2) × Fin 2)`. -/
theorem comparabilityCharpoly_sq_dvd_iterated_fin2 (R : Type*) [CommRing R] (S : Type*)
    [PartialOrder S] [Fintype S] :
    (comparabilityCharpoly R (S × Fin 2)) ^ 2 ∣
      comparabilityCharpoly R (((S × Fin 2) × Fin 2) × Fin 2) := by
  let _ := Classical.decEq S; let _ : DecidableLE S := Classical.decRel (· ≤ ·)
  let _ : DecidableLT S := decidableLTOfDecidableLE
  have hiso : (((S × Fin 2) × Fin 2) × Fin 2) ≃o S × (Fin 2 × Fin 2 × Fin 2) :=
    (prodAssocOrderIso (S × Fin 2) (Fin 2) (Fin 2)).trans
      (prodAssocOrderIso S (Fin 2) (Fin 2 × Fin 2))
  rw [comparabilityCharpoly_congr R hiso,
    comparabilityCharpoly_eq_adjMatrix_charpoly, comparabilityCharpoly_eq_adjMatrix_charpoly]
  let T := S × Fin 2; let Q := Fin 2 × Fin 2 × Fin 2
  let A := (Order.comparabilityGraph (S × Q)).adjMatrix R
  let AT := (Order.comparabilityGraph T).adjMatrix R
  let M : Matrix (T ⊕ T) (T ⊕ T) R := Matrix.fromBlocks AT 0 0 AT
  let e1 : S × Q ≃o T × (Fin 2 × Fin 2) := (prodAssocOrderIso S (Fin 2) (Fin 2 × Fin 2)).symm
  let e2 : S × Q ≃o T × (Fin 2 × Fin 2) := cubeSwap12OrderIso S
  let E : Matrix (S × Q) (T ⊕ T) R :=
    Matrix.of fun p col ↦ match col with
      | .inl t => funcTensorProd (Pi.single t (1 : R)) (s0SpecialVec R) (e1 p)
      | .inr t => funcTensorProd (Pi.single t (1 : R)) (s0SpecialVec R) (e2 p)
  have hcol_eq : ∀ (eIso : S × Q ≃o T × (Fin 2 × Fin 2)) (p : S × Q) (t : T),
      (A *ᵥ ((funcTensorProd (Pi.single t (1 : R)) (s0SpecialVec R)) ∘
          comparabilityGraphIsoOfOrderIso eIso)) p =
        ∑ x : T, funcTensorProd (Pi.single x (1 : R)) (s0SpecialVec R) (eIso p) * AT x t := by
    intro eIso p t
    rw [adjMatrix_mulVec_comp_iso (comparabilityGraphIsoOfOrderIso eIso),
      comparabilityGraphIsoOfOrderIso_apply, adjMatrix_mulVec_funcTensorProd_s0SpecialVec]
    rcases eIso p with ⟨t', γ⟩
    have hAT : (AT *ᵥ Pi.single t (1 : R)) t' = AT t' t := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [funcTensorProd_apply, hAT, Finset.sum_eq_single t']
    · simp [mul_comm]
    · intro x _ hxt; simp [Pi.single_eq_of_ne hxt.symm]
    · simp
  have hinter : A * E = E * M := by
    ext p (t | t)
    · change (A *ᵥ ((funcTensorProd (Pi.single t (1 : R)) (s0SpecialVec R)) ∘
          comparabilityGraphIsoOfOrderIso e1)) p = (E * M) p (.inl t)
      rw [hcol_eq e1 p t, Matrix.mul_apply, Fintype.sum_sum_type]; simp [E, M]
    · change (A *ᵥ ((funcTensorProd (Pi.single t (1 : R)) (s0SpecialVec R)) ∘
          comparabilityGraphIsoOfOrderIso e2)) p = (E * M) p (.inr t)
      rw [hcol_eq e2 p t, Matrix.mul_apply, Fintype.sum_sum_type]; simp [E, M]
  let diagSign : T ⊕ T → R | .inl (_, b) => if b = 0 then -1 else 1
                           | .inr (_, b) => if b = 0 then -1 else 1
  have hD_eq : (Matrix.of fun u₁ u₂ ↦ E (cubePosetSplitEquiv S (.inl u₁)) u₂) =
      Matrix.diagonal diagSign := by
    ext (⟨s₁, b₁⟩ | ⟨s₁, b₁⟩) (⟨s₂, b₂⟩ | ⟨s₂, b₂⟩) <;>
      fin_cases b₁ <;> fin_cases b₂ <;> by_cases hs : s₁ = s₂ <;>
      simp [T, E, e1, e2, prodAssocOrderIso, Equiv.prodAssoc, cubeSwap12OrderIso,
        cubePosetSplitEquiv, diagSign, Pi.single_apply, hs, eq_comm]
  have hD : (Matrix.of fun u₁ u₂ ↦ E (cubePosetSplitEquiv S (.inl u₁)) u₂) *
      (Matrix.of fun u₁ u₂ ↦ E (cubePosetSplitEquiv S (.inl u₁)) u₂) = 1 := by
    rw [hD_eq, Matrix.diagonal_mul_diagonal]
    have hsq : (fun i : T ⊕ T ↦ diagSign i * diagSign i) = fun _ ↦ (1 : R) := by
      ext (⟨_, b⟩ | ⟨_, b⟩) <;> fin_cases b <;> simp [diagSign]
    rw [hsq, Matrix.diagonal_one]
  have hdvd := charpoly_dvd_of_intertwining (cubePosetSplitEquiv S) hinter hD
  rwa [Matrix.charpoly_fromBlocks_zero₂₁, ← sq] at hdvd

/-- Order isomorphism `DivisorPoset (m * k) ≃o DivisorPoset m × DivisorPoset k` for coprime
positive integers `m` and `k`. -/
@[expose] def divisorPosetMulCoprimeOrderIso {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hcop : Nat.Coprime m k) :
    DivisorPoset (m * k) ≃o DivisorPoset m × DivisorPoset k where
  toEquiv :=
    { toFun := fun d ↦
        (⟨⟨(d.val : ℕ).gcd m, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hm.ne'⟩⟩⟩,
         ⟨⟨(d.val : ℕ).gcd k, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hk.ne'⟩⟩⟩)
      invFun := fun p ↦
        ⟨⟨(p.1.val : ℕ) * (p.2.val : ℕ), Nat.mem_divisors.mpr
          ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors p.1.val.2) (Nat.dvd_of_mem_divisors p.2.val.2),
            (Nat.mul_pos hm hk).ne'⟩⟩⟩
      left_inv := fun d ↦ by
        ext; dsimp only
        rw [← Nat.Coprime.gcd_mul (d.val : ℕ) hcop,
          Nat.gcd_eq_left (Nat.dvd_of_mem_divisors d.val.2)]
      right_inv := fun ⟨a, b⟩ ↦ by
        have ha : (a.val : ℕ) ∣ m := Nat.dvd_of_mem_divisors a.val.2
        have hb : (b.val : ℕ) ∣ k := Nat.dvd_of_mem_divisors b.val.2
        have hbm : Nat.Coprime (b.val : ℕ) m := (hcop.coprime_dvd_right hb).symm
        have hak : Nat.Coprime (a.val : ℕ) k := hcop.coprime_dvd_left ha
        ext <;> dsimp only
        · rw [mul_comm, hbm.gcd_mul_left_cancel, Nat.gcd_eq_left ha]
        · rw [hak.gcd_mul_left_cancel, Nat.gcd_eq_left hb] }
  map_rel_iff' := fun {d₁ d₂} ↦ by
    simp only [Equiv.coe_fn_mk, Prod.le_def, DivisorPoset.le_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hdvd ↦
      ⟨Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hdvd) (Nat.gcd_dvd_right _ _),
       Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hdvd) (Nat.gcd_dvd_right _ _)⟩⟩
    have eq1 : (d₁.val : ℕ) = (d₁.val : ℕ).gcd m * (d₁.val : ℕ).gcd k := by
      rw [← Nat.Coprime.gcd_mul (d₁.val : ℕ) hcop,
        Nat.gcd_eq_left (Nat.dvd_of_mem_divisors d₁.val.2)]
    have eq2 : (d₂.val : ℕ) = (d₂.val : ℕ).gcd m * (d₂.val : ℕ).gcd k := by
      rw [← Nat.Coprime.gcd_mul (d₂.val : ℕ) hcop,
        Nat.gcd_eq_left (Nat.dvd_of_mem_divisors d₂.val.2)]
    rw [eq1, eq2]; exact mul_dvd_mul h1 h2

/-- Order isomorphism `DivisorPoset p ≃o Fin 2` for any prime `p`, sending `1 ↦ 0` and `p ↦ 1`. -/
@[expose] def divisorPosetPrimeOrderIso {p : ℕ} (hp : p.Prime) : DivisorPoset p ≃o Fin 2 where
  toEquiv :=
    { toFun := fun d ↦ if (d.val : ℕ) = 1 then 0 else 1
      invFun := fun i ↦ if i = 0 then ⟨⟨1, Nat.one_mem_divisors.mpr hp.ne_zero⟩⟩
        else ⟨⟨p, Nat.mem_divisors_self p hp.ne_zero⟩⟩
      left_inv := fun d ↦ by
        have hmem : (d.val : ℕ) = 1 ∨ (d.val : ℕ) = p := by simpa [hp.divisors] using d.val.2
        ext; rcases hmem with h1 | hp'
        · simp [h1]
        · simp [hp', hp.ne_one]
      right_inv := fun i ↦ by fin_cases i <;> simp [hp.ne_one] }
  map_rel_iff' := fun {a b} ↦ by
    have ha : (a.val : ℕ) = 1 ∨ (a.val : ℕ) = p := by simpa [hp.divisors] using a.val.2
    have hb : (b.val : ℕ) = 1 ∨ (b.val : ℕ) = p := by simpa [hp.divisors] using b.val.2
    simp only [Equiv.coe_fn_mk, DivisorPoset.le_iff]
    rcases ha with ha1 | hap <;> rcases hb with hb1 | hbp
    · simp [ha1, hb1]
    · simp [ha1, hbp]
    · simp [hap, hb1, hp.ne_one, hp.not_dvd_one]
    · simp [hap, hbp, hp.ne_one]

private def divisorPosetCongr {m n : ℕ} (h : m = n) : DivisorPoset m ≃o DivisorPoset n :=
  h ▸ OrderIso.refl _

/-- Spectral divisibility when multiplying by two distinct coprime primes: if `p ≠ q` are primes
with `Nat.Coprime n (p * q)`, then
`divisibilityCharpoly R n ∣ divisibilityCharpoly R (n * p * q)`. -/
theorem divisibilityCharpoly_dvd_mul_primes (R : Type*) [CommRing R] {n p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hcop : Nat.Coprime n (p * q)) :
    divisibilityCharpoly R n ∣ divisibilityCharpoly R (n * p * q) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0
    have hpq1 : p * q = 1 := (Nat.coprime_zero_left (p * q)).mp hcop
    have hge : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
    omega
  obtain ⟨hnp, hnq⟩ := Nat.coprime_mul_iff_right.mp hcop
  have hnp_q : Nat.Coprime (n * p) q := hnq.mul_left ((Nat.coprime_primes hp hq).mpr hpq)
  have hiso : DivisorPoset (n * p * q) ≃o (DivisorPoset n × Fin 2) × Fin 2 :=
    (divisorPosetMulCoprimeOrderIso (Nat.mul_pos hn0 hp.pos) hq.pos hnp_q).trans <|
      orderIsoProdCongr
        ((divisorPosetMulCoprimeOrderIso hn0 hp.pos hnp).trans
          (orderIsoProdCongr (OrderIso.refl _) (divisorPosetPrimeOrderIso hp)))
        (divisorPosetPrimeOrderIso hq)
  rw [divisibilityCharpoly_eq_comparabilityCharpoly R n,
    divisibilityCharpoly_eq_comparabilityCharpoly R (n * p * q),
    comparabilityCharpoly_congr R hiso]
  exact comparabilityCharpoly_dvd_iterated_fin2 R (DivisorPoset n)

/-- Square characteristic-polynomial divisibility when `n` has an exact prime divisor `r ∥ n`. -/
theorem divisibilityCharpoly_sq_dvd_mul_primes_of_exact_prime_dvd (R : Type*) [CommRing R]
    {n p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpn : ¬ p ∣ n) (hqn : ¬ q ∣ n)
    (hr : r.Prime) (hrn : r ∣ n) (hr2n : ¬ r ^ 2 ∣ n) :
    divisibilityCharpoly R n ^ 2 ∣ divisibilityCharpoly R (n * p * q) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hpn (h0 ▸ dvd_zero p)
  rcases hrn with ⟨n₀, hn_eq⟩
  have hn_comm : n = n₀ * r := by rw [hn_eq, mul_comm]
  have hn₀_pos : 0 < n₀ := Nat.pos_of_ne_zero fun h0 ↦ hn0.ne' (by rw [hn_comm, h0, zero_mul])
  have hr_not_n₀ : ¬ r ∣ n₀ := fun ⟨k, hk⟩ ↦ hr2n ⟨k, by rw [hn_eq, hk, sq, mul_assoc]⟩
  have hcop_n₀_r : Nat.Coprime n₀ r := (hr.coprime_iff_not_dvd.mpr hr_not_n₀).symm
  have hcop_np : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr hpn).symm
  have hcop_nq : Nat.Coprime n q := (hq.coprime_iff_not_dvd.mpr hqn).symm
  have hcop_np_q : Nat.Coprime (n * p) q := hcop_nq.mul_left ((Nat.coprime_primes hp hq).mpr hpq)
  have hiso_n : DivisorPoset n ≃o DivisorPoset n₀ × Fin 2 :=
    (divisorPosetCongr hn_comm).trans <|
      (divisorPosetMulCoprimeOrderIso hn₀_pos hr.pos hcop_n₀_r).trans
        (orderIsoProdCongr (OrderIso.refl _) (divisorPosetPrimeOrderIso hr))
  have hiso_npq : DivisorPoset (n * p * q) ≃o ((DivisorPoset n₀ × Fin 2) × Fin 2) × Fin 2 :=
    (divisorPosetMulCoprimeOrderIso (Nat.mul_pos hn0 hp.pos) hq.pos hcop_np_q).trans <|
      orderIsoProdCongr
        ((divisorPosetMulCoprimeOrderIso hn0 hp.pos hcop_np).trans
          (orderIsoProdCongr hiso_n (divisorPosetPrimeOrderIso hp)))
        (divisorPosetPrimeOrderIso hq)
  rw [divisibilityCharpoly_eq_comparabilityCharpoly R n,
    divisibilityCharpoly_eq_comparabilityCharpoly R (n * p * q),
    comparabilityCharpoly_congr R hiso_n, comparabilityCharpoly_congr R hiso_npq]
  exact comparabilityCharpoly_sq_dvd_iterated_fin2 R (DivisorPoset n₀)

/-- Squarefree specialization: for squarefree `1 < n` and distinct primes `p ≠ q` not dividing `n`,
`divisibilityCharpoly R n ^ 2 ∣ divisibilityCharpoly R (n * p * q)`. -/
theorem divisibilityCharpoly_sq_dvd_mul_primes_of_squarefree (R : Type*) [CommRing R]
    {n p q : ℕ} (hn1 : 1 < n) (hsq : Squarefree n) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpn : ¬ p ∣ n) (hqn : ¬ q ∣ n) :
    divisibilityCharpoly R n ^ 2 ∣ divisibilityCharpoly R (n * p * q) := by
  have hr : n.minFac.Prime := Nat.minFac_prime hn1.ne'
  have hr2n : ¬ n.minFac ^ 2 ∣ n := by
    rw [sq]; exact fun hdvd ↦ hr.ne_one (Nat.isUnit_iff.mp (hsq n.minFac hdvd))
  exact divisibilityCharpoly_sq_dvd_mul_primes_of_exact_prime_dvd R hp hq hpq hpn hqn hr
    (Nat.minFac_dvd n) hr2n

end SpectralVariation

end Papers.arxiv_2507_06873

end
