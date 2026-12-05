module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Al-Sulami, Hamza Fawzi, and Shengding
   Sun, "Exact algorithms for quadratic optimization over roots of unity", arXiv:2508.02006 (v1),
   https://arxiv.org/abs/2508.02006v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.RunningIntersection
public import PaperLib.Optimization.SumOfSquares.FourierSOS
public import Papers.arxiv_2508_02006.Basic
public import Papers.arxiv_2508_02006.MonomialGraph

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Moment-Sum-of-Squares Hierarchy over Complex Roots of Unity

This module proves chordality and maximal-clique classification of the covering graph $\Gamma$,
develops monomial evaluation and Pontryagin duality for $(\mathbb{Z}/m\mathbb{Z})^n \simeq B_m^n$,
defines monomial support and level-$k$ sum-of-squares certificates on $B_m^n$, proves convergence
of the level-$(\lfloor n/2 \rfloor + 1)$ sum-of-squares hierarchy for all nonnegative two-variable
polynomials on $B_m^n$, and deduces exactness of the level-$k$ moment-SOS hierarchy for Hermitian
quadratic optimization over $B_m^n$ for all $k \ge \lfloor n/2 \rfloor + 1$.

## Main declarations

* `Papers.arxiv_2508_02006.chordalCoverGraph_eq_cliqueUnionGraph`,
  `Papers.arxiv_2508_02006.hasRunningIntersection_coverSet`,
  `Papers.arxiv_2508_02006.isChordal_chordalCoverGraph`,
  `Papers.arxiv_2508_02006.exists_eq_coverSet_of_maximal_isClique`: chordality and
  maximal-clique classification of `chordalCoverGraph m n`.
* `Papers.arxiv_2508_02006.monomialEval`, `Papers.arxiv_2508_02006.monomialAddChar`,
  `Papers.arxiv_2508_02006.monomialAddCharEquiv`: monomial evaluation on $B_m^n$ and the
  canonical Pontryagin dual isomorphism from $(\mathbb{Z}/m\mathbb{Z})^n$ to
  `AddChar (Fin n → ZMod m) ℂ`.
* `Papers.arxiv_2508_02006.IsMonomialSupportedOn`, `Papers.arxiv_2508_02006.IsMonomialSOS`,
  `Papers.arxiv_2508_02006.IsLevelKSOS`: monomial support, sum-of-squares certificates on $B_m^n$,
  equivalence with Fourier support/SOS and linear span, and the $m = 3$ split characterization
  `mem_levelMonomials_three_iff`.
* `Papers.arxiv_2508_02006.isLevelKSOS_of_nonneg_of_twoVarSupported` and
  `Papers.arxiv_2508_02006.exists_mul_star_sos_of_nonneg_of_twoVarSupported`: convergence at
  level $\lfloor n/2 \rfloor + 1$ for every nonnegative two-variable function on $B_m^n$.
* `Papers.arxiv_2508_02006.isLevelKSOS_hermitianQuadFormReal_of_nonneg`,
  `Papers.arxiv_2508_02006.exists_real_levelKSOS_hermitianQuadFormReal_of_nonneg`,
  `Papers.arxiv_2508_02006.sosHierarchyFeasible`, `Papers.arxiv_2508_02006.sosHierarchyVal`,
  `Papers.arxiv_2508_02006.isLeast_sosHierarchyFeasible_genQuboOptVal`,
  `Papers.arxiv_2508_02006.sosHierarchyVal_eq_genQuboOptVal`,
  `Papers.arxiv_2508_02006.sosHierarchyVal_half_add_one_eq_genQuboOptVal`: exactness of the
  level-$k$ moment-SOS hierarchy for generalized QUBO at all $k \ge \lfloor n/2 \rfloor + 1$.
* `Papers.arxiv_2508_02006.witnessMatrixThree`: concrete non-diagonal, non-constant complex
  Hermitian $3 \times 3$ non-vacuity witness for $m = 3, n = 3$ with strictly nontrivial level
  $\lfloor 3/2 \rfloor + 1 = 2 < 3$.

## Source correspondence

Corresponds to `arXiv:2508.02006v1` (`draft.tex`), Sections 1 and 3:
* Section 1:
  `isLevelKSOS_hermitianQuadFormReal_of_nonneg`,
  `exists_real_levelKSOS_hermitianQuadFormReal_of_nonneg`,
  `sosHierarchyVal_half_add_one_eq_genQuboOptVal`.
* Section 3: `IsLevelKSOS`, `sosHierarchyFeasible`, `sosHierarchyVal`,
  `genQuboOptVal_le_of_mem_sosHierarchyFeasible`, `genQuboOptVal_le_sosHierarchyVal`,
  `isLeast_sosHierarchyFeasible_genQuboOptVal`, `sosHierarchyVal_eq_genQuboOptVal`.
* Section 3 (`m = 3` monomial truncation remark): `mem_levelMonomials_three_iff`,
  `monomialEval_three_eq_prod_mul_prod_inv`.
* Section 3: `chordalCoverGraph_eq_cliqueUnionGraph`,
  `hasRunningIntersection_coverSet`, `isChordal_chordalCoverGraph`,
  `exists_eq_coverSet_of_maximal_isClique`.
* Section 3: `isLevelKSOS_of_nonneg_of_twoVarSupported`,
  `exists_mul_star_sos_of_nonneg_of_twoVarSupported`. (Note: Section 6 opening prose at
  `draft.tex:676` informally writes $\lceil n/2 \rceil$, whereas `\label{thm:main-intro}`, §1.1,
  and `draft.tex:684` all prove and discuss $\lfloor n/2 \rfloor + 1$.)

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2508_02006

/-! ### Chordality and maximal cliques of the covering graph -/

section ChordalCover

/-- `chordalCoverGraph m n` coincides with `SimpleGraph.cliqueUnionGraph (coverSet m n)`. -/
theorem chordalCoverGraph_eq_cliqueUnionGraph (m n : ℕ) :
    chordalCoverGraph m n = SimpleGraph.cliqueUnionGraph (coverSet m n) := by
  ext α β; rw [chordalCoverGraph_adj_iff, SimpleGraph.cliqueUnionGraph_adj]

/-- The ordered covering family `coverSet m n` satisfies the running intersection property. -/
theorem hasRunningIntersection_coverSet (m n : ℕ) :
    SimpleGraph.HasRunningIntersection (coverSet m n) := by
  rw [SimpleGraph.hasRunningIntersection_iff]
  intro j hj
  have : NeZero m := ⟨Nat.ne_of_gt (lt_trans hj j.isLt)⟩
  exact ⟨0, hj, coverSet_running_intersection hj⟩

/-- The clique-union covering graph `chordalCoverGraph m n` is chordal for all `m` and `n`. -/
theorem isChordal_chordalCoverGraph (m n : ℕ) : (chordalCoverGraph m n).IsChordal := by
  rw [chordalCoverGraph_eq_cliqueUnionGraph]
  exact SimpleGraph.isChordal_cliqueUnionGraph_of_hasRunningIntersection
    (hasRunningIntersection_coverSet m n)

/-- For `m ≠ 0`, every inclusion-maximal clique of `chordalCoverGraph m n` equals some
`coverSet m n j`. -/
theorem exists_eq_coverSet_of_maximal_isClique {m n : ℕ} [NeZero m]
    {C : Set (Fin n → ZMod m)} (hC : Maximal (chordalCoverGraph m n).IsClique C) :
    ∃ j : Fin m, C = coverSet m n j := by
  rw [chordalCoverGraph_eq_cliqueUnionGraph] at hC
  exact SimpleGraph.exists_eq_of_maximal_isClique_cliqueUnionGraph_of_hasRunningIntersection
    (hasRunningIntersection_coverSet m n) (iUnion_coverSet_eq_univ m n) (NeZero.pos m) hC

end ChordalCover

/-! ### Monomial evaluation and Pontryagin duality on $(\mathbb{Z}/m\mathbb{Z})^n$ -/

section MonomialEvalAndDuality

/-- Evaluation of the monomial $z^\alpha = \prod_{i=1}^n z_i^{\alpha_i}$ at $z \in \mathbb{C}^n$. -/
def monomialEval {m n : ℕ} (α : Fin n → ZMod m) (z : Fin n → ℂ) : ℂ :=
  ∏ i : Fin n, z i ^ (α i).val

/-- Definitional expansion of `monomialEval`. -/
theorem monomialEval_def {m n : ℕ} (α : Fin n → ZMod m) (z : Fin n → ℂ) :
    monomialEval α z = ∏ i : Fin n, z i ^ (α i).val := rfl

/-- Evaluating the zero exponent vector gives `1`. -/
@[simp]
theorem monomialEval_zero {m n : ℕ} (z : Fin n → ℂ) :
    monomialEval (0 : Fin n → ZMod m) z = 1 :=
  Finset.prod_eq_one fun _ _ ↦ by simp

private lemma pow_mod_of_mem_rootsOfUnitySet {m : ℕ} {w : ℂ}
    (hw : w ∈ rootsOfUnitySet m) (k : ℕ) : w ^ (k % m) = w ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k m]
  rw [pow_add, pow_mul, mem_rootsOfUnitySet.mp hw, one_pow, one_mul]

/-- On $B_m^n$ (`0 < m`), monomial evaluation converts exponent addition into multiplication. -/
theorem monomialEval_add_of_mem {m n : ℕ} (hm : 0 < m) (α β : Fin n → ZMod m)
    {z : Fin n → ℂ} (hz : z ∈ rootsOfUnityVecSet m n) :
    monomialEval (α + β) z = monomialEval α z * monomialEval β z := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [monomialEval_def, monomialEval_def, monomialEval_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Pi.add_apply, ZMod.val_add, pow_mod_of_mem_rootsOfUnitySet (hz i), pow_add]

/-- Every monomial evaluates to unit complex norm on $B_m^n$ (`0 < m`). -/
theorem norm_monomialEval_of_mem {m n : ℕ} (hm : 0 < m) (α : Fin n → ZMod m)
    {z : Fin n → ℂ} (hz : z ∈ rootsOfUnityVecSet m n) : ‖monomialEval α z‖ = 1 := by
  rw [monomialEval_def, norm_prod]
  exact Finset.prod_eq_one fun i _ ↦ by
    rw [norm_pow, norm_eq_one_of_mem_rootsOfUnitySet hm (hz i), one_pow]

/-- On $B_m^n$ (`0 < m`), negating the exponent vector conjugates the monomial value. -/
theorem monomialEval_neg_of_mem {m n : ℕ} (hm : 0 < m) (α : Fin n → ZMod m)
    {z : Fin n → ℂ} (hz : z ∈ rootsOfUnityVecSet m n) :
    monomialEval (-α) z = star (monomialEval α z) := by
  have hmul : monomialEval α z * monomialEval (-α) z = 1 := by
    rw [← monomialEval_add_of_mem hm α (-α) hz, add_neg_cancel, monomialEval_zero]
  have hstar : monomialEval α z * star (monomialEval α z) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_monomialEval_of_mem hm α hz]; simp
  exact mul_left_cancel₀ (fun h0 ↦ by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul)
    (hmul.trans hstar.symm)

/-- Evaluating `Pi.single i 1` at `z ∈ B_m^n` (`0 < m`) recovers the coordinate `z i`. -/
theorem monomialEval_single_one_of_mem {m n : ℕ} (hm : 0 < m) (i : Fin n)
    {z : Fin n → ℂ} (hz : z ∈ rootsOfUnityVecSet m n) :
    monomialEval (Pi.single i (1 : ZMod m)) z = z i := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [monomialEval_def, Finset.prod_eq_single i]
  · rw [Pi.single_eq_same, show (1 : ZMod m).val = 1 % m by simpa using ZMod.val_natCast (n := m) 1,
      pow_mod_of_mem_rootsOfUnitySet (hz i), pow_one]
  · intro j _ hji; rw [Pi.single_eq_of_ne hji, ZMod.val_zero, pow_zero]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

private lemma zmodToRoot_sum {m : ℕ} (hm : 0 < m) {ι : Type*} (s : Finset ι)
    (f : ι → ZMod m) : zmodToRoot m (∑ i ∈ s, f i) = ∏ i ∈ s, zmodToRoot m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zmodToRoot_zero hm]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zmodToRoot_add hm, ih]

/-- Pulling back `monomialEval α` along `zmodVecToRootVec m` yields the character
`x ↦ zmodToRoot m (∑ i, α i * x i)`. -/
theorem monomialEval_zmodVecToRootVec {m n : ℕ} (hm : 0 < m) (α x : Fin n → ZMod m) :
    monomialEval α (zmodVecToRootVec m x) = zmodToRoot m (∑ i : Fin n, α i * x i) := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [monomialEval_def, zmodToRoot_sum hm]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [zmodVecToRootVec_apply, ← zmodToRoot_nsmul hm, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- The additive character on $(\mathbb{Z}/m\mathbb{Z})^n$ associated with an exponent vector
$\alpha : \mathrm{Fin}\ n \to \mathrm{ZMod}\ m$ for `0 < m`. -/
noncomputable def monomialAddChar {m n : ℕ} (hm : 0 < m) (α : Fin n → ZMod m) :
    AddChar (Fin n → ZMod m) ℂ where
  toFun x := zmodToRoot m (∑ i : Fin n, α i * x i)
  map_zero_eq_one' := by simp [zmodToRoot_zero hm]
  map_add_eq_mul' x y := by
    simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]; exact zmodToRoot_add hm _ _

/-- Pointwise evaluation formula for `monomialAddChar`. -/
@[simp]
theorem monomialAddChar_apply {m n : ℕ} (hm : 0 < m) (α x : Fin n → ZMod m) :
    monomialAddChar hm α x = zmodToRoot m (∑ i : Fin n, α i * x i) := rfl

/-- `monomialAddChar hm α` agrees with `monomialEval α` composed with `zmodVecToRootVec m`. -/
theorem monomialAddChar_eq_monomialEval {m n : ℕ} (hm : 0 < m) (α x : Fin n → ZMod m) :
    monomialAddChar hm α x = monomialEval α (zmodVecToRootVec m x) :=
  (monomialEval_zmodVecToRootVec hm α x).symm

/-- `monomialAddChar hm` is additive in the exponent vector. -/
theorem monomialAddChar_add {m n : ℕ} (hm : 0 < m) (α β : Fin n → ZMod m) :
    monomialAddChar hm (α + β) = monomialAddChar hm α + monomialAddChar hm β := by
  ext x
  simp only [monomialAddChar_apply, AddChar.add_apply, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]
  exact zmodToRoot_add hm _ _

/-- `monomialAddChar hm` is injective on `Fin n → ZMod m` for `0 < m`. -/
theorem monomialAddChar_injective {m n : ℕ} (hm : 0 < m) :
    Function.Injective (monomialAddChar (n := n) hm) := by
  classical
  intro α β hαβ
  funext i
  let eᵢ : Fin n → ZMod m := Pi.single i (1 : ZMod m)
  have hpt := DFunLike.congr_fun hαβ eᵢ
  have hsum (γ : Fin n → ZMod m) : ∑ j : Fin n, γ j * eᵢ j = γ i := by
    rw [Finset.sum_eq_single i]
    · simp [eᵢ]
    · intro j _ hji; simp [eᵢ, Pi.single_eq_of_ne hji]
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  simp only [monomialAddChar_apply, hsum] at hpt
  exact zmodToRoot_injective hm hpt

/-- `monomialAddChar hm` is bijective from `Fin n → ZMod m` onto `AddChar (Fin n → ZMod m) ℂ`. -/
theorem monomialAddChar_bijective {m n : ℕ} (hm : 0 < m) :
    Function.Bijective (monomialAddChar (n := n) hm) := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨monomialAddChar_injective hm, (AddChar.card_eq (α := Fin n → ZMod m)).symm⟩

/-- Canonical Pontryagin dual additive isomorphism
$(\mathbb{Z}/m\mathbb{Z})^n \simeq_+ \mathrm{AddChar}((\mathbb{Z}/m\mathbb{Z})^n, \mathbb{C})$
for `0 < m`. -/
noncomputable def monomialAddCharEquiv {m n : ℕ} (hm : 0 < m) :
    (Fin n → ZMod m) ≃+ AddChar (Fin n → ZMod m) ℂ :=
  AddEquiv.ofBijective
    ({ toFun := monomialAddChar hm
       map_zero' := by ext x; simp [zmodToRoot_zero hm]
       map_add' := monomialAddChar_add hm } :
      (Fin n → ZMod m) →+ AddChar (Fin n → ZMod m) ℂ)
    (monomialAddChar_bijective hm)

/-- Evaluation formula for `monomialAddCharEquiv`. -/
@[simp]
theorem monomialAddCharEquiv_apply {m n : ℕ} (hm : 0 < m) (α : Fin n → ZMod m) :
    monomialAddCharEquiv hm α = monomialAddChar hm α := rfl

end MonomialEvalAndDuality

/-! ### Monomial symmetry, $m = 3$ truncation, support, and sums of squares -/

section MonomialSymmetryAndThree

/-- Negating an exponent vector sends `expCount α j` to `expCount α (-j)`. -/
theorem expCount_neg {m n : ℕ} (α : Fin n → ZMod m) (j : ZMod m) :
    expCount (-α) j = expCount α (-j) := by
  rw [expCount_def, expCount_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply, neg_eq_iff_eq_neg]

/-- The level-$k$ monomial set `levelMonomials m n k` is symmetric under negation. -/
theorem neg_mem_levelMonomials_iff {m n k : ℕ} {α : Fin n → ZMod m} :
    -α ∈ levelMonomials m n k ↔ α ∈ levelMonomials m n k := by
  simp only [mem_levelMonomials_iff, expCount_neg]
  exact ⟨fun h j hj ↦ by simpa using h (-j) (neg_ne_zero.mpr hj),
    fun h j hj ↦ h (-j) (neg_ne_zero.mpr hj)⟩

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  have hlt := ZMod.val_lt x
  have h012 : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
  rcases h012 with h | h | h
  · exact Or.inl (by rw [← ZMod.natCast_zmod_val x, h]; rfl)
  · exact Or.inr (Or.inl (by rw [← ZMod.natCast_zmod_val x, h]; rfl))
  · exact Or.inr (Or.inr (by rw [← ZMod.natCast_zmod_val x, h]; rfl))

/-- For $m = 3$, an exponent vector lies in `levelMonomials 3 n k` if and only if it decomposes
into disjoint subsets `A, B ⊆ Fin n` of cardinalities at most `k` corresponding to exponents `+1`
and `-1` (`2` mod `3`). -/
theorem mem_levelMonomials_three_iff {n k : ℕ} {α : Fin n → ZMod 3} :
    α ∈ levelMonomials 3 n k ↔
      ∃ A B : Finset (Fin n), Disjoint A B ∧ A.card ≤ k ∧ B.card ≤ k ∧
        ∀ i : Fin n, α i = (if i ∈ A then (1 : ZMod 3) else 0) -
          (if i ∈ B then (1 : ZMod 3) else 0) := by
  constructor
  · intro hα
    let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ α i = 1
    let B : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ α i = 2
    refine ⟨A, B, Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ absurd (h1.symm.trans h2) (by decide),
      by simpa [A, expCount_def] using hα 1 (by decide),
      by simpa [B, expCount_def] using hα 2 (by decide), fun i ↦ ?_⟩
    rcases zmod3_cases (α i) with h | h | h <;>
      · simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, h]; decide
  · rintro ⟨A, B, hdisj, hA, hB, hα⟩
    rw [mem_levelMonomials_iff]
    intro j hj
    rcases zmod3_cases j with rfl | rfl | rfl
    · exact (hj rfl).elim
    · have hfilt : (Finset.univ.filter fun i : Fin n ↦ α i = (1 : ZMod 3)) = A := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hα i]
        by_cases hiA : i ∈ A
        · simp [hiA, Finset.disjoint_left.mp hdisj hiA]
        · by_cases hiB : i ∈ B <;>
            · simp only [hiA, hiB, ↓reduceIte, zero_sub, sub_self, iff_false]; decide
      rw [expCount_def, hfilt]; exact hA
    · have hfilt : (Finset.univ.filter fun i : Fin n ↦ α i = (2 : ZMod 3)) = B := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hα i]
        by_cases hiB : i ∈ B
        · simp only [hiB, Finset.disjoint_right.mp hdisj hiB, ↓reduceIte, zero_sub, iff_true]
          decide
        · by_cases hiA : i ∈ A <;>
            · simp only [hiA, hiB, ↓reduceIte, sub_zero, sub_self, iff_false]; decide
      rw [expCount_def, hfilt]; exact hB

/-- On $B_3^n$, a monomial with disjoint `+1` / `-1` support sets `A` and `B` evaluates to
`(∏ i ∈ A, z i) * (∏ i ∈ B, (z i)⁻¹)`. -/
theorem monomialEval_three_eq_prod_mul_prod_inv {n : ℕ} {α : Fin n → ZMod 3}
    {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (hα : ∀ i : Fin n, α i = (if i ∈ A then (1 : ZMod 3) else 0) -
      (if i ∈ B then (1 : ZMod 3) else 0))
    {z : Fin n → ℂ} (hz : z ∈ rootsOfUnityVecSet 3 n) :
    monomialEval α z = (∏ i ∈ A, z i) * (∏ i ∈ B, (z i)⁻¹) := by
  have hprod (S : Finset (Fin n)) (u : Fin n → ℂ) :
      ∏ i ∈ S, u i = ∏ i : Fin n, if i ∈ S then u i else 1 := by
    rw [← Finset.prod_filter]; congr 1; ext i; simp
  rw [monomialEval_def, hprod A z, hprod B (fun i ↦ (z i)⁻¹), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hiA : i ∈ A
  · have hiB : i ∉ B := Finset.disjoint_left.mp hdisj hiA
    have hαi : α i = 1 := by simp [hα i, hiA, hiB]
    simp [hiA, hiB, hαi, show (1 : ZMod 3).val = 1 by decide]
  · by_cases hiB : i ∈ B
    · have hαi : α i = (2 : ZMod 3) := by
        rw [hα i]; simp only [hiA, ↓reduceIte, hiB, zero_sub]; decide
      have hsq : z i ^ 2 = (z i)⁻¹ := eq_inv_of_mul_eq_one_right
        (by calc z i * z i ^ 2 = z i ^ 3 := by ring
          _ = 1 := mem_rootsOfUnitySet.mp (hz i))
      simp [hiA, hiB, hαi, show (2 : ZMod 3).val = 2 by decide, hsq]
    · simp [hiA, hiB, show α i = 0 by simp [hα i, hiA, hiB]]

end MonomialSymmetryAndThree

section MonomialSupport

/-- A function `g : (Fin n → ℂ) → ℂ` is monomial-supported on `S : Set (Fin n → ZMod m)` over
$B_m^n$ (`m ≠ 0`) if it agrees on $B_m^n$ with a complex linear combination of monomials
`monomialEval α` with `α ∈ S`. -/
def IsMonomialSupportedOn (m n : ℕ) [NeZero m] (g : (Fin n → ℂ) → ℂ)
    (S : Set (Fin n → ZMod m)) : Prop :=
  ∃ c : (Fin n → ZMod m) → ℂ, (∀ α, α ∉ S → c α = 0) ∧
    ∀ z ∈ rootsOfUnityVecSet m n, g z = ∑ α : Fin n → ZMod m, c α * monomialEval α z

/-- Definitional expansion of `IsMonomialSupportedOn`. -/
theorem isMonomialSupportedOn_def (m n : ℕ) [NeZero m] (g : (Fin n → ℂ) → ℂ)
    (S : Set (Fin n → ZMod m)) :
    IsMonomialSupportedOn m n g S =
      ∃ c : (Fin n → ZMod m) → ℂ, (∀ α, α ∉ S → c α = 0) ∧
        ∀ z ∈ rootsOfUnityVecSet m n, g z = ∑ α : Fin n → ZMod m, c α * monomialEval α z := rfl

/-- The zero function is monomial-supported on every exponent set `S`. -/
theorem isMonomialSupportedOn_zero (m n : ℕ) [NeZero m] (S : Set (Fin n → ZMod m)) :
    IsMonomialSupportedOn m n 0 S :=
  ⟨0, fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩

variable {m n : ℕ} [NeZero m]

/-- Logical characterization of `IsMonomialSupportedOn`. -/
theorem isMonomialSupportedOn_iff {g : (Fin n → ℂ) → ℂ} {S : Set (Fin n → ZMod m)} :
    IsMonomialSupportedOn m n g S ↔
      ∃ c : (Fin n → ZMod m) → ℂ, (∀ α, α ∉ S → c α = 0) ∧
        ∀ z ∈ rootsOfUnityVecSet m n, g z = ∑ α : Fin n → ZMod m, c α * monomialEval α z :=
  Iff.rfl

/-- Monomial support depends only on values on $B_m^n$. -/
theorem IsMonomialSupportedOn.congr {g₁ g₂ : (Fin n → ℂ) → ℂ} {S : Set (Fin n → ZMod m)}
    (hg₁ : IsMonomialSupportedOn m n g₁ S) (heq : ∀ z ∈ rootsOfUnityVecSet m n, g₁ z = g₂ z) :
    IsMonomialSupportedOn m n g₂ S :=
  let ⟨c, hc, hsum⟩ := hg₁; ⟨c, hc, fun z hz ↦ (heq z hz).symm.trans (hsum z hz)⟩

/-- `IsMonomialSupportedOn` is closed under pointwise addition. -/
theorem IsMonomialSupportedOn.add {g₁ g₂ : (Fin n → ℂ) → ℂ} {S : Set (Fin n → ZMod m)}
    (hg₁ : IsMonomialSupportedOn m n g₁ S) (hg₂ : IsMonomialSupportedOn m n g₂ S) :
    IsMonomialSupportedOn m n (g₁ + g₂) S :=
  let ⟨c₁, hc₁, h₁⟩ := hg₁; let ⟨c₂, hc₂, h₂⟩ := hg₂
  ⟨c₁ + c₂, fun α hα ↦ by simp [hc₁ α hα, hc₂ α hα], fun z hz ↦ by
    simp only [Pi.add_apply, h₁ z hz, h₂ z hz, add_mul, Finset.sum_add_distrib]⟩

/-- `IsMonomialSupportedOn` is closed under complex scalar multiplication. -/
theorem IsMonomialSupportedOn.smul (a : ℂ) {g : (Fin n → ℂ) → ℂ} {S : Set (Fin n → ZMod m)}
    (hg : IsMonomialSupportedOn m n g S) : IsMonomialSupportedOn m n (a • g) S :=
  let ⟨c, hc, hsum⟩ := hg
  ⟨a • c, fun α hα ↦ by simp [hc α hα], fun z hz ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hsum z hz, Finset.mul_sum, mul_assoc]⟩

/-- `IsMonomialSupportedOn` is closed under pointwise negation. -/
theorem IsMonomialSupportedOn.neg {g : (Fin n → ℂ) → ℂ} {S : Set (Fin n → ZMod m)}
    (hg : IsMonomialSupportedOn m n g S) : IsMonomialSupportedOn m n (-g) S := by
  rw [show -g = (-1 : ℂ) • g by ext z; simp]; exact hg.smul (-1)

/-- `IsMonomialSupportedOn` is closed under pointwise subtraction. -/
theorem IsMonomialSupportedOn.sub {g₁ g₂ : (Fin n → ℂ) → ℂ} {S : Set (Fin n → ZMod m)}
    (hg₁ : IsMonomialSupportedOn m n g₁ S) (hg₂ : IsMonomialSupportedOn m n g₂ S) :
    IsMonomialSupportedOn m n (g₁ - g₂) S :=
  (sub_eq_add_neg g₁ g₂).symm ▸ hg₁.add hg₂.neg

/-- Monotonicity of `IsMonomialSupportedOn` in the support set `S ⊆ T`. -/
theorem IsMonomialSupportedOn.mono {g : (Fin n → ℂ) → ℂ} {S T : Set (Fin n → ZMod m)}
    (hg : IsMonomialSupportedOn m n g S) (hST : S ⊆ T) : IsMonomialSupportedOn m n g T :=
  let ⟨c, hc, hsum⟩ := hg; ⟨c, fun α hα ↦ hc α (fun h ↦ hα (hST h)), hsum⟩

/-- A single monomial `monomialEval α` with `α ∈ S` is monomial-supported on `S`. -/
theorem isMonomialSupportedOn_monomialEval {α : Fin n → ZMod m} {S : Set (Fin n → ZMod m)}
    (hα : α ∈ S) : IsMonomialSupportedOn m n (monomialEval α) S := by
  classical
  exact ⟨fun β ↦ if β = α then 1 else 0,
    fun β hβ ↦ by simp [show β ≠ α from fun h ↦ hβ (h ▸ hα)], fun _ _ ↦ by simp⟩

/-- Any complex constant function is monomial-supported on any exponent set containing `0`. -/
theorem isMonomialSupportedOn_const {S : Set (Fin n → ZMod m)}
    (h0 : (0 : Fin n → ZMod m) ∈ S) (a : ℂ) : IsMonomialSupportedOn m n (fun _ ↦ a) S := by
  rw [show (fun _ : Fin n → ℂ ↦ a) = a • monomialEval (0 : Fin n → ZMod m) by ext z; simp]
  exact (isMonomialSupportedOn_monomialEval h0).smul a

/-- Finite sums of functions monomial-supported on `S` remain monomial-supported on `S`. -/
theorem IsMonomialSupportedOn.sum {ι : Type*} {s : Finset ι} {g : ι → (Fin n → ℂ) → ℂ}
    {S : Set (Fin n → ZMod m)} (hg : ∀ i ∈ s, IsMonomialSupportedOn m n (g i) S) :
    IsMonomialSupportedOn m n (fun z ↦ ∑ i ∈ s, g i z) S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (isMonomialSupportedOn_zero m n S).congr fun _ _ ↦ by simp
  | insert a s ha ih =>
    rw [show (fun z ↦ ∑ i ∈ insert a s, g i z) = g a + fun z ↦ ∑ i ∈ s, g i z by
      ext z; simp [Finset.sum_insert ha]]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Pointwise complex conjugation reflects monomial support from `S` to `-S`. -/
theorem IsMonomialSupportedOn.conj {g : (Fin n → ℂ) → ℂ} {S : Set (Fin n → ZMod m)}
    (hg : IsMonomialSupportedOn m n g S) :
    IsMonomialSupportedOn m n (fun z ↦ star (g z)) (-S) := by
  obtain ⟨c, hc, hsum⟩ := hg
  refine ⟨fun α ↦ star (c (-α)),
    fun α hα ↦ by simp [hc (-α) (fun h ↦ hα (Set.mem_neg.mpr h))], fun z hz ↦ ?_⟩
  dsimp only
  rw [hsum z hz, star_sum]
  calc ∑ α : Fin n → ZMod m, star (c α * monomialEval α z)
      = ∑ α : Fin n → ZMod m, star (c α) * monomialEval (-α) z :=
        Finset.sum_congr rfl fun α _ ↦ by
          rw [star_mul', monomialEval_neg_of_mem (NeZero.pos m) α hz]
    _ = ∑ α : Fin n → ZMod m, star (c (-α)) * monomialEval α z :=
        Fintype.sum_equiv (Equiv.neg (Fin n → ZMod m)) _ _ fun α ↦ by simp

/-- If `-S ⊆ S`, then the real part of any function supported on `S` is supported on `S`. -/
theorem IsMonomialSupportedOn.re_of_neg_subset {g : (Fin n → ℂ) → ℂ} {S : Set (Fin n → ZMod m)}
    (hS : -S ⊆ S) (hg : IsMonomialSupportedOn m n g S) :
    IsMonomialSupportedOn m n (fun z ↦ ((g z).re : ℂ)) S := by
  have hfun : (fun z ↦ ((g z).re : ℂ)) = (2 : ℂ)⁻¹ • (g + fun z ↦ star (g z)) := by
    ext z; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.star_def, Complex.add_conj]
    push_cast; ring
  rw [hfun]; exact (hg.add (hg.conj.mono hS)).smul (2 : ℂ)⁻¹

/-- If `-S ⊆ S`, then the imaginary part of any function supported on `S` is supported on `S`. -/
theorem IsMonomialSupportedOn.im_of_neg_subset {g : (Fin n → ℂ) → ℂ} {S : Set (Fin n → ZMod m)}
    (hS : -S ⊆ S) (hg : IsMonomialSupportedOn m n g S) :
    IsMonomialSupportedOn m n (fun z ↦ ((g z).im : ℂ)) S := by
  have hfun : (fun z ↦ ((g z).im : ℂ)) = (2 * Complex.I)⁻¹ • (g - fun z ↦ star (g z)) := by
    ext z; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.star_def, Complex.sub_conj]
    have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    push_cast; field_simp [hI]
  rw [hfun]; exact (hg.sub (hg.conj.mono hS)).smul (2 * Complex.I)⁻¹

/-- `IsMonomialSupportedOn` is equivalent to `Optimization.SumOfSquares.IsFourierSupportedOn`
after pulling back to $(\mathbb{Z}/m\mathbb{Z})^n$ along `zmodVecToRootVec` and transporting the
support via `monomialAddCharEquiv`. -/
theorem isMonomialSupportedOn_iff_isFourierSupportedOn {g : (Fin n → ℂ) → ℂ}
    {S : Set (Fin n → ZMod m)} :
    IsMonomialSupportedOn m n g S ↔
      Optimization.SumOfSquares.IsFourierSupportedOn
        (g ∘ zmodVecToRootVec m) (monomialAddCharEquiv (NeZero.pos m) '' S) := by
  let e := monomialAddCharEquiv (n := n) (NeZero.pos m)
  rw [isMonomialSupportedOn_iff, Optimization.SumOfSquares.isFourierSupportedOn_iff_exists_sum]
  constructor
  · rintro ⟨c, hc, hsum⟩
    refine ⟨fun χ ↦ c (e.symm χ),
      fun χ hχ ↦ hc (e.symm χ) (fun hmem ↦ hχ ⟨e.symm χ, hmem, e.apply_symm_apply χ⟩),
      fun x ↦ ?_⟩
    simp only [Function.comp_apply]
    rw [hsum (zmodVecToRootVec m x) (zmodVecToRootVec_mem (NeZero.pos m) x)]
    refine Fintype.sum_equiv e.toEquiv _ _ fun α ↦ ?_
    change c α * monomialEval α (zmodVecToRootVec m x) = c (e.symm (e α)) * e α x
    rw [e.symm_apply_apply, monomialEval_zmodVecToRootVec (NeZero.pos m) α x]; rfl
  · rintro ⟨d, hd, hsum⟩
    refine ⟨fun α ↦ d (e α),
      fun α hα ↦ hd (e α) (by rintro ⟨β, hβ, hEq⟩; exact hα ((e.injective hEq) ▸ hβ)),
      fun z hz ↦ ?_⟩
    rw [← range_zmodVecToRootVec (NeZero.pos m)] at hz
    obtain ⟨x, rfl⟩ := hz
    have hx := hsum x; simp only [Function.comp_apply] at hx; rw [hx]
    refine (Fintype.sum_equiv e.toEquiv _ _ fun α ↦ ?_).symm
    change d (e α) * monomialEval α (zmodVecToRootVec m x) = d (e α) * e α x
    rw [monomialEval_zmodVecToRootVec (NeZero.pos m) α x]; rfl

/-- `IsMonomialSupportedOn m n g S` holds if and only if the restriction of `g` to $B_m^n$ belongs
to the complex linear span of `{monomialEval α | α ∈ S}` on $B_m^n$. -/
theorem isMonomialSupportedOn_iff_mem_span {g : (Fin n → ℂ) → ℂ} {S : Set (Fin n → ZMod m)} :
    IsMonomialSupportedOn m n g S ↔
      (fun z : rootsOfUnityVecSet m n ↦ g z.1) ∈
        Submodule.span ℂ
          ((fun α (z : rootsOfUnityVecSet m n) ↦ monomialEval α z.1) '' S) := by
  constructor
  · rintro ⟨c, hc, hsum⟩
    have hEq : (fun z : rootsOfUnityVecSet m n ↦ g z.1) =
        ∑ α : Fin n → ZMod m, c α • fun z : rootsOfUnityVecSet m n ↦ monomialEval α z.1 := by
      ext z; rw [hsum z.1 z.2, Finset.sum_apply]; rfl
    rw [hEq]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    by_cases hα : α ∈ S
    · exact Submodule.smul_mem _ (c α) (Submodule.subset_span ⟨α, hα, rfl⟩)
    · rw [hc α hα, zero_smul]; exact Submodule.zero_mem _
  · intro hmem
    let P : (rootsOfUnityVecSet m n → ℂ) → Prop := fun h ↦
      ∃ c : (Fin n → ZMod m) → ℂ, (∀ α, α ∉ S → c α = 0) ∧
        ∀ z : rootsOfUnityVecSet m n, h z = ∑ α : Fin n → ZMod m, c α * monomialEval α z.1
    have hP : P (fun z : rootsOfUnityVecSet m n ↦ g z.1) := by
      refine Submodule.span_induction (p := fun h _ ↦ P h) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨α, hα, rfl⟩; classical
        exact ⟨fun β ↦ if β = α then 1 else 0,
          fun β hβ ↦ by simp [show β ≠ α from fun h ↦ hβ (h ▸ hα)], fun _ ↦ by simp⟩
      · exact ⟨0, fun _ _ ↦ rfl, fun _ ↦ by simp⟩
      · rintro _ _ _ _ ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩
        exact ⟨c₁ + c₂, fun α hα ↦ by simp [hc₁ α hα, hc₂ α hα],
          fun z ↦ by simp only [Pi.add_apply, h₁ z, h₂ z, add_mul, Finset.sum_add_distrib]⟩
      · rintro a _ _ ⟨c, hc, hsum⟩
        exact ⟨a • c, fun α hα ↦ by simp [hc α hα],
          fun z ↦ by simp only [Pi.smul_apply, smul_eq_mul, hsum z, Finset.mul_sum, mul_assoc]⟩
    exact let ⟨c, hc, hsum⟩ := hP; ⟨c, hc, fun z hz ↦ hsum ⟨z, hz⟩⟩

end MonomialSupport

section MonomialSOS

/-- A real-valued function `f : (Fin n → ℂ) → ℝ` is a monomial sum of squares supported on
`T : Set (Fin n → ZMod m)` over $B_m^n$ (`m ≠ 0`) if `f z = ∑ j : Fin r, ‖g j z‖ ^ 2` on $B_m^n$
with each `g j` monomial-supported on `T`. -/
def IsMonomialSOS (m n : ℕ) [NeZero m] (f : (Fin n → ℂ) → ℝ)
    (T : Set (Fin n → ZMod m)) : Prop :=
  ∃ (r : ℕ) (g : Fin r → (Fin n → ℂ) → ℂ),
    (∀ j, IsMonomialSupportedOn m n (g j) T) ∧
    ∀ z ∈ rootsOfUnityVecSet m n, f z = ∑ j : Fin r, ‖g j z‖ ^ 2

/-- Definitional expansion of `IsMonomialSOS`. -/
theorem isMonomialSOS_def (m n : ℕ) [NeZero m] (f : (Fin n → ℂ) → ℝ)
    (T : Set (Fin n → ZMod m)) :
    IsMonomialSOS m n f T =
      ∃ (r : ℕ) (g : Fin r → (Fin n → ℂ) → ℂ),
        (∀ j, IsMonomialSupportedOn m n (g j) T) ∧
        ∀ z ∈ rootsOfUnityVecSet m n, f z = ∑ j : Fin r, ‖g j z‖ ^ 2 := rfl

/-- A real-valued function `f` is a level-$k$ sum of squares on $B_m^n$ (`m ≠ 0`) if it is a
monomial sum of squares supported on `levelMonomials m n k`. -/
def IsLevelKSOS (m n k : ℕ) [NeZero m] (f : (Fin n → ℂ) → ℝ) : Prop :=
  IsMonomialSOS m n f (levelMonomials m n k)

/-- Definitional expansion of `IsLevelKSOS`. -/
theorem isLevelKSOS_def (m n k : ℕ) [NeZero m] (f : (Fin n → ℂ) → ℝ) :
    IsLevelKSOS m n k f = IsMonomialSOS m n f (levelMonomials m n k) := rfl

variable {m n : ℕ} [NeZero m]

/-- Logical characterization of `IsMonomialSOS`. -/
theorem isMonomialSOS_iff {f : (Fin n → ℂ) → ℝ} {T : Set (Fin n → ZMod m)} :
    IsMonomialSOS m n f T ↔
      ∃ (r : ℕ) (g : Fin r → (Fin n → ℂ) → ℂ),
        (∀ j, IsMonomialSupportedOn m n (g j) T) ∧
        ∀ z ∈ rootsOfUnityVecSet m n, f z = ∑ j : Fin r, ‖g j z‖ ^ 2 := Iff.rfl

/-- Complex Hermitian-square form of `IsMonomialSOS`: `(f z : ℂ) = ∑ j, g j z * star (g j z)`. -/
theorem isMonomialSOS_iff_complex_mul_star {f : (Fin n → ℂ) → ℝ} {T : Set (Fin n → ZMod m)} :
    IsMonomialSOS m n f T ↔
      ∃ (r : ℕ) (g : Fin r → (Fin n → ℂ) → ℂ),
        (∀ j, IsMonomialSupportedOn m n (g j) T) ∧
        ∀ z ∈ rootsOfUnityVecSet m n, (f z : ℂ) = ∑ j : Fin r, g j z * star (g j z) := by
  have hmul (w : ℂ) : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  refine ⟨fun ⟨r, g, hsupp, hEq⟩ ↦ ⟨r, g, hsupp, fun z hz ↦ ?_⟩,
    fun ⟨r, g, hsupp, hEq⟩ ↦ ⟨r, g, hsupp, fun z hz ↦ ?_⟩⟩
  · rw [hEq z hz, Complex.ofReal_sum]; exact Finset.sum_congr rfl fun j _ ↦ (hmul (g j z)).symm
  · apply Complex.ofReal_injective
    rw [hEq z hz, Complex.ofReal_sum]; exact Finset.sum_congr rfl fun j _ ↦ hmul (g j z)

/-- Every monomial sum of squares is nonnegative at every point of $B_m^n$. -/
theorem nonneg_of_isMonomialSOS {f : (Fin n → ℂ) → ℝ} {T : Set (Fin n → ZMod m)}
    (hf : IsMonomialSOS m n f T) {z : Fin n → ℂ} (hz : z ∈ rootsOfUnityVecSet m n) : 0 ≤ f z :=
  let ⟨_, g, _, hEq⟩ := hf; (hEq z hz).symm ▸ Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖g j z‖

/-- Monotonicity of `IsMonomialSOS` with respect to support inclusion `T₁ ⊆ T₂`. -/
theorem IsMonomialSOS.mono {f : (Fin n → ℂ) → ℝ} {T₁ T₂ : Set (Fin n → ZMod m)}
    (hf : IsMonomialSOS m n f T₁) (hT : T₁ ⊆ T₂) : IsMonomialSOS m n f T₂ :=
  let ⟨r, g, hsupp, hEq⟩ := hf; ⟨r, g, fun j ↦ (hsupp j).mono hT, hEq⟩

/-- `IsMonomialSOS` on $B_m^n$ is equivalent to `Optimization.SumOfSquares.IsFourierSOS` on
$(\mathbb{Z}/m\mathbb{Z})^n$ under `zmodVecToRootVec` and `monomialAddCharEquiv`. -/
theorem isMonomialSOS_iff_isFourierSOS {f : (Fin n → ℂ) → ℝ} {T : Set (Fin n → ZMod m)} :
    IsMonomialSOS m n f T ↔
      Optimization.SumOfSquares.IsFourierSOS
        (f ∘ zmodVecToRootVec m) (monomialAddCharEquiv (NeZero.pos m) '' T) := by
  classical
  rw [isMonomialSOS_iff, Optimization.SumOfSquares.isFourierSOS_iff]
  constructor
  · rintro ⟨r, g, hsupp, hEq⟩
    exact ⟨r, fun j ↦ g j ∘ zmodVecToRootVec m,
      fun j ↦ isMonomialSupportedOn_iff_isFourierSupportedOn.mp (hsupp j),
      fun x ↦ hEq _ (zmodVecToRootVec_mem (NeZero.pos m) x)⟩
  · rintro ⟨r, g', hsupp, hEq⟩
    let g : Fin r → (Fin n → ℂ) → ℂ := fun j z ↦
      if hz : z ∈ rootsOfUnityVecSet m n then
        g' j ((zmodVecEquivRootsOfUnityVec (NeZero.pos m)).symm ⟨z, hz⟩)
      else 0
    have hcomp (j : Fin r) : g j ∘ zmodVecToRootVec m = g' j := by
      ext x; simp only [Function.comp_apply, g, zmodVecToRootVec_mem (NeZero.pos m) x, ↓reduceDIte,
        zmodVecEquivRootsOfUnityVec_symm_zmodVecToRootVec]
    refine ⟨r, g,
      fun j ↦ by rw [isMonomialSupportedOn_iff_isFourierSupportedOn, hcomp j]; exact hsupp j,
      fun z hz ↦ ?_⟩
    rw [← range_zmodVecToRootVec (NeZero.pos m)] at hz
    obtain ⟨x, rfl⟩ := hz
    have hpt := hEq x; simp only [Function.comp_apply] at hpt; rw [hpt]
    exact Finset.sum_congr rfl fun j _ ↦ by
      have hgj : g j (zmodVecToRootVec m x) = g' j x := congrFun (hcomp j) x; rw [hgj]

/-- Logical characterization of `IsLevelKSOS`. -/
theorem isLevelKSOS_iff {k : ℕ} {f : (Fin n → ℂ) → ℝ} :
    IsLevelKSOS m n k f ↔ IsMonomialSOS m n f (levelMonomials m n k) := Iff.rfl

/-- Monotonicity of `IsLevelKSOS` in the hierarchy level `k`. -/
theorem IsLevelKSOS.mono {k₁ k₂ : ℕ} {f : (Fin n → ℂ) → ℝ}
    (hf : IsLevelKSOS m n k₁ f) (hk : k₁ ≤ k₂) : IsLevelKSOS m n k₂ f :=
  IsMonomialSOS.mono hf (levelMonomials_mono hk)

/-- Any level-$k$ sum of squares admits a certificate using real-valued functions supported on
`levelMonomials m n k`, splitting each complex certificate into real and imaginary parts. -/
theorem IsLevelKSOS.exists_real_sq_sum {k : ℕ} {f : (Fin n → ℂ) → ℝ} (hf : IsLevelKSOS m n k f) :
    ∃ (r : ℕ) (g : Fin r → (Fin n → ℂ) → ℝ),
      (∀ j, IsMonomialSupportedOn m n (fun z ↦ (g j z : ℂ)) (levelMonomials m n k)) ∧
      ∀ z ∈ rootsOfUnityVecSet m n, f z = ∑ j : Fin r, (g j z) ^ 2 := by
  obtain ⟨r, h, hsupp, hEq⟩ := hf
  have hneg : -(levelMonomials m n k) ⊆ levelMonomials m n k := fun _ hα ↦
    neg_mem_levelMonomials_iff.mp (Set.mem_neg.mp hα)
  refine ⟨r + r, Fin.addCases (fun j z ↦ (h j z).re) (fun j z ↦ (h j z).im), fun j ↦ ?_,
    fun z hz ↦ ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa only [Fin.addCases_left] using (hsupp i).re_of_neg_subset hneg
    · simpa only [Fin.addCases_right] using (hsupp i).im_of_neg_subset hneg
  · rw [hEq z hz, Fin.sum_univ_add]; simp_rw [Fin.addCases_left, Fin.addCases_right]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

end MonomialSOS

/-! ### Main convergence theorem for two-variable functions -/

section MainConvergence

variable {m n : ℕ} [NeZero m]

/-- Every nonnegative real-valued function on $B_m^n$ (`m ≠ 0`) whose complexification is
monomial-supported on two-variable monomials admits a level-$(\lfloor n/2 \rfloor + 1)$
sum-of-squares certificate. -/
theorem isLevelKSOS_of_nonneg_of_twoVarSupported {f : (Fin n → ℂ) → ℝ}
    (hf_nonneg : ∀ z ∈ rootsOfUnityVecSet m n, 0 ≤ f z)
    (hf_supp : IsMonomialSupportedOn m n (fun z ↦ (f z : ℂ)) (twoVarSupport m n)) :
    IsLevelKSOS m n (n / 2 + 1) f := by
  classical
  let e := monomialAddCharEquiv (n := n) (NeZero.pos m)
  rw [isLevelKSOS_iff, isMonomialSOS_iff_isFourierSOS]
  let Γ : SimpleGraph (AddChar (Fin n → ZMod m) ℂ) := (chordalCoverGraph m n).comap e.symm
  let iso : chordalCoverGraph m n ≃g Γ :=
    { toEquiv := e.toEquiv, map_rel_iff' := fun {_ _} ↦ by simp [Γ] }
  have hcover : SimpleGraph.addCayley (e '' twoVarSupport m n) ≤ Γ := by
    intro χ ψ hadj
    rw [SimpleGraph.addCayley_adj] at hadj; obtain ⟨hne, hmem⟩ := hadj
    let α : Fin n → ZMod m := e.symm χ; let β : Fin n → ZMod m := e.symm ψ
    have hpre (γ δ : Fin n → ZMod m) (h : -e γ + e δ ∈ e '' twoVarSupport m n) :
        (Finset.univ.filter fun i : Fin n ↦ γ i ≠ δ i).card ≤ 2 := by
      obtain ⟨τ, hτ, hτeq⟩ := h
      rw [e.injective (by rw [hτeq, map_add, map_neg] : e τ = e (-γ + δ)),
        mem_twoVarSupport_iff] at hτ
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ (-γ + δ) i ≠ 0) =
          (Finset.univ.filter fun i : Fin n ↦ γ i ≠ δ i) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
          Pi.neg_apply, ne_eq, neg_add_eq_zero]
      rwa [hfilt] at hτ
    have hcard : (Finset.univ.filter fun i : Fin n ↦ α i ≠ β i).card ≤ 2 := by
      rcases hmem with h1 | h2
      · exact hpre α β (by simpa [α, β] using h1)
      · have h2' := hpre β α (by simpa [α, β] using h2)
        have hswap : (Finset.univ.filter fun i : Fin n ↦ α i ≠ β i) =
            (Finset.univ.filter fun i : Fin n ↦ β i ≠ α i) := by ext i; simp [ne_comm]
        rwa [hswap]
    exact twoVarCayley_le_chordalCoverGraph m n
      (twoVarCayley_adj_iff.mpr ⟨e.symm.injective.ne hne, hcard⟩)
  let shift : Finset (AddChar (Fin n → ZMod m) ℂ) → AddChar (Fin n → ZMod m) ℂ := fun C ↦
    if hC : ∃ j : Fin m, (C : Set (AddChar (Fin n → ZMod m) ℂ)) = e '' coverSet m n j then
      e (coverShift m n (Classical.choose hC))
    else 0
  have hsos := Optimization.SumOfSquares.isFourierSOS_of_chordalCover hcover
    (iso.isChordal_iff.mp (isChordal_chordalCoverGraph m n)) shift
    (fun x ↦ hf_nonneg _ (zmodVecToRootVec_mem (NeZero.pos m) x))
    (isMonomialSupportedOn_iff_isFourierSupportedOn.mp hf_supp)
  refine hsos.mono fun χ hχ ↦ ?_
  simp only [Set.mem_iUnion, Set.mem_image] at hχ
  obtain ⟨C, hCmem, ψ, hψC, rfl⟩ := hχ
  have himg (S : Set (AddChar (Fin n → ZMod m) ℂ)) : e '' (e.symm '' S) = S := by
    ext ω; simp only [Set.mem_image, exists_exists_and_eq_and, AddEquiv.apply_symm_apply,
      exists_eq_right]
  have hCmax := SimpleGraph.maximal_isClique_of_mem_maximalCliquesFinset hCmem
  obtain ⟨j₀, hj₀⟩ := exists_eq_coverSet_of_maximal_isClique
    (iso.maximal_isClique_image_iff.mp
      ((himg (C : Set (AddChar (Fin n → ZMod m) ℂ))).symm ▸ hCmax))
  have hC_ex : ∃ j : Fin m, (C : Set (AddChar (Fin n → ZMod m) ℂ)) = e '' coverSet m n j :=
    ⟨j₀, by rw [← hj₀, himg]⟩
  let j : Fin m := Classical.choose hC_ex
  have hshiftC : shift C = e (coverShift m n j) := by simp only [shift, hC_ex, ↓reduceDIte, j]
  obtain ⟨α, hαj, rfl⟩ : ψ ∈ e '' coverSet m n j :=
    (Classical.choose_spec hC_ex) ▸ Finset.mem_coe.mpr hψC
  rw [hshiftC, ← map_add]
  exact ⟨coverShift m n j + α, coverShift_image_coverSet_subset m n j ⟨α, hαj, rfl⟩, rfl⟩

/-- Hermitian-product sum-of-squares form of convergence for nonnegative two-variable functions on
$B_m^n$ (`m ≠ 0`): `(f z : ℂ) = ∑ j, g j z * star (g j z)` with each `g j` supported on
`levelMonomials m n (n / 2 + 1)`. -/
theorem exists_mul_star_sos_of_nonneg_of_twoVarSupported {f : (Fin n → ℂ) → ℝ}
    (hf_nonneg : ∀ z ∈ rootsOfUnityVecSet m n, 0 ≤ f z)
    (hf_supp : IsMonomialSupportedOn m n (fun z ↦ (f z : ℂ)) (twoVarSupport m n)) :
    ∃ (r : ℕ) (g : Fin r → (Fin n → ℂ) → ℂ),
      (∀ j, IsMonomialSupportedOn m n (g j) (levelMonomials m n (n / 2 + 1))) ∧
      ∀ z ∈ rootsOfUnityVecSet m n, (f z : ℂ) = ∑ j : Fin r, g j z * star (g j z) :=
  isMonomialSOS_iff_complex_mul_star.mp
    (isLevelKSOS_of_nonneg_of_twoVarSupported hf_nonneg hf_supp)

end MainConvergence

/-! ### Exactness of the level-$k$ moment-SOS hierarchy for Hermitian quadratic forms -/

section SOSHierarchyExactness

/-- Feasible upper bounds `t : ℝ` for the level-$k$ SOS relaxation of generalized QUBO. -/
def sosHierarchyFeasible (m n k : ℕ) [NeZero m] (Q : Matrix (Fin n) (Fin n) ℂ) : Set ℝ :=
  {t : ℝ | IsLevelKSOS m n k (fun z ↦ t - hermitianQuadFormReal Q z)}

/-- Definitional expansion of `sosHierarchyFeasible`. -/
theorem sosHierarchyFeasible_def (m n k : ℕ) [NeZero m] (Q : Matrix (Fin n) (Fin n) ℂ) :
    sosHierarchyFeasible m n k Q =
      {t : ℝ | IsLevelKSOS m n k (fun z ↦ t - hermitianQuadFormReal Q z)} := rfl

/-- The level-$k$ sum-of-squares hierarchy optimal value for generalized QUBO on $B_m^n$, defined
as the infimum of all level-$k$ SOS upper bounds `t`. -/
noncomputable def sosHierarchyVal {n : ℕ} (m k : ℕ) [NeZero m]
    (Q : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sInf (sosHierarchyFeasible m n k Q)

/-- Definitional expansion of `sosHierarchyVal`. -/
theorem sosHierarchyVal_def {n : ℕ} (m k : ℕ) [NeZero m] (Q : Matrix (Fin n) (Fin n) ℂ) :
    sosHierarchyVal m k Q = sInf (sosHierarchyFeasible m n k Q) := rfl

variable {m n : ℕ} [NeZero m]

/-- Membership characterization of `sosHierarchyFeasible`. -/
@[simp]
theorem mem_sosHierarchyFeasible_iff {k : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} {t : ℝ} :
    t ∈ sosHierarchyFeasible m n k Q ↔
      IsLevelKSOS m n k (fun z ↦ t - hermitianQuadFormReal Q z) := Iff.rfl

/-- Every quadratic form `hermitianQuadForm Q` on $B_m^n$ (`m ≠ 0`) is monomial-supported on
two-variable monomials `twoVarSupport m n`. -/
theorem hermitianQuadForm_isMonomialSupportedOn_twoVarSupport (Q : Matrix (Fin n) (Fin n) ℂ) :
    IsMonomialSupportedOn m n (hermitianQuadForm Q) (twoVarSupport m n) := by
  let αij (i j : Fin n) : Fin n → ZMod m := Pi.single j (1 : ZMod m) - Pi.single i (1 : ZMod m)
  have hterm (i j : Fin n) :
      IsMonomialSupportedOn m n (fun z ↦ Q i j * monomialEval (αij i j) z) (twoVarSupport m n) := by
    have hmem : αij i j ∈ twoVarSupport m n := by
      rw [mem_twoVarSupport_iff]
      have hsub : (Finset.univ.filter fun k : Fin n ↦ αij i j k ≠ 0) ⊆ {i, j} := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, αij, Pi.sub_apply] at hk
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hneither; push Not at hneither
        exact hk (by simp [Pi.single_eq_of_ne hneither.1, Pi.single_eq_of_ne hneither.2])
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    exact (isMonomialSupportedOn_monomialEval hmem).smul (Q i j)
  have hsum : IsMonomialSupportedOn m n
      (fun z ↦ ∑ i : Fin n, ∑ j : Fin n, Q i j * monomialEval (αij i j) z) (twoVarSupport m n) :=
    IsMonomialSupportedOn.sum fun i _ ↦ IsMonomialSupportedOn.sum fun j _ ↦ hterm i j
  refine hsum.congr fun z hz ↦ ?_
  rw [hermitianQuadForm_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [αij]
  rw [sub_eq_add_neg, monomialEval_add_of_mem (NeZero.pos m) _ _ hz,
    monomialEval_neg_of_mem (NeZero.pos m) _ hz,
    monomialEval_single_one_of_mem (NeZero.pos m) j hz,
    monomialEval_single_one_of_mem (NeZero.pos m) i hz]
  ring

/-- Every Hermitian quadratic form `hermitianQuadFormReal Q` that is nonnegative on $B_m^n$
(`m ≠ 0`) admits a level-$(\lfloor n/2 \rfloor + 1)$ sum-of-squares certificate. -/
theorem isLevelKSOS_hermitianQuadFormReal_of_nonneg {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.IsHermitian)
    (hnonneg : ∀ z ∈ rootsOfUnityVecSet m n, 0 ≤ hermitianQuadFormReal Q z) :
    IsLevelKSOS m n (n / 2 + 1) (hermitianQuadFormReal Q) :=
  isLevelKSOS_of_nonneg_of_twoVarSupported hnonneg
    ((hermitianQuadForm_isMonomialSupportedOn_twoVarSupport Q).congr fun z _ ↦
      (ofReal_hermitianQuadFormReal hQ z).symm)

/-- Real-valued sum-of-squares certificate for any Hermitian quadratic form nonnegative on $B_m^n$
(`m ≠ 0`): `hermitianQuadFormReal Q z = ∑ j, (g j z) ^ 2` with each real-valued `g j`
monomial-supported on `levelMonomials m n (n / 2 + 1)`. -/
theorem exists_real_levelKSOS_hermitianQuadFormReal_of_nonneg {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.IsHermitian)
    (hnonneg : ∀ z ∈ rootsOfUnityVecSet m n, 0 ≤ hermitianQuadFormReal Q z) :
    ∃ (r : ℕ) (g : Fin r → (Fin n → ℂ) → ℝ),
      (∀ j, IsMonomialSupportedOn m n (fun z ↦ (g j z : ℂ))
        (levelMonomials m n (n / 2 + 1))) ∧
      ∀ z ∈ rootsOfUnityVecSet m n, hermitianQuadFormReal Q z = ∑ j : Fin r, (g j z) ^ 2 :=
  (isLevelKSOS_hermitianQuadFormReal_of_nonneg hQ hnonneg).exists_real_sq_sum

/-- Monotonicity of `sosHierarchyFeasible` in the level parameter `k`. -/
theorem sosHierarchyFeasible_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (Q : Matrix (Fin n) (Fin n) ℂ) :
    sosHierarchyFeasible m n k₁ Q ⊆ sosHierarchyFeasible m n k₂ Q :=
  fun _ ht ↦ ht.mono hk

/-- Pointwise weak duality: every level-$k$ SOS upper bound `t` is at least `genQuboOptVal m Q`. -/
theorem genQuboOptVal_le_of_mem_sosHierarchyFeasible {k : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    {t : ℝ} (ht : t ∈ sosHierarchyFeasible m n k Q) : genQuboOptVal m Q ≤ t := by
  obtain ⟨z, hz, hval, _⟩ := exists_isGreatest_genQuboOptVal (NeZero.pos m) Q
  have hnonneg : 0 ≤ t - hermitianQuadFormReal Q z := nonneg_of_isMonomialSOS ht hz
  linarith

/-- The feasible set `sosHierarchyFeasible m n k Q` is bounded below by `genQuboOptVal m Q`. -/
theorem bddBelow_sosHierarchyFeasible {k : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    BddBelow (sosHierarchyFeasible m n k Q) :=
  ⟨genQuboOptVal m Q, fun _ ht ↦ genQuboOptVal_le_of_mem_sosHierarchyFeasible ht⟩

/-- Weak duality: whenever the level-$k$ SOS relaxation is feasible, its optimal value upper-bounds
`genQuboOptVal m Q`. -/
theorem genQuboOptVal_le_sosHierarchyVal {k : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hne : (sosHierarchyFeasible m n k Q).Nonempty) :
    genQuboOptVal m Q ≤ sosHierarchyVal m k Q :=
  le_csInf hne fun _ ht ↦ genQuboOptVal_le_of_mem_sosHierarchyFeasible ht

/-- For Hermitian `Q` and any `k ≥ n / 2 + 1`, `genQuboOptVal m Q` is feasible for the level-$k$
SOS relaxation. -/
theorem genQuboOptVal_mem_sosHierarchyFeasible {k : ℕ} (hk : n / 2 + 1 ≤ k)
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.IsHermitian) :
    genQuboOptVal m Q ∈ sosHierarchyFeasible m n k Q := by
  rw [mem_sosHierarchyFeasible_iff]
  have hnonneg : ∀ z ∈ rootsOfUnityVecSet m n,
      0 ≤ genQuboOptVal m Q - hermitianQuadFormReal Q z := fun z hz ↦
    sub_nonneg.mpr (hermitianQuadFormReal_le_genQuboOptVal (NeZero.pos m) Q hz)
  have hsupp : IsMonomialSupportedOn m n
      (fun z ↦ ((genQuboOptVal m Q - hermitianQuadFormReal Q z : ℝ) : ℂ)) (twoVarSupport m n) :=
    ((isMonomialSupportedOn_const (zero_mem_twoVarSupport m n) (genQuboOptVal m Q : ℂ)).sub
      (hermitianQuadForm_isMonomialSupportedOn_twoVarSupport Q)).congr fun z _ ↦ by
        simp only [Pi.sub_apply, Complex.ofReal_sub, ofReal_hermitianQuadFormReal hQ z]
  exact (isLevelKSOS_of_nonneg_of_twoVarSupported hnonneg hsupp).mono hk

/-- Exactness and attainment: for Hermitian `Q` and `k ≥ n / 2 + 1`, `genQuboOptVal m Q` is the
least element of `sosHierarchyFeasible m n k Q`. -/
theorem isLeast_sosHierarchyFeasible_genQuboOptVal {k : ℕ} (hk : n / 2 + 1 ≤ k)
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.IsHermitian) :
    IsLeast (sosHierarchyFeasible m n k Q) (genQuboOptVal m Q) :=
  ⟨genQuboOptVal_mem_sosHierarchyFeasible hk hQ,
    fun _ ht ↦ genQuboOptVal_le_of_mem_sosHierarchyFeasible ht⟩

/-- Exactness of the level-$k$ moment-SOS hierarchy for every `k ≥ n / 2 + 1` and Hermitian `Q`. -/
theorem sosHierarchyVal_eq_genQuboOptVal {k : ℕ} (hk : n / 2 + 1 ≤ k)
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.IsHermitian) :
    sosHierarchyVal m k Q = genQuboOptVal m Q :=
  (isLeast_sosHierarchyFeasible_genQuboOptVal hk hQ).csInf_eq

/-- Exactness of the moment-SOS hierarchy at the threshold level `k = n / 2 + 1` for every
Hermitian matrix `Q`. -/
theorem sosHierarchyVal_half_add_one_eq_genQuboOptVal {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.IsHermitian) : sosHierarchyVal m (n / 2 + 1) Q = genQuboOptVal m Q :=
  sosHierarchyVal_eq_genQuboOptVal le_rfl hQ

end SOSHierarchyExactness

/-! ### Concrete non-vacuity witness ($m = 3$, $n = 3$, level $k = 2 < 3$) -/

section Witness

/-- Witness vector `(1, i, 1) ∈ ℂ^3` used to form `witnessMatrixThree`. -/
def witnessVecThree (i : Fin 3) : ℂ := if i = 1 then Complex.I else 1

/-- Concrete rank-one complex Hermitian $3 \times 3$ matrix `v v*` with `v = (1, i, 1)`, used as
a non-diagonal, non-constant intended-domain witness for $m = 3, n = 3$ where the exact SOS level
is $\lfloor 3/2 \rfloor + 1 = 2 < 3$. -/
def witnessMatrixThree : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ witnessVecThree i * star (witnessVecThree j)

/-- Definitional expansion of `witnessMatrixThree`. -/
theorem witnessMatrixThree_def :
    witnessMatrixThree = Matrix.of fun i j ↦ witnessVecThree i * star (witnessVecThree j) := rfl

/-- `witnessMatrixThree` is non-diagonal (`witnessMatrixThree 0 1 = -I ≠ 0`). -/
theorem witnessMatrixThree_not_diag : witnessMatrixThree 0 1 ≠ 0 := by
  simp [witnessMatrixThree, witnessVecThree]

/-- `witnessMatrixThree` is Hermitian. -/
theorem witnessMatrixThree_isHermitian : witnessMatrixThree.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, witnessMatrixThree, Matrix.of_apply, star_mul', star_star]
  exact mul_comm _ _

private lemma hermitianQuadFormReal_witnessMatrixThree (z : Fin 3 → ℂ) :
    hermitianQuadFormReal witnessMatrixThree z =
      ‖∑ j : Fin 3, star (witnessVecThree j) * z j‖ ^ 2 := by
  have hquad : hermitianQuadForm witnessMatrixThree z =
      ((‖∑ j : Fin 3, star (witnessVecThree j) * z j‖ ^ 2 : ℝ) : ℂ) := by
    rw [hermitianQuadForm_eq_sum]
    have hfac : ∑ i : Fin 3, ∑ j : Fin 3, witnessMatrixThree i j * star (z i) * z j =
        (∑ i : Fin 3, witnessVecThree i * star (z i)) *
          (∑ j : Fin 3, star (witnessVecThree j) * z j) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [witnessMatrixThree, Matrix.of_apply]; ring
    have hconj : ∑ i : Fin 3, witnessVecThree i * star (z i) =
        star (∑ j : Fin 3, star (witnessVecThree j) * z j) := by
      rw [star_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [star_mul', star_star, mul_comm]
    rw [hfac, hconj, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hermitianQuadFormReal_def, hquad, Complex.ofReal_re]

/-- `hermitianQuadFormReal witnessMatrixThree` is nonnegative on $B_3^3$. -/
theorem hermitianQuadFormReal_witnessMatrixThree_nonneg :
    ∀ z ∈ rootsOfUnityVecSet 3 3, 0 ≤ hermitianQuadFormReal witnessMatrixThree z := fun z _ ↦ by
  rw [hermitianQuadFormReal_witnessMatrixThree]; exact sq_nonneg _

/-- `hermitianQuadFormReal witnessMatrixThree` is non-constant on $B_3^3$ (taking value `5` at
`(1, 1, 1)` and value `2` at `(1, ω, ω^2)`). -/
theorem exists_ne_hermitianQuadFormReal_witnessMatrixThree :
    ∃ z₁ ∈ rootsOfUnityVecSet 3 3, ∃ z₂ ∈ rootsOfUnityVecSet 3 3,
      hermitianQuadFormReal witnessMatrixThree z₁ ≠
        hermitianQuadFormReal witnessMatrixThree z₂ := by
  let z₁ : Fin 3 → ℂ := fun _ ↦ 1
  let z₂ : Fin 3 → ℂ := zmodVecToRootVec 3 fun i : Fin 3 ↦ (i.val : ZMod 3)
  have hval₁ : hermitianQuadFormReal witnessMatrixThree z₁ = 5 := by
    rw [hermitianQuadFormReal_witnessMatrixThree, Fin.sum_univ_three]
    have hsum : star (witnessVecThree 0) * z₁ 0 + star (witnessVecThree 1) * z₁ 1 +
        star (witnessVecThree 2) * z₁ 2 = 2 - Complex.I := by
      simp only [witnessVecThree, z₁, show (0 : Fin 3) ≠ 1 by decide,
        show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, star_one, Complex.star_def, Complex.conj_I]
      ring
    rw [hsum, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  have hval₂ : hermitianQuadFormReal witnessMatrixThree z₂ = 2 := by
    rw [hermitianQuadFormReal_witnessMatrixThree, Fin.sum_univ_three]
    set ω : ℂ := primitiveRoot 3
    have hω_ne : ω ≠ 1 := fun h1 ↦ by
      have hdiv := (primitiveRoot_isPrimitiveRoot (m := 3) (by decide)).dvd_of_pow_eq_one 1
        (by simpa [ω] using h1)
      omega
    have hcycl : 1 + ω + ω ^ 2 = 0 :=
      (mul_eq_zero.mp (by calc (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
        _ = 0 := by rw [primitiveRoot_pow_eq_one (m := 3) (by decide), sub_self])).resolve_left
        (sub_ne_zero.mpr hω_ne)
    have hsum : star (witnessVecThree 0) * z₂ 0 + star (witnessVecThree 1) * z₂ 1 +
        star (witnessVecThree 2) * z₂ 2 = (-1 - Complex.I) * ω := by
      have hz0 : z₂ 0 = 1 := by simp [z₂, zmodVecToRootVec_apply, zmodToRoot_zero]
      have hz1 : z₂ 1 = ω := by
        simp only [z₂, zmodVecToRootVec_apply, Fin.val_one]
        rw [zmodToRoot_natCast (by decide) 1, pow_one]
      have hz2 : z₂ 2 = ω ^ 2 := by
        simp only [z₂, zmodVecToRootVec_apply, Fin.val_two]; exact zmodToRoot_natCast (by decide) 2
      rw [hz0, hz1, hz2]
      simp only [witnessVecThree, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
        ↓reduceIte, star_one, Complex.star_def, Complex.conj_I]
      linear_combination hcycl
    rw [hsum, norm_mul, norm_primitiveRoot, mul_one, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]; norm_num
  refine ⟨z₁, fun _ ↦ one_mem_rootsOfUnitySet 3, z₂, zmodVecToRootVec_mem (by decide) _, ?_⟩
  rw [hval₁, hval₂]; norm_num

/-- Non-vacuity application of level-$(\lfloor n/2 \rfloor + 1)$ SOS convergence at the strictly
nontrivial level $k = 2 < 3 = n$ for `witnessMatrixThree` on $B_3^3$. -/
theorem isLevelKSOS_two_witnessMatrixThree :
    IsLevelKSOS 3 3 2 (hermitianQuadFormReal witnessMatrixThree) :=
  isLevelKSOS_hermitianQuadFormReal_of_nonneg
    witnessMatrixThree_isHermitian hermitianQuadFormReal_witnessMatrixThree_nonneg

/-- Non-vacuity application of level-$2$ SOS hierarchy exactness for `witnessMatrixThree` on
$B_3^3$. -/
theorem sosHierarchyVal_two_witnessMatrixThree :
    sosHierarchyVal 3 2 witnessMatrixThree = genQuboOptVal 3 witnessMatrixThree :=
  sosHierarchyVal_half_add_one_eq_genQuboOptVal witnessMatrixThree_isHermitian

end Witness

end Papers.arxiv_2508_02006
