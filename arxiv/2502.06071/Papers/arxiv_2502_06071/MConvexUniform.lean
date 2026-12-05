module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryokichi Tanaka, "Cutoff for congestion
   dynamics and related generalized exclusion processes", arXiv:2502.06071,
   https://arxiv.org/abs/2502.06071v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06071.LoadModel
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Optimization.Combinatorial.DiscreteConvex
public import Mathlib.Combinatorics.Matroid.IndepAxioms

/-!
# M-Convex Sets, Natural Exchange Markov Chain, and Simplex Models

This module formalizes the first part of Appendix A of Ryokichi Tanaka's congestion-dynamics paper
under standard Lean axioms:

1. **M-convex sets, discrete simplices, and uniform matroids**: `IsMConvexSet`, M-convexity of the
   integer simplex $B^{(Q)}(n)$ (`simplexMConvex`, `isMConvexSet_simplexMConvex`), finite carrier
   `SimplexMConvexType Q n`, bounded load-profile equivalence `simplexBoundedLoadEquiv`, and the
   uniform matroid example (`uniformBinaryIndep`, `uniformBinaryBases`, `uniformFinMatroid`).
2. **Natural exchange Markov chain on finite M-convex sets**: `mConvexAllowedIndices`,
   `mConvexMatrix`, row-stochasticity, off-diagonal transition formula, symmetry, positive holding
   probability, aperiodicity, irreducibility under `IsMConvexSet`, primitivity, unique uniform
   stationary distribution (`eq_mConvexUniformDist_of_isStationaryMeasure`), and tilted geometric
   product representation (`uniformBoundedLoadDist_eq_tilted`).
3. **Simplex and lazy simplex transition matrices**: `uniformSimplexDist`, `simplexMove`,
   `simplexMatrix`, `lazySimplexMatrix`, and their basic reversibility, stationarity,
   irreducibility, and primitivity properties.

## Main declarations

* `Papers.arxiv_2502_06071.IsMConvexSet`,
  `Papers.arxiv_2502_06071.isMConvexSet_iff_discreteConvex`,
  `Papers.arxiv_2502_06071.simplexMConvex`,
  `Papers.arxiv_2502_06071.SimplexMConvexType`, `Papers.arxiv_2502_06071.uniformFinMatroid`
* `Papers.arxiv_2502_06071.mConvexMatrix`,
  `Papers.arxiv_2502_06071.isIrreducible_mConvexMatrix`,
  `Papers.arxiv_2502_06071.eq_mConvexUniformDist_of_isStationaryMeasure`,
  `Papers.arxiv_2502_06071.uniformBoundedLoadDist_eq_tilted`
* `Papers.arxiv_2502_06071.simplexMove`, `Papers.arxiv_2502_06071.simplexMatrix`,
  `Papers.arxiv_2502_06071.lazySimplexMatrix`

## Source correspondence

`20250207congestion.tex` (`\label{Sec:appendix}`, lines 2028–2120):
* Lines 2032–2064: `IsMConvexSet`, `isMConvexSet_simplexMConvex`, `isMConvexSet_uniformBinaryBases`.
* Lines 2067–2107: `mConvexMatrix`, `isSymm_mConvexMatrix`, `isIrreducible_mConvexMatrix`,
  `eq_mConvexUniformDist_of_isStationaryMeasure`, `uniformBoundedLoadDist_eq_tilted`.
* Lines 2110–2125: `simplexMatrix`, `lazySimplexMatrix`, `uniformSimplexDist`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2502_06071

/-! ### 1. M-Convex Sets, Simplex $B^{(Q)}(n)$, and Uniform Matroid Bases -/

/-- A subset $B \subseteq \mathbb{Z}^Q$ is *M-convex* at sum $n \in \mathbb{Z}$ if every vector in
$B$ has coordinate sum $n$ and for all distinct $x, y \in B$ and $y_i < x_i$, there exists $j$ with
$x_j < y_j$, $x - \mathbf{e}_i + \mathbf{e}_j \in B$, and $y - \mathbf{e}_j + \mathbf{e}_i \in B$.
-/
def IsMConvexSet {Q : ℕ} (n : ℤ) (B : Set (Fin Q → ℤ)) : Prop :=
  (∀ x ∈ B, ∑ i : Fin Q, x i = n) ∧
    ∀ ⦃x⦄, x ∈ B → ∀ ⦃y⦄, y ∈ B → x ≠ y → ∀ i : Fin Q, y i < x i →
      ∃ j : Fin Q, x j < y j ∧ x - Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ) ∈ B ∧
        y - Pi.single j (1 : ℤ) + Pi.single i (1 : ℤ) ∈ B

/-- Unfolding formula for `IsMConvexSet`. -/
theorem isMConvexSet_def {Q : ℕ} (n : ℤ) (B : Set (Fin Q → ℤ)) :
    IsMConvexSet n B = ((∀ x ∈ B, ∑ i : Fin Q, x i = n) ∧
      ∀ ⦃x⦄, x ∈ B → ∀ ⦃y⦄, y ∈ B → x ≠ y → ∀ i : Fin Q, y i < x i →
        ∃ j : Fin Q, x j < y j ∧ x - Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ) ∈ B ∧
          y - Pi.single j (1 : ℤ) + Pi.single i (1 : ℤ) ∈ B) := rfl

/-- Defining characterization of `IsMConvexSet`. -/
@[simp, grind =]
theorem isMConvexSet_iff {Q : ℕ} {n : ℤ} {B : Set (Fin Q → ℤ)} :
    IsMConvexSet n B ↔ (∀ x ∈ B, ∑ i : Fin Q, x i = n) ∧
      ∀ ⦃x⦄, x ∈ B → ∀ ⦃y⦄, y ∈ B → x ≠ y → ∀ i : Fin Q, y i < x i →
        ∃ j : Fin Q, x j < y j ∧ x - Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ) ∈ B ∧
          y - Pi.single j (1 : ℤ) + Pi.single i (1 : ℤ) ∈ B := Iff.rfl

private lemma sum_exchange_int {Q : ℕ} (x : Fin Q → ℤ) (i j : Fin Q) :
    ∑ k : Fin Q, (x - Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ) : Fin Q → ℤ) k =
      ∑ k : Fin Q, x k := by
  simp [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- Coordinate sum preservation under the $\mathbf{e}_j - \mathbf{e}_i$ exchange on
`Fin Q → ℤ`. -/
theorem exists_lt_of_sum_eq_of_lt {Q : ℕ} {x y : Fin Q → ℤ}
    (hsum : ∑ k : Fin Q, x k = ∑ k : Fin Q, y k) {i : Fin Q} (hi : y i < x i) :
    ∃ j : Fin Q, x j < y j := by
  by_contra! hle; have := Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨i, Finset.mem_univ i, hi⟩; omega

/-- The discrete integer simplex $B^{(Q)}(n) = \{x \in \mathbb{Z}_+^Q : \sum_{i=1}^Q x_i = n\}$. -/
def simplexMConvex (Q n : ℕ) : Set (Fin Q → ℤ) :=
  {x : Fin Q → ℤ | (∀ i : Fin Q, 0 ≤ x i) ∧ ∑ i : Fin Q, x i = (n : ℤ)}

/-- Unfolding formula for `simplexMConvex`. -/
theorem simplexMConvex_def (Q n : ℕ) :
    simplexMConvex Q n = {x : Fin Q → ℤ | (∀ i : Fin Q, 0 ≤ x i) ∧ ∑ i : Fin Q, x i = (n : ℤ)} :=
  rfl

/-- Membership characterization for `simplexMConvex`. -/
@[simp, grind =]
theorem mem_simplexMConvex_iff {Q n : ℕ} {x : Fin Q → ℤ} :
    x ∈ simplexMConvex Q n ↔ (∀ i : Fin Q, 0 ≤ x i) ∧ ∑ i : Fin Q, x i = (n : ℤ) := Iff.rfl

/-- Every discrete integer simplex $B^{(Q)}(n)$ is an M-convex set. -/
theorem isMConvexSet_simplexMConvex (Q n : ℕ) : IsMConvexSet (n : ℤ) (simplexMConvex Q n) := by
  refine ⟨fun _ hx ↦ hx.2, fun x hx y hy _ i hi ↦ ?_⟩
  obtain ⟨j, hj⟩ := exists_lt_of_sum_eq_of_lt (hx.2.trans hy.2.symm) hi
  have hij : i ≠ j := fun h ↦ by subst h; omega
  refine ⟨j, hj, ⟨fun k ↦ ?_, by rw [sum_exchange_int, hx.2]⟩,
    ⟨fun k ↦ ?_, by rw [sum_exchange_int, hy.2]⟩⟩
  · rcases eq_or_ne k i with rfl | hki <;> rcases eq_or_ne k j with rfl | hkj
    · exact absurd rfl hij
    · have := hy.1 k; simp [hij]; omega
    · have := hx.1 k; simp [hki]; omega
    · simpa [hki, hkj] using hx.1 k
  · rcases eq_or_ne k j with rfl | hkj <;> rcases eq_or_ne k i with rfl | hki
    · exact absurd rfl hij.symm
    · have := hx.1 k; simp [hij.symm]; omega
    · have := hy.1 k; simp [hkj]; omega
    · simpa [hkj, hki] using hy.1 k

/-- Equivalence between `IsMConvexSet n B` and the canonical `PaperLib` predicate
`DiscreteConvex.IsMConvexSet B` (together with constant coordinate sum `n`) on nonempty sets
`B ⊆ Fin Q → ℤ`. -/
theorem isMConvexSet_iff_discreteConvex {Q : ℕ} {n : ℤ} {B : Set (Fin Q → ℤ)}
    (hBne : B.Nonempty) :
    IsMConvexSet n B ↔ DiscreteConvex.IsMConvexSet B ∧ ∀ x ∈ B, ∑ i : Fin Q, x i = n := by
  rw [isMConvexSet_iff, DiscreteConvex.isMConvexSet_iff]
  refine ⟨fun ⟨hsum, hexch⟩ ↦ ⟨⟨hBne, fun x hx y hy i hi ↦ ?_⟩, hsum⟩,
    fun ⟨⟨_, hexch⟩, hsum⟩ ↦ ⟨hsum, fun x hx y hy _ i hi ↦ ?_⟩⟩
  · have hyi : y i < x i := DiscreteConvex.posSupp_sub_iff.mp hi
    have hne : x ≠ y := fun h ↦ by subst h; exact lt_irrefl _ hyi
    obtain ⟨j, hj, hx', hy'⟩ := hexch hx hy hne i hyi
    refine ⟨j, DiscreteConvex.posSupp_sub_iff.mpr hj, ?_, ?_⟩
    · simpa only [DiscreteConvex.singleVec_def] using hx'
    · have hvec : y + Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ) =
          y - Pi.single j (1 : ℤ) + Pi.single i (1 : ℤ) := by abel
      simpa only [DiscreteConvex.singleVec_def, hvec] using hy'
  · obtain ⟨j, hj, hx', hy'⟩ := hexch x hx y hy i (DiscreteConvex.posSupp_sub_iff.mpr hi)
    refine ⟨j, DiscreteConvex.posSupp_sub_iff.mp hj, ?_, ?_⟩
    · simpa only [DiscreteConvex.singleVec_def] using hx'
    · have hvec : y + Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ) =
          y - Pi.single j (1 : ℤ) + Pi.single i (1 : ℤ) := by abel
      simpa only [DiscreteConvex.singleVec_def, hvec] using hy'

/-- The discrete integer simplex $B^{(Q)}(n)$ satisfies `DiscreteConvex.IsMConvexSet` when
$Q > 0$. -/
theorem discreteConvex_isMConvexSet_simplexMConvex {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    DiscreteConvex.IsMConvexSet (simplexMConvex Q n) := by
  have hne : (simplexMConvex Q n).Nonempty :=
    ⟨Pi.single ⟨0, hQ⟩ (n : ℤ),
      fun i ↦ by by_cases hi : i = ⟨0, hQ⟩ <;> simp [hi],
      by simp⟩
  exact ((isMConvexSet_iff_discreteConvex hne).mp (isMConvexSet_simplexMConvex Q n)).1

/-- Finite type carrier for $B^{(Q)}(n)$: tuples $x : \mathrm{Fin}\,Q \to \mathbb{N}$ with
$\sum_i x_i = n$. -/
def SimplexMConvexType (Q n : ℕ) : Type := {x : Fin Q → ℕ // ∑ i : Fin Q, x i = n}

/-- Decidable equality on `SimplexMConvexType Q n`. -/
instance instDecidableEqSimplexMConvexType (Q n : ℕ) : DecidableEq (SimplexMConvexType Q n) :=
  inferInstanceAs (DecidableEq {x : Fin Q → ℕ // ∑ i : Fin Q, x i = n})

/-- Finite-type structure on `SimplexMConvexType Q n`. -/
instance instFintypeSimplexMConvexType (Q n : ℕ) : Fintype (SimplexMConvexType Q n) :=
  Fintype.ofEquiv {x : Fin Q → Fin (n + 1) // ∑ i : Fin Q, (x i : ℕ) = n}
    { toFun := fun x ↦ ⟨fun i ↦ (x.1 i : ℕ), x.2⟩
      invFun := fun x ↦ ⟨fun i ↦ ⟨x.1 i, Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans x.2.le)⟩, x.2⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }

/-- When $Q > 0$, `SimplexMConvexType Q n` is nonempty. -/
theorem simplexMConvexType_nonempty_of_pos {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    Nonempty (SimplexMConvexType Q n) := ⟨⟨Pi.single ⟨0, hQ⟩ n, by simp⟩⟩

/-- Typeclass nonemptiness of `SimplexMConvexType Q n` for `[NeZero Q]`. -/
instance instNonemptySimplexMConvexType (Q n : ℕ) [NeZero Q] : Nonempty (SimplexMConvexType Q n) :=
  simplexMConvexType_nonempty_of_pos (NeZero.pos Q) n

/-- Integer-coordinate embedding of `SimplexMConvexType Q n` into `Fin Q → ℤ`. -/
def simplexMConvexToZ {Q n : ℕ} (x : SimplexMConvexType Q n) : Fin Q → ℤ := fun i ↦ (x.1 i : ℤ)

/-- Coordinate evaluation of `simplexMConvexToZ`. -/
@[simp, grind =]
theorem simplexMConvexToZ_apply {Q n : ℕ} (x : SimplexMConvexType Q n) (i : Fin Q) :
    simplexMConvexToZ x i = (x.1 i : ℤ) := rfl

/-- Injectivity of `simplexMConvexToZ`. -/
theorem simplexMConvexToZ_injective (Q n : ℕ) :
    Function.Injective (simplexMConvexToZ (Q := Q) (n := n)) :=
  fun _ _ h ↦ Subtype.ext (funext fun i ↦ Int.ofNat.inj (congrFun h i))

/-- Every element of `SimplexMConvexType Q n` embeds into `simplexMConvex Q n`. -/
theorem simplexMConvexToZ_mem {Q n : ℕ} (x : SimplexMConvexType Q n) :
    simplexMConvexToZ x ∈ simplexMConvex Q n :=
  ⟨fun i ↦ Nat.cast_nonneg (x.1 i), by simp only [simplexMConvexToZ_apply]; exact_mod_cast x.2⟩

/-- Finite set representation of $B^{(Q)}(n)$ inside `Fin Q → ℤ`. -/
def simplexMConvexFinset (Q n : ℕ) : Finset (Fin Q → ℤ) :=
  Finset.univ.map ⟨simplexMConvexToZ, simplexMConvexToZ_injective Q n⟩

/-- The coercion of `simplexMConvexFinset Q n` to `Set (Fin Q → ℤ)` is `simplexMConvex Q n`. -/
@[simp, grind =]
theorem coe_simplexMConvexFinset (Q n : ℕ) :
    (simplexMConvexFinset Q n : Set (Fin Q → ℤ)) = simplexMConvex Q n := by
  ext x; simp only [simplexMConvexFinset, Finset.mem_coe]; rw [Finset.mem_map]
  refine ⟨fun ⟨y, _, hy⟩ ↦ hy ▸ simplexMConvexToZ_mem y, fun hx ↦ ?_⟩
  have hcast : (∑ i : Fin Q, ((x i).toNat : ℤ)) = (n : ℤ) := by
    rw [← hx.2]; exact Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hx.1 i)
  exact ⟨⟨fun i ↦ (x i).toNat, by exact_mod_cast hcast⟩, Finset.mem_univ _,
    funext fun i ↦ Int.toNat_of_nonneg (hx.1 i)⟩

/-- Membership characterization for `simplexMConvexFinset`. -/
@[simp, grind =]
theorem mem_simplexMConvexFinset_iff {Q n : ℕ} {x : Fin Q → ℤ} :
    x ∈ simplexMConvexFinset Q n ↔ x ∈ simplexMConvex Q n := by
  rw [← Finset.mem_coe, coe_simplexMConvexFinset]

/-- Canonical equivalence between `SimplexMConvexType Q n` and `↥(simplexMConvexFinset Q n)`. -/
def simplexMConvexFinsetEquiv (Q n : ℕ) :
    SimplexMConvexType Q n ≃ ↥(simplexMConvexFinset Q n) where
  toFun x := ⟨simplexMConvexToZ x, mem_simplexMConvexFinset_iff.mpr (simplexMConvexToZ_mem x)⟩
  invFun y := ⟨fun i ↦ (y.1 i).toNat, by
    have hy := mem_simplexMConvexFinset_iff.mp y.2
    have hcast : (∑ i : Fin Q, ((y.1 i).toNat : ℤ)) = (n : ℤ) := by
      rw [← hy.2]; exact Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hy.1 i)
    exact_mod_cast hcast⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ Int.toNat_natCast _)
  right_inv y := Subtype.ext (funext fun i ↦
    Int.toNat_of_nonneg ((mem_simplexMConvexFinset_iff.mp y.2).1 i))

/-- When $n \le \kappa$, `SimplexMConvexType Q n` coincides with `LoadSpace Q n κ`. -/
def simplexBoundedLoadEquiv {Q n κ : ℕ} (hnκ : n ≤ κ) :
    SimplexMConvexType Q n ≃ LoadSpace Q n κ where
  toFun x := ⟨x.1, ⟨fun v ↦
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)).trans x.2.le).trans hnκ,
    x.2⟩⟩
  invFun ξ := ⟨ξ.1, ξ.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary independent-set vectors $\{x \in \{0, 1\}^Q : \sum_{i=1}^Q x_i \le n\}$. -/
def uniformBinaryIndep (Q n : ℕ) : Set (Fin Q → ℤ) :=
  {x : Fin Q → ℤ | (∀ i : Fin Q, x i = 0 ∨ x i = 1) ∧ ∑ i : Fin Q, x i ≤ (n : ℤ)}

/-- Unfolding formula for `uniformBinaryIndep`. -/
theorem uniformBinaryIndep_def (Q n : ℕ) :
    uniformBinaryIndep Q n =
      {x : Fin Q → ℤ | (∀ i : Fin Q, x i = 0 ∨ x i = 1) ∧ ∑ i : Fin Q, x i ≤ (n : ℤ)} := rfl

/-- Membership characterization for `uniformBinaryIndep`. -/
@[simp, grind =]
theorem mem_uniformBinaryIndep_iff {Q n : ℕ} {x : Fin Q → ℤ} :
    x ∈ uniformBinaryIndep Q n ↔
      (∀ i : Fin Q, x i = 0 ∨ x i = 1) ∧ ∑ i : Fin Q, x i ≤ (n : ℤ) := Iff.rfl

/-- Binary base vectors $B_{\mathcal{I}} = \{x \in \{0, 1\}^Q : \sum_{i=1}^Q x_i = n\}$. -/
def uniformBinaryBases (Q n : ℕ) : Set (Fin Q → ℤ) :=
  {x : Fin Q → ℤ | (∀ i : Fin Q, x i = 0 ∨ x i = 1) ∧ ∑ i : Fin Q, x i = (n : ℤ)}

/-- Unfolding formula for `uniformBinaryBases`. -/
theorem uniformBinaryBases_def (Q n : ℕ) :
    uniformBinaryBases Q n =
      {x : Fin Q → ℤ | (∀ i : Fin Q, x i = 0 ∨ x i = 1) ∧ ∑ i : Fin Q, x i = (n : ℤ)} := rfl

/-- Membership characterization for `uniformBinaryBases`. -/
@[simp, grind =]
theorem mem_uniformBinaryBases_iff {Q n : ℕ} {x : Fin Q → ℤ} :
    x ∈ uniformBinaryBases Q n ↔
      (∀ i : Fin Q, x i = 0 ∨ x i = 1) ∧ ∑ i : Fin Q, x i = (n : ℤ) := Iff.rfl

/-- The set of binary base vectors `uniformBinaryBases Q n` is M-convex. -/
theorem isMConvexSet_uniformBinaryBases (Q n : ℕ) :
    IsMConvexSet (n : ℤ) (uniformBinaryBases Q n) := by
  refine ⟨fun _ hx ↦ hx.2, fun x hx y hy _ i hi ↦ ?_⟩
  obtain ⟨j, hj⟩ := exists_lt_of_sum_eq_of_lt (hx.2.trans hy.2.symm) hi
  have hij : i ≠ j := fun h ↦ by subst h; omega
  have hxi : x i = 1 := by rcases hx.1 i with h | h <;> rcases hy.1 i with h' | h' <;> omega
  have hyi : y i = 0 := by rcases hx.1 i with h | h <;> rcases hy.1 i with h' | h' <;> omega
  have hxj : x j = 0 := by rcases hx.1 j with h | h <;> rcases hy.1 j with h' | h' <;> omega
  have hyj : y j = 1 := by rcases hx.1 j with h | h <;> rcases hy.1 j with h' | h' <;> omega
  refine ⟨j, hj, ⟨fun k ↦ ?_, by rw [sum_exchange_int, hx.2]⟩,
    ⟨fun k ↦ ?_, by rw [sum_exchange_int, hy.2]⟩⟩
  · rcases eq_or_ne k i with rfl | hki
    · simp [hij, hxi]
    · rcases eq_or_ne k j with rfl | hkj
      · simp [hki, hxj]
      · simp [hki, hkj, hx.1 k]
  · rcases eq_or_ne k j with rfl | hkj
    · simp [hij.symm, hyj]
    · rcases eq_or_ne k i with rfl | hki
      · simp [hkj, hyi]
      · simp [hkj, hki, hy.1 k]

/-- `uniformBinaryBases Q n` is nonempty if and only if $n \le Q$. -/
theorem uniformBinaryBases_nonempty_iff {Q n : ℕ} :
    (uniformBinaryBases Q n).Nonempty ↔ n ≤ Q := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hnQ ↦ ?_⟩
  · have hle : ∑ i : Fin Q, x i ≤ ∑ _i : Fin Q, (1 : ℤ) :=
      Finset.sum_le_sum fun i _ ↦ by rcases hx.1 i with h | h <;> omega
    rw [hx.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hle
    exact_mod_cast hle
  · refine ⟨fun i : Fin Q ↦ if (i : ℕ) < n then 1 else 0, ⟨fun i ↦ ?_, ?_⟩⟩
    · dsimp only; split_ifs <;> simp
    · have hcard : (Finset.univ.filter (fun i : Fin Q ↦ (i : ℕ) < n)).card = n := by
        conv_rhs => rw [← Finset.card_range n]
        refine Finset.card_bij (fun i _ ↦ (i : ℕ))
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_
        have hlt : m < n := Finset.mem_range.mp hm
        exact ⟨⟨m, hlt.trans_le hnQ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      simp [Finset.sum_boole, hcard]

/-- When $n \le Q$, `uniformBinaryBases Q n` satisfies `DiscreteConvex.IsMConvexSet`. -/
theorem discreteConvex_isMConvexSet_uniformBinaryBases {Q n : ℕ} (hnQ : n ≤ Q) :
    DiscreteConvex.IsMConvexSet (uniformBinaryBases Q n) :=
  ((isMConvexSet_iff_discreteConvex (uniformBinaryBases_nonempty_iff.mpr hnQ)).mp
    (isMConvexSet_uniformBinaryBases Q n)).1

/-- The uniform matroid on ground set `Set.univ : Set (Fin Q)` of rank at most $n$. -/
noncomputable def uniformFinMatroid (Q n : ℕ) : Matroid (Fin Q) :=
  (IndepMatroid.ofFinite Set.finite_univ (fun I : Set (Fin Q) ↦ I.ncard ≤ n) (by simp)
    (fun _ J hJ hIJ ↦ (Set.ncard_le_ncard hIJ J.toFinite).trans hJ)
    (fun I J _ _ hlt ↦ by
      obtain ⟨e, heJ, heI⟩ := Set.not_subset.mp fun hJI ↦
        (not_le_of_gt hlt) (Set.ncard_le_ncard hJI I.toFinite)
      exact ⟨e, heJ, heI, by rw [Set.ncard_insert_of_notMem heI I.toFinite]; omega⟩)
    (fun I _ ↦ Set.subset_univ I)).matroid

/-- The ground set of `uniformFinMatroid Q n` is `Set.univ`. -/
@[simp, grind =]
theorem uniformFinMatroid_ground (Q n : ℕ) : (uniformFinMatroid Q n).E = Set.univ := rfl

/-- Independence in `uniformFinMatroid Q n` is `I.ncard ≤ n`. -/
@[simp, grind =]
theorem uniformFinMatroid_indep_iff {Q n : ℕ} {I : Set (Fin Q)} :
    (uniformFinMatroid Q n).Indep I ↔ I.ncard ≤ n := Iff.rfl

/-- When $n \le Q$, $B \subseteq \mathrm{Fin}\,Q$ is a base of `uniformFinMatroid Q n` iff
`B.ncard = n`. -/
theorem uniformFinMatroid_isBase_iff {Q n : ℕ} (hnQ : n ≤ Q) {B : Set (Fin Q)} :
    (uniformFinMatroid Q n).IsBase B ↔ B.ncard = n := by
  rw [Matroid.isBase_iff_maximal_indep]; simp only [Maximal, uniformFinMatroid_indep_iff]
  refine ⟨fun ⟨hle, hmax⟩ ↦ ?_, fun heq ↦ ⟨heq.le, fun J hJ hBJ ↦
    (Set.eq_of_subset_of_ncard_le hBJ (heq ▸ hJ) J.toFinite).symm.subset⟩⟩
  by_contra hne
  have hlt : B.ncard < n := Nat.lt_of_le_of_ne hle hne
  have huniv : (Set.univ : Set (Fin Q)).ncard = Q := by simp
  have hnot : ¬ (Set.univ : Set (Fin Q)) ⊆ B := fun hsub ↦ by
    have := Set.ncard_le_ncard hsub B.toFinite; omega
  obtain ⟨e, _, heB⟩ := Set.not_subset.mp hnot
  have hins : (insert e B).ncard ≤ n := by rw [Set.ncard_insert_of_notMem heB B.toFinite]; omega
  exact heB (hmax hins (Set.subset_insert e B) (Set.mem_insert e B))

/-- Characteristic $\{0, 1\}$-vector in `Fin Q → ℤ` of $I \subseteq \mathrm{Fin}\,Q$. -/
noncomputable def uniformMatroidIndicator {Q : ℕ} (I : Set (Fin Q)) : Fin Q → ℤ :=
  Set.indicator I 1

private lemma sum_uniformMatroidIndicator {Q : ℕ} (I : Set (Fin Q)) :
    ∑ i : Fin Q, uniformMatroidIndicator I i = (I.ncard : ℤ) := by
  classical
  have hncard : I.ncard = (Finset.univ.filter (· ∈ I)).card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext i; simp
  rw [hncard]; simp [uniformMatroidIndicator, Set.indicator_apply, Finset.sum_boole]

/-- `uniformMatroidIndicator I ∈ uniformBinaryIndep Q n` iff $I$ is independent. -/
theorem uniformMatroidIndicator_mem_indep_iff {Q n : ℕ} {I : Set (Fin Q)} :
    uniformMatroidIndicator I ∈ uniformBinaryIndep Q n ↔ (uniformFinMatroid Q n).Indep I := by
  rw [mem_uniformBinaryIndep_iff, uniformFinMatroid_indep_iff, sum_uniformMatroidIndicator]
  have h01 : ∀ i : Fin Q, uniformMatroidIndicator I i = 0 ∨ uniformMatroidIndicator I i = 1 :=
    fun i ↦ by by_cases hi : i ∈ I <;> simp [uniformMatroidIndicator, hi]
  simp [h01]

/-- When $n \le Q$, `uniformMatroidIndicator B ∈ uniformBinaryBases Q n` iff $B$ is a base. -/
theorem uniformMatroidIndicator_mem_bases_iff {Q n : ℕ} (hnQ : n ≤ Q) {B : Set (Fin Q)} :
    uniformMatroidIndicator B ∈ uniformBinaryBases Q n ↔ (uniformFinMatroid Q n).IsBase B := by
  rw [mem_uniformBinaryBases_iff, uniformFinMatroid_isBase_iff hnQ, sum_uniformMatroidIndicator]
  have h01 : ∀ i : Fin Q, uniformMatroidIndicator B i = 0 ∨ uniformMatroidIndicator B i = 1 :=
    fun i ↦ by by_cases hi : i ∈ B <;> simp [uniformMatroidIndicator, hi]
  simp [h01]

/-- `uniformBinaryBases Q n` is the image of the bases of `uniformFinMatroid Q n` when $n \le Q$. -/
theorem image_uniformMatroidIndicator_bases {Q n : ℕ} (hnQ : n ≤ Q) :
    uniformMatroidIndicator '' {B : Set (Fin Q) | (uniformFinMatroid Q n).IsBase B} =
      uniformBinaryBases Q n := by
  ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, ← uniformMatroidIndicator_mem_bases_iff hnQ]
  refine ⟨fun ⟨B, hB, hx⟩ ↦ hx ▸ hB, fun hx ↦ ⟨{i : Fin Q | x i = 1}, ?_⟩⟩
  have heq : uniformMatroidIndicator {i : Fin Q | x i = 1} = x := funext fun i ↦ by
    by_cases h1 : x i = 1
    · simp [uniformMatroidIndicator, h1]
    · simp [uniformMatroidIndicator, (hx.1 i).resolve_right h1]
  exact ⟨heq.symm ▸ hx, heq⟩

/-! ### 2. Natural Uniform-Sampling Markov Chain on General Finite M-Convex Sets -/

/-- Allowed target coordinates $j \in \mathrm{Fin}\,Q$ with $x - \mathbf{e}_i + \mathbf{e}_j \in B$.
-/
def mConvexAllowedIndices {Q : ℕ} (B : Finset (Fin Q → ℤ)) (x : Fin Q → ℤ) (i : Fin Q) :
    Finset (Fin Q) :=
  Finset.univ.filter (fun j : Fin Q ↦ x - Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ) ∈ B)

/-- Unfolding formula for `mConvexAllowedIndices`. -/
theorem mConvexAllowedIndices_def {Q : ℕ} (B : Finset (Fin Q → ℤ)) (x : Fin Q → ℤ) (i : Fin Q) :
    mConvexAllowedIndices B x i =
      Finset.univ.filter (fun j : Fin Q ↦ x - Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ) ∈ B) := rfl

/-- Membership characterization for `mConvexAllowedIndices`. -/
@[simp, grind =]
theorem mem_mConvexAllowedIndices_iff {Q : ℕ} {B : Finset (Fin Q → ℤ)} {x : Fin Q → ℤ}
    {i j : Fin Q} :
    j ∈ mConvexAllowedIndices B x i ↔ x - Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ) ∈ B := by
  simp [mConvexAllowedIndices]

/-- Whenever $x \in B$, $i$ belongs to `mConvexAllowedIndices B x i`. -/
theorem mem_mConvexAllowedIndices_self {Q : ℕ} {B : Finset (Fin Q → ℤ)} {x : Fin Q → ℤ}
    (hx : x ∈ B) (i : Fin Q) : i ∈ mConvexAllowedIndices B x i := by simp [hx]

/-- Whenever $x \in B$, `mConvexAllowedIndices B x i` has positive cardinality. -/
theorem mConvexAllowedIndices_card_pos {Q : ℕ} {B : Finset (Fin Q → ℤ)} {x : Fin Q → ℤ}
    (hx : x ∈ B) (i : Fin Q) : 0 < (mConvexAllowedIndices B x i).card :=
  Finset.card_pos.mpr ⟨i, mem_mConvexAllowedIndices_self hx i⟩

/-- If $B \subseteq \mathbb{Z}_+^Q$ and $x \in B$ satisfies $x_i = 0$, then
`mConvexAllowedIndices B x i = {i}`. -/
theorem mConvexAllowedIndices_eq_singleton_of_eq_zero {Q : ℕ} {B : Finset (Fin Q → ℤ)}
    (hnonneg : ∀ z ∈ B, ∀ k : Fin Q, 0 ≤ z k) {x : Fin Q → ℤ} (hx : x ∈ B) {i : Fin Q}
    (hxi : x i = 0) : mConvexAllowedIndices B x i = {i} := by
  ext j; simp only [mem_mConvexAllowedIndices_iff, Finset.mem_singleton]
  refine ⟨fun hj ↦ ?_, fun h ↦ by subst h; simpa using hx⟩
  by_contra hji; have hnn := hnonneg _ hj i
  simp [Pi.add_apply, Pi.sub_apply, hxi, Ne.symm hji] at hnn

/-- On $B^{(Q)}(n)$, whenever $x \in B^{(Q)}(n)$ satisfies $x_i > 0$, every coordinate is allowed.
-/
theorem mConvexAllowedIndices_simplex_of_pos {Q n : ℕ} {x : Fin Q → ℤ}
    (hx : x ∈ simplexMConvexFinset Q n) {i : Fin Q} (hxi : 0 < x i) :
    mConvexAllowedIndices (simplexMConvexFinset Q n) x i = Finset.univ := by
  have hx' := mem_simplexMConvexFinset_iff.mp hx
  ext j; simp only [mem_mConvexAllowedIndices_iff, Finset.mem_univ, iff_true,
    mem_simplexMConvexFinset_iff, mem_simplexMConvex_iff]
  refine ⟨fun k ↦ ?_, by rw [sum_exchange_int, hx'.2]⟩
  rcases eq_or_ne k i with rfl | hki <;> rcases eq_or_ne k j with rfl | hkj
  · simpa using hx'.1 k
  · simp [hkj]; omega
  · have := hx'.1 k; simp [hki]; omega
  · simpa [hki, hkj] using hx'.1 k

/-- Transition matrix of the natural exchange Markov chain on $B \subseteq \mathbb{Z}^Q$. -/
noncomputable def mConvexMatrix {Q : ℕ} (B : Finset (Fin Q → ℤ)) : Matrix B B ℝ :=
  Matrix.of fun x y ↦ ∑ i : Fin Q, ∑ j ∈ mConvexAllowedIndices B x.1 i,
    if x.1 - Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ) = y.1 then
      1 / ((Q : ℝ) * ((mConvexAllowedIndices B x.1 i).card : ℝ)) else 0

/-- Unfolding formula for `mConvexMatrix`. -/
theorem mConvexMatrix_def {Q : ℕ} (B : Finset (Fin Q → ℤ)) :
    mConvexMatrix B = Matrix.of fun x y ↦ ∑ i : Fin Q, ∑ j ∈ mConvexAllowedIndices B x.1 i,
      if x.1 - Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ) = y.1 then
        1 / ((Q : ℝ) * ((mConvexAllowedIndices B x.1 i).card : ℝ)) else 0 := rfl

/-- Entrywise formula for `mConvexMatrix`. -/
@[simp, grind =]
theorem mConvexMatrix_apply {Q : ℕ} (B : Finset (Fin Q → ℤ)) (x y : B) :
    mConvexMatrix B x y = ∑ i : Fin Q, ∑ j ∈ mConvexAllowedIndices B x.1 i,
      if x.1 - Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ) = y.1 then
        1 / ((Q : ℝ) * ((mConvexAllowedIndices B x.1 i).card : ℝ)) else 0 := rfl

private lemma mConvexMatrix_nonneg {Q : ℕ} (B : Finset (Fin Q → ℤ)) (x y : B) :
    0 ≤ mConvexMatrix B x y := by
  rw [mConvexMatrix_apply]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- For $Q > 0$, `mConvexMatrix B` is row-stochastic. -/
theorem isStochasticMatrix_mConvexMatrix {Q : ℕ} (hQ : 0 < Q) (B : Finset (Fin Q → ℤ)) :
    IsStochasticMatrix (mConvexMatrix B) := by
  refine ⟨mConvexMatrix_nonneg B, fun x ↦ ?_⟩
  simp only [mConvexMatrix_apply]; rw [Finset.sum_comm]
  have hQ_ne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have hinner (i : Fin Q) : (∑ y : B, ∑ j ∈ mConvexAllowedIndices B x.1 i,
      if x.1 - Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ) = y.1 then
        1 / ((Q : ℝ) * ((mConvexAllowedIndices B x.1 i).card : ℝ)) else 0) = 1 / (Q : ℝ) := by
    rw [Finset.sum_comm]
    have hcard_ne : ((mConvexAllowedIndices B x.1 i).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mConvexAllowedIndices_card_pos x.2 i).ne'
    have hterm : ∀ j ∈ mConvexAllowedIndices B x.1 i,
        (∑ y : B, if x.1 - Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ) = y.1 then
          1 / ((Q : ℝ) * ((mConvexAllowedIndices B x.1 i).card : ℝ)) else 0) =
        1 / ((Q : ℝ) * ((mConvexAllowedIndices B x.1 i).card : ℝ)) := fun j hj ↦ by
      have hz := mem_mConvexAllowedIndices_iff.mp hj
      have heq : ∀ y : B,
          (x.1 - Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ) = y.1) ↔ y = ⟨_, hz⟩ :=
        fun y ↦ ⟨fun h ↦ Subtype.ext h.symm, fun h ↦ by rw [h]⟩
      simp only [heq]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; field_simp [hQ_ne, hcard_ne]
  simp_rw [hinner]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel hQ_ne

private lemma pi_single_sub_add_inj {Q : ℕ} {x : Fin Q → ℤ} {i₁ j₁ i₂ j₂ : Fin Q}
    (hij : i₁ ≠ j₁) (heq : x - Pi.single i₁ (1 : ℤ) + Pi.single j₁ (1 : ℤ) =
      x - Pi.single i₂ (1 : ℤ) + Pi.single j₂ (1 : ℤ)) : i₁ = i₂ ∧ j₁ = j₂ := by
  have h1 := congrFun heq i₁; have h2 := congrFun heq j₁
  have hi : i₁ = i₂ := by
    by_contra hne; rcases eq_or_ne i₁ j₂ with rfl | h1j2
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, ↓reduceIte, hij, hne] at h1; omega
    · simp [Pi.add_apply, Pi.sub_apply, hij, hne, h1j2] at h1
  subst hi; refine ⟨rfl, ?_⟩; by_contra hne
  simp [Pi.add_apply, Pi.sub_apply, hij.symm, hne] at h2

/-- Off-diagonal transition probability formula when $y = x - \mathbf{e}_i + \mathbf{e}_j$. -/
theorem mConvexMatrix_apply_of_ne {Q : ℕ} (B : Finset (Fin Q → ℤ)) {x y : B} (hxy : x ≠ y)
    {i j : Fin Q} (hy : y.1 = x.1 - Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ)) :
    mConvexMatrix B x y = 1 / ((Q : ℝ) * ((mConvexAllowedIndices B x.1 i).card : ℝ)) := by
  have hij : i ≠ j := fun h ↦ hxy (Subtype.ext (by subst h; simpa using hy.symm))
  have hj_mem : j ∈ mConvexAllowedIndices B x.1 i := mem_mConvexAllowedIndices_iff.mpr (hy ▸ y.2)
  rw [mConvexMatrix_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [hy.symm]
    · exact fun _ _ hj'ne ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (pi_single_sub_add_inj hij (hy.symm.trans h.symm)).2.symm hj'ne
    · exact fun h ↦ absurd hj_mem h
  · exact fun _ _ hi'ne ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (pi_single_sub_add_inj hij (hy.symm.trans h.symm)).1.symm hi'ne
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- The natural exchange transition matrix `mConvexMatrix B` is symmetric. -/
theorem isSymm_mConvexMatrix {Q : ℕ} (B : Finset (Fin Q → ℤ)) : (mConvexMatrix B).IsSymm := by
  ext x y; simp only [Matrix.transpose_apply]
  by_cases hxy : y = x
  · subst hxy; rfl
  · by_cases hex : ∃ i j : Fin Q, x.1 = y.1 - Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ)
    · obtain ⟨i, j, hx⟩ := hex
      have hy : y.1 = x.1 - Pi.single j (1 : ℤ) + Pi.single i (1 : ℤ) := by
        ext k; have := congrFun hx k; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; omega
      have hset : mConvexAllowedIndices B y.1 i = mConvexAllowedIndices B x.1 j := by
        ext k; simp only [mem_mConvexAllowedIndices_iff]
        have hvec : x.1 - Pi.single j (1 : ℤ) + Pi.single k (1 : ℤ) =
            y.1 - Pi.single i (1 : ℤ) + Pi.single k (1 : ℤ) := by
          ext r; have := congrFun hx r; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; omega
        rw [hvec]
      rw [mConvexMatrix_apply_of_ne B hxy hx, mConvexMatrix_apply_of_ne B (Ne.symm hxy) hy, hset]
    · push Not at hex
      have h1 : mConvexMatrix B y x = 0 := by
        rw [mConvexMatrix_apply]; exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd (Eq.symm h) (hex i j)
      have h2 : mConvexMatrix B x y = 0 := by
        rw [mConvexMatrix_apply]; refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd ?_ (hex i j)
        ext k; have := congrFun h k; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; omega
      rw [h1, h2]

/-- Every state $x \in B$ has strictly positive self-holding probability when $Q > 0$. -/
theorem mConvexMatrix_diag_pos {Q : ℕ} (hQ : 0 < Q) (B : Finset (Fin Q → ℤ)) (x : B) :
    0 < mConvexMatrix B x x := by
  let i₀ : Fin Q := ⟨0, hQ⟩
  rw [mConvexMatrix_apply]
  refine Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun _ _ ↦ by split_ifs <;> positivity)
      ⟨i₀, mem_mConvexAllowedIndices_self x.2 i₀, ?_⟩⟩
  have := mConvexAllowedIndices_card_pos x.2 i₀; simp only [sub_add_cancel, ↓reduceIte]; positivity

/-- Positive diagonal iterates from nonnegativity and strictly positive diagonal entries. -/
theorem pow_diag_pos_of_diag_pos {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hnn : ∀ x y, 0 ≤ P x y) (hdiag : ∀ x, 0 < P x x) (x : S) (k : ℕ) :
    0 < (P ^ k) x x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos' (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hnn k x z) (hnn z x))
      ⟨x, Finset.mem_univ x, mul_pos ih (hdiag x)⟩

/-- For $Q > 0$, `mConvexMatrix B` is aperiodic. -/
theorem isAperiodic_mConvexMatrix {Q : ℕ} (hQ : 0 < Q) (B : Finset (Fin Q → ℤ)) :
    (mConvexMatrix B).IsAperiodic :=
  (Matrix.isAperiodic_iff _).mpr fun x ↦ ⟨0, fun k _ ↦
    pow_diag_pos_of_diag_pos (mConvexMatrix_nonneg B) (mConvexMatrix_diag_pos hQ B) x k⟩

private lemma l1_natAbs_step_lt {Q : ℕ} {x y : Fin Q → ℤ} {i j : Fin Q}
    (hi : y i < x i) (hj : x j < y j) :
    ∑ k : Fin Q,
      ((x - Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ) : Fin Q → ℤ) k - y k).natAbs <
      ∑ k : Fin Q, (x k - y k).natAbs := by
  have hij : i ≠ j := fun h ↦ by subst h; omega
  have hle : ∀ k : Fin Q,
      ((x - Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ) : Fin Q → ℤ) k - y k).natAbs ≤
        (x k - y k).natAbs := fun k ↦ by
    rcases eq_or_ne k i with rfl | hki
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, ↓reduceIte, hij]; omega
    · rcases eq_or_ne k j with rfl | hkj
      · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, hki, ↓reduceIte]; omega
      · simp [Pi.add_apply, Pi.sub_apply, hki, hkj]
  have hlt : ((x - Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ) : Fin Q → ℤ) i - y i).natAbs <
      (x i - y i).natAbs := by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, ↓reduceIte, hij]; omega
  exact Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨i, Finset.mem_univ i, hlt⟩

/-- When $Q > 0$ and $B$ is a finite M-convex set, `mConvexMatrix B` is irreducible. -/
theorem isIrreducible_mConvexMatrix {Q : ℕ} {n : ℤ} {B : Finset (Fin Q → ℤ)} (hQ : 0 < Q)
    (hB : IsMConvexSet n (B : Set (Fin Q → ℤ))) : (mConvexMatrix B).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (mConvexMatrix_nonneg B)]
  suffices h : ∀ d : ℕ, ∀ x y : B, ∑ k : Fin Q, (x.1 k - y.1 k).natAbs ≤ d →
      ∃ m > 0, 0 < ((mConvexMatrix B) ^ m) x y from fun x y ↦ h _ x y le_rfl
  intro d; induction d with
  | zero =>
    intro x y hd
    have heq : x = y := Subtype.ext (funext fun k ↦ by
      have hk := Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans hd)
      omega)
    subst heq; exact ⟨1, Nat.one_pos, by simpa using mConvexMatrix_diag_pos hQ B x⟩
  | succ d ih =>
    intro x y hd; by_cases hxy : x = y
    · subst hxy; exact ⟨1, Nat.one_pos, by simpa using mConvexMatrix_diag_pos hQ B x⟩
    · have hex_gt : ∃ i : Fin Q, y.1 i < x.1 i := by
        by_contra! hle; have hsum_eq := (hB.1 x.1 x.2).trans (hB.1 y.1 y.2).symm
        apply hxy; apply Subtype.ext; ext k; by_contra hne
        have := Finset.sum_lt_sum (fun r _ ↦ hle r)
          ⟨k, Finset.mem_univ k, lt_of_le_of_ne (hle k) hne⟩
        omega
      obtain ⟨i, hi⟩ := hex_gt
      obtain ⟨j, hj, hzB, -⟩ := hB.2 x.2 y.2 (Subtype.coe_ne_coe.mpr hxy) i hi
      let z : B := ⟨x.1 - Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ), hzB⟩
      have hxz_pos : 0 < mConvexMatrix B x z := by
        have hne_xz : x ≠ z := fun h ↦ by
          have hij : i ≠ j := fun hij ↦ by subst hij; omega
          have hval := congrFun (congrArg Subtype.val h) i
          simp only [z, Pi.add_apply, Pi.sub_apply, Pi.single_apply, ↓reduceIte, hij] at hval; omega
        rw [mConvexMatrix_apply_of_ne B hne_xz rfl]
        have := mConvexAllowedIndices_card_pos x.2 i; positivity
      obtain ⟨m, _, hm⟩ := ih z y (Nat.le_of_lt_succ ((l1_natAbs_step_lt hi hj).trans_le hd))
      refine ⟨m + 1, Nat.succ_pos m, ?_⟩; rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_pos' (fun w _ ↦ mul_nonneg (mConvexMatrix_nonneg B x w)
        (Matrix.pow_apply_nonneg (mConvexMatrix_nonneg B) m w y))
        ⟨z, Finset.mem_univ z, mul_pos hxz_pos hm⟩

/-- When $Q > 0$ and $B$ is a finite M-convex set, `mConvexMatrix B` is primitive. -/
theorem isPrimitive_mConvexMatrix {Q : ℕ} {n : ℤ} {B : Finset (Fin Q → ℤ)} (hQ : 0 < Q)
    (hB : IsMConvexSet n (B : Set (Fin Q → ℤ))) : (mConvexMatrix B).IsPrimitive :=
  (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mpr
    ⟨isIrreducible_mConvexMatrix hQ hB, isAperiodic_mConvexMatrix hQ B⟩

/-- Uniform probability vector `fun _ ↦ 1 / B.card` on a finite subset $B \subseteq \mathbb{Z}^Q$.
-/
noncomputable def mConvexUniformDist {Q : ℕ} (B : Finset (Fin Q → ℤ)) : B → ℝ :=
  fun _ ↦ 1 / (B.card : ℝ)

/-- Unfolding formula for `mConvexUniformDist`. -/
@[simp, grind =]
theorem mConvexUniformDist_apply {Q : ℕ} (B : Finset (Fin Q → ℤ)) (x : B) :
    mConvexUniformDist B x = 1 / (B.card : ℝ) := rfl

/-- When $B$ is nonempty, `mConvexUniformDist B` is a probability distribution. -/
theorem isProbDist_mConvexUniformDist {Q : ℕ} {B : Finset (Fin Q → ℤ)} (hBne : B.Nonempty) :
    IsProbDist (mConvexUniformDist B) := by
  refine ⟨fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _), ?_⟩
  simp only [mConvexUniformDist_apply, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hBne).ne')

/-- `mConvexMatrix B` is reversible with respect to `mConvexUniformDist B`. -/
theorem isReversibleMeasure_mConvexMatrix {Q : ℕ} (B : Finset (Fin Q → ℤ)) :
    IsReversibleMeasure (mConvexMatrix B) (mConvexUniformDist B) := fun x y ↦ by
  simp only [mConvexUniformDist_apply]; rw [(isSymm_mConvexMatrix B).apply x y]

/-- For $Q > 0$, `mConvexUniformDist B` is stationary for `mConvexMatrix B`. -/
theorem isStationaryMeasure_mConvexMatrix {Q : ℕ} (hQ : 0 < Q) (B : Finset (Fin Q → ℤ)) :
    IsStationaryMeasure (mConvexMatrix B) (mConvexUniformDist B) :=
  (isReversibleMeasure_mConvexMatrix B).isStationaryMeasure (isStochasticMatrix_mConvexMatrix hQ B)

/-- When $Q > 0$ and $B$ is a nonempty finite M-convex set, `mConvexUniformDist B` is the unique
stationary probability distribution of `mConvexMatrix B`. -/
theorem eq_mConvexUniformDist_of_isStationaryMeasure {Q : ℕ} {n : ℤ} {B : Finset (Fin Q → ℤ)}
    (hQ : 0 < Q) (hBne : B.Nonempty) (hB : IsMConvexSet n (B : Set (Fin Q → ℤ))) {ν : B → ℝ}
    (hν_prob : IsProbDist ν) (hν_stat : IsStationaryMeasure (mConvexMatrix B) ν) :
    ν = mConvexUniformDist B := by
  have htend := (isPrimitive_mConvexMatrix hQ hB).tendsto_maxTvDist
    (isStochasticMatrix_mConvexMatrix hQ B) (isStationaryMeasure_mConvexMatrix hQ B)
    (isProbDist_mConvexUniformDist hBne)
  have hle : ∀ t : ℕ, tvDistVec ν (mConvexUniformDist B) ≤
      (mConvexMatrix B).maxTvDist (mConvexUniformDist B) t := fun t ↦ by
    have hpow : ν ᵥ* (mConvexMatrix B) ^ t = ν := hν_stat.pow t
    rw [← hpow]; exact tvDistVec_vecMul_pow_le_maxTvDist (mConvexMatrix B) _ t hν_prob
  exact tvDistVec_eq_zero_iff.mp (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle) (tvDistVec_nonneg _ _))

/-- Tilted partition constant on `LoadSpace Q n κ`. -/
noncomputable def tiltedBoundedLoadPartition (Q n κ : ℕ) (lam : ℝ) : ℝ :=
  (lam ^ n / (∑ k ∈ Finset.range (κ + 1), lam ^ k) ^ Q) *
    (Fintype.card (LoadSpace Q n κ) : ℝ)

/-- For $Q > 0$, $n \le \kappa$, and $\lambda > 0$, the uniform distribution on
`LoadSpace Q n κ` equals the tilted geometric product formula. -/
theorem uniformBoundedLoadDist_eq_tilted {Q n κ : ℕ} (hQ : 0 < Q) (hnκ : n ≤ κ) {lam : ℝ}
    (hlam : 0 < lam) (ξ : LoadSpace Q n κ) :
    (1 : ℝ) / (Fintype.card (LoadSpace Q n κ) : ℝ) =
      (1 / tiltedBoundedLoadPartition Q n κ lam) *
        ∏ v : Fin Q, (lam ^ (ξ.1 v) / ∑ k ∈ Finset.range (κ + 1), lam ^ k) := by
  have : Nonempty (LoadSpace Q n κ) :=
    (simplexBoundedLoadEquiv (Q := Q) hnκ).nonempty_congr.mp
      (simplexMConvexType_nonempty_of_pos hQ n)
  have hcard_ne : (Fintype.card (LoadSpace Q n κ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set S : ℝ := ∑ k ∈ Finset.range (κ + 1), lam ^ k
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k _ ↦ pow_pos hlam k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos κ)⟩
  have hSQ_ne : S ^ Q ≠ 0 := (pow_pos hS_pos Q).ne'
  have hlam_ne : lam ^ n ≠ 0 := (pow_pos hlam n).ne'
  have hprod : (∏ v : Fin Q, (lam ^ (ξ.1 v) / S)) = lam ^ n / S ^ Q := by
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ξ.2.2, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [hprod]
  change 1 / (Fintype.card (LoadSpace Q n κ) : ℝ) =
    1 / (lam ^ n / S ^ Q * (Fintype.card (LoadSpace Q n κ) : ℝ)) * (lam ^ n / S ^ Q)
  field_simp [hcard_ne, hSQ_ne, hlam_ne]

/-! ### 3. Simplex Uniform Distribution and Natural / Lazy Exchange Chains -/

/-- Uniform probability distribution on `SimplexMConvexType Q n`. -/
noncomputable def uniformSimplexDist (Q n : ℕ) : SimplexMConvexType Q n → ℝ :=
  fun _ ↦ 1 / (Fintype.card (SimplexMConvexType Q n) : ℝ)

/-- Unfolding formula for `uniformSimplexDist`. -/
@[simp, grind =]
theorem uniformSimplexDist_apply (Q n : ℕ) (x : SimplexMConvexType Q n) :
    uniformSimplexDist Q n x = 1 / (Fintype.card (SimplexMConvexType Q n) : ℝ) := rfl

/-- When $Q > 0$, `uniformSimplexDist Q n` is a probability distribution. -/
theorem isProbDist_uniformSimplexDist {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    IsProbDist (uniformSimplexDist Q n) := by
  have : Nonempty (SimplexMConvexType Q n) := simplexMConvexType_nonempty_of_pos hQ n
  refine ⟨fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _), ?_⟩
  simp only [uniformSimplexDist_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Elementary particle move on `SimplexMConvexType Q n`: if $x_i > 0$, move one unit from $i$ to
$j$; if $x_i = 0$, stay at $x$. -/
def simplexMove {Q n : ℕ} (x : SimplexMConvexType Q n) (i j : Fin Q) : SimplexMConvexType Q n :=
  if h : 0 < x.1 i then
    ⟨fun k ↦ (if k = i then x.1 k - 1 else x.1 k) + (if k = j then 1 else 0), by
      have h1 : ∑ k : Fin Q, (if k = i then x.1 k - 1 else x.1 k) + 1 = ∑ k : Fin Q, x.1 k := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ x.1 (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have hsum_eq : ∑ k ∈ Finset.univ.erase i, (if k = i then x.1 k - 1 else x.1 k) =
            ∑ k ∈ Finset.univ.erase i, x.1 k :=
          Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
        rw [hsum_eq]; omega
      simp [Finset.sum_add_distrib, h1, x.2]⟩
  else x

/-- Moving a unit from $i$ to $i$ leaves `x` unchanged. -/
@[simp, grind =]
theorem simplexMove_self {Q n : ℕ} (x : SimplexMConvexType Q n) (i : Fin Q) :
    simplexMove x i i = x := by
  by_cases h : 0 < x.1 i
  · simp only [simplexMove, h, ↓reduceDIte]; refine Subtype.ext (funext fun k ↦ ?_)
    rcases eq_or_ne k i with rfl | hki
    · simp; omega
    · simp [hki]
  · simp [simplexMove, h]

/-- If `x.1 i = 0`, `simplexMove x i j` leaves `x` unchanged. -/
theorem simplexMove_of_eq_zero {Q n : ℕ} (x : SimplexMConvexType Q n) {i : Fin Q}
    (hi : x.1 i = 0) (j : Fin Q) : simplexMove x i j = x := by simp [simplexMove, hi]

/-- Coordinate evaluation of `simplexMove x i j` when `0 < x.1 i`. -/
theorem simplexMove_val_of_pos {Q n : ℕ} (x : SimplexMConvexType Q n) {i : Fin Q}
    (hi : 0 < x.1 i) (j k : Fin Q) : (simplexMove x i j).1 k =
      (if k = i then x.1 k - 1 else x.1 k) + (if k = j then 1 else 0) := by
  simp [simplexMove, hi]

/-- Integer embedding formula for `simplexMove x i j` when `0 < x.1 i`. -/
theorem simplexMove_toZ_of_pos {Q n : ℕ} (x : SimplexMConvexType Q n) {i : Fin Q}
    (hi : 0 < x.1 i) (j : Fin Q) : simplexMConvexToZ (simplexMove x i j) =
      simplexMConvexToZ x - Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ) := by
  ext k; simp only [simplexMConvexToZ_apply, Pi.add_apply, Pi.sub_apply]
  have hval : (simplexMove x i j).1 k =
      (if k = i then x.1 k - 1 else x.1 k) + (if k = j then 1 else 0) := by simp [simplexMove, hi]
  rw [hval]; rcases eq_or_ne k i with rfl | hki <;> rcases eq_or_ne k j with rfl | hkj
  · simp; omega
  · simp only [↓reduceIte, hkj, add_zero, Pi.single_apply]; omega
  · simp [hki]
  · simp [hki, hkj]

/-- Transition matrix of the natural exchange Markov chain on `SimplexMConvexType Q n`. -/
noncomputable def simplexMatrix (Q n : ℕ) :
    Matrix (SimplexMConvexType Q n) (SimplexMConvexType Q n) ℝ :=
  (mConvexMatrix (simplexMConvexFinset Q n)).reindex
    (simplexMConvexFinsetEquiv Q n).symm (simplexMConvexFinsetEquiv Q n).symm

/-- Reindexing `simplexMatrix Q n` recovers `mConvexMatrix (simplexMConvexFinset Q n)`. -/
theorem simplexMatrix_reindex_eq_mConvexMatrix (Q n : ℕ) :
    (simplexMatrix Q n).reindex (simplexMConvexFinsetEquiv Q n) (simplexMConvexFinsetEquiv Q n) =
      mConvexMatrix (simplexMConvexFinset Q n) := by simp [simplexMatrix]

/-- Uniform $(i, j) \in \mathrm{Fin}\,Q \times \mathrm{Fin}\,Q$ representation of
`simplexMatrix Q n` when $Q > 0$. -/
theorem simplexMatrix_apply_eq_sum_simplexMove {Q : ℕ} (hQ : 0 < Q) (n : ℕ)
    (x y : SimplexMConvexType Q n) : simplexMatrix Q n x y =
      ∑ i : Fin Q, ∑ j : Fin Q, if simplexMove x i j = y then 1 / ((Q : ℝ) ^ 2) else 0 := by
  have hQ_ne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  simp only [simplexMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    mConvexMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set xB : ↥(simplexMConvexFinset Q n) := simplexMConvexFinsetEquiv Q n x
  set yB : ↥(simplexMConvexFinset Q n) := simplexMConvexFinsetEquiv Q n y
  by_cases hxi : 0 < x.1 i
  · have hxiZ : (0 : ℤ) < xB.1 i := by change (0 : ℤ) < (x.1 i : ℤ); exact_mod_cast hxi
    rw [mConvexAllowedIndices_simplex_of_pos xB.2 hxiZ, Finset.card_univ, Fintype.card_fin]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq_iff : (xB.1 - Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ) = yB.1) ↔
        simplexMove x i j = y := by
      change (simplexMConvexToZ x - Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ) =
        simplexMConvexToZ y) ↔ _
      rw [← simplexMove_toZ_of_pos x hxi j]
      exact ⟨fun h ↦ simplexMConvexToZ_injective Q n h, fun h ↦ congrArg simplexMConvexToZ h⟩
    simp only [heq_iff, sq]
  · have hxi0 : x.1 i = 0 := Nat.eq_zero_of_not_pos hxi
    have hxiZ0 : xB.1 i = 0 := by change (x.1 i : ℤ) = 0; exact_mod_cast hxi0
    have hsing := mConvexAllowedIndices_eq_singleton_of_eq_zero
      (fun z hz ↦ (mem_simplexMConvexFinset_iff.mp hz).1) xB.2 hxiZ0
    rw [hsing, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one, sub_add_cancel]
    simp_rw [simplexMove_of_eq_zero x hxi0]
    have heq_iff : (xB.1 = yB.1) ↔ x = y :=
      ⟨fun h ↦ simplexMConvexToZ_injective Q n h, fun h ↦ congrArg simplexMConvexToZ h⟩
    simp only [heq_iff]; by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [hQ_ne]
    · simp [hxy]

/-- `simplexMatrix Q n` is symmetric. -/
theorem isSymm_simplexMatrix (Q n : ℕ) : (simplexMatrix Q n).IsSymm := by
  ext x y; simp only [simplexMatrix, Matrix.transpose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  exact (isSymm_mConvexMatrix (simplexMConvexFinset Q n)).apply _ _

/-- For $Q > 0$, `simplexMatrix Q n` is row-stochastic. -/
theorem isStochasticMatrix_simplexMatrix {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    IsStochasticMatrix (simplexMatrix Q n) := by
  have hS := isStochasticMatrix_mConvexMatrix hQ (simplexMConvexFinset Q n)
  refine ⟨fun _ _ ↦ hS.nonneg _ _, fun x ↦ ?_⟩
  change ∑ y, mConvexMatrix (simplexMConvexFinset Q n)
    (simplexMConvexFinsetEquiv Q n x) (simplexMConvexFinsetEquiv Q n y) = 1
  rw [Equiv.sum_comp (simplexMConvexFinsetEquiv Q n)
    (fun z ↦ mConvexMatrix (simplexMConvexFinset Q n) (simplexMConvexFinsetEquiv Q n x) z)]
  exact hS.row_sum _

/-- `simplexMatrix Q n` is reversible with respect to `uniformSimplexDist Q n`. -/
theorem isReversibleMeasure_simplexMatrix (Q n : ℕ) :
    IsReversibleMeasure (simplexMatrix Q n) (uniformSimplexDist Q n) := fun x y ↦ by
  simp only [uniformSimplexDist_apply]; rw [(isSymm_simplexMatrix Q n).apply x y]

/-- For $Q > 0$, `uniformSimplexDist Q n` is stationary for `simplexMatrix Q n`. -/
theorem isStationaryMeasure_simplexMatrix {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    IsStationaryMeasure (simplexMatrix Q n) (uniformSimplexDist Q n) :=
  (isReversibleMeasure_simplexMatrix Q n).isStationaryMeasure
    (isStochasticMatrix_simplexMatrix hQ n)

/-- For $Q > 0$, `simplexMatrix Q n` is irreducible. -/
theorem isIrreducible_simplexMatrix {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    (simplexMatrix Q n).IsIrreducible := by
  have hM : IsMConvexSet (n : ℤ) (simplexMConvexFinset Q n : Set (Fin Q → ℤ)) := by
    rw [coe_simplexMConvexFinset]; exact isMConvexSet_simplexMConvex Q n
  have hIrr := isIrreducible_mConvexMatrix hQ hM
  rw [Matrix.isIrreducible_iff_exists_pow_pos (isStochasticMatrix_simplexMatrix hQ n).nonneg]
  intro x y
  obtain ⟨k, hk_pos, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos (mConvexMatrix_nonneg _)).mp
    hIrr (simplexMConvexFinsetEquiv Q n x) (simplexMConvexFinsetEquiv Q n y)
  have hpow : ∀ m : ℕ, ∀ u v : SimplexMConvexType Q n, ((simplexMatrix Q n) ^ m) u v =
      ((mConvexMatrix (simplexMConvexFinset Q n)) ^ m)
        (simplexMConvexFinsetEquiv Q n u) (simplexMConvexFinsetEquiv Q n v) := by
    intro m; induction m with
    | zero => intro u v; simp only [pow_zero, Matrix.one_apply, Equiv.apply_eq_iff_eq]
    | succ m ih =>
      intro u v; simp only [pow_succ, Matrix.mul_apply, ih]
      exact Equiv.sum_comp (simplexMConvexFinsetEquiv Q n)
        (fun w ↦ ((mConvexMatrix (simplexMConvexFinset Q n)) ^ m)
          (simplexMConvexFinsetEquiv Q n u) w *
          mConvexMatrix (simplexMConvexFinset Q n) w (simplexMConvexFinsetEquiv Q n v))
  exact ⟨k, hk_pos, (hpow k x y).symm ▸ hk⟩

/-- For $Q > 0$, `simplexMatrix Q n` is primitive. -/
theorem isPrimitive_simplexMatrix {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    (simplexMatrix Q n).IsPrimitive :=
  (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mpr
    ⟨isIrreducible_simplexMatrix hQ n, fun x ↦ ⟨0, fun k _ ↦
      pow_diag_pos_of_diag_pos (isStochasticMatrix_simplexMatrix hQ n).nonneg
        (fun z ↦ mConvexMatrix_diag_pos hQ (simplexMConvexFinset Q n)
          (simplexMConvexFinsetEquiv Q n z)) x k⟩⟩

/-- Lazy version $P_{\mathrm{lazy}} = \frac{1}{2}(I + P)$ of `simplexMatrix Q n`. -/
noncomputable def lazySimplexMatrix (Q n : ℕ) :
    Matrix (SimplexMConvexType Q n) (SimplexMConvexType Q n) ℝ := (simplexMatrix Q n).lazyChain

/-- Unfolding formula for `lazySimplexMatrix`. -/
theorem lazySimplexMatrix_def (Q n : ℕ) :
    lazySimplexMatrix Q n = (simplexMatrix Q n).lazyChain := rfl

/-- `lazySimplexMatrix Q n` is symmetric. -/
theorem isSymm_lazySimplexMatrix (Q n : ℕ) : (lazySimplexMatrix Q n).IsSymm := by
  ext x y; simp only [lazySimplexMatrix_def, Matrix.transpose_apply, Matrix.lazyChain_apply]
  rw [(isSymm_simplexMatrix Q n).apply x y]; by_cases h : x = y <;> simp [h, eq_comm]

/-- For $Q > 0$, `lazySimplexMatrix Q n` is row-stochastic. -/
theorem isStochasticMatrix_lazySimplexMatrix {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    IsStochasticMatrix (lazySimplexMatrix Q n) :=
  Matrix.isStochasticMatrix_lazyChain (isStochasticMatrix_simplexMatrix hQ n)

/-- `lazySimplexMatrix Q n` is reversible with respect to `uniformSimplexDist Q n`. -/
theorem isReversibleMeasure_lazySimplexMatrix (Q n : ℕ) :
    IsReversibleMeasure (lazySimplexMatrix Q n) (uniformSimplexDist Q n) :=
  Matrix.isReversibleMeasure_lazyChain (isReversibleMeasure_simplexMatrix Q n)

/-- For $Q > 0$, `uniformSimplexDist Q n` is stationary for `lazySimplexMatrix Q n`. -/
theorem isStationaryMeasure_lazySimplexMatrix {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    IsStationaryMeasure (lazySimplexMatrix Q n) (uniformSimplexDist Q n) :=
  Matrix.isStationaryMeasure_lazyChain_iff.mpr (isStationaryMeasure_simplexMatrix hQ n)

/-- For $Q > 0$, `lazySimplexMatrix Q n` is primitive. -/
theorem isPrimitive_lazySimplexMatrix {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    (lazySimplexMatrix Q n).IsPrimitive :=
  Matrix.isPrimitive_lazyChain_of_isIrreducible (isIrreducible_simplexMatrix hQ n)

/-- Uniform $(i, j)$ sum formula for `lazySimplexMatrix Q n` when $Q > 0$. -/
theorem lazySimplexMatrix_apply_eq_sum {Q : ℕ} (hQ : 0 < Q) (n : ℕ)
    (x z : SimplexMConvexType Q n) : lazySimplexMatrix Q n x z =
      (1 / (2 * (Q : ℝ) ^ 2)) * ∑ i : Fin Q, ∑ j : Fin Q,
        ((if simplexMove x i j = z then (1 : ℝ) else 0) + (if x = z then 1 else 0)) := by
  have hQ2_ne : (Q : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hQ.ne')
  rw [lazySimplexMatrix_def, Matrix.lazyChain_apply, simplexMatrix_apply_eq_sum_simplexMove hQ n]
  simp only [Finset.sum_add_distrib, mul_add]
  have hconst : (1 / (2 * (Q : ℝ) ^ 2)) *
      (∑ _i : Fin Q, ∑ _j : Fin Q, if x = z then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) * (if x = z then 1 else 0) := by
    by_cases hxz : x = z
    · simp only [hxz, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [hQ2_ne]
    · simp [hxz]
  have hmove : (1 / (2 * (Q : ℝ) ^ 2)) *
      (∑ i : Fin Q, ∑ j : Fin Q, if simplexMove x i j = z then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) * ∑ i : Fin Q, ∑ j : Fin Q,
        if simplexMove x i j = z then 1 / (Q : ℝ) ^ 2 else 0 := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hmove, hconst]; ring

end Papers.arxiv_2502_06071
