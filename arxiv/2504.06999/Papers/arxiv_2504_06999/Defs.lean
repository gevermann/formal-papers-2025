module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Extremal Planar
   Matchings of Inhomogenous Random Bipartite Graphs", arXiv:2504.06999v1,
   https://arxiv.org/abs/2504.06999v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.CompleteLattice.Finset

/-!
# Definitions for Extremal Planar Matchings of Inhomogeneous Random Bipartite Graphs

This module establishes the core definitions, canonical carriers on
`completeBipartiteGraph (Fin n) (Fin n)`, and basic structural and measurability APIs for
planar matchings, length-constrained planar matchings, minimum-weight planar matchings,
and quantile scaling parameters.

## Main declarations

* `Papers.arxiv_2504_06999.edgeLength`: length `|i - j|` of a bipartite edge `(u_i, v_j)`.
* `Papers.arxiv_2504_06999.IsPlanarMatching`: predicate characterizing planar matchings in
  `K_{n,n}` (`i_1 < ... < i_t` and `j_1 < ... < j_t`), together with its bridge to
  `SimpleGraph.Subgraph.IsMatching`.
* `Papers.arxiv_2504_06999.IsLengthConstrainedPlanarMatching`: `L`-constrained planar matching
  (Definition 1).
* `Papers.arxiv_2504_06999.maxConstrainedPlanarMatchingSize`: maximum size `U_n(L)` of an
  `L`-constrained planar matching in a subgraph of `K_{n,n}`.
* `Papers.arxiv_2504_06999.minWeightPlanarMatching`, `optPlanarMatching`, `numPivotalEdges`:
  minimum weight `M_n(τ)`, deterministic tie-broken optimal matching, and pivotal edge count `L_n`.
* `Papers.arxiv_2504_06999.minWeightLowerQuantile`, `minWeightUpperQuantile`,
  `minWeightVarianceScale`: extended-nonnegative quantile scales `s_n`, `t_n`, `c_n`.

## Source correspondence

* Section 2, Definition 1, Eq. (2.2), and Figure 1 in `arXiv:2504.06999v1`.
* Section 3, Definition 2, Eqs. (3.1)–(3.2), and Eq. (3.5).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2504_06999

/-! ### 1. Edge Lengths and Canonical Matching Codes in `K_{n,n}` -/

section BipartiteEdges

/-- The length `|i - j|` of the edge `e = (i, j)` in `K_{n,n}`. -/
def edgeLength {n : ℕ} (e : Fin n × Fin n) : ℕ :=
  Int.natAbs ((e.1 : ℤ) - e.2)

/-- Definitional expansion of `edgeLength`. -/
theorem edgeLength_def {n : ℕ} (e : Fin n × Fin n) :
    edgeLength e = Int.natAbs ((e.1 : ℤ) - e.2) := by rfl

/-- Real-valued characterization of `edgeLength e ≤ L`. -/
@[simp]
theorem edgeLength_cast_le_iff {n : ℕ} (e : Fin n × Fin n) (L : ℝ) :
    (edgeLength e : ℝ) ≤ L ↔ |(e.1 : ℝ) - (e.2 : ℝ)| ≤ L := by
  rw [edgeLength_def]
  have hcast : ((Int.natAbs ((e.1 : ℤ) - (e.2 : ℤ)) : ℕ) : ℝ) = |(e.1 : ℝ) - (e.2 : ℝ)| := by
    rw [← Int.cast_natCast (Int.natAbs ((e.1 : ℤ) - (e.2 : ℤ))), Int.natCast_natAbs,
      Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  rw [hcast]

/-- Binary code of a finite edge set `M : Finset (Fin n × Fin n)` for canonical tie-breaking. -/
def matchingCode {n : ℕ} (M : Finset (Fin n × Fin n)) : ℕ :=
  ∑ e ∈ M, 2 ^ (e.1.1 * n + e.2.1)

/-- Definitional expansion of `matchingCode`. -/
theorem matchingCode_def {n : ℕ} (M : Finset (Fin n × Fin n)) :
    matchingCode M = ∑ e ∈ M, 2 ^ (e.1.1 * n + e.2.1) := by rfl

private lemma edge_bit_injective (n : ℕ) :
    Function.Injective (fun e : Fin n × Fin n ↦ e.1.1 * n + e.2.1) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  dsimp only at h
  have hj₁ : j₁.1 < n := j₁.isLt
  have hj₂ : j₂.1 < n := j₂.isLt
  have hi : i₁.1 = i₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : i₁.1 * n + j₁.1 < (i₁.1 + 1) * n := by rw [add_mul, one_mul]; omega
      have h2 : (i₁.1 + 1) * n ≤ i₂.1 * n := Nat.mul_le_mul_right n hlt
      omega
    · have h1 : i₂.1 * n + j₂.1 < (i₂.1 + 1) * n := by rw [add_mul, one_mul]; omega
      have h2 : (i₂.1 + 1) * n ≤ i₁.1 * n := Nat.mul_le_mul_right n hlt
      omega
  have hj : j₁.1 = j₂.1 := by
    rw [hi] at h
    omega
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

private lemma sum_two_pow_lt (M : ℕ) :
    ∑ k ∈ Finset.range M, 2 ^ k < 2 ^ M := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma sum_two_pow_subset_lt {s : Finset ℕ} {m : ℕ} (hm : ∀ k ∈ s, k < m) :
    ∑ k ∈ s, 2 ^ k < 2 ^ m := by
  calc ∑ k ∈ s, 2 ^ k
      ≤ ∑ k ∈ Finset.range m, 2 ^ k := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr (hm k hk)) ?_
        intro _ _ _; exact Nat.zero_le _
    _ < 2 ^ m := sum_two_pow_lt m

private lemma finset_sum_two_pow_injective {ι : Type*} {f : ι → ℕ}
    (hf : Function.Injective f) :
    Function.Injective (fun S : Finset ι ↦ ∑ i ∈ S, 2 ^ f i) := by
  classical
  intro S T hST
  by_contra hne
  let S' := S \ T
  let T' := T \ S
  have hsum_eq : ∑ i ∈ S', 2 ^ f i = ∑ i ∈ T', 2 ^ f i := by
    have hS : ∑ i ∈ S, 2 ^ f i = (∑ i ∈ S', 2 ^ f i) + ∑ i ∈ S ∩ T, 2 ^ f i := by
      have hsdiff : S \ (S ∩ T) = S' := by ext x; simp [S']
      rw [← hsdiff, Finset.sum_sdiff (Finset.inter_subset_left : S ∩ T ⊆ S)]
    have hT : ∑ i ∈ T, 2 ^ f i = (∑ i ∈ T', 2 ^ f i) + ∑ i ∈ S ∩ T, 2 ^ f i := by
      have hsdiff : T \ (S ∩ T) = T' := by ext x; simp [T']
      rw [← hsdiff, Finset.sum_sdiff (Finset.inter_subset_right : S ∩ T ⊆ T)]
    dsimp only at hST
    omega
  have hne_symm : (S' ∪ T').Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hempty
    have h1 : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hempty.1
    have h2 : T ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hempty.2
    exact hne (Finset.Subset.antisymm h1 h2)
  let imgs := (S' ∪ T').image f
  have himgs : imgs.Nonempty := hne_symm.image f
  let m := imgs.max' himgs
  have hm_mem : m ∈ imgs := Finset.max'_mem imgs himgs
  rcases Finset.mem_image.mp hm_mem with ⟨x, hx, hfx⟩
  rcases Finset.mem_union.mp hx with hxS | hxT
  · have hlt : ∑ i ∈ T', 2 ^ f i < 2 ^ m := by
      have hsub_inj : Set.InjOn f (T' : Set ι) := fun a _ b _ hab ↦ hf hab
      rw [← Finset.sum_image hsub_inj]
      refine sum_two_pow_subset_lt fun k hk ↦ ?_
      rcases Finset.mem_image.mp hk with ⟨y, hy, rfl⟩
      have hle : f y ≤ m :=
        Finset.le_max' imgs _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hy))
      have hne_yx : y ≠ x := by
        rintro rfl
        exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hxS).1
      exact lt_of_le_of_ne hle (fun heq ↦ hne_yx (hf (heq.trans hfx.symm)))
    have hge : 2 ^ m ≤ ∑ i ∈ S', 2 ^ f i := by
      rw [← hfx]
      exact Finset.single_le_sum (f := fun i ↦ 2 ^ f i) (fun (_ : ι) _ ↦ Nat.zero_le _) hxS
    omega
  · have hlt : ∑ i ∈ S', 2 ^ f i < 2 ^ m := by
      have hsub_inj : Set.InjOn f (S' : Set ι) := fun a _ b _ hab ↦ hf hab
      rw [← Finset.sum_image hsub_inj]
      refine sum_two_pow_subset_lt fun k hk ↦ ?_
      rcases Finset.mem_image.mp hk with ⟨y, hy, rfl⟩
      have hle : f y ≤ m :=
        Finset.le_max' imgs _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hy))
      have hne_yx : y ≠ x := by
        rintro rfl
        exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hxT).1
      exact lt_of_le_of_ne hle (fun heq ↦ hne_yx (hf (heq.trans hfx.symm)))
    have hge : 2 ^ m ≤ ∑ i ∈ T', 2 ^ f i := by
      rw [← hfx]
      exact Finset.single_le_sum (f := fun i ↦ 2 ^ f i) (fun (_ : ι) _ ↦ Nat.zero_le _) hxT
    omega

/-- `matchingCode` is injective on `Finset (Fin n × Fin n)`. -/
theorem matchingCode_injective (n : ℕ) :
    Function.Injective (matchingCode (n := n)) := by
  intro S T hST
  rw [matchingCode_def, matchingCode_def] at hST
  exact finset_sum_two_pow_injective (edge_bit_injective n) hST

end BipartiteEdges

/-! ### 2. Planar Matchings and Length-Constrained Planar Matchings -/

section PlanarMatchings

/-- Two edges `e₁ = (i₁, j₁)` and `e₂ = (i₂, j₂)` in `K_{n,n}` are *planar-compatible*
if `i₁ < i₂ ∧ j₁ < j₂` or `i₂ < i₁ ∧ j₂ < j₁`. -/
def PlanarCompatible {n : ℕ} (e₁ e₂ : Fin n × Fin n) : Prop :=
  (e₁.1 < e₂.1 ∧ e₁.2 < e₂.2) ∨ (e₂.1 < e₁.1 ∧ e₂.2 < e₁.2)

/-- Definitional expansion of `PlanarCompatible`. -/
theorem planarCompatible_def {n : ℕ} (e₁ e₂ : Fin n × Fin n) :
    PlanarCompatible e₁ e₂ = ((e₁.1 < e₂.1 ∧ e₁.2 < e₂.2) ∨ (e₂.1 < e₁.1 ∧ e₂.2 < e₁.2)) := by
  rfl

/-- Unfolding lemma for `PlanarCompatible`. -/
@[simp, grind =]
theorem planarCompatible_iff {n : ℕ} (e₁ e₂ : Fin n × Fin n) :
    PlanarCompatible e₁ e₂ ↔ (e₁.1 < e₂.1 ∧ e₁.2 < e₂.2) ∨ (e₂.1 < e₁.1 ∧ e₂.2 < e₁.2) := by
  rw [planarCompatible_def]

/-- Symmetry of `PlanarCompatible`. -/
theorem planarCompatible_comm {n : ℕ} (e₁ e₂ : Fin n × Fin n) :
    PlanarCompatible e₁ e₂ ↔ PlanarCompatible e₂ e₁ := by
  simp only [planarCompatible_iff, or_comm]

/-- Decidability of `PlanarCompatible`. -/
instance instDecidableRelPlanarCompatible {n : ℕ} :
    DecidableRel (PlanarCompatible (n := n)) :=
  fun e₁ e₂ ↦ decidable_of_iff' _ (planarCompatible_iff e₁ e₂)

/-- A subset `M : Finset (Fin n × Fin n)` is a *planar matching* if every two distinct edges in
`M` are planar-compatible (`i₁ < i₂ < ... < i_t` and `j₁ < j₂ < ... < j_t`). -/
def IsPlanarMatching {n : ℕ} (M : Finset (Fin n × Fin n)) : Prop :=
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → PlanarCompatible e₁ e₂

/-- Definitional expansion of `IsPlanarMatching`. -/
theorem isPlanarMatching_def {n : ℕ} (M : Finset (Fin n × Fin n)) :
    IsPlanarMatching M = ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → PlanarCompatible e₁ e₂ := by
  rfl

/-- Unfolding lemma for `IsPlanarMatching`. -/
@[simp, grind =]
theorem isPlanarMatching_iff {n : ℕ} (M : Finset (Fin n × Fin n)) :
    IsPlanarMatching M ↔ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → PlanarCompatible e₁ e₂ := by
  rw [isPlanarMatching_def]

/-- Decidability of `IsPlanarMatching`. -/
instance instDecidablePredIsPlanarMatching {n : ℕ} :
    DecidablePred (IsPlanarMatching (n := n)) :=
  fun M ↦ decidable_of_iff' _ (isPlanarMatching_iff M)

/-- The empty edge set is a planar matching. -/
theorem isPlanarMatching_empty (n : ℕ) : IsPlanarMatching (∅ : Finset (Fin n × Fin n)) := by
  simp

/-- Every singleton edge set is a planar matching. -/
theorem isPlanarMatching_singleton {n : ℕ} (e : Fin n × Fin n) :
    IsPlanarMatching ({e} : Finset (Fin n × Fin n)) := by
  simp

/-- Any subset of a planar matching is a planar matching. -/
theorem IsPlanarMatching.subset {n : ℕ} {M N : Finset (Fin n × Fin n)}
    (hN : IsPlanarMatching N) (hMN : M ⊆ N) : IsPlanarMatching M :=
  fun e₁ h₁ e₂ h₂ hne ↦ hN e₁ (hMN h₁) e₂ (hMN h₂) hne

/-- The subgraph of `completeBipartiteGraph (Fin n) (Fin n)` spanned by an edge set
`M : Finset (Fin n × Fin n)`. -/
def toBipartiteSubgraph {n : ℕ} (M : Finset (Fin n × Fin n)) :
    (completeBipartiteGraph (Fin n) (Fin n)).Subgraph where
  verts := {v | ∃ e ∈ M, v = Sum.inl e.1 ∨ v = Sum.inr e.2}
  Adj u v :=
    (∃ e ∈ M, u = Sum.inl e.1 ∧ v = Sum.inr e.2) ∨
      (∃ e ∈ M, u = Sum.inr e.2 ∧ v = Sum.inl e.1)
  adj_sub := by
    rintro u v (⟨e, _, rfl, rfl⟩ | ⟨e, _, rfl, rfl⟩) <;> simp [completeBipartiteGraph]
  edge_vert := by
    rintro u v (⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩)
    · exact ⟨e, he, Or.inl rfl⟩
    · exact ⟨e, he, Or.inr rfl⟩
  symm := ⟨by
    rintro u v (⟨e, he, hu, hv⟩ | ⟨e, he, hu, hv⟩)
    · exact Or.inr ⟨e, he, hv, hu⟩
    · exact Or.inl ⟨e, he, hv, hu⟩⟩

/-- Every planar matching `M` yields a valid `SimpleGraph.Subgraph.IsMatching` in
`completeBipartiteGraph (Fin n) (Fin n)`. -/
theorem IsPlanarMatching.subgraph_isMatching {n : ℕ} {M : Finset (Fin n × Fin n)}
    (hM : IsPlanarMatching M) : (toBipartiteSubgraph M).IsMatching := by
  intro v hv
  rcases hv with ⟨e, he, rfl | rfl⟩
  · refine ⟨Sum.inr e.2, Or.inl ⟨e, he, rfl, rfl⟩, ?_⟩
    rintro w (⟨e', he', h1, rfl⟩ | ⟨e', _, h1, _⟩)
    · have hi : e.1 = e'.1 := Sum.inl.inj h1
      have heq : e = e' := by
        by_contra hne
        rcases (isPlanarMatching_iff M).mp hM e he e' he' hne with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> omega
      subst heq; rfl
    · cases h1
  · refine ⟨Sum.inl e.1, Or.inr ⟨e, he, rfl, rfl⟩, ?_⟩
    rintro w (⟨e', _, h1, _⟩ | ⟨e', he', h1, rfl⟩)
    · cases h1
    · have hj : e.2 = e'.2 := Sum.inr.inj h1
      have heq : e = e' := by
        by_contra hne
        rcases (isPlanarMatching_iff M).mp hM e he e' he' hne with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> omega
      subst heq; rfl

/-- Order-preserving parameterization characterization of `IsPlanarMatching`:
`M` is a planar matching of size `t` iff `M` is the image of `(u k, v k)` for strictly
increasing order embeddings `u, v : Fin t ↪o Fin n`. -/
theorem isPlanarMatching_iff_exists_orderEmbedding {n : ℕ} (M : Finset (Fin n × Fin n)) :
    IsPlanarMatching M ↔
      ∃ (t : ℕ) (u v : Fin t ↪o Fin n),
        M.card = t ∧ M = Finset.univ.image (fun k ↦ (u k, v k)) := by
  constructor
  · intro hM
    let r : (Fin n × Fin n) → (Fin n × Fin n) → Prop :=
      fun a b ↦ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)
    have : IsTrans (Fin n × Fin n) r := ⟨by
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ (h1 | ⟨h1a, h1b⟩) (h2 | ⟨h2a, h2b⟩)
      · exact Or.inl (lt_trans h1 h2)
      · dsimp only at h2a; exact Or.inl (h2a ▸ h1)
      · dsimp only at h1a; exact Or.inl (h1a.symm ▸ h2)
      · dsimp only at h1a h2a; exact Or.inr ⟨h1a.trans h2a, le_trans h1b h2b⟩⟩
    have : Std.Antisymm r := ⟨by
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ (h1 | ⟨h1a, h1b⟩) (h2 | ⟨h2a, h2b⟩)
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)
      · dsimp only at h2a; exact absurd (h2a ▸ h1) (lt_irrefl _)
      · dsimp only at h1a; exact absurd (h1a ▸ h2) (lt_irrefl _)
      · exact Prod.ext h1a (le_antisymm h1b h2b)⟩
    have : Std.Total r := ⟨by
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      rcases lt_trichotomy a₁ b₁ with h | rfl | h
      · exact Or.inl (Or.inl h)
      · rcases le_total a₂ b₂ with h2 | h2
        · exact Or.inl (Or.inr ⟨rfl, h2⟩)
        · exact Or.inr (Or.inr ⟨rfl, h2⟩)
      · exact Or.inr (Or.inl h)⟩
    let L := M.sort r
    have hsort : L.Pairwise (fun a b : Fin n × Fin n ↦ a.1 < b.1 ∧ a.2 < b.2) := by
      have hp : L.Pairwise r := M.pairwise_sort r
      have hnd : L.Nodup := M.sort_nodup r
      rw [List.pairwise_iff_getElem] at hp ⊢
      intro i j hi hj hij
      have h1 := hp i j hi hj hij
      have hne : L[i] ≠ L[j] := hnd.getElem_inj_iff.not.mpr hij.ne
      have hiM : L[i] ∈ M := (M.mem_sort r).mp (List.getElem_mem _)
      have hjM : L[j] ∈ M := (M.mem_sort r).mp (List.getElem_mem _)
      rcases (isPlanarMatching_iff M).mp hM L[i] hiM L[j] hjM hne with
          ⟨hlt1, hlt2⟩ | ⟨hlt1, hlt2⟩
      · exact ⟨hlt1, hlt2⟩
      · rcases h1 with h1 | ⟨h1, _⟩ <;> omega
    let t := L.length
    have ht : M.card = t := (M.length_sort r).symm
    have hmono₁ : StrictMono (fun k : Fin t ↦ (L[k.1]).1) := by
      intro a b hab
      exact ((List.pairwise_iff_getElem.mp hsort) a.1 b.1 a.isLt b.isLt hab).1
    have hmono₂ : StrictMono (fun k : Fin t ↦ (L[k.1]).2) := by
      intro a b hab
      exact ((List.pairwise_iff_getElem.mp hsort) a.1 b.1 a.isLt b.isLt hab).2
    refine ⟨t, OrderEmbedding.ofStrictMono _ hmono₁, OrderEmbedding.ofStrictMono _ hmono₂, ht, ?_⟩
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro he
      obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp ((M.mem_sort r).mpr he)
      refine ⟨⟨k, hk⟩, ?_⟩
      simpa [OrderEmbedding.ofStrictMono] using hke
    · rintro ⟨k, rfl⟩
      exact (M.mem_sort r).mp (List.getElem_mem _)
  · rintro ⟨t, u, v, _, rfl⟩
    intro e₁ he₁ e₂ he₂ hne
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at he₁ he₂
    rcases he₁ with ⟨k₁, rfl⟩
    rcases he₂ with ⟨k₂, rfl⟩
    have hkne : k₁ ≠ k₂ := fun h ↦ hne (congrArg (fun k ↦ (u k, v k)) h)
    rcases lt_or_gt_of_ne hkne with hlt | hlt
    · exact Or.inl ⟨u.strictMono hlt, v.strictMono hlt⟩
    · exact Or.inr ⟨u.strictMono hlt, v.strictMono hlt⟩

/-- An edge set `M` in `K_{n,n}` is an `L`-constrained planar matching if `M` is a planar
matching and every edge `e ∈ M` has `edgeLength e ≤ L`. -/
def IsLengthConstrainedPlanarMatching {n : ℕ} (L : ℝ) (M : Finset (Fin n × Fin n)) : Prop :=
  IsPlanarMatching M ∧ ∀ e ∈ M, (edgeLength e : ℝ) ≤ L

/-- Definitional expansion of `IsLengthConstrainedPlanarMatching`. -/
theorem isLengthConstrainedPlanarMatching_def {n : ℕ} (L : ℝ) (M : Finset (Fin n × Fin n)) :
    IsLengthConstrainedPlanarMatching L M =
      (IsPlanarMatching M ∧ ∀ e ∈ M, (edgeLength e : ℝ) ≤ L) := by rfl

/-- Unfolding lemma for `IsLengthConstrainedPlanarMatching`. -/
@[simp, grind =]
theorem isLengthConstrainedPlanarMatching_iff {n : ℕ} (L : ℝ) (M : Finset (Fin n × Fin n)) :
    IsLengthConstrainedPlanarMatching L M ↔
      IsPlanarMatching M ∧ ∀ e ∈ M, (edgeLength e : ℝ) ≤ L := by
  rw [isLengthConstrainedPlanarMatching_def]

/-- Subset closure of `IsLengthConstrainedPlanarMatching`. -/
theorem IsLengthConstrainedPlanarMatching.subset {n : ℕ} {L : ℝ} {M N : Finset (Fin n × Fin n)}
    (hN : IsLengthConstrainedPlanarMatching L N) (hMN : M ⊆ N) :
    IsLengthConstrainedPlanarMatching L M := by
  rw [isLengthConstrainedPlanarMatching_iff] at hN ⊢
  exact ⟨hN.1.subset hMN, fun e he ↦ hN.2 e (hMN he)⟩

/-- Concrete `2`-constrained planar matching of size `5` in `K_{9,9}`:
`M₀ = {(u₂, v₁), (u₃, v₄), (u₅, v₅), (u₆, v₇), (u₇, v₉)}` in 0-indexed coordinates
`(1, 0), (2, 3), (4, 4), (5, 6), (6, 8)`. -/
def figureOneMatching : Finset (Fin 9 × Fin 9) :=
  {(1, 0), (2, 3), (4, 4), (5, 6), (6, 8)}

/-- Verification that `figureOneMatching` is a `2`-constrained planar matching of size `5`. -/
theorem figureOneMatching_isLengthConstrainedPlanarMatching :
    IsLengthConstrainedPlanarMatching 2 figureOneMatching ∧ figureOneMatching.card = 5 := by
  unfold figureOneMatching
  rw [isLengthConstrainedPlanarMatching_iff]
  refine ⟨⟨?_, ?_⟩, by decide⟩
  · intro e₁ he₁ e₂ he₂ hne
    fin_cases he₁ <;> fin_cases he₂ <;> simp_all [PlanarCompatible]
  · intro e he
    rw [edgeLength_cast_le_iff]
    fin_cases he <;> norm_num

end PlanarMatchings

/-! ### 3. Constrained Edge Sets, Maximum Size `U_n(L)`, and Minimum Weight `M_n(τ)` -/

section OptimizationQuantities

/-- The set `T_L` of edges in `K_{n,n}` of length at most `L`. -/
noncomputable def constrainedEdges (n : ℕ) (L : ℝ) : Finset (Fin n × Fin n) :=
  @Finset.filter (Fin n × Fin n) (fun e ↦ (edgeLength e : ℝ) ≤ L)
    (Classical.decPred _) Finset.univ

/-- Membership criterion for `constrainedEdges n L`. -/
@[simp]
theorem mem_constrainedEdges {n : ℕ} {L : ℝ} {e : Fin n × Fin n} :
    e ∈ constrainedEdges n L ↔ (edgeLength e : ℝ) ≤ L := by
  classical
  simp [constrainedEdges]

/-- The cardinality `ζ_L = |T_L|` of edges in `K_{n,n}` of length at most `L`. -/
noncomputable def constrainedEdgeCount (n : ℕ) (L : ℝ) : ℕ :=
  (constrainedEdges n L).card

/-- Definitional expansion of `constrainedEdgeCount`. -/
theorem constrainedEdgeCount_def (n : ℕ) (L : ℝ) :
    constrainedEdgeCount n L = (constrainedEdges n L).card := by rfl

/-- When `0 ≤ L`, `constrainedEdgeCount n L ≥ n`. -/
theorem le_constrainedEdgeCount {n : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    n ≤ constrainedEdgeCount n L := by
  have hdiag : (Finset.univ.image (fun i : Fin n ↦ (i, i))) ⊆ constrainedEdges n L := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    rw [mem_constrainedEdges, edgeLength_def]
    simpa using hL
  have hcard : (Finset.univ.image (fun i : Fin n ↦ (i, i))).card = n := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.ext_iff.mp h).1), Finset.card_fin]
  rw [constrainedEdgeCount_def]
  calc n = (Finset.univ.image (fun i : Fin n ↦ (i, i))).card := hcard.symm
    _ ≤ (constrainedEdges n L).card := Finset.card_le_card hdiag

/-- Positivity of `constrainedEdgeCount n L` for `1 ≤ n` and `0 ≤ L`. -/
theorem constrainedEdgeCount_pos {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 ≤ L) :
    0 < constrainedEdgeCount n L :=
  lt_of_lt_of_le hn (le_constrainedEdgeCount hL)

/-- Averaged edge probability `p_av(L) = (1 / ζ_L) ∑_{f ∈ T_L} p(f)` over edges of length at
most `L` in `K_{n,n}`. -/
noncomputable def avgEdgeProb (n : ℕ) (L : ℝ) (p : Fin n × Fin n → ℝ) : ℝ :=
  (∑ e ∈ constrainedEdges n L, p e) / (constrainedEdgeCount n L : ℝ)

/-- Definitional expansion of `avgEdgeProb`. -/
theorem avgEdgeProb_def (n : ℕ) (L : ℝ) (p : Fin n × Fin n → ℝ) :
    avgEdgeProb n L p = (∑ e ∈ constrainedEdges n L, p e) / (constrainedEdgeCount n L : ℝ) := by
  rfl

/-- For `1 ≤ n`, `0 ≤ L`, and edge probabilities `p e ∈ [0, 1]`, `avgEdgeProb n L p ∈ [0, 1]`. -/
theorem avgEdgeProb_nonneg_le_one {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 ≤ L)
    {p : Fin n × Fin n → ℝ} (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) :
    0 ≤ avgEdgeProb n L p ∧ avgEdgeProb n L p ≤ 1 := by
  rw [avgEdgeProb_def]
  have hpos : (0 : ℝ) < constrainedEdgeCount n L :=
    Nat.cast_pos.mpr (constrainedEdgeCount_pos hn hL)
  refine ⟨div_nonneg (Finset.sum_nonneg fun e _ ↦ hp0 e) hpos.le,
    (div_le_one hpos).mpr ?_⟩
  calc ∑ e ∈ constrainedEdges n L, p e
      ≤ ∑ _e ∈ constrainedEdges n L, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ hp1 e
    _ = (constrainedEdgeCount n L : ℝ) := by simp [constrainedEdgeCount_def]

/-- The finite nonempty set of planar matchings contained in `S : Finset (Fin n × Fin n)`. -/
def planarMatchingsIn {n : ℕ} (S : Finset (Fin n × Fin n)) : Finset (Finset (Fin n × Fin n)) :=
  S.powerset.filter IsPlanarMatching

/-- Membership in `planarMatchingsIn S`. -/
@[simp]
theorem mem_planarMatchingsIn {n : ℕ} {S M : Finset (Fin n × Fin n)} :
    M ∈ planarMatchingsIn S ↔ M ⊆ S ∧ IsPlanarMatching M := by
  simp [planarMatchingsIn]

/-- `∅` always belongs to `planarMatchingsIn S`. -/
theorem planarMatchingsIn_nonempty {n : ℕ} (S : Finset (Fin n × Fin n)) :
    (planarMatchingsIn S).Nonempty :=
  ⟨∅, by simp⟩

/-- Maximum size of a planar matching contained in `S : Finset (Fin n × Fin n)`. -/
def maxPlanarMatchingSize {n : ℕ} (S : Finset (Fin n × Fin n)) : ℕ :=
  (planarMatchingsIn S).sup Finset.card

/-- Definitional expansion of `maxPlanarMatchingSize`. -/
theorem maxPlanarMatchingSize_def {n : ℕ} (S : Finset (Fin n × Fin n)) :
    maxPlanarMatchingSize S = (planarMatchingsIn S).sup Finset.card := by rfl

/-- Any planar matching `M ⊆ S` has `M.card ≤ maxPlanarMatchingSize S`. -/
theorem card_le_maxPlanarMatchingSize {n : ℕ} {S M : Finset (Fin n × Fin n)}
    (hsub : M ⊆ S) (hM : IsPlanarMatching M) : M.card ≤ maxPlanarMatchingSize S := by
  rw [maxPlanarMatchingSize_def]
  exact Finset.le_sup (mem_planarMatchingsIn.mpr ⟨hsub, hM⟩)

/-- Every `S` admits a planar matching `M ⊆ S` attaining `maxPlanarMatchingSize S`. -/
theorem exists_isPlanarMatching_card_eq_maxPlanarMatchingSize {n : ℕ}
    (S : Finset (Fin n × Fin n)) :
    ∃ M ⊆ S, IsPlanarMatching M ∧ M.card = maxPlanarMatchingSize S := by
  obtain ⟨M, hM, hmax⟩ := (planarMatchingsIn S).exists_mem_eq_sup
    (planarMatchingsIn_nonempty S) Finset.card
  rw [mem_planarMatchingsIn] at hM
  rw [maxPlanarMatchingSize_def]
  exact ⟨M, hM.1, hM.2, hmax.symm⟩

/-- Monotonicity of `maxPlanarMatchingSize` in the edge set `S`. -/
theorem maxPlanarMatchingSize_mono {n : ℕ} {S T : Finset (Fin n × Fin n)} (hST : S ⊆ T) :
    maxPlanarMatchingSize S ≤ maxPlanarMatchingSize T := by
  obtain ⟨M, hMS, hM, hcard⟩ := exists_isPlanarMatching_card_eq_maxPlanarMatchingSize S
  rw [← hcard]
  exact card_le_maxPlanarMatchingSize (hMS.trans hST) hM

/-- A planar matching `M` in `K_{n,n}` has at most `n` edges. -/
theorem IsPlanarMatching.card_le {n : ℕ} {M : Finset (Fin n × Fin n)} (hM : IsPlanarMatching M) :
    M.card ≤ n := by
  have hinj : Set.InjOn (Prod.fst : Fin n × Fin n → Fin n) (M : Set (Fin n × Fin n)) := by
    intro e₁ he₁ e₂ he₂ heq
    by_contra hne
    rcases (isPlanarMatching_iff M).mp hM e₁ he₁ e₂ he₂ hne with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;>
      exact lt_irrefl _ (heq ▸ hlt)
  calc M.card = (M.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := Finset.card_fin n

/-- `maxPlanarMatchingSize S ≤ S.card` and `maxPlanarMatchingSize S ≤ n`. -/
theorem maxPlanarMatchingSize_le {n : ℕ} (S : Finset (Fin n × Fin n)) :
    maxPlanarMatchingSize S ≤ S.card ∧ maxPlanarMatchingSize S ≤ n := by
  obtain ⟨M, hMS, hM, hcard⟩ := exists_isPlanarMatching_card_eq_maxPlanarMatchingSize S
  exact ⟨hcard ▸ Finset.card_le_card hMS, hcard ▸ hM.card_le⟩

/-- Deterministic canonical maximizer `optPlanarMatchingIn S` achieving `maxPlanarMatchingSize S`
(chosen as the matching with minimum `matchingCode` among maximizers). -/
noncomputable def optPlanarMatchingIn {n : ℕ} (S : Finset (Fin n × Fin n)) :
    Finset (Fin n × Fin n) :=
  let cands := (planarMatchingsIn S).filter (fun M ↦ M.card = maxPlanarMatchingSize S)
  let hne : cands.Nonempty := by
    obtain ⟨M, hMS, hM, hcard⟩ := exists_isPlanarMatching_card_eq_maxPlanarMatchingSize S
    exact ⟨M, Finset.mem_filter.mpr ⟨mem_planarMatchingsIn.mpr ⟨hMS, hM⟩, hcard⟩⟩
  let himg : (cands.image matchingCode).Nonempty := hne.image _
  let minCode := (cands.image matchingCode).min' himg
  let hc : ∃ M ∈ cands, matchingCode M = minCode :=
    Finset.mem_image.mp (Finset.min'_mem _ himg)
  Classical.choose hc

/-- Specification of `optPlanarMatchingIn S`: it is a planar matching inside `S` of size
`maxPlanarMatchingSize S` minimizing `matchingCode`. -/
theorem optPlanarMatchingIn_spec {n : ℕ} (S : Finset (Fin n × Fin n)) :
    optPlanarMatchingIn S ⊆ S ∧ IsPlanarMatching (optPlanarMatchingIn S) ∧
      (optPlanarMatchingIn S).card = maxPlanarMatchingSize S ∧
      ∀ M ⊆ S, IsPlanarMatching M → M.card = maxPlanarMatchingSize S →
        matchingCode (optPlanarMatchingIn S) ≤ matchingCode M := by
  unfold optPlanarMatchingIn
  set cands := (planarMatchingsIn S).filter (fun M ↦ M.card = maxPlanarMatchingSize S)
  have hne : cands.Nonempty := by
    obtain ⟨M, hMS, hM, hcard⟩ := exists_isPlanarMatching_card_eq_maxPlanarMatchingSize S
    exact ⟨M, Finset.mem_filter.mpr ⟨mem_planarMatchingsIn.mpr ⟨hMS, hM⟩, hcard⟩⟩
  have hspec := Classical.choose_spec
    (Finset.mem_image.mp (Finset.min'_mem (cands.image matchingCode) (hne.image _)))
  obtain ⟨hmem, hcode⟩ := hspec
  obtain ⟨hpin, hcard⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hsub, hPM⟩ := mem_planarMatchingsIn.mp hpin
  refine ⟨hsub, hPM, hcard, fun M hMS hM hMc ↦ ?_⟩
  rw [hcode]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _
    (Finset.mem_filter.mpr ⟨mem_planarMatchingsIn.mpr ⟨hMS, hM⟩, hMc⟩))

/-- The maximum size `U_n(L)` of an `L`-constrained planar matching in the edge-state
configuration `y : Fin n × Fin n → Bool`. -/
noncomputable def maxConstrainedPlanarMatchingSize (n : ℕ) (L : ℝ)
    (y : Fin n × Fin n → Bool) : ℕ :=
  maxPlanarMatchingSize ((constrainedEdges n L).filter (fun e ↦ y e = true))

/-- Definitional expansion of `maxConstrainedPlanarMatchingSize`. -/
theorem maxConstrainedPlanarMatchingSize_def (n : ℕ) (L : ℝ) (y : Fin n × Fin n → Bool) :
    maxConstrainedPlanarMatchingSize n L y =
      maxPlanarMatchingSize ((constrainedEdges n L).filter (fun e ↦ y e = true)) := by rfl

/-- Equivalent characterization of `maxConstrainedPlanarMatchingSize` as the supremum over all
`L`-constrained planar matchings contained in `{e | y e = true}`. -/
theorem maxConstrainedPlanarMatchingSize_eq_sup (n : ℕ) (L : ℝ) (y : Fin n × Fin n → Bool) :
    maxConstrainedPlanarMatchingSize n L y =
      (@Finset.filter (Finset (Fin n × Fin n)) (fun M ↦
        IsLengthConstrainedPlanarMatching L M ∧ ∀ e ∈ M, y e = true)
        (Classical.decPred _) Finset.univ).sup Finset.card := by
  classical
  rw [maxConstrainedPlanarMatchingSize_def, maxPlanarMatchingSize_def]
  congr 1
  ext M
  simp only [mem_planarMatchingsIn, Finset.subset_iff, Finset.mem_filter,
    mem_constrainedEdges, Finset.mem_univ, true_and, isLengthConstrainedPlanarMatching_iff]
  constructor
  · rintro ⟨hsub, hPM⟩
    exact ⟨⟨hPM, fun e he ↦ (hsub he).1⟩, fun e he ↦ (hsub he).2⟩
  · rintro ⟨⟨hPM, hlen⟩, hy⟩
    exact ⟨fun e he ↦ ⟨hlen e he, hy e he⟩, hPM⟩

/-- Canonical `L`-constrained planar matching `W` realizing `U_n(L)`. -/
noncomputable def optConstrainedPlanarMatching (n : ℕ) (L : ℝ) (y : Fin n × Fin n → Bool) :
    Finset (Fin n × Fin n) :=
  optPlanarMatchingIn ((constrainedEdges n L).filter (fun e ↦ y e = true))

/-- Specification of `optConstrainedPlanarMatching`. -/
theorem optConstrainedPlanarMatching_spec (n : ℕ) (L : ℝ) (y : Fin n × Fin n → Bool) :
    IsLengthConstrainedPlanarMatching L (optConstrainedPlanarMatching n L y) ∧
      (∀ e ∈ optConstrainedPlanarMatching n L y, y e = true) ∧
      (optConstrainedPlanarMatching n L y).card = maxConstrainedPlanarMatchingSize n L y := by
  obtain ⟨hsub, hPM, hcard, _⟩ :=
    optPlanarMatchingIn_spec ((constrainedEdges n L).filter (fun e ↦ y e = true))
  rw [optConstrainedPlanarMatching, maxConstrainedPlanarMatchingSize_def]
  refine ⟨(isLengthConstrainedPlanarMatching_iff _ _).mpr ⟨hPM, fun e he ↦ ?_⟩,
    fun e he ↦ ?_, hcard⟩
  · exact mem_constrainedEdges.mp (Finset.mem_filter.mp (hsub he)).1
  · exact (Finset.mem_filter.mp (hsub he)).2

/-- The diagonal planar matching `{(i, i) | i : Fin n}` of size `n`. -/
def diagPlanarMatching (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.image (fun i : Fin n ↦ (i, i))

/-- `diagPlanarMatching n` is a planar matching of cardinality `n`. -/
theorem diagPlanarMatching_spec (n : ℕ) :
    IsPlanarMatching (diagPlanarMatching n) ∧ (diagPlanarMatching n).card = n := by
  refine ⟨?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_image.mp he₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨i₂, _, rfl⟩
    have hi : i₁ ≠ i₂ := fun h ↦ hne (Prod.ext h h)
    rcases lt_or_gt_of_ne hi with h | h
    · exact Or.inl ⟨h, h⟩
    · exact Or.inr ⟨h, h⟩
  · rw [diagPlanarMatching, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.ext_iff.mp h).1),
      Finset.card_fin]

/-- The finite set of all planar matchings of `K_{n,n}` containing at least `τ` edges. -/
noncomputable def planarMatchingsOfSizeAtLeast (n : ℕ) (τ : ℝ) :
    Finset (Finset (Fin n × Fin n)) :=
  @Finset.filter (Finset (Fin n × Fin n)) (fun M ↦ IsPlanarMatching M ∧ τ ≤ (M.card : ℝ))
    (Classical.decPred _) Finset.univ

/-- Membership in `planarMatchingsOfSizeAtLeast n τ`. -/
@[simp]
theorem mem_planarMatchingsOfSizeAtLeast {n : ℕ} {τ : ℝ} {M : Finset (Fin n × Fin n)} :
    M ∈ planarMatchingsOfSizeAtLeast n τ ↔ IsPlanarMatching M ∧ τ ≤ (M.card : ℝ) := by
  classical
  simp [planarMatchingsOfSizeAtLeast]

/-- Whenever `τ ≤ n`, `planarMatchingsOfSizeAtLeast n τ` is nonempty (witnessed by
`diagPlanarMatching n`). -/
theorem planarMatchingsOfSizeAtLeast_nonempty {n : ℕ} {τ : ℝ} (hτ : τ ≤ (n : ℝ)) :
    (planarMatchingsOfSizeAtLeast n τ).Nonempty :=
  ⟨diagPlanarMatching n, mem_planarMatchingsOfSizeAtLeast.mpr
    ⟨(diagPlanarMatching_spec n).1, (diagPlanarMatching_spec n).2.symm ▸ hτ⟩⟩

/-- Total weight `W(P) = ∑_{f ∈ P} w(f)` of a matching `P`. -/
def matchingWeight {n : ℕ} (w : Fin n × Fin n → ℝ) (M : Finset (Fin n × Fin n)) : ℝ :=
  ∑ e ∈ M, w e

/-- Definitional expansion of `matchingWeight`. -/
theorem matchingWeight_def {n : ℕ} (w : Fin n × Fin n → ℝ) (M : Finset (Fin n × Fin n)) :
    matchingWeight w M = ∑ e ∈ M, w e := by rfl

/-- Minimum weight `M_n(τ)` of a planar matching in `K_{n,n}` containing at least `τ` edges
(returning `0` when `τ > n`, where no planar matching of size `≥ τ` exists). -/
noncomputable def minWeightPlanarMatching (n : ℕ) (τ : ℝ) (w : Fin n × Fin n → ℝ) : ℝ :=
  if h : (planarMatchingsOfSizeAtLeast n τ).Nonempty then
    ((planarMatchingsOfSizeAtLeast n τ).image (matchingWeight w)).min' (h.image _)
  else 0

/-- Definitional expansion of `minWeightPlanarMatching`. -/
theorem minWeightPlanarMatching_def (n : ℕ) (τ : ℝ) (w : Fin n × Fin n → ℝ) :
    minWeightPlanarMatching n τ w =
      if h : (planarMatchingsOfSizeAtLeast n τ).Nonempty then
        ((planarMatchingsOfSizeAtLeast n τ).image (matchingWeight w)).min' (h.image _)
      else 0 := by rfl

/-- When `τ ≤ n`, `minWeightPlanarMatching n τ w ≤ matchingWeight w M` for any planar matching
`M` with `M.card ≥ τ`. -/
theorem minWeightPlanarMatching_le {n : ℕ} {τ : ℝ} (w : Fin n × Fin n → ℝ)
    {M : Finset (Fin n × Fin n)} (hM : IsPlanarMatching M) (hcard : τ ≤ (M.card : ℝ)) :
    minWeightPlanarMatching n τ w ≤ matchingWeight w M := by
  have hne : (planarMatchingsOfSizeAtLeast n τ).Nonempty :=
    ⟨M, mem_planarMatchingsOfSizeAtLeast.mpr ⟨hM, hcard⟩⟩
  rw [minWeightPlanarMatching_def]
  split_ifs
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _
    (mem_planarMatchingsOfSizeAtLeast.mpr ⟨hM, hcard⟩))

/-- Deterministic canonical minimum-weight planar matching `M` of size at least `τ`
(breaking ties by smallest `matchingCode`). -/
noncomputable def optPlanarMatching (n : ℕ) (τ : ℝ) (w : Fin n × Fin n → ℝ) :
    Finset (Fin n × Fin n) :=
  if h : (planarMatchingsOfSizeAtLeast n τ).Nonempty then
    let cands := (planarMatchingsOfSizeAtLeast n τ).filter
      (fun M ↦ matchingWeight w M = minWeightPlanarMatching n τ w)
    let hne : cands.Nonempty := by
      obtain ⟨M, hM, hwt⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image (matchingWeight w)))
      refine ⟨M, Finset.mem_filter.mpr ⟨hM, ?_⟩⟩
      rw [minWeightPlanarMatching_def]
      split_ifs
      exact hwt
    let himg : (cands.image matchingCode).Nonempty := hne.image _
    let minCode := (cands.image matchingCode).min' himg
    let hc : ∃ M ∈ cands, matchingCode M = minCode :=
      Finset.mem_image.mp (Finset.min'_mem _ himg)
    Classical.choose hc
  else ∅

/-- Specification of `optPlanarMatching` for `τ ≤ n`. -/
theorem optPlanarMatching_spec {n : ℕ} {τ : ℝ} (hτ : τ ≤ (n : ℝ))
    (w : Fin n × Fin n → ℝ) :
    IsPlanarMatching (optPlanarMatching n τ w) ∧
      τ ≤ ((optPlanarMatching n τ w).card : ℝ) ∧
      matchingWeight w (optPlanarMatching n τ w) = minWeightPlanarMatching n τ w ∧
      ∀ M, IsPlanarMatching M → τ ≤ (M.card : ℝ) →
        matchingWeight w M = minWeightPlanarMatching n τ w →
          matchingCode (optPlanarMatching n τ w) ≤ matchingCode M := by
  have hne_all := planarMatchingsOfSizeAtLeast_nonempty hτ
  unfold optPlanarMatching
  split_ifs
  set cands := (planarMatchingsOfSizeAtLeast n τ).filter
    (fun M ↦ matchingWeight w M = minWeightPlanarMatching n τ w)
  have hne_cands : cands.Nonempty := by
    obtain ⟨M, hM, hwt⟩ :=
      Finset.mem_image.mp (Finset.min'_mem _ (hne_all.image (matchingWeight w)))
    refine ⟨M, Finset.mem_filter.mpr ⟨hM, ?_⟩⟩
    rw [minWeightPlanarMatching_def]
    split_ifs
    exact hwt
  have hspec := Classical.choose_spec
    (Finset.mem_image.mp (Finset.min'_mem (cands.image matchingCode) (hne_cands.image _)))
  obtain ⟨hmem, hcode⟩ := hspec
  obtain ⟨hpin, hwt⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hPM, hcard⟩ := mem_planarMatchingsOfSizeAtLeast.mp hpin
  refine ⟨hPM, hcard, hwt, fun M hM hMc hMw ↦ ?_⟩
  rw [hcode]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _
    (Finset.mem_filter.mpr ⟨mem_planarMatchingsOfSizeAtLeast.mpr ⟨hM, hMc⟩, hMw⟩))

/-- Existence of a planar matching achieving `minWeightPlanarMatching n τ w` when `τ ≤ n`. -/
theorem exists_isPlanarMatching_weight_eq {n : ℕ} {τ : ℝ} (hτ : τ ≤ (n : ℝ))
    (w : Fin n × Fin n → ℝ) :
    ∃ M : Finset (Fin n × Fin n),
      IsPlanarMatching M ∧ τ ≤ (M.card : ℝ) ∧ matchingWeight w M = minWeightPlanarMatching n τ w :=
  ⟨optPlanarMatching n τ w, (optPlanarMatching_spec hτ w).1, (optPlanarMatching_spec hτ w).2.1,
    (optPlanarMatching_spec hτ w).2.2.1⟩

/-- Monotonicity of `minWeightPlanarMatching` in the weight vector `w`. -/
theorem minWeightPlanarMatching_mono_weight {n : ℕ} {τ : ℝ} (hτ : τ ≤ (n : ℝ))
    {w₁ w₂ : Fin n × Fin n → ℝ} (hw : ∀ e, w₁ e ≤ w₂ e) :
    minWeightPlanarMatching n τ w₁ ≤ minWeightPlanarMatching n τ w₂ := by
  have hspec := optPlanarMatching_spec hτ w₂
  calc minWeightPlanarMatching n τ w₁
      ≤ matchingWeight w₁ (optPlanarMatching n τ w₂) :=
        minWeightPlanarMatching_le w₁ hspec.1 hspec.2.1
    _ ≤ matchingWeight w₂ (optPlanarMatching n τ w₂) :=
        Finset.sum_le_sum fun e _ ↦ hw e
    _ = minWeightPlanarMatching n τ w₂ := hspec.2.2.1

/-- Monotonicity of `minWeightPlanarMatching` in the size constraint `τ`. -/
theorem minWeightPlanarMatching_mono_size {n : ℕ} {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ≤ n)
    (w : Fin n × Fin n → ℝ) :
    minWeightPlanarMatching n τ₁ w ≤ minWeightPlanarMatching n τ₂ w := by
  have hspec := optPlanarMatching_spec hτ₂ w
  exact (minWeightPlanarMatching_le w hspec.1 (hτ.trans hspec.2.1)).trans_eq hspec.2.2.1

/-- Nonnegativity of `minWeightPlanarMatching` when weights are nonnegative. -/
theorem minWeightPlanarMatching_nonneg {n : ℕ} {τ : ℝ} (w : Fin n × Fin n → ℝ)
    (hw : ∀ e, 0 ≤ w e) : 0 ≤ minWeightPlanarMatching n τ w := by
  by_cases hτ : τ ≤ n
  · have hspec := optPlanarMatching_spec hτ w
    rw [← hspec.2.2.1, matchingWeight_def]
    exact Finset.sum_nonneg fun e _ ↦ hw e
  · have hempty : ¬ (planarMatchingsOfSizeAtLeast n τ).Nonempty := by
      rintro ⟨M, hM⟩
      rw [mem_planarMatchingsOfSizeAtLeast] at hM
      exact hτ (hM.2.trans (Nat.cast_le.mpr hM.1.card_le))
    rw [minWeightPlanarMatching_def]
    split_ifs
    exact le_rfl

/-- The set of pivotal edges: edges belonging to every minimum-weight planar matching of
size at least `τ`. -/
noncomputable def pivotalEdges (n : ℕ) (τ : ℝ) (w : Fin n × Fin n → ℝ) :
    Finset (Fin n × Fin n) :=
  @Finset.filter (Fin n × Fin n)
    (fun e ↦ ∀ M ∈ planarMatchingsOfSizeAtLeast n τ,
      matchingWeight w M = minWeightPlanarMatching n τ w → e ∈ M)
    (Classical.decPred _) Finset.univ

/-- Membership criterion for `pivotalEdges`. -/
@[simp]
theorem mem_pivotalEdges {n : ℕ} {τ : ℝ} {w : Fin n × Fin n → ℝ} {e : Fin n × Fin n} :
    e ∈ pivotalEdges n τ w ↔
      ∀ M : Finset (Fin n × Fin n), IsPlanarMatching M → τ ≤ (M.card : ℝ) →
        matchingWeight w M = minWeightPlanarMatching n τ w → e ∈ M := by
  classical
  simp [pivotalEdges]

/-- The number `L_n` of pivotal edges in `K_{n,n}`. -/
noncomputable def numPivotalEdges (n : ℕ) (τ : ℝ) (w : Fin n × Fin n → ℝ) : ℕ :=
  (pivotalEdges n τ w).card

/-- Definitional expansion of `numPivotalEdges`. -/
theorem numPivotalEdges_def (n : ℕ) (τ : ℝ) (w : Fin n × Fin n → ℝ) :
    numPivotalEdges n τ w = (pivotalEdges n τ w).card := by rfl

/-- When `τ ≤ n`, every pivotal edge belongs to `optPlanarMatching n τ w`, hence
`numPivotalEdges n τ w ≤ (optPlanarMatching n τ w).card ≤ n`. -/
theorem pivotalEdges_subset_optPlanarMatching {n : ℕ} {τ : ℝ} (hτ : τ ≤ (n : ℝ))
    (w : Fin n × Fin n → ℝ) :
    pivotalEdges n τ w ⊆ optPlanarMatching n τ w := by
  intro e he
  have hspec := optPlanarMatching_spec hτ w
  exact (mem_pivotalEdges.mp he) _ hspec.1 hspec.2.1 hspec.2.2.1

/-- `numPivotalEdges n τ w ≤ n` whenever `τ ≤ n`. -/
theorem numPivotalEdges_le {n : ℕ} {τ : ℝ} (hτ : τ ≤ (n : ℝ)) (w : Fin n × Fin n → ℝ) :
    numPivotalEdges n τ w ≤ n := by
  have hspec := optPlanarMatching_spec hτ w
  rw [numPivotalEdges_def]
  exact (Finset.card_le_card (pivotalEdges_subset_optPlanarMatching hτ w)).trans hspec.1.card_le

end OptimizationQuantities

/-! ### 4. Quantile Scaling Parameters `s_n`, `t_n`, and `c_n` -/

section Quantiles

/-- Extended-nonnegative lower quantile `s_n := inf {x > 0 : F_up(x) ≥ (τ / (64n))^2}` in
`ℝ≥0∞`. -/
noncomputable def minWeightLowerQuantile (n : ℕ) (τ : ℝ) (F_up : ℝ → ℝ) : ℝ≥0∞ :=
  sInf {x : ℝ≥0∞ | 0 < x ∧ x ≠ ∞ ∧ (τ / (64 * (n : ℝ))) ^ 2 ≤ F_up x.toReal}

/-- Definitional expansion of `minWeightLowerQuantile`. -/
theorem minWeightLowerQuantile_def (n : ℕ) (τ : ℝ) (F_up : ℝ → ℝ) :
    minWeightLowerQuantile n τ F_up =
      sInf {x : ℝ≥0∞ | 0 < x ∧ x ≠ ∞ ∧ (τ / (64 * (n : ℝ))) ^ 2 ≤ F_up x.toReal} := by rfl

/-- Extended-nonnegative upper quantile `t_n := sup {x > 0 : F_low(x) ≤ (8τ / n)^2}` in
`ℝ≥0∞` (equal to `∞` when the set is unbounded above, e.g., when `τ ≥ n / 8`). -/
noncomputable def minWeightUpperQuantile (n : ℕ) (τ : ℝ) (F_low : ℝ → ℝ) : ℝ≥0∞ :=
  sSup {x : ℝ≥0∞ | 0 < x ∧ x ≠ ∞ ∧ F_low x.toReal ≤ (8 * τ / (n : ℝ)) ^ 2}

/-- Definitional expansion of `minWeightUpperQuantile`. -/
theorem minWeightUpperQuantile_def (n : ℕ) (τ : ℝ) (F_low : ℝ → ℝ) :
    minWeightUpperQuantile n τ F_low =
      sSup {x : ℝ≥0∞ | 0 < x ∧ x ≠ ∞ ∧ F_low x.toReal ≤ (8 * τ / (n : ℝ)) ^ 2} := by rfl

/-- Extended-nonnegative variance scale `c_n := min(n, D * τ * t_n / s_n)` in `ℝ≥0∞`. -/
noncomputable def minWeightVarianceScale (n : ℕ) (τ D : ℝ) (F_low F_up : ℝ → ℝ) : ℝ≥0∞ :=
  min (n : ℝ≥0∞)
    (ENNReal.ofReal D * ENNReal.ofReal τ * minWeightUpperQuantile n τ F_low /
      minWeightLowerQuantile n τ F_up)

/-- Definitional expansion of `minWeightVarianceScale`. -/
theorem minWeightVarianceScale_def (n : ℕ) (τ D : ℝ) (F_low F_up : ℝ → ℝ) :
    minWeightVarianceScale n τ D F_low F_up =
      min (n : ℝ≥0∞)
        (ENNReal.ofReal D * ENNReal.ofReal τ * minWeightUpperQuantile n τ F_low /
          minWeightLowerQuantile n τ F_up) := by rfl

/-- `minWeightVarianceScale` is always bounded above by `n`, hence finite. -/
theorem minWeightVarianceScale_le_nat (n : ℕ) (τ D : ℝ) (F_low F_up : ℝ → ℝ) :
    minWeightVarianceScale n τ D F_low F_up ≤ n := by
  rw [minWeightVarianceScale_def]
  exact min_le_left _ _

/-- `minWeightVarianceScale` is never `∞`. -/
theorem minWeightVarianceScale_ne_top (n : ℕ) (τ D : ℝ) (F_low F_up : ℝ → ℝ) :
    minWeightVarianceScale n τ D F_low F_up ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (minWeightVarianceScale_le_nat n τ D F_low F_up)

end Quantiles

/-! ### 5. Measurability of Combinatorial Functionals -/

section Measurability

/-- Continuity of `w ↦ matchingWeight w M` on the product space `Fin n × Fin n → ℝ`. -/
theorem continuous_matchingWeight {n : ℕ} (M : Finset (Fin n × Fin n)) :
    Continuous (fun w : Fin n × Fin n → ℝ ↦ matchingWeight w M) := by
  classical
  simp_rw [matchingWeight_def]
  induction M using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert e s he ih =>
    simp_rw [Finset.sum_insert he]
    exact (continuous_apply e).add ih

private lemma continuous_finset_inf' {α β : Type*} [TopologicalSpace α]
    (S : Finset β) (hS : S.Nonempty) (f : β → α → ℝ)
    (hf : ∀ b ∈ S, Continuous (f b)) :
    Continuous (fun a ↦ S.inf' hS (fun b ↦ f b a)) := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton b =>
    simp only [Finset.inf'_singleton]
    exact hf b (Finset.mem_singleton_self b)
  | @cons b s hbs hs ih =>
    have heq : (fun a ↦ (Finset.cons b s hbs).inf' (Finset.cons_nonempty hbs) (fun x ↦ f x a)) =
        fun a ↦ min (f b a) (s.inf' hs (fun x ↦ f x a)) := by
      ext a
      exact Finset.inf'_cons hs _
    rw [heq]
    exact (hf b (Finset.mem_cons_self b s)).min (ih fun x hx ↦ hf x (Finset.mem_cons_of_mem hx))

/-- Continuity of `w ↦ minWeightPlanarMatching n τ w` on `Fin n × Fin n → ℝ`. -/
theorem continuous_minWeightPlanarMatching (n : ℕ) (τ : ℝ) :
    Continuous (minWeightPlanarMatching n τ) := by
  by_cases hne : (planarMatchingsOfSizeAtLeast n τ).Nonempty
  · have heq : minWeightPlanarMatching n τ =
        fun w ↦ (planarMatchingsOfSizeAtLeast n τ).inf' hne (fun M ↦ matchingWeight w M) := by
      ext w
      rw [minWeightPlanarMatching_def]
      split_ifs
      apply le_antisymm
      · rw [Finset.le_inf'_iff]
        intro M hM
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hM)
      · obtain ⟨M, hM, hwt⟩ := Finset.mem_image.mp
          (Finset.min'_mem ((planarMatchingsOfSizeAtLeast n τ).image (matchingWeight w))
            (hne.image _))
        rw [← hwt]
        exact Finset.inf'_le _ hM
    rw [heq]
    exact continuous_finset_inf' _ hne (fun M w ↦ matchingWeight w M)
      fun M _ ↦ continuous_matchingWeight M
  · have heq : minWeightPlanarMatching n τ = 0 := by
      ext w
      rw [minWeightPlanarMatching_def]
      split_ifs
      rfl
    rw [heq]; exact continuous_const

/-- Measurability of `w ↦ minWeightPlanarMatching n τ w` on `Fin n × Fin n → ℝ`. -/
theorem measurable_minWeightPlanarMatching (n : ℕ) (τ : ℝ) :
    Measurable (minWeightPlanarMatching n τ) :=
  (continuous_minWeightPlanarMatching n τ).measurable

/-- Measurability of the edge-membership indicator `w ↦ 1_{e ∈ optPlanarMatching n τ w}` on
`Fin n × Fin n → ℝ`. -/
theorem measurable_mem_optPlanarMatching (n : ℕ) (τ : ℝ) (e : Fin n × Fin n) :
    MeasurableSet {w : Fin n × Fin n → ℝ | e ∈ optPlanarMatching n τ w} := by
  classical
  by_cases hne : (planarMatchingsOfSizeAtLeast n τ).Nonempty
  · have hτ : τ ≤ (n : ℝ) := by
      obtain ⟨M, hM⟩ := hne
      rw [mem_planarMatchingsOfSizeAtLeast] at hM
      exact hM.2.trans (Nat.cast_le.mpr hM.1.card_le)
    have hset : {w : Fin n × Fin n → ℝ | e ∈ optPlanarMatching n τ w} =
        ⋃ M ∈ (planarMatchingsOfSizeAtLeast n τ).filter (fun M ↦ e ∈ M),
          ({w : Fin n × Fin n → ℝ |
            matchingWeight w M = minWeightPlanarMatching n τ w} ∩
           ⋂ M' ∈ (planarMatchingsOfSizeAtLeast n τ).filter
             (fun M' ↦ matchingCode M' < matchingCode M),
             {w : Fin n × Fin n → ℝ |
               minWeightPlanarMatching n τ w < matchingWeight w M'}) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
        mem_planarMatchingsOfSizeAtLeast, Set.mem_inter_iff, Set.mem_iInter, exists_prop,
        and_imp]
      have hspec := optPlanarMatching_spec hτ w
      constructor
      · intro he
        refine ⟨optPlanarMatching n τ w, ⟨⟨hspec.1, hspec.2.1⟩, he⟩, hspec.2.2.1, ?_⟩
        intro M' hM' hcard' hlt
        have hle := minWeightPlanarMatching_le w hM' hcard'
        refine lt_of_le_of_ne hle ?_
        intro heq
        have hcode := hspec.2.2.2 M' hM' hcard' heq.symm
        omega
      · rintro ⟨M, ⟨⟨hM, hcard⟩, heM⟩, hwt, hstrict⟩
        have hle : matchingCode (optPlanarMatching n τ w) ≤ matchingCode M :=
          hspec.2.2.2 M hM hcard hwt
        have hge : matchingCode M ≤ matchingCode (optPlanarMatching n τ w) := by
          by_contra hlt
          push Not at hlt
          have := hstrict (optPlanarMatching n τ w) hspec.1 hspec.2.1 hlt
          rw [hspec.2.2.1] at this
          exact lt_irrefl _ this
        have hcode_eq : optPlanarMatching n τ w = M :=
          matchingCode_injective n (le_antisymm hle hge)
        exact hcode_eq ▸ heM
    rw [hset]
    refine Finset.measurableSet_biUnion _ fun M _ ↦ MeasurableSet.inter ?_ ?_
    · exact measurableSet_eq_fun (continuous_matchingWeight M).measurable
        (measurable_minWeightPlanarMatching n τ)
    · exact Finset.measurableSet_biInter _ fun M' _ ↦
        measurableSet_lt (measurable_minWeightPlanarMatching n τ)
          (continuous_matchingWeight M').measurable
  · have hempty : {w : Fin n × Fin n → ℝ | e ∈ optPlanarMatching n τ w} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      unfold optPlanarMatching
      split_ifs
      exact Finset.notMem_empty e
    rw [hempty]; exact MeasurableSet.empty

/-- Measurability of `w ↦ (optPlanarMatching n τ w).card` on `Fin n × Fin n → ℝ`. -/
theorem measurable_card_optPlanarMatching (n : ℕ) (τ : ℝ) :
    Measurable (fun w : Fin n × Fin n → ℝ ↦ ((optPlanarMatching n τ w).card : ℝ)) := by
  have heq : (fun w : Fin n × Fin n → ℝ ↦ ((optPlanarMatching n τ w).card : ℝ)) =
      fun w ↦ ∑ e : Fin n × Fin n, if e ∈ optPlanarMatching n τ w then (1 : ℝ) else 0 := by
    ext w; simp
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun e _ ↦
    Measurable.ite (measurable_mem_optPlanarMatching n τ e) measurable_const measurable_const

/-- Measurability of `w ↦ (numPivotalEdges n τ w : ℝ)` on `Fin n × Fin n → ℝ`. -/
theorem measurable_numPivotalEdges (n : ℕ) (τ : ℝ) :
    Measurable (fun w : Fin n × Fin n → ℝ ↦ (numPivotalEdges n τ w : ℝ)) := by
  classical
  have heq : (fun w : Fin n × Fin n → ℝ ↦ (numPivotalEdges n τ w : ℝ)) =
      fun w ↦ ∑ e : Fin n × Fin n, if e ∈ pivotalEdges n τ w then (1 : ℝ) else 0 := by
    ext w
    simp only [numPivotalEdges_def, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun e _ ↦
    Measurable.ite ?_ measurable_const measurable_const
  have hset : {w : Fin n × Fin n → ℝ | e ∈ pivotalEdges n τ w} =
      ⋂ M ∈ (planarMatchingsOfSizeAtLeast n τ).filter (fun M ↦ e ∉ M),
        {w : Fin n × Fin n → ℝ | minWeightPlanarMatching n τ w < matchingWeight w M} := by
    ext w
    simp only [Set.mem_ofPred_eq, mem_pivotalEdges, Set.mem_iInter, Finset.mem_filter,
      mem_planarMatchingsOfSizeAtLeast, and_imp]
    constructor
    · intro h M hM hcard heM
      refine lt_of_le_of_ne (minWeightPlanarMatching_le w hM hcard) ?_
      intro heq
      exact heM (h M hM hcard heq.symm)
    · intro h M hM hcard heq
      by_contra heM
      have := h M hM hcard heM
      rw [heq] at this
      exact lt_irrefl _ this
  rw [hset]
  exact Finset.measurableSet_biInter _ fun M _ ↦
    measurableSet_lt (measurable_minWeightPlanarMatching n τ)
      (continuous_matchingWeight M).measurable

/-- Measurability of `y ↦ (maxConstrainedPlanarMatchingSize n L y : ℝ)` on the finite discrete
cube `Fin n × Fin n → Bool`. -/
theorem measurable_maxConstrainedPlanarMatchingSize (n : ℕ) (L : ℝ) :
    Measurable (fun y : Fin n × Fin n → Bool ↦ (maxConstrainedPlanarMatchingSize n L y : ℝ)) :=
  Measurable.of_discrete

end Measurability

end Papers.arxiv_2504_06999
