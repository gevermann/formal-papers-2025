module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Liao, Hong Liu, Guiying Yan,
   "Isodiametric inequality for vector spaces", arXiv:2503.19239,
   https://arxiv.org/abs/2503.19239. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching

import PaperLib.Algebra.BigOperators.Weierstrass
import PaperLib.InformationTheory.Coding.Anticode
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.SimpleGraph.Hall
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isodiametric Inequality for Vector Spaces: Preliminaries and $q$-Binomial Bounds

Preliminary results from Sections 1 and 2 of Jiaqi Liao, Hong Liu, and Guiying Yan,
*Isodiametric inequality for vector spaces* (`main.tex`), together
with reusable analytic Gaussian $q$-binomial bounds needed for Section 3.

## Main declarations

- **Graph subset diameter (`SimpleGraph`)**:
  - `SimpleGraph.setDiam`, `SimpleGraph.setDiam_def`, `SimpleGraph.setDiam_empty`,
    `SimpleGraph.setDiam_le_iff`, `SimpleGraph.dist_le_setDiam`,
    `SimpleGraph.exists_dist_eq_setDiam`, `SimpleGraph.setDiam_mono`,
    `SimpleGraph.Iso.setDiam_image`.
- **Binary Hamming graph on $2^{[n]}$ and Kleitman's Theorem (`\label{Kleitman}`,
  `SimpleGraph`)**:
  - `SimpleGraph.finsetHammingGraph`, `SimpleGraph.finsetHammingGraph_def`,
    `SimpleGraph.finsetHammingGraph_adj`,
    `SimpleGraph.finsetHammingGraph_adj_iff_card_symmDiff_eq_one`,
    `SimpleGraph.finsetHammingGraphIsoHypercubeGraph`,
    `SimpleGraph.finsetHammingGraphIsoHypercubeGraph_apply`,
    `SimpleGraph.finsetHammingGraphIsoHypercubeGraph_symm_apply`,
    `SimpleGraph.dist_finsetHammingGraph`.
  - `SimpleGraph.kleitman_isodiametric_even`, `SimpleGraph.kleitman_isodiametric_odd`,
    `SimpleGraph.kleitman_isodiametric`.
- **Regular bipartite graphs and Hall's matching corollary (`\label{coro_useful}`, `SimpleGraph`)**:
  - `SimpleGraph.not_exists_isPerfectMatching_bot_fin_two` (counterexample at $d = 0$).
  - `SimpleGraph.exists_isPerfectMatching_of_isBipartite_of_isRegularOfDegree_pos`,
    `SimpleGraph.exists_bijective_adj_of_isBipartiteWith_of_isRegularOfDegree_pos`
    (repaired Proposition 2.2 under $0 < d$).
- **Subspace intersection counting (`\label{counting}`, `Submodule`)**:
  - `Submodule.natCard_finrank_eq_and_finrank_inf_eq_paper`.
- **Reusable `qBinom` analytic bounds (root namespace)**:
  - `qBinom_mono_left`, `qBinom_one_right_sum_lt`, `qBinom_sub_div_qBinom_lt_inv_pow`,
    `sum_inv_pow_lt_inv_sub_one`, `pow_mul_qBinom_sub_div_qBinom_ge_two`,
    `pow_mul_qBinom_sub_div_qBinom_ge_three`, `sum_inv_four_pow_pair_le`.

## Source correspondence

- `main.tex`:
  - Section 1 (`diam(\CF)`, Hamming graph on $[n]$, Theorem `\label{Kleitman}`):
    `SimpleGraph.setDiam`, `SimpleGraph.finsetHammingGraph`, `SimpleGraph.kleitman_isodiametric`.
  - Section 2, Lemma `\label{counting}`: `Submodule.natCard_finrank_eq_and_finrank_inf_eq_paper`.
  - Section 2, Proposition `\label{coro_useful}`:
    `SimpleGraph.exists_isPerfectMatching_of_isBipartite_of_isRegularOfDegree_pos`,
    `SimpleGraph.exists_bijective_adj_of_isBipartiteWith_of_isRegularOfDegree_pos`.
  - Section 3 inequalities (Eqs. `\eqref{eq:last}`, `\eqref{eq:last2}`, line 408, lines 491–503):
    `qBinom_mono_left`, `qBinom_one_right_sum_lt`, `qBinom_sub_div_qBinom_lt_inv_pow`,
    `sum_inv_pow_lt_inv_sub_one`, `pow_mul_qBinom_sub_div_qBinom_ge_two`,
    `pow_mul_qBinom_sub_div_qBinom_ge_three`, `sum_inv_four_pow_pair_le`.

-/

@[expose] public section

namespace Papers.arxiv_2503_19239

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Graph subset diameter -/

section SetDiam

/-- The graph diameter of a vertex subset `ℱ : Set V` in a simple graph `G`, defined as the
supremum of pairwise shortest-path distances `G.dist u v` over `u, v ∈ ℱ` (with `0` for `∅`). -/
noncomputable def setDiam {V : Type*} (G : SimpleGraph V) (ℱ : Set V) : ℕ :=
  sSup {k : ℕ | ∃ u ∈ ℱ, ∃ v ∈ ℱ, G.dist u v = k}

/-- Definitional expansion of `SimpleGraph.setDiam`. -/
theorem setDiam_def {V : Type*} (G : SimpleGraph V) (ℱ : Set V) :
    setDiam G ℱ = sSup {k : ℕ | ∃ u ∈ ℱ, ∃ v ∈ ℱ, G.dist u v = k} := rfl

/-- The diameter of the empty vertex set is `0`. -/
@[simp] theorem setDiam_empty {V : Type*} (G : SimpleGraph V) : setDiam G ∅ = 0 := by
  simp [setDiam_def]

private lemma dist_set_finite {V : Type*} (G : SimpleGraph V) {ℱ : Set V} (hℱ : ℱ.Finite) :
    {k : ℕ | ∃ u ∈ ℱ, ∃ v ∈ ℱ, G.dist u v = k}.Finite := by
  have heq : {k : ℕ | ∃ u ∈ ℱ, ∃ v ∈ ℱ, G.dist u v = k} =
      (fun p : V × V ↦ G.dist p.1 p.2) '' (ℱ ×ˢ ℱ) := by
    ext k
    simp
  rw [heq]
  exact (hℱ.prod hℱ).image _

/-- A finite vertex subset `ℱ` has diameter at most `d` if and only if every pair of vertices in
`ℱ` has graph distance at most `d`. -/
theorem setDiam_le_iff {V : Type*} {G : SimpleGraph V} {ℱ : Set V} (hℱ : ℱ.Finite) {d : ℕ} :
    setDiam G ℱ ≤ d ↔ ∀ u ∈ ℱ, ∀ v ∈ ℱ, G.dist u v ≤ d := by
  rw [setDiam_def]
  have hbdd : BddAbove {k : ℕ | ∃ u ∈ ℱ, ∃ v ∈ ℱ, G.dist u v = k} :=
    (dist_set_finite G hℱ).bddAbove
  refine ⟨fun h u hu v hv ↦ (le_csSup hbdd ⟨u, hu, v, hv, rfl⟩).trans h, fun h ↦ ?_⟩
  rcases Set.eq_empty_or_nonempty {k : ℕ | ∃ u ∈ ℱ, ∃ v ∈ ℱ, G.dist u v = k} with hemp | hne
  · simp [hemp]
  · refine csSup_le hne ?_
    rintro k ⟨u, hu, v, hv, rfl⟩
    exact h u hu v hv

/-- For a finite vertex subset `ℱ` and `u, v ∈ ℱ`, `G.dist u v ≤ G.setDiam ℱ`. -/
theorem dist_le_setDiam {V : Type*} {G : SimpleGraph V} {ℱ : Set V} (hℱ : ℱ.Finite)
    {u v : V} (hu : u ∈ ℱ) (hv : v ∈ ℱ) : G.dist u v ≤ setDiam G ℱ :=
  (setDiam_le_iff hℱ).mp le_rfl u hu v hv

/-- Every nonempty finite vertex subset `ℱ` attains its graph diameter `G.setDiam ℱ`. -/
theorem exists_dist_eq_setDiam {V : Type*} {G : SimpleGraph V} {ℱ : Set V} (hℱ : ℱ.Finite)
    (hne : ℱ.Nonempty) : ∃ u ∈ ℱ, ∃ v ∈ ℱ, G.dist u v = setDiam G ℱ := by
  obtain ⟨w, hw⟩ := hne
  have hS_ne : {k : ℕ | ∃ u ∈ ℱ, ∃ v ∈ ℱ, G.dist u v = k}.Nonempty :=
    ⟨G.dist w w, w, hw, w, hw, rfl⟩
  have hmem : setDiam G ℱ ∈ {k : ℕ | ∃ u ∈ ℱ, ∃ v ∈ ℱ, G.dist u v = k} := by
    rw [setDiam_def]
    exact Nat.sSup_mem hS_ne (dist_set_finite G hℱ).bddAbove
  exact hmem

/-- Monotonicity of `SimpleGraph.setDiam` under subset inclusion into a finite set. -/
theorem setDiam_mono {V : Type*} {G : SimpleGraph V} {ℱ₁ ℱ₂ : Set V} (h : ℱ₁ ⊆ ℱ₂)
    (hℱ₂ : ℱ₂.Finite) : setDiam G ℱ₁ ≤ setDiam G ℱ₂ :=
  (setDiam_le_iff (hℱ₂.subset h)).mpr fun _ hu _ hv ↦ dist_le_setDiam hℱ₂ (h hu) (h hv)

/-- Graph isomorphisms preserve subset diameter. -/
theorem Iso.setDiam_image {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (ℱ : Set V) : setDiam H (e '' ℱ) = setDiam G ℱ := by
  rw [setDiam_def, setDiam_def]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hdist⟩
    exact ⟨u, hu, v, hv, (e.dist_eq u v).symm.trans hdist⟩
  · rintro ⟨u, hu, v, hv, hdist⟩
    exact ⟨e u, ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩, (e.dist_eq u v).trans hdist⟩

end SetDiam

/-! ### 2. Binary Hamming graph on `2^{[n]}` and Kleitman's isodiametric theorem -/

section FinsetHammingGraph

/-- The Hamming graph on $2^{[n]}$ (`Finset (Fin n)`), where two subsets $A, B$ are adjacent if
one is contained in the other with cardinality difference $1$. -/
def finsetHammingGraph (n : ℕ) : SimpleGraph (Finset (Fin n)) where
  Adj A B := (A ⊆ B ∧ B.card = A.card + 1) ∨ (B ⊆ A ∧ A.card = B.card + 1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩

/-- Definitional expansion of `SimpleGraph.finsetHammingGraph`. -/
theorem finsetHammingGraph_def (n : ℕ) : finsetHammingGraph n =
      { Adj := fun A B ↦ (A ⊆ B ∧ B.card = A.card + 1) ∨ (B ⊆ A ∧ A.card = B.card + 1)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩ } := rfl

/-- Adjacency characterization of `SimpleGraph.finsetHammingGraph`. -/
@[simp, grind =] theorem finsetHammingGraph_adj {n : ℕ} {A B : Finset (Fin n)} :
    (finsetHammingGraph n).Adj A B ↔
      (A ⊆ B ∧ B.card = A.card + 1) ∨ (B ⊆ A ∧ A.card = B.card + 1) := Iff.rfl

private lemma finset_adj_of_symmDiff_eq_singleton {n : ℕ} {A B : Finset (Fin n)} {x : Fin n}
    (hsd : symmDiff A B = {x}) (hxA : x ∈ A) (hxB : x ∉ B) :
    B ⊆ A ∧ A.card = B.card + 1 := by
  have hBA : B ⊆ A := fun y hy ↦ by
    by_contra hyA
    have hy_sd : y ∈ symmDiff A B := Finset.mem_symmDiff.mpr (Or.inr ⟨hy, hyA⟩)
    rw [hsd, Finset.mem_singleton] at hy_sd
    exact hxB (hy_sd ▸ hy)
  have hA_ins : A = insert x B := by
    ext y
    by_cases hyx : y = x
    · subst hyx; simp [hxA]
    · simp only [Finset.mem_insert, hyx, false_or]
      refine ⟨fun hyA ↦ ?_, fun hyB ↦ hBA hyB⟩
      by_contra hyB
      have hy_sd : y ∈ symmDiff A B := Finset.mem_symmDiff.mpr (Or.inl ⟨hyA, hyB⟩)
      rw [hsd, Finset.mem_singleton] at hy_sd
      exact hyx hy_sd
  refine ⟨hBA, ?_⟩
  rw [hA_ins, Finset.card_insert_of_notMem hxB]

/-- Two subsets `A, B : Finset (Fin n)` are adjacent in `SimpleGraph.finsetHammingGraph n` if and
only if their symmetric difference has cardinality `1`. -/
theorem finsetHammingGraph_adj_iff_card_symmDiff_eq_one {n : ℕ} {A B : Finset (Fin n)} :
    (finsetHammingGraph n).Adj A B ↔ (symmDiff A B).card = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨hAB, hcard⟩ | ⟨hBA, hcard⟩
    · have hsd : symmDiff A B = B \ A := by
        ext i
        simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
        exact ⟨by tauto, fun hi ↦ Or.inr hi⟩
      rw [hsd, Finset.card_sdiff_of_subset hAB]
      omega
    · have hsd : symmDiff A B = A \ B := by
        ext i
        simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
        exact ⟨by tauto, fun hi ↦ Or.inl hi⟩
      rw [hsd, Finset.card_sdiff_of_subset hBA]
      omega
  · obtain ⟨x, hsd⟩ := Finset.card_eq_one.mp h
    have hx : x ∈ symmDiff A B := hsd ▸ Finset.mem_singleton_self x
    rcases Finset.mem_symmDiff.mp hx with ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩
    · exact Or.inr (finset_adj_of_symmDiff_eq_singleton hsd hxA hxB)
    · rw [symmDiff_comm] at hsd
      exact Or.inl (finset_adj_of_symmDiff_eq_singleton hsd hxB hxA)

private lemma hammingDist_decide_eq_card_symmDiff {n : ℕ} (A B : Finset (Fin n)) :
    hammingDist (fun i ↦ decide (i ∈ A)) (fun i ↦ decide (i ∈ B)) = (symmDiff A B).card := by
  rw [hammingDist]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff, ne_eq]
  by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;> simp [hiA, hiB]

/-- Canonical graph isomorphism `SimpleGraph.finsetHammingGraph n ≃g SimpleGraph.hypercubeGraph n`
sending each subset `A : Finset (Fin n)` to its Boolean indicator vector. -/
def finsetHammingGraphIsoHypercubeGraph (n : ℕ) :
    finsetHammingGraph n ≃g hypercubeGraph n where
  toFun A i := decide (i ∈ A)
  invFun x := Finset.univ.filter fun i ↦ x i = true
  left_inv A := by ext i; simp
  right_inv x := funext fun i ↦ by cases h : x i <;> simp [h]
  map_rel_iff' {A B} := by
    change (hypercubeGraph n).Adj (fun i ↦ decide (i ∈ A)) (fun i ↦ decide (i ∈ B)) ↔
      (finsetHammingGraph n).Adj A B
    rw [hypercubeGraph_adj_iff_hammingDist_eq_one, hammingDist_decide_eq_card_symmDiff,
      finsetHammingGraph_adj_iff_card_symmDiff_eq_one]

/-- Forward evaluation of `SimpleGraph.finsetHammingGraphIsoHypercubeGraph`. -/
@[simp, grind =] theorem finsetHammingGraphIsoHypercubeGraph_apply (n : ℕ) (A : Finset (Fin n)) :
    finsetHammingGraphIsoHypercubeGraph n A = fun i ↦ decide (i ∈ A) := rfl

/-- Inverse evaluation of `SimpleGraph.finsetHammingGraphIsoHypercubeGraph`. -/
@[simp, grind =] theorem finsetHammingGraphIsoHypercubeGraph_symm_apply (n : ℕ)
    (x : Fin n → Bool) :
    (finsetHammingGraphIsoHypercubeGraph n).symm x = Finset.univ.filter fun i ↦ x i = true := rfl

/-- Shortest-path distance in `SimpleGraph.finsetHammingGraph n` equals the cardinality of the
symmetric difference. -/
@[simp, grind =] theorem dist_finsetHammingGraph {n : ℕ} (A B : Finset (Fin n)) :
    (finsetHammingGraph n).dist A B = (symmDiff A B).card := by
  rw [← (finsetHammingGraphIsoHypercubeGraph n).dist_eq A B, dist_hypercubeGraph]
  simp only [finsetHammingGraphIsoHypercubeGraph_apply]
  exact hammingDist_decide_eq_card_symmDiff A B

private lemma card_le_maxAnticodeCard_of_setDiam_le {n d : ℕ} {ℱ : Set (Finset (Fin n))}
    (hdiam : setDiam (finsetHammingGraph n) ℱ ≤ d) :
    Nat.card ℱ ≤ TauCeti.maxAnticodeCard (Fin n) Bool d := by
  classical
  let e := finsetHammingGraphIsoHypercubeGraph n
  let C : Finset (Fin n → Bool) := ℱ.toFinset.image e
  have hcard : Nat.card ℱ = C.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card ℱ,
      Finset.card_image_of_injective _ e.injective]
  have hC : TauCeti.IsAnticode C d := by
    rw [TauCeti.isAnticode_iff]
    intro x hx y hy
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hy
    rw [Set.mem_toFinset] at hA hB
    have hdist : hammingDist (e A) (e B) = (finsetHammingGraph n).dist A B := by
      rw [← dist_hypercubeGraph, e.dist_eq]
    rw [hdist]
    exact (dist_le_setDiam ℱ.toFinite hA hB).trans hdiam
  rw [hcard]
  exact TauCeti.card_le_maxAnticodeCard hC

private lemma sum_range_choose_add_eq_two_mul {m k : ℕ} :
    (∑ i ∈ Finset.range (k + 1), (m + 1).choose i) + m.choose k =
      2 * ∑ j ∈ Finset.range (k + 1), m.choose j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ (fun i ↦ (m + 1).choose i) (k + 1),
      Finset.sum_range_succ (fun j ↦ m.choose j) (k + 1), Nat.choose_succ_succ m k]
    simp only [Nat.succ_eq_add_one] at *
    omega

/-- **Kleitman's Isodiametric Inequality (even diameter)** on the Hamming graph on $2^{[n]}$:
if $2t < n$ and $\mathcal{F} \subseteq 2^{[n]}$ has diameter at most $2t$, then
$|\mathcal{F}| \le \sum_{i = 0}^t \binom{n}{i}$. -/
theorem kleitman_isodiametric_even {n t : ℕ} (hn : 2 * t < n) {ℱ : Set (Finset (Fin n))}
    (hdiam : setDiam (finsetHammingGraph n) ℱ ≤ 2 * t) :
    Nat.card ℱ ≤ ∑ i ∈ Finset.range (t + 1), n.choose i := by
  have hmax := TauCeti.maxAnticodeCard_binary_even (ι := Fin n) (α := Bool)
    Fintype.card_bool (by simpa using hn)
  simpa [Fintype.card_fin, hmax] using card_le_maxAnticodeCard_of_setDiam_le hdiam

/-- **Kleitman's Isodiametric Inequality (odd diameter)** on the Hamming graph on $2^{[n]}$:
if $2t + 1 < n$ and $\mathcal{F} \subseteq 2^{[n]}$ has diameter at most $2t + 1$, then
$|\mathcal{F}| \le \sum_{i = 0}^t \binom{n}{i} + \binom{n - 1}{t}$. -/
theorem kleitman_isodiametric_odd {n t : ℕ} (hn : 2 * t + 1 < n) {ℱ : Set (Finset (Fin n))}
    (hdiam : setDiam (finsetHammingGraph n) ℱ ≤ 2 * t + 1) :
    Nat.card ℱ ≤ (∑ i ∈ Finset.range (t + 1), n.choose i) + (n - 1).choose t := by
  have hmax := TauCeti.maxAnticodeCard_binary_odd (ι := Fin n) (α := Bool)
    Fintype.card_bool (by simpa using hn)
  have hle := card_le_maxAnticodeCard_of_setDiam_le hdiam
  rw [hmax, Fintype.card_fin] at hle
  have hn1 : n - 1 + 1 = n := by omega
  have hcomb := sum_range_choose_add_eq_two_mul (m := n - 1) (k := t)
  rw [hn1] at hcomb
  omega

/-- **Kleitman's Isodiametric Inequality** on the Hamming graph on $2^{[n]}$: if $d < n$ and
$\mathcal{F} \subseteq 2^{[n]}$ has diameter at most $d$, then $|\mathcal{F}|$ is bounded by the
Hamming ball of radius $t = \lfloor d / 2 \rfloor$ when $d$ is even, and by
$\sum_{i = 0}^t \binom{n}{i} + \binom{n - 1}{t}$ when $d$ is odd. -/
theorem kleitman_isodiametric {n d : ℕ} (hn : d < n) {ℱ : Set (Finset (Fin n))}
    (hdiam : setDiam (finsetHammingGraph n) ℱ ≤ d) :
    Nat.card ℱ ≤
      if Even d then ∑ i ∈ Finset.range (d / 2 + 1), n.choose i
      else (∑ i ∈ Finset.range (d / 2 + 1), n.choose i) + (n - 1).choose (d / 2) := by
  rcases Nat.even_or_odd d with heven | hodd
  · obtain ⟨t, rfl⟩ := heven
    have h2t : t + t = 2 * t := by omega
    have hev : Even (t + t) := ⟨t, rfl⟩
    simp only [hev, ↓reduceIte]
    rw [h2t, show 2 * t / 2 = t by omega]
    exact kleitman_isodiametric_even (by omega) (by rwa [h2t] at hdiam)
  · obtain ⟨t, rfl⟩ := hodd
    have hnot : ¬ Even (2 * t + 1) := by
      rintro ⟨k, hk⟩
      omega
    simp only [hnot, ↓reduceIte]
    rw [show (2 * t + 1) / 2 = t by omega]
    exact kleitman_isodiametric_odd hn hdiam

end FinsetHammingGraph

/-! ### 3. Regular bipartite graphs and Hall's matching corollary -/

section RegularBipartiteMatching

/-- Counterexample at regularity degree `0`: the edgeless graph `⊥` on `Fin 2` is finite, bipartite
with equal-sized parts `{0}` and `{1}` covering `Set.univ`, and regular of degree `0`, yet has no
perfect matching. -/
theorem not_exists_isPerfectMatching_bot_fin_two :
    ∃ (G : SimpleGraph (Fin 2)) (p₁ p₂ : Set (Fin 2)),
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      G.IsBipartite ∧ G.IsBipartiteWith p₁ p₂ ∧ p₁ ∪ p₂ = Set.univ ∧
      p₁.ncard = p₂.ncard ∧ G.IsRegularOfDegree 0 ∧ ¬ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  refine ⟨⊥, {(0 : Fin 2)}, {(1 : Fin 2)}, IsBipartite.bot (Fin 2), ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Set.disjoint_singleton.mpr (by decide), fun _ _ h ↦ h.elim⟩
  · ext x
    fin_cases x <;> simp
  · simp
  · intro v
    simp
  · rintro ⟨M, hM⟩
    obtain ⟨w, hw, -⟩ := Subgraph.isPerfectMatching_iff.mp hM 0
    exact M.adj_sub hw

private lemma forall_ncard_le_of_isRegularOfDegree_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 0 < d) (s : Set V) :
    s.ncard ≤ (⋃ x ∈ s, G.neighborSet x).ncard := by
  classical
  let S : Finset V := s.toFinset
  let T : Finset V := (⋃ x ∈ s, G.neighborSet x).toFinset
  have hmul : S.card * d ≤ T.card * d := by
    refine Finset.card_mul_le_card_mul G.Adj (fun a ha ↦ ?_) (fun b _ ↦ ?_)
    · have ha_s : a ∈ s := Set.mem_toFinset.mp ha
      have hsub : G.neighborFinset a ⊆ T.bipartiteAbove G.Adj a := fun y hy ↦ by
        rw [Finset.mem_bipartiteAbove, Set.mem_toFinset, Set.mem_iUnion₂]
        rw [mem_neighborFinset] at hy
        exact ⟨⟨a, ha_s, hy⟩, hy⟩
      calc d = G.degree a := (hreg.degree_eq a).symm
        _ = (G.neighborFinset a).card := (card_neighborFinset_eq_degree G a).symm
        _ ≤ (T.bipartiteAbove G.Adj a).card := Finset.card_le_card hsub
    · have hsub : S.bipartiteBelow G.Adj b ⊆ G.neighborFinset b := fun x hx ↦ by
        rw [Finset.mem_bipartiteBelow] at hx
        exact (mem_neighborFinset G b x).mpr hx.2.symm
      calc (S.bipartiteBelow G.Adj b).card ≤ (G.neighborFinset b).card := Finset.card_le_card hsub
        _ = G.degree b := card_neighborFinset_eq_degree G b
        _ = d := hreg.degree_eq b
  have hcard : S.card ≤ T.card := Nat.le_of_mul_le_mul_right hmul hd
  simpa [S, T, Set.ncard_eq_toFinset_card'] using hcard

/-- Every finite regular bipartite graph of positive degree admits a perfect matching. -/
theorem exists_isPerfectMatching_of_isBipartite_of_isRegularOfDegree_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hbip : G.IsBipartite)
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  obtain ⟨_, _, hbipWith⟩ := hbip.exists_isBipartiteWith
  exact exists_isPerfectMatching_of_forall_ncard_le hbipWith
    (forall_ncard_le_of_isRegularOfDegree_pos hreg hd)

/-- Every finite regular bipartite graph of positive degree with bipartition `(p₁, p₂)` admits a
bijection `p₁ → p₂` matching each vertex to an adjacent vertex. -/
theorem exists_bijective_adj_of_isBipartiteWith_of_isRegularOfDegree_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p₁ p₂ : Set V} {d : ℕ}
    (hbip : G.IsBipartiteWith p₁ p₂) (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    ∃ f : p₁ → p₂, Function.Bijective f ∧ ∀ a : p₁, G.Adj a.1 (f a).1 := by
  obtain ⟨f, hbij, hadj⟩ := exists_bijective_of_forall_ncard_le hbip
    (forall_ncard_le_of_isRegularOfDegree_pos hreg hd)
  exact ⟨f, hbij, fun a ↦ hadj a⟩

end RegularBipartiteMatching

end SimpleGraph

/-! ### 4. Subspace intersection counting (Lemma 2.1) -/

namespace Submodule

open _root_.Submodule

/-- Over a finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\, F$, given a
$k$-dimensional subspace $A \le V$ and $j \le \ell$, the number of $\ell$-dimensional subspaces
$B \le V$ with $\dim_F(A \cap B) = j$ is $q^{(k-j)(\ell-j)} \binom{\dim_F V - k}{\ell - j}_q
\binom{k}{j}_q$. -/
theorem natCard_finrank_eq_and_finrank_inf_eq_paper {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k ℓ j : ℕ} {A : Submodule F V}
    (hA : Module.finrank F A = k) (hjl : j ≤ ℓ) :
    Nat.card {B : Submodule F V // Module.finrank F B = ℓ ∧ Module.finrank F ↥(A ⊓ B) = j} =
      Nat.card F ^ ((k - j) * (ℓ - j)) *
        qBinom (Nat.card F) (Module.finrank F V - k) (ℓ - j) *
        qBinom (Nat.card F) k j := by
  have heq :
      Nat.card {B : Submodule F V // Module.finrank F B = ℓ ∧ Module.finrank F ↥(A ⊓ B) = j} =
      Nat.card {B : Submodule F V // Module.finrank F B = ℓ ∧ Module.finrank F ↥(B ⊓ A) = j} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun B ↦ by rw [inf_comm])
  rw [heq, natCard_finrank_eq_and_finrank_inf_eq A hjl, hA]
  ring

end Submodule

/-! ### 5. Reusable `qBinom` analytic bounds -/

section QBinomBounds

private lemma qBinom_nat_cast_real (q n k : ℕ) :
    ((qBinom q n k : ℕ) : ℝ) = qBinom (q : ℝ) n k :=
  RingHom.map_qBinom (Nat.castRingHom ℝ) q n k

/-- Monotonicity of `qBinom q m k` in the upper argument `m` over `ℕ`. -/
theorem qBinom_mono_left (q : ℕ) {m n k : ℕ} (h : m ≤ n) : qBinom q m k ≤ qBinom q n k := by
  have hstep : ∀ a : ℕ, qBinom q a k ≤ qBinom q (a + 1) k := fun a ↦ by
    cases k with
    | zero => simp
    | succ k =>
      rw [qBinom_succ_succ_dual]
      exact Nat.le_add_left _ _
  exact Nat.le_induction le_rfl (fun b _ ih ↦ ih.trans (hstep b)) n h

/-- Geometric-sum inequality $\sum_{i=1}^{n-1} \binom{i}{1}_q < \binom{n}{1}_q$ for `2 ≤ q` and
`1 ≤ n`. -/
theorem qBinom_one_right_sum_lt {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Ico 1 n, qBinom q i 1 < qBinom q n 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n h1n ih =>
    rw [Finset.sum_Ico_succ_top h1n, qBinom_succ_succ q n 0, pow_one, qBinom_zero_right, zero_add]
    have h2 : ∑ i ∈ Finset.Ico 1 n, qBinom q i 1 + qBinom q n 1 < 2 * qBinom q n 1 := by omega
    have hq_mul : 2 * qBinom q n 1 ≤ q * qBinom q n 1 := Nat.mul_le_mul_right _ hq
    omega

private lemma pow_mul_qBinom_sub_lt_qBinom {q n t : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t) :
    ∀ r : ℕ, 1 ≤ r → t ≤ n - r → (q ^ t) ^ r * qBinom q (n - r) t < qBinom q n t := by
  have hstep : ∀ m : ℕ, t ≤ m → q ^ t * qBinom q m t < qBinom q (m + 1) t := fun m hm ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [qBinom_succ_succ]
    have hpos : 0 < qBinom q m k := Nat.qBinom_pos q (by omega)
    exact Nat.lt_add_of_pos_right hpos
  intro r hr htnr
  induction r, hr using Nat.le_induction with
  | base =>
    rw [pow_one]
    have hn1 : n - 1 + 1 = n := by omega
    simpa [hn1] using hstep (n - 1) htnr
  | succ r h1r ih =>
    have hprev : (q ^ t) ^ r * qBinom q (n - r) t < qBinom q n t := ih (by omega)
    have hcur : q ^ t * qBinom q (n - (r + 1)) t < qBinom q (n - r) t := by
      have hm : n - (r + 1) + 1 = n - r := by omega
      have h := hstep (n - (r + 1)) htnr
      rwa [hm] at h
    have hpow_pos : 0 < (q ^ t) ^ r := by positivity
    calc (q ^ t) ^ (r + 1) * qBinom q (n - (r + 1)) t
        = (q ^ t) ^ r * (q ^ t * qBinom q (n - (r + 1)) t) := by ring
      _ < (q ^ t) ^ r * qBinom q (n - r) t := Nat.mul_lt_mul_of_pos_left hcur hpow_pos
      _ < qBinom q n t := hprev

/-- Exponential decay ratio bound: for `2 ≤ q`, `1 ≤ t ≤ n`, and `1 ≤ r`,
`(qBinom q (n - r) t : ℝ) / (qBinom q n t : ℝ) < ((q : ℝ)⁻¹ ^ t) ^ r`. -/
theorem qBinom_sub_div_qBinom_lt_inv_pow {q n t r : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t) (htn : t ≤ n)
    (hr : 1 ≤ r) :
    (qBinom q (n - r) t : ℝ) / (qBinom q n t : ℝ) < ((q : ℝ)⁻¹ ^ t) ^ r := by
  rw [← qBinom_nat_cast_real, ← qBinom_nat_cast_real]
  have hden_pos : (0 : ℝ) < ((qBinom q n t : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.qBinom_pos q htn)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  by_cases hnr : n - r < t
  · rw [qBinom_eq_zero_of_lt q hnr, Nat.cast_zero, zero_div]
    positivity
  · push Not at hnr
    have hnat : (q ^ t) ^ r * qBinom q (n - r) t < qBinom q n t :=
      pow_mul_qBinom_sub_lt_qBinom hq ht r hr hnr
    have hreal : ((q : ℝ) ^ t) ^ r * ((qBinom q (n - r) t : ℕ) : ℝ) <
        ((qBinom q n t : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hpow_pos : (0 : ℝ) < ((q : ℝ) ^ t) ^ r := by positivity
    rw [div_lt_iff₀ hden_pos]
    have hrhs : ((q : ℝ)⁻¹ ^ t) ^ r * ((qBinom q n t : ℕ) : ℝ) =
        ((qBinom q n t : ℕ) : ℝ) / ((q : ℝ) ^ t) ^ r := by
      rw [inv_pow, inv_pow, inv_eq_one_div, one_div_mul_eq_div]
    rw [hrhs, lt_div_iff₀ hpow_pos]
    linarith [hreal]

/-- Finite geometric series tail bound: for `2 ≤ q`, `1 ≤ t`, and any finite set `s` of positive
natural numbers, `∑ r ∈ s, ((q : ℝ)⁻¹ ^ t) ^ r < 1 / ((q : ℝ) ^ t - 1)`. -/
theorem sum_inv_pow_lt_inv_sub_one {q t : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t) {s : Finset ℕ}
    (hs : ∀ r ∈ s, 1 ≤ r) :
    ∑ r ∈ s, ((q : ℝ)⁻¹ ^ t) ^ r < 1 / ((q : ℝ) ^ t - 1) := by
  let x : ℝ := (q : ℝ)⁻¹ ^ t
  have hq_ge : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqt_ge : (2 : ℝ) ≤ (q : ℝ) ^ t := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ (q : ℝ) ^ 1 := pow_le_pow_left₀ (by norm_num) hq_ge 1
      _ ≤ (q : ℝ) ^ t := pow_le_pow_right₀ (by linarith) ht
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_lt_one : x < 1 := by
    dsimp [x]
    rw [inv_pow]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx_lt_one
  let M : ℕ := s.sup id
  have hsub : s ⊆ Finset.Icc 1 M := fun r hr ↦
    Finset.mem_Icc.mpr ⟨hs r hr, Finset.le_sup (f := id) hr⟩
  have hsum_le : ∑ r ∈ s, x ^ r ≤ ∑ r ∈ Finset.Icc 1 M, x ^ r :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hx_pos.le _
  have hIcc : ∑ r ∈ Finset.Icc 1 M, x ^ r = x * ∑ k ∈ Finset.range M, x ^ k := by
    have hbij : ∑ r ∈ Finset.Icc 1 M, x ^ r = ∑ k ∈ Finset.range M, x ^ (k + 1) := by
      refine Finset.sum_nbij' (fun r ↦ r - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro r hr; rw [Finset.mem_Icc] at hr; omega
      · intro k _; omega
      · intro r hr; rw [Finset.mem_Icc] at hr; congr 1; omega
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
  have hgeom : (∑ k ∈ Finset.range M, x ^ k) * (1 - x) = 1 - x ^ M := geom_sum_mul_neg x M
  have hgeom_lt : ∑ k ∈ Finset.range M, x ^ k < 1 / (1 - x) := by
    rw [lt_div_iff₀ h1x_pos, hgeom]
    linarith [pow_pos hx_pos M]
  have hmul_lt : x * ∑ k ∈ Finset.range M, x ^ k < x / (1 - x) := by
    rw [div_eq_mul_one_div]
    exact mul_lt_mul_of_pos_left (by simpa using hgeom_lt) hx_pos
  have heq_rhs : x / (1 - x) = 1 / ((q : ℝ) ^ t - 1) := by
    have hqt_ne : (q : ℝ) ^ t ≠ 0 := by linarith
    have hqt1_ne : (q : ℝ) ^ t - 1 ≠ 0 := by linarith
    dsimp [x]
    rw [inv_pow]
    field_simp
  exact hsum_le.trans_lt (hIcc ▸ hmul_lt.trans_eq heq_rhs)

private lemma qBinom_mul_prod_pow_sub_one (q m t : ℕ) :
    qBinom q m t * ∏ i ∈ Finset.range t, (q ^ (i + 1) - 1) =
      ∏ i ∈ Finset.range t, (q ^ (m - i) - 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc qBinom q m (t + 1) * ∏ i ∈ Finset.range (t + 1), (q ^ (i + 1) - 1)
        = (qBinom q m (t + 1) * (q ^ (t + 1) - 1)) * ∏ i ∈ Finset.range t, (q ^ (i + 1) - 1) := by
          rw [Finset.prod_range_succ]; ring
      _ = (qBinom q m t * ∏ i ∈ Finset.range t, (q ^ (i + 1) - 1)) * (q ^ (m - t) - 1) := by
          rw [qBinom_mul_pow_sub_one]; ring
      _ = ∏ i ∈ Finset.range (t + 1), (q ^ (m - i) - 1) := by
          rw [ih, ← Finset.prod_range_succ]

private lemma pow_mul_qBinom_sub_div_qBinom_ge_prod {q n M t : ℕ} (hq : 2 ≤ q)
    (hM : M + t < n) :
    ∏ i ∈ Finset.range t, (1 - (2 : ℝ)⁻¹ ^ (i + 2)) ≤
      ((q : ℝ) ^ (M * t) * (qBinom q (n - M) t : ℝ)) / (qBinom q n t : ℝ) := by
  rw [← qBinom_nat_cast_real, ← qBinom_nat_cast_real]
  have htn : t ≤ n := by omega
  have htnM : t ≤ n - M := by omega
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hden_pos : (0 : ℝ) < ((qBinom q n t : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.qBinom_pos q htn)
  have hq_pow_ge2 : ∀ k : ℕ, 1 ≤ k → 2 ≤ q ^ k := fun k hk ↦ by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ q ^ 1 := pow_le_pow_left' hq 1
      _ ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk
  have hid1 : ((qBinom q (n - M) t : ℕ) : ℝ) * ∏ i ∈ Finset.range t, ((q : ℝ) ^ (i + 1) - 1) =
      ∏ i ∈ Finset.range t, ((q : ℝ) ^ (n - M - i) - 1) := by
    have hnat := qBinom_mul_prod_pow_sub_one q (n - M) t
    have hcast :
        ((qBinom q (n - M) t * ∏ i ∈ Finset.range t, (q ^ (i + 1) - 1) : ℕ) : ℝ) =
        ((∏ i ∈ Finset.range t, (q ^ (n - M - i) - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_prod] at hcast
    have hL : ∀ i ∈ Finset.range t, ((q ^ (i + 1) - 1 : ℕ) : ℝ) = (q : ℝ) ^ (i + 1) - 1 := by
      intro i _
      have h1 : 1 ≤ q ^ (i + 1) := Nat.one_le_pow _ _ (by omega)
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
    have hR : ∀ i ∈ Finset.range t, ((q ^ (n - M - i) - 1 : ℕ) : ℝ) =
        (q : ℝ) ^ (n - M - i) - 1 := by
      intro i hi
      have hi_lt : i < t := Finset.mem_range.mp hi
      have h1 : 1 ≤ q ^ (n - M - i) := Nat.one_le_pow _ _ (by omega)
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
    rw [Finset.prod_congr rfl hL, Finset.prod_congr rfl hR] at hcast
    exact hcast
  have hid2 : ((qBinom q n t : ℕ) : ℝ) * ∏ i ∈ Finset.range t, ((q : ℝ) ^ (i + 1) - 1) =
      ∏ i ∈ Finset.range t, ((q : ℝ) ^ (n - i) - 1) := by
    have hnat := qBinom_mul_prod_pow_sub_one q n t
    have hcast : ((qBinom q n t * ∏ i ∈ Finset.range t, (q ^ (i + 1) - 1) : ℕ) : ℝ) =
        ((∏ i ∈ Finset.range t, (q ^ (n - i) - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_prod] at hcast
    have hL : ∀ i ∈ Finset.range t, ((q ^ (i + 1) - 1 : ℕ) : ℝ) = (q : ℝ) ^ (i + 1) - 1 := by
      intro i _
      have h1 : 1 ≤ q ^ (i + 1) := Nat.one_le_pow _ _ (by omega)
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
    have hR : ∀ i ∈ Finset.range t, ((q ^ (n - i) - 1 : ℕ) : ℝ) = (q : ℝ) ^ (n - i) - 1 := by
      intro i _
      have h1 : 1 ≤ q ^ (n - i) := Nat.one_le_pow _ _ (by omega)
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
    rw [Finset.prod_congr rfl hL, Finset.prod_congr rfl hR] at hcast
    exact hcast
  have hden2_pos : 0 < ∏ i ∈ Finset.range t, ((q : ℝ) ^ (n - i) - 1) := by
    refine Finset.prod_pos fun i hi ↦ ?_
    have hi_lt : i < t := Finset.mem_range.mp hi
    have h2 : (2 : ℝ) ≤ (q : ℝ) ^ (n - i) := by
      exact_mod_cast hq_pow_ge2 (n - i) (by omega)
    linarith
  have hratio_eq :
      ((q : ℝ) ^ (M * t) * ((qBinom q (n - M) t : ℕ) : ℝ)) / ((qBinom q n t : ℕ) : ℝ) =
      (∏ i ∈ Finset.range t, ((q : ℝ) ^ (n - i) - (q : ℝ) ^ M)) /
        (∏ i ∈ Finset.range t, ((q : ℝ) ^ (n - i) - 1)) := by
    have hpowM : (q : ℝ) ^ (M * t) = ∏ _i ∈ Finset.range t, (q : ℝ) ^ M := by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul]
    have hnum : (q : ℝ) ^ (M * t) * ∏ i ∈ Finset.range t, ((q : ℝ) ^ (n - M - i) - 1) =
        ∏ i ∈ Finset.range t, ((q : ℝ) ^ (n - i) - (q : ℝ) ^ M) := by
      rw [hpowM, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi_lt : i < t := Finset.mem_range.mp hi
      have hexp : M + (n - M - i) = n - i := by omega
      rw [mul_sub, mul_one, ← pow_add, hexp]
    rw [div_eq_div_iff hden_pos.ne' hden2_pos.ne']
    have hmul1 : (q : ℝ) ^ (M * t) * ((qBinom q (n - M) t : ℕ) : ℝ) *
        (∏ i ∈ Finset.range t, ((q : ℝ) ^ (n - i) - 1)) =
        (q : ℝ) ^ (M * t) * (((qBinom q (n - M) t : ℕ) : ℝ) *
          ∏ i ∈ Finset.range t, ((q : ℝ) ^ (i + 1) - 1)) * ((qBinom q n t : ℕ) : ℝ) := by
      rw [← hid2]
      ring
    rw [hmul1, hid1, hnum]
  have hden_le : ∏ i ∈ Finset.range t, ((q : ℝ) ^ (n - i) - 1) ≤
      ∏ i ∈ Finset.range t, (q : ℝ) ^ (n - i) := by
    refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i _ ↦ by linarith)
    have hi_lt : i < t := Finset.mem_range.mp hi
    have h2 : (2 : ℝ) ≤ (q : ℝ) ^ (n - i) := by
      exact_mod_cast hq_pow_ge2 (n - i) (by omega)
    linarith
  have hnum_nn : 0 ≤ ∏ i ∈ Finset.range t, ((q : ℝ) ^ (n - i) - (q : ℝ) ^ M) := by
    refine Finset.prod_nonneg fun i hi ↦ ?_
    have hi_lt : i < t := Finset.mem_range.mp hi
    have hle : (q : ℝ) ^ M ≤ (q : ℝ) ^ (n - i) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    linarith
  have hge_pow_ratio :
      (∏ i ∈ Finset.range t, (1 - (q : ℝ)⁻¹ ^ (n - M - i))) ≤
        ((q : ℝ) ^ (M * t) * ((qBinom q (n - M) t : ℕ) : ℝ)) / ((qBinom q n t : ℕ) : ℝ) := by
    rw [hratio_eq]
    have hrew : ∏ i ∈ Finset.range t, (1 - (q : ℝ)⁻¹ ^ (n - M - i)) =
        (∏ i ∈ Finset.range t, ((q : ℝ) ^ (n - i) - (q : ℝ) ^ M)) /
          (∏ i ∈ Finset.range t, (q : ℝ) ^ (n - i)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi_lt : i < t := Finset.mem_range.mp hi
      have hexp : M + (n - M - i) = n - i := by omega
      rw [inv_pow]
      field_simp
      rw [← hexp, pow_add]
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_left hnum_nn hden2_pos hden_le
  have hrev : ∏ i ∈ Finset.range t, (1 - (2 : ℝ)⁻¹ ^ (i + 2)) =
      ∏ i ∈ Finset.range t, (1 - (2 : ℝ)⁻¹ ^ (t + 1 - i)) := by
    refine Finset.prod_nbij' (fun i ↦ t - 1 - i) (fun j ↦ t - 1 - j) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
    · intro i hi; rw [Finset.mem_range] at hi; omega
    · intro j hj; rw [Finset.mem_range] at hj; omega
    · intro i hi; rw [Finset.mem_range] at hi; congr 3; omega
  have hprod_le : ∏ i ∈ Finset.range t, (1 - (2 : ℝ)⁻¹ ^ (t + 1 - i)) ≤
      ∏ i ∈ Finset.range t, (1 - (q : ℝ)⁻¹ ^ (n - M - i)) := by
    refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i hi ↦ ?_)
    · have hhalf : (2 : ℝ)⁻¹ ^ (t + 1 - i) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    · have hi_lt : i < t := Finset.mem_range.mp hi
      have h1 : (q : ℝ)⁻¹ ^ (n - M - i) ≤ (2 : ℝ)⁻¹ ^ (n - M - i) :=
        pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hq_ge2) _
      have h2 : (2 : ℝ)⁻¹ ^ (n - M - i) ≤ (2 : ℝ)⁻¹ ^ (t + 1 - i) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
  exact (hrev ▸ hprod_le).trans hge_pow_ratio

/-- Lower bound for `t = 2`: for `2 ≤ q` and `M + 2 < n`,
`(21 / 32 : ℝ) ≤ ((q : ℝ) ^ (M * 2) * (qBinom q (n - M) 2 : ℝ)) / (qBinom q n 2 : ℝ)`. -/
theorem pow_mul_qBinom_sub_div_qBinom_ge_two {q n M : ℕ} (hq : 2 ≤ q) (hM : M + 2 < n) :
    (21 / 32 : ℝ) ≤ ((q : ℝ) ^ (M * 2) * (qBinom q (n - M) 2 : ℝ)) / (qBinom q n 2 : ℝ) := by
  have h := pow_mul_qBinom_sub_div_qBinom_ge_prod hq hM
  norm_num [Finset.prod_range_succ] at h
  exact h

/-- Lower bound for `t ≥ 3`: for `2 ≤ q`, `3 ≤ t`, and `M + t < n`,
`(1 / 2 : ℝ) ≤ ((q : ℝ) ^ (M * t) * (qBinom q (n - M) t : ℝ)) / (qBinom q n t : ℝ)`. -/
theorem pow_mul_qBinom_sub_div_qBinom_ge_three {q n M t : ℕ} (hq : 2 ≤ q) (ht : 3 ≤ t)
    (hM : M + t < n) :
    (1 / 2 : ℝ) ≤ ((q : ℝ) ^ (M * t) * (qBinom q (n - M) t : ℝ)) / (qBinom q n t : ℝ) := by
  have hprod := pow_mul_qBinom_sub_div_qBinom_ge_prod hq hM
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hsplit : ∏ i ∈ Finset.range (m + 3), (1 - (2 : ℝ)⁻¹ ^ (i + 2)) =
      (1 - (2 : ℝ)⁻¹ ^ 2) * (1 - (2 : ℝ)⁻¹ ^ 3) *
        ∏ j ∈ Finset.range (m + 1), (1 - (2 : ℝ)⁻¹ ^ (j + 4)) := by
    rw [show m + 3 = 2 + (m + 1) by omega, Finset.prod_range_add, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [show 2 + j + 2 = j + 4 by omega]
  have hweier := Finset.one_sub_sum_le_prod_one_sub (s := Finset.range (m + 1))
    (a := fun j ↦ (2 : ℝ)⁻¹ ^ (j + 4))
    (fun j _ ↦ by positivity)
    (fun j _ ↦ pow_le_one₀ (by norm_num) (by norm_num))
  have hsum_eq : ∑ j ∈ Finset.range (m + 1), (2 : ℝ)⁻¹ ^ (j + 4) =
      (16 : ℝ)⁻¹ * ∑ j ∈ Finset.range (m + 1), (2 : ℝ)⁻¹ ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hgeom : (∑ j ∈ Finset.range (m + 1), (2 : ℝ)⁻¹ ^ j) * (1 - (2 : ℝ)⁻¹) =
      1 - (2 : ℝ)⁻¹ ^ (m + 1) :=
    geom_sum_mul_neg (2 : ℝ)⁻¹ (m + 1)
  have htail_ge : (7 / 8 : ℝ) ≤ ∏ j ∈ Finset.range (m + 1), (1 - (2 : ℝ)⁻¹ ^ (j + 4)) := by
    have hsum_le : ∑ j ∈ Finset.range (m + 1), (2 : ℝ)⁻¹ ^ (j + 4) ≤ 1 / 8 := by
      have h2 : ∑ j ∈ Finset.range (m + 1), (2 : ℝ)⁻¹ ^ j ≤ 2 := by
        have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
        linarith
      rw [hsum_eq]
      linarith
    linarith
  have hhead : (1 - (2 : ℝ)⁻¹ ^ 2) * (1 - (2 : ℝ)⁻¹ ^ 3) = (21 / 32 : ℝ) := by norm_num
  have hfull : (1 / 2 : ℝ) ≤ ∏ i ∈ Finset.range (m + 3), (1 - (2 : ℝ)⁻¹ ^ (i + 2)) := by
    rw [hsplit, hhead]
    nlinarith
  exact hfull.trans hprod

/-- Pairwise tail bound for powers of `1 / 4`: if `s₁, s₂` are finite sets of positive natural
numbers with `s₁.card + s₂.card ≤ 5`, then
`(∑ r ∈ s₁, (4 : ℝ)⁻¹ ^ r) + (∑ r ∈ s₂, (4 : ℝ)⁻¹ ^ r) ≤ 41 / 64`. -/
theorem sum_inv_four_pow_pair_le {s₁ s₂ : Finset ℕ} (h₁ : ∀ r ∈ s₁, 1 ≤ r)
    (h₂ : ∀ r ∈ s₂, 1 ≤ r) (hcard : s₁.card + s₂.card ≤ 5) :
    (∑ r ∈ s₁, (4 : ℝ)⁻¹ ^ r) + (∑ r ∈ s₂, (4 : ℝ)⁻¹ ^ r) ≤ 41 / 64 := by
  have hsingle : ∀ s : Finset ℕ, (∀ r ∈ s, 1 ≤ r) →
      ∑ r ∈ s, (4 : ℝ)⁻¹ ^ r ≤ (15 + 3 + (s.card : ℝ)) / 64 := fun s hs ↦ by
    have hterm : ∀ r ∈ s, (4 : ℝ)⁻¹ ^ r ≤
        ((if r = 1 then (15 : ℝ) else 0) + (if r = 2 then (3 : ℝ) else 0) + 1) *
          (64 : ℝ)⁻¹ := by
      intro r hr
      have hr1 : 1 ≤ r := hs r hr
      rcases eq_or_ne r 1 with rfl | hne1
      · norm_num
      · rcases eq_or_ne r 2 with rfl | hne2
        · norm_num
        · have hr3 : 3 ≤ r := by omega
          have hle : (4 : ℝ)⁻¹ ^ r ≤ (4 : ℝ)⁻¹ ^ 3 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hr3
          simp only [hne1, ↓reduceIte, hne2, zero_add]
          linarith [hle, show (4 : ℝ)⁻¹ ^ 3 = 1 / 64 by norm_num]
    calc ∑ r ∈ s, (4 : ℝ)⁻¹ ^ r
        ≤ ∑ r ∈ s, ((if r = 1 then (15 : ℝ) else 0) +
            (if r = 2 then (3 : ℝ) else 0) + 1) * (64 : ℝ)⁻¹ :=
          Finset.sum_le_sum hterm
      _ = ((∑ r ∈ s, if r = 1 then (15 : ℝ) else 0) +
            (∑ r ∈ s, if r = 2 then (3 : ℝ) else 0) + (s.card : ℝ)) * (64 : ℝ)⁻¹ := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (15 + 3 + (s.card : ℝ)) / 64 := by
          have hs1 : (∑ r ∈ s, if r = 1 then (15 : ℝ) else 0) ≤ 15 := by
            by_cases hm : 1 ∈ s <;> simp [hm]
          have hs2 : (∑ r ∈ s, if r = 2 then (3 : ℝ) else 0) ≤ 3 := by
            by_cases hm : 2 ∈ s <;> simp [hm]
          rw [div_eq_mul_inv]
          linarith
  have h1 := hsingle s₁ h₁
  have h2 := hsingle s₂ h₂
  have hcard_real : (s₁.card : ℝ) + (s₂.card : ℝ) ≤ 5 := by exact_mod_cast hcard
  linarith

end QBinomBounds

end Papers.arxiv_2503_19239
