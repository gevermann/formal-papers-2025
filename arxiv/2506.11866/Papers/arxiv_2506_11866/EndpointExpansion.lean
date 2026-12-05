module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Grzesik, Marek Skrzypczyk,
   "Antidirected paths in oriented graphs", arXiv:2506.11866, https://arxiv.org/abs/2506.11866.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11866.LongestAntipathParity

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint Flip Sets, Claim 11, and Endpoint Expansion (Lemma 10)

This module formalizes Claim 11 and Lemma 10 of
`arXiv:2506.11866` ("Antidirected paths in oriented graphs") under standard Lean axioms:

1. **Flip-reachable endpoint sets (`flipSecondSet`, `flipPenultSet`)**: the odd second vertices
   `S ⊆ O` and even penultimate vertices `P ⊆ E` reachable by prefix/suffix flips of an
   odd-length antipath `A : AntipathSeq G (2 * s + 1)`.
2. **Claim 11 counterexample and sharp repair**:
   - `claim11_counterexample_k22`: under the non-strict hypothesis `pd(G) ≥ k / 2` inherited from
     Lemma 10, directed `K_{2,2}` (`k = 4`, `m = 3`, `pd(K_{2,2}) = 2`) has no arc from `v_0` to
     `E` and no arc from `O` to `v_m` (contradicting Claim 11 under `pd(G) = k / 2`).
   - `exists_flipEdge_of_antipathSeq_of_lt_minPseudoSemidegree`: sharp repair under
     `(k : ℝ) / 2 < minPseudoSemidegree G`.
3. **Lemma 10**: `exists_antipathSeq_inNeighbors_or_outNeighbors_ge` proves
   Lemma 10 unconditionally under `(k : ℝ) / 2 ≤ minPseudoSemidegree G` by splitting on equality
   (`pd(G) = k / 2`) versus strict inequality (`(k : ℝ) / 2 < minPseudoSemidegree G`) and
   applying the repaired Claim 11 together with `G.reverse` symmetry.

## Main declarations

- `Papers.arxiv_2506_11866.antipathEvenSet`
- `Papers.arxiv_2506_11866.antipathOddSet`
- `Papers.arxiv_2506_11866.flipSecondSet`
- `Papers.arxiv_2506_11866.flipPenultSet`
- `Papers.arxiv_2506_11866.claim11_counterexample_k22`
- `Papers.arxiv_2506_11866.exists_flipEdge_of_antipathSeq_of_lt_minPseudoSemidegree`
- `Papers.arxiv_2506_11866.exists_antipathSeq_inNeighbors_or_outNeighbors_ge`

## Source correspondence

- `new_main.tex`:
  - Section 2, Claim 11 (`\label{cla:FPlubSL}`, lines 141–147): `claim11_counterexample_k22`
    and `exists_flipEdge_of_antipathSeq_of_lt_minPseudoSemidegree`.
  - Section 2, Lemma 10 (`\label{lem:Fsize}`, lines 132–152):
    `exists_antipathSeq_inNeighbors_or_outNeighbors_ge`.

## Formalization Notes

- Claim 11 (`\label{cla:FPlubSL}`, lines 141–147) fails when `minPseudoSemidegree G = k / 2`
  (witnessed by directed `K_{2,2}` at `k = 4`, `m = 3`, `pd = 2`); it holds under
  `(k : ℝ) / 2 < minPseudoSemidegree G`, and Lemma 10 holds in full as stated under
  `(k : ℝ) / 2 ≤ minPseudoSemidegree G`.
-/

public section

open Finset Function Digraph

namespace Papers.arxiv_2506_11866

section EndpointExpansion

/-- Even-index vertex set `E(A) = {A 0, A 2, ..., A (2s)}` of `A : AntipathSeq G (2 * s + 1)`. -/
def antipathEvenSet {V : Type*} [DecidableEq V] {G : Digraph V} {s : ℕ}
    (A : AntipathSeq G (2 * s + 1)) : Finset V :=
  (Finset.univ : Finset (Fin (s + 1))).image (fun r ↦ A ⟨2 * r.val, by have := r.isLt; omega⟩)

/-- Odd-index vertex set `O(A) = {A 1, A 3, ..., A (2s + 1)}` of `A : AntipathSeq G (2 * s + 1)`. -/
def antipathOddSet {V : Type*} [DecidableEq V] {G : Digraph V} {s : ℕ}
    (A : AntipathSeq G (2 * s + 1)) : Finset V :=
  (Finset.univ : Finset (Fin (s + 1))).image (fun r ↦ A ⟨2 * r.val + 1, by have := r.isLt; omega⟩)

/-- Set `S ⊆ O(A)` of vertices obtainable as the second vertex (`v_1`) of an antipath on `V(A)`
via `A` itself or a prefix flip `A 0 → A (2j + 1)` (`1 ≤ j ≤ s`). -/
noncomputable def flipSecondSet {V : Type*} [DecidableEq V] {G : Digraph V} {s : ℕ}
    (A : AntipathSeq G (2 * s + 1)) : Finset V :=
  insert (A ⟨1, by omega⟩)
    ((@Finset.filter (Fin s)
      (fun j : Fin s ↦ G.Adj (A 0) (A ⟨2 * (j.val + 1) + 1, by have := j.isLt; omega⟩))
      (Classical.decPred _) Finset.univ).image
      (fun j : Fin s ↦ A ⟨2 * j.val + 1, by have := j.isLt; omega⟩))

/-- Set `P ⊆ E(A)` of vertices obtainable as the penultimate vertex (`v_{2s}`) of an antipath on
`V(A)` via `A` itself or a suffix flip `A (2j) → A (2s + 1)` (`0 ≤ j < s`). -/
noncomputable def flipPenultSet {V : Type*} [DecidableEq V] {G : Digraph V} {s : ℕ}
    (A : AntipathSeq G (2 * s + 1)) : Finset V :=
  insert (A ⟨2 * s, by omega⟩)
    ((@Finset.filter (Fin s)
      (fun j : Fin s ↦
        G.Adj (A ⟨2 * j.val, by have := j.isLt; omega⟩) (A ⟨2 * s + 1, by omega⟩))
      (Classical.decPred _) Finset.univ).image
      (fun j : Fin s ↦ A ⟨2 * j.val + 2, by have := j.isLt; omega⟩))

@[simp]
private lemma mem_flipSecondSet {V : Type*} [DecidableEq V] {G : Digraph V} {s : ℕ}
    {A : AntipathSeq G (2 * s + 1)} {y : V} :
    y ∈ flipSecondSet A ↔ y = A ⟨1, by omega⟩ ∨
      ∃ j : Fin s, G.Adj (A 0) (A ⟨2 * (j.val + 1) + 1, by have := j.isLt; omega⟩) ∧
        A ⟨2 * j.val + 1, by have := j.isLt; omega⟩ = y := by
  simp [flipSecondSet]

@[simp]
private lemma mem_flipPenultSet {V : Type*} [DecidableEq V] {G : Digraph V} {s : ℕ}
    {A : AntipathSeq G (2 * s + 1)} {x : V} :
    x ∈ flipPenultSet A ↔ x = A ⟨2 * s, by omega⟩ ∨
      ∃ j : Fin s, G.Adj (A ⟨2 * j.val, by have := j.isLt; omega⟩) (A ⟨2 * s + 1, by omega⟩) ∧
        A ⟨2 * j.val + 2, by have := j.isLt; omega⟩ = x := by
  simp [flipPenultSet]

private lemma antipathEvenSet_card {V : Type*} [DecidableEq V] {G : Digraph V} {s : ℕ}
    (A : AntipathSeq G (2 * s + 1)) : (antipathEvenSet A).card = s + 1 := by
  rw [antipathEvenSet, Finset.card_image_of_injective _ (fun r₁ r₂ heq ↦ by
    have hv : 2 * r₁.val = 2 * r₂.val := congrArg Fin.val (A.inj heq)
    ext; omega)]
  simp

private lemma antipathOddSet_card {V : Type*} [DecidableEq V] {G : Digraph V} {s : ℕ}
    (A : AntipathSeq G (2 * s + 1)) : (antipathOddSet A).card = s + 1 := by
  rw [antipathOddSet, Finset.card_image_of_injective _ (fun r₁ r₂ heq ↦ by
    have hv : 2 * r₁.val + 1 = 2 * r₂.val + 1 := congrArg Fin.val (A.inj heq)
    ext; omega)]
  simp

private lemma antipathEven_odd_disjoint {V : Type*} [DecidableEq V] {G : Digraph V} {s : ℕ}
    (A : AntipathSeq G (2 * s + 1)) :
    Disjoint (antipathEvenSet A) (antipathOddSet A) := by
  rw [Finset.disjoint_left]
  intro x hxE hxO
  rw [antipathEvenSet, Finset.mem_image] at hxE
  rw [antipathOddSet, Finset.mem_image] at hxO
  obtain ⟨r₁, _, rfl⟩ := hxE
  obtain ⟨r₂, _, hr⟩ := hxO
  have hv : 2 * r₂.val + 1 = 2 * r₁.val := congrArg Fin.val (A.inj hr)
  omega

private lemma antipathEven_union_odd {V : Type*} [DecidableEq V] {G : Digraph V} {s : ℕ}
    (A : AntipathSeq G (2 * s + 1)) :
    ((antipathEvenSet A ∪ antipathOddSet A : Finset V) : Set V) = Set.range A := by
  ext x
  simp only [Finset.mem_coe, Finset.mem_union, antipathEvenSet, antipathOddSet,
    Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
  constructor
  · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩) <;> exact ⟨_, rfl⟩
  · rintro ⟨r, rfl⟩
    by_cases hev : r.val % 2 = 0
    · left; refine ⟨⟨r.val / 2, by have := r.isLt; omega⟩, congrArg A (Fin.ext ?_)⟩
      change 2 * (r.val / 2) = r.val; omega
    · right; refine ⟨⟨r.val / 2, by have := r.isLt; omega⟩, congrArg A (Fin.ext ?_)⟩
      change 2 * (r.val / 2) + 1 = r.val; omega

private lemma mem_antipathEvenSet_zero {V : Type*} [DecidableEq V] {G : Digraph V} {s : ℕ}
    (A : AntipathSeq G (2 * s + 1)) : A 0 ∈ antipathEvenSet A := by
  rw [antipathEvenSet, Finset.mem_image]
  exact ⟨0, Finset.mem_univ _, rfl⟩

private lemma mem_antipathOddSet_last {V : Type*} [DecidableEq V] {G : Digraph V} {s : ℕ}
    (A : AntipathSeq G (2 * s + 1)) : A ⟨2 * s + 1, by omega⟩ ∈ antipathOddSet A := by
  rw [antipathOddSet, Finset.mem_image]
  exact ⟨⟨s, Nat.lt_succ_self s⟩, Finset.mem_univ _, rfl⟩

private lemma flipSecondSet_subset_odd_pos {V : Type*} [DecidableEq V] {G : Digraph V} {s : ℕ}
    (hs : 1 ≤ s) (A : AntipathSeq G (2 * s + 1)) :
    flipSecondSet A ⊆ antipathOddSet A \ {A ⟨2 * s + 1, by omega⟩} := by
  intro y hy
  rw [mem_flipSecondSet] at hy
  rw [Finset.mem_sdiff, Finset.mem_singleton, antipathOddSet, Finset.mem_image]
  rcases hy with rfl | ⟨j, _, rfl⟩
  · refine ⟨⟨⟨0, Nat.zero_lt_succ s⟩, Finset.mem_univ _, rfl⟩, fun heq ↦ ?_⟩
    have hv : (1 : ℕ) = 2 * s + 1 := congrArg Fin.val (A.inj heq)
    omega
  · refine ⟨⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, Finset.mem_univ _, rfl⟩, fun heq ↦ ?_⟩
    have hv : 2 * j.val + 1 = 2 * s + 1 := congrArg Fin.val (A.inj heq)
    have := j.isLt; omega

private lemma flipPenultSet_subset_even_pos {V : Type*} [DecidableEq V] {G : Digraph V} {s : ℕ}
    (hs : 1 ≤ s) (A : AntipathSeq G (2 * s + 1)) :
    flipPenultSet A ⊆ antipathEvenSet A \ {A 0} := by
  intro x hx
  rw [mem_flipPenultSet] at hx
  rw [Finset.mem_sdiff, Finset.mem_singleton, antipathEvenSet, Finset.mem_image]
  rcases hx with rfl | ⟨j, _, rfl⟩
  · refine ⟨⟨⟨s, Nat.lt_succ_self s⟩, Finset.mem_univ _, rfl⟩, fun heq ↦ ?_⟩
    have hv : 2 * s = 0 := congrArg Fin.val (A.inj heq)
    omega
  · refine ⟨⟨⟨j.val + 1, by have := j.isLt; omega⟩, Finset.mem_univ _, congrArg A (Fin.ext ?_)⟩,
      fun heq ↦ ?_⟩
    · change 2 * (j.val + 1) = 2 * j.val + 2; ring
    · have hv : 2 * j.val + 2 = 0 := congrArg Fin.val (A.inj heq)
      omega

private lemma flipSecondSet_exists_seq {V : Type*} [DecidableEq V] {G : Digraph V} {s : ℕ}
    (A : AntipathSeq G (2 * s + 1)) {y : V} (hy : y ∈ flipSecondSet A) :
    ∃ B : AntipathSeq G (2 * s + 1), Set.range B = Set.range A ∧
      B ⟨1, by omega⟩ = y ∧ B ⟨2 * s + 1, by omega⟩ = A ⟨2 * s + 1, by omega⟩ := by
  rw [mem_flipSecondSet] at hy
  rcases hy with rfl | ⟨j, hadj, rfl⟩
  · exact ⟨A, rfl, rfl, rfl⟩
  · let j' : Fin (s + 1) := ⟨j.val + 1, by have := j.isLt; omega⟩
    have hj' : 1 ≤ j'.val := by dsimp [j']; omega
    obtain ⟨B, hrange, _, _, hB1, hBlast⟩ := A.prefixFlipOdd j' hj' hadj
    refine ⟨B, hrange, ?_, hBlast⟩
    rw [hB1]
    exact congrArg A (Fin.ext (by change 2 * (j.val + 1) - 1 = 2 * j.val + 1; omega))

private lemma flipPenultSet_exists_seq {V : Type*} [DecidableEq V] {G : Digraph V} {s : ℕ}
    (A : AntipathSeq G (2 * s + 1)) {x : V} (hx : x ∈ flipPenultSet A) :
    ∃ C : AntipathSeq G (2 * s + 1), Set.range C = Set.range A ∧
      C 0 = A 0 ∧ C ⟨2 * s, by omega⟩ = x := by
  rw [mem_flipPenultSet] at hx
  rcases hx with rfl | ⟨j, hadj, rfl⟩
  · exact ⟨A, rfl, rfl, rfl⟩
  · obtain ⟨C, hrange, _, hC0, hCpen, _⟩ := A.suffixFlipOdd j.castSucc j.isLt hadj
    exact ⟨C, hrange, hC0, hCpen⟩

/-- **Counterexample to Claim 11 under `pd(G) ≥ k / 2`**:
in the complete bipartite orientation `K` of `K_{2,2}` (`k = 4`, `pd(K) = 2 = 4 / 2`), the
longest antipath has length `m = 3 < 4`, yet there is no arc from `v_0` to `E(A)` (hence none to
`flipPenultSet A` or any subset of `E(A)`) and no arc from `O(A)` (hence none from
`flipSecondSet A` or any subset of `O(A)`) to `v_3`. -/
theorem claim11_counterexample_k22 :
    let K : Digraph (Bool × Fin 2) := ⟨fun p q ↦ p.1 = false ∧ q.1 = true⟩
    let v : Fin 4 → Bool × Fin 2 := fun i ↦
      match i with
      | 0 => (false, 0)
      | 1 => (true, 0)
      | 2 => (false, 1)
      | 3 => (true, 1)
    ∃ A : AntipathSeq K 3, (∀ i : Fin 4, A i = v i) ∧
      K.IsOriented ∧ ((4 : ℝ) / 2 ≤ (minPseudoSemidegree K : ℝ)) ∧
      HasLongestAntipathOfLength K 3 ∧
      (∀ p ∈ antipathEvenSet (s := 1) A, ¬ K.Adj (A 0) p) ∧
      (∀ y ∈ antipathOddSet (s := 1) A, ¬ K.Adj y (A ⟨3, by decide⟩)) ∧
      (∀ p ∈ flipPenultSet (s := 1) A, ¬ K.Adj (A 0) p) ∧
      (∀ y ∈ flipSecondSet (s := 1) A, ¬ K.Adj y (A ⟨3, by decide⟩)) := by
  intro K v
  have hbase := witness_bipartite_minPseudoSemidegree_and_antipath
  have hv_inj : Injective v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [v]
  let A : AntipathSeq K 3 :=
    { toFun := v
      inj := hv_inj
      adj_step := fun i ↦ by
        fin_cases i <;> decide }
  have hlong : HasLongestAntipathOfLength K 3 := by
    refine ⟨⟨true, ⟨A.toCopy⟩⟩, fun m' hm' hc ↦ ?_⟩
    have hcard := hc.succ_le_card
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcard
    omega
  have hpd : (4 : ℝ) / 2 ≤ (minPseudoSemidegree K : ℝ) := by
    rw [show minPseudoSemidegree K = 2 from hbase.2.1]
    norm_num
  have hno_E : ∀ p ∈ antipathEvenSet (s := 1) A, ¬ K.Adj (A 0) p := by
    intro p hp hadj
    rw [antipathEvenSet, Finset.mem_image] at hp
    obtain ⟨r, _, rfl⟩ := hp
    fin_cases r <;> simp [K, A, v] at hadj
  have hno_O : ∀ y ∈ antipathOddSet (s := 1) A, ¬ K.Adj y (A ⟨3, by decide⟩) := by
    intro y hy hadj
    rw [antipathOddSet, Finset.mem_image] at hy
    obtain ⟨r, _, rfl⟩ := hy
    fin_cases r <;> simp [K, A, v] at hadj
  refine ⟨A, fun _ ↦ rfl, hbase.1, hpd, hlong, hno_E, hno_O, ?_, ?_⟩
  · intro p hp
    rw [mem_flipPenultSet] at hp
    rcases hp with rfl | ⟨j, _, rfl⟩
    · simp [K, A, v]
    · fin_cases j; simp [K, A, v]
  · intro y hy
    rw [mem_flipSecondSet] at hy
    rcases hy with rfl | ⟨j, _, rfl⟩
    · simp [K, A, v]
    · fin_cases j; simp [K, A, v]

/-- **Repaired Claim 11** under `(k : ℝ) / 2 < minPseudoSemidegree G`:
for `1 ≤ s` with `2 * s + 1 < k` and any longest antipath `A : AntipathSeq G (2 * s + 1)`, there
is an arc from `A 0` to `flipPenultSet A` or an arc from `flipSecondSet A` to `A (2s + 1)`. -/
theorem exists_flipEdge_of_antipathSeq_of_lt_minPseudoSemidegree {V : Type*} [Fintype V]
    [DecidableEq V] {G : Digraph V} {k s : ℕ} (hG : G.IsOriented)
    (hpd : (k : ℝ) / 2 < (minPseudoSemidegree G : ℝ)) (hs : 1 ≤ s) (hmk : 2 * s + 1 < k)
    (hlong : HasLongestAntipathOfLength G (2 * s + 1)) (A : AntipathSeq G (2 * s + 1)) :
    (∃ p ∈ flipPenultSet A, G.Adj (A 0) p) ∨
      (∃ y ∈ flipSecondSet A, G.Adj y (A ⟨2 * s + 1, by omega⟩)) := by
  classical
  have hpd_ge : s + 2 ≤ minPseudoSemidegree G := by
    have hle_k : (2 * s + 2 : ℕ) ≤ k := by omega
    have hreal : (s + 1 : ℝ) < (minPseudoSemidegree G : ℝ) := by
      have hcast : ((2 * s + 2 : ℕ) : ℝ) / 2 ≤ (k : ℝ) / 2 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hle_k) (by norm_num)
      have hval : ((2 * s + 2 : ℕ) : ℝ) / 2 = (s + 1 : ℝ) := by push_cast; ring
      linarith
    have hnat : s + 1 < minPseudoSemidegree G := by exact_mod_cast hreal
    omega
  by_contra hno
  push Not at hno
  obtain ⟨hno_P, hno_S⟩ := hno
  let E := antipathEvenSet A
  let O := antipathOddSet A
  have hE_card : E.card = s + 1 := antipathEvenSet_card A
  have hO_card : O.card = s + 1 := antipathOddSet_card A
  have hEO_disj : Disjoint E O := antipathEven_odd_disjoint A
  have hEO_range : ((E ∪ O : Finset V) : Set V) = Set.range A := antipathEven_union_odd A
  have hPS : (flipPenultSet A).card + 1 ≤ (flipSecondSet A).card := by
    let out0 : Finset V := (G.outNeighborSet (A 0)).toFinset
    have hout0_sub : out0 ⊆ E ∪ O := by
      intro w hw
      by_contra hnot
      have hw_range : w ∉ Set.range A := by rwa [← hEO_range, Finset.mem_coe]
      exact hlong.2 (2 * s + 2) (by omega)
        (A.containsSome_succ_of_adj_zero hw_range (by simpa [out0] using hw))
    have hforb_sub : insert (A 0) (flipPenultSet A) ⊆ E :=
      Finset.insert_subset_iff.mpr
        ⟨mem_antipathEvenSet_zero A,
          (flipPenultSet_subset_even_pos hs A).trans (Finset.sdiff_subset)⟩
    have hA0_notP : A 0 ∉ flipPenultSet A := fun h ↦
      (Finset.mem_sdiff.mp (flipPenultSet_subset_even_pos hs A h)).2 (Finset.mem_singleton.mpr rfl)
    have hforb_card : (insert (A 0) (flipPenultSet A)).card = (flipPenultSet A).card + 1 :=
      Finset.card_insert_of_notMem hA0_notP
    have hout0_E_sub : out0 ∩ E ⊆ E \ insert (A 0) (flipPenultSet A) := by
      intro w hw
      rw [Finset.mem_inter] at hw
      rw [Finset.mem_sdiff, Finset.mem_insert]
      refine ⟨hw.2, ?_⟩
      rintro (rfl | hwP)
      · exact hG.isLoopless (A 0) (by simpa [out0] using hw.1)
      · exact hno_P w hwP (by simpa [out0] using hw.1)
    have hout0_E_card : (out0 ∩ E).card ≤ s - (flipPenultSet A).card := by
      have hle := Finset.card_le_card hout0_E_sub
      rw [Finset.card_sdiff_of_subset hforb_sub, hE_card, hforb_card] at hle
      omega
    have hout0_split : out0.card = (out0 ∩ E).card + (out0 ∩ O).card := by
      rw [← Finset.card_union_of_disjoint (hEO_disj.mono inf_le_right inf_le_right)]
      congr 1; ext w
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun hw ↦ (Finset.mem_union.mp (hout0_sub hw)).imp (fun h ↦ ⟨hw, h⟩) (fun h ↦ ⟨hw, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hadj01 : G.Adj (A 0) (A ⟨1, by omega⟩) := A.adj_step ⟨0, by omega⟩
    have hout0_ge : s + 2 ≤ out0.card := by
      have h := le_trans hpd_ge (minPseudoSemidegree_le_outDegree_of_adj hadj01)
      rw [Digraph.outDegree_def, Set.ncard_eq_toFinset_card'] at h
      exact h
    have hP_le : (flipPenultSet A).card ≤ s := by
      have hle := Finset.card_le_card hforb_sub
      rw [hforb_card, hE_card] at hle
      omega
    have hout0_O_ge : (flipPenultSet A).card + 2 ≤ (out0 ∩ O).card := by omega
    let outO_rest : Finset V := (out0 ∩ O) \ {A ⟨1, by omega⟩}
    have houtO_rest_ge : (flipPenultSet A).card + 1 ≤ outO_rest.card := by
      have hle := Finset.card_le_card_sdiff_add_card (s := out0 ∩ O) (t := {A ⟨1, by omega⟩})
      have h1 : ({A ⟨1, by omega⟩} : Finset V).card = 1 := Finset.card_singleton _
      change (out0 ∩ O).card ≤ outO_rest.card + ({A ⟨1, by omega⟩} : Finset V).card at hle
      omega
    let oddFilt : Finset (Fin s) := Finset.univ.filter (fun j : Fin s ↦
      A ⟨2 * (j.val + 1) + 1, by have := j.isLt; omega⟩ ∈ outO_rest)
    have hsub_rest : outO_rest ⊆ oddFilt.image
        (fun j : Fin s ↦ A ⟨2 * (j.val + 1) + 1, by have := j.isLt; omega⟩) := by
      intro w hw
      have hwO : w ∈ O := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw).1).2
      dsimp only [O] at hwO
      rw [antipathOddSet, Finset.mem_image] at hwO
      obtain ⟨i, _, rfl⟩ := hwO
      have hi_pos : 1 ≤ i.val := by
        by_contra hi0
        have hiz : i.val = 0 := by omega
        apply (Finset.mem_sdiff.mp hw).2
        rw [Finset.mem_singleton]
        exact congrArg A (Fin.ext (by change 2 * i.val + 1 = 1; omega))
      refine Finset.mem_image.mpr ⟨⟨i.val - 1, by have := i.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, congrArg A (Fin.ext ?_)⟩
      · have hidx : (⟨2 * (i.val - 1 + 1) + 1, by have := i.isLt; omega⟩ : Fin (2 * s + 2)) =
            ⟨2 * i.val + 1, by have := i.isLt; omega⟩ :=
          Fin.ext (by change 2 * (i.val - 1 + 1) + 1 = 2 * i.val + 1; omega)
        rw [hidx]; exact hw
      · change 2 * (i.val - 1 + 1) + 1 = 2 * i.val + 1; omega
    have hmap_S : oddFilt.image
        (fun j : Fin s ↦ A ⟨2 * j.val + 1, by have := j.isLt; omega⟩) ⊆ flipSecondSet A := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨j, hj, rfl⟩ := hy
      rw [Finset.mem_filter] at hj
      have hj_out : A ⟨2 * (j.val + 1) + 1, by have := j.isLt; omega⟩ ∈ out0 :=
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp hj.2).1).1
      rw [mem_flipSecondSet]
      exact .inr ⟨j, by simpa [out0] using hj_out, rfl⟩
    have hinj_map : Set.InjOn
        (fun j : Fin s ↦ A ⟨2 * j.val + 1, by have := j.isLt; omega⟩)
        (oddFilt : Set (Fin s)) := by
      intro j₁ _ j₂ _ heq
      have hv : 2 * j₁.val + 1 = 2 * j₂.val + 1 := congrArg Fin.val (A.inj heq)
      ext; omega
    have hcard1 : outO_rest.card ≤ oddFilt.card :=
      (Finset.card_le_card hsub_rest).trans Finset.card_image_le
    have hcard2 : oddFilt.card ≤ (flipSecondSet A).card := by
      rw [← Finset.card_image_of_injOn hinj_map]
      exact Finset.card_le_card hmap_S
    omega
  have hSP : (flipSecondSet A).card + 1 ≤ (flipPenultSet A).card := by
    let inLast : Finset V := (G.inNeighborSet (A ⟨2 * s + 1, by omega⟩)).toFinset
    have hinLast_sub : inLast ⊆ E ∪ O := by
      intro w hw
      by_contra hnot
      have hw_range : w ∉ Set.range A := by rwa [← hEO_range, Finset.mem_coe]
      have hodd_not : ¬ Even (2 * s + 1) := by intro ⟨r, hr⟩; omega
      exact hlong.2 (2 * s + 2) (by omega)
        (A.containsSome_succ_of_adj_last hw_range (by simpa [hodd_not, inLast] using hw))
    have hforb_sub : insert (A ⟨2 * s + 1, by omega⟩) (flipSecondSet A) ⊆ O :=
      Finset.insert_subset_iff.mpr
        ⟨mem_antipathOddSet_last A,
          (flipSecondSet_subset_odd_pos hs A).trans (Finset.sdiff_subset)⟩
    have hAlast_notS : A ⟨2 * s + 1, by omega⟩ ∉ flipSecondSet A := fun h ↦
      (Finset.mem_sdiff.mp (flipSecondSet_subset_odd_pos hs A h)).2
        (Finset.mem_singleton.mpr rfl)
    have hforb_card : (insert (A ⟨2 * s + 1, by omega⟩) (flipSecondSet A)).card =
        (flipSecondSet A).card + 1 :=
      Finset.card_insert_of_notMem hAlast_notS
    have hinLast_O_sub : inLast ∩ O ⊆ O \ insert (A ⟨2 * s + 1, by omega⟩) (flipSecondSet A) := by
      intro w hw
      rw [Finset.mem_inter] at hw
      rw [Finset.mem_sdiff, Finset.mem_insert]
      refine ⟨hw.2, ?_⟩
      rintro (heq | hwS)
      · rw [heq] at hw
        exact hG.isLoopless (A ⟨2 * s + 1, by omega⟩) (by simpa [inLast] using hw.1)
      · exact hno_S w hwS (by simpa [inLast] using hw.1)
    have hinLast_O_card : (inLast ∩ O).card ≤ s - (flipSecondSet A).card := by
      have hle := Finset.card_le_card hinLast_O_sub
      rw [Finset.card_sdiff_of_subset hforb_sub, hO_card, hforb_card] at hle
      omega
    have hinLast_split : inLast.card = (inLast ∩ E).card + (inLast ∩ O).card := by
      rw [← Finset.card_union_of_disjoint (hEO_disj.mono inf_le_right inf_le_right)]
      congr 1; ext w
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun hw ↦
          (Finset.mem_union.mp (hinLast_sub hw)).imp (fun h ↦ ⟨hw, h⟩) (fun h ↦ ⟨hw, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hadj_last : G.Adj (A ⟨2 * s, by omega⟩) (A ⟨2 * s + 1, by omega⟩) := by
      have hstep := A.adj_step ⟨2 * s, by omega⟩
      have hpar : (⟨2 * s, by omega⟩ : Fin (2 * s + 1)).val % 2 = 0 := by
        change (2 * s) % 2 = 0; omega
      simp only [hpar, ↓reduceIte] at hstep
      exact hstep
    have hinLast_ge : s + 2 ≤ inLast.card := by
      have h := le_trans hpd_ge (minPseudoSemidegree_le_inDegree_of_adj hadj_last)
      rw [Digraph.inDegree_def, Set.ncard_eq_toFinset_card'] at h
      exact h
    have hS_le : (flipSecondSet A).card ≤ s := by
      have hle := Finset.card_le_card hforb_sub
      rw [hforb_card, hO_card] at hle
      omega
    have hinLast_E_ge : (flipSecondSet A).card + 2 ≤ (inLast ∩ E).card := by omega
    let inE_rest : Finset V := (inLast ∩ E) \ {A ⟨2 * s, by omega⟩}
    have hinE_rest_ge : (flipSecondSet A).card + 1 ≤ inE_rest.card := by
      have hle := Finset.card_le_card_sdiff_add_card (s := inLast ∩ E) (t := {A ⟨2 * s, by omega⟩})
      have h1 : ({A ⟨2 * s, by omega⟩} : Finset V).card = 1 := Finset.card_singleton _
      change (inLast ∩ E).card ≤ inE_rest.card + ({A ⟨2 * s, by omega⟩} : Finset V).card at hle
      omega
    let evenFilt : Finset (Fin s) := Finset.univ.filter (fun j : Fin s ↦
      A ⟨2 * j.val, by have := j.isLt; omega⟩ ∈ inE_rest)
    have hsub_rest : inE_rest ⊆
        evenFilt.image (fun j : Fin s ↦ A ⟨2 * j.val, by have := j.isLt; omega⟩) := by
      intro w hw
      have hwE : w ∈ E := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw).1).2
      dsimp only [E] at hwE
      rw [antipathEvenSet, Finset.mem_image] at hwE
      obtain ⟨i, _, rfl⟩ := hwE
      have hilt : i.val < s := by
        by_contra hge
        have his : i.val = s := by have := i.isLt; omega
        apply (Finset.mem_sdiff.mp hw).2
        rw [Finset.mem_singleton]
        exact congrArg A (Fin.ext (by change 2 * i.val = 2 * s; omega))
      exact Finset.mem_image.mpr ⟨⟨i.val, hilt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
    have hmap_P : evenFilt.image
        (fun j : Fin s ↦ A ⟨2 * j.val + 2, by have := j.isLt; omega⟩) ⊆ flipPenultSet A := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [Finset.mem_filter] at hj
      have hj_in : A ⟨2 * j.val, by have := j.isLt; omega⟩ ∈ inLast :=
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp hj.2).1).1
      rw [mem_flipPenultSet]
      exact .inr ⟨j, by simpa [inLast] using hj_in, rfl⟩
    have hinj_map : Set.InjOn
        (fun j : Fin s ↦ A ⟨2 * j.val + 2, by have := j.isLt; omega⟩)
        (evenFilt : Set (Fin s)) := by
      intro j₁ _ j₂ _ heq
      have hv : 2 * j₁.val + 2 = 2 * j₂.val + 2 := congrArg Fin.val (A.inj heq)
      ext; omega
    have hcard1 : inE_rest.card ≤ evenFilt.card :=
      (Finset.card_le_card hsub_rest).trans Finset.card_image_le
    have hcard2 : evenFilt.card ≤ (flipPenultSet A).card := by
      rw [← Finset.card_image_of_injOn hinj_map]
      exact Finset.card_le_card hmap_P
    omega
  omega

/-- Core one-sided expansion step for Lemma 10: given `1 ≤ s` with `2 * s + 1 < k`,
`(k : ℝ) / 2 < minPseudoSemidegree G`, and `B : AntipathSeq G (2 * s + 1)` with
`G.Adj (B 1) (B (2s + 1))`, either `B 1` already has at least `pd(G) - k / 2` external
in-neighbors, or shifting `B` to `[B 2, ..., B (2s + 1), B 1, w]` gives `B 1` as `v_{2s}` with at
least `pd(G) - k / 2` external out-neighbors. -/
private theorem exists_antipathSeq_of_adj_second_last {V : Type*} [Fintype V]
    {G : Digraph V} {k s : ℕ} (hG : G.IsOriented)
    (hpd : (k : ℝ) / 2 < (minPseudoSemidegree G : ℝ)) (hs : 1 ≤ s) (hmk : 2 * s + 1 < k)
    (B : AntipathSeq G (2 * s + 1))
    (hadj : G.Adj (B ⟨1, by omega⟩) (B ⟨2 * s + 1, by omega⟩)) :
    ∃ A : AntipathSeq G (2 * s + 1),
      ((minPseudoSemidegree G : ℝ) - (k : ℝ) / 2 ≤
        ((G.inNeighborSet (A ⟨1, by omega⟩) \ Set.range A).ncard : ℝ)) ∨
      ((minPseudoSemidegree G : ℝ) - (k : ℝ) / 2 ≤
        ((G.outNeighborSet (A ⟨2 * s, by omega⟩) \ Set.range A).ncard : ℝ)) := by
  classical
  let v₁ : V := B ⟨1, by omega⟩
  have hadj01 : G.Adj (B 0) v₁ := B.adj_step ⟨0, by omega⟩
  have hin_ge : minPseudoSemidegree G ≤ G.inDegree v₁ :=
    minPseudoSemidegree_le_inDegree_of_adj hadj01
  have hout_ge : minPseudoSemidegree G ≤ G.outDegree v₁ :=
    minPseudoSemidegree_le_outDegree_of_adj hadj
  let Vtail : Finset V := (Finset.univ : Finset (Fin (2 * s))).image
    (fun r ↦ B ⟨r.val + 2, by have := r.isLt; omega⟩)
  have hVtail_card : Vtail.card = 2 * s := by
    rw [Finset.card_image_of_injective _ (fun r₁ r₂ heq ↦ by
      have hv : r₁.val + 2 = r₂.val + 2 := congrArg Fin.val (B.inj heq)
      ext; omega), Finset.card_univ, Fintype.card_fin]
  let inN : Finset V := (G.inNeighborSet v₁).toFinset
  let outN : Finset V := (G.outNeighborSet v₁).toFinset
  have hdisj : Disjoint (inN ∩ Vtail) (outN ∩ Vtail) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact hG (by simpa [outN] using (Finset.mem_inter.mp hw2).1)
      (by simpa [inN] using (Finset.mem_inter.mp hw1).1)
  have hsum_tail : (inN ∩ Vtail).card + (outN ∩ Vtail).card ≤ 2 * s := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hVtail_card]
    exact Finset.card_le_card (Finset.union_subset inter_subset_right inter_subset_right)
  have hin_split : inN.card = (inN \ Vtail).card + (inN ∩ Vtail).card := by
    rw [add_comm]; exact (Finset.card_inter_add_card_sdiff inN Vtail).symm
  have hout_split : outN.card = (outN \ Vtail).card + (outN ∩ Vtail).card := by
    rw [add_comm]; exact (Finset.card_inter_add_card_sdiff outN Vtail).symm
  have hin_card : minPseudoSemidegree G ≤ inN.card := by
    rw [Digraph.inDegree_def, Set.ncard_eq_toFinset_card'] at hin_ge; exact hin_ge
  have hout_card : minPseudoSemidegree G ≤ outN.card := by
    rw [Digraph.outDegree_def, Set.ncard_eq_toFinset_card'] at hout_ge; exact hout_ge
  have hsum_ext : 2 * minPseudoSemidegree G ≤ (inN \ Vtail).card + (outN \ Vtail).card + 2 * s := by
    omega
  have hk_real : (2 * s : ℝ) ≤ (k : ℝ) - 2 := by
    have hk2 : 2 * s + 2 ≤ k := by omega
    have hcast : ((2 * s + 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    push_cast at hcast
    linarith
  have hsum_real : 2 * ((minPseudoSemidegree G : ℝ) - (k : ℝ) / 2 + 1) ≤
      ((inN \ Vtail).card : ℝ) + ((outN \ Vtail).card : ℝ) := by
    have hcast : ((2 * minPseudoSemidegree G : ℕ) : ℝ) ≤
        (((inN \ Vtail).card + (outN \ Vtail).card + 2 * s : ℕ) : ℝ) := by
      exact_mod_cast hsum_ext
    push_cast at hcast
    linarith
  by_cases hin_case : (minPseudoSemidegree G : ℝ) - (k : ℝ) / 2 + 1 ≤ ((inN \ Vtail).card : ℝ)
  · refine ⟨B, .inl ?_⟩
    have hsub : (inN \ Vtail) \ {B 0} ⊆ (G.inNeighborSet v₁ \ Set.range B).toFinset := by
      intro w hw
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
      rw [Set.mem_toFinset, Set.mem_sdiff]
      refine ⟨by simpa [inN] using (Finset.mem_sdiff.mp hw.1).1, ?_⟩
      rintro ⟨r, rfl⟩
      rcases eq_or_ne r.val 0 with hr0 | hrpos
      · exact hw.2 (congrArg B (Fin.ext (by exact hr0)))
      · rcases eq_or_ne r.val 1 with hr1 | hr2
        · have hadj_self : G.Adj (B r) v₁ := by simpa [inN] using (Finset.mem_sdiff.mp hw.1).1
          have hBr : B r = v₁ := congrArg B (Fin.ext (by exact hr1))
          rw [hBr] at hadj_self
          exact hG.isLoopless v₁ hadj_self
        · apply (Finset.mem_sdiff.mp hw.1).2
          rw [Finset.mem_image]
          exact ⟨⟨r.val - 2, by have := r.isLt; omega⟩, Finset.mem_univ _,
            congrArg B (Fin.ext (by change r.val - 2 + 2 = r.val; omega))⟩
    have hcard_le : (inN \ Vtail).card ≤ (G.inNeighborSet v₁ \ Set.range B).ncard + 1 := by
      have h1 := Finset.card_le_card hsub
      rw [← Set.ncard_eq_toFinset_card'] at h1
      have h2 := Finset.card_le_card_sdiff_add_card (s := inN \ Vtail) (t := {B 0})
      rw [Finset.card_singleton] at h2
      omega
    have hreal : ((inN \ Vtail).card : ℝ) ≤
        ((G.inNeighborSet v₁ \ Set.range B).ncard : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith
  · have hout_case : (minPseudoSemidegree G : ℝ) - (k : ℝ) / 2 + 1 ≤ ((outN \ Vtail).card : ℝ) := by
      linarith
    have hout_ge2 : 1 < ((outN \ Vtail).card : ℝ) := by linarith
    have hout_ne : (outN \ Vtail).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty, Finset.card_empty] at hout_ge2
      norm_num at hout_ge2
    obtain ⟨w, hw_mem⟩ := hout_ne
    have hw_out : G.Adj v₁ w := by simpa [outN] using (Finset.mem_sdiff.mp hw_mem).1
    have hw_not_tail : w ∉ Vtail := (Finset.mem_sdiff.mp hw_mem).2
    have hw_ne_v1 : v₁ ≠ w := hG.isLoopless.ne_of_adj hw_out
    let g : Fin (2 * s + 2) → V := fun r ↦
      if hr : r.val < 2 * s then B ⟨r.val + 2, by omega⟩
      else if hr2 : r.val = 2 * s then v₁
      else w
    have hg_inj : Injective g := by
      intro r₁ r₂ hr
      dsimp only [g] at hr
      by_cases h1 : r₁.val < 2 * s <;> by_cases h2 : r₂.val < 2 * s
      · rw [dite_eq_left h1, dite_eq_left h2] at hr
        have hv : r₁.val + 2 = r₂.val + 2 := congrArg Fin.val (B.inj hr)
        ext; omega
      · rw [dite_eq_left h1, dite_eq_right h2] at hr
        by_cases h2a : r₂.val = 2 * s
        · rw [dite_eq_left h2a] at hr
          have hv : r₁.val + 2 = 1 := congrArg Fin.val (B.inj hr)
          omega
        · rw [dite_eq_right h2a] at hr
          exfalso; apply hw_not_tail
          rw [← hr, Finset.mem_image]
          exact ⟨⟨r₁.val, h1⟩, Finset.mem_univ _, rfl⟩
      · rw [dite_eq_right h1, dite_eq_left h2] at hr
        by_cases h1a : r₁.val = 2 * s
        · rw [dite_eq_left h1a] at hr
          have hv : 1 = r₂.val + 2 := congrArg Fin.val (B.inj hr)
          omega
        · rw [dite_eq_right h1a] at hr
          exfalso; apply hw_not_tail
          rw [hr, Finset.mem_image]
          exact ⟨⟨r₂.val, h2⟩, Finset.mem_univ _, rfl⟩
      · rw [dite_eq_right h1, dite_eq_right h2] at hr
        by_cases h1a : r₁.val = 2 * s <;> by_cases h2a : r₂.val = 2 * s
        · ext; omega
        · rw [dite_eq_left h1a, dite_eq_right h2a] at hr; exact absurd hr hw_ne_v1
        · rw [dite_eq_right h1a, dite_eq_left h2a] at hr; exact absurd hr.symm hw_ne_v1
        · have := r₁.isLt; have := r₂.isLt; ext; omega
    let B' : AntipathSeq G (2 * s + 1) :=
      { toFun := g
        inj := hg_inj
        adj_step := fun r ↦ by
          by_cases hlt : r.val + 1 < 2 * s
          · have h1 : r.castSucc.val < 2 * s := by simp; omega
            have h2 : r.succ.val < 2 * s := by simp; omega
            dsimp only [g]
            rw [dite_eq_left h1, dite_eq_left h2]
            have hr2 : r.val + 2 < 2 * s + 1 := by omega
            have hstep := B.adj_step ⟨r.val + 2, hr2⟩
            have hc : (⟨r.val + 2, hr2⟩ : Fin (2 * s + 1)).castSucc =
                ⟨r.castSucc.val + 2, by omega⟩ := by ext; simp
            have hs' : (⟨r.val + 2, hr2⟩ : Fin (2 * s + 1)).succ =
                ⟨r.succ.val + 2, by omega⟩ := by ext; simp
            rw [hc, hs'] at hstep
            by_cases hev : r.val % 2 = 0
            · have hev2 : (⟨r.val + 2, hr2⟩ : Fin (2 * s + 1)).val % 2 = 0 := by
                change (r.val + 2) % 2 = 0; omega
              simp only [hev, ↓reduceIte]
              simp only [hev2, ↓reduceIte] at hstep
              exact hstep
            · have hodd2 : ¬ (⟨r.val + 2, hr2⟩ : Fin (2 * s + 1)).val % 2 = 0 := by
                change ¬ (r.val + 2) % 2 = 0; omega
              simp only [hev, ↓reduceIte]
              simp only [hodd2, ↓reduceIte] at hstep
              exact hstep
          · by_cases heq1 : r.val = 2 * s - 1
            · have hodd : ¬ r.val % 2 = 0 := by omega
              have h1 : r.castSucc.val < 2 * s := by simp; omega
              have h2 : ¬ r.succ.val < 2 * s := by simp; omega
              have h2a : r.succ.val = 2 * s := by simp; omega
              simp only [hodd, ↓reduceIte]
              dsimp only [g]
              rw [dite_eq_left h1, dite_eq_right h2, dite_eq_left h2a]
              have hidx : (⟨r.castSucc.val + 2, by omega⟩ : Fin (2 * s + 2)) =
                  ⟨2 * s + 1, by omega⟩ :=
                Fin.ext (by change r.castSucc.val + 2 = 2 * s + 1; simp; omega)
              rw [hidx]
              exact hadj
            · have hr_eq : r.val = 2 * s := by have := r.isLt; omega
              have hev : r.val % 2 = 0 := by omega
              have h1 : ¬ r.castSucc.val < 2 * s := by simp; omega
              have h1a : r.castSucc.val = 2 * s := by simp [hr_eq]
              have h2 : ¬ r.succ.val < 2 * s := by simp; omega
              have h2a : r.succ.val ≠ 2 * s := by simp; omega
              simp only [hev, ↓reduceIte]
              dsimp only [g]
              rw [dite_eq_right h1, dite_eq_left h1a, dite_eq_right h2, dite_eq_right h2a]
              exact hw_out }
    have hB'pen : B' ⟨2 * s, by omega⟩ = v₁ := by
      change g ⟨2 * s, by omega⟩ = v₁
      dsimp only [g]
      have h1 : ¬ (2 * s : ℕ) < 2 * s := Nat.lt_irrefl _
      rw [dite_eq_right h1, dite_eq_left rfl]
    refine ⟨B', .inr ?_⟩
    rw [hB'pen]
    have hsub : (outN \ Vtail) \ {w} ⊆ (G.outNeighborSet v₁ \ Set.range B').toFinset := by
      intro u hu
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hu
      rw [Set.mem_toFinset, Set.mem_sdiff]
      refine ⟨by simpa [outN] using (Finset.mem_sdiff.mp hu.1).1, ?_⟩
      rintro ⟨r, rfl⟩
      dsimp only [B', AntipathSeq.coe_mk, g] at hu
      by_cases h1 : r.val < 2 * s
      · rw [dite_eq_left h1] at hu
        apply (Finset.mem_sdiff.mp hu.1).2
        rw [Finset.mem_image]
        exact ⟨⟨r.val, h1⟩, Finset.mem_univ _, rfl⟩
      · rw [dite_eq_right h1] at hu
        by_cases h2 : r.val = 2 * s
        · rw [dite_eq_left h2] at hu
          have hadj_self : G.Adj v₁ v₁ := by simpa [outN] using (Finset.mem_sdiff.mp hu.1).1
          exact hG.isLoopless v₁ hadj_self
        · rw [dite_eq_right h2] at hu
          exact hu.2 rfl
    have hcard_le : (outN \ Vtail).card ≤ (G.outNeighborSet v₁ \ Set.range B').ncard + 1 := by
      have h1 := Finset.card_le_card hsub
      rw [← Set.ncard_eq_toFinset_card'] at h1
      have h2 := Finset.card_le_card_sdiff_add_card (s := outN \ Vtail) (t := {w})
      rw [Finset.card_singleton] at h2
      omega
    have hreal : ((outN \ Vtail).card : ℝ) ≤
        ((G.outNeighborSet v₁ \ Set.range B').ncard : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith

/-- **Lemma 10**: let `G` be a finite oriented graph with
`(k : ℝ) / 2 ≤ minPseudoSemidegree G` having a longest antipath of length `m < k` (in particular
`k ≥ 1`). Then `G` contains an antipath `A = v_0 v_1 ... v_m` with `v_0 v_1 ∈ E(G)`
(`A : AntipathSeq G m`) such that either `v_1` has at least `minPseudoSemidegree G - k / 2`
in-neighbors outside `V(A)`, or `v_{m-1}` has at least `minPseudoSemidegree G - k / 2`
out-neighbors outside `V(A)`. -/
theorem exists_antipathSeq_inNeighbors_or_outNeighbors_ge {V : Type*} [Fintype V]
    {G : Digraph V} {k m : ℕ} (hG : G.IsOriented)
    (hpd : (k : ℝ) / 2 ≤ (minPseudoSemidegree G : ℝ))
    (hlong : HasLongestAntipathOfLength G m) (hmk : m < k) :
    ∃ (hm1 : 1 ≤ m) (A : AntipathSeq G m),
      ((minPseudoSemidegree G : ℝ) - (k : ℝ) / 2 ≤
        ((G.inNeighborSet (A ⟨1, by omega⟩) \ Set.range A).ncard : ℝ)) ∨
      ((minPseudoSemidegree G : ℝ) - (k : ℝ) / 2 ≤
        ((G.outNeighborSet (A ⟨m - 1, by omega⟩) \ Set.range A).ncard : ℝ)) := by
  classical
  have hm_odd : Odd m := odd_length_of_hasLongestAntipathOfLength hG hpd hlong hmk
  obtain ⟨s, rfl⟩ := hm_odd
  by_cases hpd_eq : (minPseudoSemidegree G : ℝ) = (k : ℝ) / 2
  · obtain ⟨A⟩ := exists_antipathSeq_of_containsSome_odd ⟨s, rfl⟩ hlong.1
    refine ⟨by omega, A, .inl ?_⟩
    rw [hpd_eq, sub_self]
    positivity
  · have hpd_lt : (k : ℝ) / 2 < (minPseudoSemidegree G : ℝ) := lt_of_le_of_ne hpd (Ne.symm hpd_eq)
    have hs : 1 ≤ s := by
      by_contra hs0
      have hs_eq : s = 0 := by omega
      subst hs_eq
      have hk2 : 2 ≤ k := by omega
      have h1_lt : (1 : ℝ) < (minPseudoSemidegree G : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) / 2 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          linarith
        linarith
      have h2_le : 2 ≤ minPseudoSemidegree G := by
        have : 1 < minPseudoSemidegree G := by exact_mod_cast h1_lt
        omega
      obtain ⟨A⟩ := exists_antipathSeq_of_containsSome_odd ⟨0, rfl⟩ hlong.1
      have hadj01 : G.Adj (A 0) (A ⟨1, by omega⟩) := A.adj_step ⟨0, by omega⟩
      have hout_ge : 2 ≤ G.outDegree (A 0) :=
        le_trans h2_le (minPseudoSemidegree_le_outDegree_of_adj hadj01)
      rw [Digraph.outDegree_def, Set.ncard_eq_toFinset_card'] at hout_ge
      have hnot : ¬ (G.outNeighborSet (A 0)).toFinset ⊆ {A ⟨1, by omega⟩} := by
        intro hsub
        have hle := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hle
        omega
      rw [Finset.not_subset] at hnot
      obtain ⟨w, hw_out, hw_not⟩ := hnot
      have hw_adj : G.Adj (A 0) w := by simpa using hw_out
      have hw_range : w ∉ Set.range A := by
        rintro ⟨r, rfl⟩
        fin_cases r
        · exact hG.isLoopless (A 0) hw_adj
        · exact hw_not (Finset.mem_singleton.mpr rfl)
      exact hlong.2 2 (by omega)
        (A.containsSome_succ_of_adj_zero hw_range hw_adj)
    obtain ⟨A⟩ := exists_antipathSeq_of_containsSome_odd ⟨s, rfl⟩ hlong.1
    rcases exists_flipEdge_of_antipathSeq_of_lt_minPseudoSemidegree
        hG hpd_lt hs hmk hlong A with ⟨p, hp, hadjP⟩ | ⟨y, hy, hadjS⟩
    · obtain ⟨C, _, hC0, hCpen⟩ := flipPenultSet_exists_seq A hp
      have hadj_zero : G.Adj (C 0) (C ⟨2 * s, by omega⟩) := by
        rw [hC0, hCpen]; exact hadjP
      let B : AntipathSeq G.reverse (2 * s + 1) := C.reverseSeqOfOdd ⟨s, rfl⟩
      have hB1 : B ⟨1, by omega⟩ = C ⟨2 * s, by omega⟩ := by
        change C (⟨1, by omega⟩ : Fin (2 * s + 2)).rev = C ⟨2 * s, by omega⟩
        exact congrArg C (Fin.ext (by
          rw [Fin.val_rev]
          have h1 : (⟨1, by omega⟩ : Fin (2 * s + 2)).val = 1 := rfl
          have h2s : (⟨2 * s, by omega⟩ : Fin (2 * s + 2)).val = 2 * s := rfl
          rw [h1, h2s]; omega))
      have hBlast : B ⟨2 * s + 1, by omega⟩ = C 0 := by
        change C (⟨2 * s + 1, by omega⟩ : Fin (2 * s + 2)).rev = C 0
        exact congrArg C (Fin.ext (by
          rw [Fin.val_rev]
          have h0 : (0 : Fin (2 * s + 2)).val = 0 := rfl
          have h2s1 : (⟨2 * s + 1, by omega⟩ : Fin (2 * s + 2)).val = 2 * s + 1 := rfl
          rw [h0, h2s1]; omega))
      have hadj_rev : G.reverse.Adj (B ⟨1, by omega⟩) (B ⟨2 * s + 1, by omega⟩) := by
        rw [hB1, hBlast]; exact hadj_zero
      have hpd_rev : (k : ℝ) / 2 < (minPseudoSemidegree G.reverse : ℝ) := by
        simpa [minPseudoSemidegree_reverse] using hpd_lt
      obtain ⟨B', hB'⟩ := exists_antipathSeq_of_adj_second_last
        (Digraph.isOriented_reverse_iff.mpr hG) hpd_rev hs hmk B hadj_rev
      let A' : AntipathSeq G (2 * s + 1) := B'.reverseSeqOfOdd ⟨s, rfl⟩
      have hrange' : Set.range A' = Set.range B' :=
        AntipathSeq.range_reverseSeqOfOdd ⟨s, rfl⟩ B'
      have hA'last : A' ⟨2 * s + 1 - 1, by omega⟩ = B' ⟨1, by omega⟩ := by
        change B' (⟨2 * s + 1 - 1, by omega⟩ : Fin (2 * s + 2)).rev = B' ⟨1, by omega⟩
        exact congrArg B' (Fin.ext (by
          rw [Fin.val_rev]
          have h1 : (⟨1, by omega⟩ : Fin (2 * s + 2)).val = 1 := rfl
          have h2s : (⟨2 * s + 1 - 1, by omega⟩ : Fin (2 * s + 2)).val = 2 * s := rfl
          rw [h1, h2s]; omega))
      have hA'1 : A' ⟨1, by omega⟩ = B' ⟨2 * s, by omega⟩ := by
        change B' (⟨1, by omega⟩ : Fin (2 * s + 2)).rev = B' ⟨2 * s, by omega⟩
        exact congrArg B' (Fin.ext (by
          rw [Fin.val_rev]
          have h1 : (⟨1, by omega⟩ : Fin (2 * s + 2)).val = 1 := rfl
          have h2s : (⟨2 * s, by omega⟩ : Fin (2 * s + 2)).val = 2 * s := rfl
          rw [h1, h2s]; omega))
      rw [minPseudoSemidegree_reverse] at hB'
      rcases hB' with h1 | h2
      · refine ⟨by omega, A', .inr ?_⟩
        rw [hA'last, hrange']
        simpa [Digraph.outNeighborSet_reverse] using h1
      · refine ⟨by omega, A', .inl ?_⟩
        rw [hA'1, hrange']
        simpa [Digraph.inNeighborSet_reverse] using h2
    · obtain ⟨B, _, hB1, hBlast⟩ := flipSecondSet_exists_seq A hy
      have hadj_B : G.Adj (B ⟨1, by omega⟩) (B ⟨2 * s + 1, by omega⟩) := by
        rw [hB1, hBlast]; exact hadjS
      obtain ⟨B', hB'⟩ := exists_antipathSeq_of_adj_second_last hG hpd_lt hs hmk B hadj_B
      refine ⟨by omega, B', ?_⟩
      rcases hB' with h1 | h2
      · exact .inl h1
      · right
        have hidx : (⟨2 * s + 1 - 1, by omega⟩ : Fin (2 * s + 2)) = ⟨2 * s, by omega⟩ :=
          Fin.ext (by change 2 * s + 1 - 1 = 2 * s; omega)
        rwa [hidx]

end EndpointExpansion

end Papers.arxiv_2506_11866
