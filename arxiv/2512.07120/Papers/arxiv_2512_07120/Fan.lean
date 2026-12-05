module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Allagan, G. Morgan, S. Langley, R.
   Lopez-Bonilla, V. Deriglazov, "Chromatic Feature Vectors for 2-Trees: Exact Formulas for
   Partition Enumeration with Network Applications", arXiv:2512.07120,
   https://arxiv.org/abs/2512.07120. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07120.Combinatorics
public import Papers.arxiv_2512_07120.Defs
public import Papers.arxiv_2512_07120.PathIndep
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fan Graphs: Conceptual Formula, Explicit Expansion, and Bell Sum (`arXiv:2512.07120`, Section 5)

This module proves Theorem 2 (`thm:fan`, `main.tex:236–248`), Proposition (`prop:fan_refined`,
`main.tex:272–279`), and the Total Partition Count Proposition (`main.tex:285–299`) for fan
graphs $\Phi_n$.

## Main definitions

* `apexFriends`: the set of path vertices sharing the apex part in a partition of `fanGraph n`.

## Main results

* `bichromaticPartitionCount_fanGraph`: Theorem 2 (`thm:fan`, `main.tex:236–248`), proved for
  all `n ≥ 3` (generalizing `n ≥ 4`).
* `bichromaticPartitionCount_fanGraph_eq_sum`: Proposition (`prop:fan_refined`,
  `main.tex:272–279`), proving $r_k(\Phi_n) = \sum_{t=k-1}^{n-1} a_{n-1,t} S(t, k - 1)$.
* `sum_bichromaticPartitionCount_fanGraph_eq_bell`: Total Partition Count (`main.tex:285–299`),
  proving $\sum_{k=2}^{n-1} r_k(\Phi_n) = \sum_{t=1}^{n-1} a_{n-1,t} B_t$.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2512_07120

/-! ### 3. Theorem 2: Conceptual Formula for Fan Graphs via Independent Sets -/

section FanTheorem

/-- A partition `P` of `fanGraph n` satisfies the bichromatic triangle constraint iff every
triangle `(none, some i, some (i + 1))` uses exactly two parts. -/
theorem isBichromaticTrianglePartition_fanGraph_iff (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Option (Fin (n - 1))))) :
    IsBichromaticTrianglePartition (fanGraph n) P ↔
      ∀ (i : Fin (n - 1)) (h : i.1 + 1 < n - 1),
        IsBichromaticTriple (P.part none) (P.part (some i)) (P.part (some ⟨i.1 + 1, h⟩)) := by
  rw [isBichromaticTrianglePartition_iff]
  constructor
  · intro h i hlt
    exact h (by simp : (fanGraph n).Adj none (some i))
      (by simp : (fanGraph n).Adj none (some ⟨i.1 + 1, hlt⟩))
      (by simp [pathGraph_adj] : (fanGraph n).Adj (some i) (some ⟨i.1 + 1, hlt⟩))
  · intro h u v w huv huw hvw
    cases u with
    | none =>
      cases v with
      | none => exact False.elim (fanGraph_adj.mp huv)
      | some i =>
        cases w with
        | none => exact False.elim (fanGraph_adj.mp huw)
        | some j =>
          have hpath : (SimpleGraph.pathGraph (n - 1)).Adj i j := fanGraph_adj.mp hvw
          rw [pathGraph_adj] at hpath
          rcases hpath with h1 | h2
          · have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h1.symm
            exact hj ▸ h i (by omega)
          · have hi : i = ⟨j.1 + 1, by omega⟩ := Fin.ext h2.symm
            exact isBichromaticTriple_symm23 (hi ▸ h j (by omega))
    | some i =>
      cases v with
      | none =>
        cases w with
        | none => exact False.elim (fanGraph_adj.mp hvw)
        | some j =>
          have hpath : (SimpleGraph.pathGraph (n - 1)).Adj i j := fanGraph_adj.mp huw
          rw [pathGraph_adj] at hpath
          rcases hpath with h1 | h2
          · have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h1.symm
            exact isBichromaticTriple_symm12 (hj ▸ h i (by omega))
          · have hi : i = ⟨j.1 + 1, by omega⟩ := Fin.ext h2.symm
            exact isBichromaticTriple_symm12 (isBichromaticTriple_symm23 (hi ▸ h j (by omega)))
      | some j =>
        cases w with
        | none =>
          have hpath : (SimpleGraph.pathGraph (n - 1)).Adj i j := fanGraph_adj.mp huv
          rw [pathGraph_adj] at hpath
          rcases hpath with h1 | h2
          · have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h1.symm
            exact isBichromaticTriple_symm23 (isBichromaticTriple_symm12 (hj ▸ h i (by omega)))
          · have hi : i = ⟨j.1 + 1, by omega⟩ := Fin.ext h2.symm
            exact isBichromaticTriple_symm23 (isBichromaticTriple_symm12
              (isBichromaticTriple_symm23 (hi ▸ h j (by omega))))
        | some l =>
          exfalso
          have h1 : (SimpleGraph.pathGraph (n - 1)).Adj i j := fanGraph_adj.mp huv
          have h2 : (SimpleGraph.pathGraph (n - 1)).Adj i l := fanGraph_adj.mp huw
          have h3 : (SimpleGraph.pathGraph (n - 1)).Adj j l := fanGraph_adj.mp hvw
          rw [pathGraph_adj] at h1 h2 h3
          omega

/-- The set of path vertices sharing the apex's part in a partition of `fanGraph n`. -/
def apexFriends (n : ℕ) (P : Finpartition (Finset.univ : Finset (Option (Fin (n - 1))))) :
    Finset (Fin (n - 1)) :=
  Finset.univ.filter fun i : Fin (n - 1) ↦ P.part (some i) = P.part none

private lemma fan_bichromatic_iff_indep_and_const {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Option (Fin (n - 1))))) :
    IsBichromaticTrianglePartition (fanGraph n) P ↔
      IsPathIndepSet (n - 1) (apexFriends n P) ∧
        ∀ (i j : Fin (n - 1)), sameComplBlock (n - 1) (apexFriends n P) i j →
          P.part (some i) = P.part (some j) := by
  rw [isBichromaticTrianglePartition_fanGraph_iff]
  constructor
  · intro h
    have hind : IsPathIndepSet (n - 1) (apexFriends n P) := by
      rw [isPathIndepSet_iff]
      intro i hi hlt hnext
      have hi' : P.part (some i) = P.part none := (Finset.mem_filter.mp hi).2
      have hn' : P.part (some ⟨i.1 + 1, hlt⟩) = P.part none := (Finset.mem_filter.mp hnext).2
      rcases isBichromaticTriple_iff.mp (h i hlt) with ⟨_, hne⟩ | ⟨_, hne⟩ | ⟨_, hne⟩
      · exact hne hn'.symm
      · exact hne hi'.symm
      · exact hne (hi'.trans rfl)
    have hstep : ∀ (i : Fin (n - 1)) (hlt : i.1 + 1 < n - 1),
        i ∉ apexFriends n P → (⟨i.1 + 1, hlt⟩ : Fin (n - 1)) ∉ apexFriends n P →
        P.part (some i) = P.part (some ⟨i.1 + 1, hlt⟩) := by
      intro i hlt hi hn
      have hi' : P.part (some i) ≠ P.part none := by
        simpa [apexFriends] using hi
      have hn' : P.part (some ⟨i.1 + 1, hlt⟩) ≠ P.part none := by
        simpa [apexFriends] using hn
      rcases isBichromaticTriple_iff.mp (h i hlt) with ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
      · exact (hi' heq.symm).elim
      · exact (hn' heq.symm).elim
      · exact heq
    have hle_eq : ∀ (d : ℕ) (i j : Fin (n - 1)),
        i.1 ≤ j.1 → j.1 - i.1 = d → sameComplBlock (n - 1) (apexFriends n P) i j →
        P.part (some i) = P.part (some j) := by
      intro d
      induction d with
      | zero =>
        intro i j hle hdiff _
        have : i = j := Fin.ext (by omega)
        rw [this]
      | succ d ih =>
        intro i j hle hdiff hsame
        have hsame'0 := sameComplBlock_iff.mp hsame
        let j' : Fin (n - 1) := ⟨j.1 - 1, by omega⟩
        have hj'_not : j' ∉ apexFriends n P :=
          hsame'0.2.2 j' (by dsimp only [j']; omega) (by dsimp only [j']; omega)
        have hsame' : sameComplBlock (n - 1) (apexFriends n P) i j' :=
          sameComplBlock_iff.mpr ⟨hsame'0.1, hj'_not, fun k hk1 hk2 ↦
            hsame'0.2.2 k (by dsimp only [j'] at hk1; omega) (by dsimp only [j'] at hk2; omega)⟩
        have h1 : P.part (some i) = P.part (some j') :=
          ih i j' (by dsimp only [j']; omega) (by dsimp only [j']; omega) hsame'
        have hj_eq : j = ⟨j'.1 + 1, by dsimp only [j']; omega⟩ :=
          Fin.ext (by dsimp only [j']; omega)
        have h2 : P.part (some j') = P.part (some j) := by
          have := hstep j' (by dsimp only [j']; omega) hj'_not (hj_eq ▸ hsame'0.2.1)
          rwa [← hj_eq] at this
        exact h1.trans h2
    refine ⟨hind, fun i j hsame ↦ ?_⟩
    rcases le_total i.1 j.1 with hij | hji
    · exact hle_eq (j.1 - i.1) i j hij rfl hsame
    · exact (hle_eq (i.1 - j.1) j i hji rfl (sameComplBlock_symm hsame)).symm
  · rintro ⟨hind, hconst⟩ i hlt
    rw [isBichromaticTriple_iff]
    by_cases hi : i ∈ apexFriends n P
    · have hi' : P.part (some i) = P.part none := (Finset.mem_filter.mp hi).2
      have hnext : (⟨i.1 + 1, hlt⟩ : Fin (n - 1)) ∉ apexFriends n P :=
        isPathIndepSet_iff.mp hind i hi hlt
      have hn' : P.part (some ⟨i.1 + 1, hlt⟩) ≠ P.part none := by
        simpa [apexFriends] using hnext
      exact Or.inl ⟨hi'.symm, hn'.symm⟩
    · have hi' : P.part (some i) ≠ P.part none := by
        simpa [apexFriends] using hi
      by_cases hnext : (⟨i.1 + 1, hlt⟩ : Fin (n - 1)) ∈ apexFriends n P
      · have hn' : P.part (some ⟨i.1 + 1, hlt⟩) = P.part none := (Finset.mem_filter.mp hnext).2
        exact Or.inr (Or.inl ⟨hn'.symm, hi'.symm⟩)
      · have hsame : sameComplBlock (n - 1) (apexFriends n P) i ⟨i.1 + 1, hlt⟩ := by
          refine sameComplBlock_iff.mpr ⟨hi, hnext, fun k hk1 hk2 ↦ ?_⟩
          have hk : k = i ∨ k = ⟨i.1 + 1, hlt⟩ := by
            dsimp only at hk1 hk2
            rcases (by omega : k.1 = i.1 ∨ k.1 = i.1 + 1) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          rcases hk with rfl | rfl
          · exact hi
          · exact hnext
        exact Or.inr (Or.inr ⟨hconst i ⟨i.1 + 1, hlt⟩ hsame, hi'⟩)

private def someEmb (m : ℕ) : Fin m ↪ Option (Fin m) :=
  ⟨Option.some, Option.some_injective _⟩

/-- Lift a part `B ⊆ complBlockStarts (n - 1) S` to the union of its full contiguous blocks
in `Option (Fin (n - 1))`. -/
private def liftBlockPart {n : ℕ} (S : Finset (Fin (n - 1)))
    (B : Finset (Fin (n - 1))) : Finset (Option (Fin (n - 1))) :=
  (Finset.univ.filter fun i : Fin (n - 1) ↦
    if hi : i ∉ S then blockStartOf (n - 1) S i hi ∈ B else False).map (someEmb (n - 1))

private lemma mem_liftBlockPart_iff {n : ℕ} {S B : Finset (Fin (n - 1))}
    {x : Option (Fin (n - 1))} :
    x ∈ liftBlockPart S B ↔ ∃ (i : Fin (n - 1)) (hi : i ∉ S),
      blockStartOf (n - 1) S i hi ∈ B ∧ some i = x := by
  simp only [liftBlockPart, someEmb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨i, hi, rfl⟩
    split_ifs at hi with h
    exact ⟨i, h, hi, rfl⟩
  · rintro ⟨i, hi, hB, rfl⟩
    exact ⟨i, by simp [hi, hB], rfl⟩

private def fanPartitionOfBlocks {n : ℕ} (S : Finset (Fin (n - 1)))
    (Q : Finpartition (complBlockStarts (n - 1) S)) :
    Finpartition (Finset.univ : Finset (Option (Fin (n - 1)))) where
  parts := insert (insert none (S.map (someEmb (n - 1)))) (Q.parts.image (liftBlockPart S))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro x hx y hy hne
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
      Finset.mem_image] at hx hy
    rcases hx with rfl | ⟨Ba, hBa, rfl⟩ <;> rcases hy with rfl | ⟨Bb, hBb, rfl⟩
    · exact (hne rfl).elim
    · dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_insert, Finset.mem_map, someEmb, Function.Embedding.coeFn_mk] at hz1
      obtain ⟨i, hi, _, rfl⟩ := mem_liftBlockPart_iff.mp hz2
      rcases hz1 with h | ⟨j, hj, hji⟩
      · simp at h
      · exact hi (Option.some.inj hji ▸ hj)
    · dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_right]
      intro z hz1 hz2
      simp only [Finset.mem_insert, Finset.mem_map, someEmb, Function.Embedding.coeFn_mk] at hz1
      obtain ⟨i, hi, _, rfl⟩ := mem_liftBlockPart_iff.mp hz2
      rcases hz1 with h | ⟨j, hj, hji⟩
      · simp at h
      · exact hi (Option.some.inj hji ▸ hj)
    · have hBne : Ba ≠ Bb := fun h ↦ hne (by subst h; rfl)
      dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨i, hi, hiA, rfl⟩ := mem_liftBlockPart_iff.mp hz1
      obtain ⟨j, hj, hjB, hji⟩ := mem_liftBlockPart_iff.mp hz2
      have hEq : j = i := Option.some.inj hji
      subst hEq
      exact Finset.disjoint_left.mp (Q.disjoint hBa hBb hBne) hiA hjB
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      iff_true]
    cases x with
    | none => exact ⟨insert none (S.map (someEmb (n - 1))), Or.inl rfl, Finset.mem_insert_self _ _⟩
    | some i =>
      by_cases hi : i ∈ S
      · exact ⟨insert none (S.map (someEmb (n - 1))), Or.inl rfl,
          Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩)⟩
      · let l := blockStartOf (n - 1) S i hi
        have hl : l ∈ complBlockStarts (n - 1) S := blockStartOf_mem_complBlockStarts hi
        refine ⟨liftBlockPart S (Q.part l),
          Or.inr ⟨Q.part l, Q.part_mem.mpr hl, rfl⟩, ?_⟩
        exact mem_liftBlockPart_iff.mpr ⟨i, hi, Q.mem_part hl, rfl⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_image, not_or,
      not_exists, not_and]
    refine ⟨(Finset.insert_ne_empty _ _).symm, fun B hB h0 ↦ ?_⟩
    obtain ⟨l, hlB⟩ := Q.nonempty_of_mem_parts hB
    have hl : l ∈ complBlockStarts (n - 1) S := Q.le hB hlB
    have hl_not : l ∉ S := (mem_complBlockStarts_iff.mp hl).1
    have hmem : some l ∈ liftBlockPart S B :=
      mem_liftBlockPart_iff.mpr ⟨l, hl_not, by rwa [blockStartOf_eq_self hl], rfl⟩
    exact Finset.notMem_empty _ (h0 ▸ hmem)

private lemma fanPartitionOfBlocks_parts {n : ℕ} (S : Finset (Fin (n - 1)))
    (Q : Finpartition (complBlockStarts (n - 1) S)) :
    (fanPartitionOfBlocks S Q).parts =
      insert (insert none (S.map (someEmb (n - 1)))) (Q.parts.image (liftBlockPart S)) := rfl

/-- In a bichromatic triangle partition `P` of `fanGraph n`, two consecutive path vertices `i` and
`i + 1` lie in the same part iff neither belongs to `apexFriends n P`. -/
theorem fanGraph_part_adj_eq_iff {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Option (Fin (n - 1))))}
    (hP : IsBichromaticTrianglePartition (fanGraph n) P) (i : Fin (n - 1))
    (hlt : i.1 + 1 < n - 1) :
    P.part (some i) = P.part (some ⟨i.1 + 1, hlt⟩) ↔
      i ∉ apexFriends n P ∧ (⟨i.1 + 1, hlt⟩ : Fin (n - 1)) ∉ apexFriends n P := by
  have ⟨hind, hconst⟩ := (fan_bichromatic_iff_indep_and_const P).mp hP
  constructor
  · intro heq
    refine ⟨fun hi ↦ ?_, fun hn ↦ ?_⟩
    · have hi' : P.part (some i) = P.part none := (Finset.mem_filter.mp hi).2
      have hnext : (⟨i.1 + 1, hlt⟩ : Fin (n - 1)) ∉ apexFriends n P :=
        isPathIndepSet_iff.mp hind i hi hlt
      exact hnext (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm.trans hi'⟩)
    · have hn' : P.part (some ⟨i.1 + 1, hlt⟩) = P.part none := (Finset.mem_filter.mp hn).2
      have hi : i ∈ apexFriends n P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hn'⟩
      exact isPathIndepSet_iff.mp hind i hi hlt hn
  · rintro ⟨hi, hn⟩
    refine hconst i ⟨i.1 + 1, hlt⟩ (sameComplBlock_iff.mpr ⟨hi, hn, fun k hk1 hk2 ↦ ?_⟩)
    dsimp only at hk1 hk2
    rcases (by omega : k.1 = i.1 ∨ k.1 = i.1 + 1) with h | h
    · exact (Fin.ext h : k = i) ▸ hi
    · exact (Fin.ext h : k = ⟨i.1 + 1, hlt⟩) ▸ hn

/-- Refined counting formula for fan graphs $\Phi_n$ restricted to any predicate `ψ` on
`apexFriends n P`: for all `n` and `2 ≤ k`, partitions with `k` parts whose `apexFriends` satisfy
`ψ` are counted by `∑ S indep. with ψ S, S(t(S), k - 1)`. -/
theorem card_bichromaticPartitions_fanGraph_filter_friends {n k : ℕ} (hk : 2 ≤ k)
    (ψ : Finset (Fin (n - 1)) → Prop) [DecidablePred ψ]
    [DecidablePred fun P : Finpartition (Finset.univ : Finset (Option (Fin (n - 1)))) ↦
      IsBichromaticTrianglePartition (fanGraph n) P ∧ P.parts.card = k ∧ ψ (apexFriends n P)] :
    #{P : Finpartition (Finset.univ : Finset (Option (Fin (n - 1)))) |
        IsBichromaticTrianglePartition (fanGraph n) P ∧ P.parts.card = k ∧ ψ (apexFriends n P)} =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (n - 1)))).filter
          (fun S ↦ IsPathIndepSet (n - 1) S ∧ ψ S),
        (complBlockCount (n - 1) S).stirlingSecond (k - 1) := by
  let All :=
    (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Option (Fin (n - 1)))))).filter
      fun P ↦ IsBichromaticTrianglePartition (fanGraph n) P ∧ P.parts.card = k ∧
        ψ (apexFriends n P)
  let Indep := (Finset.univ : Finset (Finset (Fin (n - 1)))).filter
    fun S ↦ IsPathIndepSet (n - 1) S ∧ ψ S
  have hmaps : ∀ P ∈ All, apexFriends n P ∈ Indep := by
    intro P hP
    obtain ⟨hBichrom, _, hψ⟩ := (Finset.mem_filter.mp hP).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((fan_bichromatic_iff_indep_and_const P).mp hBichrom).1, hψ⟩
  change All.card = ∑ S ∈ Indep, (complBlockCount (n - 1) S).stirlingSecond (k - 1)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have ⟨hSi, hSψ⟩ := (Finset.mem_filter.mp hS).2
  rw [complBlockCount_eq_card_starts,
    ← card_finpartition_parts_eq (complBlockStarts (n - 1) S) (k - 1)]
  symm
  have hlift_inj : ∀ B₁ B₂ : Finset (Fin (n - 1)),
      B₁ ⊆ complBlockStarts (n - 1) S → B₂ ⊆ complBlockStarts (n - 1) S →
      liftBlockPart S B₁ = liftBlockPart S B₂ → B₁ = B₂ := by
    intro B₁ B₂ h1 h2 heq
    ext l
    constructor <;> intro hl
    · have hlS := h1 hl
      have hl_not : l ∉ S := (mem_complBlockStarts_iff.mp hlS).1
      have hmem : some l ∈ liftBlockPart S B₁ :=
        mem_liftBlockPart_iff.mpr ⟨l, hl_not, by rwa [blockStartOf_eq_self hlS], rfl⟩
      rw [heq] at hmem
      obtain ⟨j, hj, hjB, hjl⟩ := mem_liftBlockPart_iff.mp hmem
      have hEq : j = l := Option.some.inj hjl
      subst hEq
      rwa [blockStartOf_eq_self hlS] at hjB
    · have hlS := h2 hl
      have hl_not : l ∉ S := (mem_complBlockStarts_iff.mp hlS).1
      have hmem : some l ∈ liftBlockPart S B₂ :=
        mem_liftBlockPart_iff.mpr ⟨l, hl_not, by rwa [blockStartOf_eq_self hlS], rfl⟩
      rw [← heq] at hmem
      obtain ⟨j, hj, hjB, hjl⟩ := mem_liftBlockPart_iff.mp hmem
      have hEq : j = l := Option.some.inj hjl
      subst hEq
      rwa [blockStartOf_eq_self hlS] at hjB
  refine Finset.card_bij (fun Q _ ↦ fanPartitionOfBlocks S Q) ?_ ?_ ?_
  · intro Q hQ
    have hcardQ : Q.parts.card = k - 1 := (Finset.mem_filter.mp hQ).2
    have hnot : insert none (S.map (someEmb (n - 1))) ∉ Q.parts.image (liftBlockPart S) := by
      intro hmem
      obtain ⟨B, _, hB⟩ := Finset.mem_image.mp hmem
      have hnone : none ∈ liftBlockPart S B := hB ▸ Finset.mem_insert_self _ _
      obtain ⟨_, _, _, hnone'⟩ := mem_liftBlockPart_iff.mp hnone
      simp at hnone'
    have hpa : (fanPartitionOfBlocks S Q).part none = insert none (S.map (someEmb (n - 1))) :=
      (fanPartitionOfBlocks S Q).part_eq_of_mem (Finset.mem_insert_self _ _)
        (Finset.mem_insert_self _ _)
    have hfriends : apexFriends n (fanPartitionOfBlocks S Q) = S := by
      ext i
      simp only [apexFriends, Finset.mem_filter, Finset.mem_univ, true_and, hpa]
      constructor
      · intro h
        have hi : some i ∈ insert none (S.map (someEmb (n - 1))) :=
          h ▸ (fanPartitionOfBlocks S Q).mem_part (Finset.mem_univ _)
        simpa [someEmb] using hi
      · intro hi
        exact (fanPartitionOfBlocks S Q).part_eq_of_mem (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
    have hpart_compl : ∀ (i : Fin (n - 1)) (hi : i ∉ S),
        (fanPartitionOfBlocks S Q).part (some i) =
          liftBlockPart S (Q.part (blockStartOf (n - 1) S i hi)) := by
      intro i hi
      let l := blockStartOf (n - 1) S i hi
      have hl : l ∈ complBlockStarts (n - 1) S := blockStartOf_mem_complBlockStarts hi
      refine (fanPartitionOfBlocks S Q).part_eq_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Q.part_mem.mpr hl))) ?_
      exact mem_liftBlockPart_iff.mpr ⟨i, hi, Q.mem_part hl, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, hfriends.symm ▸ hSψ⟩, hfriends⟩
    · rw [fan_bichromatic_iff_indep_and_const, hfriends]
      refine ⟨hSi, fun i j hsame ↦ ?_⟩
      have hs := sameComplBlock_iff.mp hsame
      rw [hpart_compl i hs.1, hpart_compl j hs.2.1,
        (blockStartOf_eq_iff hs.1 hs.2.1).mpr hsame]
    · rw [fanPartitionOfBlocks_parts, Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injOn (fun B₁ hB₁ B₂ hB₂ heq ↦
          hlift_inj B₁ B₂ (Q.le hB₁) (Q.le hB₂) heq), hcardQ]
      omega
  · intro Q₁ _ Q₂ _ heq
    have hparts := congrArg Finpartition.parts heq
    have hnot (Q : Finpartition (complBlockStarts (n - 1) S)) :
        insert none (S.map (someEmb (n - 1))) ∉ Q.parts.image (liftBlockPart S) := by
      intro hmem
      obtain ⟨B, _, hB⟩ := Finset.mem_image.mp hmem
      have hnone : none ∈ liftBlockPart S B := hB ▸ Finset.mem_insert_self _ _
      obtain ⟨_, _, _, hnone'⟩ := mem_liftBlockPart_iff.mp hnone
      simp at hnone'
    have her : Q₁.parts.image (liftBlockPart S) = Q₂.parts.image (liftBlockPart S) := by
      have := congrArg (fun u ↦ u.erase (insert none (S.map (someEmb (n - 1))))) hparts
      simpa [fanPartitionOfBlocks_parts, Finset.erase_insert (hnot Q₁),
        Finset.erase_insert (hnot Q₂)] using this
    ext B
    constructor <;> intro hB
    · have hmem : liftBlockPart S B ∈ Q₂.parts.image (liftBlockPart S) :=
        her ▸ Finset.mem_image_of_mem _ hB
      obtain ⟨B', hB', hEq⟩ := Finset.mem_image.mp hmem
      have := hlift_inj B' B (Q₂.le hB') (Q₁.le hB) hEq
      exact this ▸ hB'
    · have hmem : liftBlockPart S B ∈ Q₁.parts.image (liftBlockPart S) :=
        her.symm ▸ Finset.mem_image_of_mem _ hB
      obtain ⟨B', hB', hEq⟩ := Finset.mem_image.mp hmem
      have := hlift_inj B' B (Q₁.le hB') (Q₂.le hB) hEq
      exact this ▸ hB'
  · intro P hP
    obtain ⟨hPAll, hfriends⟩ := Finset.mem_filter.mp hP
    obtain ⟨_, hBichrom, hcardP, _⟩ := Finset.mem_filter.mp hPAll
    have ⟨_, hconst⟩ := (fan_bichromatic_iff_indep_and_const P).mp hBichrom
    rw [hfriends] at hconst
    have hpa : P.part none = insert none (S.map (someEmb (n - 1))) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_map, someEmb, Function.Embedding.coeFn_mk]
      cases x with
      | none => simp [P.mem_part (Finset.mem_univ _)]
      | some i =>
        simp only [reduceCtorEq, Option.some.injEq, exists_eq_right, false_or]
        rw [← hfriends, apexFriends, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        exact P.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)
    have hnone_mem : insert none (S.map (someEmb (n - 1))) ∈ P.parts :=
      hpa ▸ P.part_mem.mpr (Finset.mem_univ _)
    let rest := P.parts.erase (insert none (S.map (someEmb (n - 1))))
    let pull : Finset (Option (Fin (n - 1))) → Finset (Fin (n - 1)) :=
      fun s ↦ (complBlockStarts (n - 1) S).filter fun l ↦ some l ∈ s
    have hlift_pull : ∀ s ∈ rest, liftBlockPart S (pull s) = s := by
      intro s hs
      obtain ⟨hsne, hsP⟩ := Finset.mem_erase.mp hs
      ext x
      rw [mem_liftBlockPart_iff]
      cases x with
      | none =>
        simp only [reduceCtorEq, and_false, exists_false, false_iff]
        intro hnone
        exact hsne (hpa ▸ P.eq_of_mem_parts hsP (P.part_mem.mpr (Finset.mem_univ _))
          hnone (P.mem_part (Finset.mem_univ _)))
      | some i =>
        simp only [Option.some.injEq, exists_and_right, exists_eq_right, pull, Finset.mem_filter]
        constructor
        · rintro ⟨hi, _, hls⟩
          have hsame := blockStartOf_mem_block hi
          have heq := hconst i (blockStartOf (n - 1) S i hi) hsame
          have hps : P.part (some (blockStartOf (n - 1) S i hi)) = s :=
            P.part_eq_of_mem hsP hls
          exact (heq.trans hps) ▸ P.mem_part (Finset.mem_univ _)
        · intro his
          have hi : i ∉ S := by
            intro hiS
            have him : some i ∈ P.part none := by rw [hpa]; simp [someEmb, hiS]
            exact hsne (hpa ▸ P.eq_of_mem_parts hsP (P.part_mem.mpr (Finset.mem_univ _)) his him)
          refine ⟨hi, blockStartOf_mem_complBlockStarts hi, ?_⟩
          have hsame := blockStartOf_mem_block hi
          have heq := hconst i (blockStartOf (n - 1) S i hi) hsame
          have hps : P.part (some i) = s := P.part_eq_of_mem hsP his
          exact (heq.symm.trans hps) ▸ P.mem_part (Finset.mem_univ _)
    let Q : Finpartition (complBlockStarts (n - 1) S) :=
      { parts := rest.image pull
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro x hx y hy hne
          simp only [Finset.mem_coe, Finset.mem_image] at hx hy
          obtain ⟨sx, hsx, rfl⟩ := hx
          obtain ⟨sy, hsy, rfl⟩ := hy
          have hsne : sx ≠ sy := fun h ↦ hne (by subst h; rfl)
          dsimp only [Function.onFun, id_eq]
          rw [Finset.disjoint_left]
          intro l hl1 hl2
          simp only [pull, Finset.mem_filter] at hl1 hl2
          exact Finset.disjoint_left.mp
            (P.disjoint (Finset.mem_of_mem_erase hsx) (Finset.mem_of_mem_erase hsy) hsne)
            hl1.2 hl2.2
        sup_parts := by
          ext l
          simp only [Finset.mem_sup, id_eq, Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨s, _, rfl⟩, hl⟩
            exact (Finset.mem_filter.mp hl).1
          · intro hl
            have hl_not : l ∉ S := (mem_complBlockStarts_iff.mp hl).1
            have hpl_ne : P.part (some l) ≠ insert none (S.map (someEmb (n - 1))) := by
              intro hEq
              have hmem : some l ∈ insert none (S.map (someEmb (n - 1))) :=
                hEq ▸ P.mem_part (Finset.mem_univ _)
              simp [someEmb, hl_not] at hmem
            refine ⟨pull (P.part (some l)),
              ⟨P.part (some l), Finset.mem_erase.mpr ⟨hpl_ne, P.part_mem.mpr (Finset.mem_univ _)⟩,
                rfl⟩, Finset.mem_filter.mpr ⟨hl, P.mem_part (Finset.mem_univ _)⟩⟩
        bot_notMem := by
          simp only [Finset.bot_eq_empty, Finset.mem_image, not_exists, not_and]
          intro s hs h0
          obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts (Finset.mem_of_mem_erase hs)
          have hx' : x ∈ liftBlockPart S (pull s) := (hlift_pull s hs).symm ▸ hx
          rw [h0] at hx'
          obtain ⟨_, _, hB, _⟩ := mem_liftBlockPart_iff.mp hx'
          exact Finset.notMem_empty _ hB }
    have hpull_inj : Set.InjOn pull (rest : Set (Finset (Option (Fin (n - 1))))) := by
      intro s₁ hs₁ s₂ hs₂ h
      rw [← hlift_pull s₁ hs₁, ← hlift_pull s₂ hs₂, h]
    refine ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · change (rest.image pull).card = k - 1
      rw [Finset.card_image_of_injOn hpull_inj]
      simp only [rest, Finset.card_erase_of_mem hnone_mem, hcardP]
    · apply Finpartition.ext
      rw [fanPartitionOfBlocks_parts]
      ext s
      simp only [Finset.mem_insert, Finset.mem_image, Q]
      constructor
      · rintro (rfl | ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
        · exact hnone_mem
        · rw [hlift_pull t ht]
          exact Finset.mem_of_mem_erase ht
      · intro hs
        by_cases h1 : s = insert none (S.map (someEmb (n - 1)))
        · exact Or.inl h1
        · have hsrest : s ∈ rest := Finset.mem_erase.mpr ⟨h1, hs⟩
          exact Or.inr ⟨pull s, ⟨s, hsrest, rfl⟩, hlift_pull s hsrest⟩

/-- Core counting formula for fan graphs $\Phi_n$: for all `n` and `2 ≤ k`,
$r_k(\Phi_n) = \sum_{S \subseteq P_{n-1}\text{ indep.}} S(t(S), k - 1)$. -/
theorem bichromaticPartitionCount_fanGraph_eq_sum_indep {n k : ℕ} (hk : 2 ≤ k) :
    bichromaticPartitionCount (fanGraph n) k =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (n - 1)))).filter (IsPathIndepSet (n - 1)),
        (complBlockCount (n - 1) S).stirlingSecond (k - 1) := by
  let _ : DecidablePred (IsBichromaticTrianglePartition (fanGraph n)) := Classical.decPred _
  rw [bichromaticPartitionCount_eq_filter_card]
  have h := card_bichromaticPartitions_fanGraph_filter_friends (n := n) (k := k) hk (fun _ ↦ True)
  simpa only [and_true] using h

/-- Case `k = 1` of Theorem 2 (`thm:fan`): $r_1(\Phi_n) = 0$ for `3 ≤ n`. -/
theorem bichromaticPartitionCount_fanGraph_one {n : ℕ} (hn : 3 ≤ n) :
    bichromaticPartitionCount (fanGraph n) 1 = 0 :=
  bichromaticPartitionCount_one_eq_zero_of_triangle
    (u := none) (v := some ⟨0, by omega⟩) (w := some ⟨1, by omega⟩)
    (by simp) (by simp) (by simp [pathGraph_adj])

/-- Case `k ≥ n` of Theorem 2 (`thm:fan`): $r_k(\Phi_n) = 0$ for `3 ≤ n ≤ k`. -/
theorem bichromaticPartitionCount_fanGraph_of_ge {n k : ℕ} (hn : 3 ≤ n) (hk : n ≤ k) :
    bichromaticPartitionCount (fanGraph n) k = 0 :=
  bichromaticPartitionCount_eq_zero_of_ge_card_of_triangle
    (u := none) (v := some ⟨0, by omega⟩) (w := some ⟨1, by omega⟩)
    (by simp) (by simp) (by simp [pathGraph_adj])
    (by rw [Nat.card_eq_fintype_card, card_fanGraph_verts (by omega)]; exact hk)

/-- Case `k = 2` of Theorem 2 (`thm:fan`, `main.tex:242`): for `3 ≤ n`,
$r_2(\Phi_n) = F_{n + 1}$. -/
theorem bichromaticPartitionCount_fanGraph_two {n : ℕ} (hn : 3 ≤ n) :
    bichromaticPartitionCount (fanGraph n) 2 = Nat.fib (n + 1) := by
  rw [bichromaticPartitionCount_fanGraph_eq_sum_indep le_rfl]
  have h1 : ∀ S ∈ (Finset.univ : Finset (Finset (Fin (n - 1)))).filter (IsPathIndepSet (n - 1)),
      (complBlockCount (n - 1) S).stirlingSecond 1 = 1 := by
    intro S hS
    have hge := one_le_complBlockCount_of_isPathIndepSet (by omega) (Finset.mem_filter.mp hS).2
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : complBlockCount (n - 1) S ≠ 0)
    rw [ht, Nat.stirlingSecond_one_right]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, card_pathIndepSets,
    show n - 1 + 2 = n + 1 by omega]

/-- **Theorem 2 (Conceptual Formula via Independent Sets)** (`thm:fan`, `main.tex:236–248`):
proved for all `3 ≤ n` (generalizing the paper's `4 ≤ n`). -/
theorem bichromaticPartitionCount_fanGraph {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    bichromaticPartitionCount (fanGraph n) k =
      if k = 0 then 0
      else if k = 1 then 0
      else if k = 2 then Nat.fib (n + 1)
      else if k ≤ n - 1 then
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin (n - 1)))).filter
            (fun S ↦ IsPathIndepSet (n - 1) S ∧ k - 1 ≤ complBlockCount (n - 1) S),
          (complBlockCount (n - 1) S).stirlingSecond (k - 1)
      else 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte]
    classical
    rw [bichromaticPartitionCount_eq_filter_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro P _ h
    have hne : (Finset.univ : Finset (Option (Fin (n - 1)))) ≠ ⊥ := by
      simp only [Finset.bot_eq_empty, ne_eq, Finset.univ_eq_empty_iff]
      exact not_isEmpty_of_nonempty (α := Option (Fin (n - 1)))
    exact (P.parts_nonempty hne).card_pos.ne' h.2
  · by_cases hk1 : k = 1
    · subst hk1; simp [bichromaticPartitionCount_fanGraph_one hn]
    · by_cases hk2 : k = 2
      · subst hk2; simp [bichromaticPartitionCount_fanGraph_two hn]
      · by_cases hkle : k ≤ n - 1
        · simp only [hk0, hk1, hk2, hkle, ↓reduceIte]
          rw [bichromaticPartitionCount_fanGraph_eq_sum_indep (by omega)]
          symm
          refine Finset.sum_subset ?_ ?_
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
            exact hS.1
          · intro S hS hnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hnot
            have hlt : complBlockCount (n - 1) S < k - 1 := by
              by_contra hge
              exact hnot ⟨hS, by omega⟩
            exact Nat.stirlingSecond_eq_zero_of_lt hlt
        · simp only [hk0, hk1, hk2, hkle, ↓reduceIte]
          exact bichromaticPartitionCount_fanGraph_of_ge hn (by omega)

end FanTheorem

section FanRefined

/-- **Proposition (Explicit Closed Formula)** (`prop:fan_refined`, `main.tex:272–279`):
for `3 ≤ n` (`m = n - 1`) and `2 ≤ k`,
$r_k(\Phi_n) = \sum_{t = k - 1}^{n - 1} a_{n - 1, t} \cdot S(t, k - 1)$. -/
theorem bichromaticPartitionCount_fanGraph_eq_sum {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) :
    bichromaticPartitionCount (fanGraph n) k =
      ∑ t ∈ Finset.Icc (k - 1) (n - 1),
        fanBlockCount (n - 1) t * t.stirlingSecond (k - 1) := by
  rw [bichromaticPartitionCount_fanGraph_eq_sum_indep hk]
  let Indep := (Finset.univ : Finset (Finset (Fin (n - 1)))).filter (IsPathIndepSet (n - 1))
  have hmaps : ∀ S ∈ Indep, complBlockCount (n - 1) S ∈ Finset.Icc 1 (n - 1) := by
    intro S hS
    rw [Finset.mem_Icc]
    refine ⟨one_le_complBlockCount_of_isPathIndepSet (by omega) (Finset.mem_filter.mp hS).2, ?_⟩
    rw [complBlockCount_eq_card_starts]
    simpa [Fintype.card_fin] using Finset.card_le_univ (complBlockStarts (n - 1) S)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ t ∈ Finset.Icc 1 (n - 1),
      (∑ S ∈ Indep with complBlockCount (n - 1) S = t,
        (complBlockCount (n - 1) S).stirlingSecond (k - 1)) =
      fanBlockCount (n - 1) t * t.stirlingSecond (k - 1) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hconst : ∑ S ∈ Indep with complBlockCount (n - 1) S = t,
        (complBlockCount (n - 1) S).stirlingSecond (k - 1) =
        (Indep.filter fun S ↦ complBlockCount (n - 1) S = t).card * t.stirlingSecond (k - 1) := by
      calc
        ∑ S ∈ Indep with complBlockCount (n - 1) S = t,
            (complBlockCount (n - 1) S).stirlingSecond (k - 1)
          = ∑ _S ∈ Indep with complBlockCount (n - 1) _S = t, t.stirlingSecond (k - 1) :=
              Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
        _ = (Indep.filter fun S ↦ complBlockCount (n - 1) S = t).card *
              t.stirlingSecond (k - 1) := by
              rw [Finset.sum_const, smul_eq_mul]
    rw [hconst]
    congr 1
    have hEq : Indep.filter (fun S ↦ complBlockCount (n - 1) S = t) =
        (Finset.univ : Finset (Finset (Fin (n - 1)))).filter
          (fun S ↦ IsPathIndepSet (n - 1) S ∧ complBlockCount (n - 1) S = t) := by
      ext S; simp [Indep]
    rw [hEq]
    exact card_pathIndepSets_complBlockCount_eq (by omega) ht1
  rw [Finset.sum_congr rfl hfiber]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro t ht
    simp only [Finset.mem_Icc] at ht ⊢
    omega
  · intro t ht hnot
    simp only [Finset.mem_Icc] at ht hnot
    have hlt : t < k - 1 := by omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt, mul_zero]

/-- **Proposition (Total Partition Count)** (`main.tex:285–299`):
for `3 ≤ n` (`m = n - 1`),
$\sum_{k=2}^{n-1} r_k(\Phi_n) = \sum_{t=1}^{n-1} a_{n-1, t} \cdot B_t$. -/
theorem sum_bichromaticPartitionCount_fanGraph_eq_bell {n : ℕ} (hn : 3 ≤ n) :
    ∑ k ∈ Finset.Icc 2 (n - 1), bichromaticPartitionCount (fanGraph n) k =
      ∑ t ∈ Finset.Icc 1 (n - 1), fanBlockCount (n - 1) t * t.bell := by
  have hstep :
      ∑ k ∈ Finset.Icc 2 (n - 1), bichromaticPartitionCount (fanGraph n) k =
        ∑ k ∈ Finset.Icc 2 (n - 1),
          ∑ t ∈ Finset.Icc 1 (n - 1),
            fanBlockCount (n - 1) t * t.stirlingSecond (k - 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [bichromaticPartitionCount_fanGraph_eq_sum hn hk2]
    refine Finset.sum_subset ?_ ?_
    · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
    · intro t ht hnot
      simp only [Finset.mem_Icc] at ht hnot
      rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : t < k - 1), mul_zero]
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [← Finset.mul_sum]
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have htn : t ≤ n - 1 := (Finset.mem_Icc.mp ht).2
  by_cases hteq : t = n - 1
  · subst hteq
    rw [fanBlockCount_self_eq_zero (by omega), zero_mul, zero_mul]
  · congr 1
    have hshift :
        ∑ k ∈ Finset.Icc 2 (n - 1), t.stirlingSecond (k - 1) =
          ∑ j ∈ Finset.Icc 1 (n - 2), t.stirlingSecond j := by
      refine Finset.sum_nbij (fun k ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
        dsimp only at heq
        omega
      · intro j hj
        have hj' : 1 ≤ j ∧ j ≤ n - 2 := Finset.mem_Icc.mp (Finset.mem_coe.mp hj)
        exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          Nat.add_sub_cancel j 1⟩
      · intro _ _; rfl
    rw [hshift, bell_eq_sum_stirlingSecond t]
    have hsplit_bell :
        ∑ j ∈ Finset.range (t + 1), t.stirlingSecond j =
          ∑ j ∈ Finset.Icc 1 t, t.stirlingSecond j := by
      have hr : Finset.range (t + 1) = insert 0 (Finset.Icc 1 t) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      rw [hr, Finset.sum_insert (by simp), ht', Nat.stirlingSecond_succ_zero, zero_add]
    rw [hsplit_bell]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j hj hnot
      simp only [Finset.mem_Icc] at hj hnot
      exact Nat.stirlingSecond_eq_zero_of_lt (by omega)

end FanRefined

end Papers.arxiv_2512_07120
