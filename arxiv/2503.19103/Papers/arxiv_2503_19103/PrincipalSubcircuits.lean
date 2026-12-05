module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Averkov, Gregory Emdin, Viktoriia
   Krivogornitsyna, Alexander S. Kulikov, Fedor Kurmazov, Alexander Smal, Vsevolod Vaskin,
   "Simplifier: A New Tool for Boolean Circuit Simplification", arXiv:2503.19103,
   https://arxiv.org/abs/2503.19103. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19103.Defs

import CslibFrontier.Computability.Circuit.Program
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# Principal Subcircuits: Path Lemmas, Submodularity, and Theorem 1 (`arXiv:2503.19103`, §3.3)

This module proves the path characterizations, frontier submodularity, single-dominator structure,
and Theorem 1 (`thm:2-principal`) from Section 3.3 (`sec:principal-subcircuits`) of Averkov et al.,
*Simplifier: A New Tool for Boolean Circuit Simplification* (`arXiv:2503.19103`,
`main.tex`).

## Main results

* `mem_generatedSet_iff_forall_ascendingPath` (Lemma 3, `lm:all-paths-go-through-X`,
  `main.tex:683-685`): `v ∈ g(X)` iff every ascending path from `v` to an input visits `X`.
* `exists_ascendingPath_inter_eq_singleton` (Lemma 4, `lm:paths-for-elements-of-X`,
  `main.tex:691-693`): for a minimal generator `X` of `v` and any `x ∈ X`, some ascending path from
  `v` to an input intersects `X` in `{x}`.
* `frontier_inter_card_add_frontier_join_card_le`: frontier submodularity on `g`-closed wire sets.
* `singleton_generator_total`, `exists_maximal_generator_one`,
  `dichotomy_of_mem_generatedSet_singleton`, `IsMinimalGeneratorFor.of_mem_generatedSet_singleton`:
  `1`-dominator total order, dichotomy, and lifting.
* `exists_maximal_generator_two` (Theorem 1, `thm:2-principal`, `main.tex:634-636`): every gate
  `v` with `S_2(v) ≠ ∅` admits a unique topologically highest `X ∈ S_2(v)` dominating all of
  `S_2(v)` under `g`-inclusion.
-/

public section

namespace Papers.arxiv_2503_19103

open Cslib.Circuits

section PathLemmas

variable {σ : Signature} {n g : ℕ}

/-- **Lemma 3 (`lm:all-paths-go-through-X`, `main.tex:683-685`)**: For any wire `v` and subset `X`
of wires in a positive-arity program, `v ∈ g(X)` if and only if every ascending path from `v` to
an input wire visits some wire in `X`. -/
theorem mem_generatedSet_iff_forall_ascendingPath {p : Program σ n g} (hp : HasPositiveArity p)
    (X : Finset (Wire n g)) (v : Wire n g) :
    v ∈ generatedSet p X ↔
      ∀ (i : Fin n) (π : AscendingPath p v (.input i)), ∃ x ∈ X, x ∈ π := by
  refine p.wire_induction (P := fun v => v ∈ generatedSet p X ↔
    ∀ (i : Fin n) (π : AscendingPath p v (.input i)), ∃ x ∈ X, x ∈ π) ?_ ?_ v
  · intro i
    rw [mem_generatedSet_input]
    constructor
    · intro hi j π
      exact ⟨.input i, hi, π.start_mem⟩
    · intro hall
      obtain ⟨x, hxX, hmem⟩ := hall i (.nil (.input i))
      rwa [AscendingPath.mem_nil_iff.mp hmem] at hxX
  · intro j ih
    rw [mem_generatedSet_gate_of_pos hp]
    constructor
    · rintro (hjX | hall) i π
      · exact ⟨.gate j, hjX, π.start_mem⟩
      · cases π with
        | cons hadj rest =>
          obtain ⟨k, rfl⟩ := Program.dag_adj_gate.mp hadj
          obtain ⟨x, hxX, hxrest⟩ := (ih k).mp (hall _ hadj) i rest
          exact ⟨x, hxX, (AscendingPath.mem_cons_iff hadj rest).mpr (Or.inr hxrest)⟩
    · intro hall
      by_cases hjX : Wire.gate j ∈ X
      · exact Or.inl hjX
      · refine Or.inr fun u hadj => ?_
        obtain ⟨k, rfl⟩ := Program.dag_adj_gate.mp hadj
        refine (ih k).mpr fun i π => ?_
        obtain ⟨x, hxX, hxmem⟩ := hall i (.cons hadj π)
        rcases (AscendingPath.mem_cons_iff hadj π).mp hxmem with rfl | hxrest
        · exact absurd hxX hjX
        · exact ⟨x, hxX, hxrest⟩

/-- **Lemma 4 (`lm:paths-for-elements-of-X`, `main.tex:691-693`)**: If `X` is a minimal generator
for `v`, then for every `x ∈ X` there exists an ascending path `π` from `v` to some input such
that `π ∩ X = {x}`. -/
theorem exists_ascendingPath_inter_eq_singleton {p : Program σ n g} (hp : HasPositiveArity p)
    {v : Wire n g} {X : Finset (Wire n g)} (hX : IsMinimalGeneratorFor p v X)
    {x : Wire n g} (hx : x ∈ X) :
    ∃ (i : Fin n) (π : AscendingPath p v (.input i)), ∀ y ∈ X, y ∈ π ↔ y = x := by
  have hvnot : v ∉ generatedSet p (X.erase x) := hX.minimal (X.erase x) (Finset.erase_ssubset hx)
  rw [mem_generatedSet_iff_forall_ascendingPath hp] at hvnot
  push Not at hvnot
  obtain ⟨i, π, havoid⟩ := hvnot
  have hhit : ∃ z ∈ X, z ∈ π :=
    (mem_generatedSet_iff_forall_ascendingPath hp X v).mp hX.mem i π
  obtain ⟨z, hzX, hzπ⟩ := hhit
  have hzx : z = x := by
    by_contra hne
    exact havoid z (Finset.mem_erase.mpr ⟨hne, hzX⟩) hzπ
  subst hzx
  refine ⟨i, π, fun y hyX => ⟨fun hyπ => ?_, fun hy => hy ▸ hzπ⟩⟩
  by_contra hne
  exact havoid y (Finset.mem_erase.mpr ⟨hne, hyX⟩) hyπ

/-- Every wire in a minimal generator for `v` is an ancestor of `v` in `p.dag`. -/
theorem reflTransGen_of_mem_minimalGenerator {p : Program σ n g} (hp : HasPositiveArity p)
    {v : Wire n g} {X : Finset (Wire n g)} (hX : IsMinimalGeneratorFor p v X)
    {x : Wire n g} (hx : x ∈ X) : Relation.ReflTransGen p.dag.Adj x v := by
  obtain ⟨_, π, hπ⟩ := exists_ascendingPath_inter_eq_singleton hp hX hx
  exact (π.reflTransGen_of_mem ((hπ x hx).mpr rfl)).1

/-- Every wire in a minimal generator of size `≥ 2` for `v` is a strict ancestor of `v`. -/
theorem transGen_of_mem_minimalGenerator {p : Program σ n g} (hp : HasPositiveArity p)
    {v : Wire n g} {X : Finset (Wire n g)} (hX : IsMinimalGeneratorFor p v X)
    (hcard : 2 ≤ X.card) {x : Wire n g} (hx : x ∈ X) : Relation.TransGen p.dag.Adj x v := by
  have hrt := reflTransGen_of_mem_minimalGenerator hp hX hx
  cases Relation.reflTransGen_iff_eq_or_transGen.mp hrt with
  | inl heq => exact absurd (heq ▸ hx) (notMem_of_isMinimalGeneratorFor hX hcard)
  | inr htr => exact htr

/-- If `v ∈ g({d})`, then `d` is an ancestor of `v` in `p.dag`. -/
theorem reflTransGen_of_mem_generatedSet_singleton {p : Program σ n g} (hp : HasPositiveArity p)
    {v d : Wire n g} (h : v ∈ generatedSet p {d}) : Relation.ReflTransGen p.dag.Adj d v := by
  obtain ⟨i, ⟨π⟩⟩ := AscendingPath.exists_to_input hp v
  obtain ⟨x, hx, hxπ⟩ := (mem_generatedSet_iff_forall_ascendingPath hp {d} v).mp h i π
  rw [Finset.mem_singleton] at hx
  subst hx
  exact (π.reflTransGen_of_mem hxπ).1

/-- Any wire `v` is generated by `{d}` iff `d` is a `1`-element minimal generator for `v`. -/
theorem isMinimalGeneratorFor_singleton_iff {p : Program σ n g} {v d : Wire n g} :
    IsMinimalGeneratorFor p v {d} ↔ v ∈ generatedSet p {d} := by
  constructor
  · exact fun h => h.mem
  · intro hv
    refine ⟨hv, fun Y hY => ?_⟩
    rw [Finset.ssubset_singleton_iff.mp hY]
    simp

/-- A `1`-element minimal generator `d` for `v` with `d ≠ v` is a strict ancestor of `v`. -/
theorem transGen_of_mem_generatedSet_singleton_ne {p : Program σ n g} (hp : HasPositiveArity p)
    {v d : Wire n g} (h : v ∈ generatedSet p {d}) (hne : d ≠ v) :
    Relation.TransGen p.dag.Adj d v := by
  cases Relation.reflTransGen_iff_eq_or_transGen.mp
      (reflTransGen_of_mem_generatedSet_singleton hp h) with
  | inl heq => exact absurd heq.symm hne
  | inr htr => exact htr

end PathLemmas

section Submodularity

variable {σ : Signature} {n g : ℕ}

/-- The frontier of the intersection `A ∩ B` of two `g`-closed sets is contained in
`(∂A ∩ ∂B) ∪ (∂A ∩ (B \ ∂B)) ∪ (∂B ∩ (A \ ∂A))`. -/
theorem frontier_inter_subset (p : Program σ n g) (A B : Finset (Wire n g)) :
    frontier p (A ∩ B) ⊆
      (frontier p A ∩ frontier p B) ∪
      (frontier p A ∩ (B \ frontier p B)) ∪
      (frontier p B ∩ (A \ frontier p A)) := by
  intro w hw
  have hwAB : w ∈ A ∩ B := frontier_subset p (A ∩ B) hw
  obtain ⟨hwA, hwB⟩ := Finset.mem_inter.mp hwAB
  cases w with
  | input i =>
    refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    exact Finset.mem_inter.mpr ⟨mem_frontier_input.mpr hwA, mem_frontier_input.mpr hwB⟩
  | gate j =>
    obtain ⟨_, u, hadj, huAB⟩ := mem_frontier_gate.mp hw
    by_cases huA : u ∈ A
    · have huB : u ∉ B := fun huB => huAB (Finset.mem_inter.mpr ⟨huA, huB⟩)
      have hjB : Wire.gate j ∈ frontier p B := mem_frontier_gate.mpr ⟨hwB, u, hadj, huB⟩
      by_cases hjA : Wire.gate j ∈ frontier p A
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hjA, hjB⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hjB, Finset.mem_sdiff.mpr ⟨hwA, hjA⟩⟩)
    · have hjA : Wire.gate j ∈ frontier p A := mem_frontier_gate.mpr ⟨hwA, u, hadj, huA⟩
      by_cases hjB : Wire.gate j ∈ frontier p B
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hjA, hjB⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hjA, Finset.mem_sdiff.mpr ⟨hwB, hjB⟩⟩))

/-- The frontier of the join `g(A ∪ B)` is contained in `(∂A \ B) ∪ (∂B \ A) ∪ (∂A ∩ ∂B)`. -/
theorem frontier_join_subset {p : Program σ n g} (hp : HasPositiveArity p)
    (A B : Finset (Wire n g)) :
    frontier p (generatedSet p (A ∪ B)) ⊆
      (frontier p A \ B) ∪ (frontier p B \ A) ∪ (frontier p A ∩ frontier p B) := by
  intro w hw
  have hwAB : w ∈ A ∪ B := frontier_generatedSet_subset hp (A ∪ B) hw
  have hAsub : A ⊆ generatedSet p (A ∪ B) :=
    Finset.subset_union_left.trans (subset_generatedSet p (A ∪ B))
  have hBsub : B ⊆ generatedSet p (A ∪ B) :=
    Finset.subset_union_right.trans (subset_generatedSet p (A ∪ B))
  have hmem_front_of_mem : ∀ S : Finset (Wire n g), S ⊆ generatedSet p (A ∪ B) →
      w ∈ S → w ∈ frontier p S := by
    intro S hS hwS
    cases w with
    | input i => exact mem_frontier_input.mpr hwS
    | gate j =>
      obtain ⟨_, u, hadj, hu⟩ := mem_frontier_gate.mp hw
      exact mem_frontier_gate.mpr ⟨hwS, u, hadj, fun huS => hu (hS huS)⟩
  rcases Finset.mem_union.mp hwAB with hwA | hwB
  · have hwfA := hmem_front_of_mem A hAsub hwA
    by_cases hwB : w ∈ B
    · have hwfB := hmem_front_of_mem B hBsub hwB
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwfA, hwfB⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwfA, hwB⟩))
  · have hwfB := hmem_front_of_mem B hBsub hwB
    by_cases hwA : w ∈ A
    · have hwfA := hmem_front_of_mem A hAsub hwA
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwfA, hwfB⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwfB, hwA⟩))

/-- **Frontier Submodularity**: for any wire sets `A, B`,
`|∂(A ∩ B)| + |∂(g(A ∪ B))| ≤ |∂A| + |∂B|`. -/
theorem frontier_inter_card_add_frontier_join_card_le {p : Program σ n g} (hp : HasPositiveArity p)
    (A B : Finset (Wire n g)) :
    (frontier p (A ∩ B)).card + (frontier p (generatedSet p (A ∪ B))).card ≤
      (frontier p A).card + (frontier p B).card := by
  let A₁ := frontier p A \ B
  let A₂ := frontier p A ∩ frontier p B
  let A₃ := frontier p A ∩ (B \ frontier p B)
  let B₁ := frontier p B \ A
  let B₃ := frontier p B ∩ (A \ frontier p A)
  have hpartA : (frontier p A).card = A₁.card + A₂.card + A₃.card := by
    have hdisj12 : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (frontier_subset p B (Finset.mem_inter.mp hx2).2)
    have hdisj12_3 : Disjoint (A₁ ∪ A₂) A₃ := by
      rw [Finset.disjoint_left]
      intro x hx12 hx3
      have hx3' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hx3).2
      rcases Finset.mem_union.mp hx12 with hx1 | hx2
      · exact (Finset.mem_sdiff.mp hx1).2 hx3'.1
      · exact hx3'.2 (Finset.mem_inter.mp hx2).2
    have hunion : frontier p A = (A₁ ∪ A₂) ∪ A₃ := by
      ext x
      simp only [A₁, A₂, A₃, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · intro hx
        by_cases hxB : x ∈ B
        · by_cases hxfB : x ∈ frontier p B
          · exact Or.inl (Or.inr ⟨hx, hxfB⟩)
          · exact Or.inr ⟨hx, hxB, hxfB⟩
        · exact Or.inl (Or.inl ⟨hx, hxB⟩)
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    rw [hunion, Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12]
  have hpartB : (frontier p B).card = B₁.card + A₂.card + B₃.card := by
    have hdisj12 : Disjoint B₁ A₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (frontier_subset p A (Finset.mem_inter.mp hx2).1)
    have hdisj12_3 : Disjoint (B₁ ∪ A₂) B₃ := by
      rw [Finset.disjoint_left]
      intro x hx12 hx3
      have hx3' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hx3).2
      rcases Finset.mem_union.mp hx12 with hx1 | hx2
      · exact (Finset.mem_sdiff.mp hx1).2 hx3'.1
      · exact hx3'.2 (Finset.mem_inter.mp hx2).1
    have hunion : frontier p B = (B₁ ∪ A₂) ∪ B₃ := by
      ext x
      simp only [B₁, A₂, B₃, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · intro hx
        by_cases hxA : x ∈ A
        · by_cases hxfA : x ∈ frontier p A
          · exact Or.inl (Or.inr ⟨hxfA, hx⟩)
          · exact Or.inr ⟨hx, hxA, hxfA⟩
        · exact Or.inl (Or.inl ⟨hx, hxA⟩)
      · rintro ((⟨hx, _⟩ | ⟨_, hx⟩) | ⟨hx, _⟩) <;> exact hx
    rw [hunion, Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12]
  have hle_inter : (frontier p (A ∩ B)).card ≤ A₂.card + A₃.card + B₃.card := by
    calc (frontier p (A ∩ B)).card
        ≤ ((A₂ ∪ A₃) ∪ B₃).card := Finset.card_le_card (frontier_inter_subset p A B)
      _ ≤ (A₂ ∪ A₃).card + B₃.card := Finset.card_union_le _ _
      _ ≤ A₂.card + A₃.card + B₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hle_join : (frontier p (generatedSet p (A ∪ B))).card ≤ A₁.card + B₁.card + A₂.card := by
    calc (frontier p (generatedSet p (A ∪ B))).card
        ≤ ((A₁ ∪ B₁) ∪ A₂).card := Finset.card_le_card (frontier_join_subset hp A B)
      _ ≤ (A₁ ∪ B₁).card + A₂.card := Finset.card_union_le _ _
      _ ≤ A₁.card + B₁.card + A₂.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  omega

/-- If `v ∈ g(X)` and `v ∈ g(Y)` with `v ∉ X` and `v ∉ Y`, then `v` is not in the frontier of
`g(X) ∩ g(Y)` nor in the frontier of `g(g(X) ∪ g(Y))`. -/
theorem notMem_frontier_inter_and_join {p : Program σ n g} (hp : HasPositiveArity p)
    {v : Wire n g} {X Y : Finset (Wire n g)}
    (hvX : v ∈ generatedSet p X) (hvY : v ∈ generatedSet p Y)
    (hnX : v ∉ X) (hnY : v ∉ Y) :
    v ∉ frontier p (generatedSet p X ∩ generatedSet p Y) ∧
      v ∉ frontier p (generatedSet p (generatedSet p X ∪ generatedSet p Y)) := by
  cases v with
  | input i =>
    exact absurd ((mem_generatedSet_input p X i).mp hvX) hnX
  | gate j =>
    have hallX : ∀ u, p.dag.Adj u (.gate j) → u ∈ generatedSet p X :=
      ((mem_generatedSet_gate_of_pos hp X j).mp hvX).resolve_left hnX
    have hallY : ∀ u, p.dag.Adj u (.gate j) → u ∈ generatedSet p Y :=
      ((mem_generatedSet_gate_of_pos hp Y j).mp hvY).resolve_left hnY
    constructor
    · intro hmem
      obtain ⟨_, u, hadj, hu⟩ := mem_frontier_gate.mp hmem
      exact hu (Finset.mem_inter.mpr ⟨hallX u hadj, hallY u hadj⟩)
    · intro hmem
      obtain ⟨_, u, hadj, hu⟩ := mem_frontier_gate.mp hmem
      exact hu (subset_generatedSet p _ (Finset.mem_union_left _ (hallX u hadj)))

end Submodularity

section OneDominators

variable {σ : Signature} {n g : ℕ}

/-- Single-gate dominators of `v` are totally ordered under `g`-inclusion. -/
theorem singleton_generator_total {p : Program σ n g} (hp : HasPositiveArity p)
    {v a b : Wire n g} (ha : v ∈ generatedSet p {a}) (hb : v ∈ generatedSet p {b}) :
    generatedSet p {a} ⊆ generatedSet p {b} ∨ generatedSet p {b} ⊆ generatedSet p {a} := by
  by_cases hab : a = b
  · subst hab; exact Or.inl Finset.Subset.rfl
  obtain ⟨i, ⟨π⟩⟩ := AscendingPath.exists_to_input hp v
  have haπ : a ∈ π := by
    obtain ⟨x, hx, hxπ⟩ := (mem_generatedSet_iff_forall_ascendingPath hp {a} v).mp ha i π
    rwa [Finset.mem_singleton.mp hx] at hxπ
  obtain ⟨x, ρ₁, _, hxab, hfirst, -, -⟩ :=
    π.split_first_mem (S := {a, b}) ⟨a, Finset.mem_insert_self a {b}, haπ⟩
  rcases Finset.mem_insert.mp hxab with hxa | hxb
  · subst hxa
    left
    refine (generatedSet_subset_iff p).mpr (Finset.singleton_subset_iff.mpr ?_)
    refine (mem_generatedSet_iff_forall_ascendingPath hp {b} x).mpr fun j σ => ?_
    obtain ⟨z, hz, hzmem⟩ :=
      (mem_generatedSet_iff_forall_ascendingPath hp {b} v).mp hb j (ρ₁.append σ)
    have hzb : z = b := Finset.mem_singleton.mp hz
    rw [hzb] at hzmem
    rcases (AscendingPath.mem_append_iff ρ₁ σ).mp hzmem with hbρ | hbσ
    · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        (hfirst b hbρ (Ne.symm hab))
    · exact ⟨b, Finset.mem_singleton_self b, hbσ⟩
  · have hxb' : x = b := Finset.mem_singleton.mp hxb
    subst hxb'
    right
    refine (generatedSet_subset_iff p).mpr (Finset.singleton_subset_iff.mpr ?_)
    refine (mem_generatedSet_iff_forall_ascendingPath hp {a} x).mpr fun j σ => ?_
    obtain ⟨z, hz, hzmem⟩ :=
      (mem_generatedSet_iff_forall_ascendingPath hp {a} v).mp ha j (ρ₁.append σ)
    have hza : z = a := Finset.mem_singleton.mp hz
    rw [hza] at hzmem
    rcases (AscendingPath.mem_append_iff ρ₁ σ).mp hzmem with haρ | haσ
    · exact absurd (Finset.mem_insert_self a {x}) (hfirst a haρ hab)
    · exact ⟨a, Finset.mem_singleton_self a, haσ⟩

/-- Every wire `v` has a topologically highest `1`-dominator `d` such that `v ∈ g({d})` and
`g({e}) ⊆ g({d})` for all `e` with `v ∈ g({e})`. -/
theorem exists_maximal_generator_one {p : Program σ n g} (hp : HasPositiveArity p)
    (v : Wire n g) :
    ∃ d : Wire n g, v ∈ generatedSet p {d} ∧
      ∀ e : Wire n g, v ∈ generatedSet p {e} → generatedSet p {e} ⊆ generatedSet p {d} := by
  let S := Finset.univ.filter fun e : Wire n g => v ∈ generatedSet p {e}
  have hne : S.Nonempty := ⟨v, Finset.mem_filter.mpr
    ⟨Finset.mem_univ v, subset_generatedSet p _ (Finset.mem_singleton_self v)⟩⟩
  obtain ⟨d, hdS, hdmax⟩ := Finset.exists_max_image S (fun e => (generatedSet p {e}).card) hne
  have hvd : v ∈ generatedSet p {d} := (Finset.mem_filter.mp hdS).2
  refine ⟨d, hvd, fun e hve => ?_⟩
  rcases singleton_generator_total hp hve hvd with hsub | hsub
  · exact hsub
  · have heS : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hve⟩
    have hcard : (generatedSet p {e}).card ≤ (generatedSet p {d}).card := hdmax e heS
    exact (Finset.eq_of_subset_of_card_le hsub hcard).symm.subset

/-- **1-Dominator Dichotomy**: If `v ∈ g({d})` and `X` is a minimal generator for `v`, then either
`d ∈ g(X)` (and `X` is also a minimal generator for `d`) or `g(X) ⊆ g({d})`. -/
theorem dichotomy_of_mem_generatedSet_singleton {p : Program σ n g} (hp : HasPositiveArity p)
    {v d : Wire n g} {X : Finset (Wire n g)}
    (hvd : v ∈ generatedSet p {d}) (hX : IsMinimalGeneratorFor p v X) :
    (d ∈ generatedSet p X ∧ IsMinimalGeneratorFor p d X) ∨
      generatedSet p X ⊆ generatedSet p {d} := by
  by_cases hdX : d ∈ generatedSet p X
  · left
    refine ⟨hdX, ⟨hdX, fun Y hYX hdY => ?_⟩⟩
    exact hX.minimal Y hYX
      (generatedSet_subset_of_subset p (Finset.singleton_subset_iff.mpr hdY) hvd)
  · right
    let A := generatedSet p X
    let B := generatedSet p {d}
    have hfA : frontier p A = X := frontier_generatedSet_of_minimal hp hX
    have hfB : frontier p B = {d} :=
      frontier_generatedSet_of_minimal hp (isMinimalGeneratorFor_singleton_iff.mpr hvd)
    have hsub : frontier p (A ∩ B) ⊆ X ∩ B := by
      intro w hw
      have h3 := frontier_inter_subset p A B hw
      rw [hfA, hfB] at h3
      rcases Finset.mem_union.mp h3 with h12 | h3'
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · obtain ⟨hwX, hwd⟩ := Finset.mem_inter.mp h1
          exact absurd (Finset.mem_singleton.mp hwd ▸ subset_generatedSet p X hwX) hdX
        · exact Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp h2).1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).1⟩
      · obtain ⟨hwd, hwA⟩ := Finset.mem_inter.mp h3'
        exact absurd (Finset.mem_singleton.mp hwd ▸ (Finset.mem_sdiff.mp hwA).1) hdX
    have hv_inter : v ∈ generatedSet p (X ∩ B) := by
      have hvAB : v ∈ A ∩ B := Finset.mem_inter.mpr ⟨hX.mem, hvd⟩
      rw [← generatedSet_frontier hp ((isGenClosed_generatedSet p X).inter
        (isGenClosed_generatedSet p {d}))] at hvAB
      exact generatedSet_mono p hsub hvAB
    have hXsub : X ⊆ B := by
      by_contra hnot
      have hssub : X ∩ B ⊂ X := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left, fun heq => hnot (heq ▸ Finset.inter_subset_right)⟩
      exact hX.minimal (X ∩ B) hssub hv_inter
    exact generatedSet_subset_of_subset p hXsub

/-- **Lifting Lemma**: If `v ∈ g({d})` and `X` is a minimal generator for `d`, then `X` is also a
minimal generator for `v`. -/
theorem IsMinimalGeneratorFor.of_mem_generatedSet_singleton {p : Program σ n g}
    (hp : HasPositiveArity p) {v d : Wire n g} {X : Finset (Wire n g)}
    (hvd : v ∈ generatedSet p {d}) (hX : IsMinimalGeneratorFor p d X) :
    IsMinimalGeneratorFor p v X := by
  refine ⟨generatedSet_subset_of_subset p (Finset.singleton_subset_iff.mpr hX.mem) hvd,
    fun Y hYX hvY => ?_⟩
  have hdnot : d ∉ generatedSet p Y := hX.minimal Y hYX
  rw [mem_generatedSet_iff_forall_ascendingPath hp] at hdnot
  push Not at hdnot
  obtain ⟨i, σ, hσ⟩ := hdnot
  obtain ⟨ρ⟩ := AscendingPath.nonempty_of_reflTransGen
    (reflTransGen_of_mem_generatedSet_singleton hp hvd)
  obtain ⟨y, hyY, hy_mem⟩ :=
    (mem_generatedSet_iff_forall_ascendingPath hp Y v).mp hvY i (ρ.append σ)
  rcases (AscendingPath.mem_append_iff ρ σ).mp hy_mem with hyρ | hyσ
  · have hdy : Relation.ReflTransGen p.dag.Adj d y := (ρ.reflTransGen_of_mem hyρ).2
    have hyd : Relation.ReflTransGen p.dag.Adj y d :=
      reflTransGen_of_mem_minimalGenerator hp hX (hYX.subset hyY)
    obtain ⟨π₁⟩ := AscendingPath.nonempty_of_reflTransGen hdy
    obtain ⟨π₂⟩ := AscendingPath.nonempty_of_reflTransGen hyd
    have heq : y = d := AscendingPath.eq_of_ascendingPath_both π₁ π₂
    exact hσ d (heq ▸ hyY) σ.start_mem
  · exact hσ y hyY hyσ

end OneDominators

section TheoremOne

variable {σ : Signature} {n g : ℕ}

private theorem exists_upper_bound_two {p : Program σ n g} (hp : HasPositiveArity p) :
    ∀ v : Wire n g, ∀ X ∈ generatorsOfSize p 2 v, ∀ Y ∈ generatorsOfSize p 2 v,
      ∃ Z ∈ generatorsOfSize p 2 v,
        generatedSet p X ⊆ generatedSet p Z ∧ generatedSet p Y ⊆ generatedSet p Z := by
  intro v
  induction v using p.wellFounded_dag.transGen.induction with
  | h v ih =>
    intro X hX Y hY
    obtain ⟨hXcard, hXmin⟩ := mem_generatorsOfSize.mp hX
    obtain ⟨hYcard, hYmin⟩ := mem_generatorsOfSize.mp hY
    set A := generatedSet p X
    set B := generatedSet p Y
    set C_inter := frontier p (A ∩ B)
    set C_join := frontier p (generatedSet p (A ∪ B))
    have hfA : frontier p A = X := frontier_generatedSet_of_minimal hp hXmin
    have hfB : frontier p B = Y := frontier_generatedSet_of_minimal hp hYmin
    have hsubm : C_inter.card + C_join.card ≤ 4 := by
      have h := frontier_inter_card_add_frontier_join_card_le hp A B
      rw [hfA, hfB, hXcard, hYcard] at h
      exact h
    have hcl_inter : IsGenClosed p (A ∩ B) :=
      (isGenClosed_generatedSet p X).inter (isGenClosed_generatedSet p Y)
    have hcl_join : IsGenClosed p (generatedSet p (A ∪ B)) :=
      isGenClosed_generatedSet p (A ∪ B)
    have hv_inter : v ∈ generatedSet p C_inter := by
      rw [generatedSet_frontier hp hcl_inter]
      exact Finset.mem_inter.mpr ⟨hXmin.mem, hYmin.mem⟩
    have hv_join : v ∈ generatedSet p C_join := by
      rw [generatedSet_frontier hp hcl_join]
      exact subset_generatedSet p _ (Finset.mem_union_left _ hXmin.mem)
    have hCinter_pos : 1 ≤ C_inter.card := by
      by_contra h0
      have hE : C_inter = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hE, generatedSet_empty] at hv_inter
      exact Finset.notMem_empty v hv_inter
    by_cases h1 : C_inter.card = 1
    · -- Case 1: `C_inter = {d}` gives a strict 1-dominator `d < v` with `X, Y ∈ S_2(d)`.
      obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp h1
      have hvd : v ∈ generatedSet p {d} := hd_eq ▸ hv_inter
      have hd_mem_C : d ∈ C_inter := hd_eq ▸ Finset.mem_singleton_self d
      have hdAB : d ∈ A ∩ B := frontier_subset p (A ∩ B) hd_mem_C
      have hnX : v ∉ X := notMem_of_isMinimalGeneratorFor hXmin (by omega)
      have hnY : v ∉ Y := notMem_of_isMinimalGeneratorFor hYmin (by omega)
      have hvnC : v ∉ C_inter := (notMem_frontier_inter_and_join hp hXmin.mem hYmin.mem hnX hnY).1
      have hdv : d ≠ v := fun heq => hvnC (heq ▸ hd_mem_C)
      have htr : Relation.TransGen p.dag.Adj d v :=
        transGen_of_mem_generatedSet_singleton_ne hp hvd hdv
      have hXd : X ∈ generatorsOfSize p 2 d := by
        refine mem_generatorsOfSize.mpr
          ⟨hXcard, ⟨(Finset.mem_inter.mp hdAB).1, fun W hWX hdW => ?_⟩⟩
        exact hXmin.minimal W hWX
          (generatedSet_subset_of_subset p (Finset.singleton_subset_iff.mpr hdW) hvd)
      have hYd : Y ∈ generatorsOfSize p 2 d := by
        refine mem_generatorsOfSize.mpr
          ⟨hYcard, ⟨(Finset.mem_inter.mp hdAB).2, fun W hWY hdW => ?_⟩⟩
        exact hYmin.minimal W hWY
          (generatedSet_subset_of_subset p (Finset.singleton_subset_iff.mpr hdW) hvd)
      obtain ⟨Z, hZd, hXZ, hYZ⟩ := ih d htr X hXd Y hYd
      obtain ⟨hZcard, hZmin⟩ := mem_generatorsOfSize.mp hZd
      exact ⟨Z, mem_generatorsOfSize.mpr ⟨hZcard, hZmin.of_mem_generatedSet_singleton hp hvd⟩,
        hXZ, hYZ⟩
    · -- Case 2: `C_inter.card ≥ 2`, so `C_join.card ≤ 2`, and no element of `C_join` generates `v`.
      have hCjoin_le : C_join.card ≤ 2 := by omega
      have hCjoin_sub : C_join ⊆ X ∪ Y := by
        intro w hw
        have h3 := frontier_join_subset hp A B hw
        rw [hfA, hfB] at h3
        rcases Finset.mem_union.mp h3 with h12 | h3'
        · rcases Finset.mem_union.mp h12 with h1' | h2'
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp h1').1
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp h2').1
        · exact Finset.mem_union_left _ (Finset.mem_inter.mp h3').1
      have hno_sing : ∀ u ∈ C_join, v ∉ generatedSet p {u} := by
        intro u hu hvu
        rcases Finset.mem_union.mp (hCjoin_sub hu) with huX | huY
        · have hss : {u} ⊂ X := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.singleton_subset_iff.mpr huX, fun heq => by
              rw [← heq, Finset.card_singleton] at hXcard; omega⟩
          exact hXmin.minimal {u} hss hvu
        · have hss : {u} ⊂ Y := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.singleton_subset_iff.mpr huY, fun heq => by
              rw [← heq, Finset.card_singleton] at hYcard; omega⟩
          exact hYmin.minimal {u} hss hvu
      have hCjoin_card : C_join.card = 2 := by
        have hge2 : 2 ≤ C_join.card := by
          by_contra hlt
          have hle1 : C_join.card ≤ 1 := by omega
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1'
          · rw [Finset.card_eq_zero.mp h0, generatedSet_empty] at hv_join
            exact Finset.notMem_empty v hv_join
          · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1'
            exact hno_sing u (hu_eq ▸ Finset.mem_singleton_self u) (hu_eq ▸ hv_join)
        omega
      have hCjoin_min : IsMinimalGeneratorFor p v C_join := by
        refine ⟨hv_join, fun W hW hvW => ?_⟩
        have hWlt : W.card < 2 := hCjoin_card ▸ Finset.card_lt_card hW
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hWlt) with h0 | h1'
        · rw [Finset.card_eq_zero.mp h0, generatedSet_empty] at hvW
          exact Finset.notMem_empty v hvW
        · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1'
          exact hno_sing u (hW.subset (hu_eq ▸ Finset.mem_singleton_self u)) (hu_eq ▸ hvW)
      refine ⟨C_join, mem_generatorsOfSize.mpr ⟨hCjoin_card, hCjoin_min⟩, ?_, ?_⟩
      · rw [generatedSet_frontier hp hcl_join]
        exact Finset.subset_union_left.trans (subset_generatedSet p (A ∪ B))
      · rw [generatedSet_frontier hp hcl_join]
        exact Finset.subset_union_right.trans (subset_generatedSet p (A ∪ B))

/-- **Theorem 1 (`thm:2-principal`, `main.tex:634-636`)**: For every wire `v` with `S_2(v) ≠ ∅`
in a positive-arity program (even of arbitrary fan-in), there exists `X ∈ S_2(v)` such that
`g(Y) ⊆ g(X)` for all `Y ∈ S_2(v)`. -/
theorem exists_maximal_generator_two {p : Program σ n g} (hp : HasPositiveArity p)
    {v : Wire n g} (hne : (generatorsOfSize p 2 v).Nonempty) :
    ∃ X ∈ generatorsOfSize p 2 v, ∀ Y ∈ generatorsOfSize p 2 v,
      generatedSet p Y ⊆ generatedSet p X := by
  obtain ⟨X, hX, hXmax⟩ :=
    Finset.exists_max_image (generatorsOfSize p 2 v) (fun Y => (generatedSet p Y).card) hne
  refine ⟨X, hX, fun Y hY => ?_⟩
  obtain ⟨Z, hZ, hXZ, hYZ⟩ := exists_upper_bound_two hp v X hX Y hY
  have hcard : (generatedSet p Z).card ≤ (generatedSet p X).card := hXmax Z hZ
  have hZX : generatedSet p Z = generatedSet p X :=
    (Finset.eq_of_subset_of_card_le hXZ hcard).symm
  exact hZX ▸ hYZ

end TheoremOne

end Papers.arxiv_2503_19103
