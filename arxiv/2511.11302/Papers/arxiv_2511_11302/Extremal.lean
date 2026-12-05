module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junqing Cai, Guanghui Wang, Yun Wang,
   Zhiwei Zhang, "Ore-type condition for antidirected Hamilton cycles in oriented graphs",
   arXiv:2511.11302, https://arxiv.org/abs/2511.11302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11302.Defs

import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Embedding.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Constructions for Ore-Type Antidirected Hamiltonicity

Formalizes Proposition 1.4 and Section 5 (`\label{PROP-degreesharp}`, Table 1
`\label{TAB-degreesharp}`, Figure 2 `\label{FIG-degreesharp}`) of *Ore-type condition for
antidirected Hamilton cycles in oriented graphs* (`arXiv:2511.11302`), together with the sharp
`n = 4` boundary:

1. **Almost-regular tournaments (`almostRegularTournament`)**:
   explicit tournament on `Fin m` in which every vertex has out-degree and in-degree at least
   `(m - 1) / 2` (and equal to `s` when `m = 2 * s + 1`).
2. **Extremal families (Figure 2(a)–(c) and Table 1)**:
   - `extremalGraphA s` on `8 * s + 6` vertices (`σ_{+-} = 6 * s + 4`),
   - `extremalGraphB s` on `4 * s` vertices for `2 ≤ s` (`σ_{+-} = 3 * s`),
   - `extremalGraphC s` on `4 * s + 2` vertices for `1 ≤ s` (`σ_{+-} = 3 * s + 1`),
   each proved oriented, of exact Ore-type invariant `σ_{+-}`, and free of antidirected Hamilton
   cycles (`exists_sharp_no_antiDirectedHamiltonCycle` for all even `n ≥ 6`).
3. **Exact `n = 4` boundary (`no_oriented_graph_fin4_oreSum_ge_three`)**:
   every `4`-vertex oriented graph satisfies `σ_{+-}(D) < 3`, so `⌈(3 * 4 + 2) / 4⌉ - 1 = 3` is
   unattainable at `n = 4` (corresponding to Figure 2(b) at `s = 1` needing `|C| = 1` with both
   an in- and out-neighbor in `C`).

## Main declarations

- `Papers.arxiv_2511_11302.almostRegularTournament`
- `Papers.arxiv_2511_11302.extremalGraphA`
- `Papers.arxiv_2511_11302.extremalGraphB`
- `Papers.arxiv_2511_11302.extremalGraphC`
- `Papers.arxiv_2511_11302.extremalGraphA_isOriented`
- `Papers.arxiv_2511_11302.extremalGraphA_oreSum`
- `Papers.arxiv_2511_11302.not_hasAntiDirectedHamiltonCycle_extremalGraphA`
- `Papers.arxiv_2511_11302.extremalGraphB_isOriented`
- `Papers.arxiv_2511_11302.extremalGraphB_oreSum`
- `Papers.arxiv_2511_11302.not_hasAntiDirectedHamiltonCycle_extremalGraphB`
- `Papers.arxiv_2511_11302.extremalGraphC_isOriented`
- `Papers.arxiv_2511_11302.extremalGraphC_oreSum`
- `Papers.arxiv_2511_11302.not_hasAntiDirectedHamiltonCycle_extremalGraphC`
- `Papers.arxiv_2511_11302.exists_sharp_no_antiDirectedHamiltonCycle`
- `Papers.arxiv_2511_11302.no_oriented_graph_fin4_oreSum_ge_three`

## Source correspondence

- `arXiv:2511.11302`
  `Ore-type_condition_for_antidirected_Hamilton_cycles_in_oriented_graphs.tex`:
  - Section 1 & Section 5: `almostRegularTournament`, `extremalGraphA`, `extremalGraphB`,
    `extremalGraphC`, `exists_sharp_no_antiDirectedHamiltonCycle`, and the `n = 4` boundary
    theorem `no_oriented_graph_fin4_oreSum_ge_three`.

## Formalization Notes

- Proposition 1.4 (`\label{PROP-degreesharp}`, line 216 and Section 5, line 877) states the
  construction for "any even integer `n ≥ 4`", whereas Table 1 and
  Figure 2 cover `n = 8 * s + 6 ≥ 6`, `n = 4 * s ≥ 8` (`s ≥ 2`, as
  `s = 1` gives `|C| = 1` where `a ∈ A` cannot have two distinct neighbors in `C`), and
  `n = 4 * s + 2 ≥ 6` (`s ≥ 1`). In fact `no_oriented_graph_fin4_oreSum_ge_three` shows that no
  oriented graph on `4` vertices has `σ_{+-}(D) ≥ 3 = ⌈(3 * 4 + 2) / 4⌉ - 1`.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2511_11302

/-! ### Section 1: Almost-Regular Tournaments -/

section AlmostRegularTournament

private lemma mod_eq_sub_ite {a m : ℕ} (ha : a < 2 * m) :
    a % m = if a < m then a else a - m := by
  by_cases h : a < m
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), Nat.mod_eq_of_lt h]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
    have hsub : a - m < m := by omega
    have heq : a = (a - m) + m := by omega
    conv_lhs => rw [heq]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]

/-- Canonical almost-regular tournament on `Fin m`: for `i ≠ j`, `i → j` when the cyclic distance
`d = (j - i) mod m` satisfies `d ≤ (m - 1) / 2` (or `2 * d = m` with `i < j` when `m` is even). -/
def almostRegularTournament (m : ℕ) : Digraph (Fin m) where
  Adj i j := i ≠ j ∧
    ((j.val + m - i.val) % m ≤ (m - 1) / 2 ∨
      (2 * ((j.val + m - i.val) % m) = m ∧ i.val < j.val))

@[simp] theorem almostRegularTournament_adj (m : ℕ) (i j : Fin m) :
    (almostRegularTournament m).Adj i j ↔ i ≠ j ∧
      ((j.val + m - i.val) % m ≤ (m - 1) / 2 ∨
        (2 * ((j.val + m - i.val) % m) = m ∧ i.val < j.val)) := .rfl

private lemma cycDist_add_symm {m : ℕ} {i j : Fin m} (hne : i ≠ j) :
    (j.val + m - i.val) % m + (i.val + m - j.val) % m = m := by
  have hi := i.isLt; have hj := j.isLt
  have hval : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
  rw [mod_eq_sub_ite (by omega), mod_eq_sub_ite (by omega)]
  split_ifs <;> omega

/-- `almostRegularTournament m` is an oriented digraph for every `m`. -/
theorem almostRegularTournament_isOriented (m : ℕ) :
    (almostRegularTournament m).IsOriented := by
  intro i j hij hji
  rcases hij with ⟨hne, h1⟩; rcases hji with ⟨_, h2⟩
  have hsum := cycDist_add_symm hne
  rcases h1 with h1 | ⟨h1, hlt1⟩ <;> rcases h2 with h2 | ⟨h2, hlt2⟩ <;> omega

/-- `almostRegularTournament m` is a tournament for every `m`. -/
theorem almostRegularTournament_isTournament (m : ℕ) :
    (almostRegularTournament m).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨(almostRegularTournament_isOriented m).isLoopless, fun i j hne ↦ ?_⟩
  refine ⟨fun hij hji ↦ almostRegularTournament_isOriented m hij hji, fun hnot ↦ ?_⟩
  have hsum := cycDist_add_symm hne
  have hval : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
  by_cases h1 : (j.val + m - i.val) % m ≤ (m - 1) / 2
  · exact ⟨hne, .inl h1⟩
  · by_cases h2 : (i.val + m - j.val) % m ≤ (m - 1) / 2
    · exact absurd ⟨hne.symm, .inl h2⟩ hnot
    · by_cases hlt : i.val < j.val
      · exact ⟨hne, .inr ⟨by omega, hlt⟩⟩
      · exact absurd ⟨hne.symm, .inr ⟨by omega, by omega⟩⟩ hnot

/-- Every vertex in `almostRegularTournament m` has out-degree at least `(m - 1) / 2`. -/
theorem half_sub_one_le_almostRegularTournament_outDegree (m : ℕ) (i : Fin m) :
    (m - 1) / 2 ≤ (almostRegularTournament m).outDegree i := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact i.elim0
  let f : Fin ((m - 1) / 2) → Fin m := fun k ↦
    ⟨(i.val + k.val + 1) % m, Nat.mod_lt _ hm⟩
  have hinj : Injective f := fun k₁ k₂ heq ↦ by
    have hv := congrArg Fin.val heq; dsimp [f] at hv
    have hi := i.isLt; have hk1 := k₁.isLt; have hk2 := k₂.isLt
    rw [mod_eq_sub_ite (by omega), mod_eq_sub_ite (by omega)] at hv
    split_ifs at hv <;> exact Fin.ext (by omega)
  have hsub : Finset.univ.image f ⊆
      Finset.univ.filter (fun j ↦ (almostRegularTournament m).Adj i j) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, .inl ?_⟩
    · intro hEq
      have hv := congrArg Fin.val hEq; dsimp [f] at hv
      have hi := i.isLt; have hk := k.isLt
      rw [mod_eq_sub_ite (by omega)] at hv
      split_ifs at hv <;> omega
    · dsimp [f]; have hi := i.isLt; have hk := k.isLt
      have hmod1 : (i.val + k.val + 1) % m =
          if i.val + k.val + 1 < m then i.val + k.val + 1 else i.val + k.val + 1 - m :=
        mod_eq_sub_ite (by omega)
      rw [hmod1]
      split_ifs
      · have h2 : (i.val + k.val + 1 + m - i.val) % m = (k.val + 1) % m := by
          rw [show i.val + k.val + 1 + m - i.val = (k.val + 1) + m by omega, Nat.add_mod_right]
        rw [h2, Nat.mod_eq_of_lt (by omega)]; omega
      · have h2 : (i.val + k.val + 1 - m + m - i.val) % m = (k.val + 1) % m := by
          rw [show i.val + k.val + 1 - m + m - i.val = k.val + 1 by omega]
        rw [h2, Nat.mod_eq_of_lt (by omega)]; omega
  calc (m - 1) / 2 = #(Finset.univ.image f) := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    _ ≤ #(Finset.univ.filter (fun j ↦ (almostRegularTournament m).Adj i j)) :=
        Finset.card_le_card hsub
    _ = (almostRegularTournament m).outDegree i := by
        rw [Digraph.outDegree_eq_card_filter]

private lemma almostRegularTournament_rev_adj (m : ℕ) (i j : Fin m) :
    (almostRegularTournament m).Adj j.rev i.rev ↔ (almostRegularTournament m).Adj i j := by
  simp only [almostRegularTournament_adj, ne_eq, Fin.rev_inj, Fin.val_rev]
  have hi := i.isLt; have hj := j.isLt
  have hdist : (m - (i.val + 1) + m - (m - (j.val + 1))) % m = (j.val + m - i.val) % m := by
    congr 1; omega
  rw [hdist]
  constructor
  · rintro ⟨hne, h | ⟨hd, hlt⟩⟩
    · exact ⟨Ne.symm hne, .inl h⟩
    · exact ⟨Ne.symm hne, .inr ⟨hd, by omega⟩⟩
  · rintro ⟨hne, h | ⟨hd, hlt⟩⟩
    · exact ⟨Ne.symm hne, .inl h⟩
    · exact ⟨Ne.symm hne, .inr ⟨hd, by omega⟩⟩

/-- Every vertex in `almostRegularTournament m` has in-degree at least `(m - 1) / 2`. -/
theorem half_sub_one_le_almostRegularTournament_inDegree (m : ℕ) (i : Fin m) :
    (m - 1) / 2 ≤ (almostRegularTournament m).inDegree i := by
  classical
  have hcard : (almostRegularTournament m).inDegree i =
      (almostRegularTournament m).outDegree i.rev := by
    rw [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
    refine Finset.card_bij (fun j _ ↦ j.rev) ?_ (fun _ _ _ _ h ↦ Fin.rev_injective h) ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (almostRegularTournament_rev_adj m j i).mpr hj
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      refine ⟨k.rev, ?_, Fin.rev_rev k⟩
      rw [← almostRegularTournament_rev_adj, Fin.rev_rev]; exact hk
  rw [hcard]
  exact half_sub_one_le_almostRegularTournament_outDegree m i.rev

/-- In `almostRegularTournament (2 * s + 1)`, every vertex has out-degree `s`. -/
theorem almostRegularTournament_outDegree_of_odd (s : ℕ) (i : Fin (2 * s + 1)) :
    (almostRegularTournament (2 * s + 1)).outDegree i = s := by
  have h1 := half_sub_one_le_almostRegularTournament_outDegree (2 * s + 1) i
  have h2 := half_sub_one_le_almostRegularTournament_inDegree (2 * s + 1) i
  have h3 := (almostRegularTournament_isTournament (2 * s + 1)).outDegree_add_inDegree i
  simp only [Fintype.card_fin] at h3; omega

/-- In `almostRegularTournament (2 * s + 1)`, every vertex has in-degree `s`. -/
theorem almostRegularTournament_inDegree_of_odd (s : ℕ) (i : Fin (2 * s + 1)) :
    (almostRegularTournament (2 * s + 1)).inDegree i = s := by
  have h1 := half_sub_one_le_almostRegularTournament_outDegree (2 * s + 1) i
  have h2 := half_sub_one_le_almostRegularTournament_inDegree (2 * s + 1) i
  have h3 := (almostRegularTournament_isTournament (2 * s + 1)).outDegree_add_inDegree i
  simp only [Fintype.card_fin] at h3; omega

end AlmostRegularTournament

/-! ### Section 2: Sum-Type Degree Splitting and Alternating-Cycle Walk Helpers -/

section Helpers

attribute [local instance] Classical.propDecidable

private lemma outDegreeIn_image_emb {α V : Type*} [Fintype α] [DecidableEq V]
    (D : Digraph V) (u : V) (e : α ↪ V) :
    outDegreeIn D u (Finset.univ.image e) =
      #(Finset.univ.filter fun a : α ↦ D.Adj u (e a)) := by
  have hcard : ∀ S : Finset V, outDegreeIn D u S = #(S.filter fun v ↦ D.Adj u v) := by
    intro S; change #(outNeighborsIn D u S) = _; congr 1
  rw [hcard]
  refine Finset.card_bij (fun v hv ↦ (Finset.mem_image.mp (Finset.mem_filter.mp hv).1).choose)
    ?_ ?_ ?_
  · intro v hv
    have hspec := (Finset.mem_image.mp (Finset.mem_filter.mp hv).1).choose_spec.2
    have hadj : D.Adj u v := (Finset.mem_filter.mp hv).2
    rw [← hspec] at hadj
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hadj
  · intro v₁ hv₁ v₂ hv₂ h
    have h1 := (Finset.mem_image.mp (Finset.mem_filter.mp hv₁).1).choose_spec.2
    have h2 := (Finset.mem_image.mp (Finset.mem_filter.mp hv₂).1).choose_spec.2
    rw [← h1, ← h2, h]
  · intro a ha
    have hadj : D.Adj u (e a) := (Finset.mem_filter.mp ha).2
    have hm : e a ∈ (Finset.univ.image e).filter (fun v ↦ D.Adj u v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ a), hadj⟩
    exact ⟨e a, hm, e.injective (Finset.mem_image.mp (Finset.mem_filter.mp hm).1).choose_spec.2⟩

private lemma inDegreeIn_image_emb {α V : Type*} [Fintype α] [DecidableEq V]
    (D : Digraph V) (v : V) (e : α ↪ V) :
    inDegreeIn D v (Finset.univ.image e) =
      #(Finset.univ.filter fun a : α ↦ D.Adj (e a) v) := by
  simpa using outDegreeIn_image_emb D.reverse v e

private lemma outDegreeIn_image_inl {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (D : Digraph (α ⊕ β)) (u : α ⊕ β) :
    outDegreeIn D u (Finset.univ.image Sum.inl) =
      #(Finset.univ.filter fun a : α ↦ D.Adj u (.inl a)) := by
  have heq : Finset.univ.image (Sum.inl : α → α ⊕ β) =
      Finset.univ.image (⇑(Function.Embedding.inl : α ↪ α ⊕ β)) := by
    ext x; simp
  rw [heq]
  exact outDegreeIn_image_emb D u Function.Embedding.inl

private lemma inDegreeIn_image_inl {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (D : Digraph (α ⊕ β)) (v : α ⊕ β) :
    inDegreeIn D v (Finset.univ.image Sum.inl) =
      #(Finset.univ.filter fun a : α ↦ D.Adj (.inl a) v) := by
  have heq : Finset.univ.image (Sum.inl : α → α ⊕ β) =
      Finset.univ.image (⇑(Function.Embedding.inl : α ↪ α ⊕ β)) := by
    ext x; simp
  rw [heq]
  exact inDegreeIn_image_emb D v Function.Embedding.inl

private lemma outDegree_sum_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (D : Digraph (α ⊕ β)) (u : α ⊕ β) :
    D.outDegree u =
      outDegreeIn D u (Finset.univ.image Sum.inl) +
        outDegreeIn D u (Finset.univ.image Sum.inr) := by
  classical
  have hdisj : Disjoint (Finset.univ.image (Sum.inl : α → α ⊕ β))
      (Finset.univ.image (Sum.inr : β → α ⊕ β)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, h⟩; cases h
  have hunion : (Finset.univ.image (Sum.inl : α → α ⊕ β)) ∪
      (Finset.univ.image (Sum.inr : β → α ⊕ β)) = Finset.univ := by
    ext x; cases x <;> simp
  rw [← outDegreeIn_univ, ← hunion, outDegreeIn_union_of_disjoint D u hdisj]

private lemma outDegree_sum3_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (D : Digraph (α ⊕ β ⊕ γ)) (u : α ⊕ β ⊕ γ) :
    D.outDegree u =
      outDegreeIn D u (Finset.univ.image Sum.inl) +
      outDegreeIn D u (Finset.univ.image (Function.Embedding.inl.trans Function.Embedding.inr)) +
      outDegreeIn D u (Finset.univ.image
        (Function.Embedding.inr.trans Function.Embedding.inr)) := by
  classical
  have hdisj : Disjoint
      (Finset.univ.image (Function.Embedding.inl.trans Function.Embedding.inr : β ↪ α ⊕ β ⊕ γ))
      (Finset.univ.image
        (Function.Embedding.inr.trans Function.Embedding.inr : γ ↪ α ⊕ β ⊕ γ)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩; cases h
  have hunion : Finset.univ.image (Sum.inr : β ⊕ γ → α ⊕ β ⊕ γ) =
      Finset.univ.image (Function.Embedding.inl.trans Function.Embedding.inr) ∪
      Finset.univ.image (Function.Embedding.inr.trans Function.Embedding.inr) := by
    ext x; rcases x with a | b | c <;> simp
  simp only [outDegree_sum_eq, hunion, outDegreeIn_union_of_disjoint D u hdisj, add_assoc]

private lemma inDegree_sum3_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (D : Digraph (α ⊕ β ⊕ γ)) (v : α ⊕ β ⊕ γ) :
    D.inDegree v =
      inDegreeIn D v (Finset.univ.image Sum.inl) +
      inDegreeIn D v (Finset.univ.image (Function.Embedding.inl.trans Function.Embedding.inr)) +
      inDegreeIn D v (Finset.univ.image (Function.Embedding.inr.trans Function.Embedding.inr)) := by
  simpa using outDegree_sum3_eq D.reverse v

private lemma outDegree_sum4_eq {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (D : Digraph (α ⊕ β ⊕ γ ⊕ δ)) (u : α ⊕ β ⊕ γ ⊕ δ) :
    D.outDegree u =
      outDegreeIn D u (Finset.univ.image Sum.inl) +
      outDegreeIn D u (Finset.univ.image (Function.Embedding.inl.trans Function.Embedding.inr)) +
      outDegreeIn D u (Finset.univ.image
        ((Function.Embedding.inl.trans Function.Embedding.inr).trans Function.Embedding.inr)) +
      outDegreeIn D u (Finset.univ.image
        ((Function.Embedding.inr.trans Function.Embedding.inr).trans Function.Embedding.inr)) := by
  classical
  have hdisj : Disjoint
      (Finset.univ.image ((Function.Embedding.inl.trans Function.Embedding.inr).trans
        Function.Embedding.inr : γ ↪ α ⊕ β ⊕ γ ⊕ δ))
      (Finset.univ.image ((Function.Embedding.inr.trans Function.Embedding.inr).trans
        Function.Embedding.inr : δ ↪ α ⊕ β ⊕ γ ⊕ δ)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩; cases h
  have hunion : Finset.univ.image
      (Function.Embedding.inr.trans Function.Embedding.inr : γ ⊕ δ ↪ α ⊕ β ⊕ γ ⊕ δ) =
      Finset.univ.image ((Function.Embedding.inl.trans Function.Embedding.inr).trans
        Function.Embedding.inr) ∪
      Finset.univ.image ((Function.Embedding.inr.trans Function.Embedding.inr).trans
        Function.Embedding.inr) := by
    ext x; rcases x with a | b | c | d <;> simp
  have h3 := outDegree_sum3_eq D u
  rw [hunion, outDegreeIn_union_of_disjoint D u hdisj] at h3
  linarith

private lemma inDegree_sum4_eq {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (D : Digraph (α ⊕ β ⊕ γ ⊕ δ)) (v : α ⊕ β ⊕ γ ⊕ δ) :
    D.inDegree v =
      inDegreeIn D v (Finset.univ.image Sum.inl) +
      inDegreeIn D v (Finset.univ.image (Function.Embedding.inl.trans Function.Embedding.inr)) +
      inDegreeIn D v (Finset.univ.image
        ((Function.Embedding.inl.trans Function.Embedding.inr).trans Function.Embedding.inr)) +
      inDegreeIn D v (Finset.univ.image
        ((Function.Embedding.inr.trans Function.Embedding.inr).trans Function.Embedding.inr)) := by
  simpa using outDegree_sum4_eq D.reverse v

private lemma orientedCycle_anti_dir_succ {n : ℕ} (hn : 3 ≤ n) {dirs : ZMod n → Bool}
    (hanti : (Digraph.orientedCycle n dirs).IsAntiDirected) (i : ZMod n) :
    dirs (i + 1) = !dirs i := by
  have hne : i + 1 + 1 ≠ i := fun h ↦ by
    have h2 : (2 : ZMod n) = 0 := by
      calc (2 : ZMod n) = (i + 1 + 1) - i := by ring
        _ = 0 := sub_eq_zero.mpr h
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 n).mp h2); omega
  cases hd1 : dirs i <;> cases hd2 : dirs (i + 1) <;>
    simp only [Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true]
  · exact hanti (i + 1 + 1) (i + 1) i ⟨.inr ⟨rfl, hd2⟩, .inr ⟨rfl, hd1⟩⟩
  · exact hanti i (i + 1) (i + 1 + 1) ⟨.inl ⟨rfl, hd1⟩, .inl ⟨rfl, hd2⟩⟩

private lemma orientedCycle_anti_dir_add_nat {n : ℕ} (hn : 3 ≤ n) {dirs : ZMod n → Bool}
    (hanti : (Digraph.orientedCycle n dirs).IsAntiDirected) (i : ZMod n) (k : ℕ) :
    dirs (i + (k : ZMod n)) = if Even k then dirs i else !dirs i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, orientedCycle_anti_dir_succ hn hanti, ih]
    by_cases hev : Even k
    · have hodd : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hev
      simp [hev, hodd]
    · have hev1 : Even (k + 1) := by rw [Nat.even_add_one]; exact hev
      simp [hev, hev1]

private lemma orientedCycle_alt_fwd {V : Type*} {D : Digraph V} {n : ℕ} (hn : 3 ≤ n)
    {dirs : ZMod n → Bool} (hanti : (Digraph.orientedCycle n dirs).IsAntiDirected)
    (f : (Digraph.orientedCycle n dirs).Copy D) (P Q : V → Prop)
    (hPQ : ∀ u v, P u → D.Adj u v → Q v) (hQP : ∀ v w, Q v → D.Adj w v → P w)
    (i : ZMod n) (hPi : P (f i)) (hdir : dirs i = true) (k : ℕ) :
    (Even k → P (f (i + (k : ZMod n)))) ∧ (¬ Even k → Q (f (i + (k : ZMod n)))) := by
  induction k with
  | zero => simp [hPi]
  | succ k ih =>
    have hd := orientedCycle_anti_dir_add_nat hn hanti i k
    rw [hdir] at hd
    by_cases hev : Even k
    · have hodd : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hev
      simp only [hev, ↓reduceIte] at hd
      have hadj := f.map_adj ((Digraph.orientedCycle_adj n dirs
        (i + (k : ZMod n)) (i + (k : ZMod n) + 1)).mpr (.inl ⟨rfl, hd⟩))
      rw [Nat.cast_succ, ← add_assoc]
      exact ⟨fun h ↦ absurd h hodd, fun _ ↦ hPQ _ _ (ih.1 hev) hadj⟩
    · have hev1 : Even (k + 1) := by rw [Nat.even_add_one]; exact hev
      simp only [hev, ↓reduceIte, Bool.not_true] at hd
      have hadj := f.map_adj ((Digraph.orientedCycle_adj n dirs
        (i + (k : ZMod n) + 1) (i + (k : ZMod n))).mpr (.inr ⟨rfl, hd⟩))
      rw [Nat.cast_succ, ← add_assoc]
      exact ⟨fun _ ↦ hQP _ _ (ih.2 hev) hadj, fun h ↦ absurd hev1 h⟩

end Helpers

/-! ### Section 3: Extremal Construction (a) on `8 * s + 6` Vertices -/

section ExtremalA

attribute [local instance] Classical.propDecidable

/-- Canonical orientation of `K_{m, m}` between `B` and `D` in Figure 2(a): `b → d` iff
`(d - b) mod m < m / 2`. -/
def bipTournamentAdj (m : ℕ) (b d : Fin m) : Prop :=
  (d.val + m - b.val) % m < m / 2

/-- Extremal oriented graph from Figure 2(a) and Table 1 row 1 on `8 * s + 6` vertices with
`σ_{+-} = 6 * s + 4` and no antidirected Hamilton cycle. -/
def extremalGraphA (s : ℕ) :
    Digraph (Fin (2 * s + 1) ⊕ Fin (2 * s + 2) ⊕ Fin (2 * s + 1) ⊕ Fin (2 * s + 2)) where
  Adj u v := match u, v with
    | .inl a₁, .inl a₂ => (almostRegularTournament (2 * s + 1)).Adj a₁ a₂
    | .inl _, .inr (.inl _) => True
    | .inr (.inl _), .inr (.inr (.inl _)) => True
    | .inr (.inl b), .inr (.inr (.inr d)) => bipTournamentAdj (2 * s + 2) b d
    | .inr (.inr (.inl c₁)), .inr (.inr (.inl c₂)) =>
        (almostRegularTournament (2 * s + 1)).Adj c₁ c₂
    | .inr (.inr (.inl _)), .inr (.inr (.inr _)) => True
    | .inr (.inr (.inr _)), .inl _ => True
    | .inr (.inr (.inr d)), .inr (.inl b) => ¬ bipTournamentAdj (2 * s + 2) b d
    | _, _ => False

/-- `extremalGraphA s` is an oriented digraph for every `s`. -/
theorem extremalGraphA_isOriented (s : ℕ) : (extremalGraphA s).IsOriented := by
  intro u v huv hvu
  rcases u with a₁ | b₁ | c₁ | d₁ <;> rcases v with a₂ | b₂ | c₂ | d₂ <;>
    simp only [extremalGraphA] at huv hvu
  · exact almostRegularTournament_isOriented (2 * s + 1) huv hvu
  · exact hvu huv
  · exact almostRegularTournament_isOriented (2 * s + 1) huv hvu
  · exact huv hvu

private lemma card_bipTournament_out (s : ℕ) (b : Fin (2 * s + 2)) :
    #(Finset.univ.filter fun d : Fin (2 * s + 2) ↦ bipTournamentAdj (2 * s + 2) b d) = s + 1 := by
  let f : Fin (s + 1) → Fin (2 * s + 2) := fun k ↦
    ⟨(b.val + k.val) % (2 * s + 2), Nat.mod_lt _ (by omega)⟩
  have hinj : Injective f := fun k₁ k₂ heq ↦ by
    have hv := congrArg Fin.val heq; dsimp [f] at hv
    have hb : b.val < 2 * s + 2 := b.isLt
    have hk1 := k₁.isLt; have hk2 := k₂.isLt
    rw [mod_eq_sub_ite (by omega), mod_eq_sub_ite (by omega)] at hv
    split_ifs at hv <;> exact Fin.ext (by omega)
  have heq : Finset.univ.filter (fun d : Fin (2 * s + 2) ↦ bipTournamentAdj (2 * s + 2) b d) =
      Finset.univ.image f := by
    ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hd; dsimp only [bipTournamentAdj] at hd
      have hb : b.val < 2 * s + 2 := b.isLt
      have hd' : d.val < 2 * s + 2 := d.isLt
      have hdiv : (2 * s + 2) / 2 = s + 1 := by omega
      rw [hdiv] at hd
      refine ⟨⟨(d.val + (2 * s + 2) - b.val) % (2 * s + 2), hd⟩, Fin.ext ?_⟩
      dsimp [f]
      by_cases hbd : b.val ≤ d.val
      · have h1 : (d.val + (2 * s + 2) - b.val) % (2 * s + 2) = d.val - b.val := by
          rw [show d.val + (2 * s + 2) - b.val = (d.val - b.val) + (2 * s + 2) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show b.val + (d.val - b.val) = d.val by omega, Nat.mod_eq_of_lt hd']
      · have h1 : (d.val + (2 * s + 2) - b.val) % (2 * s + 2) =
            d.val + (2 * s + 2) - b.val := Nat.mod_eq_of_lt (by omega)
        rw [h1, show b.val + (d.val + (2 * s + 2) - b.val) = d.val + (2 * s + 2) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hd']
    · rintro ⟨k, hk_eq⟩
      rw [← hk_eq]; dsimp only [bipTournamentAdj]
      have hfk : (f k).val = (b.val + k.val) % (2 * s + 2) := rfl
      rw [hfk]
      have hb : b.val < 2 * s + 2 := b.isLt
      have hk := k.isLt
      have hmod1 : (b.val + k.val) % (2 * s + 2) =
          if b.val + k.val < 2 * s + 2 then b.val + k.val else b.val + k.val - (2 * s + 2) :=
        mod_eq_sub_ite (by omega)
      rw [hmod1]
      split_ifs
      · rw [show b.val + k.val + (2 * s + 2) - b.val = k.val + (2 * s + 2) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [show b.val + k.val - (2 * s + 2) + (2 * s + 2) - b.val = k.val by omega,
          Nat.mod_eq_of_lt (by omega)]
        omega
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_fin]

private lemma card_bipTournament_in (s : ℕ) (d : Fin (2 * s + 2)) :
    #(Finset.univ.filter fun b : Fin (2 * s + 2) ↦ bipTournamentAdj (2 * s + 2) b d) = s + 1 := by
  let f : Fin (s + 1) → Fin (2 * s + 2) := fun k ↦
    ⟨(d.val + (2 * s + 2) - k.val) % (2 * s + 2), Nat.mod_lt _ (by omega)⟩
  have hinj : Injective f := fun k₁ k₂ heq ↦ by
    have hv := congrArg Fin.val heq; dsimp [f] at hv
    have hd : d.val < 2 * s + 2 := d.isLt
    have hk1 := k₁.isLt; have hk2 := k₂.isLt
    rw [mod_eq_sub_ite (by omega), mod_eq_sub_ite (by omega)] at hv
    split_ifs at hv <;> exact Fin.ext (by omega)
  have heq : Finset.univ.filter (fun b : Fin (2 * s + 2) ↦ bipTournamentAdj (2 * s + 2) b d) =
      Finset.univ.image f := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hb; dsimp only [bipTournamentAdj] at hb
      have hb' : b.val < 2 * s + 2 := b.isLt
      have hd : d.val < 2 * s + 2 := d.isLt
      have hdiv : (2 * s + 2) / 2 = s + 1 := by omega
      rw [hdiv] at hb
      refine ⟨⟨(d.val + (2 * s + 2) - b.val) % (2 * s + 2), hb⟩, Fin.ext ?_⟩
      dsimp [f]
      by_cases hbd : b.val ≤ d.val
      · have h1 : (d.val + (2 * s + 2) - b.val) % (2 * s + 2) = d.val - b.val := by
          rw [show d.val + (2 * s + 2) - b.val = (d.val - b.val) + (2 * s + 2) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show d.val + (2 * s + 2) - (d.val - b.val) = b.val + (2 * s + 2) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hb']
      · have h1 : (d.val + (2 * s + 2) - b.val) % (2 * s + 2) =
            d.val + (2 * s + 2) - b.val := Nat.mod_eq_of_lt (by omega)
        rw [h1, show d.val + (2 * s + 2) - (d.val + (2 * s + 2) - b.val) = b.val by omega,
          Nat.mod_eq_of_lt hb']
    · rintro ⟨k, hk_eq⟩
      rw [← hk_eq]; dsimp only [bipTournamentAdj]
      have hfk : (f k).val = (d.val + (2 * s + 2) - k.val) % (2 * s + 2) := rfl
      rw [hfk]
      have hd : d.val < 2 * s + 2 := d.isLt
      have hk := k.isLt
      have hmod1 : (d.val + (2 * s + 2) - k.val) % (2 * s + 2) =
          if d.val + (2 * s + 2) - k.val < 2 * s + 2 then
            d.val + (2 * s + 2) - k.val
          else d.val + (2 * s + 2) - k.val - (2 * s + 2) :=
        mod_eq_sub_ite (by omega)
      rw [hmod1]
      split_ifs
      · rw [show d.val + (2 * s + 2) - (d.val + (2 * s + 2) - k.val) = k.val by omega,
          Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [show d.val + (2 * s + 2) - (d.val + (2 * s + 2) - k.val - (2 * s + 2)) =
          k.val + (2 * s + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_fin]

private lemma card_filter_congr_def {α : Type*} [Fintype α] {p : α → Prop} (q : α → Prop)
    {dp : DecidablePred p} [dq : DecidablePred q] (h : p = q := by rfl) :
    @Finset.card α (@Finset.filter α p dp Finset.univ) =
      @Finset.card α (@Finset.filter α q dq Finset.univ) := by
  subst h; congr 1; ext a; simp

private lemma card_filter_eq_zero {α : Type*} [Fintype α] {p : α → Prop}
    {dp : DecidablePred p} (h : ∀ a, ¬ p a) :
    @Finset.card α (@Finset.filter α p dp Finset.univ) = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro a _; exact h a

private lemma card_filter_eq_card {α : Type*} [Fintype α] {p : α → Prop}
    {dp : DecidablePred p} (h : ∀ a, p a) :
    @Finset.card α (@Finset.filter α p dp Finset.univ) = Fintype.card α := by
  have heq : @Finset.filter α p dp Finset.univ = Finset.univ := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact h a
  rw [heq, Finset.card_univ]

private lemma card_not_bipTournament_out (s : ℕ) (b : Fin (2 * s + 2))
    {p : Fin (2 * s + 2) → Prop} {dp : DecidablePred p}
    (h : ∀ d : Fin (2 * s + 2), p d ↔ ¬ bipTournamentAdj (2 * s + 2) b d) :
    @Finset.card _ (@Finset.filter _ p dp Finset.univ) = s + 1 := by
  have heq : @Finset.filter _ p dp Finset.univ = Finset.univ \
      (Finset.univ.filter fun d : Fin (2 * s + 2) ↦ bipTournamentAdj (2 * s + 2) b d) := by
    ext d; simp [h]
  rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    card_bipTournament_out]
  omega

private lemma card_not_bipTournament_in (s : ℕ) (d : Fin (2 * s + 2))
    {p : Fin (2 * s + 2) → Prop} {dp : DecidablePred p}
    (h : ∀ b : Fin (2 * s + 2), p b ↔ ¬ bipTournamentAdj (2 * s + 2) b d) :
    @Finset.card _ (@Finset.filter _ p dp Finset.univ) = s + 1 := by
  have heq : @Finset.filter _ p dp Finset.univ = Finset.univ \
      (Finset.univ.filter fun b : Fin (2 * s + 2) ↦ bipTournamentAdj (2 * s + 2) b d) := by
    ext b; simp [h]
  rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    card_bipTournament_in]
  omega

private lemma add4_eq {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) :
    a₁ + b₁ + c₁ + d₁ = a₂ + b₂ + c₂ + d₂ := by omega

private lemma add3_eq {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    a₁ + b₁ + c₁ = a₂ + b₂ + c₂ := by omega

private lemma extremalGraphA_outDegree (s : ℕ)
    (u : Fin (2 * s + 1) ⊕ Fin (2 * s + 2) ⊕ Fin (2 * s + 1) ⊕ Fin (2 * s + 2)) :
    (extremalGraphA s).outDegree u = 3 * s + 2 := by
  rw [outDegree_sum4_eq (extremalGraphA s) u, outDegreeIn_image_inl,
    outDegreeIn_image_emb, outDegreeIn_image_emb, outDegreeIn_image_emb]
  rcases u with a | b | c | d
  · have ha := almostRegularTournament_outDegree_of_odd s a
    rw [Digraph.outDegree_eq_card_filter] at ha
    rw [add4_eq
      (card_filter_congr_def (fun w ↦ (almostRegularTournament (2 * s + 1)).Adj a w)
        (by funext x; rfl))
      (card_filter_eq_card (fun _ ↦ by simp [extremalGraphA]))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphA]))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphA])), ha, Fintype.card_fin]
    omega
  · rw [add4_eq
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphA]))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphA]))
      (card_filter_eq_card (fun _ ↦ by simp [extremalGraphA]))
      (card_filter_congr_def (fun d ↦ bipTournamentAdj (2 * s + 2) b d) (by funext x; rfl)),
      card_bipTournament_out, Fintype.card_fin]
    omega
  · have hc := almostRegularTournament_outDegree_of_odd s c
    rw [Digraph.outDegree_eq_card_filter] at hc
    rw [add4_eq
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphA]))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphA]))
      (card_filter_congr_def (fun w ↦ (almostRegularTournament (2 * s + 1)).Adj c w)
        (by funext x; rfl))
      (card_filter_eq_card (fun _ ↦ by simp [extremalGraphA])), hc, Fintype.card_fin]
    omega
  · rw [add4_eq
      (card_filter_eq_card (fun _ ↦ by simp [extremalGraphA]))
      (card_not_bipTournament_in s d (fun x ↦ by simp [extremalGraphA]))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphA]))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphA])), Fintype.card_fin]
    omega

private lemma extremalGraphA_inDegree (s : ℕ)
    (v : Fin (2 * s + 1) ⊕ Fin (2 * s + 2) ⊕ Fin (2 * s + 1) ⊕ Fin (2 * s + 2)) :
    (extremalGraphA s).inDegree v = 3 * s + 2 := by
  rw [inDegree_sum4_eq (extremalGraphA s) v, inDegreeIn_image_inl,
    inDegreeIn_image_emb, inDegreeIn_image_emb, inDegreeIn_image_emb]
  rcases v with a | b | c | d
  · have ha := almostRegularTournament_inDegree_of_odd s a
    rw [Digraph.inDegree_eq_card_filter] at ha
    rw [add4_eq
      (card_filter_congr_def (fun u ↦ (almostRegularTournament (2 * s + 1)).Adj u a)
        (by funext x; rfl))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphA]))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphA]))
      (card_filter_eq_card (fun _ ↦ by simp [extremalGraphA])), ha, Fintype.card_fin]
    omega
  · rw [add4_eq
      (card_filter_eq_card (fun _ ↦ by simp [extremalGraphA]))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphA]))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphA]))
      (card_not_bipTournament_out s b (fun x ↦ by simp [extremalGraphA])), Fintype.card_fin]
    omega
  · have hc := almostRegularTournament_inDegree_of_odd s c
    rw [Digraph.inDegree_eq_card_filter] at hc
    rw [add4_eq
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphA]))
      (card_filter_eq_card (fun _ ↦ by simp [extremalGraphA]))
      (card_filter_congr_def (fun u ↦ (almostRegularTournament (2 * s + 1)).Adj u c)
        (by funext x; rfl))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphA])), hc, Fintype.card_fin]
    omega
  · rw [add4_eq
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphA]))
      (card_filter_congr_def (fun b ↦ bipTournamentAdj (2 * s + 2) b d) (by funext x; rfl))
      (card_filter_eq_card (fun _ ↦ by simp [extremalGraphA]))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphA])),
      card_bipTournament_in, Fintype.card_fin]
    omega

/-- `oreSum (extremalGraphA s) = 6 * s + 4` (Table 1 row 1). -/
theorem extremalGraphA_oreSum (s : ℕ) : oreSum (extremalGraphA s) = 6 * s + 4 := by
  have hex : ∃ x y, x ≠ y ∧ ¬ (extremalGraphA s).Adj x y :=
    ⟨.inl ⟨0, by omega⟩, .inr (.inr (.inl ⟨0, by omega⟩)), by simp, by simp [extremalGraphA]⟩
  apply Nat.le_antisymm
  · calc oreSum (extremalGraphA s)
        ≤ (extremalGraphA s).outDegree (.inl ⟨0, by omega⟩) +
            (extremalGraphA s).inDegree (.inr (.inr (.inl ⟨0, by omega⟩))) :=
          oreSum_le (by simp) (by simp [extremalGraphA])
      _ = 6 * s + 4 := by rw [extremalGraphA_outDegree, extremalGraphA_inDegree]; omega
  · rw [le_oreSum_iff hex]; intro x y _ _
    rw [extremalGraphA_outDegree, extremalGraphA_inDegree]; omega

/-- `extremalGraphA s` contains no antidirected Hamilton cycle. -/
theorem not_hasAntiDirectedHamiltonCycle_extremalGraphA (s : ℕ) :
    ¬ HasAntiDirectedHamiltonCycle (extremalGraphA s) := by
  rintro ⟨dirs, hanti, ⟨f⟩⟩
  have hcard : Fintype.card
      (Fin (2 * s + 1) ⊕ Fin (2 * s + 2) ⊕ Fin (2 * s + 1) ⊕ Fin (2 * s + 2)) = 8 * s + 6 := by
    simp; omega
  generalize hn : Fintype.card
      (Fin (2 * s + 1) ⊕ Fin (2 * s + 2) ⊕ Fin (2 * s + 1) ⊕ Fin (2 * s + 2)) = n at dirs hanti f
  have hn' : n = 8 * s + 6 := hn.symm.trans hcard
  subst hn'
  have hn3 : 3 ≤ 8 * s + 6 := by omega
  have hbij : Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp; omega⟩
  obtain ⟨i₀, hi₀⟩ := hbij.2 (.inl ⟨0, by omega⟩)
  let inAD : Fin (2 * s + 1) ⊕ Fin (2 * s + 2) ⊕ Fin (2 * s + 1) ⊕ Fin (2 * s + 2) → Prop
    | .inl _ | .inr (.inr (.inr _)) => True
    | _ => False
  let inAB : Fin (2 * s + 1) ⊕ Fin (2 * s + 2) ⊕ Fin (2 * s + 1) ⊕ Fin (2 * s + 2) → Prop
    | .inl _ | .inr (.inl _) => True
    | _ => False
  have hstep1 : ∀ u v, inAD u → (extremalGraphA s).Adj u v → inAB v := by
    intro u v hu hadj
    rcases u with a | b | c | d <;> rcases v with a' | b' | c' | d' <;>
      dsimp only [inAD, inAB, extremalGraphA] at hu hadj ⊢
  have hstep2 : ∀ v w, inAB v → (extremalGraphA s).Adj w v → inAD w := by
    intro v w hv hadj
    rcases v with a | b | c | d <;> rcases w with a' | b' | c' | d' <;>
      dsimp only [inAD, inAB, extremalGraphA] at hv hadj ⊢
  obtain ⟨i₁, hi₁_AD, hi₁_dir⟩ : ∃ i₁ : ZMod (8 * s + 6), inAD (f i₁) ∧ dirs i₁ = true := by
    cases hd : dirs i₀
    · refine ⟨i₀ + 1, ?_, by rw [orientedCycle_anti_dir_succ hn3 hanti, hd]; rfl⟩
      have hadj : (extremalGraphA s).Adj (f (i₀ + 1)) (f i₀) :=
        f.map_adj ((Digraph.orientedCycle_adj (8 * s + 6) dirs (i₀ + 1) i₀).mpr (.inr ⟨rfl, hd⟩))
      rw [hi₀] at hadj
      rcases hw : f (i₀ + 1) with a | b | c | d <;> rw [hw] at hadj <;>
        dsimp only [inAD, extremalGraphA] at hadj ⊢
    · exact ⟨i₀, by rw [hi₀]; trivial, hd⟩
  have hwalk := orientedCycle_alt_fwd hn3 hanti f inAD inAB hstep1 hstep2 i₁ hi₁_AD hi₁_dir
  obtain ⟨j, hj⟩ := hbij.2 (.inr (.inr (.inl ⟨0, by omega⟩)))
  have hj_eq : j = i₁ + (((j - i₁).val : ℕ) : ZMod (8 * s + 6)) := by
    rw [ZMod.natCast_zmod_val]; ring
  rw [hj_eq] at hj
  by_cases hev : Even (j - i₁).val
  · have h := (hwalk (j - i₁).val).1 hev; rw [hj] at h; exact h
  · have h := (hwalk (j - i₁).val).2 hev; rw [hj] at h; exact h

end ExtremalA

/-! ### Section 4: Extremal Construction (b) on `4 * s` Vertices (`2 ≤ s`) -/

section ExtremalB

attribute [local instance] Classical.propDecidable

/-- Extremal oriented graph from Figure 2(b) and Table 1 row 2 on `4 * s` vertices (`2 ≤ s`)
with `σ_{+-} = 3 * s` and no antidirected Hamilton cycle. -/
def extremalGraphB (s : ℕ) :
    Digraph (Unit ⊕ Fin s ⊕ Fin (2 * s - 1) ⊕ Fin s) where
  Adj u v := match u, v with
    | .inl (), .inr (.inl _) => True
    | .inl (), .inr (.inr (.inl c)) => c.val = 0
    | .inr (.inl _), .inr (.inr (.inl _)) => True
    | .inr (.inr (.inl c₁)), .inr (.inr (.inl c₂)) =>
        (almostRegularTournament (2 * s - 1)).Adj c₁ c₂
    | .inr (.inr (.inl c)), .inl () => c.val = 1
    | .inr (.inr (.inl _)), .inr (.inr (.inr _)) => True
    | .inr (.inr (.inr _)), .inl () => True
    | .inr (.inr (.inr _)), .inr (.inl _) => True
    | _, _ => False

/-- `extremalGraphB s` is an oriented digraph for `2 ≤ s`. -/
theorem extremalGraphB_isOriented {s : ℕ} (_hs : 2 ≤ s) :
    (extremalGraphB s).IsOriented := by
  intro u v huv hvu
  rcases u with ⟨⟩ | b₁ | c₁ | d₁ <;> rcases v with ⟨⟩ | b₂ | c₂ | d₂ <;>
    simp only [extremalGraphB] at huv hvu
  all_goals first
    | exact almostRegularTournament_isOriented (2 * s - 1) huv hvu
    | cases huv
    | cases hvu
    | omega

private lemma card_fin_eq_val {m k : ℕ} (hk : k < m) {p : Fin m → Prop}
    {dp : DecidablePred p} (h : ∀ c : Fin m, p c ↔ c.val = k) :
    @Finset.card _ (@Finset.filter _ p dp Finset.univ) = 1 := by
  have heq : @Finset.filter _ p dp Finset.univ = {⟨k, hk⟩} := by
    ext c; simp [h, Fin.ext_iff]
  rw [heq, Finset.card_singleton]

private lemma extremalGraphB_outDegree_ge {s : ℕ} (hs : 2 ≤ s)
    (u : Unit ⊕ Fin s ⊕ Fin (2 * s - 1) ⊕ Fin s) :
    (match u with
      | .inl () => s + 1
      | .inr (.inl _) => 2 * s - 1
      | .inr (.inr (.inl _)) => 2 * s - 1
      | .inr (.inr (.inr _)) => s + 1) ≤ (extremalGraphB s).outDegree u := by
  rw [outDegree_sum4_eq (extremalGraphB s) u, outDegreeIn_image_inl,
    outDegreeIn_image_emb, outDegreeIn_image_emb, outDegreeIn_image_emb]
  rcases u with ⟨⟩ | b | c | d <;> dsimp only
  · rw [add4_eq
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphB]))
      (card_filter_eq_card (fun _ ↦ by simp [extremalGraphB]))
      (card_fin_eq_val (by omega : 0 < 2 * s - 1) (fun _ ↦ by simp [extremalGraphB]))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphB])), Fintype.card_fin]
    omega
  · rw [add4_eq
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphB]))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphB]))
      (card_filter_eq_card (fun _ ↦ by simp [extremalGraphB]))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphB])), Fintype.card_fin]
    omega
  · have hc := half_sub_one_le_almostRegularTournament_outDegree (2 * s - 1) c
    rw [Digraph.outDegree_eq_card_filter] at hc
    rw [add4_eq rfl
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphB]))
      (card_filter_congr_def (fun w ↦ (almostRegularTournament (2 * s - 1)).Adj c w)
        (by funext x; rfl))
      (card_filter_eq_card (fun _ ↦ by simp [extremalGraphB])), Fintype.card_fin]
    omega
  · rw [add4_eq
      (card_filter_eq_card (fun _ ↦ by simp [extremalGraphB]))
      (card_filter_eq_card (fun _ ↦ by simp [extremalGraphB]))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphB]))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphB])),
      Fintype.card_unit, Fintype.card_fin]
    omega

private lemma extremalGraphB_inDegree_ge {s : ℕ} (hs : 2 ≤ s)
    (v : Unit ⊕ Fin s ⊕ Fin (2 * s - 1) ⊕ Fin s) :
    (match v with
      | .inl () => s + 1
      | .inr (.inl _) => s + 1
      | .inr (.inr (.inl _)) => 2 * s - 1
      | .inr (.inr (.inr _)) => 2 * s - 1) ≤ (extremalGraphB s).inDegree v := by
  rw [inDegree_sum4_eq (extremalGraphB s) v, inDegreeIn_image_inl,
    inDegreeIn_image_emb, inDegreeIn_image_emb, inDegreeIn_image_emb]
  rcases v with ⟨⟩ | b | c | d <;> dsimp only
  · rw [add4_eq
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphB]))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphB]))
      (card_fin_eq_val (by omega : 1 < 2 * s - 1) (fun _ ↦ by simp [extremalGraphB]))
      (card_filter_eq_card (fun _ ↦ by simp [extremalGraphB])), Fintype.card_fin]
    omega
  · rw [add4_eq
      (card_filter_eq_card (fun _ ↦ by simp [extremalGraphB]))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphB]))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphB]))
      (card_filter_eq_card (fun _ ↦ by simp [extremalGraphB])),
      Fintype.card_unit, Fintype.card_fin]
    omega
  · have hc := half_sub_one_le_almostRegularTournament_inDegree (2 * s - 1) c
    rw [Digraph.inDegree_eq_card_filter] at hc
    rw [add4_eq rfl
      (card_filter_eq_card (fun _ ↦ by simp [extremalGraphB]))
      (card_filter_congr_def (fun u ↦ (almostRegularTournament (2 * s - 1)).Adj u c)
        (by funext x; rfl))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphB])), Fintype.card_fin]
    omega
  · rw [add4_eq
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphB]))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphB]))
      (card_filter_eq_card (fun _ ↦ by simp [extremalGraphB]))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphB])), Fintype.card_fin]
    omega

/-- `oreSum (extremalGraphB s) = 3 * s` for `2 ≤ s` (Table 1 row 2). -/
theorem extremalGraphB_oreSum {s : ℕ} (hs : 2 ≤ s) :
    oreSum (extremalGraphB s) = 3 * s := by
  have hex : ∃ x y, x ≠ y ∧ ¬ (extremalGraphB s).Adj x y :=
    ⟨.inr (.inl ⟨0, by omega⟩), .inl (), by simp, by simp [extremalGraphB]⟩
  apply Nat.le_antisymm
  · have hx_eq : (extremalGraphB s).outDegree (.inr (.inl ⟨0, by omega⟩)) = 2 * s - 1 := by
      rw [outDegree_sum4_eq (extremalGraphB s), outDegreeIn_image_inl,
        outDegreeIn_image_emb, outDegreeIn_image_emb, outDegreeIn_image_emb]
      rw [add4_eq
        (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphB]))
        (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphB]))
        (card_filter_eq_card (fun _ ↦ by simp [extremalGraphB]))
        (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphB])), Fintype.card_fin]
      omega
    have hy_eq : (extremalGraphB s).inDegree (.inl ()) = s + 1 := by
      rw [inDegree_sum4_eq (extremalGraphB s), inDegreeIn_image_inl,
        inDegreeIn_image_emb, inDegreeIn_image_emb, inDegreeIn_image_emb]
      rw [add4_eq
        (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphB]))
        (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphB]))
        (card_fin_eq_val (by omega : 1 < 2 * s - 1) (fun _ ↦ by simp [extremalGraphB]))
        (card_filter_eq_card (fun _ ↦ by simp [extremalGraphB])), Fintype.card_fin]
      omega
    calc oreSum (extremalGraphB s)
        ≤ (extremalGraphB s).outDegree (.inr (.inl ⟨0, by omega⟩)) +
            (extremalGraphB s).inDegree (.inl ()) :=
          oreSum_le (by simp) (by simp [extremalGraphB])
      _ = 3 * s := by rw [hx_eq, hy_eq]; omega
  · rw [le_oreSum_iff hex]; intro x y hne hadj
    have hx := extremalGraphB_outDegree_ge hs x
    have hy := extremalGraphB_inDegree_ge hs y
    rcases x with ⟨⟩ | b₁ | c₁ | d₁ <;> rcases y with ⟨⟩ | b₂ | c₂ | d₂ <;>
      simp [extremalGraphB] at hne hadj hx hy ⊢ <;> omega

/-- `extremalGraphB s` contains no antidirected Hamilton cycle for `2 ≤ s`. -/
theorem not_hasAntiDirectedHamiltonCycle_extremalGraphB {s : ℕ} (hs : 2 ≤ s) :
    ¬ HasAntiDirectedHamiltonCycle (extremalGraphB s) := by
  rintro ⟨dirs, hanti, ⟨f⟩⟩
  have hcard : Fintype.card (Unit ⊕ Fin s ⊕ Fin (2 * s - 1) ⊕ Fin s) = 4 * s := by
    simp; omega
  generalize hn : Fintype.card (Unit ⊕ Fin s ⊕ Fin (2 * s - 1) ⊕ Fin s) = n at dirs hanti f
  have hn' : n = 4 * s := hn.symm.trans hcard
  subst hn'
  have : NeZero (4 * s) := ⟨by omega⟩
  have hn3 : 3 ≤ 4 * s := by omega
  have hbij : Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp; omega⟩
  obtain ⟨i₀, hi₀⟩ := hbij.2 (.inl ())
  let inB : Unit ⊕ Fin s ⊕ Fin (2 * s - 1) ⊕ Fin s → Prop
    | .inr (.inl _) => True
    | _ => False
  let inAD : Unit ⊕ Fin s ⊕ Fin (2 * s - 1) ⊕ Fin s → Prop
    | .inl () | .inr (.inr (.inr _)) => True
    | _ => False
  have hB_in : ∀ v w, inB v → (extremalGraphB s).Adj w v → inAD w := by
    intro v w hv hadj
    rcases v with ⟨⟩ | b | c | d <;> rcases w with ⟨⟩ | b' | c' | d' <;>
      dsimp only [inB, inAD, extremalGraphB] at hv hadj ⊢
  have hAD_out : ∀ u v, inAD u → u ≠ .inl () →
      (extremalGraphB s).Adj u v → v ≠ .inl () → inB v := by
    intro u v hu hu0 hadj hne
    rcases u with ⟨⟩ | b | c | d
    · exact absurd rfl hu0
    · cases hu
    · cases hu
    · rcases v with ⟨⟩ | b' | c' | d'
      · exact absurd rfl hne
      · trivial
      · cases hadj
      · cases hadj
  have hwalk_fail : ∀ (dirs' : ZMod (4 * s) → Bool)
      (hanti' : (Digraph.orientedCycle (4 * s) dirs').IsAntiDirected)
      (g : (Digraph.orientedCycle (4 * s) dirs').Copy (extremalGraphB s)),
      g 0 = .inl () →
      ((inB (g 1) ∧ dirs' 1 = false) ∨ (inAD (g 1) ∧ dirs' 1 = true)) → False := by
    intro dirs' hanti' g hg0 hstart
    have hbij' : Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨g.injective, by simp; omega⟩
    have hne0 : ∀ k : ℕ, 1 ≤ k → k < 4 * s → g (k : ZMod (4 * s)) ≠ .inl () := by
      intro k hk1 hk2 heq
      have hk0 : (k : ZMod (4 * s)) = 0 := g.injective (heq.trans hg0.symm)
      have hdvd := (ZMod.natCast_eq_zero_iff k (4 * s)).mp hk0
      have := Nat.le_of_dvd (by omega) hdvd; omega
    have hind : ∀ k : ℕ, 1 ≤ k → k < 4 * s →
        ((inB (g (k : ZMod (4 * s))) ∧ dirs' (k : ZMod (4 * s)) = false) ∨
         (inAD (g (k : ZMod (4 * s))) ∧ dirs' (k : ZMod (4 * s)) = true)) := by
      intro k hk1 hk2
      induction k, hk1 using Nat.le_induction with
      | base => simpa using hstart
      | succ k hk1 ih =>
        obtain ⟨hBk, hdk⟩ | ⟨hADk, hdk⟩ := ih (by omega)
        · right
          have hd1 : dirs' ((k : ZMod (4 * s)) + 1) = true := by
            rw [orientedCycle_anti_dir_succ hn3 hanti', hdk]; rfl
          have hadj := g.map_adj ((Digraph.orientedCycle_adj (4 * s) dirs'
            ((k : ZMod (4 * s)) + 1) (k : ZMod (4 * s))).mpr (.inr ⟨rfl, hdk⟩))
          rw [Nat.cast_succ]
          exact ⟨hB_in _ _ hBk hadj, hd1⟩
        · left
          have hd1 : dirs' ((k : ZMod (4 * s)) + 1) = false := by
            rw [orientedCycle_anti_dir_succ hn3 hanti', hdk]; rfl
          have hadj := g.map_adj ((Digraph.orientedCycle_adj (4 * s) dirs'
            (k : ZMod (4 * s)) ((k : ZMod (4 * s)) + 1)).mpr (.inl ⟨rfl, hdk⟩))
          rw [Nat.cast_succ]
          exact ⟨hAD_out _ _ hADk (hne0 k hk1 (by omega)) hadj
            (by rw [← Nat.cast_succ]; exact hne0 (k + 1) (by omega) hk2), hd1⟩
    obtain ⟨j, hj⟩ := hbij'.2 (.inr (.inr (.inl ⟨0, by omega⟩)))
    have hj_lt : j.val < 4 * s := ZMod.val_lt j
    by_cases hj0 : j.val = 0
    · have hjz : j = 0 := (ZMod.val_eq_zero j).mp hj0
      rw [hjz, hg0] at hj; cases hj
    · have hw := hind j.val (by omega) hj_lt
      rw [ZMod.natCast_zmod_val, hj] at hw
      rcases hw with ⟨hB, _⟩ | ⟨hAD, _⟩
      · dsimp only [inB] at hB
      · dsimp only [inAD] at hAD
  have hadj_fwd : ∀ a b : ZMod (4 * s),
      (Digraph.orientedCycle (4 * s) (fun t ↦ dirs (i₀ + t))).Adj a b →
      (Digraph.orientedCycle (4 * s) dirs).Adj (i₀ + a) (i₀ + b) := by
    intro a b hij; rw [Digraph.orientedCycle_adj] at hij ⊢
    rcases hij with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
    · exact .inl ⟨by ring, hd⟩
    · exact .inr ⟨by ring, hd⟩
  have hadj_bwd : ∀ a b : ZMod (4 * s),
      (Digraph.orientedCycle (4 * s) (fun t ↦ !dirs (i₀ - (t + 1)))).Adj a b →
      (Digraph.orientedCycle (4 * s) dirs).Adj (i₀ - a) (i₀ - b) := by
    intro a b hij; rw [Digraph.orientedCycle_adj] at hij ⊢
    rcases hij with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
    · simp only [Bool.not_eq_true'] at hd; exact .inr ⟨by ring, hd⟩
    · simp only [Bool.not_eq_false'] at hd; exact .inl ⟨by ring, hd⟩
  let g_fwd : (Digraph.orientedCycle (4 * s) (fun t ↦ dirs (i₀ + t))).Copy (extremalGraphB s) :=
    { toHom := ⟨fun t ↦ f (i₀ + t), fun hij ↦ f.map_adj (hadj_fwd _ _ hij)⟩
      injective' := fun a b h ↦ add_left_cancel (f.injective h) }
  have hanti_fwd : (Digraph.orientedCycle (4 * s) (fun t ↦ dirs (i₀ + t))).IsAntiDirected :=
    fun a b c ⟨hab, hbc⟩ ↦ hanti _ _ _ ⟨hadj_fwd a b hab, hadj_fwd b c hbc⟩
  let g_bwd : (Digraph.orientedCycle (4 * s) (fun t ↦ !dirs (i₀ - (t + 1)))).Copy
      (extremalGraphB s) :=
    { toHom := ⟨fun t ↦ f (i₀ - t), fun hij ↦ f.map_adj (hadj_bwd _ _ hij)⟩
      injective' := fun a b h ↦ sub_right_injective (f.injective h) }
  have hanti_bwd :
      (Digraph.orientedCycle (4 * s) (fun t ↦ !dirs (i₀ - (t + 1)))).IsAntiDirected :=
    fun a b c ⟨hab, hbc⟩ ↦ hanti _ _ _ ⟨hadj_bwd a b hab, hadj_bwd b c hbc⟩
  have hne_pm : i₀ + 1 ≠ i₀ - 1 := fun h ↦ by
    have h2 : (2 : ZMod (4 * s)) = 0 := by
      calc (2 : ZMod (4 * s)) = (i₀ + 1) - (i₀ - 1) := by ring
        _ = 0 := sub_eq_zero.mpr h
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 (4 * s)).mp h2); omega
  cases hd₀ : dirs i₀
  · have hd_prev : dirs (i₀ - 1) = true := by
      have h := orientedCycle_anti_dir_succ hn3 hanti (i₀ - 1)
      have hsub : i₀ - 1 + 1 = i₀ := by ring
      rw [hsub, hd₀] at h
      cases hdp : dirs (i₀ - 1) <;> rw [hdp] at h; simp at h ⊢
    have hAD_or_c : ∀ u, (extremalGraphB s).Adj u (.inl ()) →
        inAD u ∨ u = .inr (.inr (.inl ⟨1, by omega⟩)) := by
      intro u hu
      rcases u with ⟨⟩ | b | c | d
      · simp only [extremalGraphB] at hu
      · simp only [extremalGraphB] at hu
      · simp only [inAD, extremalGraphB, Sum.inr.injEq, Sum.inl.injEq, false_or] at hu ⊢
        exact Fin.ext hu
      · simp only [inAD, extremalGraphB] at hu ⊢
        exact .inl trivial
    have hadj_next : (extremalGraphB s).Adj (f (i₀ + 1)) (.inl ()) := by
      rw [← hi₀]; exact f.map_adj (.inr ⟨rfl, hd₀⟩)
    have hadj_prev : (extremalGraphB s).Adj (f (i₀ - 1)) (.inl ()) := by
      rw [← hi₀]; exact f.map_adj (.inl ⟨by ring, hd_prev⟩)
    rcases hAD_or_c _ hadj_next with hAD1 | hc1
    · exact hwalk_fail _ hanti_fwd g_fwd (show f (i₀ + 0) = .inl () by simpa using hi₀)
        (.inr ⟨show inAD (f (i₀ + 1)) from hAD1, by
          rw [orientedCycle_anti_dir_succ hn3 hanti, hd₀]; rfl⟩)
    · rcases hAD_or_c _ hadj_prev with hAD2 | hc2
      · exact hwalk_fail _ hanti_bwd g_bwd (show f (i₀ - 0) = .inl () by simpa using hi₀)
          (.inr ⟨show inAD (f (i₀ - 1)) from hAD2, by
            have h := orientedCycle_anti_dir_succ hn3 hanti (i₀ - (1 + 1))
            have hsub : i₀ - (1 + 1) + 1 = i₀ - 1 := by ring
            rw [hsub, hd_prev] at h
            cases hdp : dirs (i₀ - (1 + 1)) <;> rw [hdp] at h <;> simp at h ⊢⟩)
      · exact hne_pm (f.injective (hc1.trans hc2.symm))
  · have hd_prev : dirs (i₀ - 1) = false := by
      have h := orientedCycle_anti_dir_succ hn3 hanti (i₀ - 1)
      have hsub : i₀ - 1 + 1 = i₀ := by ring
      rw [hsub, hd₀] at h
      cases hdp : dirs (i₀ - 1) <;> rw [hdp] at h; simp at h ⊢
    have hB_or_c : ∀ v, (extremalGraphB s).Adj (.inl ()) v →
        inB v ∨ v = .inr (.inr (.inl ⟨0, by omega⟩)) := by
      intro v hv
      rcases v with ⟨⟩ | b | c | d
      · simp only [extremalGraphB] at hv
      · simp only [inB, extremalGraphB] at hv ⊢
        exact .inl trivial
      · simp only [inB, extremalGraphB, Sum.inr.injEq, Sum.inl.injEq, false_or] at hv ⊢
        exact Fin.ext hv
      · simp only [extremalGraphB] at hv
    have hadj_next : (extremalGraphB s).Adj (.inl ()) (f (i₀ + 1)) := by
      rw [← hi₀]; exact f.map_adj (.inl ⟨rfl, hd₀⟩)
    have hadj_prev : (extremalGraphB s).Adj (.inl ()) (f (i₀ - 1)) := by
      rw [← hi₀]; exact f.map_adj (.inr ⟨by ring, hd_prev⟩)
    rcases hB_or_c _ hadj_next with hB1 | hc1
    · exact hwalk_fail _ hanti_fwd g_fwd (show f (i₀ + 0) = .inl () by simpa using hi₀)
        (.inl ⟨show inB (f (i₀ + 1)) from hB1, by
          rw [orientedCycle_anti_dir_succ hn3 hanti, hd₀]; rfl⟩)
    · rcases hB_or_c _ hadj_prev with hB2 | hc2
      · exact hwalk_fail _ hanti_bwd g_bwd (show f (i₀ - 0) = .inl () by simpa using hi₀)
          (.inl ⟨show inB (f (i₀ - 1)) from hB2, by
            have h := orientedCycle_anti_dir_succ hn3 hanti (i₀ - (1 + 1))
            have hsub : i₀ - (1 + 1) + 1 = i₀ - 1 := by ring
            rw [hsub, hd_prev] at h
            cases hdp : dirs (i₀ - (1 + 1)) <;> rw [hdp] at h <;> simp at h ⊢⟩)
      · exact hne_pm (f.injective (hc1.trans hc2.symm))

end ExtremalB

/-! ### Section 5: Extremal Construction (c) on `4 * s + 2` Vertices (`1 ≤ s`) -/

section ExtremalC

attribute [local instance] Classical.propDecidable

/-- Extremal oriented graph from Figure 2(c) and Table 1 row 3 on `4 * s + 2` vertices (`1 ≤ s`)
with `σ_{+-} = 3 * s + 1` and no antidirected Hamilton cycle. -/
def extremalGraphC (s : ℕ) :
    Digraph (Fin (s + 1) ⊕ Fin (2 * s) ⊕ Fin (s + 1)) where
  Adj u v := match u, v with
    | .inl _, .inr (.inl _) => True
    | .inr (.inl c₁), .inr (.inl c₂) => (almostRegularTournament (2 * s)).Adj c₁ c₂
    | .inr (.inl _), .inr (.inr _) => True
    | .inr (.inr _), .inl _ => True
    | _, _ => False

/-- `extremalGraphC s` is an oriented digraph for `1 ≤ s`. -/
theorem extremalGraphC_isOriented {s : ℕ} (_hs : 1 ≤ s) :
    (extremalGraphC s).IsOriented := by
  intro u v huv hvu
  rcases u with b₁ | c₁ | d₁ <;> rcases v with b₂ | c₂ | d₂ <;>
    simp only [extremalGraphC] at huv hvu
  exact almostRegularTournament_isOriented (2 * s) huv hvu

private lemma extremalGraphC_outDegree_ge {s : ℕ} (hs : 1 ≤ s)
    (u : Fin (s + 1) ⊕ Fin (2 * s) ⊕ Fin (s + 1)) :
    (match u with
      | .inl _ => 2 * s
      | .inr (.inl _) => 2 * s
      | .inr (.inr _) => s + 1) ≤ (extremalGraphC s).outDegree u := by
  rw [outDegree_sum3_eq (extremalGraphC s) u, outDegreeIn_image_inl,
    outDegreeIn_image_emb, outDegreeIn_image_emb]
  rcases u with b | c | d <;> dsimp only
  · rw [card_filter_eq_zero (fun _ ↦ by simp [extremalGraphC]),
      card_filter_eq_card (fun _ ↦ by simp [extremalGraphC]),
      card_filter_eq_zero (fun _ ↦ by simp [extremalGraphC]), Fintype.card_fin]
    omega
  · have hc := half_sub_one_le_almostRegularTournament_outDegree (2 * s) c
    rw [Digraph.outDegree_eq_card_filter] at hc
    rw [add3_eq
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphC]))
      (card_filter_congr_def (fun w ↦ (almostRegularTournament (2 * s)).Adj c w)
        (by funext x; rfl))
      (card_filter_eq_card (fun _ ↦ by simp [extremalGraphC])), Fintype.card_fin]
    omega
  · rw [card_filter_eq_card (fun _ ↦ by simp [extremalGraphC]),
      card_filter_eq_zero (fun _ ↦ by simp [extremalGraphC]),
      card_filter_eq_zero (fun _ ↦ by simp [extremalGraphC]), Fintype.card_fin]

private lemma extremalGraphC_inDegree_ge {s : ℕ} (hs : 1 ≤ s)
    (v : Fin (s + 1) ⊕ Fin (2 * s) ⊕ Fin (s + 1)) :
    (match v with
      | .inl _ => s + 1
      | .inr (.inl _) => 2 * s
      | .inr (.inr _) => 2 * s) ≤ (extremalGraphC s).inDegree v := by
  rw [inDegree_sum3_eq (extremalGraphC s) v, inDegreeIn_image_inl,
    inDegreeIn_image_emb, inDegreeIn_image_emb]
  rcases v with b | c | d <;> dsimp only
  · rw [card_filter_eq_zero (fun _ ↦ by simp [extremalGraphC]),
      card_filter_eq_zero (fun _ ↦ by simp [extremalGraphC]),
      card_filter_eq_card (fun _ ↦ by simp [extremalGraphC]), Fintype.card_fin]
    omega
  · have hc := half_sub_one_le_almostRegularTournament_inDegree (2 * s) c
    rw [Digraph.inDegree_eq_card_filter] at hc
    rw [add3_eq
      (card_filter_eq_card (fun _ ↦ by simp [extremalGraphC]))
      (card_filter_congr_def (fun u ↦ (almostRegularTournament (2 * s)).Adj u c)
        (by funext x; rfl))
      (card_filter_eq_zero (fun _ ↦ by simp [extremalGraphC])), Fintype.card_fin]
    omega
  · rw [card_filter_eq_zero (fun _ ↦ by simp [extremalGraphC]),
      card_filter_eq_card (fun _ ↦ by simp [extremalGraphC]),
      card_filter_eq_zero (fun _ ↦ by simp [extremalGraphC]), Fintype.card_fin]
    omega

/-- `oreSum (extremalGraphC s) = 3 * s + 1` for `1 ≤ s` (Table 1 row 3). -/
theorem extremalGraphC_oreSum {s : ℕ} (hs : 1 ≤ s) :
    oreSum (extremalGraphC s) = 3 * s + 1 := by
  have hex : ∃ x y, x ≠ y ∧ ¬ (extremalGraphC s).Adj x y :=
    ⟨.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩, by simp, by simp [extremalGraphC]⟩
  apply Nat.le_antisymm
  · have hx_eq : (extremalGraphC s).outDegree (.inl ⟨0, by omega⟩) = 2 * s := by
      rw [outDegree_sum3_eq (extremalGraphC s), outDegreeIn_image_inl,
        outDegreeIn_image_emb, outDegreeIn_image_emb]
      rw [card_filter_eq_zero (fun _ ↦ by simp [extremalGraphC]),
        card_filter_eq_card (fun _ ↦ by simp [extremalGraphC]),
        card_filter_eq_zero (fun _ ↦ by simp [extremalGraphC]), Fintype.card_fin]
      omega
    have hy_eq : (extremalGraphC s).inDegree (.inl ⟨1, by omega⟩) = s + 1 := by
      rw [inDegree_sum3_eq (extremalGraphC s), inDegreeIn_image_inl,
        inDegreeIn_image_emb, inDegreeIn_image_emb]
      rw [card_filter_eq_zero (fun _ ↦ by simp [extremalGraphC]),
        card_filter_eq_zero (fun _ ↦ by simp [extremalGraphC]),
        card_filter_eq_card (fun _ ↦ by simp [extremalGraphC]), Fintype.card_fin]
      omega
    calc oreSum (extremalGraphC s)
        ≤ (extremalGraphC s).outDegree (.inl ⟨0, by omega⟩) +
            (extremalGraphC s).inDegree (.inl ⟨1, by omega⟩) :=
          oreSum_le (by simp) (by simp [extremalGraphC])
      _ = 3 * s + 1 := by rw [hx_eq, hy_eq]; omega
  · rw [le_oreSum_iff hex]; intro x y hne hadj
    have hx := extremalGraphC_outDegree_ge hs x
    have hy := extremalGraphC_inDegree_ge hs y
    rcases x with b₁ | c₁ | d₁ <;> rcases y with b₂ | c₂ | d₂ <;>
      simp [extremalGraphC] at hne hadj hx hy ⊢ <;> omega

/-- `extremalGraphC s` contains no antidirected Hamilton cycle for `1 ≤ s`. -/
theorem not_hasAntiDirectedHamiltonCycle_extremalGraphC {s : ℕ} (hs : 1 ≤ s) :
    ¬ HasAntiDirectedHamiltonCycle (extremalGraphC s) := by
  rintro ⟨dirs, hanti, ⟨f⟩⟩
  have hcard : Fintype.card (Fin (s + 1) ⊕ Fin (2 * s) ⊕ Fin (s + 1)) = 4 * s + 2 := by
    simp; omega
  generalize hn : Fintype.card (Fin (s + 1) ⊕ Fin (2 * s) ⊕ Fin (s + 1)) = n at dirs hanti f
  have hn' : n = 4 * s + 2 := hn.symm.trans hcard
  subst hn'
  have hn3 : 3 ≤ 4 * s + 2 := by omega
  have hbij : Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp; omega⟩
  let inB : Fin (s + 1) ⊕ Fin (2 * s) ⊕ Fin (s + 1) → Prop
    | .inl _ => True
    | _ => False
  let inD : Fin (s + 1) ⊕ Fin (2 * s) ⊕ Fin (s + 1) → Prop
    | .inr (.inr _) => True
    | _ => False
  let inC : Fin (s + 1) ⊕ Fin (2 * s) ⊕ Fin (s + 1) → Prop
    | .inr (.inl _) => True
    | _ => False
  have hD_out : ∀ u v, inD u → (extremalGraphC s).Adj u v → inB v := by
    intro u v hu hadj
    rcases u with b | c | d <;> rcases v with b' | c' | d' <;>
      simp only [inD, inB, extremalGraphC] at hu hadj ⊢
  have hB_in : ∀ v w, inB v → (extremalGraphC s).Adj w v → inD w := by
    intro v w hv hadj
    rcases v with b | c | d <;> rcases w with b' | c' | d' <;>
      simp only [inD, inB, extremalGraphC] at hv hadj ⊢
  have hno_C : ∀ i : ZMod (4 * s + 2), inD (f i) → dirs i = true → False := by
    intro i hiD hdir0
    have hw := orientedCycle_alt_fwd hn3 hanti f inD inB hD_out hB_in i hiD hdir0
    obtain ⟨j, hj⟩ := hbij.2 (.inr (.inl ⟨0, by omega⟩))
    have hj_eq : j = i + (((j - i).val : ℕ) : ZMod (4 * s + 2)) := by
      rw [ZMod.natCast_zmod_val]; ring
    rw [hj_eq] at hj
    by_cases hev : Even (j - i).val
    · have h := (hw (j - i).val).1 hev; rw [hj] at h; exact h
    · have h := (hw (j - i).val).2 hev; rw [hj] at h; exact h
  have hno_DB : ∀ i : ZMod (4 * s + 2), inD (f i) → inB (f (i + 1)) → False := by
    intro i hiD hi1B
    apply hno_C i hiD
    cases hd : dirs i
    · have hadj := f.map_adj ((Digraph.orientedCycle_adj (4 * s + 2) dirs (i + 1) i).mpr
        (.inr ⟨rfl, hd⟩))
      rcases hu : f i with b | c | d <;> rcases hv : f (i + 1) with b' | c' | d' <;>
        (rw [hu] at hiD hadj; rw [hv] at hi1B hadj
         dsimp only [inD, inB, extremalGraphC] at hiD hi1B hadj)
    · rfl
  have hno_BD : ∀ i : ZMod (4 * s + 2), inB (f i) → inD (f (i + 1)) → False := by
    intro i hiB hi1D
    have hdir0 : dirs i = false := by
      cases hd : dirs i
      · rfl
      · have hadj := f.map_adj ((Digraph.orientedCycle_adj (4 * s + 2) dirs i (i + 1)).mpr
          (.inl ⟨rfl, hd⟩))
        rcases hu : f i with b | c | d <;> rcases hv : f (i + 1) with b' | c' | d' <;>
          (rw [hu] at hiB hadj; rw [hv] at hi1D hadj
           dsimp only [inD, inB, extremalGraphC] at hiB hi1D hadj)
    exact hno_C (i + 1) hi1D (by rw [orientedCycle_anti_dir_succ hn3 hanti, hdir0]; rfl)
  have hnextC : ∀ i : ZMod (4 * s + 2), (inB (f i) ∨ inD (f i)) → inC (f (i + 1)) := by
    intro i hiBD
    have hadj : (extremalGraphC s).Adj (f i) (f (i + 1)) ∨
        (extremalGraphC s).Adj (f (i + 1)) (f i) := by
      cases hd : dirs i
      · exact .inr (f.map_adj (.inr ⟨rfl, hd⟩))
      · exact .inl (f.map_adj (.inl ⟨rfl, hd⟩))
    rcases hiBD with hiB | hiD
    · by_cases hi1D : inD (f (i + 1)); · exact absurd hi1D (hno_BD i hiB)
      rcases hu : f i with b | c | d <;> rcases hv : f (i + 1) with b' | c' | d' <;>
        (rw [hu] at hiB hadj; rw [hv] at hi1D hadj
         simp only [inB, inD, inC, extremalGraphC, or_self] at hiB hi1D hadj ⊢); contradiction
    · by_cases hi1B : inB (f (i + 1)); · exact absurd hi1B (hno_DB i hiD)
      rcases hu : f i with b | c | d <;> rcases hv : f (i + 1) with b' | c' | d' <;>
        (rw [hu] at hiD hadj; rw [hv] at hi1B hadj
         simp only [inB, inD, inC, extremalGraphC, or_self] at hiD hi1B hadj ⊢); contradiction
  let embD : Fin (s + 1) ↪ Fin (s + 1) ⊕ Fin (2 * s) ⊕ Fin (s + 1) :=
    Function.Embedding.inr.trans Function.Embedding.inr
  let embC : Fin (2 * s) ↪ Fin (s + 1) ⊕ Fin (2 * s) ⊕ Fin (s + 1) :=
    Function.Embedding.inl.trans Function.Embedding.inr
  let S_BD := Finset.univ.filter fun i : ZMod (4 * s + 2) ↦ inB (f i) ∨ inD (f i)
  let S_C := Finset.univ.filter fun i : ZMod (4 * s + 2) ↦ inC (f i)
  have hcard_pull : ∀ (P : Fin (s + 1) ⊕ Fin (2 * s) ⊕ Fin (s + 1) → Prop)
      [dp : DecidablePred (fun i : ZMod (4 * s + 2) ↦ P (f i))]
      [dq : DecidablePred P],
      @Finset.card _ (@Finset.filter _ _ dp Finset.univ) =
        @Finset.card _ (@Finset.filter _ _ dq Finset.univ) := by
    intro P dp dq
    refine Finset.card_bij (fun i _ ↦ f i) ?_ (fun _ _ _ _ h ↦ f.injective h) ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨i, rfl⟩ := hbij.2 v
      exact ⟨i, (@Finset.mem_filter _ (fun j ↦ P (f j)) dp Finset.univ i).mpr
        ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hcard_BD : #S_BD = 2 * s + 2 := by
    have h1 := hcard_pull (fun v ↦ inB v ∨ inD v)
    have heq : Finset.univ.filter (fun v : Fin (s + 1) ⊕ Fin (2 * s) ⊕ Fin (s + 1) ↦
        inB v ∨ inD v) = Finset.univ.image Sum.inl ∪ Finset.univ.image embD := by
      ext v; rcases v with b | c | d <;> simp [inB, inD, embD]
    rw [h1, heq, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ embD.injective]
    · simp; omega
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨b, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨d, _, h⟩; cases h
  have hcard_C : #S_C = 2 * s := by
    have h1 := hcard_pull inC
    have heq : Finset.univ.filter (fun v : Fin (s + 1) ⊕ Fin (2 * s) ⊕ Fin (s + 1) ↦
        inC v) = Finset.univ.image embC := by
      ext v; rcases v with b | c | d <;> simp [inC, embC]
    rw [h1, heq, Finset.card_image_of_injective _ embC.injective, Finset.card_fin]
  have hle : #S_BD ≤ #S_C := by
    refine Finset.card_le_card_of_injOn (fun i ↦ i + 1) ?_ (fun _ _ _ _ h ↦ add_right_cancel h)
    intro i hi
    simp only [Finset.mem_coe, S_BD, S_C, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hnextC i hi
  omega

end ExtremalC

/-! ### Section 6: Sharpness for All Even `n ≥ 6` and Exact `n = 4` Boundary -/

section SharpnessAndBoundary

/-- Proposition 1.4 (`\label{PROP-degreesharp}`, Section 5) for every even `n ≥ 6`: there exists
an `n`-vertex oriented graph `D` with `σ_{+-}(D) = ⌈(3 * n + 2) / 4⌉ - 1` and no antidirected
Hamilton cycle. -/
theorem exists_sharp_no_antiDirectedHamiltonCycle {n : ℕ} (heven : Even n) (hn : 6 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (D : Digraph V),
      Fintype.card V = n ∧
      D.IsOriented ∧
      oreSum D = Nat.ceil ((3 * (n : ℝ) + 2) / 4) - 1 ∧
      ¬ HasAntiDirectedHamiltonCycle D := by
  rcases heven with ⟨k, rfl⟩
  have hceil_eq : ∀ a b : ℕ, (k + k : ℕ) = 4 * a + b → 2 ≤ b → b ≤ 4 →
      Nat.ceil ((3 * ((k + k : ℕ) : ℝ) + 2) / 4) = 3 * a + b := by
    intro a b hnk hb2 hb4
    rw [Nat.ceil_eq_iff (by positivity)]
    have hnkR : ((k + k : ℕ) : ℝ) = 4 * (a : ℝ) + (b : ℝ) := by exact_mod_cast hnk
    have hb2R : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
    have hb4R : (b : ℝ) ≤ 4 := by exact_mod_cast hb4
    rw [hnkR, Nat.cast_sub (by omega)]; push_cast; constructor <;> linarith
  have hmod : ((k + k) % 8 = 0 ∨ (k + k) % 8 = 4) ∨ (k + k) % 8 = 2 ∨ (k + k) % 8 = 6 := by omega
  rcases hmod with h04 | h2 | h6
  · let s := (k + k) / 4
    have hs : 2 ≤ s := by omega
    have hcard : Fintype.card (Unit ⊕ Fin s ⊕ Fin (2 * s - 1) ⊕ Fin s) = k + k := by simp; omega
    have hceil := hceil_eq (s - 1) 4 (by omega) (by omega) (by omega)
    refine ⟨Unit ⊕ Fin s ⊕ Fin (2 * s - 1) ⊕ Fin s, inferInstance, extremalGraphB s,
      hcard, extremalGraphB_isOriented hs, ?_, not_hasAntiDirectedHamiltonCycle_extremalGraphB hs⟩
    rw [extremalGraphB_oreSum hs, hceil]; omega
  · let s := (k + k) / 4
    have hs : 1 ≤ s := by omega
    have hcard : Fintype.card (Fin (s + 1) ⊕ Fin (2 * s) ⊕ Fin (s + 1)) = k + k := by simp; omega
    have hceil := hceil_eq s 2 (by omega) (by omega) (by omega)
    refine ⟨Fin (s + 1) ⊕ Fin (2 * s) ⊕ Fin (s + 1), inferInstance, extremalGraphC s,
      hcard, extremalGraphC_isOriented hs, ?_, not_hasAntiDirectedHamiltonCycle_extremalGraphC hs⟩
    rw [extremalGraphC_oreSum hs, hceil]; omega
  · let s := (k + k) / 8
    have hcard : Fintype.card
        (Fin (2 * s + 1) ⊕ Fin (2 * s + 2) ⊕ Fin (2 * s + 1) ⊕ Fin (2 * s + 2)) = k + k := by
      simp; omega
    have hceil := hceil_eq (2 * s + 1) 2 (by omega) (by omega) (by omega)
    refine ⟨Fin (2 * s + 1) ⊕ Fin (2 * s + 2) ⊕ Fin (2 * s + 1) ⊕ Fin (2 * s + 2),
      inferInstance, extremalGraphA s,
      hcard, extremalGraphA_isOriented s, ?_, not_hasAntiDirectedHamiltonCycle_extremalGraphA s⟩
    rw [extremalGraphA_oreSum s, hceil]; omega

/-- Exact `n = 4` boundary: every `4`-vertex oriented graph `D` satisfies `σ_{+-}(D) < 3`, so the
formula `⌈(3 * n + 2) / 4⌉ - 1` (`= 3` at `n = 4`) cannot be realized on `4` vertices. -/
theorem no_oriented_graph_fin4_oreSum_ge_three (D : Digraph (Fin 4)) (hD : D.IsOriented) :
    oreSum D < 3 := by
  by_contra hge; push Not at hge
  have hdeg_le : ∀ x : Fin 4, D.outDegree x + D.inDegree x ≤ 3 := fun x ↦ by
    have h := outDegreeIn_add_inDegreeIn_le_card_sdiff hD x Finset.univ
    simp only [outDegreeIn_univ, inDegreeIn_univ,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_singleton,
      Fintype.card_fin] at h
    exact h
  have htourn : ∀ x y : Fin 4, x ≠ y → D.Adj x y ∨ D.Adj y x := by
    intro x y hne; by_contra hnone; push Not at hnone
    have h1 := oreSum_le hne hnone.1; have h2 := oreSum_le hne.symm hnone.2
    have h3 := hdeg_le x; have h4 := hdeg_le y; have h5 : 3 ≤ oreSum D := hge
    have hx_eq3 : D.outDegree x + D.inDegree x = 3 := by omega
    classical
    have hsub : Finset.univ.filter (fun z : Fin 4 ↦ D.Adj x z ∨ D.Adj z x) ⊆
        Finset.univ \ {x} := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_singleton] at hz ⊢
      rintro rfl; exact hz.elim (hD.isLoopless z) (hD.isLoopless z)
    have hdisj : Disjoint (Finset.univ.filter fun z : Fin 4 ↦ D.Adj x z)
        (Finset.univ.filter fun z : Fin 4 ↦ D.Adj z x) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      exact hD (Finset.mem_filter.mp hz1).2 (Finset.mem_filter.mp hz2).2
    have hunion : Finset.univ.filter (fun z : Fin 4 ↦ D.Adj x z ∨ D.Adj z x) =
        (Finset.univ.filter fun z : Fin 4 ↦ D.Adj x z) ∪
        (Finset.univ.filter fun z : Fin 4 ↦ D.Adj z x) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    have hcard3 : #(Finset.univ.filter fun z : Fin 4 ↦ D.Adj x z ∨ D.Adj z x) = 3 := by
      have ho : #(Finset.univ.filter fun z : Fin 4 ↦ D.Adj x z) = D.outDegree x := by
        rw [Digraph.outDegree_eq_card_filter]
      have hi : #(Finset.univ.filter fun z : Fin 4 ↦ D.Adj z x) = D.inDegree x := by
        rw [Digraph.inDegree_eq_card_filter]
      rw [hunion, Finset.card_union_of_disjoint hdisj, ho, hi]; omega
    have heq : Finset.univ.filter (fun z : Fin 4 ↦ D.Adj x z ∨ D.Adj z x) = Finset.univ \ {x} := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_singleton, Fintype.card_fin]; omega
    have hy_in : y ∈ Finset.univ \ {x} :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using hne.symm⟩
    rw [← heq] at hy_in; exact (Finset.mem_filter.mp hy_in).2.elim hnone.1 hnone.2
  have hT : D.IsTournament :=
    Digraph.isTournament_iff_isLoopless_and_forall_ne.mpr ⟨hD.isLoopless, fun u v huv ↦
      ⟨fun h ↦ hD h, fun h ↦ (htourn u v huv).resolve_right h⟩⟩
  have hdeg_eq3 : ∀ x : Fin 4, D.outDegree x + D.inDegree x = 3 := fun x ↦ by
    simpa using hT.outDegree_add_inDegree x
  have hpos_of_adj : ∀ {a b : Fin 4}, D.Adj a b → 1 ≤ D.outDegree a ∧ 1 ≤ D.inDegree b := by
    intro a b hab; classical
    refine ⟨?_, ?_⟩
    · rw [Digraph.outDegree_eq_card_filter]
      exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
    · rw [Digraph.inDegree_eq_card_filter]
      exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  have hout_pos : ∀ x : Fin 4, 1 ≤ D.outDegree x := fun x ↦ by
    by_contra h0; let y : Fin 4 := x + 1
    have hxy : x ≠ y := by fin_cases x <;> decide
    have hadj : ¬ D.Adj x y := fun h ↦ by have := (hpos_of_adj h).1; omega
    have hyx : D.Adj y x := (htourn x y hxy).resolve_left hadj
    have h1 := oreSum_le hxy hadj; have h2 := hdeg_eq3 y; have h5 : 3 ≤ oreSum D := hge
    have hpos := (hpos_of_adj hyx).1; omega
  have hin_pos : ∀ x : Fin 4, 1 ≤ D.inDegree x := fun x ↦ by
    by_contra h0; let y : Fin 4 := x + 1
    have hxy : y ≠ x := by fin_cases x <;> decide
    have hadj : ¬ D.Adj y x := fun h ↦ by have := (hpos_of_adj h).2; omega
    have hxy' : D.Adj x y := (htourn y x hxy).resolve_left hadj
    have h1 := oreSum_le hxy hadj; have h2 := hdeg_eq3 y; have h5 : 3 ≤ oreSum D := hge
    have hpos := (hpos_of_adj hxy').2; omega
  have hsum_out : ∑ x : Fin 4, D.outDegree x = 6 := by
    have h1 := D.sum_outDegree_eq_sum_inDegree
    have h2 : ∑ x : Fin 4, (D.outDegree x + D.inDegree x) = 12 := by simp [hdeg_eq3]
    rw [Finset.sum_add_distrib] at h2; omega
  have h01 := hdeg_eq3 0; have h02 := hdeg_eq3 1; have h03 := hdeg_eq3 2; have h04 := hdeg_eq3 3
  have hp0 := hout_pos 0; have hp1 := hout_pos 1; have hp2 := hout_pos 2; have hp3 := hout_pos 3
  have hi0 := hin_pos 0; have hi1 := hin_pos 1; have hi2 := hin_pos 2; have hi3 := hin_pos 3
  have ⟨hle0, hle1, hle2, hle3⟩ :
      D.outDegree 0 ≤ 3 ∧ D.outDegree 1 ≤ 3 ∧ D.outDegree 2 ≤ 3 ∧ D.outDegree 3 ≤ 3 := by omega
  rw [Fin.sum_univ_four] at hsum_out
  obtain ⟨u₁, u₂, hu_ne, hu₁, hu₂, w₁, w₂, hw_ne, hw₁, hw₂⟩ :
      ∃ (u₁ u₂ : Fin 4), u₁ ≠ u₂ ∧ D.outDegree u₁ = 1 ∧ D.outDegree u₂ = 1 ∧
        ∃ (w₁ w₂ : Fin 4), w₁ ≠ w₂ ∧ D.outDegree w₁ = 2 ∧ D.outDegree w₂ = 2 := by
    interval_cases hd0 : D.outDegree 0 <;> interval_cases hd1 : D.outDegree 1 <;>
      interval_cases hd2 : D.outDegree 2 <;> interval_cases hd3 : D.outDegree 3 <;> try omega
    · exact ⟨0, 1, by decide, hd0, hd1, 2, 3, by decide, hd2, hd3⟩
    · exact ⟨0, 2, by decide, hd0, hd2, 1, 3, by decide, hd1, hd3⟩
    · exact ⟨0, 3, by decide, hd0, hd3, 1, 2, by decide, hd1, hd2⟩
    · exact ⟨1, 2, by decide, hd1, hd2, 0, 3, by decide, hd0, hd3⟩
    · exact ⟨1, 3, by decide, hd1, hd3, 0, 2, by decide, hd0, hd2⟩
    · exact ⟨2, 3, by decide, hd2, hd3, 0, 1, by decide, hd0, hd1⟩
  have hw₁_in : D.inDegree w₁ = 1 := by have := hdeg_eq3 w₁; omega
  have hw₂_in : D.inDegree w₂ = 1 := by have := hdeg_eq3 w₂; omega
  have hadj_uw : ∀ u w : Fin 4, D.outDegree u = 1 → D.inDegree w = 1 → D.Adj u w := by
    intro u w hu hw
    have huw_ne : u ≠ w := fun heq ↦ by subst heq; have := hdeg_eq3 u; omega
    by_contra hnot; have h1 := oreSum_le huw_ne hnot; have h5 : 3 ≤ oreSum D := hge; omega
  have h_u1_w1 := hadj_uw u₁ w₁ hu₁ hw₁_in; have h_u1_w2 := hadj_uw u₁ w₂ hu₁ hw₂_in
  have h_u2_w1 := hadj_uw u₂ w₁ hu₂ hw₁_in; have h_u2_w2 := hadj_uw u₂ w₂ hu₂ hw₂_in
  have hw1_ne_u1 : w₁ ≠ u₁ := fun h ↦ hD.isLoopless _ (h ▸ h_u1_w1)
  have hw2_ne_u1 : w₂ ≠ u₁ := fun h ↦ hD.isLoopless _ (h ▸ h_u1_w2)
  have hw1_ne_u2 : w₁ ≠ u₂ := fun h ↦ hD.isLoopless _ (h ▸ h_u2_w1)
  have hw2_ne_u2 : w₂ ≠ u₂ := fun h ↦ hD.isLoopless _ (h ▸ h_u2_w2)
  have hno_three : ∀ (u a b c : Fin 4), D.outDegree u = 1 →
      a ≠ b → a ≠ c → b ≠ c → D.Adj u a → D.Adj u b → D.Adj u c → False := by
    intro u a b c hu hab hac hbc hua hub huc; classical
    have hsub : ({a, b, c} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun z ↦ D.Adj u z) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with rfl | rfl | rfl; exacts [hua, hub, huc]
    have hcard3 : #({a, b, c} : Finset (Fin 4)) = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc]
      · simp [hab, hac]
    have hle3 : 3 ≤ D.outDegree u := by
      rw [Digraph.outDegree_eq_card_filter, ← hcard3]; exact Finset.card_le_card hsub
    omega
  rcases htourn u₁ u₂ hu_ne with h12 | h21
  · exact hno_three u₁ u₂ w₁ w₂ hu₁ hw1_ne_u2.symm hw2_ne_u2.symm hw_ne h12 h_u1_w1 h_u1_w2
  · exact hno_three u₂ u₁ w₁ w₂ hu₂ hw1_ne_u1.symm hw2_ne_u1.symm hw_ne h21 h_u2_w1 h_u2_w2

end SharpnessAndBoundary

end Papers.arxiv_2511_11302
