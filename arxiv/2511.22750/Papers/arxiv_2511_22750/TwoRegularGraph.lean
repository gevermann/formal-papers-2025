module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haran Mouli, "The Index Problem for
   Subgroup Intersections", arXiv:2511.22750, https://arxiv.org/abs/2511.22750. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_22750.Defs

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_22750.CosetGraph

/-!
# Two-Regular Bipartite Complements and the Family `(n, nl, n(n-2)l)`

This module formalizes Theorem `\label{thm: (n, nl, n(n-2)l)}` (parts 1 and 2) from Section 3
of `arXiv:2511.22750`, characterizing index-realizability of `(n, n, n * (n - 2))` and
`(n, n * l, n * (n - 2) * l)` for `2 < n` and `0 < l`.

## Main declarations

- `Papers.arxiv_2511_22750.not_indexRealizable_two_sub_mul_iff`: for `2 < n`,
  `(n, n, n * (n - 2))` is not index-realizable iff `Odd n ∧ n ≠ 3`.
- `Papers.arxiv_2511_22750.indexRealizable_two_sub_mul_iff`: positive characterization
  `IndexRealizable n n (n * (n - 2)) ↔ Even n ∨ n = 3`.
- `Papers.arxiv_2511_22750.not_indexRealizable_mul_sub_two_mul_iff`: for `2 < n` and `0 < l`,
  `(n, n * l, n * (n - 2) * l)` is not index-realizable iff `Odd n ∧ ¬ (n - 1 ∣ 2 * l)`.
- `Papers.arxiv_2511_22750.indexRealizable_mul_sub_two_mul_iff`: positive characterization
  `IndexRealizable n (n * l) (n * (n - 2) * l) ↔ Even n ∨ n - 1 ∣ 2 * l`.

## Source correspondence

- `main.tex` (`arXiv:2511.22750`, Section 3):
  - `\label{thm: (n, nl, n(n-2)l)}` (1): `not_indexRealizable_two_sub_mul_iff`,
    `indexRealizable_two_sub_mul_iff`.
  - `\label{thm: (n, nl, n(n-2)l)}` (2): `not_indexRealizable_mul_sub_two_mul_iff`,
    `indexRealizable_mul_sub_two_mul_iff`.

## Formalization Notes

None in the theorem statements; in the proof of (2) (line 284 of the source), the second factor
for even `n = 2m` is `(2, 2l, 4l)` (not `(2, 2l, 2l)`) so that the product's third entry is
`n * (n - 2) * l`.
-/

public section

namespace Papers.arxiv_2511_22750

section PositiveConstructions

private theorem indexRealizable_two_sub_mul_of_even {n : ℕ} (hn : 2 < n) (heven : Even n) :
    IndexRealizable n n (n * (n - 2)) := by
  rcases heven with ⟨m, rfl⟩
  have hm : 1 < m := by omega
  have h1 : IndexRealizable m m (m * (m - 1)) := indexRealizable_sub_one_mul hm
  have h2 : IndexRealizable 2 2 (2 * 2) := indexRealizable_mul_right (by omega) (by omega)
  have hprod := indexRealizable_mul h1 h2
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
  have ha : m * 2 = m + m := by omega
  have hc : m * (m - 1) * (2 * 2) = (m + m) * (m + m - 2) := by
    rw [hk]
    have hsub1 : 2 + k - 1 = k + 1 := by omega
    have hsub2 : 2 + k + (2 + k) - 2 = 2 * (k + 1) := by omega
    rw [hsub1, hsub2]
    ring
  rwa [ha, hc] at hprod

private theorem indexRealizable_three_three_three :
    IndexRealizable 3 3 (3 * (3 - 2)) := by
  have h : IndexRealizable 3 3 3 :=
    indexRealizable_of_lcm_dvd_of_dvd_mul (by omega) (by omega) (by omega)
      (by decide) (by decide)
  simpa using h

private theorem indexRealizable_mul_sub_two_mul_of_even {n l : ℕ} (hn : 2 < n) (hl : 0 < l)
    (heven : Even n) :
    IndexRealizable n (n * l) (n * (n - 2) * l) := by
  rcases heven with ⟨m, rfl⟩
  have hm : 1 < m := by omega
  have h1 : IndexRealizable m m (m * (m - 1)) := indexRealizable_sub_one_mul hm
  have h2 : IndexRealizable 2 (2 * l) (2 * (2 * l)) :=
    indexRealizable_mul_right (by omega) (by omega)
  have hprod := indexRealizable_mul h1 h2
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
  have ha : m * 2 = m + m := by omega
  have hb : m * (2 * l) = (m + m) * l := by ring
  have hc : m * (m - 1) * (2 * (2 * l)) = (m + m) * (m + m - 2) * l := by
    rw [hk]
    have hsub1 : 2 + k - 1 = k + 1 := by omega
    have hsub2 : 2 + k + (2 + k) - 2 = 2 * (k + 1) := by omega
    rw [hsub1, hsub2]
    ring
  rwa [ha, hb, hc] at hprod

private theorem exists_perm_map_point_and_pair {α : Type*}
    {h₁ h₂ a₁ b₁ a₂ b₂ : α} (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂)
    (hh₁a : h₁ ≠ a₁) (hh₁b : h₁ ≠ b₁) (hh₂a : h₂ ≠ a₂) (hh₂b : h₂ ≠ b₂) :
    ∃ σ : Equiv.Perm α, σ h₁ = h₂ ∧ σ a₁ = a₂ ∧ σ b₁ = b₂ := by
  classical
  let σ₁ : Equiv.Perm α := Equiv.swap h₁ h₂
  have hσ₁h : σ₁ h₁ = h₂ := Equiv.swap_apply_left h₁ h₂
  have hσ₁a : σ₁ a₁ ≠ h₂ := by
    rw [← hσ₁h]
    exact σ₁.injective.ne hh₁a.symm
  have hσ₁b : σ₁ b₁ ≠ h₂ := by
    rw [← hσ₁h]
    exact σ₁.injective.ne hh₁b.symm
  have hσ₁ab : σ₁ a₁ ≠ σ₁ b₁ := σ₁.injective.ne hab₁
  let σ₂ : Equiv.Perm α := Equiv.swap (σ₁ a₁) a₂
  have hσ₂h : σ₂ h₂ = h₂ := Equiv.swap_apply_of_ne_of_ne hσ₁a.symm hh₂a
  have hσ₂a : σ₂ (σ₁ a₁) = a₂ := Equiv.swap_apply_left (σ₁ a₁) a₂
  have hσ₂b_h : σ₂ (σ₁ b₁) ≠ h₂ := by
    intro h
    have hinj := h.trans hσ₂h.symm
    exact hσ₁b (σ₂.injective hinj)
  have hσ₂b_a : σ₂ (σ₁ b₁) ≠ a₂ := by
    rw [← hσ₂a]
    exact σ₂.injective.ne hσ₁ab.symm
  let σ₃ : Equiv.Perm α := Equiv.swap (σ₂ (σ₁ b₁)) b₂
  have hσ₃h : σ₃ h₂ = h₂ := Equiv.swap_apply_of_ne_of_ne hσ₂b_h.symm hh₂b
  have hσ₃a : σ₃ a₂ = a₂ := Equiv.swap_apply_of_ne_of_ne hσ₂b_a.symm hab₂
  have hσ₃b : σ₃ (σ₂ (σ₁ b₁)) = b₂ := Equiv.swap_apply_left (σ₂ (σ₁ b₁)) b₂
  refine ⟨σ₃ * σ₂ * σ₁, ?_, ?_, ?_⟩
  · simp [Equiv.Perm.mul_apply, hσ₁h, hσ₂h, hσ₃h]
  · simp [Equiv.Perm.mul_apply, hσ₂a, hσ₃a]
  · simp [Equiv.Perm.mul_apply, hσ₃b]

private theorem exists_perm_map_point_and_finset_two {α : Type*}
    {h₁ h₂ : α} {S₁ S₂ : Finset α} (hS₁ : S₁.card = 2) (hS₂ : S₂.card = 2)
    (hh₁ : h₁ ∉ S₁) (hh₂ : h₂ ∉ S₂) :
    ∃ σ : Equiv.Perm α, σ h₁ = h₂ ∧ S₁.map σ.toEmbedding = S₂ := by
  classical
  rcases Finset.card_eq_two.mp hS₁ with ⟨a₁, b₁, hab₁, rfl⟩
  rcases Finset.card_eq_two.mp hS₂ with ⟨a₂, b₂, hab₂, rfl⟩
  have hh₁a : h₁ ≠ a₁ := fun h ↦ hh₁ (by simp [h])
  have hh₁b : h₁ ≠ b₁ := fun h ↦ hh₁ (by simp [h])
  have hh₂a : h₂ ≠ a₂ := fun h ↦ hh₂ (by simp [h])
  have hh₂b : h₂ ≠ b₂ := fun h ↦ hh₂ (by simp [h])
  obtain ⟨σ, hσh, hσa, hσb⟩ :=
    exists_perm_map_point_and_pair hab₁ hab₂ hh₁a hh₁b hh₂a hh₂b
  refine ⟨σ, hσh, ?_⟩
  ext x
  simp [hσa, hσb]

private def permFinsetTwo {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm {S : Finset (Fin n) // S.card = 2} where
  toFun S := ⟨S.1.map σ.toEmbedding, by simp [S.2]⟩
  invFun S := ⟨S.1.map σ.symm.toEmbedding, by simp [S.2]⟩
  left_inv S := Subtype.ext (by ext x; simp)
  right_inv S := Subtype.ext (by ext x; simp)

private def completePairsComplementGraph (n m : ℕ) :
    SimpleGraph (Fin n ⊕ ({S : Finset (Fin n) // S.card = 2} × Fin m)) where
  Adj
    | .inl h, .inr p => h ∉ p.1.1
    | .inr p, .inl h => h ∉ p.1.1
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

private theorem card_finset_two_eq_choose (n : ℕ) :
    Nat.card {S : Finset (Fin n) // S.card = 2} = n.choose 2 := by
  let e : {S : Finset (Fin n) // S.card = 2} ≃
      ↥((Finset.univ : Finset (Fin n)).powersetCard 2) :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
      invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

private theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  have hdvd : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by simp; ring⟩
  exact Nat.mul_div_cancel' hdvd

private theorem indexRealizable_mul_sub_two_mul_of_dvd {n l : ℕ} (hn : 2 < n) (hl : 0 < l)
    (hdvd : n - 1 ∣ 2 * l) :
    IndexRealizable n (n * l) (n * (n - 2) * l) := by
  classical
  rcases hdvd with ⟨m, hm⟩
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hm; omega
    · exact h
  let η := Fin n
  let κ := {S : Finset (Fin n) // S.card = 2} × Fin m
  let Γ := completePairsComplementGraph n m
  have hbip : Γ.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    { disjoint := by simp [Set.disjoint_left]
      mem_of_adj := fun u v huv ↦ by
        cases u <;> cases v
        · exact False.elim huv
        · exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
        · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
        · exact False.elim huv }
  have hiso : ∀ v : η ⊕ κ, ¬ Γ.IsIsolated v := by
    intro v hv
    rcases v with h | ⟨S, i⟩
    · have hcard : 2 ≤ (Finset.univ.erase h : Finset (Fin n)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ h), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
      have hhS : h ∉ S := fun hh ↦ (Finset.mem_erase.mp (hSsub hh)).1 rfl
      exact hv (Sum.inr (⟨S, hScard⟩, ⟨0, hmpos⟩)) hhS
    · have hcard : 0 < ((Finset.univ : Finset (Fin n)) \ S.1).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, S.2]
        omega
      obtain ⟨h, hh⟩ := Finset.card_pos.mp hcard
      exact hv (Sum.inl h) (Finset.mem_sdiff.mp hh).2
  have ha : Nat.card η = n := Nat.card_fin n
  have hb : Nat.card κ = n * l := by
    have hκ : Nat.card κ = n.choose 2 * m := by
      rw [Nat.card_prod, card_finset_two_eq_choose, Nat.card_fin]
    have hmul : 2 * Nat.card κ = 2 * (n * l) := by
      calc
        2 * Nat.card κ = (2 * n.choose 2) * m := by rw [hκ]; ring
        _ = n * ((n - 1) * m) := by rw [two_mul_choose_two]; ring
        _ = n * (2 * l) := by rw [← hm]
        _ = 2 * (n * l) := by ring
    exact Nat.mul_left_cancel (by omega) hmul
  have htrans : MulAction.IsPretransitive (bipartiteAutEdgeHom Γ).range Γ.edgeSet := by
    rw [isPretransitive_bipartiteAutEdgeHom_range_iff]
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    rw [SimpleGraph.mem_edgeSet] at he₁ he₂
    have extract : ∀ {u v : η ⊕ κ}, Γ.Adj u v →
        ∃ (h : η) (p : κ), h ∉ p.1.1 ∧ s(u, v) = s(Sum.inl h, Sum.inr p) := by
      intro u v huv
      cases u <;> cases v
      · exact False.elim huv
      · exact ⟨_, _, huv, rfl⟩
      · exact ⟨_, _, huv, Sym2.eq_swap⟩
      · exact False.elim huv
    obtain ⟨h₁, ⟨S₁, i₁⟩, hh₁, hs₁⟩ := extract he₁
    obtain ⟨h₂, ⟨S₂, i₂⟩, hh₂, hs₂⟩ := extract he₂
    obtain ⟨σ, hσh, hσS⟩ := exists_perm_map_point_and_finset_two S₁.2 S₂.2 hh₁ hh₂
    let τ : Equiv.Perm (Fin m) := Equiv.swap i₁ i₂
    let g : Equiv.Perm κ := (permFinsetTwo σ).prodCongr τ
    have hadj : ∀ h p,
        Γ.Adj (Sum.inl (σ h)) (Sum.inr (g p)) ↔ Γ.Adj (Sum.inl h) (Sum.inr p) := by
      intro h ⟨S, i⟩
      change σ h ∉ S.1.map σ.toEmbedding ↔ h ∉ S.1
      simp
    let φ : bipartiteAut Γ := bipartiteAut.ofEquiv hbip σ g hadj
    refine ⟨φ, Subtype.ext ?_⟩
    rw [bipartiteAutEdge_coe]
    change Sym2.map φ.1 s(u₁, v₁) = s(u₂, v₂)
    rw [hs₁, hs₂, Sym2.map_mk, bipartiteAut_apply_inl, bipartiteAut_apply_inr,
      bipartiteAutLeft_ofEquiv, bipartiteAutRight_ofEquiv, hσh]
    have hgp : g (S₁, i₁) = (S₂, i₂) := by
      ext1
      · exact Subtype.ext hσS
      · exact Equiv.swap_apply_left i₁ i₂
    rw [hgp]
  have hright := bipartiteAut_isPretransitive_right Γ hbip hiso htrans
  have hk₀_card : 2 ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨S₀, -, hS₀⟩ := Finset.exists_subset_card_eq hk₀_card
  let k₀ : κ := (⟨S₀, hS₀⟩, ⟨0, hmpos⟩)
  have hdeg : Γ.degree (Sum.inr k₀) = n - 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    let t : Finset (Fin n) := Finset.univ \ S₀
    have hcard_t : t.card = n - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hS₀]
    rw [← hcard_t]
    symm
    refine Finset.card_bij (fun h _ ↦ Sum.inl h) ?_ ?_ ?_
    · intro h hh
      rw [SimpleGraph.mem_neighborFinset]
      exact (Finset.mem_sdiff.mp hh).2
    · intro a _ b _ hab
      exact Sum.inl.inj hab
    · rintro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      rcases u with h | k
      · exact ⟨h, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
      · exact False.elim hu
  have hc : Nat.card Γ.edgeSet = n * (n - 2) * l := by
    have hmul := bipartiteGraph_card_edgeSet_eq_mul_degree_right Γ hbip hright k₀
    rw [← Nat.card_eq_fintype_card, hb, hdeg] at hmul
    rw [← hmul]
    ring
  have hcpos : 0 < n * (n - 2) * l :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hl
  exact indexRealizable_of_bipartiteGraph Γ hbip hiso ha hb hc hcpos htrans

end PositiveConstructions

section BipartiteComplement

private def bipartiteComplement {η κ : Type*} (Γ : SimpleGraph (η ⊕ κ)) :
    SimpleGraph (η ⊕ κ) where
  Adj
    | .inl h, .inr k => ¬ Γ.Adj (.inl h) (.inr k)
    | .inr k, .inl h => ¬ Γ.Adj (.inl h) (.inr k)
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

private theorem bipartiteComplement_adj_inl_inr {η κ : Type*} (Γ : SimpleGraph (η ⊕ κ))
    (h : η) (k : κ) :
    (bipartiteComplement Γ).Adj (Sum.inl h) (Sum.inr k) ↔ ¬ Γ.Adj (Sum.inl h) (Sum.inr k) :=
  Iff.rfl

private theorem bipartiteComplement_adj_inr_inl {η κ : Type*} (Γ : SimpleGraph (η ⊕ κ))
    (k : κ) (h : η) :
    (bipartiteComplement Γ).Adj (Sum.inr k) (Sum.inl h) ↔ ¬ Γ.Adj (Sum.inl h) (Sum.inr k) :=
  Iff.rfl

private theorem bipartiteComplement_adj_bipartiteAut_iff {η κ : Type*}
    {Γ : SimpleGraph (η ⊕ κ)} (φ : bipartiteAut Γ) (u v : η ⊕ κ) :
    (bipartiteComplement Γ).Adj (φ.1 u) (φ.1 v) ↔ (bipartiteComplement Γ).Adj u v := by
  rcases u with h₁ | k₁ <;> rcases v with h₂ | k₂
  · simp [bipartiteComplement]
  · simp [bipartiteComplement_adj_inl_inr]
  · simp [bipartiteComplement_adj_inr_inl]
  · simp [bipartiteComplement]

private def bipartiteComplementAutIso {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (φ : bipartiteAut Γ) : bipartiteComplement Γ ≃g bipartiteComplement Γ where
  toEquiv := φ.1.toEquiv
  map_rel_iff' := bipartiteComplement_adj_bipartiteAut_iff φ _ _

private theorem bipartiteComplement_reachable_map {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (φ : bipartiteAut Γ) {u v : η ⊕ κ}
    (hreach : (bipartiteComplement Γ).Reachable u v) :
    (bipartiteComplement Γ).Reachable (φ.1 u) (φ.1 v) :=
  hreach.map (bipartiteComplementAutIso φ).toHom

private theorem bipartiteComplement_reachable_iff {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (φ : bipartiteAut Γ) (u v : η ⊕ κ) :
    (bipartiteComplement Γ).Reachable (φ.1 u) (φ.1 v) ↔
      (bipartiteComplement Γ).Reachable u v := by
  constructor
  · intro hr
    have hr' := bipartiteComplement_reachable_map φ⁻¹ hr
    simpa [bipartiteAut_apply_inl, bipartiteAut_apply_inr] using hr'
  · exact bipartiteComplement_reachable_map φ

private theorem degree_add_bipartiteComplement_degree_inl {η κ : Type*}
    [Fintype η] [Fintype κ]
    (Γ : SimpleGraph (η ⊕ κ)) [DecidableRel Γ.Adj] [DecidableRel (bipartiteComplement Γ).Adj]
    (hbip : Γ.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (h : η) :
    Γ.degree (Sum.inl h) + (bipartiteComplement Γ).degree (Sum.inl h) = Fintype.card κ := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let S₁ := Γ.neighborFinset (Sum.inl h)
  let S₂ := (bipartiteComplement Γ).neighborFinset (Sum.inl h)
  let R : Finset (η ⊕ κ) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [SimpleGraph.mem_neighborFinset] at hv₁ hv₂
    rcases v with h' | k
    · exact hv₂
    · exact hv₂ hv₁
  have hunion : S₁ ∪ S₂ = R := by
    ext v
    rw [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
      Finset.mem_map]
    rcases v with h' | k
    · constructor
      · rintro (hadj | hbad)
        · exact False.elim (Set.disjoint_left.mp hbip.disjoint
            ⟨h', rfl⟩ (hbip.mem_of_mem_adj ⟨h, rfl⟩ hadj))
        · exact False.elim hbad
      · rintro ⟨k, _, hk⟩
        cases hk
    · constructor
      · intro _
        exact ⟨k, Finset.mem_univ _, rfl⟩
      · intro _
        rw [bipartiteComplement_adj_inl_inr]
        exact em (Γ.Adj (Sum.inl h) (Sum.inr k))
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_map, Finset.card_univ]

private theorem degree_add_bipartiteComplement_degree_inr {η κ : Type*}
    [Fintype η] [Fintype κ]
    (Γ : SimpleGraph (η ⊕ κ)) [DecidableRel Γ.Adj] [DecidableRel (bipartiteComplement Γ).Adj]
    (hbip : Γ.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (k : κ) :
    Γ.degree (Sum.inr k) + (bipartiteComplement Γ).degree (Sum.inr k) = Fintype.card η := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let S₁ := Γ.neighborFinset (Sum.inr k)
  let S₂ := (bipartiteComplement Γ).neighborFinset (Sum.inr k)
  let L : Finset (η ⊕ κ) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [SimpleGraph.mem_neighborFinset] at hv₁ hv₂
    rcases v with h | k'
    · exact hv₂ hv₁.symm
    · exact hv₂
  have hunion : S₁ ∪ S₂ = L := by
    ext v
    rw [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
      Finset.mem_map]
    rcases v with h | k'
    · constructor
      · intro _
        exact ⟨h, Finset.mem_univ _, rfl⟩
      · intro _
        rw [bipartiteComplement_adj_inr_inl]
        by_cases hadj : Γ.Adj (Sum.inl h) (Sum.inr k)
        · exact Or.inl hadj.symm
        · exact Or.inr hadj
    · constructor
      · rintro (hadj | hbad)
        · exact False.elim (Set.disjoint_right.mp hbip.disjoint
            ⟨k', rfl⟩ (hbip.mem_of_mem_adj' ⟨k, rfl⟩ hadj.symm))
        · exact False.elim hbad
      · rintro ⟨h, _, hh⟩
        cases hh
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_map, Finset.card_univ]

private theorem bipartiteAut_edge_map_pair {η κ : Type*} (Γ : SimpleGraph (η ⊕ κ))
    (htrans : MulAction.IsPretransitive (bipartiteAutEdgeHom Γ).range Γ.edgeSet)
    {h₁ h₂ : η} {k₁ k₂ : κ}
    (hadj₁ : Γ.Adj (Sum.inl h₁) (Sum.inr k₁))
    (hadj₂ : Γ.Adj (Sum.inl h₂) (Sum.inr k₂)) :
    ∃ φ : bipartiteAut Γ, bipartiteAutLeft φ h₁ = h₂ ∧ bipartiteAutRight φ k₁ = k₂ := by
  rw [isPretransitive_bipartiteAutEdgeHom_range_iff] at htrans
  obtain ⟨φ, hφ⟩ := htrans ⟨s(Sum.inl h₁, Sum.inr k₁), hadj₁⟩ ⟨s(Sum.inl h₂, Sum.inr k₂), hadj₂⟩
  have hsym := congrArg Subtype.val hφ
  simp only [bipartiteAutEdge_coe, Sym2.map_mk, bipartiteAut_apply_inl,
    bipartiteAut_apply_inr, Sym2.eq_iff] at hsym
  rcases hsym with ⟨hl, hr⟩ | ⟨hbad, _⟩
  · exact ⟨φ, Sum.inl.inj hl, Sum.inr.inj hr⟩
  · cases hbad

end BipartiteComplement

section NegativePartOne

private theorem two_regular_walk_fix_of_adj {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v = 2)
    (f : G ≃g G) :
    ∀ {v x : V} (_ : G.Walk v x) {u : V}, G.Adj u v → f u = u → f v = v → f x = x := by
  classical
  intro v x p
  induction p with
  | nil =>
    intro u _ _ hfv
    exact hfv
  | @cons v w x hvw q ih =>
    intro u huv hfu hfv
    have hfw : f w = w := by
      by_cases hwu : w = u
      · subst hwu; exact hfu
      · have hpair : G.neighborFinset v = {u, w} := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            have hcard_lt : ¬ 2 < (G.neighborFinset v).card := by
              rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg v]
              omega
            by_contra hzuw
            have hsub : {u, w, z} ⊆ G.neighborFinset v := by
              intro y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl
              · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr huv.symm
              · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw
              · exact hz
            have h3 : ({u, w, z} : Finset V).card = 3 := by
              have hzu : z ≠ u := fun h ↦ hzuw (by simp [h])
              have hzw : z ≠ w := fun h ↦ hzuw (by simp [h])
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_singleton]
              · simpa [Finset.mem_singleton] using hzw.symm
              · simp [Ne.symm hwu, hzu.symm]
            have hle := Finset.card_le_card hsub
            rw [h3] at hle
            exact hcard_lt hle
          · rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg v,
              Finset.card_insert_of_notMem, Finset.card_singleton]
            simp [Ne.symm hwu]
        have hfw_mem : f w ∈ G.neighborFinset v := by
          rw [SimpleGraph.mem_neighborFinset, ← hfv, f.map_adj_iff]
          exact hvw
        rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hfw_mem
        rcases hfw_mem with heq | heq
        · exfalso
          exact hwu (f.injective (heq.trans hfu.symm))
        · exact heq
    exact ih hvw hfv hfw

private theorem two_regular_bipartite_rigidity {η κ : Type*} [Fintype η] [Fintype κ]
    (Γ : SimpleGraph (η ⊕ κ)) [DecidableRel (bipartiteComplement Γ).Adj]
    (hdeg : ∀ v : η ⊕ κ, (bipartiteComplement Γ).degree v = 2)
    (hconn : (bipartiteComplement Γ).Preconnected)
    {h₀ : η} {k₀ : κ} (hadj : (bipartiteComplement Γ).Adj (Sum.inl h₀) (Sum.inr k₀))
    {φ ψ : bipartiteAut Γ}
    (hl : bipartiteAutLeft φ h₀ = bipartiteAutLeft ψ h₀)
    (hr : bipartiteAutRight φ k₀ = bipartiteAutRight ψ k₀) :
    φ = ψ := by
  let σ : bipartiteAut Γ := ψ⁻¹ * φ
  have hσ_inl : σ.1 (Sum.inl h₀) = Sum.inl h₀ := by
    change ψ.1.symm (φ.1 (Sum.inl h₀)) = Sum.inl h₀
    rw [bipartiteAut_apply_inl, hl, ← bipartiteAut_apply_inl, ψ.1.symm_apply_apply]
  have hσ_inr : σ.1 (Sum.inr k₀) = Sum.inr k₀ := by
    change ψ.1.symm (φ.1 (Sum.inr k₀)) = Sum.inr k₀
    rw [bipartiteAut_apply_inr, hr, ← bipartiteAut_apply_inr, ψ.1.symm_apply_apply]
  have hσ_fix : ∀ x : η ⊕ κ, σ.1 x = x := by
    intro x
    obtain ⟨p⟩ := hconn (Sum.inl h₀) x
    exact two_regular_walk_fix_of_adj (bipartiteComplement Γ) hdeg
      (bipartiteComplementAutIso σ) p hadj.symm hσ_inr hσ_inl
  have hσ_one : σ = 1 := by
    apply Subtype.ext
    ext x
    exact hσ_fix x
  exact (eq_of_inv_mul_eq_one hσ_one).symm

private theorem not_indexRealizable_two_sub_mul_of_odd_ne_three {n : ℕ}
    (hn : 2 < n) (hodd : Odd n) (hne : n ≠ 3) :
    ¬ IndexRealizable n n (n * (n - 2)) := by
  classical
  intro hreal
  obtain ⟨_, _, _, η, κ, hfinη, hfinκ, Γ, hbip, hiso, hη, hκ, hcedge, htrans⟩ :=
    bipartiteGraph_of_indexRealizable hreal
  have : Fintype η := Fintype.ofFinite η
  have : Fintype κ := Fintype.ofFinite κ
  have hηcard : Fintype.card η = n := by rw [← Nat.card_eq_fintype_card, hη]
  have hκcard : Fintype.card κ = n := by rw [← Nat.card_eq_fintype_card, hκ]
  have hleft := bipartiteAut_isPretransitive_left Γ hbip hiso htrans
  have hright := bipartiteAut_isPretransitive_right Γ hbip hiso htrans
  let Γc := bipartiteComplement Γ
  have hdeg_Γ_inl : ∀ h : η, Γ.degree (Sum.inl h) = n - 2 := by
    intro h
    have hmul := bipartiteGraph_card_edgeSet_eq_mul_degree_left Γ hbip hleft h
    rw [hηcard, hcedge] at hmul
    exact Nat.mul_left_cancel (by omega) hmul
  have hdeg_Γ_inr : ∀ k : κ, Γ.degree (Sum.inr k) = n - 2 := by
    intro k
    have hmul := bipartiteGraph_card_edgeSet_eq_mul_degree_right Γ hbip hright k
    rw [hκcard, hcedge] at hmul
    exact Nat.mul_left_cancel (by omega) hmul
  have hdeg_c_inl : ∀ h : η, Γc.degree (Sum.inl h) = 2 := by
    intro h
    have hsum := degree_add_bipartiteComplement_degree_inl Γ hbip h
    change Γ.degree (Sum.inl h) + Γc.degree (Sum.inl h) = Fintype.card κ at hsum
    rw [hdeg_Γ_inl h, hκcard] at hsum
    omega
  have hdeg_c_inr : ∀ k : κ, Γc.degree (Sum.inr k) = 2 := by
    intro k
    have hsum := degree_add_bipartiteComplement_degree_inr Γ hbip k
    change Γ.degree (Sum.inr k) + Γc.degree (Sum.inr k) = Fintype.card η at hsum
    rw [hdeg_Γ_inr k, hηcard] at hsum
    omega
  have hdeg_c : ∀ v : η ⊕ κ, Γc.degree v = 2 := by
    rintro (h | k)
    · exact hdeg_c_inl h
    · exact hdeg_c_inr k
  let leftComp (C : Γc.ConnectedComponent) : Finset η :=
    Finset.univ.filter (fun h ↦ Γc.connectedComponentMk (Sum.inl h) = C)
  let rightComp (C : Γc.ConnectedComponent) : Finset κ :=
    Finset.univ.filter (fun k ↦ Γc.connectedComponentMk (Sum.inr k) = C)
  have hcomp_card_eq : ∀ C : Γc.ConnectedComponent,
      (leftComp C).card = (rightComp C).card := by
    intro C
    let E_C : Finset (η × κ) :=
      (leftComp C ×ˢ rightComp C).filter (fun p ↦ Γc.Adj (Sum.inl p.1) (Sum.inr p.2))
    have hL : 2 * (leftComp C).card = E_C.card := by
      have hsum1 : 2 * (leftComp C).card = ∑ h ∈ leftComp C, Γc.degree (Sum.inl h) := by
        simp [hdeg_c_inl, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hsum1]
      have hdeg_fib : ∀ h ∈ leftComp C,
          Γc.degree (Sum.inl h) =
            (rightComp C |>.filter (fun k ↦ Γc.Adj (Sum.inl h) (Sum.inr k))).card := by
        intro h hh
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        symm
        refine Finset.card_bij (fun k _ ↦ Sum.inr k) ?_ ?_ ?_
        · intro k hk
          rw [SimpleGraph.mem_neighborFinset]
          exact (Finset.mem_filter.mp hk).2
        · intro a _ b _ hab
          exact Sum.inr.inj hab
        · rintro v hv
          rw [SimpleGraph.mem_neighborFinset] at hv
          rcases v with h' | k
          · exact False.elim hv
          · refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hv⟩,
              rfl⟩
            have hreq :
                Γc.connectedComponentMk (Sum.inl h) = Γc.connectedComponentMk (Sum.inr k) :=
              SimpleGraph.ConnectedComponent.eq.mpr hv.reachable
            rw [← hreq]
            exact (Finset.mem_filter.mp hh).2
      rw [Finset.sum_congr rfl hdeg_fib]
      change (∑ h ∈ leftComp C,
          (rightComp C |>.filter (fun k ↦ Γc.Adj (Sum.inl h) (Sum.inr k))).card) =
        E_C.card
      simp only [E_C, Finset.card_filter, Finset.sum_product]
    have hR : 2 * (rightComp C).card = E_C.card := by
      have hsum2 : 2 * (rightComp C).card = ∑ k ∈ rightComp C, Γc.degree (Sum.inr k) := by
        simp [hdeg_c_inr, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hsum2]
      have hdeg_fib : ∀ k ∈ rightComp C,
          Γc.degree (Sum.inr k) =
            (leftComp C |>.filter (fun h ↦ Γc.Adj (Sum.inl h) (Sum.inr k))).card := by
        intro k hk
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        symm
        refine Finset.card_bij (fun h _ ↦ Sum.inl h) ?_ ?_ ?_
        · intro h hh
          rw [SimpleGraph.mem_neighborFinset]
          exact (Finset.mem_filter.mp hh).2
        · intro a _ b _ hab
          exact Sum.inl.inj hab
        · rintro v hv
          rw [SimpleGraph.mem_neighborFinset] at hv
          rcases v with h | k'
          · refine ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              hv.symm⟩, rfl⟩
            have hreq :
                Γc.connectedComponentMk (Sum.inl h) = Γc.connectedComponentMk (Sum.inr k) :=
              SimpleGraph.ConnectedComponent.eq.mpr hv.symm.reachable
            rw [hreq]
            exact (Finset.mem_filter.mp hk).2
          · exact False.elim hv
      rw [Finset.sum_congr rfl hdeg_fib]
      change (∑ k ∈ rightComp C,
          (leftComp C |>.filter (fun h ↦ Γc.Adj (Sum.inl h) (Sum.inr k))).card) =
        E_C.card
      simp only [E_C, Finset.card_filter, Finset.sum_product_right]
    omega
  obtain ⟨h₀⟩ : Nonempty η := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k_arb⟩ : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  let C₀ := Γc.connectedComponentMk (Sum.inl h₀)
  let m := (leftComp C₀).card
  have hm_ge_two : 2 ≤ m := by
    have hr : (rightComp C₀).card = m := (hcomp_card_eq C₀).symm
    rw [← hr, ← hdeg_c_inl h₀, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn
      (fun v ↦ match v with | .inl _ => k_arb | .inr k => k) ?_ ?_
    · intro v hv
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hv
      rcases v with h | k
      · exact False.elim hv
      · simp only [rightComp, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hv.reachable).symm
    · intro v₁ hv₁ v₂ hv₂ heq
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hv₁ hv₂
      rcases v₁ with h₁ | k₁ <;> rcases v₂ with h₂ | k₂
      · exact False.elim hv₁
      · exact False.elim hv₁
      · exact False.elim hv₂
      · exact congrArg Sum.inr heq
  have hm_eq : ∀ h : η, (leftComp (Γc.connectedComponentMk (Sum.inl h))).card = m := by
    intro h
    rw [isPretransitive_bipartiteAutLeftHom_range_iff] at hleft
    obtain ⟨φ, hφ⟩ := hleft h₀ h
    symm
    refine Finset.card_bij (fun h' _ ↦ bipartiteAutLeft φ h') ?_ ?_ ?_
    · intro h' hh'
      simp only [leftComp, Finset.mem_filter, Finset.mem_univ, true_and] at hh' ⊢
      have hreach : Γc.Reachable (Sum.inl h') (Sum.inl h₀) :=
        SimpleGraph.ConnectedComponent.eq.mp hh'
      have hreach' := (bipartiteComplement_reachable_iff φ (Sum.inl h') (Sum.inl h₀)).mpr hreach
      rw [bipartiteAut_apply_inl, bipartiteAut_apply_inl, hφ] at hreach'
      exact SimpleGraph.ConnectedComponent.eq.mpr hreach'
    · intro a _ b _ hab
      exact (bipartiteAutLeft φ).injective hab
    · intro h'' hh''
      refine ⟨(bipartiteAutLeft φ).symm h'', ?_, (bipartiteAutLeft φ).apply_symm_apply h''⟩
      simp only [leftComp, Finset.mem_filter, Finset.mem_univ, true_and] at hh'' ⊢
      have hreach : Γc.Reachable (Sum.inl h'') (Sum.inl h) :=
        SimpleGraph.ConnectedComponent.eq.mp hh''
      have hreach' := (bipartiteComplement_reachable_iff φ
        (Sum.inl ((bipartiteAutLeft φ).symm h'')) (Sum.inl h₀)).mp
      apply SimpleGraph.ConnectedComponent.eq.mpr
      apply hreach'
      rw [bipartiteAut_apply_inl, bipartiteAut_apply_inl, hφ,
        (bipartiteAutLeft φ).apply_symm_apply]
      exact hreach
  have hm_dvd_n : m ∣ n := by
    let Im : Finset Γc.ConnectedComponent :=
      Finset.univ.image (fun h : η ↦ Γc.connectedComponentMk (Sum.inl h))
    have hfib : (Finset.univ : Finset η).card = ∑ C ∈ Im, (leftComp C).card := by
      simpa [leftComp] using Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Im)
        (f := fun h : η ↦ Γc.connectedComponentMk (Sum.inl h))
        (fun h _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ h))
    have hsum_m : ∑ C ∈ Im, (leftComp C).card = Im.card * m := by
      have hconst : ∀ C ∈ Im, (leftComp C).card = m := by
        intro C hC
        rcases Finset.mem_image.mp hC with ⟨h, _, rfl⟩
        exact hm_eq h
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    rw [Finset.card_univ, hηcard, hsum_m] at hfib
    exact ⟨Im.card, by rw [hfib, mul_comm]⟩
  have hm_odd : Odd m := hodd.of_dvd_nat hm_dvd_n
  have hm_gt_two : 2 < m := by
    rcases hm_odd with ⟨k, hk⟩
    omega
  by_cases hmn : m < n
  · let adjK : Finset κ := Finset.univ.filter (fun k ↦ Γc.Adj (Sum.inl h₀) (Sum.inr k))
    have hadjK_sub : adjK ⊆ rightComp C₀ := by
      intro k hk
      simp only [adjK, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [rightComp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact SimpleGraph.ConnectedComponent.eq.mpr hk.reachable.symm
    have hadjK_card : adjK.card = 2 := by
      rw [← hdeg_c_inl h₀, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun k _ ↦ Sum.inr k) ?_ ?_ ?_
      · intro k hk
        rw [SimpleGraph.mem_neighborFinset]
        exact (Finset.mem_filter.mp hk).2
      · intro a _ b _ hab
        exact Sum.inr.inj hab
      · rintro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv
        rcases v with h | k
        · exact False.elim hv
        · exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    have hnot_sub : ¬ rightComp C₀ ⊆ adjK := by
      intro hsub
      have hle := Finset.card_le_card hsub
      have hrc : (rightComp C₀).card = m := (hcomp_card_eq C₀).symm
      rw [hrc, hadjK_card] at hle
      omega
    obtain ⟨k₁, hk₁_mem, hk₁_nadj⟩ := Finset.not_subset.mp hnot_sub
    have hk₁_Γ : Γ.Adj (Sum.inl h₀) (Sum.inr k₁) := by
      have hnadj : ¬ Γc.Adj (Sum.inl h₀) (Sum.inr k₁) :=
        fun h ↦ hk₁_nadj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact not_not.mp ((bipartiteComplement_adj_inl_inr Γ h₀ k₁).mp.mt hnadj)
    have hnot_univ : ¬ (Finset.univ : Finset κ) ⊆ rightComp C₀ := by
      intro hsub
      have hle := Finset.card_le_card hsub
      have hrc : (rightComp C₀).card = m := (hcomp_card_eq C₀).symm
      rw [Finset.card_univ, hκcard, hrc] at hle
      omega
    obtain ⟨k₂, -, hk₂_nmem⟩ := Finset.not_subset.mp hnot_univ
    have hk₂_Γ : Γ.Adj (Sum.inl h₀) (Sum.inr k₂) := by
      have hnreach : ¬ Γc.Reachable (Sum.inl h₀) (Sum.inr k₂) := by
        intro hreach
        apply hk₂_nmem
        simp only [rightComp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact SimpleGraph.ConnectedComponent.eq.mpr hreach.symm
      have hnadj : ¬ Γc.Adj (Sum.inl h₀) (Sum.inr k₂) := fun h ↦ hnreach h.reachable
      exact not_not.mp ((bipartiteComplement_adj_inl_inr Γ h₀ k₂).mp.mt hnadj)
    obtain ⟨φ, hφl, hφr⟩ := bipartiteAut_edge_map_pair Γ htrans hk₁_Γ hk₂_Γ
    have hreach₁ : Γc.Reachable (Sum.inl h₀) (Sum.inr k₁) := by
      simp only [rightComp, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁_mem
      exact SimpleGraph.ConnectedComponent.eq.mp hk₁_mem.symm
    have hreach₂ : Γc.Reachable (Sum.inl h₀) (Sum.inr k₂) := by
      have hm := bipartiteComplement_reachable_map φ hreach₁
      simpa [bipartiteAut_apply_inl, bipartiteAut_apply_inr, hφl, hφr] using hm
    apply hk₂_nmem
    simp only [rightComp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact SimpleGraph.ConnectedComponent.eq.mpr hreach₂.symm
  · have hm_le : m ≤ n := Nat.le_of_dvd (by omega) hm_dvd_n
    have hmn_eq : m = n := by omega
    have hleft_univ : leftComp C₀ = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hηcard]
      exact hmn_eq
    have hreach_inl : ∀ h : η, Γc.Reachable (Sum.inl h₀) (Sum.inl h) := by
      intro h
      have hh : h ∈ leftComp C₀ := by rw [hleft_univ]; exact Finset.mem_univ h
      simp only [leftComp, Finset.mem_filter, Finset.mem_univ, true_and] at hh
      exact SimpleGraph.ConnectedComponent.eq.mp hh.symm
    have hreach_inr : ∀ k : κ, Γc.Reachable (Sum.inl h₀) (Sum.inr k) := by
      intro k
      have hpos : 0 < (Γc.neighborFinset (Sum.inr k)).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_c_inr k]
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases v with h | k'
      · exact (hreach_inl h).trans hv.symm.reachable
      · exact False.elim hv
    have hconn : Γc.Preconnected := by
      intro u v
      have hu : Γc.Reachable (Sum.inl h₀) u := by
        rcases u with h | k
        · exact hreach_inl h
        · exact hreach_inr k
      have hv : Γc.Reachable (Sum.inl h₀) v := by
        rcases v with h | k
        · exact hreach_inl h
        · exact hreach_inr k
      exact hu.symm.trans hv
    have hk₀_pos : 0 < (Γc.neighborFinset (Sum.inl h₀)).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_c_inl h₀]
      omega
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hk₀_pos
    rw [SimpleGraph.mem_neighborFinset] at hv₀
    rcases v₀ with h' | k₀
    · exact False.elim hv₀
    · let E_c : Type := {p : η × κ // Γc.Adj (Sum.inl p.1) (Sum.inr p.2)}
      let f : bipartiteAut Γ → E_c := fun φ ↦
        ⟨(bipartiteAutLeft φ h₀, bipartiteAutRight φ k₀), by
          dsimp only
          rw [← bipartiteAut_apply_inl, ← bipartiteAut_apply_inr]
          exact (bipartiteComplement_adj_bipartiteAut_iff φ _ _).mpr hv₀⟩
      have hf_inj : Function.Injective f := by
        intro φ ψ hfg
        have hpair : (bipartiteAutLeft φ h₀, bipartiteAutRight φ k₀) =
            (bipartiteAutLeft ψ h₀, bipartiteAutRight ψ k₀) := congrArg Subtype.val hfg
        exact two_regular_bipartite_rigidity Γ hdeg_c hconn hv₀
          (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)
      have hcard_Ec : Nat.card E_c = 2 * n := by
        let S_E : Finset (η × κ) :=
          Finset.univ.filter (fun p : η × κ ↦ Γc.Adj (Sum.inl p.1) (Sum.inr p.2))
        let e : E_c ≃ ↥S_E :=
          { toFun := fun p ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩
            invFun := fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
        have hS_E : S_E.card = ∑ h : η,
            (Finset.univ.filter (fun k : κ ↦ Γc.Adj (Sum.inl h) (Sum.inr k))).card := by
          simp only [S_E, Finset.card_filter, Fintype.sum_prod_type]
        have hfib : ∀ h : η,
            (Finset.univ.filter (fun k : κ ↦ Γc.Adj (Sum.inl h) (Sum.inr k))).card = 2 := by
          intro h
          rw [← hdeg_c_inl h, ← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun k _ ↦ Sum.inr k) ?_ ?_ ?_
          · intro k hk
            rw [SimpleGraph.mem_neighborFinset]
            exact (Finset.mem_filter.mp hk).2
          · intro a _ b _ hab
            exact Sum.inr.inj hab
          · rintro v hv
            rw [SimpleGraph.mem_neighborFinset] at hv
            rcases v with h' | k
            · exact False.elim hv
            · exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
        rw [hS_E, Finset.sum_congr rfl (fun h _ ↦ hfib h), Finset.sum_const, smul_eq_mul,
          Finset.card_univ, hηcard, mul_comm]
      have : Finite E_c := Subtype.finite
      have : Finite (bipartiteAut Γ) := Finite.of_injective f hf_inj
      have hupper : Nat.card (bipartiteAut Γ) ≤ 2 * n := by
        rw [← hcard_Ec]
        exact Nat.card_le_card_of_injective f hf_inj
      have he_pos : 0 < Nat.card Γ.edgeSet := by
        rw [hcedge]
        exact Nat.mul_pos (by omega) (by omega)
      obtain ⟨⟨e₀, he₀⟩⟩ : Nonempty Γ.edgeSet := (Nat.card_pos_iff.mp he_pos).1
      have hinc : ∃ (h₁ : η) (k₁ : κ), Γ.Adj (Sum.inl h₁) (Sum.inr k₁) := by
        induction e₀ using Sym2.ind with | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at he₀
        rcases hbip.mem_of_adj he₀ with ⟨⟨h₁, hu⟩, ⟨k₁, hv⟩⟩ | ⟨⟨k₁, hu⟩, ⟨h₁, hv⟩⟩
        · exact ⟨h₁, k₁, hu ▸ hv ▸ he₀⟩
        · exact ⟨h₁, k₁, (hu ▸ hv ▸ he₀).symm⟩
      obtain ⟨h₁, k₁, hadj₁⟩ := hinc
      let Stab : Subgroup (bipartiteAut Γ) :=
        MulAction.stabilizer (bipartiteAut Γ) (Sum.inl h₁ : η ⊕ κ) ⊓
          MulAction.stabilizer (bipartiteAut Γ) (Sum.inr k₁ : η ⊕ κ)
      have hidx : Stab.index = n * (n - 2) := by
        rw [bipartiteAut_stabilizer_inf_index Γ htrans hadj₁, hcedge]
      have hmul : Stab.index * Nat.card Stab = Nat.card (bipartiteAut Γ) :=
        Subgroup.index_mul_card Stab
      have hstab_pos : 0 < Nat.card Stab := Nat.card_pos
      have hlower : n * (n - 2) ≤ Nat.card (bipartiteAut Γ) := by
        rw [← hidx, ← hmul]
        exact Nat.le_mul_of_pos_right _ hstab_pos
      have hle : n * (n - 2) ≤ 2 * n := hlower.trans hupper
      have hn_ge_five : 5 ≤ n := by
        rcases hodd with ⟨k, rfl⟩
        omega
      have hgt : 2 * n < n * (n - 2) := by
        have h1 : 3 ≤ n - 2 := by omega
        calc
          2 * n < 3 * n := by omega
          _ = n * 3 := by ring
          _ ≤ n * (n - 2) := Nat.mul_le_mul_left n h1
      omega

end NegativePartOne

section NegativePartTwo

private theorem not_indexRealizable_mul_sub_two_mul_of_odd_not_dvd {n l : ℕ}
    (hn : 2 < n) (hl : 0 < l) (hodd : Odd n) (hdvd : ¬ (n - 1 ∣ 2 * l)) :
    ¬ IndexRealizable n (n * l) (n * (n - 2) * l) := by
  classical
  intro hreal
  obtain ⟨_, _, _, η, κ, hfinη, hfinκ, Γ, hbip, hiso, hη, hκ, hcedge, htrans⟩ :=
    bipartiteGraph_of_indexRealizable hreal
  have : Fintype η := Fintype.ofFinite η
  have : Fintype κ := Fintype.ofFinite κ
  have hηcard : Fintype.card η = n := by rw [← Nat.card_eq_fintype_card, hη]
  have hκcard : Fintype.card κ = n * l := by rw [← Nat.card_eq_fintype_card, hκ]
  have hleft := bipartiteAut_isPretransitive_left Γ hbip hiso htrans
  have hright := bipartiteAut_isPretransitive_right Γ hbip hiso htrans
  let Γc := bipartiteComplement Γ
  have hdeg_Γ_inl : ∀ h : η, Γ.degree (Sum.inl h) = (n - 2) * l := by
    intro h
    have hmul := bipartiteGraph_card_edgeSet_eq_mul_degree_left Γ hbip hleft h
    rw [hηcard, hcedge, mul_assoc] at hmul
    exact Nat.mul_left_cancel (by omega) hmul
  have hdeg_Γ_inr : ∀ k : κ, Γ.degree (Sum.inr k) = n - 2 := by
    intro k
    have hmul := bipartiteGraph_card_edgeSet_eq_mul_degree_right Γ hbip hright k
    have hcedge' : Nat.card Γ.edgeSet = (n * l) * (n - 2) := by rw [hcedge]; ring
    rw [hκcard, hcedge'] at hmul
    exact Nat.mul_left_cancel (Nat.mul_pos (by omega) hl) hmul
  have hdeg_c_inl : ∀ h : η, Γc.degree (Sum.inl h) = 2 * l := by
    intro h
    have hsum := degree_add_bipartiteComplement_degree_inl Γ hbip h
    change Γ.degree (Sum.inl h) + Γc.degree (Sum.inl h) = Fintype.card κ at hsum
    rw [hdeg_Γ_inl h, hκcard] at hsum
    have hsplit : n * l = (n - 2) * l + 2 * l := by
      have hn2 : n = (n - 2) + 2 := by omega
      calc
        n * l = ((n - 2) + 2) * l := by rw [← hn2]
        _ = (n - 2) * l + 2 * l := by ring
    omega
  have hdeg_c_inr : ∀ k : κ, Γc.degree (Sum.inr k) = 2 := by
    intro k
    have hsum := degree_add_bipartiteComplement_degree_inr Γ hbip k
    change Γ.degree (Sum.inr k) + Γc.degree (Sum.inr k) = Fintype.card η at hsum
    rw [hdeg_Γ_inr k, hηcard] at hsum
    omega
  let endpoints (k : κ) : Finset η :=
    Finset.univ.filter (fun h ↦ Γc.Adj (Sum.inl h) (Sum.inr k))
  have hendpoints_card : ∀ k : κ, (endpoints k).card = 2 := by
    intro k
    rw [← hdeg_c_inr k, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun h _ ↦ Sum.inl h) ?_ ?_ ?_
    · intro h hh
      rw [SimpleGraph.mem_neighborFinset]
      exact (Finset.mem_filter.mp hh).2.symm
    · intro a _ b _ hab
      exact Sum.inl.inj hab
    · rintro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases v with h | k'
      · exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.symm⟩, rfl⟩
      · exact False.elim hv
  have hendpoints_map : ∀ (φ : bipartiteAut Γ) (k : κ),
      endpoints (bipartiteAutRight φ k) = (endpoints k).map (bipartiteAutLeft φ).toEmbedding := by
    intro φ k
    ext h'
    simp only [endpoints, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro hadj
      refine ⟨(bipartiteAutLeft φ).symm h', ?_, (bipartiteAutLeft φ).apply_symm_apply h'⟩
      have hbadj := (bipartiteComplement_adj_bipartiteAut_iff φ
        (Sum.inl ((bipartiteAutLeft φ).symm h')) (Sum.inr k)).mp
      apply hbadj
      simpa [bipartiteAut_apply_inl, bipartiteAut_apply_inr] using hadj
    · rintro ⟨h, hh, rfl⟩
      have hbadj := (bipartiteComplement_adj_bipartiteAut_iff φ (Sum.inl h) (Sum.inr k)).mpr hh
      simpa [bipartiteAut_apply_inl, bipartiteAut_apply_inr] using hbadj
  let H_G : SimpleGraph η :=
    { Adj := fun h₁ h₂ ↦ h₁ ≠ h₂ ∧ ∃ k : κ, h₁ ∈ endpoints k ∧ h₂ ∈ endpoints k
      symm := ⟨fun _ _ ⟨hne, k, h₁, h₂⟩ ↦ ⟨hne.symm, k, h₂, h₁⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hHG_iso_adj : ∀ (φ : bipartiteAut Γ) (h₁ h₂ : η),
      H_G.Adj (bipartiteAutLeft φ h₁) (bipartiteAutLeft φ h₂) ↔ H_G.Adj h₁ h₂ := by
    intro φ h₁ h₂
    constructor
    · rintro ⟨hne, k', hk₁', hk₂'⟩
      refine ⟨fun h ↦ hne (congrArg (bipartiteAutLeft φ) h),
        (bipartiteAutRight φ).symm k', ?_, ?_⟩
      · have hmap := hendpoints_map φ ((bipartiteAutRight φ).symm k')
        rw [(bipartiteAutRight φ).apply_symm_apply] at hmap
        rw [hmap, Finset.mem_map] at hk₁'
        rcases hk₁' with ⟨x, hx, hxeq⟩
        exact ((bipartiteAutLeft φ).injective hxeq) ▸ hx
      · have hmap := hendpoints_map φ ((bipartiteAutRight φ).symm k')
        rw [(bipartiteAutRight φ).apply_symm_apply] at hmap
        rw [hmap, Finset.mem_map] at hk₂'
        rcases hk₂' with ⟨x, hx, hxeq⟩
        exact ((bipartiteAutLeft φ).injective hxeq) ▸ hx
    · rintro ⟨hne, k, hk₁, hk₂⟩
      refine ⟨(bipartiteAutLeft φ).injective.ne hne, bipartiteAutRight φ k, ?_, ?_⟩
      · rw [hendpoints_map]
        exact Finset.mem_map.mpr ⟨h₁, hk₁, rfl⟩
      · rw [hendpoints_map]
        exact Finset.mem_map.mpr ⟨h₂, hk₂, rfl⟩
  let HG_iso (φ : bipartiteAut Γ) : H_G ≃g H_G :=
    { toEquiv := bipartiteAutLeft φ
      map_rel_iff' := hHG_iso_adj φ _ _ }
  have hHG_reach_iff : ∀ (φ : bipartiteAut Γ) (h₁ h₂ : η),
      H_G.Reachable (bipartiteAutLeft φ h₁) (bipartiteAutLeft φ h₂) ↔ H_G.Reachable h₁ h₂ := by
    intro φ h₁ h₂
    constructor
    · intro hr
      have hr' := hr.map (HG_iso φ).symm.toHom
      simpa [HG_iso] using hr'
    · intro hr
      exact hr.map (HG_iso φ).toHom
  have hHG_deg_eq : ∀ (φ : bipartiteAut Γ) (h : η),
      H_G.degree (bipartiteAutLeft φ h) = H_G.degree h := by
    intro φ h
    rw [← SimpleGraph.ncard_neighborSet, ← SimpleGraph.ncard_neighborSet,
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr ((HG_iso φ).mapNeighborSet h)).symm
  have hstab_trans : ∀ (k₀ : κ) {h₁ h₂ : η}, h₁ ∉ endpoints k₀ → h₂ ∉ endpoints k₀ →
      ∃ φ : bipartiteAut Γ, bipartiteAutLeft φ h₁ = h₂ ∧ bipartiteAutRight φ k₀ = k₀ := by
    intro k₀ h₁ h₂ hh₁ hh₂
    have hadj₁ : Γ.Adj (Sum.inl h₁) (Sum.inr k₀) := by
      have hnadj : ¬ Γc.Adj (Sum.inl h₁) (Sum.inr k₀) :=
        fun h ↦ hh₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact not_not.mp ((bipartiteComplement_adj_inl_inr Γ h₁ k₀).mp.mt hnadj)
    have hadj₂ : Γ.Adj (Sum.inl h₂) (Sum.inr k₀) := by
      have hnadj : ¬ Γc.Adj (Sum.inl h₂) (Sum.inr k₀) :=
        fun h ↦ hh₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact not_not.mp ((bipartiteComplement_adj_inl_inr Γ h₂ k₀).mp.mt hnadj)
    exact bipartiteAut_edge_map_pair Γ htrans hadj₁ hadj₂
  obtain ⟨k₀⟩ : Nonempty κ :=
    Fintype.card_pos_iff.mp (by rw [hκcard]; exact Nat.mul_pos (by omega) hl)
  rcases Finset.card_eq_two.mp (hendpoints_card k₀) with ⟨h₁, h₂, hh₁₂, hk₀_eq⟩
  have hadj₁₂ : H_G.Adj h₁ h₂ := by
    refine ⟨hh₁₂, k₀, ?_, ?_⟩
    · rw [hk₀_eq]; simp
    · rw [hk₀_eq]; simp
  by_cases hconn : H_G.Preconnected
  · let S_other : Finset η := Finset.univ \ {h₁, h₂}
    have hS_card : S_other.card = n - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hηcard,
        Finset.card_insert_of_notMem (by simp [hh₁₂]), Finset.card_singleton]
    have hS_ne : S_other.Nonempty := Finset.card_pos.mp (by omega)
    let degPair (h : η) : ℕ := (({h₁, h₂} : Finset η).filter (H_G.Adj h)).card
    have hdegPair_le : ∀ h : η, degPair h ≤ 2 := by
      intro h
      calc
        degPair h ≤ ({h₁, h₂} : Finset η).card := Finset.card_filter_le _ _
        _ = 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hh₁₂]), Finset.card_singleton]
    have hdegPair_const : ∀ h ∈ S_other, ∀ h' ∈ S_other, degPair h = degPair h' := by
      intro h hh h' hh'
      have hh_nmem : h ∉ endpoints k₀ := by
        rw [hk₀_eq]
        exact (Finset.mem_sdiff.mp hh).2
      have hh'_nmem : h' ∉ endpoints k₀ := by
        rw [hk₀_eq]
        exact (Finset.mem_sdiff.mp hh').2
      obtain ⟨φ, hφl, hφr⟩ := hstab_trans k₀ hh_nmem hh'_nmem
      have hpair_map : ∀ x : η, x ∈ ({h₁, h₂} : Finset η) ↔
          bipartiteAutLeft φ x ∈ ({h₁, h₂} : Finset η) := by
        intro x
        have hmap := hendpoints_map φ k₀
        rw [hφr, hk₀_eq] at hmap
        constructor
        · intro hx
          rw [hmap]
          exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
        · intro hx
          rw [hmap, Finset.mem_map] at hx
          rcases hx with ⟨y, hy, hyx⟩
          exact ((bipartiteAutLeft φ).injective hyx) ▸ hy
      refine Finset.card_bij (fun x _ ↦ bipartiteAutLeft φ x) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨(hpair_map x).mp hx.1, ?_⟩
        rw [← hφl, hHG_iso_adj]
        exact hx.2
      · intro a _ b _ hab
        exact (bipartiteAutLeft φ).injective hab
      · intro y hy
        rw [Finset.mem_filter] at hy
        let x := (bipartiteAutLeft φ).symm y
        refine ⟨x, Finset.mem_filter.mpr ⟨?_, ?_⟩, (bipartiteAutLeft φ).apply_symm_apply y⟩
        · exact (hpair_map x).mpr (by simpa [x] using hy.1)
        · rw [← hφl] at hy
          have hleft_eq : bipartiteAutLeft φ x = y := (bipartiteAutLeft φ).apply_symm_apply y
          exact (hHG_iso_adj φ h x).mp (hleft_eq.symm ▸ hy.2)
    obtain ⟨h₀, hh₀⟩ := hS_ne
    let r := degPair h₀
    have hr_le : r ≤ 2 := hdegPair_le h₀
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr | hr | hr
    · have hzero : ∀ h : η, h ∉ ({h₁, h₂} : Finset η) →
          ¬ H_G.Adj h₁ h ∧ ¬ H_G.Adj h₂ h := by
        intro h hh
        have hhS : h ∈ S_other := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hh⟩
        have hdp : degPair h = 0 := (hdegPair_const h hhS h₀ hh₀).trans hr
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hdp
        exact ⟨fun ha ↦ hdp (by simp) ha.symm, fun ha ↦ hdp (by simp) ha.symm⟩
      have hwalk_stay : ∀ {u v : η}, H_G.Walk u v →
          u ∈ ({h₁, h₂} : Finset η) → v ∈ ({h₁, h₂} : Finset η) := by
        intro u v p
        induction p with
        | nil => exact id
        | @cons u w v huw q ih =>
          intro hu
          apply ih
          by_contra hw
          have hno := hzero w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact hno.1 huw
          · exact hno.2 huw
      obtain ⟨p⟩ := hconn h₁ h₀
      have hh₀_in := hwalk_stay p (by simp)
      exact (Finset.mem_sdiff.mp hh₀).2 hh₀_in
    · have hone : ∀ h ∈ S_other, (H_G.Adj h₁ h ∧ ¬ H_G.Adj h₂ h) ∨
          (¬ H_G.Adj h₁ h ∧ H_G.Adj h₂ h) := by
        intro h hh
        have hdp : degPair h = 1 := (hdegPair_const h hh h₀ hh₀).trans hr
        by_cases ha1 : H_G.Adj h₁ h <;> by_cases ha2 : H_G.Adj h₂ h
        · have hsub : ({h₁, h₂} : Finset η) ⊆ ({h₁, h₂} : Finset η).filter (H_G.Adj h) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨by simp, ha1.symm⟩
            · exact Finset.mem_filter.mpr ⟨by simp, ha2.symm⟩
          have hle := Finset.card_le_card hsub
          have h2 : ({h₁, h₂} : Finset η).card = 2 := by
            rw [Finset.card_insert_of_notMem (by simp [hh₁₂]), Finset.card_singleton]
          change ({h₁, h₂} : Finset η).card ≤ degPair h at hle
          rw [h2, hdp] at hle
          omega
        · exact Or.inl ⟨ha1, ha2⟩
        · exact Or.inr ⟨ha1, ha2⟩
        · have hemp : ({h₁, h₂} : Finset η).filter (H_G.Adj h) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact fun ha ↦ ha1 ha.symm
            · exact fun ha ↦ ha2 ha.symm
          have h0 : degPair h = 0 := by simp [degPair, hemp]
          omega
      let A₁ : Finset η := S_other.filter (H_G.Adj h₁)
      let A₂ : Finset η := S_other.filter (H_G.Adj h₂)
      have hdisj : Disjoint A₁ A₂ := by
        rw [Finset.disjoint_left]
        intro h ha₁ ha₂
        rcases hone h (Finset.mem_filter.mp ha₁).1 with ⟨_, hna⟩ | ⟨hna, _⟩
        · exact hna (Finset.mem_filter.mp ha₂).2
        · exact hna (Finset.mem_filter.mp ha₁).2
      have hunion : A₁ ∪ A₂ = S_other := by
        ext h
        simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
        · intro hs
          rcases hone h hs with ⟨ha, _⟩ | ⟨_, ha⟩
          · exact Or.inl ⟨hs, ha⟩
          · exact Or.inr ⟨hs, ha⟩
      have hsum_A : A₁.card + A₂.card = n - 2 := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, hS_card]
      have hdeg₁ : H_G.degree h₁ = A₁.card + 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hnf : H_G.neighborFinset h₁ = insert h₂ A₁ := by
          ext h
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_filter]
          constructor
          · intro ha
            by_cases heq2 : h = h₂
            · exact Or.inl heq2
            · refine Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, ha⟩
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (rfl | rfl)
              · exact H_G.loopless.irrefl h ha
              · exact heq2 rfl
          · rintro (rfl | ⟨_, ha⟩)
            · exact hadj₁₂
            · exact ha
        have hh₂_nmem : h₂ ∉ A₁ := fun hm ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2
          (by simp)
        rw [hnf, Finset.card_insert_of_notMem hh₂_nmem]
      have hdeg₂ : H_G.degree h₂ = A₂.card + 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hnf : H_G.neighborFinset h₂ = insert h₁ A₂ := by
          ext h
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_filter]
          constructor
          · intro ha
            by_cases heq1 : h = h₁
            · exact Or.inl heq1
            · refine Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, ha⟩
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (rfl | rfl)
              · exact heq1 rfl
              · exact H_G.loopless.irrefl h ha
          · rintro (rfl | ⟨_, ha⟩)
            · exact hadj₁₂.symm
            · exact ha
        have hh₁_nmem : h₁ ∉ A₂ := fun hm ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2
          (by simp)
        rw [hnf, Finset.card_insert_of_notMem hh₁_nmem]
      have hdeg_eq : H_G.degree h₁ = H_G.degree h₂ := by
        rw [isPretransitive_bipartiteAutLeftHom_range_iff] at hleft
        obtain ⟨φ, hφ⟩ := hleft h₁ h₂
        rw [← hφ, hHG_deg_eq]
      have hA_eq : A₁.card = A₂.card := by omega
      have hneven_sub : n - 2 = 2 * A₁.card := by omega
      have heven_n : Even n := ⟨A₁.card + 1, by omega⟩
      exact (Nat.not_even_iff_odd.mpr hodd) heven_n
    · have htwo : ∀ h ∈ S_other, H_G.Adj h₁ h := by
        intro h hh
        have hdp : degPair h = 2 := (hdegPair_const h hh h₀ hh₀).trans hr
        have hfull : ({h₁, h₂} : Finset η).filter (H_G.Adj h) = {h₁, h₂} := by
          apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          have h2 : ({h₁, h₂} : Finset η).card = 2 := by
            rw [Finset.card_insert_of_notMem (by simp [hh₁₂]), Finset.card_singleton]
          change ({h₁, h₂} : Finset η).card ≤ degPair h
          rw [hdp, h2]
        have hm : h₁ ∈ ({h₁, h₂} : Finset η).filter (H_G.Adj h) := by rw [hfull]; simp
        exact (Finset.mem_filter.mp hm).2.symm
      have hfrom_h₁ : ∀ h : η, h ≠ h₁ → H_G.Adj h₁ h := by
        intro h hne
        by_cases heq2 : h = h₂
        · subst heq2; exact hadj₁₂
        · apply htwo
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hne, heq2]⟩
      have hcomplete : ∀ x y : η, x ≠ y → H_G.Adj x y := by
        intro x y hxy
        rw [isPretransitive_bipartiteAutLeftHom_range_iff] at hleft
        obtain ⟨φ, hφ⟩ := hleft h₁ x
        have hy' : (bipartiteAutLeft φ).symm y ≠ h₁ := by
          intro heq
          apply hxy
          rw [← hφ, ← heq, (bipartiteAutLeft φ).apply_symm_apply]
        have hadj' := hfrom_h₁ ((bipartiteAutLeft φ).symm y) hy'
        rw [← hHG_iso_adj φ, hφ, (bipartiteAutLeft φ).apply_symm_apply] at hadj'
        exact hadj'
      let P₂ : Finset (Finset η) := Finset.univ.powersetCard 2
      have hmem_endpoints_P₂ : ∀ k : κ, endpoints k ∈ P₂ := fun k ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hendpoints_card k⟩
      have hsurj : ∀ S ∈ P₂, ∃ k : κ, endpoints k = S := by
        intro S hS
        have hScard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
        rcases Finset.card_eq_two.mp hScard with ⟨x, y, hxy, rfl⟩
        obtain ⟨k, hkx, hky⟩ := (hcomplete x y hxy).2
        refine ⟨k, ?_⟩
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hkx
          · exact hky
        · rw [hendpoints_card k, Finset.card_insert_of_notMem (by simp [hxy]),
            Finset.card_singleton]
      have hfib_eq : ∀ S₁ ∈ P₂, ∀ S₂ ∈ P₂,
          (Finset.univ.filter (fun k : κ ↦ endpoints k = S₁)).card =
            (Finset.univ.filter (fun k : κ ↦ endpoints k = S₂)).card := by
        intro S₁ hS₁ S₂ hS₂
        obtain ⟨k₁, hk₁⟩ := hsurj S₁ hS₁
        obtain ⟨k₂, hk₂⟩ := hsurj S₂ hS₂
        rw [isPretransitive_bipartiteAutRightHom_range_iff] at hright
        obtain ⟨φ, hφ⟩ := hright k₁ k₂
        refine Finset.card_bij (fun k _ ↦ bipartiteAutRight φ k) ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          rw [hendpoints_map, hk, ← hk₁, ← hendpoints_map, hφ, hk₂]
        · intro a _ b _ hab
          exact (bipartiteAutRight φ).injective hab
        · intro k' hk'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
          refine ⟨(bipartiteAutRight φ).symm k', ?_, (bipartiteAutRight φ).apply_symm_apply k'⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply Finset.map_injective (bipartiteAutLeft φ).toEmbedding
          rw [← hendpoints_map, (bipartiteAutRight φ).apply_symm_apply, hk', ← hk₂,
            ← hφ, hendpoints_map, hk₁]
      let S₀ := endpoints k₀
      have hS₀_mem : S₀ ∈ P₂ := hmem_endpoints_P₂ k₀
      let c := (Finset.univ.filter (fun k : κ ↦ endpoints k = S₀)).card
      have hκ_mul : Fintype.card κ = P₂.card * c := by
        have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset κ)) (t := P₂)
          (f := endpoints) (fun k _ ↦ hmem_endpoints_P₂ k)
        have hconst : ∀ S ∈ P₂, (Finset.univ.filter (fun k : κ ↦ endpoints k = S)).card = c :=
          fun S hS ↦ hfib_eq S hS S₀ hS₀_mem
        rw [Finset.card_univ] at hfib
        rw [hfib, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      have hP₂_card : P₂.card = n.choose 2 := by
        rw [Finset.card_powersetCard, Finset.card_univ, hηcard]
      have hdvd_choose : n.choose 2 ∣ n * l := by
        rw [← hκcard, hκ_mul, hP₂_card]
        exact dvd_mul_right _ _
      rcases hdvd_choose with ⟨m, hm⟩
      have hm_dvd : n - 1 ∣ 2 * l := by
        have hmul : n * (2 * l) = n * ((n - 1) * m) := by
          calc
            n * (2 * l) = 2 * (n * l) := by ring
            _ = (2 * n.choose 2) * m := by rw [hm]; ring
            _ = n * ((n - 1) * m) := by rw [two_mul_choose_two]; ring
        exact ⟨m, Nat.mul_left_cancel (by omega) hmul⟩
      exact hdvd hm_dvd
  · have hnot_all : ¬ ∀ h : η, H_G.Reachable h₁ h := by
      intro hall
      apply hconn
      intro u v
      exact (hall u).symm.trans (hall v)
    push Not at hnot_all
    obtain ⟨h_out, hh_out⟩ := hnot_all
    have hh_out_nmem : h_out ∉ endpoints k₀ := by
      intro hmem
      apply hh_out
      rw [hk₀_eq] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with heq | heq
      · rw [heq]
      · rw [heq]
        exact hadj₁₂.reachable
    let C₁ : Finset η := Finset.univ.filter (fun h ↦ H_G.Reachable h₁ h)
    have hC₁_sub : C₁ ⊆ ({h₁, h₂} : Finset η) := by
      intro h hh
      by_contra hnmem
      have hh_nmem : h ∉ endpoints k₀ := by rw [hk₀_eq]; exact hnmem
      obtain ⟨φ, hφl, hφr⟩ := hstab_trans k₀ hh_nmem hh_out_nmem
      have hreach_h : H_G.Reachable h₁ h := (Finset.mem_filter.mp hh).2
      have hreach_φ : H_G.Reachable (bipartiteAutLeft φ h₁) (bipartiteAutLeft φ h) :=
        (hHG_reach_iff φ h₁ h).mpr hreach_h
      rw [hφl] at hreach_φ
      have hφ_in : bipartiteAutLeft φ h₁ ∈ endpoints k₀ := by
        have hmem : h₁ ∈ endpoints k₀ := by rw [hk₀_eq]; simp
        have hmap := hendpoints_map φ k₀
        rw [hφr] at hmap
        rw [hmap]
        exact Finset.mem_map.mpr ⟨h₁, hmem, rfl⟩
      rw [hk₀_eq] at hφ_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hφ_in
      apply hh_out
      rcases hφ_in with heq | heq
      · exact heq ▸ hreach_φ
      · exact hadj₁₂.reachable.trans (heq ▸ hreach_φ)
    have hsub_C₁ : ({h₁, h₂} : Finset η) ⊆ C₁ := by
      intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hh with heq | heq
      · rw [heq]
      · rw [heq]
        exact hadj₁₂.reachable
    have hC₁_eq : C₁ = {h₁, h₂} := Finset.Subset.antisymm hC₁_sub hsub_C₁
    have hC₁_card : C₁.card = 2 := by
      rw [hC₁_eq, Finset.card_insert_of_notMem (by simp [hh₁₂]), Finset.card_singleton]
    let comp (C : H_G.ConnectedComponent) : Finset η :=
      Finset.univ.filter (fun h ↦ H_G.connectedComponentMk h = C)
    have hcomp_eq_two : ∀ h : η, (comp (H_G.connectedComponentMk h)).card = 2 := by
      intro h
      rw [isPretransitive_bipartiteAutLeftHom_range_iff] at hleft
      obtain ⟨φ, hφ⟩ := hleft h₁ h
      symm
      rw [← hC₁_card]
      refine Finset.card_bij (fun x _ ↦ bipartiteAutLeft φ x) ?_ ?_ ?_
      · intro x hx
        have hx' : H_G.Reachable h₁ x := (Finset.mem_filter.mp hx).2
        have hr := (hHG_reach_iff φ h₁ x).mpr hx'
        rw [hφ] at hr
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, SimpleGraph.ConnectedComponent.eq.mpr hr.symm⟩
      · intro a _ b _ hab
        exact (bipartiteAutLeft φ).injective hab
      · intro y hy
        have hy' : H_G.Reachable y h :=
          SimpleGraph.ConnectedComponent.eq.mp (Finset.mem_filter.mp hy).2
        refine ⟨(bipartiteAutLeft φ).symm y, ?_, (bipartiteAutLeft φ).apply_symm_apply y⟩
        have hr := (hHG_reach_iff φ h₁ ((bipartiteAutLeft φ).symm y)).mp
        have hleft_eq : bipartiteAutLeft φ ((bipartiteAutLeft φ).symm y) = y :=
          (bipartiteAutLeft φ).apply_symm_apply y
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hr (by rw [hφ, hleft_eq]; exact hy'.symm)⟩
    let Im : Finset H_G.ConnectedComponent := Finset.univ.image H_G.connectedComponentMk
    have hfib : (Finset.univ : Finset η).card = ∑ C ∈ Im, (comp C).card := by
      simpa [comp] using Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Im)
        (f := H_G.connectedComponentMk) (fun h _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ h))
    have hsum_two : ∑ C ∈ Im, (comp C).card = Im.card * 2 := by
      have hconst : ∀ C ∈ Im, (comp C).card = 2 := by
        intro C hC
        rcases Finset.mem_image.mp hC with ⟨h, _, rfl⟩
        exact hcomp_eq_two h
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    rw [Finset.card_univ, hηcard, hsum_two] at hfib
    have heven_n : Even n := ⟨Im.card, by omega⟩
    exact (Nat.not_even_iff_odd.mpr hodd) heven_n

end NegativePartTwo

/-- For `n > 2`, the triple `(n, n, n * (n - 2))` is not index-realizable if and only if
`n` is odd and `n ≠ 3`. -/
theorem not_indexRealizable_two_sub_mul_iff {n : ℕ} (hn : 2 < n) :
    ¬ IndexRealizable n n (n * (n - 2)) ↔ Odd n ∧ n ≠ 3 := by
  constructor
  · intro hnot
    by_contra hbad
    rw [not_and_or, Nat.not_odd_iff_even, not_ne_iff] at hbad
    rcases hbad with heven | rfl
    · exact hnot (indexRealizable_two_sub_mul_of_even hn heven)
    · exact hnot indexRealizable_three_three_three
  · rintro ⟨hodd, hne⟩
    exact not_indexRealizable_two_sub_mul_of_odd_ne_three hn hodd hne

/-- For `n > 2`, the triple `(n, n, n * (n - 2))` is index-realizable if and only if
`n` is even or `n = 3`. -/
theorem indexRealizable_two_sub_mul_iff {n : ℕ} (hn : 2 < n) :
    IndexRealizable n n (n * (n - 2)) ↔ Even n ∨ n = 3 := by
  have h := (not_indexRealizable_two_sub_mul_iff hn).symm
  rw [← not_iff_not, not_or, Nat.not_even_iff_odd]
  exact h.symm

/-- For `n > 2` and `l > 0`, the triple `(n, n * l, n * (n - 2) * l)` is not index-realizable
if and only if `n` is odd and `¬ (n - 1 ∣ 2 * l)`. -/
theorem not_indexRealizable_mul_sub_two_mul_iff {n l : ℕ} (hn : 2 < n) (hl : 0 < l) :
    ¬ IndexRealizable n (n * l) (n * (n - 2) * l) ↔ Odd n ∧ ¬ (n - 1 ∣ 2 * l) := by
  constructor
  · intro hnot
    by_contra hbad
    rw [not_and_or, Nat.not_odd_iff_even, not_not] at hbad
    rcases hbad with heven | hdvd
    · exact hnot (indexRealizable_mul_sub_two_mul_of_even hn hl heven)
    · exact hnot (indexRealizable_mul_sub_two_mul_of_dvd hn hl hdvd)
  · rintro ⟨hodd, hdvd⟩
    exact not_indexRealizable_mul_sub_two_mul_of_odd_not_dvd hn hl hodd hdvd

/-- For `n > 2` and `l > 0`, the triple `(n, n * l, n * (n - 2) * l)` is index-realizable
if and only if `n` is even or `n - 1 ∣ 2 * l`. -/
theorem indexRealizable_mul_sub_two_mul_iff {n l : ℕ} (hn : 2 < n) (hl : 0 < l) :
    IndexRealizable n (n * l) (n * (n - 2) * l) ↔ Even n ∨ n - 1 ∣ 2 * l := by
  have h := (not_indexRealizable_mul_sub_two_mul_iff hn hl).symm
  rw [← not_iff_not, not_or, Nat.not_even_iff_odd]
  exact h.symm

end Papers.arxiv_2511_22750
