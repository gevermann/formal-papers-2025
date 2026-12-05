module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Balázs Patkós, Zsolt Tuza,
   "Bipartite Turán number of trees", arXiv:2502.09052, https://arxiv.org/abs/2502.09052.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09052.Defs

import Mathlib.Tactic.Linarith

/-!
# Bipartite Containment, Side-Swap, and Deletion Helpers

Shared neighborhood-selection, tree-embedding (`spiderStarLeaf`, `spiderLongStarLeaf`,
`doubleStar`, `spiderEvenLeg`, `caterpillarThree`), greedy minimum-degree path, side-swap,
vertex-deletion, and right-monotonicity lemmas for bipartite host graphs
`completeBipartiteGraph (Fin a) (Fin b)`.

## Source correspondence

Internal infrastructure supporting Theorem 8, Theorem 9,
and Theorem 10 in `main.tex`
(`arXiv:2502.09052`).

## Formalization Notes

None.
-/

public section

open Finset Fintype SimpleGraph

namespace Papers.arxiv_2502_09052

/-- Choose `k` distinct elements from `S`. -/
lemma exists_inj_mem_finset {α : Type*} {S : Finset α} {k : ℕ} (hk : k ≤ #S) :
    ∃ f : Fin k → α, Function.Injective f ∧ ∀ i : Fin k, f i ∈ S := by
  let e : Fin #S ≃ S := (Finset.equivFin S).symm
  refine ⟨fun i ↦ (e (Fin.castLE hk i)).1, fun i j h ↦
    Fin.castLE_injective hk (e.injective (Subtype.ext h)), fun i ↦ (e (Fin.castLE hk i)).2⟩

/-- Choose `k` distinct elements from `S \ T`. -/
lemma exists_inj_mem_sdiff {α : Type*} {S T : Finset α} {k : ℕ}
    (hk : k + #T ≤ #S) :
    ∃ f : Fin k → α, Function.Injective f ∧ ∀ i : Fin k, f i ∈ S ∧ f i ∉ T := by
  classical
  have hle : k ≤ #(S \ T) := by have := Finset.le_card_sdiff T S; omega
  obtain ⟨f, hinj, hmem⟩ := exists_inj_mem_finset hle
  exact ⟨f, hinj, fun i ↦ Finset.mem_sdiff.mp (hmem i)⟩

/-- Endpoints of any edge in `G ≤ completeBipartiteGraph (Fin a) (Fin b)` lie on opposite
sides. -/
lemma side_ne_of_le_completeBipartiteGraph {a b : ℕ}
    {G : SimpleGraph (Fin a ⊕ Fin b)} (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    {u v : Fin a ⊕ Fin b} (hadj : G.Adj u v) : u.isLeft ≠ v.isLeft := by
  have hcb := h_le hadj
  rcases u with u | u <;> rcases v with v | v <;> simp at hcb ⊢

/-- Degree of the center `none` in `spiderGraph l` when all leg lengths are at least `1`. -/
lemma spiderGraph_degree_none {m : ℕ} {l : Fin m → ℕ} (hl : ∀ i, 1 ≤ l i) :
    (spiderGraph l).degree none = m := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have heq : (spiderGraph l).neighborFinset none =
      (univ : Finset (Fin m)).map
        ⟨fun i ↦ .some ⟨i, ⟨0, hl i⟩⟩,
         fun i₁ i₂ h ↦ by injection h with h'; exact (Sigma.mk.inj_iff.mp h').1⟩ := by
    ext x; rcases x with _ | ⟨i, k⟩
    · simp
    · simp only [mem_neighborFinset, spiderGraph_adj_none_some, Finset.mem_map, mem_univ, true_and]
      refine ⟨fun hk0 ↦ ⟨i, congrArg Option.some (Sigma.ext rfl (heq_of_eq (Fin.ext hk0.symm)))⟩,
        fun ⟨i', hi'⟩ ↦ ?_⟩
      injection hi' with hi''; obtain ⟨rfl, hk'⟩ := Sigma.mk.inj_iff.mp hi''
      cases eq_of_heq hk'; rfl
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma spider_unit_leg_eq {V : Type*} {n : ℕ} {f : Fin (n + 1) → ℕ}
    (hf : ∀ j (hj : j + 1 < n + 1), f ⟨j + 1, hj⟩ = 1)
    {ys : Fin n → V} (hys_inj : Function.Injective ys)
    {j₁ j₂ : ℕ} {hi₁ : j₁ + 1 < n + 1} {hi₂ : j₂ + 1 < n + 1}
    {k₁ : Fin (f ⟨j₁ + 1, hi₁⟩)} {k₂ : Fin (f ⟨j₂ + 1, hi₂⟩)}
    (h : ys ⟨j₁, by omega⟩ = ys ⟨j₂, by omega⟩) :
    (⟨⟨j₁ + 1, hi₁⟩, k₁⟩ : Σ i : Fin (n + 1), Fin (f i)) = ⟨⟨j₂ + 1, hi₂⟩, k₂⟩ := by
  have hj : j₁ = j₂ := congrArg Fin.val (hys_inj h)
  subst hj
  refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
  have h1 : k₁.1 < 1 := k₁.isLt.trans_eq (hf j₁ hi₁)
  have h2 : k₂.1 < 1 := k₂.isLt.trans_eq (hf j₁ hi₂)
  dsimp only; omega

/-- Embedding `spiderStarLeaf d` into `G ≤ completeBipartiteGraph (Fin a) (Fin b)`. -/
lemma spiderStarLeaf_isContained {a b d : ℕ}
    {G : SimpleGraph (Fin a ⊕ Fin b)} (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    {v u w : Fin a ⊕ Fin b} (hvu : G.Adj v u) (huw : G.Adj u w) (hvw : v ≠ w)
    {ys : Fin d → Fin a ⊕ Fin b} (hys_inj : Function.Injective ys)
    (hys_adj : ∀ i : Fin d, G.Adj v (ys i)) (hys_ne : ∀ i : Fin d, ys i ≠ u) :
    spiderStarLeaf d ⊑ G := by
  have hsvu := side_ne_of_le_completeBipartiteGraph h_le hvu
  have hsuw := side_ne_of_le_completeBipartiteGraph h_le huw
  have hsvw : v.isLeft = w.isLeft := by
    cases hv : v.isLeft <;> cases hu : u.isLeft <;> cases hw : w.isLeft <;> simp_all
  have hsvy : ∀ i, v.isLeft ≠ (ys i).isLeft := fun i ↦
    side_ne_of_le_completeBipartiteGraph h_le (hys_adj i)
  let V := Option (Σ i : Fin (d + 1), Fin (Fin.cases 2 (fun _ : Fin d ↦ 1) i))
  let φ : V → Fin a ⊕ Fin b
    | none => v | some ⟨⟨0, _⟩, ⟨0, _⟩⟩ => u
    | some ⟨⟨0, _⟩, ⟨_ + 1, _⟩⟩ => w | some ⟨⟨j + 1, hj⟩, _⟩ => ys ⟨j, by omega⟩
  let idx : V → ℕ
    | none => 0 | some ⟨⟨0, _⟩, ⟨0, _⟩⟩ => 1
    | some ⟨⟨0, _⟩, ⟨_ + 1, _⟩⟩ => 2 | some ⟨⟨_ + 1, _⟩, _⟩ => 3
  have h_isLeft : ∀ x, (φ x).isLeft = if idx x = 0 ∨ idx x = 2 then v.isLeft else u.isLeft := by
    intro x; rcases x with _ | ⟨⟨_ | j, hi⟩, k⟩
    · simp only [φ, idx, ↓reduceIte, true_or]
    · rcases k with ⟨_ | k, hk⟩
      · simp only [φ, idx, Nat.reduceEqDiff, or_self, ↓reduceIte]
      · have hk' : k + 1 < 2 := by simpa using hk
        have hk0 : k = 0 := by omega
        subst hk0; simp only [φ, idx, Nat.reduceEqDiff, or_true, ↓reduceIte, hsvw]
    · simp only [φ, idx, Nat.reduceEqDiff, or_self, ↓reduceIte]
      have h1 := hsvy ⟨j, by omega⟩
      revert h1 hsvu
      cases (ys ⟨j, by omega⟩).isLeft <;> cases u.isLeft <;> cases v.isLeft <;> decide
  have hhom : ∀ {x₁ x₂}, (spiderStarLeaf d).Adj x₁ x₂ → G.Adj (φ x₁) (φ x₂) := by
    intro x₁ x₂ hadj
    rcases x₁ with _ | ⟨⟨_ | j₁, hi₁⟩, k₁⟩ <;> rcases x₂ with _ | ⟨⟨_ | j₂, hi₂⟩, k₂⟩
    · simp only [SimpleGraph.irrefl] at hadj
    · simp only [spiderGraph_adj_none_some] at hadj
      rcases k₂ with ⟨_ | k₂, hk₂⟩
      · exact hvu
      · exfalso; dsimp only at hadj; omega
    · exact hys_adj _
    · simp only [spiderGraph_adj_some_none] at hadj
      rcases k₁ with ⟨_ | k₁, hk₁⟩
      · exact hvu.symm
      · exfalso; dsimp only at hadj; omega
    · simp only [spiderGraph_adj_some_some] at hadj
      rcases k₁ with ⟨_ | k₁, hk₁⟩ <;> rcases k₂ with ⟨_ | k₂, hk₂⟩
      · dsimp only at hadj; exact absurd hadj.2 (by omega)
      · have hk2' : k₂ + 1 < 2 := by simpa using hk₂
        have : k₂ = 0 := by omega
        subst this; exact huw
      · have hk1' : k₁ + 1 < 2 := by simpa using hk₁
        have : k₁ = 0 := by omega
        subst this; exact huw.symm
      · have hk1' : k₁ + 1 < 2 := by simpa using hk₁
        have hk2' : k₂ + 1 < 2 := by simpa using hk₂
        have h1 : k₁ = 0 := by omega
        have h2 : k₂ = 0 := by omega
        subst h1 h2; dsimp only at hadj; exact absurd hadj.2 (by omega)
    · simp only [spiderGraph_adj_some_some] at hadj
      have h1 := congrArg Fin.val hadj.1; dsimp only at h1; omega
    · exact (hys_adj _).symm
    · simp only [spiderGraph_adj_some_some] at hadj
      have h1 := congrArg Fin.val hadj.1; dsimp only at h1; omega
    · simp only [spiderGraph_adj_some_some] at hadj
      have hk1 : k₁.1 < 1 := by simpa using k₁.isLt
      have hk2 : k₂.1 < 1 := by simpa using k₂.isLt
      exact absurd hadj.2 (by omega)
  have hinj : Function.Injective φ := by
    intro x₁ x₂ h; by_cases hidx : idx x₁ = idx x₂
    · rcases x₁ with _ | ⟨⟨_ | j₁, hi₁⟩, k₁⟩ <;> rcases x₂ with _ | ⟨⟨_ | j₂, hi₂⟩, k₂⟩
      · rfl
      · rcases k₂ with ⟨_ | k₂, hk₂⟩ <;> simp only [idx] at hidx <;> omega
      · simp only [idx] at hidx; omega
      · rcases k₁ with ⟨_ | k₁, hk₁⟩ <;> simp only [idx] at hidx <;> omega
      · rcases k₁ with ⟨_ | k₁, hk₁⟩ <;> rcases k₂ with ⟨_ | k₂, hk₂⟩
        · rfl
        · simp only [idx] at hidx; omega
        · simp only [idx] at hidx; omega
        · have hk1' : k₁ + 1 < 2 := by simpa using hk₁
          have hk2' : k₂ + 1 < 2 := by simpa using hk₂
          have h1 : k₁ = 0 := by omega
          have h2 : k₂ = 0 := by omega
          subst h1 h2; rfl
      · rcases k₁ with ⟨_ | k₁, hk₁⟩ <;> simp only [idx] at hidx <;> omega
      · simp only [idx] at hidx; omega
      · rcases k₂ with ⟨_ | k₂, hk₂⟩ <;> simp only [idx] at hidx <;> omega
      · dsimp only [φ] at h
        exact congrArg Option.some
          (spider_unit_leg_eq (fun _ _ ↦ rfl) (k₁ := k₁) (k₂ := k₂) hys_inj h)
    · exfalso; have hL := congrArg Sum.isLeft h; rw [h_isLeft x₁, h_isLeft x₂] at hL
      rcases x₁ with _ | ⟨⟨_ | j₁, hi₁⟩, k₁⟩ <;> rcases x₂ with _ | ⟨⟨_ | j₂, hi₂⟩, k₂⟩
      · exact hidx rfl
      · rcases k₂ with ⟨_ | k₂, hk₂⟩
        · simp only [idx, ↓reduceIte, true_or] at hL; exact hsvu hL
        · have hk2' : k₂ + 1 < 2 := by simpa using hk₂
          have : k₂ = 0 := by omega
          subst this; simp only [φ] at h; exact hvw h
      · exact hsvu hL
      · rcases k₁ with ⟨_ | k₁, hk₁⟩
        · simp only [idx, ↓reduceIte, true_or] at hL; exact hsvu hL.symm
        · have hk1' : k₁ + 1 < 2 := by simpa using hk₁
          have : k₁ = 0 := by omega
          subst this; simp only [φ] at h; exact hvw h.symm
      · rcases k₁ with ⟨_ | k₁, hk₁⟩ <;> rcases k₂ with ⟨_ | k₂, hk₂⟩
        · exact hidx rfl
        · have hk2' : k₂ + 1 < 2 := by simpa using hk₂
          have : k₂ = 0 := by omega
          subst this; exact hsvu hL.symm
        · have hk1' : k₁ + 1 < 2 := by simpa using hk₁
          have : k₁ = 0 := by omega
          subst this; exact hsvu hL
        · have hk1' : k₁ + 1 < 2 := by simpa using hk₁
          have hk2' : k₂ + 1 < 2 := by simpa using hk₂
          have h1 : k₁ = 0 := by omega
          have h2 : k₂ = 0 := by omega
          subst h1 h2; exact hidx rfl
      · rcases k₁ with ⟨_ | k₁, hk₁⟩
        · exact absurd h (hys_ne _).symm
        · have hk1' : k₁ + 1 < 2 := by simpa using hk₁
          have : k₁ = 0 := by omega
          subst this; exact hsvu hL
      · exact hsvu hL.symm
      · rcases k₂ with ⟨_ | k₂, hk₂⟩
        · exact absurd h (hys_ne _)
        · have hk2' : k₂ + 1 < 2 := by simpa using hk₂
          have : k₂ = 0 := by omega
          subst this; exact hsvu hL.symm
      · exact hidx rfl
  exact ⟨⟨⟨φ, hhom⟩, hinj⟩⟩

/-- Embedding `spiderLongStarLeaf d` into `G ≤ completeBipartiteGraph (Fin a) (Fin b)`. -/
lemma spiderLongStarLeaf_isContained {a b d : ℕ}
    {G : SimpleGraph (Fin a ⊕ Fin b)} (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    {v u₁ z u' : Fin a ⊕ Fin b} (hvu1 : G.Adj v u₁) (hu1z : G.Adj u₁ z) (hzu' : G.Adj z u')
    (hvz_ne : v ≠ z) (hu1u'_ne : u₁ ≠ u')
    {ys : Fin d → Fin a ⊕ Fin b} (hys_inj : Function.Injective ys)
    (hys_adj : ∀ i : Fin d, G.Adj v (ys i))
    (hys_ne1 : ∀ i : Fin d, ys i ≠ u₁) (hys_ne2 : ∀ i : Fin d, ys i ≠ u') :
    spiderLongStarLeaf d ⊑ G := by
  have hsvu1 := side_ne_of_le_completeBipartiteGraph h_le hvu1
  have hsu1z := side_ne_of_le_completeBipartiteGraph h_le hu1z
  have hszu' := side_ne_of_le_completeBipartiteGraph h_le hzu'
  have hsvz : v.isLeft = z.isLeft := by
    cases hv : v.isLeft <;> cases hu : u₁.isLeft <;> cases hz : z.isLeft <;> simp_all
  have hsu1u' : u₁.isLeft = u'.isLeft := by
    cases hu : u₁.isLeft <;> cases hz : z.isLeft <;> cases hu' : u'.isLeft <;> simp_all
  have hvy : ∀ i, v.isLeft ≠ (ys i).isLeft := fun i ↦
    side_ne_of_le_completeBipartiteGraph h_le (hys_adj i)
  let V := Option (Σ i : Fin (d + 1), Fin (Fin.cases 3 (fun _ : Fin d ↦ 1) i))
  let φ : V → Fin a ⊕ Fin b
    | none => v | some ⟨⟨0, _⟩, ⟨0, _⟩⟩ => u₁ | some ⟨⟨0, _⟩, ⟨1, _⟩⟩ => z
    | some ⟨⟨0, _⟩, ⟨_ + 2, _⟩⟩ => u' | some ⟨⟨j + 1, hj⟩, _⟩ => ys ⟨j, by omega⟩
  let idx : V → ℕ
    | none => 0 | some ⟨⟨0, _⟩, ⟨0, _⟩⟩ => 1 | some ⟨⟨0, _⟩, ⟨1, _⟩⟩ => 2
    | some ⟨⟨0, _⟩, ⟨_ + 2, _⟩⟩ => 3 | some ⟨⟨_ + 1, _⟩, _⟩ => 4
  have h_isLeft : ∀ x, (φ x).isLeft = if idx x = 0 ∨ idx x = 2 then v.isLeft else u₁.isLeft := by
    intro x; rcases x with _ | ⟨⟨_ | j, hi⟩, k⟩
    · simp only [φ, idx, ↓reduceIte, true_or]
    · rcases k with ⟨_ | _ | _ | m, hk⟩
      · simp only [φ, idx, Nat.reduceEqDiff, or_self, ↓reduceIte]
      · simp only [φ, idx, Nat.reduceEqDiff, or_true, ↓reduceIte, hsvz]
      · simp only [φ, idx, Nat.reduceEqDiff, or_self, ↓reduceIte, hsu1u']
      · change m + 3 < 3 at hk; omega
    · simp only [φ, idx, Nat.reduceEqDiff, or_self, ↓reduceIte]
      have h1 := hvy ⟨j, by omega⟩
      revert h1 hsvu1
      cases (ys ⟨j, by omega⟩).isLeft <;> cases u₁.isLeft <;> cases v.isLeft <;> decide
  have hhom : ∀ {x₁ x₂}, (spiderLongStarLeaf d).Adj x₁ x₂ → G.Adj (φ x₁) (φ x₂) := by
    intro x₁ x₂ hadj
    rcases x₁ with _ | ⟨⟨_ | j₁, hi₁⟩, k₁⟩ <;> rcases x₂ with _ | ⟨⟨_ | j₂, hi₂⟩, k₂⟩
    · simp only [SimpleGraph.irrefl] at hadj
    · simp only [spiderGraph_adj_none_some] at hadj
      rcases k₂ with ⟨_ | _ | _ | m₂, hk₂⟩
      · exact hvu1
      · exfalso; dsimp only at hadj; omega
      · exfalso; dsimp only at hadj; omega
      · change m₂ + 3 < 3 at hk₂; omega
    · exact hys_adj _
    · simp only [spiderGraph_adj_some_none] at hadj
      rcases k₁ with ⟨_ | _ | _ | m₁, hk₁⟩
      · exact hvu1.symm
      · exfalso; dsimp only at hadj; omega
      · exfalso; dsimp only at hadj; omega
      · change m₁ + 3 < 3 at hk₁; omega
    · simp only [spiderGraph_adj_some_some] at hadj
      rcases k₁ with ⟨_ | _ | _ | m₁, hk₁'⟩ <;> rcases k₂ with ⟨_ | _ | _ | m₂, hk₂'⟩
      · dsimp only at hadj; omega
      · exact hu1z
      · dsimp only at hadj; omega
      · change m₂ + 3 < 3 at hk₂'; omega
      · exact hu1z.symm
      · dsimp only at hadj; omega
      · exact hzu'
      · change m₂ + 3 < 3 at hk₂'; omega
      · dsimp only at hadj; omega
      · exact hzu'.symm
      · dsimp only at hadj; omega
      · change m₂ + 3 < 3 at hk₂'; omega
      · change m₁ + 3 < 3 at hk₁'; omega
      · change m₁ + 3 < 3 at hk₁'; omega
      · change m₁ + 3 < 3 at hk₁'; omega
      · change m₁ + 3 < 3 at hk₁'; omega
    · simp only [spiderGraph_adj_some_some] at hadj
      have h1 := congrArg Fin.val hadj.1; dsimp only at h1; omega
    · exact (hys_adj _).symm
    · simp only [spiderGraph_adj_some_some] at hadj
      have h1 := congrArg Fin.val hadj.1; dsimp only at h1; omega
    · simp only [spiderGraph_adj_some_some] at hadj
      have hk1 : k₁.1 < 1 := by simpa using k₁.isLt
      have hk2 : k₂.1 < 1 := by simpa using k₂.isLt
      exact absurd hadj.2 (by omega)
  have hinj : Function.Injective φ := by
    intro x₁ x₂ h; by_cases hidx : idx x₁ = idx x₂
    · rcases x₁ with _ | ⟨⟨_ | j₁, hi₁⟩, k₁⟩ <;> rcases x₂ with _ | ⟨⟨_ | j₂, hi₂⟩, k₂⟩
      · rfl
      · fin_cases k₂ <;> simp only [idx] at hidx <;> omega
      · simp only [idx] at hidx; omega
      · fin_cases k₁ <;> simp only [idx] at hidx <;> omega
      · fin_cases k₁ <;> fin_cases k₂ <;> simp only [idx] at hidx <;> try omega
        · rfl
        · rfl
        · rfl
      · fin_cases k₁ <;> simp only [idx] at hidx <;> omega
      · simp only [idx] at hidx; omega
      · fin_cases k₂ <;> simp only [idx] at hidx <;> omega
      · dsimp only [φ] at h
        exact congrArg Option.some
          (spider_unit_leg_eq (fun _ _ ↦ rfl) (k₁ := k₁) (k₂ := k₂) hys_inj h)
    · exfalso; have hL := congrArg Sum.isLeft h; rw [h_isLeft x₁, h_isLeft x₂] at hL
      rcases x₁ with _ | ⟨⟨_ | j₁, hi₁⟩, k₁⟩ <;> rcases x₂ with _ | ⟨⟨_ | j₂, hi₂⟩, k₂⟩
      · exact hidx rfl
      · fin_cases k₂
        · simp only [idx, ↓reduceIte, true_or] at hL; exact hsvu1 hL
        · simp only [φ] at h; exact hvz_ne h
        · simp only [idx, ↓reduceIte, true_or] at hL; exact hsvu1 hL
      · exact hsvu1 hL
      · fin_cases k₁
        · simp only [idx, ↓reduceIte, true_or] at hL; exact hsvu1 hL.symm
        · simp only [φ] at h; exact hvz_ne h.symm
        · simp only [idx, ↓reduceIte, true_or] at hL; exact hsvu1 hL.symm
      · fin_cases k₁ <;> fin_cases k₂
        · exact absurd rfl hidx
        · simp only [idx, Nat.reduceEqDiff, false_or, ↓reduceIte] at hL; exact hsvu1 hL.symm
        · simp only [φ] at h; exact hu1u'_ne h
        · simp only [idx, Nat.reduceEqDiff, false_or, ↓reduceIte] at hL; exact hsvu1 hL
        · exact absurd rfl hidx
        · simp only [idx, Nat.reduceEqDiff, false_or, ↓reduceIte] at hL; exact hsvu1 hL
        · simp only [φ] at h; exact hu1u'_ne h.symm
        · simp only [idx, Nat.reduceEqDiff, false_or, ↓reduceIte] at hL; exact hsvu1 hL.symm
        · exact absurd rfl hidx
      · fin_cases k₁
        · exact hys_ne1 _ h.symm
        · exact hsvu1 hL
        · exact hys_ne2 _ h.symm
      · exact hsvu1 hL.symm
      · fin_cases k₂
        · exact hys_ne1 _ h
        · exact hsvu1 hL.symm
        · exact hys_ne2 _ h
      · exact hidx rfl
  exact ⟨⟨⟨φ, hhom⟩, hinj⟩⟩

/-- Embedding `doubleStar p q` into `G ≤ completeBipartiteGraph (Fin a) (Fin b)`. -/
lemma doubleStar_isContained {a b p q : ℕ}
    {G : SimpleGraph (Fin a ⊕ Fin b)} (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    {u v : Fin a ⊕ Fin b} (huv : G.Adj u v)
    {xs : Fin p → Fin a ⊕ Fin b} (hxs_inj : Function.Injective xs)
    (hxs_adj : ∀ i : Fin p, G.Adj u (xs i)) (hxs_ne : ∀ i : Fin p, xs i ≠ v)
    {ys : Fin q → Fin a ⊕ Fin b} (hys_inj : Function.Injective ys)
    (hys_adj : ∀ j : Fin q, G.Adj v (ys j)) (hys_ne : ∀ j : Fin q, ys j ≠ u) :
    doubleStar p q ⊑ G := by
  have hsuv := side_ne_of_le_completeBipartiteGraph h_le huv
  have hsux : ∀ i, u.isLeft ≠ (xs i).isLeft := fun i ↦
    side_ne_of_le_completeBipartiteGraph h_le (hxs_adj i)
  have hsvy : ∀ j, v.isLeft ≠ (ys j).isLeft := fun j ↦
    side_ne_of_le_completeBipartiteGraph h_le (hys_adj j)
  let φ : Option (Fin p) ⊕ Option (Fin q) → Fin a ⊕ Fin b
    | .inl none => u | .inl (some i) => xs i | .inr none => v | .inr (some j) => ys j
  have hhom : ∀ {x₁ x₂}, (doubleStar p q).Adj x₁ x₂ → G.Adj (φ x₁) (φ x₂) := by
    intro x₁ x₂ hadj
    rcases x₁ with (_ | i₁) | (_ | j₁) <;> rcases x₂ with (_ | i₂) | (_ | j₂)
    · simp at hadj
    · exact hxs_adj i₂
    · exact huv
    · simp at hadj
    · exact (hxs_adj i₁).symm
    · simp at hadj
    · simp at hadj
    · simp at hadj
    · exact huv.symm
    · simp at hadj
    · simp at hadj
    · exact hys_adj j₂
    · simp at hadj
    · simp at hadj
    · exact (hys_adj j₁).symm
    · simp at hadj
  have hinj : Function.Injective φ := by
    intro x₁ x₂ h; have hL := congrArg Sum.isLeft h
    rcases x₁ with (_ | i₁) | (_ | j₁) <;> rcases x₂ with (_ | i₂) | (_ | j₂) <;>
      dsimp only [φ] at h hL
    · rfl
    · exact absurd hL (hsux i₂)
    · exact absurd hL hsuv
    · exact absurd h (hys_ne j₂).symm
    · exact absurd hL.symm (hsux i₁)
    · exact congrArg (Sum.inl ∘ some) (hxs_inj h)
    · exact absurd h (hxs_ne i₁)
    · exact absurd hL (fun _ ↦ by
        have h1 := hsux i₁; have h2 := hsvy j₂
        cases huL : u.isLeft <;> cases hvL : v.isLeft <;>
          cases hxL : (xs i₁).isLeft <;> cases hyL : (ys j₂).isLeft <;> simp_all)
    · exact absurd hL.symm hsuv
    · exact absurd h (hxs_ne i₂).symm
    · rfl
    · exact absurd hL (hsvy j₂)
    · exact absurd h (hys_ne j₁)
    · exact absurd hL.symm (fun _ ↦ by
        have h1 := hsux i₂; have h2 := hsvy j₁
        cases huL : u.isLeft <;> cases hvL : v.isLeft <;>
          cases hxL : (xs i₂).isLeft <;> cases hyL : (ys j₁).isLeft <;> simp_all)
    · exact absurd hL.symm (hsvy j₁)
    · exact congrArg (Sum.inr ∘ some) (hys_inj h)
  exact ⟨⟨⟨φ, hhom⟩, hinj⟩⟩

/-- Embedding `spiderEvenLeg l` into `G ≤ completeBipartiteGraph (Fin a) (Fin b)`. -/
lemma spiderEvenLeg_isContained {a b l : ℕ}
    {G : SimpleGraph (Fin a ⊕ Fin b)} (_h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    {x : Fin (2 * l + 1) → Fin a ⊕ Fin b} (hx_inj : Function.Injective x)
    (hx_adj : ∀ (k : ℕ) (hk : k < 2 * l), G.Adj (x ⟨k, by omega⟩) (x ⟨k + 1, by omega⟩))
    {ys : Fin (l + 1) → Fin a ⊕ Fin b} (hys_inj : Function.Injective ys)
    (hys_adj : ∀ i : Fin (l + 1), G.Adj (x 0) (ys i))
    (hys_not_x : ∀ (i : Fin (l + 1)) (k : Fin (2 * l + 1)), ys i ≠ x k) :
    spiderEvenLeg l ⊑ G := by
  let V := Option (Σ i : Fin (l + 2), Fin (Fin.cases (2 * l) (fun _ : Fin (l + 1) ↦ 1) i))
  let φ : V → Fin a ⊕ Fin b
    | none => x 0
    | some ⟨⟨0, _⟩, k⟩ => x ⟨k.1 + 1, by
        have hk : k.1 < 2 * l := by simpa using k.isLt
        omega⟩
    | some ⟨⟨j + 1, hj⟩, _⟩ => ys ⟨j, by omega⟩
  have hhom : ∀ {z₁ z₂}, (spiderEvenLeg l).Adj z₁ z₂ → G.Adj (φ z₁) (φ z₂) := by
    intro z₁ z₂ hadj
    rcases z₁ with _ | ⟨⟨_ | j₁, hi₁⟩, k₁⟩ <;> rcases z₂ with _ | ⟨⟨_ | j₂, hi₂⟩, k₂⟩
    · simp at hadj
    · simp only [spiderGraph_adj_none_some] at hadj
      have hk0 : k₂.1 = 0 := hadj
      have hk2 : k₂.1 < 2 * l := by simpa using k₂.isLt
      change G.Adj (x 0) (x ⟨k₂.1 + 1, _⟩)
      have heq : (⟨k₂.1 + 1, by omega⟩ : Fin (2 * l + 1)) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [heq] using hx_adj 0 (by omega)
    · exact hys_adj _
    · simp only [spiderGraph_adj_some_none] at hadj
      have hk0 : k₁.1 = 0 := hadj
      have hk1 : k₁.1 < 2 * l := by simpa using k₁.isLt
      change G.Adj (x ⟨k₁.1 + 1, _⟩) (x 0)
      have heq : (⟨k₁.1 + 1, by omega⟩ : Fin (2 * l + 1)) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [heq] using (hx_adj 0 (by omega)).symm
    · simp only [spiderGraph_adj_some_some] at hadj
      obtain ⟨hieq, hadj_k⟩ := hadj; cases hieq
      have hk1 : k₁.1 < 2 * l := by simpa using k₁.isLt
      have hk2 : k₂.1 < 2 * l := by simpa using k₂.isLt
      change G.Adj (x ⟨k₁.1 + 1, _⟩) (x ⟨k₂.1 + 1, _⟩)
      rcases hadj_k with hval | hval
      · have heq : (⟨k₁.1 + 1 + 1, by omega⟩ : Fin (2 * l + 1)) = ⟨k₂.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simpa [heq] using hx_adj (k₁.1 + 1) (by omega)
      · have heq : (⟨k₂.1 + 1 + 1, by omega⟩ : Fin (2 * l + 1)) = ⟨k₁.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simpa [heq] using (hx_adj (k₂.1 + 1) (by omega)).symm
    · simp only [spiderGraph_adj_some_some] at hadj
      have hval := congrArg Fin.val hadj.1; dsimp at hval; omega
    · exact (hys_adj _).symm
    · simp only [spiderGraph_adj_some_some] at hadj
      have hval := congrArg Fin.val hadj.1; dsimp at hval; omega
    · simp only [spiderGraph_adj_some_some] at hadj
      obtain ⟨hieq, hadj_k⟩ := hadj
      have hj : j₁ = j₂ := by have := congrArg Fin.val hieq; dsimp at this; omega
      subst hj
      have hk1 : k₁.1 < 1 := by simpa using k₁.isLt
      have hk2 : k₂.1 < 1 := by simpa using k₂.isLt
      rcases hadj_k with hv | hv <;> omega
  have hinj : Function.Injective φ := by
    intro z₁ z₂ h
    rcases z₁ with _ | ⟨⟨_ | j₁, hi₁⟩, k₁⟩ <;> rcases z₂ with _ | ⟨⟨_ | j₂, hi₂⟩, k₂⟩
    · rfl
    · dsimp only [φ] at h
      have h0 : (0 : ℕ) = k₂.1 + 1 := Fin.ext_iff.mp (hx_inj h)
      omega
    · exact absurd h (hys_not_x _ _).symm
    · dsimp only [φ] at h
      have h0 : k₁.1 + 1 = 0 := Fin.ext_iff.mp (hx_inj h)
      omega
    · dsimp only [φ] at h
      have hk_eq : k₁.1 + 1 = k₂.1 + 1 := Fin.ext_iff.mp (hx_inj h)
      have hk : k₁ = k₂ := Fin.ext (by omega)
      subst hk; rfl
    · exact absurd h (hys_not_x _ _).symm
    · exact absurd h (hys_not_x _ _)
    · exact absurd h (hys_not_x _ _)
    · dsimp only [φ] at h
      exact congrArg Option.some
        (spider_unit_leg_eq (fun _ _ ↦ rfl) (k₁ := k₁) (k₂ := k₂) hys_inj h)
  exact ⟨⟨⟨φ, hhom⟩, hinj⟩⟩

/-- Embedding `caterpillarThree r s t` into `G ≤ completeBipartiteGraph (Fin a) (Fin b)`. -/
lemma caterpillarThree_isContained {a b r s t : ℕ}
    {G : SimpleGraph (Fin a ⊕ Fin b)} (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    {u v w : Fin a ⊕ Fin b} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : u ≠ w)
    {xs : Fin r → Fin a ⊕ Fin b} (hxs_inj : Function.Injective xs)
    (hxs_adj : ∀ i : Fin r, G.Adj u (xs i)) (hxs_ne : ∀ i : Fin r, xs i ≠ v)
    {ys : Fin s → Fin a ⊕ Fin b} (hys_inj : Function.Injective ys)
    (hys_adj : ∀ j : Fin s, G.Adj v (ys j))
    (hys_ne_u : ∀ j : Fin s, ys j ≠ u) (hys_ne_w : ∀ j : Fin s, ys j ≠ w)
    {zs : Fin t → Fin a ⊕ Fin b} (hzs_inj : Function.Injective zs)
    (hzs_adj : ∀ k : Fin t, G.Adj w (zs k)) (hzs_ne : ∀ k : Fin t, zs k ≠ v)
    (hxz_disj : ∀ (i : Fin r) (k : Fin t), xs i ≠ zs k) :
    caterpillarThree r s t ⊑ G := by
  have h_eq_of_ne_ne : ∀ {x y z : Bool}, x ≠ y → x ≠ z → y = z := by decide
  have hsuv := side_ne_of_le_completeBipartiteGraph h_le huv
  have hsvw := side_ne_of_le_completeBipartiteGraph h_le hvw
  have hsuw : u.isLeft = w.isLeft := h_eq_of_ne_ne hsuv.symm hsvw
  have hsux : ∀ i, (xs i).isLeft = v.isLeft := fun i ↦
    h_eq_of_ne_ne (side_ne_of_le_completeBipartiteGraph h_le (hxs_adj i)) hsuv
  have hsvy : ∀ j, (ys j).isLeft = u.isLeft := fun j ↦
    h_eq_of_ne_ne (side_ne_of_le_completeBipartiteGraph h_le (hys_adj j)) hsuv.symm
  have hswz : ∀ k, (zs k).isLeft = v.isLeft := fun k ↦
    h_eq_of_ne_ne (side_ne_of_le_completeBipartiteGraph h_le (hzs_adj k)) hsvw.symm
  let V := Fin 3 ⊕ (Σ i : Fin 3, Fin (![r, s, t] i))
  let φ : V → Fin a ⊕ Fin b
    | .inl ⟨0, _⟩ => u | .inl ⟨1, _⟩ => v | .inl ⟨_ + 2, _⟩ => w
    | .inr ⟨⟨0, _⟩, l⟩ => xs l | .inr ⟨⟨1, _⟩, l⟩ => ys l
    | .inr ⟨⟨2, _⟩, l⟩ => zs l | .inr ⟨⟨_ + 3, hi⟩, _⟩ => absurd hi (by omega)
  let idx : V → ℕ
    | .inl ⟨0, _⟩ => 0 | .inl ⟨1, _⟩ => 1 | .inl ⟨_ + 2, _⟩ => 2
    | .inr ⟨⟨0, _⟩, _⟩ => 3 | .inr ⟨⟨1, _⟩, _⟩ => 4 | .inr ⟨⟨_ + 2, _⟩, _⟩ => 5
  have h_isLeft : ∀ q, (φ q).isLeft =
      if idx q = 0 ∨ idx q = 2 ∨ idx q = 4 then u.isLeft else v.isLeft := by
    intro q
    rcases q with i | ⟨i, l⟩ <;> fin_cases i <;>
      simp only [φ, idx, Nat.reduceEqDiff, true_or, false_or, or_true, ↓reduceIte]
    · exact hsuw.symm
    · exact hsux l
    · exact hsvy l
    · exact hswz l
  have hhom : ∀ {q₁ q₂}, (caterpillarThree r s t).Adj q₁ q₂ → G.Adj (φ q₁) (φ q₂) := by
    intro q₁ q₂ hadj
    change (caterpillarGraph ![r, s, t]).Adj q₁ q₂ at hadj
    rcases q₁ with i₁ | ⟨i₁, l₁⟩ <;> rcases q₂ with i₂ | ⟨i₂, l₂⟩ <;> fin_cases i₁ <;> fin_cases i₂
    all_goals simp only [caterpillarGraph_adj_inl_inl,
      caterpillarGraph_adj_inl_inr, caterpillarGraph_adj_inr_inl,
      caterpillarGraph_adj_inr_inr, pathGraph_adj, Fin.ext_iff] at hadj
    all_goals dsimp only [φ]
    all_goals first | exact huv | exact huv.symm | exact hvw | exact hvw.symm |
              exact hxs_adj _ | exact (hxs_adj _).symm |
              exact hys_adj _ | exact (hys_adj _).symm |
              exact hzs_adj _ | exact (hzs_adj _).symm |
              exact absurd hadj (by decide)
  have hinj : Function.Injective φ := by
    intro q₁ q₂ h; by_cases hidx : idx q₁ = idx q₂
    · rcases q₁ with i₁ | ⟨i₁, l₁⟩ <;> rcases q₂ with i₂ | ⟨i₂, l₂⟩ <;>
        fin_cases i₁ <;> fin_cases i₂ <;> simp only [idx] at hidx <;> try omega
      · rfl
      · rfl
      · rfl
      · dsimp only [φ] at h; exact congrArg (fun l ↦ (Sum.inr ⟨0, l⟩ : V)) (hxs_inj h)
      · dsimp only [φ] at h; exact congrArg (fun l ↦ (Sum.inr ⟨1, l⟩ : V)) (hys_inj h)
      · dsimp only [φ] at h; exact congrArg (fun l ↦ (Sum.inr ⟨2, l⟩ : V)) (hzs_inj h)
    · exfalso; have h_eqL := congrArg Sum.isLeft h; rw [h_isLeft q₁, h_isLeft q₂] at h_eqL
      rcases q₁ with i₁ | ⟨i₁, l₁⟩ <;> rcases q₂ with i₂ | ⟨i₂, l₂⟩ <;>
        fin_cases i₁ <;> fin_cases i₂ <;>
        simp only [idx, Nat.reduceEqDiff, true_or, false_or, or_true, ↓reduceIte]
          at hidx h_eqL <;> dsimp only [φ] at h
      all_goals first | exact hsuv h_eqL | exact hsuv h_eqL.symm
                      | exact huw h | exact huw h.symm
                      | exact hys_ne_u _ h.symm | exact hys_ne_u _ h
                      | exact hys_ne_w _ h.symm | exact hys_ne_w _ h
                      | exact hxs_ne _ h.symm | exact hxs_ne _ h
                      | exact hzs_ne _ h.symm | exact hzs_ne _ h
                      | exact absurd h (hxz_disj _ _) | exact absurd h.symm (hxz_disj _ _)
                      | exact absurd h_eqL (fun heq ↦ by
                          cases hu : u.isLeft <;> cases hv : v.isLeft <;>
                            simp_all only [Bool.false_eq_true, ne_eq,
                              not_false_eq_true, not_true_eq_false])
  exact ⟨⟨⟨φ, hhom⟩, hinj⟩⟩

/-- Greedy path of `2 * l + 1` vertices starting at `v₀` in a bipartite graph of minimum degree
at least `l + 1`. -/
lemma exists_path_of_minDegree {a b l : ℕ}
    {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    (h_min : ∀ v : Fin a ⊕ Fin b, l + 1 ≤ G.degree v) (v₀ : Fin a ⊕ Fin b) :
    ∃ x : Fin (2 * l + 1) → Fin a ⊕ Fin b,
      Function.Injective x ∧ x 0 = v₀ ∧
      ∀ (k : ℕ) (hk : k < 2 * l), G.Adj (x ⟨k, by omega⟩) (x ⟨k + 1, by omega⟩) := by
  classical
  have h_step : ∀ (m : ℕ) (hm : m ≤ 2 * l),
      ∃ x : Fin (m + 1) → Fin a ⊕ Fin b,
        Function.Injective x ∧ x 0 = v₀ ∧
        ∀ (k : ℕ) (hk : k < m), G.Adj (x ⟨k, by omega⟩) (x ⟨k + 1, by omega⟩) := by
    intro m; induction m with
    | zero => intro _; exact ⟨fun _ ↦ v₀, fun i j _ ↦ Fin.ext (by omega), rfl, fun _ hk ↦ by omega⟩
    | succ m ih =>
      intro hm; obtain ⟨x, hx_inj, hx0, hx_adj⟩ := ih (by omega)
      have h_par : ∀ r : Fin (m + 1), (x r).isLeft =
          if r.1 % 2 = 0 then v₀.isLeft else !v₀.isLeft := by
        rintro ⟨r, hr⟩; induction r with
        | zero => simp [hx0]
        | succ r ihr =>
          have hne := side_ne_of_le_completeBipartiteGraph h_le (hx_adj r (by omega))
          have hprev := ihr (by omega); dsimp only at hprev ⊢
          rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
          · simp only [h0, show (r + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte] at hprev ⊢
            cases hv : v₀.isLeft <;> cases h1'' : (x ⟨r, by omega⟩).isLeft <;>
              cases h2'' : (x ⟨r + 1, hr⟩).isLeft <;> simp_all
          · simp only [h1, show (r + 1) % 2 = 0 by omega, one_ne_zero, ↓reduceIte] at hprev ⊢
            cases hv : v₀.isLeft <;> cases h1'' : (x ⟨r, by omega⟩).isLeft <;>
              cases h2'' : (x ⟨r + 1, hr⟩).isLeft <;> simp_all
      let xm := x ⟨m, by omega⟩
      let opp : Finset (Fin (m + 1)) := univ.filter fun r ↦ (x r).isLeft ≠ xm.isLeft
      have hopp_le : #opp ≤ l := by
        let half : Fin (m + 1) → ℕ := fun r ↦ r.1 / 2
        have hinj_opp : Set.InjOn half opp := by
          intro r₁ hr₁ r₂ hr₂ heq
          simp only [Finset.mem_coe, opp, mem_filter, mem_univ, true_and] at hr₁ hr₂
          rw [h_par r₁, h_par ⟨m, by omega⟩] at hr₁; rw [h_par r₂, h_par ⟨m, by omega⟩] at hr₂
          have hmod : r₁.1 % 2 = r₂.1 % 2 := by
            rcases Nat.mod_two_eq_zero_or_one r₁.1 with h1 | h1 <;>
              rcases Nat.mod_two_eq_zero_or_one r₂.1 with h2 | h2 <;>
              rcases Nat.mod_two_eq_zero_or_one m with hm' | hm' <;> simp [h1, h2, hm'] at hr₁ hr₂ ⊢
          have h1 := Nat.div_add_mod r₁.1 2; have h2 := Nat.div_add_mod r₂.1 2
          dsimp only [half] at heq; ext; omega
        have hsub_img : opp.image half ⊆ Finset.range l := by
          intro q hq; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
          simp only [opp, mem_filter, mem_univ, true_and] at hr
          rw [h_par r, h_par ⟨m, by omega⟩] at hr
          have hr_lt := r.isLt; dsimp only [half]
          rcases Nat.mod_two_eq_zero_or_one r.1 with h1 | h1 <;>
            rcases Nat.mod_two_eq_zero_or_one m with hm' | hm' <;>
            simp [h1, hm'] at hr <;> exact Finset.mem_range.mpr (by omega)
        exact (Finset.card_image_of_injOn hinj_opp).symm.trans_le
          ((Finset.card_le_card hsub_img).trans_eq (Finset.card_range l))
      have h_inter_le : #((G.neighborFinset xm) ∩ (univ.image x)) ≤ l := by
        have hsub : (G.neighborFinset xm) ∩ (univ.image x) ⊆ opp.image x := by
          intro y hy; obtain ⟨hyN, hyX⟩ := Finset.mem_inter.mp hy
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hyX; rw [mem_neighborFinset] at hyN
          exact Finset.mem_image.mpr ⟨r, mem_filter.mpr
            ⟨mem_univ _, (side_ne_of_le_completeBipartiteGraph h_le hyN).symm⟩, rfl⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hopp_le)
      have h_sdiff_pos : 0 < #(G.neighborFinset xm \ univ.image x) := by
        have h2 := Finset.card_sdiff_add_card_inter (G.neighborFinset xm) (univ.image x)
        rw [card_neighborFinset_eq_degree] at h2; have h3 := h_min xm; omega
      obtain ⟨y_next, hy_mem⟩ := Finset.card_pos.mp h_sdiff_pos
      obtain ⟨hy_adj, hy_not⟩ := Finset.mem_sdiff.mp hy_mem
      rw [mem_neighborFinset] at hy_adj
      let x' : Fin (m + 2) → Fin a ⊕ Fin b := fun r ↦
        if hr : r.1 < m + 1 then x ⟨r.1, hr⟩ else y_next
      refine ⟨x', ?_, by simp [x', hx0], ?_⟩
      · intro r₁ r₂ h; dsimp only [x'] at h
        split_ifs at h with h1 h2 h2
        · exact Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) (hx_inj h))
        · exact absurd (Finset.mem_image.mpr ⟨⟨r₁.1, h1⟩, mem_univ _, h⟩) hy_not
        · exact absurd (Finset.mem_image.mpr ⟨⟨r₂.1, h2⟩, mem_univ _, h.symm⟩) hy_not
        · have := r₁.isLt; have := r₂.isLt; ext; omega
      · intro k hk; dsimp only [x']
        by_cases hkm : k < m
        · simp only [show k < m + 1 by omega, show k + 1 < m + 1 by omega, ↓reduceDIte]
          exact hx_adj k hkm
        · have hkeq : k = m := by omega
          subst hkeq; simp only [show k < k + 1 by omega, lt_irrefl, ↓reduceDIte]; exact hy_adj
  exact h_step (2 * l) le_rfl

/-- Swap the two parts of a spanning subgraph of `completeBipartiteGraph (Fin a) (Fin b)`. -/
def swapSides {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) : SimpleGraph (Fin b ⊕ Fin a) :=
  G.comap (Equiv.sumComm (Fin b) (Fin a))

lemma swapSides_adj_inl_inr {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (j : Fin b) (i : Fin a) :
    (swapSides G).Adj (.inl j) (.inr i) ↔ G.Adj (.inr j) (.inl i) :=
  Iff.rfl

lemma swapSides_adj_inr_inl {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (i : Fin a) (j : Fin b) :
    (swapSides G).Adj (.inr i) (.inl j) ↔ G.Adj (.inl i) (.inr j) :=
  Iff.rfl

/-- `swapSides G` is a spanning subgraph of `completeBipartiteGraph (Fin b) (Fin a)`. -/
lemma swapSides_le {a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b)) :
    swapSides G ≤ completeBipartiteGraph (Fin b) (Fin a) := by
  intro u v hadj; have hcb := h_le hadj
  rcases u with j | i <;> rcases v with j' | i' <;> simp at hcb ⊢

/-- `swapSides G` preserves `F`-freeness. -/
lemma swapSides_free_iff {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    {W : Type*} (F : SimpleGraph W) :
    F.Free (swapSides G) ↔ F.Free G :=
  free_congr (.refl (G := F)) (SimpleGraph.Iso.comap (Equiv.sumComm (Fin b) (Fin a)) G)

/-- `swapSides G` preserves connectedness. -/
lemma swapSides_connected_iff {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) :
    (swapSides G).Connected ↔ G.Connected :=
  (SimpleGraph.Iso.comap (Equiv.sumComm (Fin b) (Fin a)) G).connected_iff

/-- `swapSides G` has the same number of edges as `G`. -/
lemma card_edgeFinset_swapSides {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    [DecidableRel G.Adj] [DecidableRel (swapSides G).Adj] :
    #(swapSides G).edgeFinset = #G.edgeFinset := by
  classical
  let sc := Equiv.sumComm (Fin b) (Fin a)
  refine Finset.card_bij (fun x _ ↦ Sym2.map sc x) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ Sym2.map.injective sc.injective h)
    (fun y hy ↦ ⟨Sym2.map sc.symm y, ?_, by simp [Sym2.map_map]⟩)
  · induction x using Sym2.ind with | _ u v => rw [mem_edgeFinset] at hx ⊢; exact hx
  · induction y using Sym2.ind with
    | _ u v => rw [mem_edgeFinset] at hy ⊢; simpa [swapSides, sc] using hy

/-- Left degree in `swapSides G` equals right degree in `G`. -/
lemma degree_swapSides_inl {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    [DecidableRel G.Adj] [DecidableRel (swapSides G).Adj] (j : Fin b) :
    (swapSides G).degree (.inl j) = G.degree (.inr j) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let sc := Equiv.sumComm (Fin b) (Fin a)
  refine Finset.card_bij (fun x _ ↦ sc x)
    (fun _ hx ↦ by rw [mem_neighborFinset] at hx ⊢; exact hx)
    (fun _ _ _ _ h ↦ sc.injective h) (fun y hy ↦ ⟨sc.symm y, ?_, sc.apply_symm_apply y⟩)
  rw [mem_neighborFinset] at hy ⊢; change G.Adj (.inr j) (sc (sc.symm y))
  rw [sc.apply_symm_apply]; exact hy

/-- Right degree in `swapSides G` equals left degree in `G`. -/
lemma degree_swapSides_inr {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    [DecidableRel G.Adj] [DecidableRel (swapSides G).Adj] (i : Fin a) :
    (swapSides G).degree (.inr i) = G.degree (.inl i) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let sc := Equiv.sumComm (Fin b) (Fin a)
  refine Finset.card_bij (fun x _ ↦ sc x)
    (fun _ hx ↦ by rw [mem_neighborFinset] at hx ⊢; exact hx)
    (fun _ _ _ _ h ↦ sc.injective h) (fun y hy ↦ ⟨sc.symm y, ?_, sc.apply_symm_apply y⟩)
  rw [mem_neighborFinset] at hy ⊢; change G.Adj (.inl i) (sc (sc.symm y))
  rw [sc.apply_symm_apply]; exact hy

/-- Deleting a left vertex of degree at most `c` gives a subgraph on `Fin (a - 1) ⊕ Fin b`
losing at most `c` edges. -/
lemma delete_inl_bound {a b c : ℕ}
    {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b)) (i₀ : Fin a)
    (hdeg : G.degree (.inl i₀) ≤ c) :
    ∃ G' : SimpleGraph (Fin (a - 1) ⊕ Fin b), ∃ _ : DecidableRel G'.Adj,
      G' ≤ completeBipartiteGraph (Fin (a - 1)) (Fin b) ∧
      G' ⊑ G ∧ #G.edgeFinset ≤ c + #G'.edgeFinset := by
  have ha : 1 ≤ a := Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  let emb : Fin a' ⊕ Fin b → Fin (a' + 1) ⊕ Fin b
    | .inl i => .inl (i₀.succAbove i) | .inr j => .inr j
  have hemb_inj : Function.Injective emb := fun x y h ↦ by
    rcases x with i | j <;> rcases y with i' | j' <;>
      simp only [emb, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢
    · exact i₀.succAbove_right_injective h
    · exact h
  let G' : SimpleGraph (Fin a' ⊕ Fin b) := G.comap emb
  have hG'_le : G' ≤ completeBipartiteGraph (Fin a') (Fin b) := by
    intro u v hadj; have hcb := h_le (show G.Adj (emb u) (emb v) from hadj)
    dsimp only [emb] at hcb; rcases u with i | j <;> rcases v with i' | j' <;> simp at hcb ⊢
  classical
  refine ⟨G', inferInstance, hG'_le, ⟨⟨⟨emb, fun hadj ↦ hadj⟩, hemb_inj⟩⟩, ?_⟩
  rw [← sum_degree_inl_eq_card_edgeFinset h_le, ← sum_degree_inl_eq_card_edgeFinset hG'_le,
    ← Finset.add_sum_erase _ _ (mem_univ i₀)]
  have hrest : ∑ r : Fin a', G'.degree (.inl r) = ∑ i ∈ univ.erase i₀, G.degree (.inl i) := by
    refine Finset.sum_bij (fun r _ ↦ i₀.succAbove r)
      (fun r _ ↦ Finset.mem_erase.mpr ⟨i₀.succAbove_ne r, mem_univ _⟩)
      (fun _ _ _ _ h ↦ i₀.succAbove_right_injective h)
      (fun i hi ↦
        let ⟨r, hr⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hi).1
        ⟨r, mem_univ _, hr⟩)
      (fun r _ ↦ ?_)
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ ↦ emb x)
      (fun _ hx ↦ by rw [mem_neighborFinset] at hx ⊢; exact hx)
      (fun _ _ _ _ h ↦ hemb_inj h) (fun y hy ↦ ?_)
    rw [mem_neighborFinset] at hy; have hcb := h_le hy
    rcases y with _ | j; · simp at hcb
    · exact ⟨.inr j, (mem_neighborFinset _ _ _).mpr hy, rfl⟩
  rw [hrest]; omega

/-- Deleting a right vertex of degree at most `c` gives a subgraph on `Fin a ⊕ Fin (b - 1)`
losing at most `c` edges. -/
lemma delete_inr_bound {a b c : ℕ}
    {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b)) (j₀ : Fin b)
    (hdeg : G.degree (.inr j₀) ≤ c) :
    ∃ G' : SimpleGraph (Fin a ⊕ Fin (b - 1)), ∃ _ : DecidableRel G'.Adj,
      G' ≤ completeBipartiteGraph (Fin a) (Fin (b - 1)) ∧
      G' ⊑ G ∧ #G.edgeFinset ≤ c + #G'.edgeFinset := by
  classical
  obtain ⟨G₁, _, hG₁_le, hG₁_sub, hG₁_card⟩ :=
    delete_inl_bound (c := c) (swapSides_le h_le) j₀ (by rw [degree_swapSides_inl]; exact hdeg)
  refine ⟨swapSides G₁, inferInstance, swapSides_le hG₁_le, ?_, ?_⟩
  · exact (SimpleGraph.Iso.comap (Equiv.sumComm _ _) G₁).toCopy.isContained.trans
      (hG₁_sub.trans (SimpleGraph.Iso.comap (Equiv.sumComm _ _) G).toCopy.isContained)
  · rw [← card_edgeFinset_swapSides G, card_edgeFinset_swapSides G₁]; exact hG₁_card

/-- Monotonicity of `bipartiteExtremalNumber` in the right part size when `F` has no isolated
vertices. -/
lemma bipartiteExtremalNumber_mono_right {a b b' : ℕ} (hbb' : b ≤ b')
    {W : Type*} {F : SimpleGraph W} (h_no_iso : ∀ w : W, ∃ w', F.Adj w w') :
    bipartiteExtremalNumber a b F ≤ bipartiteExtremalNumber a b' F := by
  classical
  conv_lhs => rw [← Fintype.card_fin a, ← Fintype.card_fin b]
  rw [bipartiteExtremalNumber_le_iff]
  intro G _ h_le h_free
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · rw [← sum_degree_inr_eq_card_edgeFinset h_le]; simp
  · let emb : Fin a ⊕ Fin b → Fin a ⊕ Fin b' := Sum.map id (Fin.castLE hbb')
    have hemb_inj : Function.Injective emb := fun x y h ↦ by
      rcases x with i | j <;> rcases y with i' | j' <;>
        simp only [emb, Sum.map_inl, Sum.map_inr, id_eq, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq] at h ⊢
      · exact h
      · exact Fin.castLE_injective hbb' h
    let proj : Fin a ⊕ Fin b' → Fin a ⊕ Fin b
      | .inl i => .inl i
      | .inr j => .inr ⟨if hj : j.1 < b then j.1 else 0, by split_ifs <;> omega⟩
    have hproj_emb : ∀ x, proj (emb x) = x := fun x ↦ by
      dsimp only [emb, proj]; rcases x with i | j <;> simp
    let G' : SimpleGraph (Fin a ⊕ Fin b') :=
      { Adj := fun u v ↦ ∃ (x y : Fin a ⊕ Fin b), emb x = u ∧ emb y = v ∧ G.Adj x y
        symm := ⟨fun _ _ ⟨x, y, hx, hy, hadj⟩ ↦ ⟨y, x, hy, hx, hadj.symm⟩⟩
        loopless := ⟨fun _ ⟨x, y, hx, hy, hadj⟩ ↦ G.loopless.irrefl x
          (hemb_inj (hx.trans hy.symm) ▸ hadj)⟩ }
    have hG'_le : G' ≤ completeBipartiteGraph (Fin a) (Fin b') := by
      rintro u v ⟨x, y, rfl, rfl, hadj⟩
      have hcb := h_le hadj; dsimp only [emb] at hcb ⊢
      rcases x with i | j <;> rcases y with i' | j' <;> simp at hcb ⊢
    have hG'_free : F.Free G' := by
      rintro ⟨f⟩
      have hmem : ∀ w, ∃ x, emb x = f w := fun w ↦ by
        obtain ⟨w', hadj⟩ := h_no_iso w
        obtain ⟨x, _, hx, _, _⟩ := f.toHom.map_adj hadj; exact ⟨x, hx⟩
      have hhom : ∀ w₁ w₂, F.Adj w₁ w₂ → G.Adj (proj (f w₁)) (proj (f w₂)) := by
        intro w₁ w₂ hadj
        obtain ⟨x, y, hx, hy, hxy⟩ := f.toHom.map_adj hadj
        have hx' : emb x = f w₁ := hx
        have hy' : emb y = f w₂ := hy
        rw [← hx', ← hy', hproj_emb, hproj_emb]; exact hxy
      have hinj : Function.Injective fun w ↦ proj (f w) := by
        intro w₁ w₂ h
        obtain ⟨x₁, hx₁⟩ := hmem w₁; obtain ⟨x₂, hx₂⟩ := hmem w₂
        change proj (f w₁) = proj (f w₂) at h
        rw [← hx₁, ← hx₂, hproj_emb, hproj_emb] at h
        exact f.injective (hx₁.symm.trans (congrArg emb h |>.trans hx₂))
      exact h_free ⟨⟨⟨fun w ↦ proj (f w), fun {w₁ w₂} hadj ↦ hhom w₁ w₂ hadj⟩, hinj⟩⟩
    have hsub : G.edgeFinset.map ⟨Sym2.map emb, Sym2.map.injective hemb_inj⟩ ⊆ G'.edgeFinset := by
      intro e he; obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
      induction e₀ using Sym2.ind with
      | _ x y => rw [mem_edgeFinset] at he₀ ⊢; exact ⟨x, y, rfl, rfl, he₀⟩
    calc #G.edgeFinset = #(G.edgeFinset.map ⟨Sym2.map emb, Sym2.map.injective hemb_inj⟩) :=
          (Finset.card_map _).symm
      _ ≤ #G'.edgeFinset := Finset.card_le_card hsub
      _ ≤ bipartiteExtremalNumber a b' F := by
          have h := card_edgeFinset_le_bipartiteExtremalNumber hG'_le hG'_free
          rwa [Fintype.card_fin, Fintype.card_fin] at h

end Papers.arxiv_2502_09052
