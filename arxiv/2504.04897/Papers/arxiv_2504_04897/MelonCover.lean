module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziana Calamoneri, Federico Corò, Giacomo
   Paesani, "The Minimum Eternal Vertex Cover Problem on a Subclass of Series-Parallel Graphs",
   arXiv:2504.04897, https://arxiv.org/abs/2504.04897. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Papers.arxiv_2504_04897.MelonGraph

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Path Behaviors and Vertex Cover Bounds on Melon Graphs

This module defines the four path-guarding behaviors used throughout Section 3 of
Calamoneri–Corò–Paesani (`arXiv:2504.04897`) — internal paths, external paths, `s`-paths, and
`t`-paths — together with exact per-path inner-vertex cardinalities, lower bounds for vertex covers,
and the minimum vertex cover characterization `melonGraph_vc_of_two_le_even` for `k`-melon graphs
(`k ≥ 3`) with at least two even paths.
-/

namespace Papers.arxiv_2504_04897

public section

section PathBehaviors

/-- Even path `i` is an *internal path* with respect to `U` if `source, sink ∈ U` and the
internal vertices in `U` are precisely `v_{2j}` (`inner i (2j - 1)`, i.e. odd `j.1`). -/
abbrev IsInternalPath {k : ℕ} (len : Fin k → ℕ) (U : Set (MelonVert len)) (i : Fin k) : Prop :=
  Even (len i) ∧ .source ∈ U ∧ .sink ∈ U ∧
    ∀ j : Fin (len i - 1), .inner i j ∈ U ↔ Odd j.1

/-- Even path `i` has *external internal-vertex pattern* with respect to `U`: the internal
vertices in `U` are precisely `v_{2j+1}` (`inner i (2j)`, i.e. even `j.1`). -/
abbrev IsExternalInner {k : ℕ} (len : Fin k → ℕ) (U : Set (MelonVert len)) (i : Fin k) : Prop :=
  Even (len i) ∧ ∀ j : Fin (len i - 1), .inner i j ∈ U ↔ Even j.1

/-- Even path `i` is an *external path* with respect to `U` if `source, sink ∈ U` and its
internal vertices in `U` are precisely `v_{2j+1}` (`inner i (2j)`, i.e. even `j.1`). -/
abbrev IsExternalPath {k : ℕ} (len : Fin k → ℕ) (U : Set (MelonVert len)) (i : Fin k) : Prop :=
  IsExternalInner len U i ∧ .source ∈ U ∧ .sink ∈ U

/-- Odd path `i` is an *`s`-path* with respect to `U` if `source ∈ U` and its internal vertices
in `U` are precisely `v_{2j+1}` (`inner i (2j)`, i.e. even `j.1`), regardless of whether
`sink ∈ U`. -/
abbrev IsSPath {k : ℕ} (len : Fin k → ℕ) (U : Set (MelonVert len)) (i : Fin k) : Prop :=
  Odd (len i) ∧ .source ∈ U ∧ ∀ j : Fin (len i - 1), .inner i j ∈ U ↔ Even j.1

/-- Odd path `i` is a *`t`-path* with respect to `U` if `sink ∈ U` and its internal vertices in
`U` are precisely `v_{2j}` (`inner i (2j - 1)`, i.e. odd `j.1`), regardless of whether
`source ∈ U`. -/
abbrev IsTPath {k : ℕ} (len : Fin k → ℕ) (U : Set (MelonVert len)) (i : Fin k) : Prop :=
  Odd (len i) ∧ .sink ∈ U ∧ ∀ j : Fin (len i - 1), .inner i j ∈ U ↔ Odd j.1

end PathBehaviors

section PathVertexCoverBounds

/-- A finset `S ⊆ Fin n` covers all consecutive edges `{j, j+1}` of a path on `n` vertices. -/
private def IsPathCover (n : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ j : Fin n, ∀ h : j.1 + 1 < n, j ∈ S ∨ ⟨j.1 + 1, h⟩ ∈ S

private lemma card_filter_odd_fin (m : ℕ) :
    (Finset.univ.filter (fun j : Fin (2 * m + 1) ↦ Odd j.1)).card = m := by
  induction m with
  | zero => decide
  | succ m ih =>
    let f : Fin (2 * m + 1) ↪ Fin (2 * (m + 1) + 1) :=
      ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b h ↦ Fin.ext (by
        have hv := congrArg Fin.val h; exact hv)⟩
    have hset : Finset.univ.filter (fun j : Fin (2 * (m + 1) + 1) ↦ Odd j.1) =
        insert ⟨2 * m + 1, by omega⟩
          ((Finset.univ.filter (fun j : Fin (2 * m + 1) ↦ Odd j.1)).map f) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map, f]
      constructor
      · intro hx
        by_cases hlt : x.1 < 2 * m + 1
        · exact Or.inr ⟨⟨x.1, hlt⟩, hx, Fin.ext rfl⟩
        · have hxne : x.1 ≠ 2 * (m + 1) := by
            intro h; rw [h] at hx; exact Nat.not_even_iff_odd.mpr hx ⟨m + 1, by omega⟩
          exact Or.inl (Fin.ext (by dsimp; omega))
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact ⟨m, rfl⟩
        · exact hy
    have hnot : (⟨2 * m + 1, by omega⟩ : Fin (2 * (m + 1) + 1)) ∉
        (Finset.univ.filter (fun j : Fin (2 * m + 1) ↦ Odd j.1)).map f := by
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, f,
        not_exists, not_and]
      intro y _ hy
      have hv : y.1 = 2 * m + 1 := congrArg Fin.val hy
      have hy_lt := y.isLt
      omega
    rw [hset, Finset.card_insert_of_notMem hnot, Finset.card_map, ih]

private lemma card_filter_even_fin_odd (m : ℕ) :
    (Finset.univ.filter (fun j : Fin (2 * m + 1) ↦ Even j.1)).card = m + 1 := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun j : Fin (2 * m + 1) ↦ Even j.1))
      (Finset.univ.filter (fun j : Fin (2 * m + 1) ↦ Odd j.1)) := by
    rw [Finset.disjoint_left]
    intro j he ho
    exact Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp ho).2 (Finset.mem_filter.mp he).2
  have hunion :
      (Finset.univ.filter (fun j : Fin (2 * m + 1) ↦ Even j.1)) ∪
      (Finset.univ.filter (fun j : Fin (2 * m + 1) ↦ Odd j.1)) = Finset.univ := by
    ext j; simp [Nat.even_or_odd]
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, card_filter_odd_fin] at hsum
  omega

private lemma card_filter_even_fin_even (m : ℕ) :
    (Finset.univ.filter (fun j : Fin (2 * m) ↦ Even j.1)).card = m := by
  induction m with
  | zero => decide
  | succ m ih =>
    let f : Fin (2 * m) ↪ Fin (2 * (m + 1)) :=
      ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b h ↦ Fin.ext (by
        have hv := congrArg Fin.val h; exact hv)⟩
    have hset : Finset.univ.filter (fun j : Fin (2 * (m + 1)) ↦ Even j.1) =
        insert ⟨2 * m, by omega⟩
          ((Finset.univ.filter (fun j : Fin (2 * m) ↦ Even j.1)).map f) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map, f]
      constructor
      · intro hx
        by_cases hlt : x.1 < 2 * m
        · exact Or.inr ⟨⟨x.1, hlt⟩, hx, Fin.ext rfl⟩
        · have hxne : x.1 ≠ 2 * m + 1 := by
            intro h; rw [h] at hx; exact Nat.not_odd_iff_even.mpr hx ⟨m, by omega⟩
          exact Or.inl (Fin.ext (by dsimp; omega))
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact ⟨m, by dsimp; omega⟩
        · exact hy
    have hnot : (⟨2 * m, by omega⟩ : Fin (2 * (m + 1))) ∉
        (Finset.univ.filter (fun j : Fin (2 * m) ↦ Even j.1)).map f := by
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, f,
        not_exists, not_and]
      intro y _ hy
      have hv : y.1 = 2 * m := congrArg Fin.val hy
      have hy_lt := y.isLt
      omega
    rw [hset, Finset.card_insert_of_notMem hnot, Finset.card_map, ih]

private lemma card_filter_odd_fin_even (m : ℕ) :
    (Finset.univ.filter (fun j : Fin (2 * m) ↦ Odd j.1)).card = m := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun j : Fin (2 * m) ↦ Even j.1))
      (Finset.univ.filter (fun j : Fin (2 * m) ↦ Odd j.1)) := by
    rw [Finset.disjoint_left]
    intro j he ho
    exact Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp ho).2 (Finset.mem_filter.mp he).2
  have hunion :
      (Finset.univ.filter (fun j : Fin (2 * m) ↦ Even j.1)) ∪
      (Finset.univ.filter (fun j : Fin (2 * m) ↦ Odd j.1)) = Finset.univ := by
    ext j; simp [Nat.even_or_odd]
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, card_filter_even_fin_even] at hsum
  omega

/-- Any path cover `S` of `Fin n` has at least `n / 2` vertices. -/
private lemma isPathCover_card_ge_half {n : ℕ} {S : Finset (Fin n)} (hS : IsPathCover n S) :
    n / 2 ≤ S.card := by
  let g : Fin (n / 2) → Fin n := fun r ↦
    if (⟨2 * r.1, by omega⟩ : Fin n) ∈ S then ⟨2 * r.1, by omega⟩
    else ⟨2 * r.1 + 1, by omega⟩
  have hg_mem : ∀ r : Fin (n / 2), g r ∈ S := fun r ↦ by
    dsimp [g]
    split_ifs with h
    · exact h
    · exact (hS ⟨2 * r.1, by omega⟩ (by dsimp; omega)).resolve_left h
  have hg_inj : Function.Injective g := by
    intro a b hab
    dsimp [g] at hab
    split_ifs at hab <;>
      (have hval := congrArg Fin.val hab; dsimp at hval; exact Fin.ext (by omega))
  have hsub : Finset.univ.image g ⊆ S := by
    intro x hx
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
    exact hg_mem r
  calc
    n / 2 = (Finset.univ : Finset (Fin (n / 2))).card := by simp
    _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hg_inj).symm
    _ ≤ S.card := Finset.card_le_card hsub

/-- A path cover `S` of `Fin (2 * m + 1)` with `0 ∈ S` has at least `m + 1` vertices. -/
private lemma isPathCover_card_ge_of_mem_zero {m : ℕ} {S : Finset (Fin (2 * m + 1))}
    (hS : IsPathCover (2 * m + 1) S) (h0 : (⟨0, by omega⟩ : Fin (2 * m + 1)) ∈ S) :
    m + 1 ≤ S.card := by
  let S' : Finset (Fin (2 * m)) :=
    Finset.univ.filter fun j ↦ (⟨j.1 + 1, by omega⟩ : Fin (2 * m + 1)) ∈ S
  have hS' : IsPathCover (2 * m) S' := by
    intro j hj
    rcases hS ⟨j.1 + 1, by omega⟩ (by dsimp; omega) with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  have hhalf : m ≤ S'.card := by simpa using isPathCover_card_ge_half hS'
  let emb : Fin (2 * m) ↪ Fin (2 * m + 1) :=
    ⟨fun j ↦ ⟨j.1 + 1, by omega⟩, fun a b h ↦ Fin.ext (by
      have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
  have hsub : insert (⟨0, by omega⟩ : Fin (2 * m + 1)) (S'.map emb) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact h0
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx'
      exact (Finset.mem_filter.mp hj).2
  have hnot : (⟨0, by omega⟩ : Fin (2 * m + 1)) ∉ S'.map emb := by
    simp only [Finset.mem_map, emb, not_exists, not_and]
    intro j _ h; have hv : j.1 + 1 = 0 := congrArg Fin.val h; omega
  calc
    m + 1 ≤ S'.card + 1 := Nat.add_le_add_right hhalf 1
    _ = (insert (⟨0, by omega⟩ : Fin (2 * m + 1)) (S'.map emb)).card := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
    _ ≤ S.card := Finset.card_le_card hsub

/-- A path cover `S` of `Fin (2 * m + 1)` with `2 * m ∈ S` has at least `m + 1` vertices. -/
private lemma isPathCover_card_ge_of_mem_last {m : ℕ} {S : Finset (Fin (2 * m + 1))}
    (hS : IsPathCover (2 * m + 1) S) (hL : (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) ∈ S) :
    m + 1 ≤ S.card := by
  let rev : Fin (2 * m + 1) ≃ Fin (2 * m + 1) :=
    { toFun := fun j ↦ ⟨2 * m - j.1, by omega⟩
      invFun := fun j ↦ ⟨2 * m - j.1, by omega⟩
      left_inv := fun j ↦ Fin.ext (by dsimp; omega)
      right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
  let Srev : Finset (Fin (2 * m + 1)) := S.map rev.toEmbedding
  have hSrev : IsPathCover (2 * m + 1) Srev := by
    intro j hj
    rcases hS ⟨2 * m - (j.1 + 1), by omega⟩ (by dsimp; omega) with h1 | h2
    · right
      refine Finset.mem_map.mpr
        ⟨⟨2 * m - (j.1 + 1), by omega⟩, h1, Fin.ext (by dsimp [rev]; omega)⟩
    · left
      refine Finset.mem_map.mpr ⟨⟨2 * m - j.1, by omega⟩, ?_, Fin.ext (by dsimp [rev]; omega)⟩
      convert h2 using 1
      exact Fin.ext (by dsimp; omega)
  have h0 : (⟨0, by omega⟩ : Fin (2 * m + 1)) ∈ Srev :=
    Finset.mem_map.mpr ⟨⟨2 * m, by omega⟩, hL, Fin.ext (by dsimp [rev]; omega)⟩
  have hcard := isPathCover_card_ge_of_mem_zero hSrev h0
  simpa [Srev] using hcard

/-- A path cover `S` of `Fin (2 * m + 1)` of minimum size `m` consists precisely of the odd
indices. -/
private lemma isPathCover_eq_odd_of_card_eq {m : ℕ} {S : Finset (Fin (2 * m + 1))}
    (hS : IsPathCover (2 * m + 1) S) (hcard : S.card = m) :
    ∀ j : Fin (2 * m + 1), j ∈ S ↔ Odd j.1 := by
  have hno_even : ∀ j : Fin (2 * m + 1), Even j.1 → j ∉ S := by
    intro j hj hjS
    obtain ⟨r, hr⟩ := hj
    let S₁ : Finset (Fin (2 * r)) :=
      Finset.univ.filter fun a ↦ (⟨a.1, by omega⟩ : Fin (2 * m + 1)) ∈ S
    let S₂ : Finset (Fin (2 * (m - r))) :=
      Finset.univ.filter fun a ↦ (⟨2 * r + 1 + a.1, by omega⟩ : Fin (2 * m + 1)) ∈ S
    have hS₁ : IsPathCover (2 * r) S₁ := by
      intro a ha
      rcases hS ⟨a.1, by omega⟩ (by dsimp; omega) with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    have hS₂ : IsPathCover (2 * (m - r)) S₂ := by
      intro a ha
      rcases hS ⟨2 * r + 1 + a.1, by omega⟩ (by dsimp; omega) with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    have hc₁ : r ≤ S₁.card := by simpa using isPathCover_card_ge_half hS₁
    have hc₂ : m - r ≤ S₂.card := by simpa using isPathCover_card_ge_half hS₂
    let e₁ : Fin (2 * r) ↪ Fin (2 * m + 1) :=
      ⟨fun a ↦ ⟨a.1, by omega⟩, fun a b h ↦ Fin.ext (by
        have hv := congrArg Fin.val h; exact hv)⟩
    let e₂ : Fin (2 * (m - r)) ↪ Fin (2 * m + 1) :=
      ⟨fun a ↦ ⟨2 * r + 1 + a.1, by omega⟩, fun a b h ↦ Fin.ext (by
        have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
    have hdisj12 : Disjoint (S₁.map e₁) (S₂.map e₂) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx1
      obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hx2
      have ha_lt := a.isLt
      have hv : 2 * r + 1 + b.1 = a.1 := congrArg Fin.val hb; omega
    have hj_not : j ∉ S₁.map e₁ ∪ S₂.map e₂ := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hx1 | hx2
      · obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hx1
        have ha_lt := a.isLt
        have hv : a.1 = j.1 := congrArg Fin.val ha; omega
      · obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hx2
        have hv : 2 * r + 1 + b.1 = j.1 := congrArg Fin.val hb; omega
    have hsub : insert j (S₁.map e₁ ∪ S₂.map e₂) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hjS
      · rcases Finset.mem_union.mp hx' with hx1 | hx2
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx1
          exact (Finset.mem_filter.mp ha).2
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx2
          exact (Finset.mem_filter.mp hb).2
    have hcard_le : m + 1 ≤ S.card := by
      calc
        m + 1 = r + (m - r) + 1 := by omega
        _ ≤ S₁.card + S₂.card + 1 := by omega
        _ = (insert j (S₁.map e₁ ∪ S₂.map e₂)).card := by
          rw [Finset.card_insert_of_notMem hj_not, Finset.card_union_of_disjoint hdisj12,
            Finset.card_map, Finset.card_map]
        _ ≤ S.card := Finset.card_le_card hsub
    omega
  have hsub_odd : S ⊆ Finset.univ.filter (fun j : Fin (2 * m + 1) ↦ Odd j.1) := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (Nat.even_or_odd j.1).resolve_left fun he ↦ hno_even j he hj
  have heq : S = Finset.univ.filter (fun j : Fin (2 * m + 1) ↦ Odd j.1) :=
    Finset.eq_of_subset_of_card_le hsub_odd (by rw [card_filter_odd_fin, hcard])
  intro j
  rw [heq, Finset.mem_filter]
  simp

/-- A path cover `S` of `Fin (2 * m)` (`m ≥ 1`) containing both endpoints `0` and `2 * m - 1` has
at least `m + 1` vertices. -/
private lemma isPathCover_card_ge_add_one_of_mem_ends {m : ℕ} (hm : 1 ≤ m)
    {S : Finset (Fin (2 * m))} (hS : IsPathCover (2 * m) S)
    (h0 : (⟨0, by omega⟩ : Fin (2 * m)) ∈ S) (hL : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ∈ S) :
    m + 1 ≤ S.card := by
  let S' : Finset (Fin (2 * (m - 1))) :=
    Finset.univ.filter fun j ↦ (⟨j.1 + 1, by omega⟩ : Fin (2 * m)) ∈ S
  have hS' : IsPathCover (2 * (m - 1)) S' := by
    intro j hj
    rcases hS ⟨j.1 + 1, by omega⟩ (by dsimp; omega) with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  have hhalf : m - 1 ≤ S'.card := by simpa using isPathCover_card_ge_half hS'
  let emb : Fin (2 * (m - 1)) ↪ Fin (2 * m) :=
    ⟨fun j ↦ ⟨j.1 + 1, by omega⟩, fun a b h ↦ Fin.ext (by
      have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
  have hnot0 : (⟨0, by omega⟩ : Fin (2 * m)) ∉ S'.map emb := by
    simp only [Finset.mem_map, emb, not_exists, not_and]
    intro j _ h; have hv : j.1 + 1 = 0 := congrArg Fin.val h; omega
  have hnotL : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ∉
      insert (⟨0, by omega⟩ : Fin (2 * m)) (S'.map emb) := by
    simp only [Finset.mem_insert, Finset.mem_map, emb, not_or, not_exists, not_and]
    refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega, fun j _ h ↦ ?_⟩
    have hj_lt := j.isLt
    have hv : j.1 + 1 = 2 * m - 1 := congrArg Fin.val h; omega
  have hsub : insert (⟨2 * m - 1, by omega⟩ : Fin (2 * m))
      (insert (⟨0, by omega⟩ : Fin (2 * m)) (S'.map emb)) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hL
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact h0
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx2
        exact (Finset.mem_filter.mp hj).2
  calc
    m + 1 = (m - 1) + 2 := by omega
    _ ≤ S'.card + 2 := by omega
    _ = (insert (⟨2 * m - 1, by omega⟩ : Fin (2 * m))
          (insert (⟨0, by omega⟩ : Fin (2 * m)) (S'.map emb))).card := by
      rw [Finset.card_insert_of_notMem hnotL, Finset.card_insert_of_notMem hnot0, Finset.card_map]
    _ ≤ S.card := Finset.card_le_card hsub

/-- Number of terminals (`source`, `sink`) belonging to `U`. -/
noncomputable def terminalCard {k : ℕ} (len : Fin k → ℕ) (U : Set (MelonVert len)) : ℕ := by
  classical exact (if .source ∈ U then 1 else 0) + (if .sink ∈ U then 1 else 0)

theorem terminalCard_of_mem_mem {k : ℕ} {len : Fin k → ℕ} {U : Set (MelonVert len)}
    (hs : .source ∈ U) (ht : .sink ∈ U) : terminalCard len U = 2 := by
  classical simp [terminalCard, hs, ht]

theorem terminalCard_of_mem_notMem {k : ℕ} {len : Fin k → ℕ} {U : Set (MelonVert len)}
    (hs : .source ∈ U) (ht : .sink ∉ U) : terminalCard len U = 1 := by
  classical simp [terminalCard, hs, ht]

theorem terminalCard_of_notMem_mem {k : ℕ} {len : Fin k → ℕ} {U : Set (MelonVert len)}
    (hs : .source ∉ U) (ht : .sink ∈ U) : terminalCard len U = 1 := by
  classical simp [terminalCard, hs, ht]

theorem terminalCard_of_notMem_notMem {k : ℕ} {len : Fin k → ℕ} {U : Set (MelonVert len)}
    (hs : .source ∉ U) (ht : .sink ∉ U) : terminalCard len U = 0 := by
  classical simp [terminalCard, hs, ht]

/-- Number of inner vertices of path `i` belonging to `U`. -/
noncomputable def pathInnerCard {k : ℕ} (len : Fin k → ℕ) (U : Set (MelonVert len)) (i : Fin k) :
    ℕ :=
  by classical exact (Finset.univ.filter fun j : Fin (len i - 1) ↦ .inner i j ∈ U).card

/-- Total number of vertices in `U` expressed as `terminalCard len U` plus the sum of
`pathInnerCard`. -/
theorem ncard_melonVert_eq {k : ℕ} (len : Fin k → ℕ) (U : Set (MelonVert len)) :
    U.ncard = terminalCard len U + ∑ i : Fin k, pathInnerCard len U i := by
  classical
  rw [Set.ncard_eq_toFinset_card', terminalCard]
  have hpart : U.toFinset =
      (Finset.univ.filter (fun v : MelonVert len ↦ v = .source ∧ v ∈ U)) ∪
      (Finset.univ.filter (fun v : MelonVert len ↦ v = .sink ∧ v ∈ U)) ∪
      Finset.univ.biUnion (fun i : Fin k ↦
        (Finset.univ.filter (fun j : Fin (len i - 1) ↦ MelonVert.inner i j ∈ U)).map
          ⟨fun j ↦ MelonVert.inner i j, fun a b h ↦ eq_of_heq (MelonVert.inner.inj h).2⟩) := by
    ext v
    simp only [Set.mem_toFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_map]
    cases v with
    | source => simp
    | sink => simp
    | inner i j =>
      simp only [reduceCtorEq, false_and, or_false, false_or]
      constructor
      · intro h; exact ⟨i, j, h, rfl⟩
      · rintro ⟨i', j', h', heq⟩
        obtain ⟨rfl, hj⟩ := MelonVert.inner.inj heq
        cases eq_of_heq hj
        exact h'
  rw [hpart]
  have hd1 : Disjoint
      (Finset.univ.filter (fun v : MelonVert len ↦ v = .source ∧ v ∈ U))
      (Finset.univ.filter (fun v : MelonVert len ↦ v = .sink ∧ v ∈ U)) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have e1 := (Finset.mem_filter.mp h1).2.1
    have e2 := (Finset.mem_filter.mp h2).2.1
    rw [e1] at e2; cases e2
  have hd2 : Disjoint
      ((Finset.univ.filter (fun v : MelonVert len ↦ v = .source ∧ v ∈ U)) ∪
        (Finset.univ.filter (fun v : MelonVert len ↦ v = .sink ∧ v ∈ U)))
      (Finset.univ.biUnion (fun i : Fin k ↦
        (Finset.univ.filter (fun j : Fin (len i - 1) ↦ MelonVert.inner i j ∈ U)).map
          ⟨fun j ↦ MelonVert.inner i j, fun a b h ↦ eq_of_heq (MelonVert.inner.inj h).2⟩)) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨i, _, hv⟩ := Finset.mem_biUnion.mp h2
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    rcases Finset.mem_union.mp h1 with h1 | h1
    · have := (Finset.mem_filter.mp h1).2.1; cases this
    · have := (Finset.mem_filter.mp h1).2.1; cases this
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hs : (Finset.univ.filter (fun v : MelonVert len ↦ v = .source ∧ v ∈ U)).card =
      if .source ∈ U then 1 else 0 := by
    by_cases h : MelonVert.source (len := len) ∈ U
    · have : Finset.univ.filter (fun v : MelonVert len ↦ v = .source ∧ v ∈ U) = {.source} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hv ↦ hv.1, fun hv ↦ ⟨hv, hv ▸ h⟩⟩
      rw [this, Finset.card_singleton]; simp [h]
    · have : Finset.univ.filter (fun v : MelonVert len ↦ v = .source ∧ v ∈ U) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        rintro rfl; exact h
      rw [this, Finset.card_empty]; simp [h]
  have ht : (Finset.univ.filter (fun v : MelonVert len ↦ v = .sink ∧ v ∈ U)).card =
      if .sink ∈ U then 1 else 0 := by
    by_cases h : MelonVert.sink (len := len) ∈ U
    · have : Finset.univ.filter (fun v : MelonVert len ↦ v = .sink ∧ v ∈ U) = {.sink} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hv ↦ hv.1, fun hv ↦ ⟨hv, hv ▸ h⟩⟩
      rw [this, Finset.card_singleton]; simp [h]
    · have : Finset.univ.filter (fun v : MelonVert len ↦ v = .sink ∧ v ∈ U) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        rintro rfl; exact h
      rw [this, Finset.card_empty]; simp [h]
  have hbi : (Finset.univ.biUnion (fun i : Fin k ↦
        (Finset.univ.filter (fun j : Fin (len i - 1) ↦ MelonVert.inner i j ∈ U)).map
          ⟨fun j ↦ MelonVert.inner i j, fun a b h ↦ eq_of_heq (MelonVert.inner.inj h).2⟩)).card =
      ∑ i : Fin k, pathInnerCard len U i := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_map, pathInnerCard]
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.mp hv1
      obtain ⟨j₂, _, h2⟩ := Finset.mem_map.mp hv2
      exact hne (MelonVert.inner.inj h2).1.symm
  rw [hs, ht, hbi]

/-- On any path `i`, the inner vertices of a vertex cover `U` form a path cover of
`Fin (len i - 1)`. -/
private lemma isPathCover_of_isVertexCover {k : ℕ} {len : Fin k → ℕ} {U : Set (MelonVert len)}
    (hU : (melonGraph len).IsVertexCover U) (i : Fin k) :
    IsPathCover (len i - 1) (by classical exact Finset.univ.filter fun j ↦ .inner i j ∈ U) := by
  classical
  intro j hj
  have hadj : (melonGraph len).Adj (.inner i j) (.inner i ⟨j.1 + 1, hj⟩) :=
    (melonGraph_adj_inner_inner len i i j ⟨j.1 + 1, hj⟩).mpr ⟨rfl, Or.inl rfl⟩
  rcases hU hadj with h1 | h2
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)

/-- For any vertex cover `U` and any path `i`, `pathInnerCard len U i ≥ (len i - 1) / 2`. -/
theorem pathInnerCard_ge_half {k : ℕ} {len : Fin k → ℕ} {U : Set (MelonVert len)}
    (hU : (melonGraph len).IsVertexCover U) (i : Fin k) :
    (len i - 1) / 2 ≤ pathInnerCard len U i := by
  classical
  exact isPathCover_card_ge_half (isPathCover_of_isVertexCover hU i)

private lemma pathInnerSet_isPathCover_and_card {k : ℕ} {len : Fin k → ℕ}
    {U : Set (MelonVert len)} [DecidablePred (· ∈ U)]
    (hU : (melonGraph len).IsVertexCover U) {i : Fin k}
    {N : ℕ} (hN : len i - 1 = N) :
    let e : Fin (len i - 1) ≃ Fin N := finCongr hN
    let S : Finset (Fin N) := Finset.univ.filter fun j ↦ .inner i (e.symm j) ∈ U
    IsPathCover N S ∧ pathInnerCard len U i = S.card := by
  intro e S
  constructor
  · intro j hj
    have hadj : (melonGraph len).Adj (.inner i (e.symm j)) (.inner i (e.symm ⟨j.1 + 1, hj⟩)) :=
      (melonGraph_adj_inner_inner len i i _ _).mpr ⟨rfl, Or.inl (by simp [e])⟩
    rcases hU hadj with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  · rw [pathInnerCard]
    refine Finset.card_bij (fun j _ ↦ e j) ?_ ?_ ?_
    · intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hj ⊢
      exact hj
    · intro a _ b _ hab; exact e.injective hab
    · intro b hb
      refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hb

/-- For an even path `i` of length `len i ≥ 2` and a vertex cover `U`: if `source ∉ U` or
`sink ∉ U`, then `len i / 2 ≤ pathInnerCard len U i`. -/
theorem pathInnerCard_ge_of_even_of_missing_terminal {k : ℕ} {len : Fin k → ℕ}
    {U : Set (MelonVert len)} (hU : (melonGraph len).IsVertexCover U) {i : Fin k}
    (hpos : 1 ≤ len i) (heven : Even (len i)) (hmiss : .source ∉ U ∨ .sink ∉ U) :
    len i / 2 ≤ pathInnerCard len U i := by
  classical
  obtain ⟨m, hm⟩ := heven
  have hm1 : 1 ≤ m := by omega
  have hlen_sub : len i - 1 = 2 * (m - 1) + 1 := by omega
  let S : Finset (Fin (2 * (m - 1) + 1)) :=
    Finset.univ.filter fun j ↦ .inner i ((finCongr hlen_sub).symm j) ∈ U
  obtain ⟨hS, hcard_eq⟩ : IsPathCover (2 * (m - 1) + 1) S ∧ pathInnerCard len U i = S.card :=
    pathInnerSet_isPathCover_and_card hU hlen_sub
  rw [hcard_eq]
  rcases hmiss with hs | ht
  · have hadj : (melonGraph len).Adj .source
        (.inner i ((finCongr hlen_sub).symm ⟨2 * (m - 1), by omega⟩)) :=
      (melonGraph_adj_source_inner len i _).mpr (by simp; omega)
    have hL : (⟨2 * (m - 1), by omega⟩ : Fin (2 * (m - 1) + 1)) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hU hadj).resolve_left hs⟩
    have := isPathCover_card_ge_of_mem_last hS hL
    omega
  · have hadj : (melonGraph len).Adj .sink
        (.inner i ((finCongr hlen_sub).symm ⟨0, by omega⟩)) :=
      (melonGraph_adj_sink_inner len i _).mpr (by simp)
    have h0 : (⟨0, by omega⟩ : Fin (2 * (m - 1) + 1)) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hU hadj).resolve_left ht⟩
    have := isPathCover_card_ge_of_mem_zero hS h0
    omega

/-- For an even path `i` of length `len i ≥ 2` and a vertex cover `U` with `source, sink ∈ U`:
if `pathInnerCard len U i = len i / 2 - 1`, then path `i` is internal with respect to `U`. -/
theorem isInternalPath_of_pathInnerCard_eq {k : ℕ} {len : Fin k → ℕ}
    {U : Set (MelonVert len)} (hU : (melonGraph len).IsVertexCover U) {i : Fin k}
    (hpos : 1 ≤ len i) (heven : Even (len i)) (hs : .source ∈ U) (ht : .sink ∈ U)
    (hcard : pathInnerCard len U i = len i / 2 - 1) :
    IsInternalPath len U i := by
  classical
  obtain ⟨m, hm⟩ := heven
  have hm1 : 1 ≤ m := by omega
  have hlen_sub : len i - 1 = 2 * (m - 1) + 1 := by omega
  let S : Finset (Fin (2 * (m - 1) + 1)) :=
    Finset.univ.filter fun j ↦ .inner i ((finCongr hlen_sub).symm j) ∈ U
  obtain ⟨hS, hcard_eq⟩ : IsPathCover (2 * (m - 1) + 1) S ∧ pathInnerCard len U i = S.card :=
    pathInnerSet_isPathCover_and_card hU hlen_sub
  have hScard : S.card = m - 1 := by omega
  have hodd := isPathCover_eq_odd_of_card_eq hS hScard
  refine ⟨⟨m, hm⟩, hs, ht, fun j ↦ ?_⟩
  have hj := hodd (finCongr hlen_sub j)
  simpa [S] using hj

/-- For an odd path `i` and a vertex cover `U` missing both `source` and `sink`, we have
`3 ≤ len i` and `(len i - 1) / 2 + 1 ≤ pathInnerCard len U i`. -/
theorem pathInnerCard_ge_of_odd_of_missing_both {k : ℕ} {len : Fin k → ℕ}
    {U : Set (MelonVert len)} (hU : (melonGraph len).IsVertexCover U) {i : Fin k}
    (hodd : Odd (len i)) (hs : .source ∉ U) (ht : .sink ∉ U) :
    (len i - 1) / 2 + 1 ≤ pathInnerCard len U i := by
  classical
  obtain ⟨r, hr⟩ := hodd
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have hlen1 : len i = 1 := by omega
    have hadj : (melonGraph len).Adj .sink .source :=
      (melonGraph_adj_sink_source len).mpr ⟨i, hlen1⟩
    exact (hU hadj).elim ht hs
  have hlen_sub : len i - 1 = 2 * r := by omega
  let S : Finset (Fin (2 * r)) :=
    Finset.univ.filter fun j ↦ .inner i ((finCongr hlen_sub).symm j) ∈ U
  obtain ⟨hS, hcard_eq⟩ : IsPathCover (2 * r) S ∧ pathInnerCard len U i = S.card :=
    pathInnerSet_isPathCover_and_card hU hlen_sub
  have h0 : (⟨0, by omega⟩ : Fin (2 * r)) ∈ S := by
    have hadj : (melonGraph len).Adj .sink (.inner i ((finCongr hlen_sub).symm ⟨0, by omega⟩)) :=
      (melonGraph_adj_sink_inner len i _).mpr (by simp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hU hadj).resolve_left ht⟩
  have hL : (⟨2 * r - 1, by omega⟩ : Fin (2 * r)) ∈ S := by
    have hadj : (melonGraph len).Adj .source
        (.inner i ((finCongr hlen_sub).symm ⟨2 * r - 1, by omega⟩)) :=
      (melonGraph_adj_source_inner len i _).mpr (by simp; omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hU hadj).resolve_left hs⟩
  have hge := isPathCover_card_ge_add_one_of_mem_ends hr1 hS h0 hL
  rw [hcard_eq]
  omega

private lemma pathInnerCard_of_pred_eq {k : ℕ} {len : Fin k → ℕ} {U : Set (MelonVert len)}
    {i : Fin k} {N : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hN : len i - 1 = N) (hmem : ∀ j : Fin (len i - 1), .inner i j ∈ U ↔ P j.1) :
    pathInnerCard len U i = (Finset.univ.filter fun j : Fin N ↦ P j.1).card := by
  classical
  let e : Fin (len i - 1) ≃ Fin N := finCongr hN
  rw [pathInnerCard]
  refine Finset.card_bij (fun j _ ↦ e j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e] at hj ⊢
    exact (hmem j).mp hj
  · intro a _ b _ hab; exact e.injective hab
  · intro b hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact (hmem (e.symm b)).mpr (by simpa [e] using hb)

/-- Cardinality of inner vertices on an internal even path: `len i / 2 - 1`. -/
theorem pathInnerCard_of_isInternalPath {k : ℕ} {len : Fin k → ℕ} {U : Set (MelonVert len)}
    {i : Fin k} (hpos : 1 ≤ len i) (h : IsInternalPath len U i) :
    pathInnerCard len U i = len i / 2 - 1 := by
  classical
  obtain ⟨⟨m, hm⟩, _, _, hmem⟩ := h
  have hlen_sub : len i - 1 = 2 * (m - 1) + 1 := by omega
  rw [pathInnerCard_of_pred_eq hlen_sub hmem, card_filter_odd_fin]
  omega

/-- Cardinality of inner vertices on an external even path: `len i / 2`. -/
theorem pathInnerCard_of_isExternalInner {k : ℕ} {len : Fin k → ℕ} {U : Set (MelonVert len)}
    {i : Fin k} (hpos : 1 ≤ len i) (h : IsExternalInner len U i) :
    pathInnerCard len U i = len i / 2 := by
  classical
  obtain ⟨⟨m, hm⟩, hmem⟩ := h
  have hlen_sub : len i - 1 = 2 * (m - 1) + 1 := by omega
  rw [pathInnerCard_of_pred_eq hlen_sub hmem, card_filter_even_fin_odd]
  omega

/-- Cardinality of inner vertices on an `s`-path: `(len i - 1) / 2`. -/
theorem pathInnerCard_of_isSPath {k : ℕ} {len : Fin k → ℕ} {U : Set (MelonVert len)}
    {i : Fin k} (h : IsSPath len U i) :
    pathInnerCard len U i = (len i - 1) / 2 := by
  classical
  obtain ⟨⟨r, hr⟩, _, hmem⟩ := h
  have hlen_sub : len i - 1 = 2 * r := by omega
  rw [pathInnerCard_of_pred_eq hlen_sub hmem, card_filter_even_fin_even]
  omega

/-- Cardinality of inner vertices on a `t`-path: `(len i - 1) / 2`. -/
theorem pathInnerCard_of_isTPath {k : ℕ} {len : Fin k → ℕ} {U : Set (MelonVert len)}
    {i : Fin k} (h : IsTPath len U i) :
    pathInnerCard len U i = (len i - 1) / 2 := by
  classical
  obtain ⟨⟨r, hr⟩, _, hmem⟩ := h
  have hlen_sub : len i - 1 = 2 * r := by omega
  rw [pathInnerCard_of_pred_eq hlen_sub hmem, card_filter_odd_fin_even]
  omega

/-- Base inner sum `∑ i, (len i - 1) / 2` for a `k`-melon graph. -/
abbrev melonInnerBase {k : ℕ} (len : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, (len i - 1) / 2

/-- Sum formula for `melonInnerBase`. -/
theorem melonInnerBase_eq {k : ℕ} (len : Fin k → ℕ) :
    melonInnerBase len = ∑ i : Fin k, (len i - 1) / 2 := rfl

/-- For any `k`-melon graph with `k ≥ 3` and at least `2` even paths
(`2 ≤ (evenPathSet len).card`), `vc(G) = 2 + melonInnerBase len`, and every minimum vertex cover
`U` contains both `source` and `sink` and makes every even path internal (in particular excluding
`inner i 0` for every even path `i`). -/
theorem melonGraph_vc_of_two_le_even {k : ℕ} (hk : 3 ≤ k) {len : Fin k → ℕ}
    (hpos : ∀ i : Fin k, 1 ≤ len i) (heven2 : 2 ≤ (evenPathSet len).card) :
    (melonGraph len).vertexCoverNum = ((2 + melonInnerBase len : ℕ) : ℕ∞) ∧
    ∀ U : Set (MelonVert len), (melonGraph len).IsVertexCover U →
      U.encard = ((2 + melonInnerBase len : ℕ) : ℕ∞) →
      .source ∈ U ∧ .sink ∈ U ∧ ∀ i ∈ evenPathSet len, IsInternalPath len U i := by
  classical
  let U₀ : Set (MelonVert len) := {v | match v with
    | .source => True
    | .sink => True
    | .inner _ j => Odd j.1}
  have hU₀_vc : (melonGraph len).IsVertexCover U₀ := by
    intro u v hadj
    cases u with
    | source => exact Or.inl trivial
    | sink => exact Or.inl trivial
    | inner i₁ j₁ =>
      cases v with
      | source => exact Or.inr trivial
      | sink => exact Or.inr trivial
      | inner i₂ j₂ =>
        rw [melonGraph_adj_inner_inner] at hadj
        rcases hadj with ⟨rfl, h | h⟩
        · rcases Nat.even_or_odd j₁.1 with ⟨r, hr⟩ | ho
          · right; exact ⟨r, by omega⟩
          · exact Or.inl ho
        · rcases Nat.even_or_odd j₂.1 with ⟨r, hr⟩ | ho
          · left; exact ⟨r, by omega⟩
          · exact Or.inr ho
  have hU₀_card : U₀.ncard = 2 + melonInnerBase len := by
    rw [ncard_melonVert_eq, terminalCard_of_mem_mem trivial trivial]
    have hsum : ∑ i : Fin k, pathInnerCard len U₀ i = melonInnerBase len := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases Nat.even_or_odd (len i) with he | ho
      · have hint : IsInternalPath len U₀ i := ⟨he, trivial, trivial, fun _ ↦ Iff.rfl⟩
        rw [pathInnerCard_of_isInternalPath (hpos i) hint]
        obtain ⟨m, hm⟩ := he
        have := hpos i; omega
      · have htp : IsTPath len U₀ i := ⟨ho, trivial, fun _ ↦ Iff.rfl⟩
        exact pathInnerCard_of_isTPath htp
    rw [hsum]
  have hlower : ∀ U : Set (MelonVert len), (melonGraph len).IsVertexCover U →
      2 + melonInnerBase len ≤ U.ncard ∧
      (U.ncard = 2 + melonInnerBase len →
        .source ∈ U ∧ .sink ∈ U ∧ ∀ i ∈ evenPathSet len, IsInternalPath len U i) := by
    intro U hU
    by_cases hs : MelonVert.source (len := len) ∈ U <;>
      by_cases ht : MelonVert.sink (len := len) ∈ U
    · have hge_each : ∀ i : Fin k, (len i - 1) / 2 ≤ pathInnerCard len U i :=
        fun i ↦ pathInnerCard_ge_half hU i
      have hsum_ge : melonInnerBase len ≤ ∑ i : Fin k, pathInnerCard len U i :=
        Finset.sum_le_sum fun i _ ↦ hge_each i
      have hnc : U.ncard = 2 + ∑ i : Fin k, pathInnerCard len U i := by
        rw [ncard_melonVert_eq, terminalCard_of_mem_mem hs ht]
      refine ⟨by omega, fun heq ↦ ⟨hs, ht, fun i hi ↦ ?_⟩⟩
      have hsum_eq : ∑ j : Fin k, pathInnerCard len U j = melonInnerBase len := by omega
      have hall_eq : ∀ j ∈ (Finset.univ : Finset (Fin k)),
          pathInnerCard len U j = (len j - 1) / 2 :=
        fun j hj ↦ ((Finset.sum_eq_sum_iff_of_le (fun l _ ↦ hge_each l)).mp hsum_eq.symm j hj).symm
      have hi_even : Even (len i) := mem_evenPathSet.mp hi
      have hi_card : pathInnerCard len U i = len i / 2 - 1 := by
        rw [hall_eq i (Finset.mem_univ i)]
        obtain ⟨m, hm⟩ := hi_even; have := hpos i; omega
      exact isInternalPath_of_pathInnerCard_eq hU (hpos i) hi_even hs ht hi_card
    · have hnc : U.ncard = 1 + ∑ i : Fin k, pathInnerCard len U i := by
        rw [ncard_melonVert_eq, terminalCard_of_mem_notMem hs ht]
      have hge_even : ∀ i ∈ evenPathSet len, (len i - 1) / 2 + 1 ≤ pathInnerCard len U i := by
        intro i hi
        have hev : Even (len i) := mem_evenPathSet.mp hi
        have h1 := pathInnerCard_ge_of_even_of_missing_terminal hU (hpos i) hev (Or.inr ht)
        obtain ⟨m, hm⟩ := hev; have := hpos i; omega
      have hsum_ge : melonInnerBase len + (evenPathSet len).card ≤
          ∑ i : Fin k, pathInnerCard len U i := by
        rw [melonInnerBase, ← evenPathSet_union_oddPathSet len,
          Finset.sum_union (evenPathSet_disjoint_oddPathSet len),
          Finset.sum_union (evenPathSet_disjoint_oddPathSet len)]
        have h1 : ∑ i ∈ evenPathSet len, ((len i - 1) / 2 + 1) ≤
            ∑ i ∈ evenPathSet len, pathInnerCard len U i := Finset.sum_le_sum hge_even
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
        have h2 : ∑ i ∈ oddPathSet len, (len i - 1) / 2 ≤
            ∑ i ∈ oddPathSet len, pathInnerCard len U i :=
          Finset.sum_le_sum fun i _ ↦ pathInnerCard_ge_half hU i
        omega
      refine ⟨by omega, fun heq ↦ by omega⟩
    · have hnc : U.ncard = 1 + ∑ i : Fin k, pathInnerCard len U i := by
        rw [ncard_melonVert_eq, terminalCard_of_notMem_mem hs ht]
      have hge_even : ∀ i ∈ evenPathSet len, (len i - 1) / 2 + 1 ≤ pathInnerCard len U i := by
        intro i hi
        have hev : Even (len i) := mem_evenPathSet.mp hi
        have h1 := pathInnerCard_ge_of_even_of_missing_terminal hU (hpos i) hev (Or.inl hs)
        obtain ⟨m, hm⟩ := hev; have := hpos i; omega
      have hsum_ge : melonInnerBase len + (evenPathSet len).card ≤
          ∑ i : Fin k, pathInnerCard len U i := by
        rw [melonInnerBase, ← evenPathSet_union_oddPathSet len,
          Finset.sum_union (evenPathSet_disjoint_oddPathSet len),
          Finset.sum_union (evenPathSet_disjoint_oddPathSet len)]
        have h1 : ∑ i ∈ evenPathSet len, ((len i - 1) / 2 + 1) ≤
            ∑ i ∈ evenPathSet len, pathInnerCard len U i := Finset.sum_le_sum hge_even
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
        have h2 : ∑ i ∈ oddPathSet len, (len i - 1) / 2 ≤
            ∑ i ∈ oddPathSet len, pathInnerCard len U i :=
          Finset.sum_le_sum fun i _ ↦ pathInnerCard_ge_half hU i
        omega
      refine ⟨by omega, fun heq ↦ by omega⟩
    · have hnc : U.ncard = ∑ i : Fin k, pathInnerCard len U i := by
        rw [ncard_melonVert_eq, terminalCard_of_notMem_notMem hs ht]; omega
      have hge_all : ∀ i : Fin k, (len i - 1) / 2 + 1 ≤ pathInnerCard len U i := by
        intro i
        rcases Nat.even_or_odd (len i) with hev | hodd
        · have h1 := pathInnerCard_ge_of_even_of_missing_terminal hU (hpos i) hev (Or.inl hs)
          obtain ⟨m, hm⟩ := hev; have := hpos i; omega
        · exact pathInnerCard_ge_of_odd_of_missing_both hU hodd hs ht
      have hsum_ge : melonInnerBase len + k ≤ ∑ i : Fin k, pathInnerCard len U i := by
        have h1 : ∑ i : Fin k, ((len i - 1) / 2 + 1) ≤ ∑ i : Fin k, pathInnerCard len U i :=
          Finset.sum_le_sum fun i _ ↦ hge_all i
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one] at h1
        exact h1
      refine ⟨by omega, fun heq ↦ by omega⟩
  have hvc_eq : (melonGraph len).vertexCoverNum = ((2 + melonInnerBase len : ℕ) : ℕ∞) := by
    refine le_antisymm ?_ ?_
    · calc
        (melonGraph len).vertexCoverNum ≤ U₀.encard := hU₀_vc.vertexCoverNum_le
        _ = (U₀.ncard : ℕ∞) := (Set.toFinite U₀).cast_ncard_eq.symm
        _ = ((2 + melonInnerBase len : ℕ) : ℕ∞) := by rw [hU₀_card]
    · obtain ⟨S, hScard, hSvc⟩ := (melonGraph len).vertexCoverNum_exists
      rw [← hScard, ← (Set.toFinite S).cast_ncard_eq]
      exact_mod_cast (hlower S hSvc).1
  refine ⟨hvc_eq, fun U hU hUenc ↦ ?_⟩
  have hUcard : U.ncard = 2 + melonInnerBase len := by
    have h1 : (U.ncard : ℕ∞) = ((2 + melonInnerBase len : ℕ) : ℕ∞) := by
      rw [(Set.toFinite U).cast_ncard_eq, hUenc]
    exact Nat.cast_injective h1
  exact (hlower U hU).2 hUcard

end PathVertexCoverBounds

end

end Papers.arxiv_2504_04897
