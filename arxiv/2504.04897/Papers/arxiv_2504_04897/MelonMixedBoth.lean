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

public import Papers.arxiv_2504_04897.MelonOddEven

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Odd-Pair Swaps and Mixed Melon Graphs with `|P_e| ≥ 2` and `|P_o| ≥ 2`

This module formalizes:
1. The shared lower bound `melonGraph_vc_add_one_le_evc_of_two_le_even`: whenever a `k`-melon
   graph (`k ≥ 3`) has at least two even paths, `evc(G) ≥ vc(G) + 1`.
2. The reusable odd-pair swap lemma `oddPair_defend_swap` and **Lemma `le:ciclo_dispari`**
   (`oddTwoMelon_defend_swap`) for swapping an `s`-path and a `t`-path.
3. **Theorem `lem:mixedmelonboth`** (`mixedMelon_both_evc_eq_vc_add_one`): for any mixed `k`-melon
   graph (`k ≥ 4`) with `|P_e| ≥ 2` and `|P_o| ≥ 2`, `evc(G) = vc(G) + 1` with explicit minimum
   eternal vertex cover class `mixedBothClass`.
-/

namespace Papers.arxiv_2504_04897

public section

section LowerBoundTwoEven

/-- For any simple `k`-melon graph (`k ≥ 3`) with at least two even paths, every minimum vertex
cover contains `source` and `sink` and makes every even path internal; hence
`evc(G) ≥ vc(G) + 1`. -/
theorem melonGraph_vc_add_one_le_evc_of_two_le_even {k : ℕ} (hk : 3 ≤ k) {len : Fin k → ℕ}
    (hsimple : IsSimpleMelonLengths len) (he2 : 2 ≤ (evenPathSet len).card) :
    (melonGraph len).vertexCoverNum + 1 ≤ eternalVertexCoverNum (melonGraph len) := by
  obtain ⟨hvc_eq, hmin_char⟩ := melonGraph_vc_of_two_le_even hk hsimple.1 he2
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (evenPathSet len).card)
  have hev₀ : Even (len i₀) := mem_evenPathSet.mp hi₀
  have hpos₀ : 1 ≤ len i₀ := hsimple.1 i₀
  have hlt₀ : 0 < len i₀ - 1 := by obtain ⟨m, hm⟩ := hev₀; omega
  let v₀ : MelonVert len := .inner i₀ ⟨0, hlt₀⟩
  have hadj₀ : (melonGraph len).Adj .sink v₀ :=
    (melonGraph_adj_sink_inner len i₀ ⟨0, hlt₀⟩).mpr rfl
  refine vertexCoverNum_add_one_le_eternalVertexCoverNum_of_fixed_edge hadj₀ (fun U hU hUcard ↦ ?_)
  rw [hvc_eq] at hUcard
  have hint₀ : IsInternalPath len U i₀ := (hmin_char U hU hUcard).2.2 i₀ hi₀
  intro hv₀
  have : Odd (0 : ℕ) := (hint₀.2.2.2 ⟨0, hlt₀⟩).mp hv₀
  exact Nat.not_odd_zero this

end LowerBoundTwoEven

section OddPairSwap

/-- Upward shift on two distinct odd paths `i₁ ≠ i₂`: fixes `source` and `sink`, shifts inner
guards of `i₁` (`s`-path → `t`-path) toward `source`, shifts inner guards of `i₂` (`t`-path →
`s`-path) toward `sink`, and fixes all other paths. -/
private def oddPairUpFun {k : ℕ} {len : Fin k → ℕ} {i₁ i₂ : Fin k} :
    MelonVert len → MelonVert len
  | .source => .source
  | .sink => .sink
  | .inner i j =>
    if _ : i = i₁ then
      if hj : j.1 + 1 < len i - 1 then .inner i ⟨j.1 + 1, hj⟩ else .source
    else if _ : i = i₂ then
      if _ : j.1 = 0 then .sink else .inner i ⟨j.1 - 1, by omega⟩
    else .inner i j

/-- Inverse of `oddPairUpFun` (swapping the roles of `i₁` and `i₂`). -/
private def oddPairUpInv {k : ℕ} {len : Fin k → ℕ} {i₁ i₂ : Fin k} :
    MelonVert len → MelonVert len
  | .source => .source
  | .sink => .sink
  | .inner i j =>
    if _ : i = i₁ then
      if _ : j.1 = 0 then .sink else .inner i ⟨j.1 - 1, by omega⟩
    else if _ : i = i₂ then
      if hj : j.1 + 1 < len i - 1 then .inner i ⟨j.1 + 1, hj⟩ else .source
    else .inner i j

/-- Downward/cycle-rotation shift on two distinct odd paths `i₁ ≠ i₂`: moves guards toward `sink`
on `i₁` (`s`-path → `t`-path) and toward `source` on `i₂` (`t`-path → `s`-path), including paths
of length `1`, fixing all other paths. -/
private def oddPairDownFun {k : ℕ} {len : Fin k → ℕ} {i₁ i₂ : Fin k}
    (ho₁ : Odd (len i₁)) (ho₂ : Odd (len i₂)) :
    MelonVert len → MelonVert len
  | .source =>
    if h1 : len i₁ = 1 then .sink
    else .inner i₁ ⟨len i₁ - 2, by obtain ⟨m, hm⟩ := ho₁; omega⟩
  | .sink =>
    if h2 : len i₂ = 1 then .source
    else .inner i₂ ⟨0, by obtain ⟨m, hm⟩ := ho₂; omega⟩
  | .inner i j =>
    if _ : i = i₁ then
      if _ : j.1 = 0 then .sink else .inner i ⟨j.1 - 1, by omega⟩
    else if _ : i = i₂ then
      if hj : j.1 + 1 < len i - 1 then .inner i ⟨j.1 + 1, hj⟩ else .source
    else .inner i j

/-- Inverse of `oddPairDownFun`. -/
private def oddPairDownInv {k : ℕ} {len : Fin k → ℕ} {i₁ i₂ : Fin k}
    (ho₁ : Odd (len i₁)) (ho₂ : Odd (len i₂)) :
    MelonVert len → MelonVert len
  | .sink =>
    if h1 : len i₁ = 1 then .source
    else .inner i₁ ⟨0, by obtain ⟨m, hm⟩ := ho₁; omega⟩
  | .source =>
    if h2 : len i₂ = 1 then .sink
    else .inner i₂ ⟨len i₂ - 2, by obtain ⟨m, hm⟩ := ho₂; omega⟩
  | .inner i j =>
    if _ : i = i₁ then
      if hj : j.1 + 1 < len i - 1 then .inner i ⟨j.1 + 1, hj⟩ else .source
    else if _ : i = i₂ then
      if _ : j.1 = 0 then .sink else .inner i ⟨j.1 - 1, by omega⟩
    else .inner i j

/-- A bijection `e : U ≃ U'` moving guards along edges of `G` and crossing `v w` witnesses
`Defends G U U' v w`. -/
theorem defends_of_equiv {V : Type*} {G : SimpleGraph V} {U U' : Set V} {v w : V}
    (hadj : G.Adj v w) (e : U ≃ U')
    (hmove : ∀ u : U, (e u).1 = u.1 ∨ G.Adj u.1 (e u).1)
    (hcross : ∃ u : U, (u.1 = v ∧ (e u).1 = w) ∨ (u.1 = w ∧ (e u).1 = v)) :
    Defends G U U' v w := by
  refine ⟨hadj, fun u ↦ (e u).1, ?_, ?_, hmove, hcross⟩
  · intro a b hab
    exact e.injective (Subtype.ext hab)
  · ext y
    simp only [Set.mem_range]
    constructor
    · rintro ⟨u, rfl⟩; exact (e u).2
    · intro hy; exact ⟨e.symm ⟨y, hy⟩, by simp⟩

/-- **Reusable Odd-Pair Swap Lemma**: inside any `k`-melon graph, suppose `i₁ ≠ i₂` are two
distinct odd paths, `i₁` is an `s`-path and `i₂` is a `t`-path w.r.t. `U`, `i₁` is a `t`-path and
`i₂` is an `s`-path w.r.t. `U'`, and `U`, `U'` agree on all inner vertices of paths `i ∉ {i₁, i₂}`.
Then every edge belonging to path `i₁` or path `i₂` can be defended by shifting `U` to `U'`. -/
theorem oddPair_defend_swap {k : ℕ} {len : Fin k → ℕ} {U U' : Set (MelonVert len)}
    {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂)
    (h1U : IsSPath len U i₁) (h2U : IsTPath len U i₂)
    (h1U' : IsTPath len U' i₁) (h2U' : IsSPath len U' i₂)
    (hother : ∀ i : Fin k, i ≠ i₁ → i ≠ i₂ → ∀ j : Fin (len i - 1),
      .inner i j ∈ U ↔ .inner i j ∈ U')
    {u v : MelonVert len} (hadj : (melonGraph len).Adj u v)
    (hon : (∃ j : Fin (len i₁ - 1), u = .inner i₁ j ∨ v = .inner i₁ j) ∨
           (∃ j : Fin (len i₂ - 1), u = .inner i₂ j ∨ v = .inner i₂ j) ∨
           ((u = .sink ∧ v = .source ∨ u = .source ∧ v = .sink) ∧
             (len i₁ = 1 ∨ len i₂ = 1))) :
    Defends (melonGraph len) U U' u v := by
  have ho₁ : Odd (len i₁) := h1U.1
  have ho₂ : Odd (len i₂) := h2U.1
  -- Build the upward bijection `eUp : U ≃ U'`.
  have hUp_mem : ∀ x ∈ U, oddPairUpFun (i₁ := i₁) (i₂ := i₂) x ∈ U' := by
    intro x hx
    cases x with
    | source => exact h2U'.2.1
    | sink => exact h1U'.2.1
    | inner i j =>
      dsimp [oddPairUpFun]
      by_cases hi1 : i = i₁
      · subst hi1
        have hev_j : Even j.1 := (h1U.2.2 j).mp hx
        obtain ⟨m, hm⟩ := ho₁; obtain ⟨q, hq⟩ := hev_j
        have hlt : j.1 + 1 < len i - 1 := by omega
        simp only [↓reduceDIte, hlt]
        exact (h1U'.2.2 _).mpr ⟨q, by dsimp; omega⟩
      · by_cases hi2 : i = i₂
        · subst hi2
          have hodd_j : Odd j.1 := (h2U.2.2 j).mp hx
          obtain ⟨q, hq⟩ := hodd_j
          have hne0 : j.1 ≠ 0 := by omega
          simp only [hi1, hne0]
          exact (h2U'.2.2 _).mpr ⟨q, by dsimp; omega⟩
        · simp only [hi1, hi2]
          exact (hother i hi1 hi2 j).mp hx
  have hUpInv_mem : ∀ y ∈ U', oddPairUpInv (i₁ := i₁) (i₂ := i₂) y ∈ U := by
    intro y hy
    cases y with
    | source => exact h1U.2.1
    | sink => exact h2U.2.1
    | inner i j =>
      dsimp [oddPairUpInv]
      by_cases hi1 : i = i₁
      · subst hi1
        have hodd_j : Odd j.1 := (h1U'.2.2 j).mp hy
        obtain ⟨q, hq⟩ := hodd_j
        have hne0 : j.1 ≠ 0 := by omega
        simp only [hne0]
        exact (h1U.2.2 _).mpr ⟨q, by dsimp; omega⟩
      · by_cases hi2 : i = i₂
        · subst hi2
          have hev_j : Even j.1 := (h2U'.2.2 j).mp hy
          obtain ⟨m, hm⟩ := ho₂; obtain ⟨q, hq⟩ := hev_j
          have hlt : j.1 + 1 < len i - 1 := by omega
          simp only [hi1, ↓reduceDIte, hlt]
          exact (h2U.2.2 _).mpr ⟨q, by dsimp; omega⟩
        · simp only [hi1, hi2]
          exact (hother i hi1 hi2 j).mpr hy
  let eUp : U ≃ U' :=
    { toFun := fun x ↦ ⟨oddPairUpFun (i₁ := i₁) (i₂ := i₂) x.1, hUp_mem x.1 x.2⟩
      invFun := fun y ↦ ⟨oddPairUpInv (i₁ := i₁) (i₂ := i₂) y.1, hUpInv_mem y.1 y.2⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        cases x with
        | source => rfl
        | sink => rfl
        | inner i j =>
          by_cases hi1 : i = i₁
          · subst hi1
            have hev_j : Even j.1 := (h1U.2.2 j).mp hx
            obtain ⟨m, hm⟩ := ho₁; obtain ⟨q, hq⟩ := hev_j
            have hlt : j.1 + 1 < len i - 1 := by omega
            simp only [oddPairUpFun, oddPairUpInv, ↓reduceDIte, hlt, Nat.add_eq_zero_iff,
              one_ne_zero, and_false]
            exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
          · by_cases hi2 : i = i₂
            · subst hi2
              have hodd_j : Odd j.1 := (h2U.2.2 j).mp hx
              obtain ⟨m, hm⟩ := ho₂; obtain ⟨q, hq⟩ := hodd_j
              have hne0 : j.1 ≠ 0 := by omega
              have hlt : j.1 - 1 + 1 < len i - 1 := by omega
              simp only [oddPairUpFun, oddPairUpInv, hi1, ↓reduceDIte, hne0, hlt]
              exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
            · simp [oddPairUpFun, oddPairUpInv, hi1, hi2]
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
        cases y with
        | source => rfl
        | sink => rfl
        | inner i j =>
          by_cases hi1 : i = i₁
          · subst hi1
            have hodd_j : Odd j.1 := (h1U'.2.2 j).mp hy
            obtain ⟨m, hm⟩ := ho₁; obtain ⟨q, hq⟩ := hodd_j
            have hne0 : j.1 ≠ 0 := by omega
            have hlt : j.1 - 1 + 1 < len i - 1 := by omega
            simp only [oddPairUpFun, oddPairUpInv, ↓reduceDIte, hne0, hlt]
            exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
          · by_cases hi2 : i = i₂
            · subst hi2
              have hev_j : Even j.1 := (h2U'.2.2 j).mp hy
              obtain ⟨m, hm⟩ := ho₂; obtain ⟨q, hq⟩ := hev_j
              have hlt : j.1 + 1 < len i - 1 := by omega
              simp only [oddPairUpFun, oddPairUpInv, hi1, ↓reduceDIte, hlt, Nat.add_eq_zero_iff,
                one_ne_zero, and_false]
              exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
            · simp [oddPairUpFun, oddPairUpInv, hi1, hi2] }
  have heUp_val (x : U) : (eUp x).1 = oddPairUpFun (i₁ := i₁) (i₂ := i₂) x.1 := rfl
  have hUp_move : ∀ x : U, (eUp x).1 = x.1 ∨ (melonGraph len).Adj x.1 (eUp x).1 := by
    rintro ⟨x, hx⟩
    rw [heUp_val]
    cases x with
    | source => exact Or.inl rfl
    | sink => exact Or.inl rfl
    | inner i j =>
      dsimp only [oddPairUpFun]
      by_cases hi1 : i = i₁
      · subst hi1
        have hev_j : Even j.1 := (h1U.2.2 j).mp hx
        obtain ⟨m, hm⟩ := ho₁; obtain ⟨q, hq⟩ := hev_j
        have hlt : j.1 + 1 < len i - 1 := by omega
        simp only [↓reduceDIte, hlt]
        exact Or.inr ((melonGraph_adj_inner_inner len i i _ _).mpr ⟨rfl, Or.inl rfl⟩)
      · by_cases hi2 : i = i₂
        · subst hi2
          have hodd_j : Odd j.1 := (h2U.2.2 j).mp hx
          obtain ⟨q, hq⟩ := hodd_j
          have hne0 : j.1 ≠ 0 := by omega
          simp only [hi1, ↓reduceDIte, hne0]
          exact Or.inr ((melonGraph_adj_inner_inner len i i _ _).mpr
            ⟨rfl, Or.inr (by dsimp; omega)⟩)
        · simp only [hi1, hi2, ↓reduceDIte]; exact Or.inl trivial
  -- Build the downward/rotation bijection `eDown : U ≃ U'`.
  have hDown_mem : ∀ x ∈ U, oddPairDownFun (i₁ := i₁) (i₂ := i₂) ho₁ ho₂ x ∈ U' := by
    intro x hx
    cases x with
    | source =>
      dsimp [oddPairDownFun]
      split_ifs with h1
      · exact h1U'.2.1
      · obtain ⟨m, hm⟩ := ho₁
        exact (h1U'.2.2 _).mpr ⟨m - 1, by dsimp; omega⟩
    | sink =>
      dsimp [oddPairDownFun]
      split_ifs with h2
      · exact h2U'.2.1
      · exact (h2U'.2.2 _).mpr ⟨0, rfl⟩
    | inner i j =>
      dsimp [oddPairDownFun]
      by_cases hi1 : i = i₁
      · subst hi1
        have hev_j : Even j.1 := (h1U.2.2 j).mp hx
        by_cases h0 : j.1 = 0
        · simp only [h0]; exact h1U'.2.1
        · simp only [h0]
          obtain ⟨q, hq⟩ := hev_j
          exact (h1U'.2.2 _).mpr ⟨q - 1, by dsimp; omega⟩
      · by_cases hi2 : i = i₂
        · subst hi2
          have hodd_j : Odd j.1 := (h2U.2.2 j).mp hx
          simp only [hi1]
          by_cases hlt : j.1 + 1 < len i - 1
          · simp only [hlt, ↓reduceDIte]
            obtain ⟨q, hq⟩ := hodd_j
            exact (h2U'.2.2 _).mpr ⟨q + 1, by dsimp; omega⟩
          · simp only [hlt, ↓reduceDIte]; exact h2U'.2.1
        · simp only [hi1, hi2]
          exact (hother i hi1 hi2 j).mp hx
  have hDownInv_mem : ∀ y ∈ U', oddPairDownInv (i₁ := i₁) (i₂ := i₂) ho₁ ho₂ y ∈ U := by
    intro y hy
    cases y with
    | sink =>
      dsimp [oddPairDownInv]
      split_ifs with h1
      · exact h1U.2.1
      · exact (h1U.2.2 _).mpr ⟨0, rfl⟩
    | source =>
      dsimp [oddPairDownInv]
      split_ifs with h2
      · exact h2U.2.1
      · obtain ⟨m, hm⟩ := ho₂
        exact (h2U.2.2 _).mpr ⟨m - 1, by dsimp; omega⟩
    | inner i j =>
      dsimp [oddPairDownInv]
      by_cases hi1 : i = i₁
      · subst hi1
        have hodd_j : Odd j.1 := (h1U'.2.2 j).mp hy
        by_cases hlt : j.1 + 1 < len i - 1
        · simp only [hlt, ↓reduceDIte]
          obtain ⟨q, hq⟩ := hodd_j
          exact (h1U.2.2 _).mpr ⟨q + 1, by dsimp; omega⟩
        · simp only [hlt, ↓reduceDIte]; exact h1U.2.1
      · by_cases hi2 : i = i₂
        · subst hi2
          have hev_j : Even j.1 := (h2U'.2.2 j).mp hy
          simp only [hi1]
          by_cases h0 : j.1 = 0
          · simp only [h0]; exact h2U.2.1
          · simp only [h0]
            obtain ⟨q, hq⟩ := hev_j
            exact (h2U.2.2 _).mpr ⟨q - 1, by dsimp; omega⟩
        · simp only [hi1, hi2]
          exact (hother i hi1 hi2 j).mpr hy
  let eDown : U ≃ U' :=
    { toFun := fun x ↦ ⟨oddPairDownFun (i₁ := i₁) (i₂ := i₂) ho₁ ho₂ x.1, hDown_mem x.1 x.2⟩
      invFun := fun y ↦ ⟨oddPairDownInv (i₁ := i₁) (i₂ := i₂) ho₁ ho₂ y.1, hDownInv_mem y.1 y.2⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        cases x with
        | source =>
          dsimp [oddPairDownFun]
          split_ifs with h1
          · simp [oddPairDownInv, h1]
          · obtain ⟨m, hm⟩ := ho₁
            have hnot : ¬ (len i₁ - 2 + 1 < len i₁ - 1) := by omega
            simp [oddPairDownInv, hnot]
        | sink =>
          dsimp [oddPairDownFun]
          split_ifs with h2
          · simp [oddPairDownInv, h2]
          · simp [oddPairDownInv, hne.symm]
        | inner i j =>
          by_cases hi1 : i = i₁
          · subst hi1
            have hne1 : len i ≠ 1 := by have := j.isLt; omega
            by_cases h0 : j.1 = 0
            · simp only [oddPairDownFun, oddPairDownInv, ↓reduceDIte, h0, hne1]
              exact congrArg (MelonVert.inner i) (Fin.ext h0.symm)
            · have hlt : j.1 - 1 + 1 < len i - 1 := by omega
              simp only [oddPairDownFun, oddPairDownInv, ↓reduceDIte, h0, hlt]
              exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
          · by_cases hi2 : i = i₂
            · subst hi2
              have hne2 : len i ≠ 1 := by have := j.isLt; omega
              by_cases hlt : j.1 + 1 < len i - 1
              · simp only [oddPairDownFun, oddPairDownInv, hi1, ↓reduceDIte, hlt,
                  Nat.add_eq_zero_iff, one_ne_zero, and_false]
                exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
              · simp only [oddPairDownFun, oddPairDownInv, hi1, ↓reduceDIte, hlt, hne2]
                exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
            · simp [oddPairDownFun, oddPairDownInv, hi1, hi2]
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
        cases y with
        | sink =>
          dsimp [oddPairDownInv]
          split_ifs with h1
          · simp [oddPairDownFun, h1]
          · simp [oddPairDownFun]
        | source =>
          dsimp [oddPairDownInv]
          split_ifs with h2
          · simp [oddPairDownFun, h2]
          · obtain ⟨m, hm⟩ := ho₂
            have hnot : ¬ (len i₂ - 2 + 1 < len i₂ - 1) := by omega
            simp [oddPairDownFun, hne.symm, hnot]
        | inner i j =>
          by_cases hi1 : i = i₁
          · subst hi1
            have hne1 : len i ≠ 1 := by have := j.isLt; omega
            by_cases hlt : j.1 + 1 < len i - 1
            · simp only [oddPairDownFun, oddPairDownInv, ↓reduceDIte, hlt,
                Nat.add_eq_zero_iff, one_ne_zero, and_false]
              exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
            · simp only [oddPairDownFun, oddPairDownInv, ↓reduceDIte, hlt, hne1]
              exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
          · by_cases hi2 : i = i₂
            · subst hi2
              have hne2 : len i ≠ 1 := by have := j.isLt; omega
              by_cases h0 : j.1 = 0
              · simp only [oddPairDownFun, oddPairDownInv, hi1, ↓reduceDIte, h0, hne2]
                exact congrArg (MelonVert.inner i) (Fin.ext h0.symm)
              · have hlt : j.1 - 1 + 1 < len i - 1 := by omega
                simp only [oddPairDownFun, oddPairDownInv, hi1, ↓reduceDIte, h0, hlt]
                exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
            · simp [oddPairDownFun, oddPairDownInv, hi1, hi2] }
  have heDown_val (x : U) :
      (eDown x).1 = oddPairDownFun (i₁ := i₁) (i₂ := i₂) ho₁ ho₂ x.1 := rfl
  have hDown_move : ∀ x : U, (eDown x).1 = x.1 ∨ (melonGraph len).Adj x.1 (eDown x).1 := by
    rintro ⟨x, hx⟩
    rw [heDown_val]
    cases x with
    | source =>
      dsimp only [oddPairDownFun]
      split_ifs with h1
      · exact Or.inr ((melonGraph_adj_sink_source len).mpr ⟨i₁, h1⟩).symm
      · obtain ⟨m, hm⟩ := ho₁
        exact Or.inr ((melonGraph_adj_source_inner len i₁ _).mpr (by dsimp; omega))
    | sink =>
      dsimp only [oddPairDownFun]
      split_ifs with h2
      · exact Or.inr ((melonGraph_adj_sink_source len).mpr ⟨i₂, h2⟩)
      · exact Or.inr ((melonGraph_adj_sink_inner len i₂ _).mpr rfl)
    | inner i j =>
      dsimp only [oddPairDownFun]
      by_cases hi1 : i = i₁
      · subst hi1
        by_cases h0 : j.1 = 0
        · simp only [↓reduceDIte, h0]
          exact Or.inr ((melonGraph_adj_sink_inner len i j).mpr h0).symm
        · simp only [↓reduceDIte, h0]
          exact Or.inr ((melonGraph_adj_inner_inner len i i _ _).mpr
            ⟨rfl, Or.inr (by dsimp; omega)⟩)
      · by_cases hi2 : i = i₂
        · subst hi2
          simp only [hi1, ↓reduceDIte]
          by_cases hlt : j.1 + 1 < len i - 1
          · simp only [hlt, ↓reduceDIte]
            exact Or.inr ((melonGraph_adj_inner_inner len i i _ _).mpr ⟨rfl, Or.inl rfl⟩)
          · simp only [hlt, ↓reduceDIte]
            exact Or.inr ((melonGraph_adj_source_inner len i j).mpr (by omega)).symm
        · simp only [hi1, hi2, ↓reduceDIte]; exact Or.inl trivial
  -- Verify every edge on path `i₁` or path `i₂` is crossed by `eUp` or `eDown`.
  have defend_inner_path1 : ∀ j : Fin (len i₁ - 1), ∀ w : MelonVert len,
      (melonGraph len).Adj (.inner i₁ j) w → Defends (melonGraph len) U U' (.inner i₁ j) w := by
    intro j w h
    have hne1 : len i₁ ≠ 1 := by have := j.isLt; omega
    cases w with
    | sink =>
      have hj0 := (melonGraph_adj_sink_inner len i₁ j).mp h.symm
      have hj_mem : MelonVert.inner i₁ j ∈ U := (h1U.2.2 j).mpr ⟨0, by omega⟩
      refine defends_of_equiv h eDown hDown_move ⟨⟨.inner i₁ j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩
      rw [heDown_val]
      simp [oddPairDownFun, hj0]
    | source =>
      have hjL := (melonGraph_adj_source_inner len i₁ j).mp h.symm
      refine defends_of_equiv h eDown hDown_move ⟨⟨.source, h1U.2.1⟩, Or.inr ⟨rfl, ?_⟩⟩
      rw [heDown_val]
      simp only [oddPairDownFun, hne1, ↓reduceDIte]
      exact congrArg (MelonVert.inner i₁) (Fin.ext (by dsimp; omega))
    | inner i' j' =>
      obtain ⟨rfl, hstep | hstep⟩ := (melonGraph_adj_inner_inner len i₁ i' j j').mp h
      · rcases Nat.even_or_odd j.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hj_mem : MelonVert.inner i₁ j ∈ U := (h1U.2.2 j).mpr ⟨q, hq⟩
          have hlt : j.1 + 1 < len i₁ - 1 := by omega
          refine defends_of_equiv h eUp hUp_move ⟨⟨.inner i₁ j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩
          rw [heUp_val]
          simp only [oddPairUpFun, ↓reduceDIte, hlt]
          exact congrArg (MelonVert.inner i₁) (Fin.ext hstep)
        · have hj'_mem : MelonVert.inner i₁ j' ∈ U := (h1U.2.2 j').mpr ⟨q + 1, by omega⟩
          have hne0 : j'.1 ≠ 0 := by omega
          refine defends_of_equiv h eDown hDown_move ⟨⟨.inner i₁ j', hj'_mem⟩, Or.inr ⟨rfl, ?_⟩⟩
          rw [heDown_val]
          simp only [oddPairDownFun, ↓reduceDIte, hne0]
          exact congrArg (MelonVert.inner i₁) (Fin.ext (by dsimp; omega))
      · rcases Nat.even_or_odd j.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hj_mem : MelonVert.inner i₁ j ∈ U := (h1U.2.2 j).mpr ⟨q, hq⟩
          have hne0 : j.1 ≠ 0 := by omega
          refine defends_of_equiv h eDown hDown_move ⟨⟨.inner i₁ j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩
          rw [heDown_val]
          simp only [oddPairDownFun, ↓reduceDIte, hne0]
          exact congrArg (MelonVert.inner i₁) (Fin.ext (by dsimp; omega))
        · have hj'_mem : MelonVert.inner i₁ j' ∈ U := (h1U.2.2 j').mpr ⟨q, by omega⟩
          have hlt : j'.1 + 1 < len i₁ - 1 := by omega
          refine defends_of_equiv h eUp hUp_move ⟨⟨.inner i₁ j', hj'_mem⟩, Or.inr ⟨rfl, ?_⟩⟩
          rw [heUp_val]
          simp only [oddPairUpFun, ↓reduceDIte, hlt]
          exact congrArg (MelonVert.inner i₁) (Fin.ext hstep)
  have defend_inner_path2 : ∀ j : Fin (len i₂ - 1), ∀ w : MelonVert len,
      (melonGraph len).Adj (.inner i₂ j) w → Defends (melonGraph len) U U' (.inner i₂ j) w := by
    intro j w h
    have hne2 : len i₂ ≠ 1 := by have := j.isLt; omega
    cases w with
    | sink =>
      have hj0 := (melonGraph_adj_sink_inner len i₂ j).mp h.symm
      refine defends_of_equiv h eDown hDown_move ⟨⟨.sink, h2U.2.1⟩, Or.inr ⟨rfl, ?_⟩⟩
      rw [heDown_val]
      simp only [oddPairDownFun, hne2, ↓reduceDIte]
      exact congrArg (MelonVert.inner i₂) (Fin.ext hj0.symm)
    | source =>
      have hjL := (melonGraph_adj_source_inner len i₂ j).mp h.symm
      obtain ⟨m, hm⟩ := ho₂
      have hj_mem : MelonVert.inner i₂ j ∈ U := (h2U.2.2 j).mpr ⟨m - 1, by omega⟩
      have hnot : ¬ (j.1 + 1 < len i₂ - 1) := by omega
      refine defends_of_equiv h eDown hDown_move ⟨⟨.inner i₂ j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩
      rw [heDown_val]
      simp [oddPairDownFun, hne.symm, hnot]
    | inner i' j' =>
      obtain ⟨rfl, hstep | hstep⟩ := (melonGraph_adj_inner_inner len i₂ i' j j').mp h
      · rcases Nat.even_or_odd j.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hj'_mem : MelonVert.inner i₂ j' ∈ U := (h2U.2.2 j').mpr ⟨q, by omega⟩
          have hne0 : j'.1 ≠ 0 := by omega
          refine defends_of_equiv h eUp hUp_move ⟨⟨.inner i₂ j', hj'_mem⟩, Or.inr ⟨rfl, ?_⟩⟩
          rw [heUp_val]
          simp only [oddPairUpFun, hne.symm, ↓reduceDIte, hne0]
          exact congrArg (MelonVert.inner i₂) (Fin.ext (by dsimp; omega))
        · have hj_mem : MelonVert.inner i₂ j ∈ U := (h2U.2.2 j).mpr ⟨q, hq⟩
          have hlt : j.1 + 1 < len i₂ - 1 := by omega
          refine defends_of_equiv h eDown hDown_move ⟨⟨.inner i₂ j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩
          rw [heDown_val]
          simp only [oddPairDownFun, hne.symm, ↓reduceDIte, hlt]
          exact congrArg (MelonVert.inner i₂) (Fin.ext hstep)
      · rcases Nat.even_or_odd j.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hj'_mem : MelonVert.inner i₂ j' ∈ U := (h2U.2.2 j').mpr ⟨q - 1, by omega⟩
          have hlt : j'.1 + 1 < len i₂ - 1 := by omega
          refine defends_of_equiv h eDown hDown_move ⟨⟨.inner i₂ j', hj'_mem⟩, Or.inr ⟨rfl, ?_⟩⟩
          rw [heDown_val]
          simp only [oddPairDownFun, hne.symm, ↓reduceDIte, hlt]
          exact congrArg (MelonVert.inner i₂) (Fin.ext hstep)
        · have hj_mem : MelonVert.inner i₂ j ∈ U := (h2U.2.2 j).mpr ⟨q, hq⟩
          have hne0 : j.1 ≠ 0 := by omega
          refine defends_of_equiv h eUp hUp_move ⟨⟨.inner i₂ j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩
          rw [heUp_val]
          simp only [oddPairUpFun, hne.symm, ↓reduceDIte, hne0]
          exact congrArg (MelonVert.inner i₂) (Fin.ext (by dsimp; omega))
  rcases hon with ⟨j, rfl | rfl⟩ | ⟨j, rfl | rfl⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h1 | h2⟩
  · exact defend_inner_path1 j v hadj
  · exact (defend_inner_path1 j u hadj.symm).symm
  · exact defend_inner_path2 j v hadj
  · exact (defend_inner_path2 j u hadj.symm).symm
  · refine defends_of_equiv hadj eDown hDown_move ⟨⟨.source, h1U.2.1⟩, Or.inr ⟨rfl, ?_⟩⟩
    rw [heDown_val]; simp [oddPairDownFun, h1]
  · refine defends_of_equiv hadj eDown hDown_move ⟨⟨.sink, h2U.2.1⟩, Or.inl ⟨rfl, ?_⟩⟩
    rw [heDown_val]; simp [oddPairDownFun, h2]
  · refine defends_of_equiv hadj eDown hDown_move ⟨⟨.source, h1U.2.1⟩, Or.inl ⟨rfl, ?_⟩⟩
    rw [heDown_val]; simp [oddPairDownFun, h1]
  · refine defends_of_equiv hadj eDown hDown_move ⟨⟨.sink, h2U.2.1⟩, Or.inr ⟨rfl, ?_⟩⟩
    rw [heDown_val]; simp [oddPairDownFun, h2]

/-- **Lemma `le:ciclo_dispari`**: in an odd `2`-melon graph with paths `P` (`0`) and `P'` (`1`),
if `P` is an `s`-path and `P'` is a `t`-path w.r.t. `U`, and `P` is a `t`-path and `P'` is an
`s`-path w.r.t. `U'`, then every edge of `G` (in particular every single-guarded edge) can be
defended by shifting `U` to `U'` and vice versa. -/
theorem oddTwoMelon_defend_swap {len : Fin 2 → ℕ} {U U' : Set (MelonVert len)}
    (h0U : IsSPath len U 0) (h1U : IsTPath len U 1)
    (h0U' : IsTPath len U' 0) (h1U' : IsSPath len U' 1)
    {u v : MelonVert len} (hadj : (melonGraph len).Adj u v) :
    Defends (melonGraph len) U U' u v ∧ Defends (melonGraph len) U' U u v := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hother : ∀ i : Fin 2, i ≠ 0 → i ≠ 1 → ∀ j : Fin (len i - 1),
      .inner i j ∈ U ↔ .inner i j ∈ U' := fun i hi0 hi1 ↦ by
    fin_cases i
    · exact absurd rfl hi0
    · exact absurd rfl hi1
  have hon : (∃ j : Fin (len 0 - 1), u = .inner 0 j ∨ v = .inner 0 j) ∨
      (∃ j : Fin (len 1 - 1), u = .inner 1 j ∨ v = .inner 1 j) ∨
      ((u = .sink ∧ v = .source ∨ u = .source ∧ v = .sink) ∧ (len 0 = 1 ∨ len 1 = 1)) := by
    cases u with
    | inner i j =>
      fin_cases i
      · exact Or.inl ⟨j, Or.inl rfl⟩
      · exact Or.inr (Or.inl ⟨j, Or.inl rfl⟩)
    | sink =>
      cases v with
      | inner i j =>
        fin_cases i
        · exact Or.inl ⟨j, Or.inr rfl⟩
        · exact Or.inr (Or.inl ⟨j, Or.inr rfl⟩)
      | sink => exact absurd hadj ((melonGraph len).loopless.irrefl _)
      | source =>
        obtain ⟨i, hi⟩ := (melonGraph_adj_sink_source len).mp hadj
        fin_cases i
        · exact Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inl hi⟩)
        · exact Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inr hi⟩)
    | source =>
      cases v with
      | inner i j =>
        fin_cases i
        · exact Or.inl ⟨j, Or.inr rfl⟩
        · exact Or.inr (Or.inl ⟨j, Or.inr rfl⟩)
      | source => exact absurd hadj ((melonGraph len).loopless.irrefl _)
      | sink =>
        obtain ⟨i, hi⟩ := (melonGraph_adj_sink_source len).mp hadj.symm
        fin_cases i
        · exact Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inl hi⟩)
        · exact Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inr hi⟩)
  constructor
  · exact oddPair_defend_swap hne h0U h1U h0U' h1U' hother hadj hon
  · refine oddPair_defend_swap hne.symm h1U' h0U' h1U h0U (fun i hi1 hi0 j ↦
      (hother i hi0 hi1 j).symm) hadj ?_
    rcases hon with h | h | ⟨h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)

end OddPairSwap

section MixedMelonBoth

/-- The configuration `U_{P_e, S_o}` of Section 3.3 for a mixed melon graph with `|P_e| ≥ 2` and
`|P_o| ≥ 2`: `pe` is external, every other even path is internal, every odd path in `So` is an
`s`-path, and every odd path outside `So` is a `t`-path. -/
def mixedBothConfig {k : ℕ} (len : Fin k → ℕ) (pe : Fin k) (So : Finset (Fin k)) :
    Set (MelonVert len) :=
  { v | match v with
        | .source => True
        | .sink => True
        | .inner i j =>
          if Even (len i) then
            if i = pe then Even j.1 else Odd j.1
          else
            if i ∈ So then Even j.1 else Odd j.1 }

/-- The eternal vertex cover class `𝒰 = { U_{P_e, S_o} | P_e ∈ P_e, ∅ ≠ S_o ⊂ P_o }` of
Theorem `lem:mixedmelonboth`. -/
def mixedBothClass {k : ℕ} (len : Fin k → ℕ) : Set (Set (MelonVert len)) :=
  { U | ∃ pe ∈ evenPathSet len, ∃ So : Finset (Fin k),
    So ⊆ oddPathSet len ∧ So.Nonempty ∧ So ≠ oddPathSet len ∧ U = mixedBothConfig len pe So }

private lemma mixedBothConfig_isVertexCover {k : ℕ} {len : Fin k → ℕ}
    (pe : Fin k) (So : Finset (Fin k)) :
    (melonGraph len).IsVertexCover (mixedBothConfig len pe So) := by
  intro u v hadj
  cases u with
  | source => exact Or.inl trivial
  | sink => exact Or.inl trivial
  | inner i j =>
    cases v with
    | source => exact Or.inr trivial
    | sink => exact Or.inr trivial
    | inner i' j' =>
      obtain ⟨rfl, hstep | hstep⟩ := (melonGraph_adj_inner_inner len i i' j j').mp hadj
      · change (if Even (len i) then if i = pe then Even j.1 else Odd j.1
            else if i ∈ So then Even j.1 else Odd j.1) ∨
          (if Even (len i) then if i = pe then Even j'.1 else Odd j'.1
            else if i ∈ So then Even j'.1 else Odd j'.1)
        rcases Nat.even_or_odd j.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hj_ev : Even j.1 := ⟨q, hq⟩
          have hj'_odd : Odd j'.1 := ⟨q, by omega⟩
          split_ifs <;> [exact Or.inl hj_ev; exact Or.inr hj'_odd; exact Or.inl hj_ev;
            exact Or.inr hj'_odd]
        · have hj_odd : Odd j.1 := ⟨q, hq⟩
          have hj'_ev : Even j'.1 := ⟨q + 1, by omega⟩
          split_ifs <;> [exact Or.inr hj'_ev; exact Or.inl hj_odd; exact Or.inr hj'_ev;
            exact Or.inl hj_odd]
      · change (if Even (len i) then if i = pe then Even j.1 else Odd j.1
            else if i ∈ So then Even j.1 else Odd j.1) ∨
          (if Even (len i) then if i = pe then Even j'.1 else Odd j'.1
            else if i ∈ So then Even j'.1 else Odd j'.1)
        rcases Nat.even_or_odd j'.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hj'_ev : Even j'.1 := ⟨q, hq⟩
          have hj_odd : Odd j.1 := ⟨q, by omega⟩
          split_ifs <;> [exact Or.inr hj'_ev; exact Or.inl hj_odd; exact Or.inr hj'_ev;
            exact Or.inl hj_odd]
        · have hj'_odd : Odd j'.1 := ⟨q, hq⟩
          have hj_ev : Even j.1 := ⟨q + 1, by omega⟩
          split_ifs <;> [exact Or.inl hj_ev; exact Or.inr hj'_odd; exact Or.inl hj_ev;
            exact Or.inr hj'_odd]

private lemma mixedBothConfig_card {k : ℕ} {len : Fin k → ℕ}
    (hpos : ∀ i : Fin k, 1 ≤ len i) {pe : Fin k} (hpe : pe ∈ evenPathSet len)
    (So : Finset (Fin k)) :
    (mixedBothConfig len pe So).ncard = 3 + melonInnerBase len := by
  rw [ncard_melonVert_eq]
  have hterm : terminalCard len (mixedBothConfig len pe So) = 2 :=
    terminalCard_of_mem_mem (U := mixedBothConfig len pe So) trivial trivial
  rw [hterm]
  have hpe_ev : Even (len pe) := mem_evenPathSet.mp hpe
  have hpath : ∀ i : Fin k, pathInnerCard len (mixedBothConfig len pe So) i =
      (len i - 1) / 2 + if i = pe then 1 else 0 := by
    intro i
    rcases Nat.even_or_odd (len i) with hev | hodd
    · by_cases hi : i = pe
      · subst hi
        have hext : IsExternalInner len (mixedBothConfig len i So) i :=
          ⟨hev, fun j ↦ by simp [mixedBothConfig, hev]⟩
        rw [pathInnerCard_of_isExternalInner (hpos i) hext]; simp only [↓reduceIte]
        have := hpos i; obtain ⟨m, hm⟩ := hev; omega
      · have hint : IsInternalPath len (mixedBothConfig len pe So) i :=
          ⟨hev, trivial, trivial, fun j ↦ by simp [mixedBothConfig, hev, hi]⟩
        rw [pathInnerCard_of_isInternalPath (hpos i) hint,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hi), Nat.add_zero]
        have := hpos i; obtain ⟨m, hm⟩ := hev; omega
    · have hne : i ≠ pe := fun h ↦ by
        rw [h] at hodd; exact Nat.not_even_iff_odd.mpr hodd hpe_ev
      have hnot_ev : ¬ Even (len i) := Nat.not_even_iff_odd.mpr hodd
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Nat.add_zero]
      by_cases hSo : i ∈ So
      · have hs : IsSPath len (mixedBothConfig len pe So) i :=
          ⟨hodd, trivial, fun j ↦ by simp [mixedBothConfig, hnot_ev, hSo]⟩
        exact pathInnerCard_of_isSPath hs
      · have ht : IsTPath len (mixedBothConfig len pe So) i :=
          ⟨hodd, trivial, fun j ↦ by simp [mixedBothConfig, hnot_ev, hSo]⟩
        exact pathInnerCard_of_isTPath ht
  simp_rw [hpath]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ pe (fun _ ↦ 1),
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ pe) h)]
  rw [melonInnerBase_eq]
  omega

/-- **Theorem `lem:mixedmelonboth`**: for any mixed `k`-melon graph (`k ≥ 4`) with `|P_e| ≥ 2` and
`|P_o| ≥ 2`, `evc(G) = vc(G) + 1`, and `mixedBothClass len` is a minimum eternal vertex cover
class of `G`. -/
theorem mixedMelon_both_evc_eq_vc_add_one {k : ℕ} (hk : 4 ≤ k) {len : Fin k → ℕ}
    (hsimple : IsSimpleMelonLengths len)
    (he2 : 2 ≤ (evenPathSet len).card) (ho2 : 2 ≤ (oddPathSet len).card) :
    eternalVertexCoverNum (melonGraph len) = (melonGraph len).vertexCoverNum + 1 ∧
      IsMinEternalVertexCoverClass (melonGraph len) (mixedBothClass len) := by
  have hk3 : 3 ≤ k := by omega
  have hvc_eq := (melonGraph_vc_of_two_le_even hk3 hsimple.1 he2).1
  have hlb := melonGraph_vc_add_one_le_evc_of_two_le_even hk3 hsimple he2
  obtain ⟨pe₀, hpe₀⟩ := Finset.card_pos.mp (by omega : 0 < (evenPathSet len).card)
  obtain ⟨po₀, hpo₀⟩ := Finset.card_pos.mp (by omega : 0 < (oddPathSet len).card)
  have hSo₀_sub : ({po₀} : Finset (Fin k)) ⊆ oddPathSet len := Finset.singleton_subset_iff.mpr hpo₀
  have hSo₀_ne : ({po₀} : Finset (Fin k)) ≠ oddPathSet len := by
    intro h
    have hc := congrArg Finset.card h
    rw [Finset.card_singleton] at hc
    omega
  have hclass : IsEternalVertexCoverClass (melonGraph len) (mixedBothClass len)
      ((3 + melonInnerBase len : ℕ) : ℕ∞) := by
    refine ⟨⟨mixedBothConfig len pe₀ {po₀}, pe₀, hpe₀, {po₀}, hSo₀_sub,
        Finset.singleton_nonempty po₀, hSo₀_ne, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨pe, hpe, So, _, _, _, rfl⟩
      refine ⟨mixedBothConfig_isVertexCover pe So, ?_⟩
      rw [← (Set.toFinite _).cast_ncard_eq, mixedBothConfig_card hsimple.1 hpe So]
    · rintro _ ⟨pe, hpe, So, hSo_sub, hSo_nonempty, hSo_ne, rfl⟩ u v hadj
      -- Helper: any edge on an even path `i` is defended by swapping `pe` with another even path.
      have defend_even : ∀ i ∈ evenPathSet len,
          (∃ j : Fin (len i - 1), u = .inner i j ∨ v = .inner i j) →
          ∃ U' ∈ mixedBothClass len,
            Defends (melonGraph len) (mixedBothConfig len pe So) U' u v := by
        intro i hi hon_i
        have hpe_ev : Even (len pe) := mem_evenPathSet.mp hpe
        by_cases hipe : i = pe
        · subst hipe
          obtain ⟨i', hi', hne'⟩ := Finset.exists_mem_ne (by omega : 1 < (evenPathSet len).card) i
          have hi'_ev : Even (len i') := mem_evenPathSet.mp hi'
          refine ⟨mixedBothConfig len i' So, ⟨i', hi', So, hSo_sub, hSo_nonempty, hSo_ne, rfl⟩, ?_⟩
          refine evenPair_defend_swap hne' (hsimple.1 i') (hsimple.1 i)
            ⟨hi'_ev, trivial, trivial, fun j ↦ by simp [mixedBothConfig, hi'_ev, hne']⟩
            ⟨⟨hpe_ev, fun j ↦ by simp [mixedBothConfig, hpe_ev]⟩, trivial, trivial⟩
            ⟨⟨hi'_ev, fun j ↦ by simp [mixedBothConfig, hi'_ev]⟩, trivial, trivial⟩
            ⟨hpe_ev, trivial, trivial, fun j ↦ by simp [mixedBothConfig, hpe_ev, hne'.symm]⟩
            (fun r hr1 hr2 j ↦ by simp [mixedBothConfig, hr1, hr2]) hadj (Or.inr hon_i)
        · have hi_ev : Even (len i) := mem_evenPathSet.mp hi
          refine ⟨mixedBothConfig len i So, ⟨i, hi, So, hSo_sub, hSo_nonempty, hSo_ne, rfl⟩, ?_⟩
          refine evenPair_defend_swap hipe (hsimple.1 i) (hsimple.1 pe)
            ⟨hi_ev, trivial, trivial, fun j ↦ by simp [mixedBothConfig, hi_ev, hipe]⟩
            ⟨⟨hpe_ev, fun j ↦ by simp [mixedBothConfig, hpe_ev]⟩, trivial, trivial⟩
            ⟨⟨hi_ev, fun j ↦ by simp [mixedBothConfig, hi_ev]⟩, trivial, trivial⟩
            ⟨hpe_ev, trivial, trivial, fun j ↦ by simp [mixedBothConfig, hpe_ev, Ne.symm hipe]⟩
            (fun r hr1 hr2 j ↦ by simp [mixedBothConfig, hr1, hr2]) hadj (Or.inl hon_i)
      -- Helper: any edge on an odd path `i` is defended by swapping `i` with an opposite odd path.
      have defend_odd : ∀ i ∈ oddPathSet len,
          ((∃ j : Fin (len i - 1), u = .inner i j ∨ v = .inner i j) ∨
            ((u = .sink ∧ v = .source ∨ u = .source ∧ v = .sink) ∧ len i = 1)) →
          ∃ U' ∈ mixedBothClass len,
            Defends (melonGraph len) (mixedBothConfig len pe So) U' u v := by
        intro i hi hon_i
        have hi_odd : Odd (len i) := mem_oddPathSet.mp hi
        have hi_nev : ¬ Even (len i) := Nat.not_even_iff_odd.mpr hi_odd
        by_cases hiSo : i ∈ So
        · -- Pick `i' ∈ oddPathSet len \ So` (exists since `So ⊂ oddPathSet len`).
          have hdiff_ne : (oddPathSet len \ So).Nonempty := by
            rw [Finset.sdiff_nonempty]
            intro hsub
            exact hSo_ne (Finset.Subset.antisymm hSo_sub hsub)
          obtain ⟨i', hi'⟩ := hdiff_ne
          rw [Finset.mem_sdiff] at hi'
          have hi'_odd : Odd (len i') := mem_oddPathSet.mp hi'.1
          have hi'_nev : ¬ Even (len i') := Nat.not_even_iff_odd.mpr hi'_odd
          have hne_ii' : i ≠ i' := fun h ↦ hi'.2 (h ▸ hiSo)
          let So' := insert i' (So.erase i)
          have hSo'_sub : So' ⊆ oddPathSet len := by
            intro r hr
            rcases Finset.mem_insert.mp hr with rfl | hr'
            · exact hi'.1
            · exact hSo_sub (Finset.mem_of_mem_erase hr')
          have hSo'_nonempty : So'.Nonempty := ⟨i', Finset.mem_insert_self _ _⟩
          have hSo'_ne : So' ≠ oddPathSet len := by
            intro h
            have hi_in : i ∈ So' := h.symm ▸ hi
            rcases Finset.mem_insert.mp hi_in with heq | hr'
            · exact hne_ii' heq
            · exact (Finset.mem_erase.mp hr').1 rfl
          have hi_not_So' : i ∉ So' := by
            intro h
            rcases Finset.mem_insert.mp h with heq | hr'
            · exact hne_ii' heq
            · exact (Finset.mem_erase.mp hr').1 rfl
          have hi'_in_So' : i' ∈ So' := Finset.mem_insert_self _ _
          refine ⟨mixedBothConfig len pe So', ⟨pe, hpe, So', hSo'_sub, hSo'_nonempty, hSo'_ne,
            rfl⟩, ?_⟩
          refine oddPair_defend_swap hne_ii'
            ⟨hi_odd, trivial, fun j ↦ by simp [mixedBothConfig, hi_nev, hiSo]⟩
            ⟨hi'_odd, trivial, fun j ↦ by simp [mixedBothConfig, hi'_nev, hi'.2]⟩
            ⟨hi_odd, trivial, fun j ↦ by simp [mixedBothConfig, hi_nev, hi_not_So']⟩
            ⟨hi'_odd, trivial, fun j ↦ by simp [mixedBothConfig, hi'_nev, hi'_in_So']⟩
            (fun r hr1 hr2 j ↦ by
              have hmem : r ∈ So ↔ r ∈ So' := by
                simp only [So', Finset.mem_insert, Finset.mem_erase, hr2, false_or, hr1,
                  ne_eq, not_false_eq_true, true_and]
              simp [mixedBothConfig, hmem])
            hadj ?_
          rcases hon_i with h | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨h1, Or.inl h2⟩)
        · -- `i ∉ So`: pick `i' ∈ So`.
          obtain ⟨i', hi'So⟩ := hSo_nonempty
          have hi' : i' ∈ oddPathSet len := hSo_sub hi'So
          have hi'_odd : Odd (len i') := mem_oddPathSet.mp hi'
          have hi'_nev : ¬ Even (len i') := Nat.not_even_iff_odd.mpr hi'_odd
          have hne_i'i : i' ≠ i := fun h ↦ hiSo (h ▸ hi'So)
          let So' := insert i (So.erase i')
          have hSo'_sub : So' ⊆ oddPathSet len := by
            intro r hr
            rcases Finset.mem_insert.mp hr with rfl | hr'
            · exact hi
            · exact hSo_sub (Finset.mem_of_mem_erase hr')
          have hSo'_nonempty : So'.Nonempty := ⟨i, Finset.mem_insert_self _ _⟩
          have hSo'_ne : So' ≠ oddPathSet len := by
            intro h
            have hi'_in : i' ∈ So' := h.symm ▸ hi'
            rcases Finset.mem_insert.mp hi'_in with heq | hr'
            · exact hne_i'i heq
            · exact (Finset.mem_erase.mp hr').1 rfl
          have hi'_not_So' : i' ∉ So' := by
            intro h
            rcases Finset.mem_insert.mp h with heq | hr'
            · exact hne_i'i heq
            · exact (Finset.mem_erase.mp hr').1 rfl
          have hi_in_So' : i ∈ So' := Finset.mem_insert_self _ _
          refine ⟨mixedBothConfig len pe So', ⟨pe, hpe, So', hSo'_sub, hSo'_nonempty, hSo'_ne,
            rfl⟩, ?_⟩
          refine oddPair_defend_swap hne_i'i
            ⟨hi'_odd, trivial, fun j ↦ by simp [mixedBothConfig, hi'_nev, hi'So]⟩
            ⟨hi_odd, trivial, fun j ↦ by simp [mixedBothConfig, hi_nev, hiSo]⟩
            ⟨hi'_odd, trivial, fun j ↦ by simp [mixedBothConfig, hi'_nev, hi'_not_So']⟩
            ⟨hi_odd, trivial, fun j ↦ by simp [mixedBothConfig, hi_nev, hi_in_So']⟩
            (fun r hr1 hr2 j ↦ by
              have hmem : r ∈ So ↔ r ∈ So' := by
                simp only [So', Finset.mem_insert, Finset.mem_erase, hr2, false_or, hr1,
                  ne_eq, not_false_eq_true, true_and]
              simp [mixedBothConfig, hmem])
            hadj ?_
          rcases hon_i with h | ⟨h1, h2⟩
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨h1, Or.inr h2⟩)
      -- Case-split on the endpoints of `hadj`.
      cases u with
      | inner i j =>
        rcases Nat.even_or_odd (len i) with hev | hodd
        · exact defend_even i (mem_evenPathSet.mpr hev) ⟨j, Or.inl rfl⟩
        · exact defend_odd i (mem_oddPathSet.mpr hodd) (Or.inl ⟨j, Or.inl rfl⟩)
      | sink =>
        cases v with
        | inner i j =>
          rcases Nat.even_or_odd (len i) with hev | hodd
          · exact defend_even i (mem_evenPathSet.mpr hev) ⟨j, Or.inr rfl⟩
          · exact defend_odd i (mem_oddPathSet.mpr hodd) (Or.inl ⟨j, Or.inr rfl⟩)
        | sink => exact absurd hadj ((melonGraph len).loopless.irrefl _)
        | source =>
          exact ⟨mixedBothConfig len pe So, ⟨pe, hpe, So, hSo_sub, hSo_nonempty, hSo_ne, rfl⟩,
            defends_of_mem_both hadj trivial trivial⟩
      | source =>
        cases v with
        | inner i j =>
          rcases Nat.even_or_odd (len i) with hev | hodd
          · exact defend_even i (mem_evenPathSet.mpr hev) ⟨j, Or.inr rfl⟩
          · exact defend_odd i (mem_oddPathSet.mpr hodd) (Or.inl ⟨j, Or.inr rfl⟩)
        | source => exact absurd hadj ((melonGraph len).loopless.irrefl _)
        | sink =>
          exact ⟨mixedBothConfig len pe So, ⟨pe, hpe, So, hSo_sub, hSo_nonempty, hSo_ne, rfl⟩,
            defends_of_mem_both hadj trivial trivial⟩
  have h3_eq : ((3 + melonInnerBase len : ℕ) : ℕ∞) = (melonGraph len).vertexCoverNum + 1 := by
    rw [hvc_eq]
    norm_cast
    omega
  have hub : eternalVertexCoverNum (melonGraph len) ≤ (melonGraph len).vertexCoverNum + 1 :=
    h3_eq ▸ hclass.eternalVertexCoverNum_le
  have hevc_eq : eternalVertexCoverNum (melonGraph len) = (melonGraph len).vertexCoverNum + 1 :=
    le_antisymm hub hlb
  refine ⟨hevc_eq, ?_⟩
  rwa [isMinEternalVertexCoverClass_iff, hevc_eq, ← h3_eq]

end MixedMelonBoth

end

end Papers.arxiv_2504_04897
