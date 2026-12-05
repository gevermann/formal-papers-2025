module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, "Exploring
   Word-Representable Temporal Graphs", arXiv:2502.07496, https://arxiv.org/abs/2502.07496.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07496.Defs

import Papers.arxiv_2502_07496.AlwaysConnected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Section 3 Counterexample Family: Periodic Refutation of Lemma 2 and Theorem 1

This module constructs an explicit periodic family `alwaysConnWord m r` of uniform
always-connected word-representable temporal graphs over `Fin 19 ⊕ Fin m` with lifetime `9 * r`,
minimum degree $\delta = 1$, and explorability from every starting vertex (for `2 * m + 120 ≤ r`),
yet requiring at least `3 * (m - 1) - 6` timesteps to explore from *any* starting vertex.

Setting `m = 48` and `r = 216` yields a 67-vertex, lifetime-1944, uniform, always-connected,
everywhere-explorable word-representable temporal graph with $\delta = 1$ in which every
exploration walk takes at least `135 > 134 = 2 * δ * |V|` timesteps, unconditionally disproving
**Theorem 1** under all
standing and local hypotheses, together with an arbitrarily-long periodic refutation of
**Lemma 2**.
-/

public section

namespace Papers.arxiv_2502_07496

section RefuteTheorem1

/-- The 9 timestep factors of the base period word on `Fin 20` (where vertices `0..18` form the
always-connected clock/hub core with pendant `0` of degree `1`, and vertex `19` represents the
independent target class `X`). -/
private def l9BaseFactors (t : Fin 9) : List (Fin 20) :=
  match t.val with
  | 0 => [9, 14, 4, 7, 3, 18, 0, 1]
  | 1 => [0, 15, 2, 5, 3, 6, 8, 10]
  | 2 => [2, 16, 13, 4, 7, 5, 18, 9, 1]
  | 3 => [4, 0, 17, 12, 6, 8, 7, 3, 10]
  | 4 => [6, 19, 11, 14, 15, 16, 17, 13, 12, 2, 5, 18, 8, 9, 1]
  | 5 => [11, 19, 14, 15, 16, 17, 4, 7, 3, 10, 13, 18, 12, 0]
  | 6 => [11, 19, 14, 15, 16, 17, 2, 5, 6, 8, 9, 1, 13, 12]
  | 7 => [11, 19, 14, 15, 16, 17, 4, 7, 3, 10, 18, 0]
  | _ => [11, 19, 2, 5, 6, 8, 1, 9, 10, 13, 12]

private def l9BaseFactorsList : List (List (Fin 20)) :=
  (List.finRange 9).map l9BaseFactors

private def l9BasePeriod : List (Fin 20) :=
  l9BaseFactorsList.flatten

private lemma flatten_map_eq_flatMap {α β : Type*} (f : α → List β) (l : List α) :
    (l.map f).flatten = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private lemma l9BasePeriod_eq_flatMap :
    l9BasePeriod = (List.finRange 9).flatMap l9BaseFactors :=
  flatten_map_eq_flatMap l9BaseFactors (List.finRange 9)

/-- Precomputed adjacency table of `wordGraph l9BasePeriod` on `Fin 20` for fast O(1) kernel
checks. -/
private def l9BaseNeighbors (u : Fin 20) : List (Fin 20) :=
  match u.val with
  | 0  => [1]
  | 1  => [0, 3, 4, 7, 10, 13, 18]
  | 2  => [3, 5, 8, 10]
  | 3  => [1, 2, 5, 18]
  | 4  => [1, 5, 7, 18]
  | 5  => [2, 3, 4, 7, 8, 10, 13]
  | 6  => [7, 8, 10]
  | 7  => [1, 4, 5, 6, 8, 18]
  | 8  => [2, 5, 6, 7, 10, 12, 13, 18]
  | 9  => [10, 13]
  | 10 => [1, 2, 5, 6, 8, 9, 18]
  | 11 => [14, 15, 16, 17]
  | 12 => [8, 13, 14, 15, 16, 17]
  | 13 => [1, 5, 8, 9, 12, 14, 15, 16, 18]
  | 14 => [11, 12, 13, 15, 16, 17, 19]
  | 15 => [11, 12, 13, 14, 16, 17, 19]
  | 16 => [11, 12, 13, 14, 15, 17, 19]
  | 17 => [11, 12, 14, 15, 16, 19]
  | 18 => [1, 3, 4, 7, 8, 10, 13]
  | _  => [14, 15, 16, 17]

private def l9BaseAdj (u v : Fin 20) : Bool :=
  v ∈ l9BaseNeighbors u

private lemma altBoolFactors_l9Base_eq (u v : Fin 20) :
    altBoolFactors l9BaseFactorsList u v = l9BaseAdj u v := by
  revert v
  fin_cases u <;> decide

private lemma altBool_l9BasePeriod_eq (u v : Fin 20) :
    altBool l9BasePeriod u v = l9BaseAdj u v := by
  rw [l9BasePeriod, ← altBoolFactors_eq_altBool]
  exact altBoolFactors_l9Base_eq u v

private lemma l9BasePeriod_count (u : Fin 20) : l9BasePeriod.count u = 5 := by
  have hsum : l9BasePeriod.count u =
      ((List.finRange 9).map fun t ↦ (l9BaseFactors t).count u).sum := by
    rw [l9BasePeriod_eq_flatMap, List.count_flatMap]
    rfl
  rw [hsum]
  fin_cases u <;> decide

/-- Active-edge checker for snapshot `t : Fin 9` of the collapsed `Fin 20` graph. -/
private def l9SnapAdj (t : Fin 9) (u v : Fin 20) : Bool :=
  l9BaseAdj u v && (decide (u ∈ l9BaseFactors t) || decide (v ∈ l9BaseFactors t))

/-- Root hub in `Fin 19` for each of the 9 snapshots. -/
private def l9Root (t : Fin 9) : Fin 19 :=
  match t.val with
  | 0 => 14
  | 1 => 15
  | 2 => 16
  | 3 => 17
  | _ => 14

private def l9ParentRow (t : Fin 9) : List (Fin 19) :=
  match t.val with
  | 0 => [1, 13, 3, 1, 1, 3, 7, 1, 18, 13, 1, 14, 14, 14, 14, 14, 14, 14, 13]
  | 1 => [1, 10, 8, 5, 5, 13, 8, 8, 12, 10, 8, 15, 15, 15, 15, 15, 15, 15, 8]
  | 2 => [1, 13, 5, 1, 1, 13, 7, 1, 13, 13, 1, 16, 16, 16, 16, 16, 16, 16, 13]
  | 3 => [1, 7, 8, 2, 5, 8, 8, 8, 12, 10, 8, 17, 17, 12, 17, 17, 17, 17, 8]
  | 4 => [1, 13, 8, 1, 1, 13, 8, 8, 12, 13, 8, 14, 14, 14, 14, 14, 14, 14, 13]
  | 5 => [1, 13, 10, 1, 1, 13, 7, 8, 12, 13, 8, 14, 14, 14, 14, 14, 14, 14, 13]
  | 6 => [1, 13, 8, 1, 1, 13, 8, 8, 12, 13, 8, 14, 14, 14, 14, 14, 14, 14, 13]
  | 7 => [1, 18, 3, 18, 18, 3, 7, 18, 18, 10, 18, 14, 14, 14, 14, 14, 14, 14, 13]
  | _ => [1, 13, 8, 1, 1, 13, 8, 8, 12, 13, 8, 14, 14, 14, 14, 11, 11, 11, 13]

private def l9Parent (t : Fin 9) (a : Fin 19) : Fin 19 :=
  (l9ParentRow t).getD a.val 0

private def l9DistRow (t : Fin 9) : List ℕ :=
  match t.val with
  | 0 => [3, 2, 4, 3, 3, 4, 4, 3, 3, 2, 3, 1, 1, 1, 0, 1, 1, 1, 2]
  | 1 => [5, 4, 3, 3, 3, 2, 3, 3, 2, 4, 3, 1, 1, 1, 1, 0, 1, 1, 3]
  | 2 => [3, 2, 3, 3, 3, 2, 4, 3, 2, 2, 3, 1, 1, 1, 1, 1, 0, 1, 2]
  | 3 => [5, 4, 3, 4, 4, 3, 3, 3, 2, 4, 3, 1, 1, 2, 1, 1, 1, 0, 3]
  | 4 => [3, 2, 3, 3, 3, 2, 3, 3, 2, 2, 3, 1, 1, 1, 0, 1, 1, 1, 2]
  | 5 => [3, 2, 4, 3, 3, 2, 4, 3, 2, 2, 3, 1, 1, 1, 0, 1, 1, 1, 2]
  | 6 => [3, 2, 3, 3, 3, 2, 3, 3, 2, 2, 3, 1, 1, 1, 0, 1, 1, 1, 2]
  | 7 => [4, 3, 4, 3, 3, 4, 4, 3, 3, 4, 3, 1, 1, 1, 0, 1, 1, 1, 2]
  | _ => [3, 2, 3, 3, 3, 2, 3, 3, 2, 2, 3, 1, 1, 1, 0, 2, 2, 2, 2]

private def l9Dist (t : Fin 9) (a : Fin 19) : ℕ :=
  (l9DistRow t).getD a.val 0

private lemma l9Parent_valid (t : Fin 9) (a : Fin 19) :
    (a = l9Root t) ∨
      (l9SnapAdj t a.castSucc (l9Parent t a).castSucc = true ∧
        l9Dist t (l9Parent t a) < l9Dist t a) := by
  revert a
  fin_cases t <;> decide

private lemma l9X_adj_root (t : Fin 9) :
    l9SnapAdj t (Fin.last 19) (l9Root t).castSucc = true := by
  fin_cases t <;> decide

/-- Exact Bellman-Ford potential $\varphi : \mathrm{Fin}\,20 \times \mathrm{Fin}\,9 \to
\{0,\dots,6\}$ certifying that at most 1 entry into `X` is possible per 3 timesteps on average:
`3 * entered + φ(v, (t + 1) % 9) ≤ 1 + φ(u, t)` for every active transition or wait. -/
private def l9PotentialRow (u : Fin 20) : List ℕ :=
  match u.val with
  | 0  => [6, 6, 5, 6, 6, 6, 6, 6, 6]
  | 1  => [6, 4, 5, 6, 6, 5, 6, 6, 6]
  | 2  => [6, 6, 6, 6, 6, 5, 6, 6, 6]
  | 3  => [6, 6, 5, 6, 6, 6, 6, 6, 6]
  | 4  => [6, 6, 6, 6, 6, 6, 6, 6, 6]
  | 5  => [6, 6, 5, 6, 6, 5, 6, 6, 6]
  | 6  => [6, 6, 6, 6, 6, 5, 6, 6, 6]
  | 7  => [6, 6, 6, 6, 6, 5, 6, 6, 6]
  | 8  => [6, 6, 5, 6, 4, 5, 6, 6, 6]
  | 9  => [6, 4, 5, 6, 6, 5, 6, 6, 6]
  | 10 => [6, 6, 5, 6, 6, 5, 6, 6, 6]
  | 11 => [3, 4, 5, 6, 6, 5, 6, 4, 5]
  | 12 => [3, 4, 5, 6, 4, 5, 6, 4, 5]
  | 13 => [3, 4, 5, 3, 4, 5, 6, 4, 5]
  | 14 => [3, 1, 2, 3, 4, 5, 3, 4, 2]
  | 15 => [3, 4, 2, 3, 4, 5, 3, 4, 2]
  | 16 => [3, 4, 5, 3, 4, 5, 3, 4, 2]
  | 17 => [3, 4, 5, 6, 4, 5, 3, 4, 2]
  | 18 => [6, 4, 5, 6, 6, 5, 6, 6, 5]
  | _  => [0, 1, 2, 3, 4, 2, 3, 1, 2]

private def l9Potential (u : Fin 20) (t : Fin 9) : ℕ :=
  (l9PotentialRow u).getD t.val 0

private lemma l9Potential_le_six (u : Fin 20) (t : Fin 9) : l9Potential u t ≤ 6 := by
  revert t
  fin_cases u <;> decide

private lemma l9Potential_wait (u : Fin 20) (t : Fin 9) :
    l9Potential u ⟨(t.val + 1) % 9, Nat.mod_lt _ (by decide)⟩ ≤ 1 + l9Potential u t := by
  revert t
  fin_cases u <;> decide

private lemma l9Potential_step (u v : Fin 20) (t : Fin 9) (h : l9SnapAdj t u v = true) :
    (if u ≠ Fin.last 19 ∧ v = Fin.last 19 then 3 else 0) +
      l9Potential v ⟨(t.val + 1) % 9, Nat.mod_lt _ (by decide)⟩ ≤ 1 + l9Potential u t := by
  revert v t h
  fin_cases u <;> decide

/-- Expanding a base factor over `Fin 20` into a factor over `Fin 19 ⊕ Fin m` by replacing
`Fin.last 19` with the ordered (resp. reversed) list of all `m` target vertices. -/
private def expandFactor (m : ℕ) (rev : Bool) (f : List (Fin 20)) : List (Fin 19 ⊕ Fin m) :=
  f.flatMap fun a ↦
    if h : a.val < 19 then
      [Sum.inl ⟨a.val, h⟩]
    else
      let xs := (List.finRange m).map Sum.inr
      if rev then xs.reverse else xs

/-- The 9 explicit factors of the periodic always-connected word over `Fin 19 ⊕ Fin m`
(reversing the `Fin m` block on odd factors `5, 7` so `Fin m` is an independent set). -/
def alwaysConnFactors (m : ℕ) (t : Fin 9) : List (Fin 19 ⊕ Fin m) :=
  expandFactor m (t.val == 5 || t.val == 7) (l9BaseFactors t)

/-- One period of the uniform always-connected counterexample word over `Fin 19 ⊕ Fin m`. -/
def alwaysConnPeriod (m : ℕ) : List (Fin 19 ⊕ Fin m) :=
  (List.finRange 9).flatMap (alwaysConnFactors m)

/-- The `r`-fold periodic always-connected word over `Fin 19 ⊕ Fin m`, representing an
always-connected temporal graph with `19 + m` vertices, minimum degree `1`, and lifetime `9 * r`. -/
def alwaysConnWord (m r : ℕ) : List (Fin 19 ⊕ Fin m) :=
  wordPow (alwaysConnPeriod m) r

private def l9Collapse {m : ℕ} : Fin 19 ⊕ Fin m → Fin 20
  | Sum.inl a => a.castSucc
  | Sum.inr _ => Fin.last 19

private def l9Embed {m : ℕ} (i : Fin m) : Fin 20 → Fin 19 ⊕ Fin m :=
  fun a ↦ if h : a.val < 19 then Sum.inl ⟨a.val, h⟩ else Sum.inr i

private lemma l9Embed_injective {m : ℕ} (i : Fin m) : Function.Injective (l9Embed i) := by
  intro a b hab
  simp only [l9Embed] at hab
  split_ifs at hab with ha hb hb
  · exact Fin.ext (by simpa using congrArg Fin.val (Sum.inl.inj hab))
  · exact Fin.ext (by omega)

private def l9Keep {m : ℕ} (i : Fin m) : Fin 19 ⊕ Fin m → Bool
  | Sum.inl _ => true
  | Sum.inr j => decide (j = i)

private lemma filter_finRange_eq_singleton {m : ℕ} (i : Fin m) :
    (List.finRange m).filter (fun j : Fin m ↦ decide (j = i)) = [i] := by
  have hnodup : ((List.finRange m).filter (fun j : Fin m ↦ decide (j = i))).Nodup :=
    (List.nodup_finRange m).filter _
  have hsub : ∀ x ∈ (List.finRange m).filter (fun j : Fin m ↦ decide (j = i)), x = i := by
    intro x hx
    simpa using (List.mem_filter.mp hx).2
  have hi_in : i ∈ (List.finRange m).filter (fun j : Fin m ↦ decide (j = i)) :=
    List.mem_filter.mpr ⟨List.mem_finRange i, by simp⟩
  cases hf : (List.finRange m).filter (fun j : Fin m ↦ decide (j = i)) with
  | nil => simp [hf] at hi_in
  | cons y ys =>
    have hy : y = i := hsub y (by simp [hf])
    subst hy
    cases ys with
    | nil => rfl
    | cons z zs =>
      have hz : z = y := hsub z (by simp [hf])
      subst hz
      rw [hf, List.nodup_cons] at hnodup
      exact absurd List.mem_cons_self hnodup.1

private lemma expandFactor_cons (m : ℕ) (rev : Bool) (a : Fin 20) (rest : List (Fin 20)) :
    expandFactor m rev (a :: rest) =
      (if h : a.val < 19 then [Sum.inl ⟨a.val, h⟩]
       else if rev then ((List.finRange m).map Sum.inr).reverse
            else (List.finRange m).map Sum.inr) ++ expandFactor m rev rest := rfl

private lemma filter_expandFactor {m : ℕ} (i : Fin m) (rev : Bool) (f : List (Fin 20)) :
    (expandFactor m rev f).filter (l9Keep i) = f.map (l9Embed i) := by
  induction f with
  | nil => rfl
  | cons a rest ih =>
    rw [expandFactor_cons, List.filter_append, ih, List.map_cons]
    by_cases ha : a.val < 19
    · simp only [ha, ↓reduceDIte, l9Embed, List.filter_cons, l9Keep, ↓reduceIte, List.filter_nil,
        List.singleton_append]
    · have hxs : ((List.finRange m).map Sum.inr).filter (l9Keep i) = [Sum.inr i] := by
        rw [List.filter_map]
        change ((List.finRange m).filter (fun j : Fin m ↦ decide (j = i))).map Sum.inr = _
        rw [filter_finRange_eq_singleton i]
        rfl
      simp only [ha, ↓reduceDIte, l9Embed]
      cases rev
      · simp [hxs]
      · simp [List.filter_reverse, hxs]

private lemma filter_alwaysConnPeriod {m : ℕ} (i : Fin m) :
    (alwaysConnPeriod m).filter (l9Keep i) = l9BasePeriod.map (l9Embed i) := by
  rw [l9BasePeriod_eq_flatMap]
  simp only [alwaysConnPeriod, alwaysConnFactors, List.filter_flatMap, List.map_flatMap]
  congr 1
  funext t
  exact filter_expandFactor i _ (l9BaseFactors t)

private lemma mem_expandFactor_iff {m : ℕ} (rev : Bool) (f : List (Fin 20))
    (v : Fin 19 ⊕ Fin m) :
    v ∈ expandFactor m rev f ↔ l9Collapse v ∈ f := by
  simp only [expandFactor, List.mem_flatMap]
  cases v with
  | inl a =>
    constructor
    · rintro ⟨x, hx, hv⟩
      by_cases hx19 : x.val < 19
      · simp only [hx19, ↓reduceDIte, List.mem_singleton, Sum.inl.injEq] at hv
        have heq : l9Collapse (Sum.inl a : Fin 19 ⊕ Fin m) = x := Fin.ext (by simp [l9Collapse, hv])
        exact heq ▸ hx
      · simp only [hx19, ↓reduceDIte] at hv
        split_ifs at hv <;> simp at hv
    · intro ha
      refine ⟨a.castSucc, ha, ?_⟩
      simp [a.isLt]
  | inr i =>
    constructor
    · rintro ⟨x, hx, hv⟩
      by_cases hx19 : x.val < 19
      · simp [hx19] at hv
      · have hxlast : x = Fin.last 19 := Fin.ext (by
          have hlt := x.isLt; change x.val = 19; omega)
        simpa [l9Collapse, hxlast] using hx
    · intro h19
      refine ⟨Fin.last 19, h19, ?_⟩
      have hnot : ¬ (Fin.last 19 : Fin 20).val < 19 := by decide
      simp only [hnot, ↓reduceDIte]
      split_ifs
      · rw [List.mem_reverse]; exact List.mem_map_of_mem (List.mem_finRange i)
      · exact List.mem_map_of_mem (List.mem_finRange i)

private lemma count_expandFactor {m : ℕ} (rev : Bool) (f : List (Fin 20)) (v : Fin 19 ⊕ Fin m) :
    (expandFactor m rev f).count v = f.count (l9Collapse v) := by
  induction f with
  | nil => simp [expandFactor]
  | cons a rest ih =>
    rw [expandFactor_cons, List.count_append, ih, List.count_cons]
    have hhead :
        (if h : a.val < 19 then [Sum.inl ⟨a.val, h⟩]
         else if rev then ((List.finRange m).map Sum.inr).reverse
              else (List.finRange m).map Sum.inr).count v =
          if a == l9Collapse v then 1 else 0 := by
      cases v with
      | inl x =>
        by_cases ha : a.val < 19
        · simp only [ha, ↓reduceDIte, List.count_singleton, l9Collapse, beq_iff_eq]
          by_cases hax : a.val = x.val
          · have h2 : a = x.castSucc := Fin.ext hax
            simp [h2]
          · have h1 : (⟨a.val, ha⟩ : Fin 19) ≠ x := fun h ↦ hax (congrArg Fin.val h)
            have h2 : a ≠ x.castSucc := fun h ↦ hax (congrArg Fin.val h)
            simp [h1, h2]
        · have hne : a ≠ x.castSucc := fun h ↦ ha (by rw [h]; exact x.isLt)
          simp only [ha, ↓reduceDIte, l9Collapse, beq_iff_eq, hne, ↓reduceIte]
          have hnotmem : (Sum.inl x : Fin 19 ⊕ Fin m) ∉
              (List.finRange m).map (Sum.inr : Fin m → Fin 19 ⊕ Fin m) := by simp
          cases rev
          · exact List.count_eq_zero.mpr hnotmem
          · simp only [↓reduceIte, List.count_reverse]
            exact List.count_eq_zero.mpr hnotmem
      | inr i =>
        by_cases ha : a.val < 19
        · have hne : a ≠ Fin.last 19 := fun h ↦ by simp [h] at ha
          simp only [ha, ↓reduceDIte, l9Collapse, beq_iff_eq, hne, ↓reduceIte,
            List.count_singleton, Sum.inl_ne_inr, ↓reduceIte]
        · have heq : a = Fin.last 19 := Fin.ext (by have hlt := a.isLt; change a.val = 19; omega)
          subst heq
          have h19 : ¬ (Fin.last 19 : Fin 20).val < 19 := by decide
          simp only [h19, ↓reduceDIte, l9Collapse, beq_self_eq_true, ↓reduceIte]
          have hcnt :
              ((List.finRange m).map (Sum.inr : Fin m → Fin 19 ⊕ Fin m)).count (Sum.inr i) = 1 := by
            rw [List.count_map_of_injective _ _ Sum.inr_injective]
            exact List.count_eq_one_of_mem (List.nodup_finRange m) (List.mem_finRange i)
          cases rev
          · exact hcnt
          · simp only [↓reduceIte, List.count_reverse]
            exact hcnt
    omega

private lemma count_alwaysConnPeriod (m : ℕ) (v : Fin 19 ⊕ Fin m) :
    (alwaysConnPeriod m).count v = 5 := by
  have hsum : (alwaysConnPeriod m).count v = l9BasePeriod.count (l9Collapse v) := by
    rw [l9BasePeriod_eq_flatMap]
    simp only [alwaysConnPeriod, List.count_flatMap]
    congr 1
    apply List.map_congr_left
    intro t _
    exact count_expandFactor _ (l9BaseFactors t) v
  rw [hsum, l9BasePeriod_count]

private lemma count_alwaysConnPeriod_dec (m : ℕ) (v : Fin 19 ⊕ Fin m) :
    @List.count _ instBEqOfDecidableEq v (alwaysConnPeriod m) = 5 := by
  have h1 : @List.count _ instBEqOfDecidableEq v (alwaysConnPeriod m) =
      (alwaysConnPeriod m).count v := by
    simp only [List.count_eq_countP]
    congr 1
    funext x
    simp
  rw [h1, count_alwaysConnPeriod]

private lemma nodup_expandFactor {m : ℕ} (rev : Bool) {f : List (Fin 20)} (hnd : f.Nodup) :
    (expandFactor m rev f).Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro v
  rw [count_expandFactor]
  exact List.nodup_iff_count_le_one.mp hnd (l9Collapse v)

private lemma alwaysConnFactors_ne_nil {m : ℕ} (t : Fin 9) : alwaysConnFactors m t ≠ [] := by
  have h0 : ∃ a : Fin 19, a.castSucc ∈ l9BaseFactors t := by
    fin_cases t <;> [exact ⟨9, by decide⟩; exact ⟨0, by decide⟩; exact ⟨2, by decide⟩;
      exact ⟨4, by decide⟩; exact ⟨6, by decide⟩; exact ⟨11, by decide⟩;
      exact ⟨11, by decide⟩; exact ⟨11, by decide⟩; exact ⟨11, by decide⟩]
  obtain ⟨a, ha⟩ := h0
  intro hempty
  have hmem : (Sum.inl a : Fin 19 ⊕ Fin m) ∈ alwaysConnFactors m t := by
    simp only [alwaysConnFactors, expandFactor, List.mem_flatMap]
    exact ⟨a.castSucc, ha, by simp [a.isLt]⟩
  rw [hempty] at hmem
  simp at hmem

private lemma alwaysConnFactors_head {m : ℕ} (t : Fin 9) :
    ∃ a : Fin 19,
      (alwaysConnFactors m t).head (alwaysConnFactors_ne_nil t) = Sum.inl a ∧
      a.castSucc = (l9BaseFactors t).head (by fin_cases t <;> decide) := by
  have hlead : ∃ a : Fin 19, ∃ rest : List (Fin 20), l9BaseFactors t = a.castSucc :: rest := by
    fin_cases t <;> [exact ⟨9, _, rfl⟩; exact ⟨0, _, rfl⟩; exact ⟨2, _, rfl⟩;
      exact ⟨4, _, rfl⟩; exact ⟨6, _, rfl⟩; exact ⟨11, _, rfl⟩;
      exact ⟨11, _, rfl⟩; exact ⟨11, _, rfl⟩; exact ⟨11, _, rfl⟩]
  obtain ⟨a, rest, hrest⟩ := hlead
  refine ⟨a, ?_, by simp [hrest]⟩
  have halt : a.castSucc.val < 19 := a.isLt
  have hfac : alwaysConnFactors m t = Sum.inl a ::
      expandFactor m (t.val == 5 || t.val == 7) rest := by
    simp only [alwaysConnFactors, hrest, expandFactor, List.flatMap_cons, halt, ↓reduceDIte,
      List.singleton_append]
    rfl
  have hhead_eq : ∀ (l₁ l₂ : List (Fin 19 ⊕ Fin m)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      l₁ = l₂ → l₁.head h₁ = l₂.head h₂ := fun _ _ _ _ h ↦ by subst h; rfl
  exact hhead_eq _ _ _ (List.cons_ne_nil _ _) hfac

private lemma l9BaseFactors_nodup (t : Fin 9) : (l9BaseFactors t).Nodup := by
  fin_cases t <;> decide

private lemma l9BaseFactors_head_mem_prev (t : Fin 9) :
    (l9BaseFactors ⟨(t.val + 1) % 9, Nat.mod_lt _ (by decide)⟩).head
        (by fin_cases t <;> decide) ∈ l9BaseFactors t := by
  fin_cases t <;> decide

/-- Exact timestep-factor decomposition of `alwaysConnWord m r`: `9 * r` periodic factors,
with factor `k` equal to `alwaysConnFactors m (k % 9)`. -/
theorem timestepFactors_alwaysConnWord (m r : ℕ) :
    timestepFactors (alwaysConnWord m r) =
      (List.finRange (9 * r)).map fun k ↦
        alwaysConnFactors m ⟨k.val % 9, Nat.mod_lt _ (by decide)⟩ := by
  symm
  set fs := (List.finRange (9 * r)).map fun k ↦
    alwaysConnFactors m ⟨k.val % 9, Nat.mod_lt _ (by decide)⟩
  refine timestepFactors_eq_of_partition ?_ ?_ ?_
  · have hflat_gen : ∀ q : ℕ,
        ((List.finRange (9 * q)).map fun k ↦
          alwaysConnFactors m ⟨k.val % 9, Nat.mod_lt _ (by decide)⟩).flatten =
          wordPow (alwaysConnPeriod m) q := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [wordPow_succ, ← ih]
        have hrange : List.finRange (9 * (q + 1)) =
            (List.finRange (9 * q)).map (Fin.castLE (by omega)) ++
            (List.finRange 9).map fun j ↦ ⟨9 * q + j.val, by omega⟩ := by
          apply List.ext_getElem
          · simp; omega
          · intro idx h1 h2
            simp only [List.getElem_finRange]
            by_cases hlt : idx < 9 * q
            · rw [List.getElem_append_left (by simpa using hlt)]
              simp
            · rw [List.getElem_append_right (by simpa using Nat.not_lt.mp hlt)]
              apply Fin.ext
              simp only [List.length_map, List.length_finRange, List.getElem_map,
                List.getElem_finRange, Fin.val_cast]
              omega
        rw [hrange, List.map_append, List.flatten_append, List.map_map, List.map_map]
        have hleft :
            ((List.finRange (9 * q)).map
              ((fun k : Fin (9 * (q + 1)) ↦
                alwaysConnFactors m ⟨k.val % 9, Nat.mod_lt _ (by decide)⟩) ∘
                Fin.castLE (by omega))).flatten =
            ((List.finRange (9 * q)).map fun k ↦
              alwaysConnFactors m ⟨k.val % 9, Nat.mod_lt _ (by decide)⟩).flatten := rfl
        have hright :
            ((List.finRange 9).map
              ((fun k : Fin (9 * (q + 1)) ↦
                alwaysConnFactors m ⟨k.val % 9, Nat.mod_lt _ (by decide)⟩) ∘
                fun j : Fin 9 ↦ ⟨9 * q + j.val, by omega⟩)).flatten =
            alwaysConnPeriod m := by
          rw [alwaysConnPeriod, ← flatten_map_eq_flatMap]
          congr 1
          apply List.map_congr_left
          intro j _
          have hmod : (9 * q + j.val) % 9 = j.val := by
            rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt j.isLt]
          simp only [Function.comp_apply, hmod, Fin.eta]
        rw [hleft, hright]
    exact hflat_gen r
  · intro f hf
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf
    exact ⟨alwaysConnFactors_ne_nil _, nodup_expandFactor _ (l9BaseFactors_nodup _)⟩
  · intro i hi
    have hi9 : i + 1 < 9 * r := by simpa [fs] using hi
    have hget1 : fs[i + 1]'hi =
        alwaysConnFactors m ⟨(i + 1) % 9, Nat.mod_lt _ (by decide)⟩ := by
      simp [fs]
    have hget0 : fs[i]'(Nat.lt_of_succ_lt hi) =
        alwaysConnFactors m ⟨i % 9, Nat.mod_lt _ (by decide)⟩ := by
      simp [fs]
    refine ⟨by rw [hget1]; exact alwaysConnFactors_ne_nil _, ?_⟩
    set t : Fin 9 := ⟨i % 9, Nat.mod_lt _ (by decide)⟩
    set t' : Fin 9 := ⟨(t.val + 1) % 9, Nat.mod_lt _ (by decide)⟩
    have ht'_eq : (⟨(i + 1) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = t' := by
      apply Fin.ext
      change (i + 1) % 9 = (i % 9 + 1) % 9
      omega
    obtain ⟨a, ha_hd, ha_eq⟩ := alwaysConnFactors_head (m := m) t'
    have hhead_eq : ∀ (l₁ l₂ : List (Fin 19 ⊕ Fin m)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
        l₁ = l₂ → l₁.head h₁ = l₂.head h₂ := fun _ _ _ _ h ↦ by subst h; rfl
    have hhead : (fs[i + 1]'hi).head (by rw [hget1]; exact alwaysConnFactors_ne_nil _) =
        Sum.inl a := by
      rw [hhead_eq (fs[i + 1]'hi) (alwaysConnFactors m t') _ (alwaysConnFactors_ne_nil t')
        (by rw [hget1, ht'_eq]), ha_hd]
    rw [hhead, hget0]
    have hmem_base : a.castSucc ∈ l9BaseFactors t := by
      rw [ha_eq]
      exact l9BaseFactors_head_mem_prev t
    simp only [alwaysConnFactors, expandFactor, List.mem_flatMap]
    exact ⟨a.castSucc, hmem_base, by simp [a.isLt]⟩

private lemma not_alternatesIn_alwaysConnPeriod_inr {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    ¬ SimpleGraph.AlternatesIn (alwaysConnPeriod m) (Sum.inr i) (Sum.inr j) := by
  intro halt
  wlog hlt : i.val < j.val generalizing i j
  · exact this hij.symm halt.symm (by omega)
  let p : Fin 19 ⊕ Fin m → Bool := fun a ↦ decide (a = Sum.inr i ∨ a = Sum.inr j)
  have hpx : p (Sum.inr i) = true := by simp [p]
  have hpy : p (Sum.inr j) = true := by simp [p]
  have hfilt_alt :
      SimpleGraph.AlternatesIn ((alwaysConnPeriod m).filter p) (Sum.inr i) (Sum.inr j) :=
    (SimpleGraph.alternatesIn_filter_iff hpx hpy).mpr halt
  have hproj_expand : ∀ (rev : Bool) (f : List (Fin 20)),
      (expandFactor m rev f).filter p =
        f.flatMap fun a ↦
          if a.val < 19 then []
          else if rev then [Sum.inr j, Sum.inr i] else [Sum.inr i, Sum.inr j] := by
    intro rev f
    induction f with
    | nil => rfl
    | cons a rest ih =>
      rw [expandFactor_cons, List.filter_append, ih, List.flatMap_cons]
      congr 1
      by_cases ha : a.val < 19
      · simp [ha, p]
      · simp only [ha, ↓reduceDIte]
        have hfwd : ((List.finRange m).map (Sum.inr : Fin m → Fin 19 ⊕ Fin m)).filter p =
            [Sum.inr i, Sum.inr j] := by
          rw [List.filter_map]
          have hsub : (List.finRange m).filter (p ∘ Sum.inr) = [i, j] := by
            have hnodup := (List.nodup_finRange m).filter (p ∘ Sum.inr)
            have hpw : List.Pairwise (· < ·) ((List.finRange m).filter (p ∘ Sum.inr)) :=
              (List.pairwise_lt_finRange m).filter _
            have hmem_iff : ∀ x : Fin m,
                x ∈ (List.finRange m).filter (p ∘ Sum.inr) ↔ x = i ∨ x = j := by
              intro x; simp [p, List.mem_finRange]
            cases hl : (List.finRange m).filter (p ∘ Sum.inr) with
            | nil =>
              have := (hmem_iff i).mpr (Or.inl rfl)
              simp [hl] at this
            | cons a₁ rest₁ =>
              cases rest₁ with
              | nil =>
                have hi1 := (hmem_iff i).mpr (Or.inl rfl)
                have hj1 := (hmem_iff j).mpr (Or.inr rfl)
                simp [hl] at hi1 hj1
                exact absurd (hi1.trans hj1.symm) hij
              | cons a₂ rest₂ =>
                cases rest₂ with
                | nil =>
                  rw [hl] at hpw
                  have ha₁₂ : a₁ < a₂ := (List.pairwise_cons.mp hpw).1 a₂ List.mem_cons_self
                  have ha₁ := (hmem_iff a₁).mp (by simp [hl])
                  have ha₂ := (hmem_iff a₂).mp (by simp [hl])
                  rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl
                  · exact absurd ha₁₂ (lt_irrefl _)
                  · rfl
                  · exact absurd (lt_trans ha₁₂ hlt) (lt_irrefl _)
                  · exact absurd ha₁₂ (lt_irrefl _)
                | cons a₃ rest₃ =>
                  rw [hl] at hnodup
                  have ha₁ := (hmem_iff a₁).mp (by simp [hl])
                  have ha₂ := (hmem_iff a₂).mp (by simp [hl])
                  have ha₃ := (hmem_iff a₃).mp (by simp [hl])
                  rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl <;>
                    rcases ha₃ with rfl | rfl <;> simp at hnodup
          rw [hsub]; rfl
        cases rev
        · exact hfwd
        · simp only [↓reduceIte, List.filter_reverse, hfwd]; rfl
  have hproj_eq : (alwaysConnPeriod m).filter p =
      [Sum.inr i, Sum.inr j, Sum.inr j, Sum.inr i, Sum.inr i, Sum.inr j,
        Sum.inr j, Sum.inr i, Sum.inr i, Sum.inr j] := by
    rw [alwaysConnPeriod, List.filter_flatMap]
    have h9 : List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
    rw [h9]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, alwaysConnFactors,
      hproj_expand, l9BaseFactors]
    rfl
  rw [hproj_eq, SimpleGraph.alternatesIn_def] at hfilt_alt
  obtain ⟨k, _, hk1, hk2, _⟩ := hfilt_alt.2.2.2.2 1 2 (by simp) (by simp) (by omega) rfl rfl
  omega

private lemma l9Collapse_l9Embed {m : ℕ} (i : Fin m) (x : Fin 20) :
    l9Collapse (l9Embed i x) = x := by
  simp only [l9Embed]
  split_ifs with hx
  · exact Fin.ext rfl
  · exact Fin.ext (by have hlt := x.isLt; change 19 = x.val; omega)

private lemma alwaysConnWord_adj_iff {m r : ℕ} (hm : 0 < m) (hr : 1 ≤ r) (u v : Fin 19 ⊕ Fin m) :
    (wordGraph (alwaysConnWord m r)).Adj u v ↔
      l9BaseAdj (l9Collapse u) (l9Collapse v) = true := by
  have hunif : ∀ x y : Fin 19 ⊕ Fin m,
      @List.count _ instBEqOfDecidableEq x (alwaysConnPeriod m) =
        @List.count _ instBEqOfDecidableEq y (alwaysConnPeriod m) :=
    fun x y ↦ by rw [count_alwaysConnPeriod_dec, count_alwaysConnPeriod_dec]
  rw [alwaysConnWord, wordGraph_wordPow_eq hr hunif, wordGraph_adj_iff]
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      let i0 : Fin m := ⟨0, hm⟩
      have hpa : l9Keep i0 (Sum.inl a) = true := rfl
      have hpb : l9Keep i0 (Sum.inl b) = true := rfl
      rw [← SimpleGraph.alternatesIn_filter_iff hpa hpb, filter_alwaysConnPeriod i0]
      have ha_eq : Sum.inl a = l9Embed i0 a.castSucc := by simp [l9Embed, a.isLt]
      have hb_eq : Sum.inl b = l9Embed i0 b.castSucc := by simp [l9Embed, b.isLt]
      rw [ha_eq, hb_eq, SimpleGraph.alternatesIn_map_iff (l9Embed_injective i0),
        ← altBool_eq_true_iff, altBool_l9BasePeriod_eq, l9Collapse_l9Embed, l9Collapse_l9Embed]
    | inr i =>
      have hpa : l9Keep i (Sum.inl a) = true := rfl
      have hpi : l9Keep i (Sum.inr i) = true := by simp [l9Keep]
      rw [← SimpleGraph.alternatesIn_filter_iff hpa hpi, filter_alwaysConnPeriod i]
      have ha_eq : Sum.inl a = l9Embed i a.castSucc := by simp [l9Embed, a.isLt]
      have hi_eq : Sum.inr i = l9Embed i (Fin.last 19) := by simp [l9Embed]
      rw [ha_eq, hi_eq, SimpleGraph.alternatesIn_map_iff (l9Embed_injective i),
        ← altBool_eq_true_iff, altBool_l9BasePeriod_eq, l9Collapse_l9Embed, l9Collapse_l9Embed]
  | inr i =>
    cases v with
    | inl b =>
      have hpi : l9Keep i (Sum.inr i) = true := by simp [l9Keep]
      have hpb : l9Keep i (Sum.inl b) = true := rfl
      rw [← SimpleGraph.alternatesIn_filter_iff hpi hpb, filter_alwaysConnPeriod i]
      have hi_eq : Sum.inr i = l9Embed i (Fin.last 19) := by simp [l9Embed]
      have hb_eq : Sum.inl b = l9Embed i b.castSucc := by simp [l9Embed, b.isLt]
      rw [hi_eq, hb_eq, SimpleGraph.alternatesIn_map_iff (l9Embed_injective i),
        ← altBool_eq_true_iff, altBool_l9BasePeriod_eq, l9Collapse_l9Embed, l9Collapse_l9Embed]
    | inr j =>
      have hfalse : l9BaseAdj (Fin.last 19) (Fin.last 19) = false := by decide
      simp only [l9Collapse, hfalse, Bool.false_eq_true, iff_false]
      by_cases hij : i = j
      · subst hij; exact SimpleGraph.not_alternatesIn_self _ _
      · exact not_alternatesIn_alwaysConnPeriod_inr hij

private lemma alwaysConnWord_snapshot_adj_iff {m r : ℕ} (hm : 0 < m) (hr : 1 ≤ r)
    (t : Fin (wordTemporalGraph (alwaysConnWord m r)).lifetime) (u v : Fin 19 ⊕ Fin m) :
    ((wordTemporalGraph (alwaysConnWord m r)).snapshot t).Adj u v ↔
      l9SnapAdj ⟨t.val % 9, Nat.mod_lt _ (by decide)⟩ (l9Collapse u) (l9Collapse v) = true := by
  have hfac := timestepFactors_alwaysConnWord m r
  have hlife : (wordTemporalGraph (alwaysConnWord m r)).lifetime = 9 * r := by
    rw [lifetime_wordTemporalGraph, hfac]; simp
  have ht_lt : t.val < 9 * r := hlife ▸ t.isLt
  have hget : (timestepFactors (alwaysConnWord m r))[t.val]'(by
      rw [← lifetime_wordTemporalGraph]; exact t.isLt) =
      alwaysConnFactors m ⟨t.val % 9, Nat.mod_lt _ (by decide)⟩ := by
    simp [hfac]
  rw [wordTemporalGraph_snapshot_adj_iff, alwaysConnWord_adj_iff hm hr, hget, alwaysConnFactors,
    mem_expandFactor_iff, mem_expandFactor_iff]
  simp [l9SnapAdj]

/-- Every vertex of `Fin 19 ⊕ Fin m` appears in `alwaysConnWord m r` (for `r ≥ 1`). -/
theorem alwaysConnWord_represents {m r : ℕ} (hr : 1 ≤ r) :
    (wordGraph (alwaysConnWord m r)).Represents (alwaysConnWord m r) :=
  wordGraph_represents fun v ↦
    (mem_wordPow_iff hr).mpr (List.count_pos_iff.mp (by rw [count_alwaysConnPeriod]; omega))

/-- Every snapshot of `wordTemporalGraph (alwaysConnWord m r)` is connected (for `m ≥ 1, r ≥ 1`).
-/
theorem alwaysConnWord_isAlwaysConnected {m r : ℕ} (hm : 0 < m) (hr : 1 ≤ r) :
    (wordTemporalGraph (alwaysConnWord m r)).IsAlwaysConnected := by
  rw [TemporalGraph.isAlwaysConnected_iff]
  intro t
  set tm : Fin 9 := ⟨t.val % 9, Nat.mod_lt _ (by decide)⟩
  set G := (wordTemporalGraph (alwaysConnWord m r)).snapshot t
  have hadj_of : ∀ u v : Fin 19 ⊕ Fin m,
      l9SnapAdj tm (l9Collapse u) (l9Collapse v) = true → G.Adj u v :=
    fun u v h ↦ (alwaysConnWord_snapshot_adj_iff hm hr t u v).mpr h
  have hreach_inl : ∀ (d : ℕ) (a : Fin 19), l9Dist tm a ≤ d →
      G.Reachable (Sum.inl a) (Sum.inl (l9Root tm)) := by
    intro d
    induction d with
    | zero =>
      intro a ha
      rcases l9Parent_valid tm a with rfl | ⟨_, hlt⟩
      · exact SimpleGraph.Reachable.refl _
      · omega
    | succ d ih =>
      intro a ha
      rcases l9Parent_valid tm a with rfl | ⟨hstep, hlt⟩
      · exact SimpleGraph.Reachable.refl _
      · exact
          (SimpleGraph.Adj.reachable (hadj_of (Sum.inl a) (Sum.inl (l9Parent tm a)) hstep)).trans
            (ih (l9Parent tm a) (by omega))
  have hreach_root : ∀ v : Fin 19 ⊕ Fin m, G.Reachable v (Sum.inl (l9Root tm)) := by
    intro v
    cases v with
    | inl a => exact hreach_inl (l9Dist tm a) a le_rfl
    | inr i =>
      exact SimpleGraph.Adj.reachable
        (hadj_of (Sum.inr i) (Sum.inl (l9Root tm)) (l9X_adj_root tm))
  exact SimpleGraph.Connected.mk fun u v ↦ (hreach_root u).trans (hreach_root v).symm

/-- The minimum degree of `wordGraph (alwaysConnWord m r)` is `1` (witnessed by pendant
`Sum.inl 0`). -/
theorem alwaysConnWord_minDegree {m r : ℕ} (hm : 0 < m) (hr : 1 ≤ r)
    [DecidableRel (wordGraph (alwaysConnWord m r)).Adj] :
    (wordGraph (alwaysConnWord m r)).minDegree = 1 := by
  have hdeg0 : (wordGraph (alwaysConnWord m r)).degree (Sum.inl 0) = 1 := by
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨Sum.inl 1, (alwaysConnWord_adj_iff hm hr _ _).mpr (show l9BaseAdj 0 1 = true by decide),
      fun v hv ↦ ?_⟩
    have hv' : l9BaseAdj (l9Collapse (Sum.inl 0 : Fin 19 ⊕ Fin m)) (l9Collapse v) = true :=
      (alwaysConnWord_adj_iff hm hr _ _).mp hv
    cases v with
    | inl b =>
      have hb' : l9BaseAdj 0 b.castSucc = true := hv'
      have hb : b = 1 := by
        revert hb'; fin_cases b <;> decide
      exact congrArg Sum.inl hb
    | inr i =>
      exact absurd hv' (show l9BaseAdj 0 (Fin.last 19) ≠ true by decide)
  have hle : (wordGraph (alwaysConnWord m r)).minDegree ≤ 1 :=
    (SimpleGraph.minDegree_le_degree _ (Sum.inl 0)).trans hdeg0.le
  have hconn : (wordGraph (alwaysConnWord m r)).Connected := by
    rw [← underlyingGraph_wordTemporalGraph]
    have hlife : (wordTemporalGraph (alwaysConnWord m r)).lifetime = 9 * r := by
      rw [lifetime_wordTemporalGraph, timestepFactors_alwaysConnWord]; simp
    exact (alwaysConnWord_isAlwaysConnected hm hr).underlyingGraph_connected (by omega)
  have hne : (wordGraph (alwaysConnWord m r)).minDegree ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := (SimpleGraph.minDegree_eq_zero_iff).mp h0
    obtain ⟨w, hvw⟩ := exists_ne v
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact hvw rfl
    | cons hadj _ => exact hv _ hadj
  omega

private lemma l9_dist4_le_three (a : Fin 19) : l9Dist 4 a ≤ 3 := by
  fin_cases a <;> decide

private lemma l9_walk_to_root4 {m r : ℕ} (hm : 0 < m) (hr : 1 ≤ r) (v : Fin 19 ⊕ Fin m) :
    ∃ p : (wordGraph (alwaysConnWord m r)).Walk v (Sum.inl 14), p.length ≤ 3 := by
  have hadj_of : ∀ x y : Fin 19 ⊕ Fin m,
      l9SnapAdj 4 (l9Collapse x) (l9Collapse y) = true →
      (wordGraph (alwaysConnWord m r)).Adj x y := by
    intro x y h
    rw [alwaysConnWord_adj_iff hm hr]
    exact (Bool.and_eq_true _ _ |>.mp h).1
  have haux : ∀ (d : ℕ) (a : Fin 19), l9Dist 4 a ≤ d →
      ∃ p : (wordGraph (alwaysConnWord m r)).Walk (Sum.inl a) (Sum.inl 14), p.length ≤ d := by
    intro d
    induction d with
    | zero =>
      intro a ha
      rcases l9Parent_valid 4 a with rfl | ⟨_, hlt⟩
      · exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
      · omega
    | succ d ih =>
      intro a ha
      rcases l9Parent_valid 4 a with rfl | ⟨hstep, hlt⟩
      · exact ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩
      · obtain ⟨q, hq⟩ := ih (l9Parent 4 a) (by omega)
        exact ⟨SimpleGraph.Walk.cons (hadj_of (Sum.inl a) (Sum.inl (l9Parent 4 a)) hstep) q,
          by simp; omega⟩
  cases v with
  | inl a => exact haux 3 a (l9_dist4_le_three a)
  | inr i =>
    have h1 : (wordGraph (alwaysConnWord m r)).Adj (Sum.inr i) (Sum.inl 14) :=
      hadj_of (Sum.inr i) (Sum.inl 14) (l9X_adj_root 4)
    exact ⟨SimpleGraph.Walk.cons h1 SimpleGraph.Walk.nil, by simp⟩

/-- Every vertex of `alwaysConnWord m r` can be explored from any starting vertex whenever
`2 * m + 120 ≤ r`. -/
theorem alwaysConnWord_explorable {m r : ℕ} (hm : 0 < m)
    (hr : 2 * m + 120 ≤ r) (u : Fin 19 ⊕ Fin m) :
    (wordTemporalGraph (alwaysConnWord m r)).Explorable u := by
  have hr1 : 1 ≤ r := by omega
  have hlife : (wordTemporalGraph (alwaysConnWord m r)).lifetime = 9 * r := by
    rw [lifetime_wordTemporalGraph, timestepFactors_alwaysConnWord]; simp
  set G := wordGraph (alwaysConnWord m r)
  have hvisit_aux : ∀ (k : ℕ) (hk : k ≤ 19),
      ∃ p : G.Walk (Sum.inl 14) (Sum.inl 14),
        p.length ≤ 6 * k ∧ ∀ a : Fin 19, a.val < k → Sum.inl a ∈ p.support := by
    intro k hk
    induction k with
    | zero => exact ⟨SimpleGraph.Walk.nil, by simp, fun a ha ↦ by omega⟩
    | succ k ih =>
      obtain ⟨p, hp_len, hp_sup⟩ := ih (by omega)
      let ak : Fin 19 := ⟨k, hk⟩
      obtain ⟨q, hq_len⟩ := l9_walk_to_root4 (m := m) (r := r) hm hr1 (Sum.inl ak)
      refine ⟨p.append (q.reverse.append q), ?_, ?_⟩
      · simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
        omega
      · intro a ha
        rw [SimpleGraph.Walk.mem_support_append_iff]
        by_cases hlt : a.val < k
        · exact Or.inl (hp_sup a hlt)
        · have heq : a = ak := Fin.ext (by change a.val = k; omega)
          subst heq
          right
          rw [SimpleGraph.Walk.mem_support_append_iff]
          exact Or.inr (SimpleGraph.Walk.start_mem_support q)
  have hvisit_inr : ∀ (k : ℕ) (hk : k ≤ m),
      ∃ p : G.Walk (Sum.inl 14) (Sum.inl 14),
        p.length ≤ 2 * k ∧ ∀ i : Fin m, i.val < k → Sum.inr i ∈ p.support := by
    intro k hk
    induction k with
    | zero => exact ⟨SimpleGraph.Walk.nil, by simp, fun i hi ↦ by omega⟩
    | succ k ih =>
      obtain ⟨p, hp_len, hp_sup⟩ := ih (by omega)
      let ik : Fin m := ⟨k, hk⟩
      have hadj : G.Adj (Sum.inl 14) (Sum.inr ik) :=
        (alwaysConnWord_adj_iff hm hr1 _ _).mpr (show l9BaseAdj 14 (Fin.last 19) = true by decide)
      let loop : G.Walk (Sum.inl 14) (Sum.inl 14) :=
        SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil)
      refine ⟨p.append loop, ?_, ?_⟩
      · simp only [SimpleGraph.Walk.length_append, loop, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_nil]
        omega
      · intro i hi
        rw [SimpleGraph.Walk.mem_support_append_iff]
        by_cases hlt : i.val < k
        · exact Or.inl (hp_sup i hlt)
        · have heq : i = ik := Fin.ext (by change i.val = k; omega)
          subst heq
          right
          simp [loop]
  obtain ⟨p0, hp0_len⟩ := l9_walk_to_root4 (m := m) (r := r) hm hr1 u
  obtain ⟨p1, hp1_len, hp1_sup⟩ := hvisit_aux 19 le_rfl
  obtain ⟨p2, hp2_len, hp2_sup⟩ := hvisit_inr m le_rfl
  let hom : G →g (wordTemporalGraph (alwaysConnWord m r)).underlyingGraph :=
    SimpleGraph.Hom.ofLE (le_of_eq (underlyingGraph_wordTemporalGraph _).symm)
  let pFull : (wordTemporalGraph (alwaysConnWord m r)).underlyingGraph.Walk u (Sum.inl 14) :=
    (p0.append (p1.append p2)).map hom
  have hpFull_len : pFull.length ≤ 2 * m + 117 := by
    simp only [pFull, SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_append]
    omega
  have hpFull_sup : ∀ v : Fin 19 ⊕ Fin m, v ∈ pFull.support := by
    intro v
    have hv_orig : v ∈ (p0.append (p1.append p2)).support := by
      rw [SimpleGraph.Walk.mem_support_append_iff]
      right
      rw [SimpleGraph.Walk.mem_support_append_iff]
      cases v with
      | inl a => exact Or.inl (hp1_sup a a.isLt)
      | inr i => exact Or.inr (hp2_sup i i.isLt)
    simpa [pFull, hom, SimpleGraph.Walk.support_map] using hv_orig
  have hex_edge : ∀ a b : Fin 20, l9BaseAdj a b = true →
      ∃ t : Fin 9, l9SnapAdj t a b = true := by
    intro a; fin_cases a <;> decide
  obtain ⟨W, hstart, _, hvis, _⟩ :=
    TemporalWalk.ofStaticWalk_blocks pFull (P := 9) (fun k hk {a b} hadj ↦ by
      rw [underlyingGraph_wordTemporalGraph, alwaysConnWord_adj_iff hm hr1] at hadj
      obtain ⟨tm, htm⟩ := hex_edge (l9Collapse a) (l9Collapse b) hadj
      have hlt : k * 9 + tm.val < (wordTemporalGraph (alwaysConnWord m r)).lifetime := by
        rw [hlife]; omega
      refine ⟨⟨k * 9 + tm.val, hlt⟩,
        by change k * 9 ≤ k * 9 + tm.val; omega,
        by change k * 9 + tm.val < (k + 1) * 9; omega, ?_⟩
      rw [alwaysConnWord_snapshot_adj_iff hm hr1]
      have hmod : (k * 9 + tm.val) % 9 = tm.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt tm.isLt]
      simpa [hmod] using htm)
  exact (TemporalGraph.explorable_iff _ _).mpr
    ⟨W, hstart, (TemporalWalk.explores_iff W).mpr fun v ↦ hvis v (hpFull_sup v)⟩

private lemma l9Potential_wait_iter (u : Fin 20) (t₀ d : ℕ) :
    l9Potential u ⟨(t₀ + d) % 9, Nat.mod_lt _ (by decide)⟩ ≤
      d + l9Potential u ⟨t₀ % 9, Nat.mod_lt _ (by decide)⟩ := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := l9Potential_wait u ⟨(t₀ + d) % 9, Nat.mod_lt _ (by decide)⟩
    have hfin : (⟨((t₀ + d) % 9 + 1) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) =
        ⟨(t₀ + (d + 1)) % 9, Nat.mod_lt _ (by decide)⟩ :=
      Fin.ext (by change ((t₀ + d) % 9 + 1) % 9 = (t₀ + (d + 1)) % 9; omega)
    rw [hfin] at hstep
    omega

/-- **Potential-based exploration lower bound** on `wordTemporalGraph (alwaysConnWord m r)`:
every temporal walk exploring `Fin 19 ⊕ Fin m` requires at least `3 * (m - 1) - 6` timesteps
(i.e. `3 * (m - 1) ≤ W.duration + 6`), regardless of the starting vertex or lifetime `9 * r`. -/
theorem alwaysConnWord_exploration_lower_bound {m r : ℕ} (hm : 0 < m) (hr : 1 ≤ r)
    (W : TemporalWalk (wordTemporalGraph (alwaysConnWord m r))) (hexp : W.Explores) :
    3 * (m - 1) ≤ W.duration + 6 := by
  classical
  let endTime : Fin (W.stepCount + 1) → ℕ := fun k ↦
    if hk : 0 < k.val then
      (W.time ⟨k.val - 1, by omega⟩).val + 1
    else
      0
  let entries : ℕ → ℕ := fun k ↦
    ((Finset.univ : Finset (Fin W.stepCount)).filter
      fun i ↦ i.val < k ∧ ∃ j : Fin m, W.vertex i.succ = Sum.inr j).card
  have hpot : ∀ (k : ℕ) (hk : k ≤ W.stepCount),
      3 * entries k +
        l9Potential (l9Collapse (W.vertex ⟨k, by omega⟩))
          ⟨endTime ⟨k, by omega⟩ % 9, Nat.mod_lt _ (by decide)⟩ ≤
        endTime ⟨k, by omega⟩ + l9Potential (l9Collapse (W.vertex 0)) 0 := by
    intro k hk
    induction k with
    | zero =>
      have h0 : entries 0 = 0 := by simp [entries]
      simp [h0, endTime]
    | succ k ih =>
      have ih' := ih (by omega)
      let ik : Fin W.stepCount := ⟨k, hk⟩
      have hprev_le : endTime ⟨k, by omega⟩ ≤ (W.time ik).val := by
        simp only [endTime]
        split_ifs with hk0
        · have hlt : W.time ⟨k - 1, by omega⟩ < W.time ik :=
            W.strictMono_time (by change k - 1 < k; omega)
          exact hlt
        · exact Nat.zero_le _
      have hwait := l9Potential_wait_iter (l9Collapse (W.vertex ⟨k, by omega⟩))
        (endTime ⟨k, by omega⟩) ((W.time ik).val - endTime ⟨k, by omega⟩)
      have hadd_eq : endTime ⟨k, by omega⟩ + ((W.time ik).val - endTime ⟨k, by omega⟩) =
          (W.time ik).val := Nat.add_sub_cancel' hprev_le
      rw [hadd_eq] at hwait
      have hadj_snap := W.adj_step ik
      rw [alwaysConnWord_snapshot_adj_iff hm hr] at hadj_snap
      have hstep := l9Potential_step (l9Collapse (W.vertex ik.castSucc))
        (l9Collapse (W.vertex ik.succ)) ⟨(W.time ik).val % 9, Nat.mod_lt _ (by decide)⟩ hadj_snap
      have hfin : (⟨((W.time ik).val % 9 + 1) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) =
          ⟨((W.time ik).val + 1) % 9, Nat.mod_lt _ (by decide)⟩ :=
        Fin.ext (by change ((W.time ik).val % 9 + 1) % 9 = ((W.time ik).val + 1) % 9; omega)
      rw [hfin] at hstep
      have hend_succ : endTime ⟨k + 1, by omega⟩ = (W.time ik).val + 1 := by
        simp only [endTime, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
        rfl
      have hentries : entries (k + 1) = entries k +
          (if ∃ j : Fin m, W.vertex ik.succ = Sum.inr j then 1 else 0) := by
        unfold entries
        by_cases hcond : ∃ j : Fin m, W.vertex ik.succ = Sum.inr j
        · simp only [hcond, ↓reduceIte]
          have hset :
              ((Finset.univ : Finset (Fin W.stepCount)).filter
                fun i ↦ i.val < k + 1 ∧ ∃ j : Fin m, W.vertex i.succ = Sum.inr j) =
              insert ik ((Finset.univ : Finset (Fin W.stepCount)).filter
                fun i ↦ i.val < k ∧ ∃ j : Fin m, W.vertex i.succ = Sum.inr j) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hlt, hj⟩
              by_cases hik : i = ik
              · exact Or.inl hik
              · right
                have hne : i.val ≠ k := fun h ↦ hik (Fin.ext h)
                exact ⟨by omega, hj⟩
            · rintro (rfl | ⟨hlt, hj⟩)
              · exact ⟨Nat.lt_succ_self k, hcond⟩
              · exact ⟨Nat.lt_succ_of_lt hlt, hj⟩
          have hnotmem : ik ∉ ((Finset.univ : Finset (Fin W.stepCount)).filter
              fun i ↦ i.val < k ∧ ∃ j : Fin m, W.vertex i.succ = Sum.inr j) := by
            simp [ik]
          rw [hset, Finset.card_insert_of_notMem hnotmem]
        · simp only [hcond, ↓reduceIte, Nat.add_zero]
          congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hj⟩
            have hne : i ≠ ik := fun h ↦ hcond (h ▸ hj)
            have hne' : i.val ≠ k := fun h ↦ hne (Fin.ext h)
            exact ⟨by omega, hj⟩
          · rintro ⟨hlt, hj⟩
            exact ⟨Nat.lt_succ_of_lt hlt, hj⟩
      have hterm :
          (if ∃ j : Fin m, W.vertex ik.succ = Sum.inr j then 3 else 0) =
          (if l9Collapse (W.vertex ik.castSucc) ≠ Fin.last 19 ∧
              l9Collapse (W.vertex ik.succ) = Fin.last 19 then 3 else 0) := by
        by_cases hcond : ∃ j : Fin m, W.vertex ik.succ = Sum.inr j
        · obtain ⟨j, hj⟩ := hcond
          have hcol_succ : l9Collapse (W.vertex ik.succ) = Fin.last 19 := by
            rw [hj]; rfl
          have hcol_cast : l9Collapse (W.vertex ik.castSucc) ≠ Fin.last 19 := by
            intro h19
            rw [h19, hcol_succ] at hadj_snap
            have hfalse : l9SnapAdj ⟨(W.time ik).val % 9, Nat.mod_lt _ (by decide)⟩
                (Fin.last 19) (Fin.last 19) = false := by
              generalize (⟨(W.time ik).val % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = tm
              fin_cases tm <;> decide
            exact absurd hadj_snap (by rw [hfalse]; decide)
          split_ifs with ha hb
          · rfl
          · exact absurd ⟨hcol_cast, hcol_succ⟩ hb
          · exact absurd ⟨j, hj⟩ ha
          · rfl
        · have hnot19 : l9Collapse (W.vertex ik.succ) ≠ Fin.last 19 := by
            cases hv : W.vertex ik.succ with
            | inl a => simp [l9Collapse, Fin.ext_iff, Nat.ne_of_lt a.isLt]
            | inr j => exact absurd ⟨j, hv⟩ hcond
          have hnot_and : ¬ (l9Collapse (W.vertex ik.castSucc) ≠ Fin.last 19 ∧
              l9Collapse (W.vertex ik.succ) = Fin.last 19) := fun h ↦ hnot19 h.2
          simp only [hcond, hnot_and, ↓reduceIte]
      have hmul : 3 * (entries k + (if ∃ j : Fin m, W.vertex ik.succ = Sum.inr j then 1 else 0)) =
          3 * entries k + (if ∃ j : Fin m, W.vertex ik.succ = Sum.inr j then 3 else 0) := by
        split_ifs <;> omega
      have hv_cast : (⟨k, by omega⟩ : Fin (W.stepCount + 1)) = ik.castSucc := rfl
      have hv_succ : (⟨k + 1, by omega⟩ : Fin (W.stepCount + 1)) = ik.succ := rfl
      rw [hend_succ, hentries, hmul, hterm, hv_succ]
      rw [hv_cast] at ih' hwait hprev_le
      omega
  have hpot_end := hpot W.stepCount le_rfl
  have hend_eq : endTime ⟨W.stepCount, Nat.lt_succ_self _⟩ = W.duration := by
    by_cases hpos : 0 < W.stepCount
    · simp only [endTime, hpos, ↓reduceDIte, W.duration_of_pos hpos]
    · have h0 : W.stepCount = 0 := by omega
      simp [endTime, h0, W.duration_of_eq_zero h0]
  rw [hend_eq] at hpot_end
  have hphi_le : l9Potential (l9Collapse (W.vertex 0)) 0 ≤ 6 := l9Potential_le_six _ _
  have hentries_ge : m - 1 ≤ entries W.stepCount := by
    let S : Finset (Fin m) :=
      Finset.univ.filter fun j ↦ (Sum.inr j : Fin 19 ⊕ Fin m) ≠ W.vertex 0
    have hScard : m - 1 ≤ S.card := by
      cases hv0 : W.vertex 0 with
      | inl _ =>
        have hS : S = Finset.univ := by ext j; simp [S, hv0]
        rw [hS, Finset.card_univ, Fintype.card_fin]
        omega
      | inr j₀ =>
        have hS : S = Finset.univ.erase j₀ := by ext j; simp [S, hv0]
        rw [hS, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    have hmap : ∀ j ∈ S, ∃ i : Fin W.stepCount,
        (i.val < W.stepCount ∧ ∃ j' : Fin m, W.vertex i.succ = Sum.inr j') ∧
        W.vertex i.succ = Sum.inr j := by
      intro j hj
      obtain ⟨k, hk⟩ := (TemporalWalk.visits_iff W _).mp
        ((TemporalWalk.explores_iff W).mp hexp (Sum.inr j))
      have hk0 : k ≠ 0 := by
        intro h0
        rw [h0] at hk
        exact (Finset.mem_filter.mp hj).2 hk.symm
      have hkpos : 0 < k.val := Nat.pos_of_ne_zero (fun h ↦ hk0 (Fin.ext h))
      let i : Fin W.stepCount := ⟨k.val - 1, by omega⟩
      have hisucc : i.succ = k := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
      exact ⟨i, ⟨i.isLt, j, hisucc ▸ hk⟩, hisucc ▸ hk⟩
    let g : S → ((Finset.univ : Finset (Fin W.stepCount)).filter
        fun i ↦ i.val < W.stepCount ∧ ∃ j : Fin m, W.vertex i.succ = Sum.inr j) :=
      fun j ↦ ⟨Classical.choose (hmap j.1 j.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Classical.choose_spec (hmap j.1 j.2)).1⟩⟩
    have hginj : Function.Injective g := by
      intro j₁ j₂ heq
      have hval : (g j₁).val = (g j₂).val := congrArg Subtype.val heq
      have h1 := (Classical.choose_spec (hmap j₁.1 j₁.2)).2
      have h2 := (Classical.choose_spec (hmap j₂.1 j₂.2)).2
      change W.vertex (g j₁).val.succ = Sum.inr j₁.1 at h1
      change W.vertex (g j₂).val.succ = Sum.inr j₂.1 at h2
      rw [hval] at h1
      exact Subtype.ext (Sum.inr.inj (h1.symm.trans h2))
    have hle := Fintype.card_le_of_injective g hginj
    simp only [Fintype.card_coe] at hle
    exact hScard.trans hle
  omega

/-- Periodic, uniform, arbitrarily-long counterexample to Lemma 2:
for every `m ≥ 1` and `r ≥ 1`, `alwaysConnWord m r` has minimum degree `1`, is always connected
with lifetime `9 * r`, contains edge `(Sum.inl 17, Sum.inr 0)`, yet that edge is absent in
timesteps `0, 1, 2` (3 consecutive timesteps, exceeding `δ + 1 = 2`). -/
theorem alwaysConnWord_not_min_gaps {m r : ℕ} (hm : 0 < m) (hr : 1 ≤ r) :
    (wordGraph (alwaysConnWord m r)).Adj (Sum.inl 17) (Sum.inr ⟨0, hm⟩) ∧
    ∀ t : Fin 3,
      ¬ ((wordTemporalGraph (alwaysConnWord m r)).snapshot
          ⟨t.val, by
            rw [lifetime_wordTemporalGraph, timestepFactors_alwaysConnWord]; simp; omega⟩).Adj
        (Sum.inl 17) (Sum.inr ⟨0, hm⟩) := by
  refine ⟨(alwaysConnWord_adj_iff hm hr _ _).mpr
    (show l9BaseAdj 17 (Fin.last 19) = true by decide), fun t hadj ↦ ?_⟩
  rw [alwaysConnWord_snapshot_adj_iff hm hr] at hadj
  fin_cases t <;> simp [l9SnapAdj, l9Collapse, l9BaseFactors, l9BaseAdj, l9BaseNeighbors] at hadj

/-- **Disproof of Theorem 1**:
There exists a uniform, periodic word `w` over a finite vertex type `V` (with `|V| = 67` and
lifetime `T = 1944`) such that:
1. `w` represents `wordGraph w` (every vertex appears `1080` times),
2. `wordTemporalGraph w` is always connected,
3. `wordTemporalGraph w` IS explorable from every starting vertex `u : V`,
4. `(wordGraph w).minDegree = 1`, and
5. NO starting vertex `u : V` admits an exploration walk within
   `2 * (wordGraph w).minDegree * Fintype.card V` (= `134`) timesteps. -/
theorem not_always_connected_exploration_bound :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (w : List V)
      (_ : DecidableRel (wordGraph w).Adj),
      (wordGraph w).Represents w ∧
      (wordTemporalGraph w).IsAlwaysConnected ∧
      (∀ u : V, (wordTemporalGraph w).Explorable u) ∧
      (wordGraph w).minDegree = 1 ∧
      ∀ u : V, ¬ (wordTemporalGraph w).ExplorableWithin u
        (2 * (wordGraph w).minDegree * Fintype.card V) := by
  classical
  refine ⟨Fin 19 ⊕ Fin 48, inferInstance, inferInstance, alwaysConnWord 48 216, inferInstance,
    alwaysConnWord_represents (by omega),
    alwaysConnWord_isAlwaysConnected (by omega) (by omega),
    alwaysConnWord_explorable (by omega) (by omega),
    alwaysConnWord_minDegree (by omega) (by omega), ?_⟩
  intro u hwithin
  obtain ⟨W, _, hexp, hdur⟩ := (TemporalGraph.explorableWithin_iff _ _ _).mp hwithin
  have hmin : (wordGraph (alwaysConnWord 48 216)).minDegree = 1 :=
    alwaysConnWord_minDegree (by omega) (by omega)
  have hcard : Fintype.card (Fin 19 ⊕ Fin 48) = 67 := by decide
  rw [hmin, hcard] at hdur
  have hlb := alwaysConnWord_exploration_lower_bound (m := 48) (r := 216) (by omega) (by omega)
    W hexp
  omega

/-- Public standing-hypothesis non-vacuity witness for Section 3: there exists a nontrivial
always-connected word-representable temporal graph (`alwaysConnWord 1 130` on 20 vertices with
lifetime 1170) satisfying all hypotheses of Lemma 1, Corollary 1, Lemma 2, and Theorem 1. -/
theorem always_connected_standing_hypotheses_nonvacuous :
    ∃ (w : List (Fin 19 ⊕ Fin 1)),
      (wordGraph w).Represents w ∧
      (wordTemporalGraph w).IsAlwaysConnected ∧
      (∀ u, (wordTemporalGraph w).Explorable u) ∧
      2 < (wordTemporalGraph w).lifetime := by
  refine ⟨alwaysConnWord 1 130, alwaysConnWord_represents (by omega),
    alwaysConnWord_isAlwaysConnected (by omega) (by omega),
    alwaysConnWord_explorable (by omega) (by omega), ?_⟩
  rw [lifetime_wordTemporalGraph, timestepFactors_alwaysConnWord]; simp

end RefuteTheorem1

end Papers.arxiv_2502_07496
