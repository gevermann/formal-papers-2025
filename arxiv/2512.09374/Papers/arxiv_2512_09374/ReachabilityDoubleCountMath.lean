module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.ReachabilityCatalyticCore
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Weighted Layered Double-Counting Combinatorics (`reach.tex`)

Defines `tailPathWeight`, `updateBest`, `layerMinDist`, `bestPredDistPrefix`, `bestPredDist`,
`minPredCount`, `layerReachPrefix`, `layerSumPrefix`, `layerReachCount`, `layerDistSum`, and
`bestTriplePrefix`, and proves `bestPredDistPrefix_eq_some_iff`, `bestTriplePrefix_spec`,
`layerMinDist_eq_some_iff`, `layerMinDist_eq_none_iff`, `isMinIsolating_succ_iff`, and
`isMinIsolatingBlocks_iff_all_layers`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity

section LayeredDoubleCountMath

/-- Tail-sum vertex weight of a layered path (all vertices after the source vertex). -/
@[expose] def tailPathWeight {V : Type*} {G : Cslib.LayeredDigraph V}
    (w : V → ℕ) {a b : V} (p : G.Path a b) : ℕ :=
  (p.vertices.tail.map w).sum

theorem tailPathWeight_nil {V : Type*} {G : Cslib.LayeredDigraph V}
    (w : V → ℕ) (a : V) :
    let _ := G.toQuiver
    tailPathWeight w (Quiver.Path.nil : G.Path a a) = 0 := by
  let _ := G.toQuiver
  simp [tailPathWeight]

theorem tailPathWeight_cons {V : Type*} {G : Cslib.LayeredDigraph V}
    (w : V → ℕ) {a u v : V} (q : G.Path a u) (e : @Quiver.Hom V G.toQuiver u v) :
    tailPathWeight w (@Quiver.Path.cons V G.toQuiver _ _ _ q e) = tailPathWeight w q + w v := by
  let _ := G.toQuiver
  have hne : q.vertices ≠ [] := Quiver.Path.vertices_ne_nil q
  cases hq : q.vertices with
  | nil => exact absurd hq hne
  | cons x xs =>
    change ((Quiver.Path.vertices (q.cons e)).tail.map w).sum = (q.vertices.tail.map w).sum + w v
    rw [Quiver.Path.vertices_cons, List.concat_eq_append]
    change ((q.vertices ++ [v]).tail.map w).sum = (q.vertices.tail.map w).sum + w v
    rw [hq]
    simp

theorem tailPathWeight_cast_end {V : Type*} {G : Cslib.LayeredDigraph V}
    (w : V → ℕ) {a b b' : V} (h : b = b') (p : G.Path a b) :
    tailPathWeight w (h ▸ p) = tailPathWeight w p := by
  subst h; rfl

theorem tailPathWeight_eq_internal_add_end {V : Type*} {G : Cslib.LayeredDigraph V}
    (w : V → ℕ) {a b : V} (p : G.Path a b) (hlt : G.layer a < G.layer b) :
    tailPathWeight w p = p.internalWeight w + w b := by
  let _ := G.toQuiver
  have hfull := fullPathWeight_eq_internal w p hlt
  have hne : p.vertices ≠ [] := Quiver.Path.vertices_ne_nil p
  have hhead : p.vertices.head? = some a := Quiver.Path.vertices_head? p
  cases hp : p.vertices with
  | nil => exact absurd hp hne
  | cons x xs =>
    rw [hp] at hhead
    have hxa : x = a := Option.some.inj hhead
    subst hxa
    rw [fullPathWeight_eq] at hfull
    unfold tailPathWeight
    rw [hp] at hfull ⊢
    simp only [List.tail_cons, List.map_cons, List.sum_cons] at hfull ⊢
    omega

theorem fullPathWeight_eq_start_add_tail {V : Type*} {G : Cslib.LayeredDigraph V}
    (w : V → ℕ) {a b : V} (p : G.Path a b) :
    fullPathWeight w p = w a + tailPathWeight w p := by
  let _ := G.toQuiver
  have hne : p.vertices ≠ [] := Quiver.Path.vertices_ne_nil p
  have hhead : p.vertices.head? = some a := Quiver.Path.vertices_head? p
  cases hp : p.vertices with
  | nil => exact absurd hp hne
  | cons x xs =>
    rw [hp] at hhead
    have hxa : x = a := Option.some.inj hhead
    subst hxa
    rw [fullPathWeight_eq]; unfold tailPathWeight
    rw [hp]
    simp

theorem isMinIsolatingPair_tail_iff_internal {V : Type*} {G : Cslib.LayeredDigraph V}
    (w : V → ℕ) (a b : V) :
    (∀ p q : G.Path a b,
      (∀ r : G.Path a b, tailPathWeight w p ≤ tailPathWeight w r) →
      (∀ r : G.Path a b, tailPathWeight w q ≤ tailPathWeight w r) → p = q) ↔
    IsMinIsolatingPair G w a b := by
  by_cases hlt : G.layer a < G.layer b
  · constructor <;> intro h p q hp hq <;> apply h p q <;> intro r
    · have := hp r
      rw [tailPathWeight_eq_internal_add_end w p hlt,
        tailPathWeight_eq_internal_add_end w r hlt]; omega
    · have := hq r
      rw [tailPathWeight_eq_internal_add_end w q hlt,
        tailPathWeight_eq_internal_add_end w r hlt]; omega
    · have := hp r
      rw [tailPathWeight_eq_internal_add_end w p hlt,
        tailPathWeight_eq_internal_add_end w r hlt] at this; omega
    · have := hq r
      rw [tailPathWeight_eq_internal_add_end w q hlt,
        tailPathWeight_eq_internal_add_end w r hlt] at this; omega
  · constructor <;> intro _ p q _ _
    · exact LayeredDigraph.Path.eq_of_layer_le_succ (by omega) p q
    · exact LayeredDigraph.Path.eq_of_layer_le_succ (by omega) p q

/-- Update accumulator `(found, bestW, unique)` with a candidate predecessor distance `d`. -/
@[expose] def updateBest (acc : Bool × ℕ × Bool) (d : ℕ) : Bool × ℕ × Bool :=
  if !acc.1 then (true, d, true)
  else if d < acc.2.1 then (true, d, true)
  else if d = acc.2.1 then (true, acc.2.1, false)
  else acc

theorem updateBest_eq (acc : Bool × ℕ × Bool) (d : ℕ) :
    updateBest acc d =
      if !acc.1 then (true, d, true)
      else if d < acc.2.1 then (true, d, true)
      else if d = acc.2.1 then (true, acc.2.1, false)
      else acc := rfl

/-- Exact minimum `tailPathWeight` from `(l₀, s)` to `(l₀ + k, v)`, computed recursively on `k`. -/
@[expose] def layerMinDist (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ)
    (l₀ s : ℕ) : ℕ → ℕ → Option ℕ
  | 0, v => if v = s then some 0 else none
  | k + 1, v =>
    let best := (List.range G.width).foldl (fun (acc : Option ℕ) u =>
      if G.edge (l₀ + k) u v then
        match layerMinDist G w l₀ s k u with
        | none => acc
        | some d =>
          match acc with
          | none => some d
          | some b => some (min b d)
      else acc) none
    best.map (· + w (l₀ + k + 1) v)

theorem layerMinDist_zero (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ) (l₀ s v : ℕ) :
    layerMinDist G w l₀ s 0 v = if v = s then some 0 else none := rfl

/-- Prefix minimum predecessor distance over `u < m` with `G.edge (l₀ + k) u v = true`. -/
@[expose] def bestPredDistPrefix (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ)
    (l₀ s k v m : ℕ) : Option ℕ :=
  (List.range m).foldl (fun (acc : Option ℕ) u =>
    if G.edge (l₀ + k) u v then
      match layerMinDist G w l₀ s k u with
      | none => acc
      | some d =>
        match acc with
        | none => some d
        | some b => some (min b d)
    else acc) none

/-- Minimum predecessor distance among `u < G.width` with `G.edge (l₀ + k) u v = true`. -/
@[expose] def bestPredDist (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ)
    (l₀ s k v : ℕ) : Option ℕ :=
  bestPredDistPrefix G w l₀ s k v G.width

theorem bestPredDist_eq (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ) (l₀ s k v : ℕ) :
    bestPredDist G w l₀ s k v = bestPredDistPrefix G w l₀ s k v G.width := rfl

theorem layerMinDist_succ (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ) (l₀ s k v : ℕ) :
    layerMinDist G w l₀ s (k + 1) v = (bestPredDist G w l₀ s k v).map (· + w (l₀ + k + 1) v) :=
  rfl

theorem bestPredDistPrefix_succ (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ) (l₀ s k v m : ℕ) :
    bestPredDistPrefix G w l₀ s k v (m + 1) =
      if G.edge (l₀ + k) m v then
        match layerMinDist G w l₀ s k m with
        | none => bestPredDistPrefix G w l₀ s k v m
        | some d =>
          match bestPredDistPrefix G w l₀ s k v m with
          | none => some d
          | some b => some (min b d)
      else bestPredDistPrefix G w l₀ s k v m := by
  unfold bestPredDistPrefix
  rw [List.range_succ, List.foldl_append]
  rfl

/-- Number of predecessors `u < G.width` with edge `(l₀ + k, u) → (l₀ + k + 1, v)` attaining
minimum distance `d`. -/
@[expose] def minPredCount (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ)
    (l₀ s k v d : ℕ) : ℕ :=
  ((List.range G.width).filter fun u =>
    G.edge (l₀ + k) u v && decide (layerMinDist G w l₀ s k u = some d)).length

/-- Prefix reachability count over `u < m` at layer `l₀ + k`. -/
@[expose] def layerReachPrefix (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ)
    (l₀ s k m : ℕ) : ℕ :=
  ((List.range m).filter fun u => (layerMinDist G w l₀ s k u).isSome).length

theorem layerReachPrefix_eq (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ) (l₀ s k m : ℕ) :
    layerReachPrefix G w l₀ s k m =
      ((List.range m).filter fun u => (layerMinDist G w l₀ s k u).isSome).length := rfl

theorem layerReachPrefix_zero (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ) (l₀ s k : ℕ) :
    layerReachPrefix G w l₀ s k 0 = 0 := rfl

/-- Prefix sum of minimum `tailPathWeight`s over `u < m` at layer `l₀ + k`. -/
@[expose] def layerSumPrefix (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ)
    (l₀ s k m : ℕ) : ℕ :=
  ((List.range m).map fun u => (layerMinDist G w l₀ s k u).getD 0).sum

theorem layerSumPrefix_zero (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ) (l₀ s k : ℕ) :
    layerSumPrefix G w l₀ s k 0 = 0 := rfl

/-- Total reachability count at layer `l₀ + k`. -/
@[expose] def layerReachCount (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ) (l₀ s k : ℕ) : ℕ :=
  layerReachPrefix G w l₀ s k G.width

theorem layerReachCount_eq (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ) (l₀ s k : ℕ) :
    layerReachCount G w l₀ s k = layerReachPrefix G w l₀ s k G.width := rfl

/-- Total sum of minimum `tailPathWeight`s at layer `l₀ + k`. -/
@[expose] def layerDistSum (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ) (l₀ s k : ℕ) : ℕ :=
  layerSumPrefix G w l₀ s k G.width

theorem layerDistSum_eq (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ) (l₀ s k : ℕ) :
    layerDistSum G w l₀ s k = layerSumPrefix G w l₀ s k G.width := rfl

/-- Prefix `updateBest` fold over `u < m` at layer `l₀ + k` for target vertex `v`. -/
@[expose] def bestTriplePrefix (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ)
    (l₀ s k v m : ℕ) : Bool × ℕ × Bool :=
  (List.range m).foldl (fun acc u =>
    if G.edge (l₀ + k) u v then
      match layerMinDist G w l₀ s k u with
      | none => acc
      | some d => updateBest acc d
    else acc) (false, 0, true)

theorem bestTriplePrefix_zero (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ) (l₀ s k v : ℕ) :
    bestTriplePrefix G w l₀ s k v 0 = (false, 0, true) := rfl

theorem layerReachPrefix_succ (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ) (l₀ s k m : ℕ) :
    layerReachPrefix G w l₀ s k (m + 1) =
      layerReachPrefix G w l₀ s k m +
        if (layerMinDist G w l₀ s k m).isSome then 1 else 0 := by
  unfold layerReachPrefix
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : layerMinDist G w l₀ s k m <;> simp [h]

theorem layerSumPrefix_succ (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ) (l₀ s k m : ℕ) :
    layerSumPrefix G w l₀ s k (m + 1) =
      layerSumPrefix G w l₀ s k m + (layerMinDist G w l₀ s k m).getD 0 := by
  unfold layerSumPrefix
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem bestTriplePrefix_succ (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ) (l₀ s k v m : ℕ) :
    bestTriplePrefix G w l₀ s k v (m + 1) =
      if G.edge (l₀ + k) m v then
        match layerMinDist G w l₀ s k m with
        | none => bestTriplePrefix G w l₀ s k v m
        | some d => updateBest (bestTriplePrefix G w l₀ s k v m) d
      else bestTriplePrefix G w l₀ s k v m := by
  unfold bestTriplePrefix
  rw [List.range_succ, List.foldl_append]
  rfl

theorem layerReachCount_zero (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ)
    {l₀ s : ℕ} (hs : s < G.width) :
    layerReachCount G w l₀ s 0 = 1 := by
  have haux : ∀ m, layerReachPrefix G w l₀ s 0 m = if s < m then 1 else 0 := by
    intro m
    induction m with
    | zero => simp [layerReachPrefix]
    | succ m ih =>
      rw [layerReachPrefix_succ, ih]
      unfold layerMinDist
      by_cases hms : m = s
      · subst hms; simp
      · have hsm : (s < m + 1) ↔ (s < m) := by omega
        simp [hms, hsm]
  rw [layerReachCount, haux]
  simp [hs]

theorem layerDistSum_zero (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ) (l₀ s : ℕ) :
    layerDistSum G w l₀ s 0 = 0 := by
  have haux : ∀ m, layerSumPrefix G w l₀ s 0 m = 0 := by
    intro m
    induction m with
    | zero => simp [layerSumPrefix]
    | succ m ih =>
      rw [layerSumPrefix_succ, ih, zero_add]
      unfold layerMinDist
      split_ifs <;> rfl
  exact haux G.width

theorem bestPredDistPrefix_eq_none_iff (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ)
    (l₀ s k v m : ℕ) :
    bestPredDistPrefix G w l₀ s k v m = none ↔
      ∀ u < m, G.edge (l₀ + k) u v = true → layerMinDist G w l₀ s k u = none := by
  induction m with
  | zero => simp [bestPredDistPrefix]
  | succ m ih =>
    rw [bestPredDistPrefix_succ]
    by_cases hem : G.edge (l₀ + k) m v = true
    · simp only [hem, ↓reduceIte]
      cases hlm : layerMinDist G w l₀ s k m with
      | none =>
        rw [ih]
        constructor
        · intro h u hu heu
          by_cases heq : u = m
          · subst heq; exact hlm
          · exact h u (by omega) heu
        · intro h u hu heu; exact h u (by omega) heu
      | some dm =>
        constructor
        · intro h
          cases hp : bestPredDistPrefix G w l₀ s k v m <;> rw [hp] at h <;> cases h
        · intro h
          have := h m (Nat.lt_succ_self m) hem
          rw [hlm] at this; cases this
    · simp only [Bool.eq_false_iff.mpr hem, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      constructor
      · intro h u hu heu
        by_cases heq : u = m
        · subst heq; exact absurd heu hem
        · exact h u (by omega) heu
      · intro h u hu heu; exact h u (by omega) heu

theorem bestPredDistPrefix_eq_some_iff (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ)
    (l₀ s k v m d : ℕ) :
    bestPredDistPrefix G w l₀ s k v m = some d ↔
      (∃ u < m, G.edge (l₀ + k) u v = true ∧ layerMinDist G w l₀ s k u = some d) ∧
      (∀ u < m, G.edge (l₀ + k) u v = true →
        ∀ du, layerMinDist G w l₀ s k u = some du → d ≤ du) := by
  induction m generalizing d with
  | zero => simp [bestPredDistPrefix]
  | succ m ih =>
    rw [bestPredDistPrefix_succ]
    by_cases hem : G.edge (l₀ + k) m v = true
    · simp only [hem, ↓reduceIte]
      cases hlm : layerMinDist G w l₀ s k m with
      | none =>
        rw [ih d]
        constructor
        · rintro ⟨⟨u, hu, heu, hlu⟩, hle⟩
          refine ⟨⟨u, by omega, heu, hlu⟩, fun u' hu' heu' du' hdu' => ?_⟩
          by_cases heq : u' = m
          · subst heq; rw [hlm] at hdu'; cases hdu'
          · exact hle u' (by omega) heu' du' hdu'
        · rintro ⟨⟨u, hu, heu, hlu⟩, hle⟩
          by_cases heq : u = m
          · subst heq; rw [hlm] at hlu; cases hlu
          · exact ⟨⟨u, by omega, heu, hlu⟩, fun u' hu' => hle u' (by omega)⟩
      | some dm =>
        cases hp : bestPredDistPrefix G w l₀ s k v m with
        | none =>
          have hall := (bestPredDistPrefix_eq_none_iff G w l₀ s k v m).mp hp
          constructor
          · intro h; injection h with h'; subst h'
            refine ⟨⟨m, by omega, hem, hlm⟩, fun u' hu' heu' du' hdu' => ?_⟩
            by_cases heq : u' = m
            · subst heq; rw [hlm] at hdu'; injection hdu' with h''; omega
            · have := hall u' (by omega) heu'; rw [this] at hdu'; cases hdu'
          · rintro ⟨⟨u, hu, heu, hlu⟩, _⟩
            by_cases heq : u = m
            · subst heq; rw [hlm] at hlu; injection hlu with h'; simp [h']
            · have := hall u (by omega) heu; rw [this] at hlu; cases hlu
        | some b =>
          obtain ⟨⟨ub, hubm, heub, hlub⟩, hleb⟩ := (ih b).mp hp
          constructor
          · intro h; injection h with h'; subst h'
            constructor
            · by_cases hle : b ≤ dm
              · rw [Nat.min_eq_left hle]; exact ⟨ub, by omega, heub, hlub⟩
              · rw [Nat.min_eq_right (by omega)]; exact ⟨m, by omega, hem, hlm⟩
            · intro u' hu' heu' du' hdu'
              by_cases heq : u' = m
              · subst heq; rw [hlm] at hdu'; injection hdu' with h''; omega
              · have := hleb u' (by omega) heu' du' hdu'; omega
          · rintro ⟨⟨u, hu, heu, hlu⟩, hle⟩
            have hdb : d ≤ b := hle ub (by omega) heub b hlub
            have hdm : d ≤ dm := hle m (by omega) hem dm hlm
            have hge : min b dm ≤ d := by
              by_cases heq : u = m
              · subst heq; rw [hlm] at hlu; injection hlu with h'
                exact h' ▸ Nat.min_le_right b dm
              · exact (Nat.min_le_left b dm).trans (hleb u (by omega) heu d hlu)
            exact congrArg some (le_antisymm hge (le_min hdb hdm))
    · simp only [Bool.eq_false_iff.mpr hem, Bool.false_eq_true, ↓reduceIte]
      rw [ih d]
      constructor
      · rintro ⟨⟨u, hu, heu, hlu⟩, hle⟩
        refine ⟨⟨u, by omega, heu, hlu⟩, fun u' hu' heu' du' hdu' => ?_⟩
        by_cases heq : u' = m
        · subst heq; exact absurd heu' hem
        · exact hle u' (by omega) heu' du' hdu'
      · rintro ⟨⟨u, hu, heu, hlu⟩, hle⟩
        by_cases heq : u = m
        · subst heq; exact absurd heu hem
        · exact ⟨⟨u, by omega, heu, hlu⟩, fun u' hu' => hle u' (by omega)⟩

theorem bestPredDist_eq_some_iff (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ)
    (l₀ s k v d : ℕ) :
    bestPredDist G w l₀ s k v = some d ↔
      (∃ u < G.width, G.edge (l₀ + k) u v = true ∧ layerMinDist G w l₀ s k u = some d) ∧
      (∀ u < G.width, G.edge (l₀ + k) u v = true →
        ∀ du, layerMinDist G w l₀ s k u = some du → d ≤ du) :=
  bestPredDistPrefix_eq_some_iff G w l₀ s k v G.width d

/-- Prefix characterization of `bestTriplePrefix` vs `bestPredDistPrefix` and predecessor counts. -/
theorem bestTriplePrefix_spec (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ) (l₀ s k v : ℕ) :
    ∀ m,
      let t := bestTriplePrefix G w l₀ s k v m
      (bestPredDistPrefix G w l₀ s k v m = none → t.1 = false) ∧
      (∀ d, bestPredDistPrefix G w l₀ s k v m = some d →
        t.1 = true ∧ t.2.1 = d ∧
        (t.2.2 = true ↔
          ((List.range m).filter fun u =>
            G.edge (l₀ + k) u v && decide (layerMinDist G w l₀ s k u = some d)).length = 1)) := by
  intro m
  induction m with
  | zero => exact ⟨fun _ => rfl, fun d hd => by simp [bestPredDistPrefix] at hd⟩
  | succ m ih =>
    have hfilt_succ : ∀ d,
        ((List.range (m + 1)).filter fun u =>
          G.edge (l₀ + k) u v && decide (layerMinDist G w l₀ s k u = some d)).length =
        ((List.range m).filter fun u =>
          G.edge (l₀ + k) u v && decide (layerMinDist G w l₀ s k u = some d)).length +
          if G.edge (l₀ + k) m v && decide (layerMinDist G w l₀ s k m = some d) then 1 else 0 := by
      intro d
      rw [List.range_succ, List.filter_append, List.length_append]
      split_ifs with h <;> simp [h]
    have hfilt_zero : ∀ d, (∀ u < m, G.edge (l₀ + k) u v = true →
        layerMinDist G w l₀ s k u ≠ some d) →
        ((List.range m).filter fun u =>
          G.edge (l₀ + k) u v && decide (layerMinDist G w l₀ s k u = some d)).length = 0 := by
      intro d h
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro u hu
      have hum : u < m := List.mem_range.mp hu
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      exact h u hum
    dsimp only
    rw [bestTriplePrefix_succ, bestPredDistPrefix_succ]
    by_cases hem : G.edge (l₀ + k) m v = true
    · simp only [hem, ↓reduceIte]
      cases hlm : layerMinDist G w l₀ s k m with
      | none =>
        refine ⟨ih.1, fun d hd => ?_⟩
        obtain ⟨h1, h2, h3⟩ := ih.2 d hd
        rw [hfilt_succ, hem, hlm]
        simpa using ⟨h1, h2, h3⟩
      | some dm =>
        cases hopt : bestPredDistPrefix G w l₀ s k v m with
        | none =>
          have ht1 : (bestTriplePrefix G w l₀ s k v m).1 = false := ih.1 hopt
          have hall := (bestPredDistPrefix_eq_none_iff G w l₀ s k v m).mp hopt
          refine ⟨(fun h => by simp at h), fun d hd => ?_⟩
          have hdm : dm = d := Option.some.inj hd
          subst hdm
          have hz : ((List.range m).filter fun u =>
              G.edge (l₀ + k) u v && decide (layerMinDist G w l₀ s k u = some dm)).length = 0 :=
            hfilt_zero dm fun u hum heu hdu => by rw [hall u hum heu] at hdu; cases hdu
          rw [hfilt_succ, hz, hem, hlm]
          simp [updateBest, ht1]
        | some b =>
          obtain ⟨h1, h2, h3⟩ := ih.2 b hopt
          obtain ⟨⟨ub, hubm, heub, hlub⟩, hleb⟩ :=
            (bestPredDistPrefix_eq_some_iff G w l₀ s k v m b).mp hopt
          refine ⟨(fun h => by simp at h), fun d hd => ?_⟩
          have hd_eq : min b dm = d := Option.some.inj hd
          subst hd_eq
          by_cases hlt : dm < b
          · have hmin : min b dm = dm := Nat.min_eq_right hlt.le
            have hz : ((List.range m).filter fun u =>
                G.edge (l₀ + k) u v && decide (layerMinDist G w l₀ s k u = some dm)).length = 0 :=
              hfilt_zero dm fun u hum heu hdu => by have := hleb u hum heu dm hdu; omega
            rw [hmin, hfilt_succ, hz, hem, hlm]
            simp [updateBest, h1, h2, hlt]
          · by_cases heq : dm = b
            · subst heq
              have hmin : min dm dm = dm := Nat.min_self dm
              have hmem : ub ∈ (List.range m).filter fun u =>
                  G.edge (l₀ + k) u v && decide (layerMinDist G w l₀ s k u = some dm) := by
                simp [List.mem_filter, List.mem_range, hubm, heub, hlub]
              have hpos : 0 < ((List.range m).filter fun u =>
                  G.edge (l₀ + k) u v &&
                    decide (layerMinDist G w l₀ s k u = some dm)).length :=
                List.length_pos_of_mem hmem
              refine ⟨by simp [updateBest, h1, h2], by simp [updateBest, h1, h2], ?_⟩
              rw [hmin, hfilt_succ, hem, hlm]
              simp only [updateBest, h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h2,
                lt_self_iff_false, Bool.true_and, decide_true, false_iff]
              omega
            · have hmin : min b dm = b := Nat.min_eq_left (by omega)
              rw [hmin, hfilt_succ, hem, hlm]
              simp [updateBest, h1, h2, hlt, heq, h3]
    · simp only [Bool.eq_false_iff.mpr hem, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ih.1, fun d hd => ?_⟩
      obtain ⟨h1, h2, h3⟩ := ih.2 d hd
      rw [hfilt_succ]
      have hf : G.edge (l₀ + k) m v = false := Bool.eq_false_iff.mpr hem
      simp [hf, h1, h2, h3]

/-- Exact characterization of `layerMinDist` in terms of `tailPathWeight` of paths in
`G.toLayeredDigraph`. -/
theorem layerMinDist_eq_some_iff (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ)
    {l₀ s : ℕ} (hs : s < G.width) :
    ∀ k (hk : l₀ + k ≤ G.depth) (v : ℕ) (hv : v < G.width) (d : ℕ),
      let wV : Fin (G.depth + 1) × Fin G.width → ℕ := fun x => w x.1.val x.2.val
      layerMinDist G w l₀ s k v = some d ↔
        (∃ p : G.toLayeredDigraph.Path (⟨l₀, by omega⟩, ⟨s, hs⟩)
            (⟨l₀ + k, by omega⟩, ⟨v, hv⟩),
          tailPathWeight wV p = d) ∧
        (∀ p : G.toLayeredDigraph.Path (⟨l₀, by omega⟩, ⟨s, hs⟩)
            (⟨l₀ + k, by omega⟩, ⟨v, hv⟩),
          d ≤ tailPathWeight wV p) := by
  intro k
  let _ := G.toLayeredDigraph.toQuiver
  induction k with
  | zero =>
    intro hk v hv d wV
    simp only [layerMinDist]
    constructor
    · intro h
      by_cases hvs : v = s
      · subst hvs
        simp only [↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨⟨Quiver.Path.nil, tailPathWeight_nil wV _⟩, fun _ => Nat.zero_le _⟩
      · simp only [hvs, ↓reduceIte] at h; cases h
    · rintro ⟨⟨p, hp⟩, _⟩
      have hlen := p.layer_end
      change l₀ + 0 = l₀ + p.length at hlen
      have hp0 : p.length = 0 := by omega
      have heq := Quiver.Path.eq_of_length_zero p hp0
      have hvs : v = s :=
        (congrArg (fun x : Fin (G.depth + 1) × Fin G.width => x.2.val) heq).symm
      subst hvs
      have hnil : p = Quiver.Path.nil :=
        LayeredDigraph.Path.eq_of_layer_le_succ
          (by simp [RectLayeredDigraph.toLayeredDigraph_layer])
          p Quiver.Path.nil
      subst hnil
      rw [tailPathWeight_nil] at hp
      simp [← hp]
  | succ k ih =>
    intro hk v hv d wV
    rw [layerMinDist_succ, Option.map_eq_some_iff]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨⟨u, hu, heuv, hlu⟩, hle⟩ := (bestPredDist_eq_some_iff G w l₀ s k v b).mp hb
      obtain ⟨⟨q, hq⟩, _⟩ := (ih (by omega) u hu b).mp hlu
      have hedge : G.toLayeredDigraph.Adj (⟨l₀ + k, by omega⟩, ⟨u, hu⟩)
          (⟨l₀ + (k + 1), by omega⟩, ⟨v, hv⟩) := ⟨by change l₀ + (k + 1) = l₀ + k + 1; omega, heuv⟩
      refine ⟨⟨q.cons (PLift.up hedge), by rw [tailPathWeight_cons, hq]; rfl⟩, fun p => ?_⟩
      cases p with
      | @cons mid _ q' e =>
        have hmidL : mid.1.val = l₀ + k := by
          have := e.down.1; change l₀ + (k + 1) = mid.1.val + 1 at this; omega
        have hmidEq : mid = (⟨l₀ + k, by omega⟩, mid.2) := Prod.ext (Fin.ext hmidL) rfl
        have he' : G.edge (l₀ + k) mid.2.val v = true := by
          have := e.down.2; simpa [hmidL] using this
        let hq' : G.toLayeredDigraph.Path (⟨l₀, by omega⟩, ⟨s, hs⟩)
            (⟨l₀ + k, by omega⟩, mid.2) := hmidEq ▸ q'
        have htw : tailPathWeight wV hq' = tailPathWeight wV q' :=
          tailPathWeight_cast_end wV hmidEq q'
        have hne : (layerMinDist G w l₀ s k mid.2.val).isSome := by
          classical
          have hfin : (Set.toFinite (Set.univ : Set (G.toLayeredDigraph.Path
              (⟨l₀, by omega⟩, ⟨s, hs⟩) (⟨l₀ + k, by omega⟩, mid.2)))).toFinset.Nonempty :=
            (Set.Finite.toFinset_nonempty _).mpr ⟨hq', Set.mem_univ _⟩
          let S := ((Set.toFinite (Set.univ : Set (G.toLayeredDigraph.Path
              (⟨l₀, by omega⟩, ⟨s, hs⟩) (⟨l₀ + k, by omega⟩, mid.2)))).toFinset.image
              (tailPathWeight wV))
          let dm := S.min' (hfin.image _)
          obtain ⟨pm, -, hpm⟩ := Finset.mem_image.mp (Finset.min'_mem S (hfin.image _))
          have hdm : layerMinDist G w l₀ s k mid.2.val = some dm :=
            (ih (by omega) mid.2.val mid.2.isLt dm).mpr
              ⟨⟨pm, hpm⟩, fun r => Finset.min'_le S _ (Finset.mem_image_of_mem _ (by simp))⟩
          simp [hdm]
        obtain ⟨du, hdu⟩ := Option.isSome_iff_exists.mp hne
        have hbu := hle mid.2.val mid.2.isLt he' du hdu
        have hduq := ((ih (by omega) mid.2.val mid.2.isLt du).mp hdu).2 hq'
        rw [tailPathWeight_cons, ← htw]
        dsimp only [wV]
        have hadd : l₀ + k + 1 = l₀ + (k + 1) := by omega
        rw [hadd]; omega
    · rintro ⟨⟨p, hp⟩, hmin⟩
      cases p with
      | @cons mid _ q e =>
        have hmidL : mid.1.val = l₀ + k := by
          have := e.down.1; change l₀ + (k + 1) = mid.1.val + 1 at this; omega
        have hmidEq : mid = (⟨l₀ + k, by omega⟩, mid.2) := Prod.ext (Fin.ext hmidL) rfl
        have he' : G.edge (l₀ + k) mid.2.val v = true := by
          have := e.down.2; simpa [hmidL] using this
        let hq : G.toLayeredDigraph.Path (⟨l₀, by omega⟩, ⟨s, hs⟩)
            (⟨l₀ + k, by omega⟩, mid.2) := hmidEq ▸ q
        have htw : tailPathWeight wV hq = tailPathWeight wV q :=
          tailPathWeight_cast_end wV hmidEq q
        have hq_min : ∀ r : G.toLayeredDigraph.Path (⟨l₀, by omega⟩, ⟨s, hs⟩)
            (⟨l₀ + k, by omega⟩, mid.2), tailPathWeight wV hq ≤ tailPathWeight wV r := by
          intro r
          have hedge : G.toLayeredDigraph.Adj (⟨l₀ + k, by omega⟩, mid.2)
              (⟨l₀ + (k + 1), by omega⟩, ⟨v, hv⟩) :=
            ⟨by change l₀ + (k + 1) = l₀ + k + 1; omega, he'⟩
          have hr := hmin (r.cons (PLift.up hedge))
          rw [← hp, tailPathWeight_cons, tailPathWeight_cons, ← htw] at hr
          omega
        have hlm : layerMinDist G w l₀ s k mid.2.val = some (tailPathWeight wV hq) :=
          (ih (by omega) mid.2.val mid.2.isLt (tailPathWeight wV hq)).mpr ⟨⟨hq, rfl⟩, hq_min⟩
        refine ⟨tailPathWeight wV hq, ?_, ?_⟩
        · rw [bestPredDist_eq_some_iff]
          refine ⟨⟨mid.2.val, mid.2.isLt, he', hlm⟩, fun u hu heu du hdu => ?_⟩
          obtain ⟨⟨ru, hru⟩, _⟩ := (ih (by omega) u hu du).mp hdu
          have hedge : G.toLayeredDigraph.Adj (⟨l₀ + k, by omega⟩, ⟨u, hu⟩)
              (⟨l₀ + (k + 1), by omega⟩, ⟨v, hv⟩) :=
            ⟨by change l₀ + (k + 1) = l₀ + k + 1; omega, heu⟩
          have hr := hmin (ru.cons (PLift.up hedge))
          rw [← hp, tailPathWeight_cons, tailPathWeight_cons, ← htw, hru] at hr
          omega
        · rw [tailPathWeight_cons, ← htw] at hp
          simpa [wV, Nat.add_assoc] using hp

theorem layerMinDist_eq_none_iff (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ)
    {l₀ s k v : ℕ} (hs : s < G.width) (hk : l₀ + k ≤ G.depth) (hv : v < G.width) :
    layerMinDist G w l₀ s k v = none ↔
      IsEmpty (G.toLayeredDigraph.Path (⟨l₀, by omega⟩, ⟨s, hs⟩)
        (⟨l₀ + k, by omega⟩, ⟨v, hv⟩)) := by
  constructor
  · intro hnone
    refine ⟨fun p => ?_⟩
    classical
    let wV : Fin (G.depth + 1) × Fin G.width → ℕ := fun x => w x.1.val x.2.val
    have hfin : (Set.toFinite (Set.univ : Set (G.toLayeredDigraph.Path
        (⟨l₀, by omega⟩, ⟨s, hs⟩) (⟨l₀ + k, by omega⟩, ⟨v, hv⟩)))).toFinset.Nonempty :=
      (Set.Finite.toFinset_nonempty _).mpr ⟨p, Set.mem_univ _⟩
    let S := ((Set.toFinite (Set.univ : Set (G.toLayeredDigraph.Path
        (⟨l₀, by omega⟩, ⟨s, hs⟩) (⟨l₀ + k, by omega⟩, ⟨v, hv⟩)))).toFinset.image
        (tailPathWeight wV))
    let dm := S.min' (hfin.image _)
    obtain ⟨pm, -, hpm⟩ := Finset.mem_image.mp (Finset.min'_mem S (hfin.image _))
    have hdm := (layerMinDist_eq_some_iff G w hs k hk v hv dm).mpr
      ⟨⟨pm, hpm⟩, fun r => Finset.min'_le S _ (Finset.mem_image_of_mem _ (by simp))⟩
    rw [hnone] at hdm; cases hdm
  · intro hemp
    cases h : layerMinDist G w l₀ s k v with
    | none => rfl
    | some d =>
      obtain ⟨⟨p, _⟩, _⟩ := (layerMinDist_eq_some_iff G w hs k hk v hv d).mp h
      exact (hemp.false p).elim

/-- **Inductive isolation step**: assuming min-isolation from `(l₀, s)` to every vertex at layer
`l₀ + k`, min-isolation holds at `(l₀ + k + 1, v)` iff the minimum predecessor is unique. -/
theorem isMinIsolating_succ_iff (G : RectLayeredDigraph) (w : ℕ → ℕ → ℕ)
    {l₀ s k v : ℕ} (hs : s < G.width) (hk : l₀ + k + 1 ≤ G.depth) (hv : v < G.width)
    (hPrev : ∀ u (hu : u < G.width),
      IsMinIsolatingPair G.toLayeredDigraph (fun x => w x.1.val x.2.val)
        (⟨l₀, by omega⟩, ⟨s, hs⟩) (⟨l₀ + k, by omega⟩, ⟨u, hu⟩)) :
    IsMinIsolatingPair G.toLayeredDigraph (fun x => w x.1.val x.2.val)
      (⟨l₀, by omega⟩, ⟨s, hs⟩) (⟨l₀ + k + 1, by omega⟩, ⟨v, hv⟩) ↔
      ((bestTriplePrefix G w l₀ s k v G.width).1 = true →
        (bestTriplePrefix G w l₀ s k v G.width).2.2 = true) := by
  let _ := G.toLayeredDigraph.toQuiver
  let wV : Fin (G.depth + 1) × Fin G.width → ℕ := fun x => w x.1.val x.2.val
  have hbt := bestTriplePrefix_spec G w l₀ s k v G.width
  rw [← isMinIsolatingPair_tail_iff_internal]
  constructor
  · intro hiso hfound
    cases hbp : bestPredDist G w l₀ s k v with
    | none =>
      have := hbt.1 hbp
      rw [this] at hfound; cases hfound
    | some d =>
      obtain ⟨_, _, huniq⟩ := hbt.2 d hbp
      rw [huniq]
      obtain ⟨⟨u₀, hu₀, heu₀, hlu₀⟩, _⟩ := (bestPredDist_eq_some_iff G w l₀ s k v d).mp hbp
      have hfilt_eq : ((List.range G.width).filter fun u =>
          G.edge (l₀ + k) u v && decide (layerMinDist G w l₀ s k u = some d)) = [u₀] := by
        have hnodup : ((List.range G.width).filter fun u =>
            G.edge (l₀ + k) u v && decide (layerMinDist G w l₀ s k u = some d)).Nodup :=
          List.nodup_range.filter _
        have hmem0 : u₀ ∈ (List.range G.width).filter fun u =>
            G.edge (l₀ + k) u v && decide (layerMinDist G w l₀ s k u = some d) := by
          simp [List.mem_filter, List.mem_range, hu₀, heu₀, hlu₀]
        have hall : ∀ u ∈ (List.range G.width).filter fun u =>
            G.edge (l₀ + k) u v && decide (layerMinDist G w l₀ s k u = some d), u = u₀ := by
          intro u hu
          simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hu
          obtain ⟨⟨q₀, hq₀⟩, _⟩ := (layerMinDist_eq_some_iff G w hs k (by omega) u₀ hu₀ d).mp hlu₀
          obtain ⟨⟨q₁, hq₁⟩, _⟩ := (layerMinDist_eq_some_iff G w hs k (by omega) u hu.1 d).mp hu.2.2
          have he0 : G.toLayeredDigraph.Adj (⟨l₀ + k, by omega⟩, ⟨u₀, hu₀⟩)
              (⟨l₀ + k + 1, by omega⟩, ⟨v, hv⟩) := ⟨rfl, heu₀⟩
          have he1 : G.toLayeredDigraph.Adj (⟨l₀ + k, by omega⟩, ⟨u, hu.1⟩)
              (⟨l₀ + k + 1, by omega⟩, ⟨v, hv⟩) := ⟨rfl, hu.2.1⟩
          have hminV : ∀ r : G.toLayeredDigraph.Path (⟨l₀, by omega⟩, ⟨s, hs⟩)
              (⟨l₀ + k + 1, by omega⟩, ⟨v, hv⟩),
              d + w (l₀ + k + 1) v ≤ tailPathWeight wV r := by
            have hl1 : layerMinDist G w l₀ s (k + 1) v = some (d + w (l₀ + k + 1) v) := by
              rw [layerMinDist_succ, hbp]; rfl
            exact ((layerMinDist_eq_some_iff G w hs (k + 1) (by omega) v hv _).mp hl1).2
          have hp0 : ∀ r : G.toLayeredDigraph.Path (⟨l₀, by omega⟩, ⟨s, hs⟩)
              (⟨l₀ + k + 1, by omega⟩, ⟨v, hv⟩),
              tailPathWeight wV (q₀.cons (PLift.up he0)) ≤ tailPathWeight wV r := fun r => by
            rw [tailPathWeight_cons, hq₀]; exact hminV r
          have hp1 : ∀ r : G.toLayeredDigraph.Path (⟨l₀, by omega⟩, ⟨s, hs⟩)
              (⟨l₀ + k + 1, by omega⟩, ⟨v, hv⟩),
              tailPathWeight wV (q₁.cons (PLift.up he1)) ≤ tailPathWeight wV r := fun r => by
            rw [tailPathWeight_cons, hq₁]; exact hminV r
          have heqp := hiso _ _ hp1 hp0
          injection heqp with hmid _
          exact congrArg (fun x : Fin (G.depth + 1) × Fin G.width => x.2.val) hmid
        cases hl : ((List.range G.width).filter fun u =>
            G.edge (l₀ + k) u v && decide (layerMinDist G w l₀ s k u = some d)) with
        | nil => rw [hl] at hmem0; cases hmem0
        | cons x xs =>
          rw [hl] at hnodup hall
          have hx : x = u₀ := hall x (List.mem_cons_self ..)
          subst hx
          cases xs with
          | nil => rfl
          | cons y ys =>
            have hy : y = x := hall y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            subst hy
            exact absurd (List.mem_cons_self ..) (List.nodup_cons.mp hnodup).1
      rw [hfilt_eq]; rfl
  · intro hcond p1 p2 hp1 hp2
    cases p1 with
    | @cons m1 _ q1 e1 =>
      cases p2 with
      | @cons m2 _ q2 e2 =>
        have hm1L : m1.1.val = l₀ + k := by
          have := e1.down.1; change l₀ + k + 1 = m1.1.val + 1 at this; omega
        have hm2L : m2.1.val = l₀ + k := by
          have := e2.down.1; change l₀ + k + 1 = m2.1.val + 1 at this; omega
        have heq1 : m1 = (⟨l₀ + k, by omega⟩, m1.2) := Prod.ext (Fin.ext hm1L) rfl
        have heq2 : m2 = (⟨l₀ + k, by omega⟩, m2.2) := Prod.ext (Fin.ext hm2L) rfl
        let hq1 : G.toLayeredDigraph.Path (⟨l₀, by omega⟩, ⟨s, hs⟩)
            (⟨l₀ + k, by omega⟩, m1.2) := heq1 ▸ q1
        let hq2 : G.toLayeredDigraph.Path (⟨l₀, by omega⟩, ⟨s, hs⟩)
            (⟨l₀ + k, by omega⟩, m2.2) := heq2 ▸ q2
        have htw1 : tailPathWeight wV hq1 = tailPathWeight wV q1 :=
          tailPathWeight_cast_end wV heq1 q1
        have htw2 : tailPathWeight wV hq2 = tailPathWeight wV q2 :=
          tailPathWeight_cast_end wV heq2 q2
        have he1' : G.edge (l₀ + k) m1.2.val v = true := by
          have := e1.down.2; simpa [hm1L] using this
        have he2' : G.edge (l₀ + k) m2.2.val v = true := by
          have := e2.down.2; simpa [hm2L] using this
        have hq1_min : ∀ r : G.toLayeredDigraph.Path (⟨l₀, by omega⟩, ⟨s, hs⟩)
            (⟨l₀ + k, by omega⟩, m1.2), tailPathWeight wV hq1 ≤ tailPathWeight wV r := by
          intro r
          have hedge : G.toLayeredDigraph.Adj (⟨l₀ + k, by omega⟩, m1.2)
              (⟨l₀ + k + 1, by omega⟩, ⟨v, hv⟩) := ⟨rfl, he1'⟩
          have hr := hp1 (r.cons (PLift.up hedge))
          change tailPathWeight wV (q1.cons e1) ≤ tailPathWeight wV (r.cons (PLift.up hedge)) at hr
          rw [tailPathWeight_cons, tailPathWeight_cons, ← htw1] at hr; omega
        have hq2_min : ∀ r : G.toLayeredDigraph.Path (⟨l₀, by omega⟩, ⟨s, hs⟩)
            (⟨l₀ + k, by omega⟩, m2.2), tailPathWeight wV hq2 ≤ tailPathWeight wV r := by
          intro r
          have hedge : G.toLayeredDigraph.Adj (⟨l₀ + k, by omega⟩, m2.2)
              (⟨l₀ + k + 1, by omega⟩, ⟨v, hv⟩) := ⟨rfl, he2'⟩
          have hr := hp2 (r.cons (PLift.up hedge))
          change tailPathWeight wV (q2.cons e2) ≤ tailPathWeight wV (r.cons (PLift.up hedge)) at hr
          rw [tailPathWeight_cons, tailPathWeight_cons, ← htw2] at hr; omega
        have hdw : tailPathWeight wV hq1 = tailPathWeight wV hq2 := by
          have h12 := hp1 (q2.cons e2)
          have h21 := hp2 (q1.cons e1)
          rw [tailPathWeight_cons, tailPathWeight_cons, ← htw1, ← htw2] at h12 h21
          omega
        set d := tailPathWeight wV hq1
        have hlm1 : layerMinDist G w l₀ s k m1.2.val = some d :=
          (layerMinDist_eq_some_iff G w hs k (by omega) m1.2.val m1.2.isLt d).mpr
            ⟨⟨hq1, rfl⟩, hq1_min⟩
        have hlm2 : layerMinDist G w l₀ s k m2.2.val = some d :=
          (layerMinDist_eq_some_iff G w hs k (by omega) m2.2.val m2.2.isLt d).mpr
            ⟨⟨hq2, hdw.symm⟩, fun r => hdw ▸ hq2_min r⟩
        have hbp : bestPredDist G w l₀ s k v = some d := by
          rw [bestPredDist_eq_some_iff]
          refine ⟨⟨m1.2.val, m1.2.isLt, he1', hlm1⟩, fun u hu heu du hdu => ?_⟩
          obtain ⟨⟨ru, hru⟩, _⟩ := (layerMinDist_eq_some_iff G w hs k (by omega) u hu du).mp hdu
          have hedge : G.toLayeredDigraph.Adj (⟨l₀ + k, by omega⟩, ⟨u, hu⟩)
              (⟨l₀ + k + 1, by omega⟩, ⟨v, hv⟩) := ⟨rfl, heu⟩
          have hr := hp1 (ru.cons (PLift.up hedge))
          rw [tailPathWeight_cons, tailPathWeight_cons, ← htw1, hru] at hr; omega
        obtain ⟨hf, _, huq⟩ := hbt.2 d hbp
        have hcard1 : ((List.range G.width).filter fun u =>
            G.edge (l₀ + k) u v && decide (layerMinDist G w l₀ s k u = some d)).length = 1 :=
          huq.mp (hcond hf)
        have hm1_mem : m1.2.val ∈ (List.range G.width).filter fun u =>
            G.edge (l₀ + k) u v && decide (layerMinDist G w l₀ s k u = some d) := by
          simp [List.mem_filter, List.mem_range, m1.2.isLt, he1', hlm1]
        have hm2_mem : m2.2.val ∈ (List.range G.width).filter fun u =>
            G.edge (l₀ + k) u v && decide (layerMinDist G w l₀ s k u = some d) := by
          simp [List.mem_filter, List.mem_range, m2.2.isLt, he2', hlm2]
        have hm12_val : m1.2.val = m2.2.val := by
          cases hl : ((List.range G.width).filter fun u =>
              G.edge (l₀ + k) u v && decide (layerMinDist G w l₀ s k u = some d)) with
          | nil => rw [hl] at hcard1; simp at hcard1
          | cons x xs =>
            rw [hl] at hcard1 hm1_mem hm2_mem
            cases xs with
            | nil =>
              simp only [List.mem_singleton] at hm1_mem hm2_mem
              exact hm1_mem.trans hm2_mem.symm
            | cons _ _ => simp at hcard1
        have hm12 : m1 = m2 := Prod.ext (Fin.ext (hm1L.trans hm2L.symm)) (Fin.ext hm12_val)
        subst hm12
        have hqeq' : hq1 = hq2 :=
          (isMinIsolatingPair_tail_iff_internal wV _ _).mpr (hPrev m1.2.val m1.2.isLt)
            hq1 hq2 hq1_min hq2_min
        have hqeq : q1 = q2 := by
          have hcast : ∀ {a b b' : Fin (G.depth + 1) × Fin G.width} (h : b = b')
              (x y : G.toLayeredDigraph.Path a b), (h ▸ x) = (h ▸ y) → x = y := by
            intro _ _ _ h _ _ hxy; subst h; exact hxy
          exact hcast heq1 q1 q2 hqeq'
        subst hqeq
        have he_eq : e1 = e2 := Subsingleton.elim _ _
        subst he_eq
        rfl

/-- Exact equivalence between `IsMinIsolatingBlocks G w i` and layer-by-layer isolation over all
`(l₀, s)` up to `kMax = min ((l₀ / 2^i + 1) * 2^i) G.depth - l₀`. -/
theorem isMinIsolatingBlocks_iff_all_layers (G : RectLayeredDigraph)
    (w : ℕ → ℕ → ℕ) (i : ℕ) :
    let wV : Fin (G.depth + 1) × Fin G.width → ℕ := fun x => w x.1.val x.2.val
    let span := 2 ^ i
    IsMinIsolatingBlocks G wV i ↔
      ∀ (l₀ : ℕ) (hl₀ : l₀ < G.depth) (s : ℕ) (hs : s < G.width)
        (k : ℕ) (hk : k < min ((l₀ / span + 1) * span) G.depth - l₀)
        (v : ℕ) (hv : v < G.width),
          IsMinIsolatingPair G.toLayeredDigraph wV
            (⟨l₀, by omega⟩, ⟨s, hs⟩)
            (⟨l₀ + k + 1, by
              have := Nat.min_le_right ((l₀ / span + 1) * span) G.depth; omega⟩, ⟨v, hv⟩) := by
  intro wV span
  have hspan_pos : 0 < span := Nat.pos_of_ne_zero (by positivity)
  constructor
  · intro h l₀ hl₀ s hs k hk v hv
    let j := l₀ / span
    have hj1 : j * span ≤ l₀ := Nat.div_mul_le_self l₀ span
    have hj2 : l₀ < (j + 1) * span := by
      have h1 := Nat.lt_div_mul_add (a := l₀) hspan_pos
      have h2 : (j + 1) * span = j * span + span := by ring
      have h3 : j * span = l₀ / span * span := rfl
      omega
    have hmin1 : l₀ + k + 1 ≤ (j + 1) * span := by
      change l₀ + k + 1 ≤ (l₀ / span + 1) * span
      have := Nat.min_le_left ((l₀ / span + 1) * span) G.depth
      omega
    have hmin2 : l₀ + k + 1 ≤ G.depth := by
      have := Nat.min_le_right ((l₀ / span + 1) * span) G.depth; omega
    exact h j (⟨l₀, by omega⟩, ⟨s, hs⟩) (⟨l₀ + k + 1, by omega⟩, ⟨v, hv⟩)
      ⟨hj1, hj2.le⟩ ⟨by change j * span ≤ l₀ + k + 1; omega, hmin1⟩
  · intro h j a b ha hb
    by_cases hlt : a.1.val < b.1.val
    · have haL : a.1.val < G.depth := by have := b.1.isLt; omega
      have hja : a.1.val / span = j :=
        Nat.div_eq_of_lt_le ha.1 (lt_of_lt_of_le hlt hb.2)
      have hb_le : b.1.val ≤ min ((a.1.val / span + 1) * span) G.depth :=
        le_min (hja.symm ▸ hb.2) (Nat.le_of_lt_succ b.1.isLt)
      have hk : b.1.val - a.1.val - 1 <
          min ((a.1.val / span + 1) * span) G.depth - a.1.val := by omega
      have hpair := h a.1.val haL a.2.val a.2.isLt (b.1.val - a.1.val - 1) hk b.2.val b.2.isLt
      have haEq : (⟨a.1.val, by omega⟩, ⟨a.2.val, a.2.isLt⟩) = a :=
        Prod.ext (Fin.ext rfl) (Fin.ext rfl)
      have hbEq : (⟨a.1.val + (b.1.val - a.1.val - 1) + 1,
          by have := Nat.min_le_right ((a.1.val / span + 1) * span) G.depth; omega⟩,
          ⟨b.2.val, b.2.isLt⟩) = b :=
        Prod.ext (Fin.ext (by change a.1.val + (b.1.val - a.1.val - 1) + 1 = b.1.val; omega))
          (Fin.ext rfl)
      rw [haEq, hbEq] at hpair
      exact hpair
    · intro p q _ _
      exact LayeredDigraph.Path.eq_of_layer_le_succ
        (by simp only [RectLayeredDigraph.toLayeredDigraph_layer]; omega) p q

end LayeredDoubleCountMath

end Papers.arxiv_2512_09374
