module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shawxing Kwok, "A Faster Algorithm for
   Maximum Weight Matching on Unrestricted Bipartite Graphs", arXiv:2502.20889,
   https://arxiv.org/abs/2502.20889. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20889.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Mate Arrays, Alternating Tree Paths, and `Advance` Augmentation for `arXiv:2502.20889`

Shared matching-array representation (`l.pair`, `r.pair`), alternating BFS tree paths `TreePath`,
and the `Advance` path-flipping loop `augmentChain` (`main.tex:542–553` and `main.tex:986–997`)
used identically by both the non-line-covering Hungarian algorithm (`Hungarian.lean`, Section 3)
and Kwok's extended algorithm (`Kwok.lean`, Section 4).

## Main definitions

* `MatchingPair`, `pairToMatching`: bijective mate-array representation of a bipartite matching.
* `TreePath`: alternating tree paths from an unmatched root `root ∈ L` via `parentR` and `pairL`.
* `augmentChain`: the `repeat ... until r = nil` augmentation loop of `Advance`.

## Main results

* `isMatching_pairToMatching`, `exists_unmatched_right`: basic mate-array properties.
* `lemma_3_1_1_augment`: **Lemma 3.1.1 (single augmentation step)** (`main.tex:347–355`):
  flipping along a valid `TreePath` restores `MatchingPair`, never unmatches any previously matched
  vertex, adds `root` and `v` to the matched sets, increases `|M|` by `1`, and executes at most
  `|L|` iterations.
-/

public section

namespace Papers.arxiv_2502_20889

open Finset
open Cslib.Algorithms.Lean.MaxFlow

section MateArrays

variable {m r : ℕ}

/-- Consistency invariant between left and right mate arrays (`l.pair` and `r.pair`). -/
@[expose] def MatchingPair (pairL : Fin m → Option (Fin r))
    (pairR : Fin r → Option (Fin m)) : Prop :=
  ∀ l v, pairL l = some v ↔ pairR v = some l

/-- The matching `Finset (Fin m × Fin r)` represented by `pairL`. -/
@[expose] def pairToMatching (pairL : Fin m → Option (Fin r)) : Finset (Fin m × Fin r) :=
  Finset.univ.filter fun e => pairL e.1 = some e.2

/-- Membership characterization for `pairToMatching`. -/
theorem mem_pairToMatching {pairL : Fin m → Option (Fin r)} {e : Fin m × Fin r} :
    e ∈ pairToMatching pairL ↔ pairL e.1 = some e.2 := by
  simp [pairToMatching]

/-- A consistent mate pair defines a valid matching in the complete bipartite graph. -/
theorem isMatching_pairToMatching {pairL : Fin m → Option (Fin r)}
    {pairR : Fin r → Option (Fin m)} (hmp : MatchingPair pairL pairR) :
    IsMatching (completeBipartite (Fin m) (Fin r)) (pairToMatching pairL) := by
  refine ⟨fun _ _ => rfl, fun u v₁ v₂ h₁ h₂ => ?_, fun u₁ u₂ v h₁ h₂ => ?_⟩
  · have h1 := mem_pairToMatching.mp h₁
    have h2 := mem_pairToMatching.mp h₂
    exact Option.some.inj (h1.symm.trans h2)
  · have h1 := (hmp u₁ v).mp (mem_pairToMatching.mp h₁)
    have h2 := (hmp u₂ v).mp (mem_pairToMatching.mp h₂)
    exact Option.some.inj (h1.symm.trans h2)

/-- Left vertices matched in `pairToMatching pairL` are those with `(pairL l).isSome`. -/
theorem mem_matchedLeft_pairToMatching {pairL : Fin m → Option (Fin r)} {l : Fin m} :
    l ∈ matchedLeft (pairToMatching pairL) ↔ (pairL l).isSome = true := by
  simp only [mem_matchedLeft, mem_pairToMatching, Option.isSome_iff_exists]

/-- Right vertices matched in `pairToMatching pairL` are those with `(pairR v).isSome`. -/
theorem mem_matchedRight_pairToMatching {pairL : Fin m → Option (Fin r)}
    {pairR : Fin r → Option (Fin m)} (hmp : MatchingPair pairL pairR) {v : Fin r} :
    v ∈ matchedRight (pairToMatching pairL) ↔ (pairR v).isSome = true := by
  simp only [mem_matchedRight, mem_pairToMatching, Option.isSome_iff_exists]
  exact exists_congr fun u => hmp u v

/-- A consistent mate pair with `pairL l₀ = none` leaves some right vertex unmatched when
`m ≤ r`. -/
theorem exists_unmatched_right {pairL : Fin m → Option (Fin r)} {pairR : Fin r → Option (Fin m)}
    (hmp : MatchingPair pairL pairR) (hmr : m ≤ r) {l₀ : Fin m} (hl₀ : pairL l₀ = none) :
    ∃ v : Fin r, pairR v = none := by
  by_contra hall
  push Not at hall
  have hM := isMatching_pairToMatching hmp
  have hR_univ : matchedRight (pairToMatching pairL) = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true, mem_matchedRight_pairToMatching hmp,
      Option.isSome_iff_exists]
    cases hv : pairR v with
    | none => exact absurd hv (hall v)
    | some u => exact ⟨u, rfl⟩
  have hcardR : (pairToMatching pairL).card = r := by
    rw [← card_matchedRight hM, hR_univ, Finset.card_univ, Fintype.card_fin]
  have hl₀_not : l₀ ∉ matchedLeft (pairToMatching pairL) := by
    rw [mem_matchedLeft_pairToMatching, hl₀]
    simp
  have hcardL_lt : (matchedLeft (pairToMatching pairL)).card < m := by
    have hss : matchedLeft (pairToMatching pairL) ⊂ Finset.univ :=
      Finset.ssubset_univ_iff.mpr fun heq => hl₀_not (heq ▸ Finset.mem_univ l₀)
    have := Finset.card_lt_card hss
    simpa only [Finset.card_univ, Fintype.card_fin] using this
  rw [card_matchedLeft hM, hcardR] at hcardL_lt
  omega

/-- The number of matched right vertices is strictly less than `m` whenever some left vertex `l₀`
is unmatched. -/
theorem card_matchedRight_lt_left {pairL : Fin m → Option (Fin r)} {pairR : Fin r → Option (Fin m)}
    (hmp : MatchingPair pairL pairR) {l₀ : Fin m} (hl₀ : pairL l₀ = none) :
    (matchedRight (pairToMatching pairL)).card < m := by
  have hM := isMatching_pairToMatching hmp
  rw [card_matchedRight hM, ← card_matchedLeft hM]
  have hl₀_not : l₀ ∉ matchedLeft (pairToMatching pairL) := by
    rw [mem_matchedLeft_pairToMatching, hl₀]; simp
  have hss : matchedLeft (pairToMatching pairL) ⊂ Finset.univ :=
    Finset.ssubset_univ_iff.mpr fun heq => hl₀_not (heq ▸ Finset.mem_univ l₀)
  have := Finset.card_lt_card hss
  simpa only [Finset.card_univ, Fintype.card_fin] using this

/-- An alternating tree path in `T` from `root` to `u`, listing its non-matching `(l, v)` edges in
reverse order (`head` is the edge reaching `u`'s matched partner). -/
inductive TreePath (root : Fin m) (pairL : Fin m → Option (Fin r))
    (parentR : Fin r → Option (Fin m)) : Fin m → List (Fin m × Fin r) → Prop where
  | root : TreePath root pairL parentR root []
  | step {u u' : Fin m} {v : Fin r} {es : List (Fin m × Fin r)} :
      TreePath root pairL parentR u es →
      parentR v = some u →
      pairL u' = some v →
      u' ≠ root →
      u' ∉ u :: es.map Prod.fst →
      v ∉ es.map Prod.snd →
      TreePath root pairL parentR u' ((u, v) :: es)

/-- Every vertex in `u :: es.map Prod.fst` along a `TreePath` is distinct, and `es.length < m`. -/
theorem TreePath.length_lt {root : Fin m} {pairL : Fin m → Option (Fin r)}
    {parentR : Fin r → Option (Fin m)} {u : Fin m} {es : List (Fin m × Fin r)}
    (hp : TreePath root pairL parentR u es) :
    (u :: es.map Prod.fst).Nodup ∧ es.length < m := by
  have hnd : (u :: es.map Prod.fst).Nodup := by
    induction hp with
    | root => exact List.nodup_singleton _
    | @step a a' b es' _ _ _ _ ha'mem _ ih =>
      rw [List.map_cons, List.nodup_cons]
      exact ⟨ha'mem, ih⟩
  refine ⟨hnd, ?_⟩
  have hcard : (u :: es.map Prod.fst).length ≤ m := by
    have hle := Finset.card_le_univ (u :: es.map Prod.fst).toFinset
    rw [List.toFinset_card_of_nodup hnd, Fintype.card_fin] at hle
    exact hle
  simp only [List.length_cons, List.length_map] at hcard
  omega

/-- Updating `parentR` at a vertex `v₀` not appearing on `es` preserves `TreePath`. -/
theorem TreePath.update_parentR {root : Fin m} {pairL : Fin m → Option (Fin r)}
    {parentR : Fin r → Option (Fin m)} {u : Fin m} {es : List (Fin m × Fin r)}
    (hp : TreePath root pairL parentR u es) {v₀ : Fin r} {u₀ : Option (Fin m)}
    (hv₀ : v₀ ∉ es.map Prod.snd) :
    TreePath root pairL (Function.update parentR v₀ u₀) u es := by
  induction hp with
  | root => exact TreePath.root
  | @step a a' b es' _ hpar hpair hne ha'mem hbmem ih =>
    rw [List.map_cons, List.mem_cons] at hv₀
    push Not at hv₀
    refine TreePath.step (ih hv₀.2) ?_ hpair hne ha'mem hbmem
    rw [Function.update_of_ne (Ne.symm hv₀.1)]
    exact hpar

/-- Updating `pairL` at a vertex `u₀` not appearing on `u :: es.map Prod.fst` preserves
`TreePath`. -/
theorem TreePath.update_pairL {root : Fin m} {pairL : Fin m → Option (Fin r)}
    {parentR : Fin r → Option (Fin m)} {u : Fin m} {es : List (Fin m × Fin r)}
    (hp : TreePath root pairL parentR u es) {u₀ : Fin m} {v₀ : Option (Fin r)}
    (hu₀ : u₀ ∉ u :: es.map Prod.fst) :
    TreePath root (Function.update pairL u₀ v₀) parentR u es := by
  induction hp with
  | root => exact TreePath.root
  | @step a a' b es' _ hpar hpair hne ha'mem hbmem ih =>
    simp only [List.map_cons, List.mem_cons] at hu₀
    push Not at hu₀
    refine TreePath.step (ih (by simp [hu₀.2.1, hu₀.2.2])) hpar ?_ hne ha'mem hbmem
    rw [Function.update_of_ne (Ne.symm hu₀.1)]
    exact hpair

/-- Every edge `e ∈ es` of a `TreePath` satisfies `parentR e.2 = some e.1` and has `e.2` matched. -/
theorem TreePath.edge_props {root : Fin m} {pairL : Fin m → Option (Fin r)}
    {parentR : Fin r → Option (Fin m)} {u : Fin m} {es : List (Fin m × Fin r)}
    (hp : TreePath root pairL parentR u es) :
    ∀ e ∈ es, parentR e.2 = some e.1 ∧ ∃ u', pairL u' = some e.2 := by
  induction hp with
  | root => intro _ he; simp at he
  | @step a a' b es' _ hpar hpair _ _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · exact ⟨hpar, a', hpair⟩
    · exact ih e he'

/-- `Advance` augmenting-path flip loop (`main.tex:542–553` and `main.tex:986–997`):
follows `r ← l.pair` and `l ← r.π`, flipping `pairL` and `pairR`, returning
`(pairL', pairR', steps)`. -/
@[expose] def augmentChain (parentR : Fin r → Option (Fin m)) :
    ℕ → Option (Fin r) → (Fin m → Option (Fin r)) → (Fin r → Option (Fin m)) →
    (Fin m → Option (Fin r)) × (Fin r → Option (Fin m)) × ℕ
  | 0, _, pairL, pairR => (pairL, pairR, 0)
  | _, none, pairL, pairR => (pairL, pairR, 0)
  | fuel + 1, some v, pairL, pairR =>
    match parentR v with
    | none => (pairL, pairR, 0)
    | some u =>
      let prevR := pairL u
      let pairL' := Function.update pairL u (some v)
      let pairR' := Function.update pairR v (some u)
      let res := augmentChain parentR fuel prevR pairL' pairR'
      (res.1, res.2.1, res.2.2 + 1)

/-- Intermediate invariant during `augmentChain`: `v` is the currently dangling right vertex
(no left vertex points to `v`), while all other pairs are bijectively matched. -/
private def AlmostMatchingPair (pairL : Fin m → Option (Fin r))
    (pairR : Fin r → Option (Fin m)) (v : Fin r) : Prop :=
  (∀ l, pairL l ≠ some v) ∧
  (∀ l w, w ≠ v → (pairL l = some w ↔ pairR w = some l))

private theorem almostMatchingPair_of_unmatched {pairL : Fin m → Option (Fin r)}
    {pairR : Fin r → Option (Fin m)} (hmp : MatchingPair pairL pairR)
    {v : Fin r} (hv : pairR v = none) : AlmostMatchingPair pairL pairR v := by
  refine ⟨fun l hl => ?_, fun l w _ => hmp l w⟩
  have := (hmp l v).mp hl
  rw [hv] at this
  cases this

private theorem augmentChain_spec_aux {root : Fin m} {parentR : Fin r → Option (Fin m)}
    {u : Fin m} {es : List (Fin m × Fin r)}
    {pairL : Fin m → Option (Fin r)} {pairR : Fin r → Option (Fin m)}
    (hp : TreePath root pairL parentR u es)
    (hroot : pairL root = none)
    {v : Fin r} (hv_par : parentR v = some u)
    (hv_mem : v ∉ es.map Prod.snd)
    (hamp : AlmostMatchingPair pairL pairR v)
    {fuel : ℕ} (hfuel : es.length + 1 ≤ fuel) :
    let res := augmentChain parentR fuel (some v) pairL pairR
    MatchingPair res.1 res.2.1 ∧
    (∀ l, (pairL l).isSome = true → (res.1 l).isSome = true) ∧
    (∀ l, (res.1 l).isSome = true ↔ l = root ∨ (pairL l).isSome = true) ∧
    (∀ w, w ≠ v → (pairR w).isSome = true → (res.2.1 w).isSome = true) ∧
    (res.2.1 v).isSome = true ∧
    (∀ w, (res.2.1 w).isSome = true ↔ w = v ∨ (pairR w).isSome = true) ∧
    (∀ l w, res.1 l = some w →
      pairL l = some w ∨ (l, w) = (u, v) ∨ (l, w) ∈ es) ∧
    res.2.2 = es.length + 1 := by
  induction es generalizing u pairL pairR v fuel with
  | nil =>
    cases hp
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    dsimp only [augmentChain]
    rw [hv_par]
    dsimp only
    rw [hroot]
    have h0 : augmentChain parentR k none (Function.update pairL root (some v))
        (Function.update pairR v (some root)) =
        (Function.update pairL root (some v), Function.update pairR v (some root), 0) := by
      cases k <;> rfl
    rw [h0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩
    · intro l w
      by_cases hl : l = root <;> by_cases hw : w = v
      · subst hl; subst hw; simp
      · subst hl
        simp only [Function.update_self, Function.update_of_ne hw, Option.some.injEq]
        refine ⟨fun h => absurd h.symm hw, fun h => ?_⟩
        have := (hamp.2 l w hw).mpr h
        rw [hroot] at this
        cases this
      · subst hw
        simp only [Function.update_of_ne hl, Function.update_self, Option.some.injEq]
        exact ⟨fun h => absurd h (hamp.1 l), fun h => absurd h.symm hl⟩
      · simp only [Function.update_of_ne hl, Function.update_of_ne hw]
        exact hamp.2 l w hw
    · intro l hl
      by_cases heq : l = root
      · subst heq; simp
      · simpa [Function.update_of_ne heq] using hl
    · intro l
      by_cases heq : l = root
      · subst heq; simp
      · simp [heq]
    · intro w hne hw
      simpa [Function.update_of_ne hne] using hw
    · simp
    · intro w
      by_cases heq : w = v
      · subst heq; simp
      · simp [heq]
    · intro l w hlw
      dsimp only at hlw
      by_cases hl : l = root
      · subst hl
        rw [Function.update_self] at hlw
        exact Or.inr (Or.inl (Prod.ext rfl (Option.some.inj hlw).symm))
      · rw [Function.update_of_ne hl] at hlw
        exact Or.inl hlw
  | cons e es' ih =>
    cases hp with
    | @step a _ b _ hp_prev hpar_b hpair_a' ha'root ha'mem hbmem =>
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      dsimp only [augmentChain]
      rw [hv_par]
      dsimp only
      rw [hpair_a']
      have hv_ne_b : v ≠ b := by
        intro heq; subst heq
        exact hv_mem (by simp)
      let pairL' := Function.update pairL u (some v)
      let pairR' := Function.update pairR v (some u)
      have hp_prev' : TreePath root pairL' parentR a es' :=
        hp_prev.update_pairL ha'mem
      have hroot' : pairL' root = none := by
        rw [show pairL' root = Function.update pairL u (some v) root from rfl,
          Function.update_of_ne ha'root.symm]
        exact hroot
      have hamp' : AlmostMatchingPair pairL' pairR' b := by
        refine ⟨fun l hl => ?_, fun l w hw => ?_⟩
        · by_cases hl' : l = u
          · subst hl'
            simp only [pairL', Function.update_self, Option.some.injEq] at hl
            exact hv_ne_b hl
          · simp only [pairL', Function.update_of_ne hl'] at hl
            have h1 := (hamp.2 l b hv_ne_b.symm).mp hl
            have h2 := (hamp.2 u b hv_ne_b.symm).mp hpair_a'
            exact hl' (Option.some.inj (h1.symm.trans h2))
        · by_cases hl' : l = u <;> by_cases hwv : w = v
          · subst hl'; subst hwv; simp [pairL', pairR']
          · subst hl'
            simp only [pairL', pairR', Function.update_self, Function.update_of_ne hwv,
              Option.some.injEq]
            refine ⟨fun h => absurd h.symm hwv, fun h => ?_⟩
            have := (hamp.2 l w hwv).mpr h
            rw [hpair_a'] at this
            exact absurd (Option.some.inj this).symm hw
          · subst hwv
            simp only [pairL', pairR', Function.update_of_ne hl', Function.update_self,
              Option.some.injEq]
            exact ⟨fun h => absurd h (hamp.1 l), fun h => absurd h.symm hl'⟩
          · simp only [pairL', pairR', Function.update_of_ne hl', Function.update_of_ne hwv]
            exact hamp.2 l w hwv
      have hfuel' : es'.length + 1 ≤ k := by simp only [List.length_cons] at hfuel; omega
      obtain ⟨hmp', hLmono', hLiff', hRmono', hRb', hRiff', hedges', hsteps'⟩ :=
        ih hp_prev' hroot' hpar_b hbmem hamp' hfuel'
      have hpairR_b : pairR b = some u := (hamp.2 u b hv_ne_b.symm).mp hpair_a'
      refine ⟨hmp', ?_, ?_, ?_, ?_, ?_, ?_, by simpa [pairL', pairR'] using hsteps'⟩
      · intro l hl
        apply hLmono' l
        by_cases heq : l = u
        · subst heq; simp [pairL']
        · simpa [pairL', Function.update_of_ne heq] using hl
      · intro l
        rw [hLiff' l]
        by_cases heq : l = u
        · subst heq; simp [pairL', hpair_a']
        · simp [pairL', heq]
      · intro w hne hw
        by_cases hwb : w = b
        · subst hwb; exact hRb'
        · apply hRmono' w hwb
          simpa [pairR', Function.update_of_ne hne] using hw
      · exact hRmono' v hv_ne_b (by simp [pairR'])
      · intro w
        rw [hRiff' w]
        by_cases hwb : w = b
        · subst hwb; simp [hpairR_b]
        · by_cases hwv : w = v
          · subst hwv; simp [pairR']
          · simp [pairR', hwb, hwv]
      · intro l w hlw
        rcases hedges' l w hlw with h1 | h2 | h3
        · by_cases hl' : l = u
          · subst hl'
            simp only [pairL', Function.update_self, Option.some.injEq] at h1
            exact Or.inr (Or.inl (Prod.ext rfl h1.symm))
          · simp only [pairL', Function.update_of_ne hl'] at h1
            exact Or.inl h1
        · exact Or.inr (Or.inr (by rw [h2]; exact List.mem_cons_self))
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))

/-- **Lemma 3.1.1 (single augmentation step)** (`main.tex:347–355`):
Running `augmentChain` along a valid `TreePath` from `root` to `u` followed by an unmatched `v`
with `parentR v = some u`:
1. Restores `MatchingPair`,
2. Never unmatches any previously matched left or right vertex,
3. Matches `root` and `v` (strictly increasing `|M|` by `1`),
4. Only introduces edges `(u, v)` and edges in `es`,
5. Terminates in `es.length + 1 ≤ m` steps. -/
theorem lemma_3_1_1_augment {root : Fin m} {parentR : Fin r → Option (Fin m)}
    {u : Fin m} {es : List (Fin m × Fin r)}
    {pairL : Fin m → Option (Fin r)} {pairR : Fin r → Option (Fin m)}
    (hmp : MatchingPair pairL pairR)
    (hp : TreePath root pairL parentR u es)
    (hroot : pairL root = none)
    {v : Fin r} (hv_par : parentR v = some u) (hv_free : pairR v = none)
    {fuel : ℕ} (hfuel : m ≤ fuel) :
    let res := augmentChain parentR fuel (some v) pairL pairR
    MatchingPair res.1 res.2.1 ∧
    matchedLeft (pairToMatching res.1) = insert root (matchedLeft (pairToMatching pairL)) ∧
    matchedRight (pairToMatching res.1) = insert v (matchedRight (pairToMatching pairL)) ∧
    (pairToMatching res.1).card = (pairToMatching pairL).card + 1 ∧
    (∀ l w, res.1 l = some w → pairL l = some w ∨ (l, w) = (u, v) ∨ (l, w) ∈ es) ∧
    res.2.2 ≤ m := by
  have hv_mem : v ∉ es.map Prod.snd := by
    intro hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨_, u', hu'⟩ := hp.edge_props e he
    have := (hmp u' e.2).mp hu'
    rw [hv_free] at this
    cases this
  have hlen : es.length + 1 ≤ m := by have := hp.length_lt.2; omega
  have hamp := almostMatchingPair_of_unmatched hmp hv_free
  obtain ⟨hmp', _, hLiff', _, _, hRiff', hedges', hsteps'⟩ :=
    augmentChain_spec_aux hp hroot hv_par hv_mem hamp (hlen.trans hfuel)
  have hML : matchedLeft (pairToMatching (augmentChain parentR fuel (some v) pairL pairR).1) =
      insert root (matchedLeft (pairToMatching pairL)) := by
    ext l
    simp only [mem_matchedLeft_pairToMatching, Finset.mem_insert]
    exact hLiff' l
  have hMR : matchedRight (pairToMatching (augmentChain parentR fuel (some v) pairL pairR).1) =
      insert v (matchedRight (pairToMatching pairL)) := by
    ext w
    simp only [mem_matchedRight_pairToMatching hmp', mem_matchedRight_pairToMatching hmp,
      Finset.mem_insert]
    exact hRiff' w
  have hroot_not : root ∉ matchedLeft (pairToMatching pairL) := by
    rw [mem_matchedLeft_pairToMatching, hroot]; simp
  have hcard : (pairToMatching (augmentChain parentR fuel (some v) pairL pairR).1).card =
      (pairToMatching pairL).card + 1 := by
    rw [← card_matchedLeft (isMatching_pairToMatching hmp'),
      ← card_matchedLeft (isMatching_pairToMatching hmp), hML,
      Finset.card_insert_of_notMem hroot_not]
  exact ⟨hmp', hML, hMR, hcard, hedges', hsteps' ▸ hlen⟩

end MateArrays

end Papers.arxiv_2502_20889
