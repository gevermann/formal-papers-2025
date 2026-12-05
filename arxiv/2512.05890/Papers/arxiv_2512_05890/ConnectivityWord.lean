module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Aaron Geary, Robert P.
   Laudone, "Seaweed algebras with restricted part sizes", arXiv:2512.05890v3,
   https://arxiv.org/abs/2512.05890. Original paper copyright (c) 2026 Kassie Archer, Aaron Geary,
   Robert P. Laudone, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05890.GeneratingFunctions

/-!
# Connectivity Words and Single-Part Words `N_j`

This module formalizes `m`-connectivity words `connectivityWord`, single-part connectivity words
`singlePartWord` (`N_j` for `\frac{j}{1^j}`), and the line 352 connectivity-word verification from
Section 2 of Kassie Archer, Aaron Geary, and Robert P. Laudone, *Seaweed algebras with restricted
part sizes* (`arXiv:2512.05890v3`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_05890.connectivityStep`,
  `Papers.arxiv_2512_05890.connectivityPrefix`,
  `Papers.arxiv_2512_05890.connectivityWord`,
  `Papers.arxiv_2512_05890.connectivityWord_length`,
  `Papers.arxiv_2512_05890.connectivityWord_eq_iff`: `m`-connectivity words on the rightmost `m`
  nodes of a meander and exact equivalence-relation characterization.
- `Papers.arxiv_2512_05890.singlePartWord`,
  `Papers.arxiv_2512_05890.singlePartWord_even`,
  `Papers.arxiv_2512_05890.singlePartWord_odd`: single-part words `N_{2k}` and `N_{2k+1}`.
- `Papers.arxiv_2512_05890.line_352_word_check`: verification of the Section 2 example.

## Source correspondence

- Section 2 (`lines 349–353`): `connectivityWord`, `singlePartWord`, `singlePartWord_even`,
  `singlePartWord_odd`, `line_352_word_check`.
-/

public section

namespace Papers.arxiv_2512_05890

/-! ### Connectivity words `connectivityWord` and single-part words `N_j` -/

private def altWalkHasTarget {n : ℕ} (M : Meander n) (target : Fin n) :
    ℕ → Bool → Fin n → Bool :=
  Nat.rec (motive := fun _ ↦ Bool → Fin n → Bool)
    (fun _ x ↦ x == target)
    (fun _ ih b x ↦ x == target || ih (!b) (if b then M.upperArc x else M.lowerArc x))

private lemma altWalkHasTarget_sound {n : ℕ} (M : Meander n) (target : Fin n) :
    ∀ (k : ℕ) (b : Bool) (x : Fin n),
      altWalkHasTarget M target k b x = true → M.meanderGraph.Reachable x target
  | 0, _, x, h => by dsimp only [altWalkHasTarget] at h; rw [beq_iff_eq.mp h]
  | k + 1, b, x, h => by
    change (x == target || altWalkHasTarget M target k (!b)
      (if b then M.upperArc x else M.lowerArc x)) = true at h
    rcases Bool.or_eq_true _ _ |>.mp h with h | h
    · rw [beq_iff_eq.mp h]
    · have ih := altWalkHasTarget_sound M target k (!b) _ h
      split_ifs at ih <;> [exact (M.reachable_upperArc x).trans ih;
        exact (M.reachable_lowerArc x).trans ih]

private lemma altWalkHasTarget_of_isPath {n : ℕ} (M : Meander n) (target : Fin n) :
    ∀ (k : ℕ) (b : Bool) (x : Fin n) (p : M.meanderGraph.Walk x target),
      p.IsPath → p.length ≤ k →
      (∀ y (h : M.meanderGraph.Adj x y) p', p = SimpleGraph.Walk.cons h p' →
        (if b then M.upperArc x else M.lowerArc x) = y) →
      altWalkHasTarget M target k b x = true
  | 0, _, _, p, _, hlen, _ => by
    cases p with | nil => dsimp only [altWalkHasTarget]; simp | cons _ _ => simp at hlen
  | k + 1, b, x, p, hp, hlen, hmatch => by
    change (x == target || altWalkHasTarget M target k (!b)
      (if b then M.upperArc x else M.lowerArc x)) = true
    rw [Bool.or_eq_true]
    cases p with
    | nil => exact Or.inl (by simp)
    | @cons _ y _ hadj p' =>
      right; have hnext := hmatch y hadj p' rfl; rw [hnext]
      refine altWalkHasTarget_of_isPath M target k (!b) y p' hp.of_cons (by simp at hlen; omega) ?_
      intro z hadj' p'' hp''; subst hp''
      have hxz : x ≠ z := fun h ↦ by
        subst h; exact (List.nodup_cons.mp hp.support_nodup).1
          (List.mem_cons_of_mem y p''.start_mem_support)
      rcases (M.meanderGraph_adj y z).mp hadj' with ⟨_, hu | hl⟩ <;> cases b
      · simp [hu]
      · change M.upperArc x = y at hnext
        exact absurd ((by rw [← hnext, M.upperArc_apply_apply] : M.upperArc y = x).symm.trans hu)
          hxz
      · change M.lowerArc x = y at hnext
        exact absurd ((by rw [← hnext, M.lowerArc_apply_apply] : M.lowerArc y = x).symm.trans hl)
          hxz
      · simp [hl]

private lemma altReach_eq_true_iff {n : ℕ} (M : Meander n) (u v : Fin n) :
    (altWalkHasTarget M v n true u || altWalkHasTarget M v n false u) = true ↔
      M.meanderGraph.Reachable u v := by
  rw [Bool.or_eq_true]
  refine ⟨fun h ↦ h.elim (altWalkHasTarget_sound M v n true u)
      (altWalkHasTarget_sound M v n false u), fun hr ↦ ?_⟩
  rcases hr.exists_isPath with ⟨p, hp⟩
  have hlen : p.length ≤ n := by have := hp.length_lt; simp at this; omega
  cases p with
  | nil =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos u).ne'
    left; change (u == u || _) = true; simp
  | @cons _ y _ hadj p' =>
    rcases (M.meanderGraph_adj u y).mp hadj with ⟨_, hu | hl⟩
    · exact Or.inl (altWalkHasTarget_of_isPath M v n true u (SimpleGraph.Walk.cons hadj p') hp hlen
        (fun _ _ _ h ↦ by cases h; simp [hu]))
    · exact Or.inr (altWalkHasTarget_of_isPath M v n false u (SimpleGraph.Walk.cons hadj p') hp hlen
        (fun _ _ _ h ↦ by cases h; simp [hl]))

/-- One step of `connectivityWord` construction, appending the label `s_i` of node `n - 1 - i`. -/
@[expose] def connectivityStep {n : ℕ} (M : Meander n) (acc : List ℕ) (i : ℕ) : List ℕ :=
  if _hi : i < n then
    let u : Fin n := ⟨n - 1 - i, by omega⟩
    let hasTarget (target : Fin n) (initUpper : Bool) : Bool :=
      Nat.rec (motive := fun _ ↦ Bool → Fin n → Bool)
        (fun _ x ↦ x == target)
        (fun _ ih b x ↦ x == target || ih (!b) (if b then M.upperArc x else M.lowerArc x))
        n initUpper u
    let label :=
      match acc.zipIdx.findSome? (fun p ↦
        if p.2 < n then
          let v : Fin n := ⟨n - 1 - p.2, by omega⟩
          if hasTarget v true || hasTarget v false then some p.1 else none
        else none) with
      | some s => s
      | none => acc.foldl max 0 + 1
    acc ++ [label]
  else acc

/-- Forward prefix `[s_0, ..., s_{i-1}]` used to build `connectivityWord`. -/
@[expose] def connectivityPrefix {n : ℕ} (M : Meander n) : ℕ → List ℕ
  | 0 => []
  | i + 1 => connectivityStep M (connectivityPrefix M i) i

/-- The `m`-connectivity word `s_m ... s_1` of `M : Meander n` on the rightmost `m ≤ n` nodes. -/
@[expose] def connectivityWord {n : ℕ} (M : Meander n) (m : ℕ) (_hm : m ≤ n) : List ℕ :=
  (connectivityPrefix M m).reverse

private lemma connectivityStep_eq {n : ℕ} (M : Meander n) (acc : List ℕ) {i : ℕ} (hi : i < n) :
    connectivityStep M acc i =
      acc ++ [match acc.zipIdx.findSome? (fun p ↦
        if p.2 < n then
          if (altWalkHasTarget M ⟨n - 1 - p.2, by omega⟩ n true ⟨n - 1 - i, by omega⟩ ||
              altWalkHasTarget M ⟨n - 1 - p.2, by omega⟩ n false ⟨n - 1 - i, by omega⟩) then
            some p.1
          else none
        else none) with
      | some s => s
      | none => acc.foldl max 0 + 1] := by
  dsimp only [connectivityStep]; split_ifs; rfl

private lemma foldl_max_spec (init : ℕ) :
    ∀ L : List ℕ, init ≤ L.foldl max init ∧ ∀ x ∈ L, x ≤ L.foldl max init
  | [] => ⟨le_rfl, fun _ h ↦ by simp at h⟩
  | y :: ys => by
    rcases foldl_max_spec (max init y) ys with ⟨h1, h2⟩
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hm
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hm

private lemma connectivityPrefix_length {n : ℕ} (M : Meander n) :
    ∀ i ≤ n, (connectivityPrefix M i).length = i
  | 0, _ => rfl
  | i + 1, hi => by
    simp [connectivityPrefix, connectivityStep, show i < n by omega,
      connectivityPrefix_length M i (by omega)]

/-- Length of `connectivityWord M m hm` is `m`. -/
@[simp]
theorem connectivityWord_length {n : ℕ} (M : Meander n) (m : ℕ) (hm : m ≤ n) :
    (connectivityWord M m hm).length = m := by
  simp [connectivityWord, connectivityPrefix_length M m hm]

private lemma findSome?_congr {α β : Type*} {f g : α → Option β} :
    ∀ {L : List α}, (∀ x ∈ L, f x = g x) → L.findSome? f = L.findSome? g
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have ih := findSome?_congr fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    simp only [List.findSome?_cons, hx]; cases g x <;> simp [ih]

private lemma connectivityPrefix_getElem_of_le {n : ℕ} (M : Meander n) {i j k : ℕ}
    (hij : i ≤ j) (hj : j ≤ n) (hk : k < i) :
    (connectivityPrefix M j)[k]'(by rw [connectivityPrefix_length M j hj]; omega) =
      (connectivityPrefix M i)[k]'(by rw [connectivityPrefix_length M i (by omega)]; exact hk) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le hij with hij_lt | rfl
    · have hk_len : k < (connectivityPrefix M j).length := by
        rw [connectivityPrefix_length M j (by omega)]; omega
      have hsucc : (connectivityPrefix M (j + 1))[k]'(by
            rw [connectivityPrefix_length M (j + 1) hj]; omega) =
          (connectivityPrefix M j)[k]'hk_len := by
        simp only [connectivityPrefix, connectivityStep, show j < n by omega, ↓reduceDIte]
        exact List.getElem_append_left hk_len
      exact hsucc.trans (ih (by omega) (by omega))
    · rfl

private lemma connectivityPrefix_spec {n : ℕ} (M : Meander n) :
    ∀ (i : ℕ) (hi : i ≤ n),
      (∀ x ∈ connectivityPrefix M i, 1 ≤ x) ∧
      (∀ a b : ℕ, (ha : a < i) → (hb : b < i) →
        ((connectivityPrefix M i)[a]'(by rw [connectivityPrefix_length M i hi]; exact ha) =
            (connectivityPrefix M i)[b]'(by rw [connectivityPrefix_length M i hi]; exact hb) ↔
          M.meanderGraph.Reachable ⟨n - 1 - a, by omega⟩ ⟨n - 1 - b, by omega⟩))
  | 0, _ => ⟨fun _ h ↦ by simp [connectivityPrefix] at h, fun _ _ ha ↦ by omega⟩
  | i + 1, hi => by
    rcases connectivityPrefix_spec M i (by omega) with ⟨ih_pos, ih_iff⟩
    have hlt : i < n := by omega
    set acc := connectivityPrefix M i
    have hlen : acc.length = i := connectivityPrefix_length M i (by omega)
    let f : ℕ × ℕ → Option ℕ := fun p ↦ if p.2 < n then
      if (altWalkHasTarget M ⟨n - 1 - p.2, by omega⟩ n true ⟨n - 1 - i, by omega⟩ ||
          altWalkHasTarget M ⟨n - 1 - p.2, by omega⟩ n false ⟨n - 1 - i, by omega⟩) then
        some p.1 else none else none
    let lbl : ℕ := match acc.zipIdx.findSome? f with | some s => s | none => acc.foldl max 0 + 1
    have hstep_eq : connectivityPrefix M (i + 1) = acc ++ [lbl] := connectivityStep_eq M acc hlt
    have hpos_lbl : 1 ≤ lbl := by
      cases hfind : acc.zipIdx.findSome? f with
      | none => simp [lbl, hfind]
      | some s =>
        simp only [lbl, hfind]
        rcases List.findSome?_eq_some_iff.mp hfind with ⟨_, p, _, hmem, hp, _⟩
        have hp_mem := List.mem_zipIdx_iff_getElem?.mp
          (hmem ▸ List.mem_append_right _ List.mem_cons_self)
        dsimp [f] at hp; split_ifs at hp; simp only [Option.some.injEq] at hp
        rw [← hp]; exact ih_pos p.1 (List.mem_of_getElem? hp_mem)
    refine ⟨fun x hx ↦ ?_, fun a b ha hb ↦ ?_⟩
    · rw [hstep_eq, List.mem_append, List.mem_singleton] at hx
      exact hx.elim (ih_pos x) (fun h ↦ h ▸ hpos_lbl)
    · have hget_lt : ∀ {c : ℕ} (hc : c < i), (connectivityPrefix M (i + 1))[c]'(by
          rw [connectivityPrefix_length M (i + 1) hi]; omega) = acc[c]'(by rw [hlen]; exact hc) :=
        fun hc ↦ connectivityPrefix_getElem_of_le M (by omega) hi hc
      have hget_last : (connectivityPrefix M (i + 1))[i]'(by
          rw [connectivityPrefix_length M (i + 1) hi]; omega) = lbl := by
        simp only [hstep_eq]; rw [List.getElem_append_right (by omega)]; simp [hlen]
      have hmatch_last : ∀ b : ℕ, (hb : b < i) →
          (lbl = acc[b]'(by rw [hlen]; exact hb) ↔
            M.meanderGraph.Reachable ⟨n - 1 - i, by omega⟩ ⟨n - 1 - b, by omega⟩) := by
        intro b hb
        cases hfind : acc.zipIdx.findSome? f with
        | some s =>
          simp only [lbl, hfind]
          rcases List.findSome?_eq_some_iff.mp hfind with ⟨_, p, _, hmem, hp, _⟩
          rcases List.getElem?_eq_some_iff.mp
            (List.mem_zipIdx_iff_getElem?.mp (hmem ▸ List.mem_append_right _ List.mem_cons_self))
            with ⟨hp_lt, hp_val⟩
          have hk_lt : p.2 < i := by omega
          dsimp [f] at hp; simp only [show p.2 < n by omega, ↓reduceIte] at hp
          split_ifs at hp with hr; simp only [Option.some.injEq] at hp
          have hreach := (altReach_eq_true_iff M _ _).mp hr
          rw [← hp, ← hp_val, ih_iff p.2 b hk_lt hb]
          exact ⟨fun hr_pb ↦ hreach.trans hr_pb, fun hr_ib ↦ hreach.symm.trans hr_ib⟩
        | none =>
          simp only [lbl, hfind]; rw [List.findSome?_eq_none_iff] at hfind
          have hb_acc : b < acc.length := by rw [hlen]; exact hb
          have hf_none := hfind (acc[b]'hb_acc, b)
            (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hb_acc))
          dsimp [f] at hf_none; simp only [show b < n by omega, ↓reduceIte] at hf_none
          have hnot : ¬ M.meanderGraph.Reachable ⟨n - 1 - i, by omega⟩ ⟨n - 1 - b, by omega⟩ := by
            rw [← altReach_eq_true_iff]; intro ht; simp [ht] at hf_none
          have hle := (foldl_max_spec 0 acc).2 (acc[b]'hb_acc) (List.getElem_mem hb_acc)
          exact ⟨fun heq ↦ absurd heq (by omega), fun hr ↦ absurd hr hnot⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ha) with ha_lt | rfl <;>
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hb) with hb_lt | rfl
      · rw [hget_lt ha_lt, hget_lt hb_lt]; exact ih_iff a b ha_lt hb_lt
      · rw [hget_lt ha_lt, hget_last, eq_comm, hmatch_last a ha_lt]
        exact ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩
      · rw [hget_last, hget_lt hb_lt]; exact hmatch_last b hb_lt
      · exact ⟨fun _ ↦ SimpleGraph.Reachable.refl _, fun _ ↦ rfl⟩

private lemma connectivityPrefix_eq_of_reachable_iff {n₁ n₂ : ℕ} {M₁ : Meander n₁}
    {M₂ : Meander n₂} {m : ℕ} (hm₁ : m ≤ n₁) (hm₂ : m ≤ n₂)
    (hreach : ∀ a b : Fin m,
      M₁.meanderGraph.Reachable ⟨n₁ - 1 - a.val, by omega⟩ ⟨n₁ - 1 - b.val, by omega⟩ ↔
        M₂.meanderGraph.Reachable ⟨n₂ - 1 - a.val, by omega⟩ ⟨n₂ - 1 - b.val, by omega⟩) :
    ∀ i ≤ m, connectivityPrefix M₁ i = connectivityPrefix M₂ i
  | 0, _ => rfl
  | i + 1, hi => by
    have ih := connectivityPrefix_eq_of_reachable_iff hm₁ hm₂ hreach i (by omega)
    rw [connectivityPrefix, connectivityPrefix,
      connectivityStep_eq M₁ _ (by omega), connectivityStep_eq M₂ _ (by omega), ih]
    set acc := connectivityPrefix M₂ i
    have hacc_len : acc.length = i := connectivityPrefix_length M₂ i (by omega)
    have hfind :
        acc.zipIdx.findSome? (fun p ↦ if p.2 < n₁ then
          if (altWalkHasTarget M₁ ⟨n₁ - 1 - p.2, by omega⟩ n₁ true ⟨n₁ - 1 - i, by omega⟩ ||
              altWalkHasTarget M₁ ⟨n₁ - 1 - p.2, by omega⟩ n₁ false ⟨n₁ - 1 - i, by omega⟩) then
            some p.1 else none else none) =
        acc.zipIdx.findSome? (fun p ↦ if p.2 < n₂ then
          if (altWalkHasTarget M₂ ⟨n₂ - 1 - p.2, by omega⟩ n₂ true ⟨n₂ - 1 - i, by omega⟩ ||
              altWalkHasTarget M₂ ⟨n₂ - 1 - p.2, by omega⟩ n₂ false ⟨n₂ - 1 - i, by omega⟩) then
            some p.1 else none else none) := by
      apply findSome?_congr; intro p hp
      have hp_lt : p.2 < m := by have := List.mem_zipIdx hp; omega
      simp only [show p.2 < n₁ by omega, show p.2 < n₂ by omega, ↓reduceIte]
      have hiff := hreach ⟨i, hi⟩ ⟨p.2, hp_lt⟩
      rw [← altReach_eq_true_iff, ← altReach_eq_true_iff] at hiff
      cases h1 : (altWalkHasTarget M₁ _ _ _ _ || altWalkHasTarget M₁ _ _ _ _) <;>
        cases h2 : (altWalkHasTarget M₂ _ _ _ _ || altWalkHasTarget M₂ _ _ _ _) <;> simp_all
    rw [hfind]

/-- Two meanders have equal `m`-connectivity word iff their rightmost `m` nodes induce the same
connectivity equivalence relation. -/
theorem connectivityWord_eq_iff {n₁ n₂ : ℕ} {M₁ : Meander n₁} {M₂ : Meander n₂}
    {m : ℕ} (hm₁ : m ≤ n₁) (hm₂ : m ≤ n₂) :
    connectivityWord M₁ m hm₁ = connectivityWord M₂ m hm₂ ↔
      ∀ a b : Fin m,
        (M₁.meanderGraph.Reachable ⟨n₁ - 1 - a.val, by omega⟩ ⟨n₁ - 1 - b.val, by omega⟩ ↔
         M₂.meanderGraph.Reachable ⟨n₂ - 1 - a.val, by omega⟩ ⟨n₂ - 1 - b.val, by omega⟩) := by
  refine ⟨fun heq a b ↦ ?_, fun hr ↦ by
    simp only [connectivityWord, connectivityPrefix_eq_of_reachable_iff hm₁ hm₂ hr m le_rfl]⟩
  have hpre : connectivityPrefix M₁ m = connectivityPrefix M₂ m := by
    simpa [connectivityWord] using heq
  rw [← (connectivityPrefix_spec M₁ m hm₁).2 a.val b.val a.isLt b.isLt,
    ← (connectivityPrefix_spec M₂ m hm₂).2 a.val b.val a.isLt b.isLt]; simp [hpre]

/-- The `j`-connectivity word `N_j` of the single-part meander `\frac{j}{1^j}` for `1 ≤ j`. -/
@[expose] def singlePartWord (j : ℕ) (hj : 1 ≤ j) : List ℕ :=
  connectivityWord ⟨Composition.single j hj, Composition.ones j⟩ j le_rfl

private lemma reachable_singlePart_iff {j : ℕ} (hj : 1 ≤ j) (a b : Fin j) :
    (⟨Composition.single j hj, Composition.ones j⟩ : Meander j).meanderGraph.Reachable a b ↔
      a = b ∨ a = b.rev := by
  set M : Meander j := ⟨Composition.single j hj, Composition.ones j⟩
  refine ⟨fun hr ↦ ?_, ?_⟩
  · rw [SimpleGraph.reachable_iff_reflTransGen] at hr; induction hr with
    | refl => exact Or.inl rfl
    | @tail x y _ hadj ih =>
      rcases (M.meanderGraph_adj x y).mp hadj with ⟨hne, hu | hl⟩
      · have hy : y = x.rev := by rw [← hu, Meander.upperArc_def]; exact compArcPerm_single hj x
        rcases ih with rfl | rfl <;> simp [hy]
      · have hl_id : M.lowerArc x = x := by rw [Meander.lowerArc_def]; simp [M, compArcPerm_ones]
        exact absurd (hl_id.symm.trans hl) hne
  · rintro (rfl | rfl)
    · exact SimpleGraph.Reachable.refl _
    · by_cases hb : b.rev = b
      · rw [hb]
      · exact SimpleGraph.Adj.reachable ((M.meanderGraph_adj b.rev b).mpr
          ⟨hb, Or.inl (by rw [Meander.upperArc_def]; simp [M, compArcPerm_single hj])⟩)

private lemma foldl_max_range' : ∀ i : ℕ, (List.range' 1 i).foldl max 0 = i
  | 0 => rfl
  | k + 1 => by
    have hr_succ : List.range' 1 (k + 1) = List.range' 1 k ++ [1 + k] := by
      simpa [Nat.add_comm] using (List.range'_append (s := 1) (m := k) (n := 1) (step := 1)).symm
    rw [hr_succ, List.foldl_append, foldl_max_range' k]
    simp only [List.foldl_cons, List.foldl_nil]; omega

private lemma connectivityPrefix_singlePart_left {j : ℕ} (hj : 1 ≤ j) :
    ∀ i ≤ (j + 1) / 2,
      connectivityPrefix ⟨Composition.single j hj, Composition.ones j⟩ i = List.range' 1 i
  | 0, _ => rfl
  | i + 1, hi => by
    set M : Meander j := ⟨Composition.single j hj, Composition.ones j⟩
    have ih := connectivityPrefix_singlePart_left hj i (by omega)
    have hlen : (connectivityPrefix M i).length = i := connectivityPrefix_length M i (by omega)
    have hnone :
        (connectivityPrefix M i).zipIdx.findSome? (fun p ↦ if p.2 < j then
          if (altWalkHasTarget M ⟨j - 1 - p.2, by omega⟩ j true ⟨j - 1 - i, by omega⟩ ||
              altWalkHasTarget M ⟨j - 1 - p.2, by omega⟩ j false ⟨j - 1 - i, by omega⟩) then
            some p.1 else none else none) = none := by
      rw [List.findSome?_eq_none_iff]; intro p hp
      have hp_lt : p.2 < i := by have := List.mem_zipIdx hp; omega
      simp only [show p.2 < j by omega, ↓reduceIte]
      have hnot_r :
          (altWalkHasTarget M ⟨j - 1 - p.2, by omega⟩ j true ⟨j - 1 - i, by omega⟩ ||
           altWalkHasTarget M ⟨j - 1 - p.2, by omega⟩ j false ⟨j - 1 - i, by omega⟩) = false := by
        rw [← Bool.not_eq_true, altReach_eq_true_iff, reachable_singlePart_iff hj,
          Fin.ext_iff, Fin.ext_iff, Fin.val_rev]; dsimp; omega
      simp [hnot_r]
    have hr_succ : List.range' 1 (i + 1) = List.range' 1 i ++ [1 + i] := by
      simpa [Nat.add_comm] using (List.range'_append (s := 1) (m := i) (n := 1) (step := 1)).symm
    rw [connectivityPrefix, connectivityStep_eq M _ (by omega), hnone, ih,
      foldl_max_range' i, hr_succ]
    simp [Nat.add_comm]

private lemma getElem_connectivityPrefix_singlePart {j : ℕ} (hj : 1 ≤ j) {a : ℕ} (ha : a < j) :
    (connectivityPrefix ⟨Composition.single j hj, Composition.ones j⟩ j)[a]'(by
      rw [connectivityPrefix_length _ j le_rfl]; exact ha) =
      if a < (j + 1) / 2 then a + 1 else j - a := by
  set M : Meander j := ⟨Composition.single j hj, Composition.ones j⟩
  by_cases hal : a < (j + 1) / 2
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hal hn,
      connectivityPrefix_getElem_of_le M (show (j + 1) / 2 ≤ j by omega) le_rfl hal]
    dsimp only [M]; simp [connectivityPrefix_singlePart_left hj ((j + 1) / 2) le_rfl]; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hal]
    have hb_lt : j - 1 - a < (j + 1) / 2 := by omega
    have hreach : M.meanderGraph.Reachable ⟨j - 1 - a, by omega⟩
        ⟨j - 1 - (j - 1 - a), by omega⟩ := by
      rw [reachable_singlePart_iff hj]; right; ext; simp only [Fin.val_rev]; omega
    rw [((connectivityPrefix_spec M j le_rfl).2 a (j - 1 - a) ha (by omega)).mpr hreach,
      connectivityPrefix_getElem_of_le M (show (j + 1) / 2 ≤ j by omega) le_rfl hb_lt]
    dsimp only [M]; simp [connectivityPrefix_singlePart_left hj ((j + 1) / 2) le_rfl]; omega

/-- For even `j = 2k` (`1 ≤ k`), `N_{2k} = [1, ..., k] ++ [k, ..., 1]`. -/
theorem singlePartWord_even {k : ℕ} (hk : 1 ≤ k) :
    singlePartWord (2 * k) (by omega) = List.range' 1 k ++ (List.range' 1 k).reverse := by
  apply List.ext_getElem
  · simp [singlePartWord, connectivityWord_length]; omega
  · intro i hi1 _
    have hik : i < 2 * k := by simpa [singlePartWord, connectivityWord_length] using hi1
    simp only [singlePartWord, connectivityWord, List.getElem_reverse,
      connectivityPrefix_length _ (2 * k) le_rfl]
    rw [getElem_connectivityPrefix_singlePart (j := 2 * k) (by omega) (by omega),
      show (2 * k + 1) / 2 = k by omega]
    by_cases hil : i < k
    · rw [ite_eq_right_iff.mpr (by omega), List.getElem_append_left (by simp [hil]),
        List.getElem_range']; omega
    · rw [ite_eq_left_iff.mpr (by omega), List.getElem_append_right (by simp; omega)]
      simp only [List.length_range', List.getElem_reverse, List.getElem_range']; omega

/-- For odd `j = 2k + 1`, `N_{2k+1} = [1, ..., k] ++ [k + 1] ++ [k, ..., 1]`. -/
theorem singlePartWord_odd (k : ℕ) :
    singlePartWord (2 * k + 1) (by omega) =
      List.range' 1 k ++ [k + 1] ++ (List.range' 1 k).reverse := by
  apply List.ext_getElem
  · simp [singlePartWord, connectivityWord_length]; omega
  · intro i hi1 _
    have hik : i < 2 * k + 1 := by simpa [singlePartWord, connectivityWord_length] using hi1
    simp only [singlePartWord, connectivityWord, List.getElem_reverse,
      connectivityPrefix_length _ (2 * k + 1) le_rfl, List.append_assoc]
    rw [getElem_connectivityPrefix_singlePart (j := 2 * k + 1) (by omega) (by omega),
      show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    by_cases hil : i < k
    · rw [ite_eq_right_iff.mpr (by omega), List.getElem_append_left (by simp [hil]),
        List.getElem_range']; omega
    · rw [ite_eq_left_iff.mpr (by omega), List.getElem_append_right (by simp; omega)]
      simp only [List.length_range', List.cons_append]
      by_cases hik_eq : i = k
      · subst hik_eq; simp only [Nat.sub_self, List.getElem_cons_zero]; omega
      · obtain ⟨d, hd⟩ : ∃ d, i - k = d + 1 := ⟨i - k - 1, by omega⟩
        simp only [hd, List.getElem_cons_succ, List.nil_append, List.getElem_reverse,
          List.getElem_range', List.length_range']; omega

/-- Verification of Section 2 (`line 352` of `arXiv:2512.05890v3`): `[3, 2, 6, 1, 3].sum = 15`
(giving `m = 15 - 8 = 7`), and for `M = \frac{3|2|6|1|3}{3|5|1^7}` the `6`-connectivity word is
`[5, 4, 3, 1, 2, 1]` and the `7`-connectivity word is `[5, 5, 4, 3, 1, 2, 1]`. -/
theorem line_352_word_check :
    let M : Meander 15 :=
      ⟨compOfList [3, 2, 6, 1, 3] (by decide),
       compOfList [3, 5, 1, 1, 1, 1, 1, 1, 1] (by decide)⟩
    ([3, 2, 6, 1, 3] : List ℕ).sum = 15 ∧
    connectivityWord M 6 (by decide) = [5, 4, 3, 1, 2, 1] ∧
    connectivityWord M 7 (by decide) = [5, 5, 4, 3, 1, 2, 1] := by
  decide

end Papers.arxiv_2512_05890
end
