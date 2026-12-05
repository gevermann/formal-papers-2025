module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sougata Bose, Daniel Hausmann, Soumyajit
   Paul, Sven Schewe, Tansholpan Zhanabekova, "Generalised Reachability Games Revisited",
   arXiv:2509.14091, https://arxiv.org/abs/2509.14091. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14091.Defs

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Singleton and All-but-One-Singleton Characterizations

This module proves the structural characterizations underlying Theorems 1 (singleton case),
3 (`thm:genReachSingletons`), and 4 (`thm:genReachFPT`):

* `GenReachGame.evWinsGenReach_singletons_iff`: total-preorder attractor characterization of
  singleton generalised reachability games (Fijalkow–Horn 2010; `main.tex:195`).
* `GenReachGame.evWinsGenReach_allButOne_chain_iff`: **Theorem 3**
  (`\label{thm:genReachSingletons}`, `main.tex:374–460`) characterizing games with singleton
  targets and one non-singleton target `F₀`.
* `GenReachGame.evWinsGenReachFamily_dedup_iff`: attractor-equivalence deduplication
  (`main.tex:522–523`) showing duplicate-attractor singleton targets may be collapsed without
  changing the winner.
-/

public section

namespace Papers.arxiv_2509_14091

/-! ### Helper Transitions for Chain and Detour Strategies -/

/-- Advance a chain-stage counter across consecutive sets containing `v`. -/
private noncomputable def chainAdvance {n : ℕ} (S : List (Finset (Fin n))) (v : Fin n) :
    ℕ → ℕ → ℕ
  | p, 0 => p
  | p, fuel + 1 =>
    by
      classical
      exact if hp : p < S.length then if v ∈ S[p]'hp then chainAdvance S v (p + 1) fuel else p
        else p

private theorem chainAdvance_ge {n : ℕ} (S : List (Finset (Fin n))) (v : Fin n) (p fuel : ℕ) :
    p ≤ chainAdvance S v p fuel := by
  induction fuel generalizing p with
  | zero => exact le_rfl
  | succ fuel ih =>
    unfold chainAdvance
    split_ifs
    · exact (Nat.le_succ p).trans (ih (p + 1))
    · exact le_rfl
    · exact le_rfl

private theorem chainAdvance_le {n : ℕ} (S : List (Finset (Fin n))) (v : Fin n) (p fuel : ℕ)
    (hp : p ≤ S.length) : chainAdvance S v p fuel ≤ S.length := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
    unfold chainAdvance
    split_ifs with hlt _
    · exact ih (p + 1) hlt
    · exact hp
    · exact hp

private theorem chainAdvance_spec {n : ℕ} (S : List (Finset (Fin n))) (v : Fin n) (p fuel : ℕ)
    (hp : p ≤ S.length) (hfuel : S.length - p ≤ fuel) :
    (∀ q (hq : q < S.length), p ≤ q → q < chainAdvance S v p fuel → v ∈ S[q]'hq) ∧
    (∀ hlt : chainAdvance S v p fuel < S.length, v ∉ S[chainAdvance S v p fuel]'hlt) := by
  induction fuel generalizing p with
  | zero =>
    have hpeq : p = S.length := by omega
    subst hpeq
    exact ⟨fun q _ h1 h2 => by simp [chainAdvance] at h2; omega,
      fun hlt => by simp [chainAdvance] at hlt⟩
  | succ fuel ih =>
    unfold chainAdvance
    split_ifs with hlt hmem
    · obtain ⟨h1, h2⟩ := ih (p + 1) hlt (by omega)
      refine ⟨fun q hq hq1 hq2 => ?_, h2⟩
      by_cases hqp : q = p
      · subst hqp; exact hmem
      · exact h1 q hq (by omega) hq2
    · exact ⟨fun q _ hq1 hq2 => by omega, fun _ => hmem⟩
    · exact ⟨fun q _ hq1 hq2 => by omega, fun h => absurd h hlt⟩

/-- Compute the chain phase reached along a prefix list `l`. -/
private noncomputable def chainPhaseOf {n : ℕ} (S : List (Finset (Fin n))) :
    List (Fin n) → ℕ → ℕ
  | [], p => p
  | v :: rest, p => chainPhaseOf S rest (chainAdvance S v p S.length)

private theorem chainPhaseOf_append_singleton {n : ℕ} (S : List (Finset (Fin n)))
    (l : List (Fin n)) (v : Fin n) (p : ℕ) :
    chainPhaseOf S (l ++ [v]) p = chainAdvance S v (chainPhaseOf S l p) S.length := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => exact ih _

private theorem getElem_congr_idx {α : Type*} (L : List α) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : i = j) : L[i]'hi = L[j]'hj := by
  subst h; rfl

private theorem attrRank_congr {G : GenReachGame} {S : Finset (Fin G.numVerts)}
    {u v : Fin G.numVerts} (hu : u ∈ G.attr S) (hv : v ∈ G.attr S) (h : u = v) :
    G.attrRank S u hu = G.attrRank S v hv := by
  subst h; rfl

private theorem dropLast_append_singleton {α : Type*} (l : List α) (x : α) :
    (l ++ [x]).dropLast = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [List.cons_append, List.dropLast_cons_cons]
      exact congrArg (a :: ·) ih

/-- Transition function for the 4-mode detour automaton in `evWinsGenReachFamily_dedup_iff`. -/
private def dedupStep {n : ℕ} (t₁ t₂ : Fin n) (st : ℕ × List (Fin n)) (w : Fin n) :
    ℕ × List (Fin n) :=
  match st.1 with
  | 0 => if w = t₁ then (1, st.2) else (0, st.2 ++ [w])
  | 1 => if w = t₂ then (2, st.2) else (1, st.2)
  | 2 => if w = t₁ then (3, st.2 ++ [w]) else (2, st.2)
  | _ => (3, st.2 ++ [w])

/-! ### Total Preorder Characterization of Singleton Targets -/

namespace GenReachGame

variable (G : GenReachGame)

/-- Two vertices satisfy `u ∈ Attr_Eve({v})` iff `Attr_Eve({u}) ⊆ Attr_Eve({v})`. -/
theorem mem_attr_singleton_iff_subset (u v : Fin G.numVerts) :
    u ∈ G.attr {v} ↔ G.attr {u} ⊆ G.attr {v} := by
  constructor
  · intro huv
    have hsub : ({u} : Finset (Fin G.numVerts)) ⊆ G.attr {v} := Finset.singleton_subset_iff.mpr huv
    calc G.attr {u} ⊆ G.attr (G.attr {v}) := G.attr_mono hsub
      _ = G.attr {v} := G.attr_idem {v}
  · intro hsub
    exact hsub (G.subset_attr {u} (Finset.mem_singleton_self u))

/-- If `G.attr {t₁}` and `G.attr {t₂}` are incomparable under inclusion, then Eve cannot win any
generalised reachability family containing both `{t₁}` and `{t₂}`. -/
theorem not_evWins_of_incomparable_singleton_attr {u₀ t₁ t₂ : Fin G.numVerts}
    {F' : Finset (Finset (Fin G.numVerts))}
    (h₁ : ({t₁} : Finset (Fin G.numVerts)) ∈ F') (h₂ : ({t₂} : Finset (Fin G.numVerts)) ∈ F')
    (h12 : ¬ G.attr {t₁} ⊆ G.attr {t₂}) (h21 : ¬ G.attr {t₂} ⊆ G.attr {t₁}) :
    ¬ G.EvWinsGenReachFamilyFrom u₀ F' := by
  have ht1 : t₁ ∉ G.attr {t₂} := fun h => h12 ((G.mem_attr_singleton_iff_subset t₁ t₂).mp h)
  have ht2 : t₂ ∉ G.attr {t₁} := fun h => h21 ((G.mem_attr_singleton_iff_subset t₂ t₁).mp h)
  rintro ⟨σ, hσ⟩
  classical
  let firstHit (l : List (Fin G.numVerts)) : Option Bool :=
    l.findSome? fun v => if v = t₁ then some true else if v = t₂ then some false else none
  let τ : G.AdamStrategy :=
    { move := fun h u =>
        match firstHit (h ++ [u]) with
        | some true => (G.attrAdamSafetyStrategy {t₂}).move h u
        | some false => (G.attrAdamSafetyStrategy {t₁}).move h u
        | none => G.defaultAdamStrategy.move h u
      valid := fun h u ha => by
        cases firstHit (h ++ [u]) with
        | none => exact G.defaultAdamStrategy.valid h u ha
        | some b =>
          cases b
          · exact (G.attrAdamSafetyStrategy {t₁}).valid h u ha
          · exact (G.attrAdamSafetyStrategy {t₂}).valid h u ha }
  have hfirst_append : ∀ (l : List (Fin G.numVerts)) (b : Bool) (w : List (Fin G.numVerts)),
      firstHit l = some b → firstHit (l ++ w) = some b := by
    intro l b w hl
    induction l with
    | nil => simp [firstHit] at hl
    | cons a l ih =>
      simp only [firstHit, List.cons_append, List.findSome?_cons] at hl ⊢
      cases h : (if a = t₁ then some true else if a = t₂ then some false else none) with
      | none => rw [h] at hl; exact ih hl
      | some c => rw [h] at hl; exact hl
  have hpref_eq : ∀ k, (G.playPrefix σ τ u₀ (k + 1)).1 =
      (G.playPrefix σ τ u₀ k).1 ++ [G.play σ τ u₀ k] := fun _ => rfl
  have hlock_true : ∀ k, firstHit ((G.playPrefix σ τ u₀ k).1 ++ [G.play σ τ u₀ k]) = some true →
      G.play σ τ u₀ k ∉ G.attr {t₂} →
      ∀ m, G.play σ τ u₀ (k + m) ∉ G.attr {t₂} := by
    intro k hk hnot m
    induction m with
    | zero => exact hnot
    | succ m ih =>
      have hfm : firstHit ((G.playPrefix σ τ u₀ (k + m)).1 ++ [G.play σ τ u₀ (k + m)]) =
          some true := by
        clear ih
        induction m with
        | zero => exact hk
        | succ m' ihm' =>
          rw [show k + (m' + 1) = (k + m') + 1 by omega, hpref_eq]
          exact hfirst_append _ true [G.play σ τ u₀ (k + m' + 1)] ihm'
      rw [show k + (m + 1) = (k + m) + 1 by omega, play_succ]
      set u := G.play σ τ u₀ (k + m)
      set h := (G.playPrefix σ τ u₀ (k + m)).1
      cases he : G.isEve u
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hmove : τ.move h u = (G.attrAdamSafetyStrategy {t₂}).move h u := by
          simp [τ, hfm]
        rw [hmove]
        exact G.attrAdamSafetyStrategy_notMem_attr ih he
      · simp only [↓reduceIte]
        exact G.notMem_attr_of_isEve_edge ih he (σ.valid _ _ he)
  have hlock_false : ∀ k, firstHit ((G.playPrefix σ τ u₀ k).1 ++ [G.play σ τ u₀ k]) = some false →
      G.play σ τ u₀ k ∉ G.attr {t₁} →
      ∀ m, G.play σ τ u₀ (k + m) ∉ G.attr {t₁} := by
    intro k hk hnot m
    induction m with
    | zero => exact hnot
    | succ m ih =>
      have hfm : firstHit ((G.playPrefix σ τ u₀ (k + m)).1 ++ [G.play σ τ u₀ (k + m)]) =
          some false := by
        clear ih
        induction m with
        | zero => exact hk
        | succ m' ihm' =>
          rw [show k + (m' + 1) = (k + m') + 1 by omega, hpref_eq]
          exact hfirst_append _ false [G.play σ τ u₀ (k + m' + 1)] ihm'
      rw [show k + (m + 1) = (k + m) + 1 by omega, play_succ]
      set u := G.play σ τ u₀ (k + m)
      set h := (G.playPrefix σ τ u₀ (k + m)).1
      cases he : G.isEve u
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hmove : τ.move h u = (G.attrAdamSafetyStrategy {t₁}).move h u := by
          simp [τ, hfm]
        rw [hmove]
        exact G.attrAdamSafetyStrategy_notMem_attr ih he
      · simp only [↓reduceIte]
        exact G.notMem_attr_of_isEve_edge ih he (σ.valid _ _ he)
  obtain ⟨j₁, hj₁⟩ := hσ τ {t₁} h₁
  obtain ⟨j₂, hj₂⟩ := hσ τ {t₂} h₂
  rw [Finset.mem_singleton] at hj₁ hj₂
  have hex : ∃ j, G.play σ τ u₀ j = t₁ ∨ G.play σ τ u₀ j = t₂ := ⟨j₁, Or.inl hj₁⟩
  let k₀ := Nat.find hex
  have hk₀ : G.play σ τ u₀ k₀ = t₁ ∨ G.play σ τ u₀ k₀ = t₂ := Nat.find_spec hex
  have hk₀_min : ∀ j < k₀, G.play σ τ u₀ j ≠ t₁ ∧ G.play σ τ u₀ j ≠ t₂ := fun j hj => by
    have := Nat.find_min hex hj
    push Not at this
    exact this
  have hnone_pref : firstHit (G.playPrefix σ τ u₀ k₀).1 = none := by
    rw [List.findSome?_eq_none_iff]
    intro v hv
    obtain ⟨j, hj, rfl⟩ := (G.mem_playPrefix_fst_iff σ τ u₀ k₀ v).mp hv
    have hne := hk₀_min j hj
    simp [hne.1, hne.2]
  have hfirst_append_none : ∀ (l : List (Fin G.numVerts)) (w : List (Fin G.numVerts)),
      firstHit l = none → firstHit (l ++ w) = firstHit w := by
    intro l w hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [firstHit, List.cons_append, List.findSome?_cons] at hl ⊢
      cases h : (if a = t₁ then some true else if a = t₂ then some false else none) with
      | none => rw [h] at hl; exact ih hl
      | some c => rw [h] at hl; simp at hl
  rcases hk₀ with hEq1 | hEq2
  · have hfk : firstHit ((G.playPrefix σ τ u₀ k₀).1 ++ [G.play σ τ u₀ k₀]) = some true := by
      rw [hfirst_append_none _ _ hnone_pref]; simp [firstHit, hEq1]
    have hle : k₀ ≤ j₂ := Nat.find_min' hex (Or.inr hj₂)
    have hnot := hlock_true k₀ hfk (hEq1.symm ▸ ht1) (j₂ - k₀)
    rw [Nat.add_sub_cancel' hle, hj₂] at hnot
    exact hnot (G.subset_attr {t₂} (Finset.mem_singleton_self t₂))
  · have hne12 : t₂ ≠ t₁ := fun h => ht2 (h ▸ G.subset_attr {t₁} (Finset.mem_singleton_self t₁))
    have hfk : firstHit ((G.playPrefix σ τ u₀ k₀).1 ++ [G.play σ τ u₀ k₀]) = some false := by
      rw [hfirst_append_none _ _ hnone_pref]; simp [firstHit, hEq2, hne12]
    have hle : k₀ ≤ j₁ := Nat.find_min' hex (Or.inl hj₁)
    have hnot := hlock_false k₀ hfk (hEq2.symm ▸ ht2) (j₁ - k₀)
    rw [Nat.add_sub_cancel' hle, hj₁] at hnot
    exact hnot (G.subset_attr {t₁} (Finset.mem_singleton_self t₁))

/-- Given a finite sequence of target sets `S_0, …, S_{r-1}` with `u₀ ∈ Attr_Eve(S_0)` and
`S_i ⊆ Attr_Eve(S_{i+1})` for all `i + 1 < r`, Eve has a strategy visiting every `S_i` in order. -/
theorem evWinsGenReach_chain {u₀ : Fin G.numVerts} (S : List (Finset (Fin G.numVerts)))
    (hstart : ∀ (h0 : 0 < S.length), u₀ ∈ G.attr (S[0]'h0))
    (hchain : ∀ (i : ℕ) (hi : i + 1 < S.length),
      S[i]'(by omega) ⊆ G.attr (S[i + 1]'hi)) :
    ∃ σ : G.EveStrategy, ∀ τ : G.AdamStrategy, ∀ (i : ℕ) (hi : i < S.length),
      G.Visits (G.play σ τ u₀) (S[i]'hi) := by
  classical
  let σ : G.EveStrategy :=
    { move := fun h u =>
        let p := chainPhaseOf S (h ++ [u]) 0
        if hp : p < S.length then (G.attrEveStrategy (S[p]'hp)).move h u
        else G.defaultEveStrategy.move h u
      valid := fun h u he => by
        dsimp only
        split_ifs with hp
        · exact (G.attrEveStrategy (S[chainPhaseOf S (h ++ [u]) 0]'hp)).valid h u he
        · exact G.defaultEveStrategy.valid h u he }
  refine ⟨σ, fun τ => ?_⟩
  let ph (k : ℕ) : ℕ := chainPhaseOf S ((G.playPrefix σ τ u₀ k).1 ++ [G.play σ τ u₀ k]) 0
  have hph_succ : ∀ k, ph (k + 1) = chainAdvance S (G.play σ τ u₀ (k + 1)) (ph k) S.length :=
    fun k => by
      simp only [ph, playPrefix_succ, chainPhaseOf_append_singleton]
      rfl
  have hph_le : ∀ k, ph k ≤ S.length := by
    intro k
    induction k with
    | zero => exact chainAdvance_le S _ 0 S.length (Nat.zero_le _)
    | succ k ih => rw [hph_succ]; exact chainAdvance_le S _ _ _ ih
  have hph_mono : ∀ k, ph k ≤ ph (k + 1) := fun k => by
    rw [hph_succ]; exact chainAdvance_ge S _ _ _
  have hph_visited : ∀ k q (hq : q < S.length), q < ph k →
      ∃ j ≤ k, G.play σ τ u₀ j ∈ S[q]'hq := by
    intro k
    induction k with
    | zero =>
      intro q hq hq0
      have hspec := (chainAdvance_spec S u₀ 0 S.length (Nat.zero_le _) (by omega)).1
      exact ⟨0, le_rfl, hspec q hq (Nat.zero_le _) hq0⟩
    | succ k ih =>
      intro q hq hqk1
      by_cases hqk : q < ph k
      · obtain ⟨j, hj, hmem⟩ := ih q hq hqk
        exact ⟨j, by omega, hmem⟩
      · rw [hph_succ] at hqk1
        have hspec := (chainAdvance_spec S (G.play σ τ u₀ (k + 1)) (ph k) S.length
          (hph_le k) (by omega)).1
        exact ⟨k + 1, le_rfl, hspec q hq (by omega) hqk1⟩
  have hph_notMem : ∀ k (hp : ph k < S.length), G.play σ τ u₀ k ∉ S[ph k]'hp := by
    intro k
    cases k with
    | zero =>
      intro hp
      exact (chainAdvance_spec S u₀ 0 S.length (Nat.zero_le _) (by omega)).2 hp
    | succ k' =>
      intro hp
      have hst : chainAdvance S (G.play σ τ u₀ (k' + 1)) (ph k') S.length < S.length := by
        rw [← hph_succ k']; exact hp
      have hnot := (chainAdvance_spec S (G.play σ τ u₀ (k' + 1)) (ph k') S.length
        (hph_le k') (by omega)).2 hst
      rwa [getElem_congr_idx S hp hst (hph_succ k')]
  have hph_in_attr : ∀ k (hp : ph k < S.length), G.play σ τ u₀ k ∈ G.attr (S[ph k]'hp) := by
    intro k
    induction k with
    | zero =>
      intro hp
      change u₀ ∈ G.attr (S[ph 0]'hp)
      by_cases h0 : ph 0 = 0
      · have h0lt : 0 < S.length := by omega
        rw [getElem_congr_idx S hp h0lt h0]
        exact hstart h0lt
      · have hprev : ph 0 - 1 < ph 0 := by omega
        have hmem := (chainAdvance_spec S u₀ 0 S.length (Nat.zero_le _) (by omega)).1
          (ph 0 - 1) (by omega) (Nat.zero_le _) hprev
        have hch := hchain (ph 0 - 1) (by omega)
        rw [getElem_congr_idx S hp (show ph 0 - 1 + 1 < S.length by omega) (by omega)]
        exact hch hmem
    | succ k ih =>
      intro hp1
      have hpk_le : ph k ≤ ph (k + 1) := hph_mono k
      by_cases heq : ph (k + 1) = ph k
      · have hpk : ph k < S.length := by omega
        have hu := ih hpk
        have hnot : G.play σ τ u₀ k ∉ S[ph k]'hpk := hph_notMem k hpk
        obtain ⟨hv, -⟩ := G.attrEveStrategy_step_rank hu hnot (G.playPrefix σ τ u₀ k).1 τ
        have hmove_eq : (if G.isEve (G.play σ τ u₀ k) then
            (G.attrEveStrategy (S[ph k]'hpk)).move (G.playPrefix σ τ u₀ k).1 (G.play σ τ u₀ k)
            else τ.move (G.playPrefix σ τ u₀ k).1 (G.play σ τ u₀ k)) =
            G.play σ τ u₀ (k + 1) := by
          rw [play_succ]
          cases h : G.isEve (G.play σ τ u₀ k)
          · simp
          · simp [σ, ph, hpk]
        rw [hmove_eq] at hv
        rwa [getElem_congr_idx S hp1 hpk heq]
      · have hprev : ph (k + 1) - 1 < chainAdvance S (G.play σ τ u₀ (k + 1)) (ph k) S.length := by
          rw [← hph_succ k]; omega
        have hge : ph k ≤ ph (k + 1) - 1 := by omega
        have hmem : G.play σ τ u₀ (k + 1) ∈ S[ph (k + 1) - 1]'(by omega) :=
          (chainAdvance_spec S (G.play σ τ u₀ (k + 1)) (ph k) S.length
            (hph_le k) (by omega)).1 (ph (k + 1) - 1) (by omega) hge hprev
        have hch := hchain (ph (k + 1) - 1) (by omega)
        rw [getElem_congr_idx S hp1 (show ph (k + 1) - 1 + 1 < S.length by omega) (by omega)]
        exact hch hmem
  have hreach_step : ∀ k, ph k < S.length → ∃ k' > k, ph k < ph k' := by
    intro k hpk
    by_contra hstay
    push Not at hstay
    have hconst : ∀ m, ph (k + m) = ph k := fun m => by
      induction m with
      | zero => rfl
      | succ m ih =>
        have h1 : ph k ≤ ph (k + (m + 1)) := ih ▸ hph_mono (k + m)
        have h2 : ph (k + (m + 1)) ≤ ph k := hstay (k + (m + 1)) (by omega)
        omega
    have hrank_dec : ∀ m,
        let hk : G.play σ τ u₀ (k + m) ∈ G.attr (S[ph k]'hpk) := by
          have hlt : ph (k + m) < S.length := by rw [hconst m]; exact hpk
          have hm := hph_in_attr (k + m) hlt
          rwa [getElem_congr_idx S hlt hpk (hconst m)] at hm
        G.attrRank (S[ph k]'hpk) _ hk + m ≤
          G.attrRank (S[ph k]'hpk) (G.play σ τ u₀ k) (hph_in_attr k hpk) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hkm_eq := hconst m
        have hkm_lt : ph (k + m) < S.length := by omega
        have hnot : G.play σ τ u₀ (k + m) ∉ S[ph k]'hpk := by
          have hn := hph_notMem (k + m) hkm_lt
          rwa [getElem_congr_idx S hkm_lt hpk hkm_eq] at hn
        have hu_mem : G.play σ τ u₀ (k + m) ∈ G.attr (S[ph k]'hpk) := by
          have hm := hph_in_attr (k + m) hkm_lt
          rwa [getElem_congr_idx S hkm_lt hpk hkm_eq] at hm
        obtain ⟨hv, hlt⟩ := G.attrEveStrategy_step_rank hu_mem hnot
          (G.playPrefix σ τ u₀ (k + m)).1 τ
        have hmove_eq : (if G.isEve (G.play σ τ u₀ (k + m)) then
            (G.attrEveStrategy (S[ph k]'hpk)).move (G.playPrefix σ τ u₀ (k + m)).1
              (G.play σ τ u₀ (k + m))
            else τ.move (G.playPrefix σ τ u₀ (k + m)).1 (G.play σ τ u₀ (k + m))) =
            G.play σ τ u₀ (k + (m + 1)) := by
          rw [show k + (m + 1) = (k + m) + 1 by omega, play_succ]
          cases h : G.isEve (G.play σ τ u₀ (k + m))
          · simp
          · simp only [↓reduceIte, σ, show chainPhaseOf S
              ((G.playPrefix σ τ u₀ (k + m)).1 ++ [G.play σ τ u₀ (k + m)]) 0 = ph (k + m) from rfl,
              hkm_lt, ↓reduceDIte]
            rw [getElem_congr_idx S hkm_lt hpk hkm_eq]
        have hkm1_mem : G.play σ τ u₀ (k + (m + 1)) ∈ G.attr (S[ph k]'hpk) :=
          hmove_eq ▸ hv
        have hlt' : G.attrRank (S[ph k]'hpk) (G.play σ τ u₀ (k + (m + 1))) hkm1_mem <
            G.attrRank (S[ph k]'hpk) (G.play σ τ u₀ (k + m)) hu_mem := by
          rw [← attrRank_congr hv hkm1_mem hmove_eq]; exact hlt
        have heq_ih : G.attrRank (S[ph k]'hpk) (G.play σ τ u₀ (k + m)) hu_mem + m ≤
            G.attrRank (S[ph k]'hpk) (G.play σ τ u₀ k) (hph_in_attr k hpk) := ih
        omega
    have hcontra := hrank_dec (G.attrRank (S[ph k]'hpk) (G.play σ τ u₀ k) (hph_in_attr k hpk) + 1)
    omega
  have hreach_all : ∀ d, d ≤ S.length → ∃ k, d ≤ ph k := by
    intro d hd
    induction d with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ d ih =>
      obtain ⟨k, hk⟩ := ih (by omega)
      by_cases hlt : ph k < d + 1
      · have hpk : ph k < S.length := by omega
        obtain ⟨k', -, hinc⟩ := hreach_step k hpk
        exact ⟨k', by omega⟩
      · exact ⟨k, by omega⟩
  obtain ⟨K, hK⟩ := hreach_all S.length le_rfl
  intro i hi
  obtain ⟨j, -, hj⟩ := hph_visited K i hi (by omega)
  exact ⟨j, hj⟩

/-- **Singleton Generalised Reachability Characterization** (Fijalkow–Horn 2010; `main.tex:195`):
Eve wins a generalised reachability game with singleton target sets `T` from `u₀` if and only if
every attractor `Attr_Eve({t})` contains `u₀` and the attractors `{Attr_Eve({t}) | t ∈ T}` form
a total preorder under set inclusion. -/
theorem evWinsGenReach_singletons_iff (u₀ : Fin G.numVerts) (T : Finset (Fin G.numVerts)) :
    G.EvWinsGenReachFamilyFrom u₀ (T.image fun t => {t}) ↔
      (∀ t ∈ T, u₀ ∈ G.attr {t}) ∧
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, G.attr {t₁} ⊆ G.attr {t₂} ∨ G.attr {t₂} ⊆ G.attr {t₁}) := by
  constructor
  · intro hwin
    refine ⟨fun t ht => ?_, fun t₁ ht₁ t₂ ht₂ => ?_⟩
    · rw [G.mem_attr_iff_evWinsReachFrom]
      obtain ⟨σ, hσ⟩ := hwin
      exact ⟨σ, fun τ => hσ τ {t} (Finset.mem_image_of_mem _ ht)⟩
    · by_contra hinc
      push Not at hinc
      exact G.not_evWins_of_incomparable_singleton_attr
        (Finset.mem_image_of_mem _ ht₁) (Finset.mem_image_of_mem _ ht₂) hinc.1 hinc.2 hwin
  · rintro ⟨hstart, htot⟩
    let sorted : List (Fin G.numVerts) :=
      (List.range (G.numVerts + 1)).flatMap fun c =>
        (List.finRange G.numVerts).filter fun t => decide (t ∈ T ∧ (G.attr {t}).card = c)
    have hmem_sorted : ∀ t, t ∈ sorted ↔ t ∈ T := by
      intro t
      simp only [sorted, List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨_, _, ht, _⟩; exact ht
      · intro ht
        refine ⟨(G.attr {t}).card, ?_, ht, rfl⟩
        have hle : (G.attr {t}).card ≤ G.numVerts := by
          calc (G.attr {t}).card ≤ (Finset.univ : Finset (Fin G.numVerts)).card :=
                Finset.card_le_univ _
            _ = G.numVerts := Fintype.card_fin _
        omega
    have hcard_mono : ∀ i j (hi : i < sorted.length) (hj : j < sorted.length), i ≤ j →
        (G.attr {sorted[i]}).card ≤ (G.attr {sorted[j]}).card := by
      have hpart : ∀ (m : ℕ),
          let L := (List.range m).flatMap fun c =>
            (List.finRange G.numVerts).filter fun t => decide (t ∈ T ∧ (G.attr {t}).card = c)
          (∀ x ∈ L, (G.attr {x}).card < m) ∧
          (∀ i j (hi : i < L.length) (hj : j < L.length), i ≤ j →
            (G.attr {L[i]}).card ≤ (G.attr {L[j]}).card) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          dsimp only
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
          set L₁ := (List.range m).flatMap fun c =>
            (List.finRange G.numVerts).filter fun t => decide (t ∈ T ∧ (G.attr {t}).card = c)
          set L₂ := (List.finRange G.numVerts).filter fun t =>
            decide (t ∈ T ∧ (G.attr {t}).card = m)
          have hL₂ : ∀ x ∈ L₂, (G.attr {x}).card = m := fun x hx =>
            (decide_eq_true_eq.mp (List.mem_filter.mp hx).2).2
          refine ⟨fun x hx => ?_, fun i j hi hj hij => ?_⟩
          · rcases List.mem_append.mp hx with h1 | h2
            · exact Nat.lt_succ_of_lt (ih.1 x h1)
            · rw [hL₂ x h2]; exact Nat.lt_succ_self m
          · by_cases hi1 : i < L₁.length
            · rw [List.getElem_append_left hi1]
              by_cases hj1 : j < L₁.length
              · rw [List.getElem_append_left hj1]; exact ih.2 i j hi1 hj1 hij
              · rw [List.getElem_append_right (by omega)]
                have h1 := ih.1 (L₁[i]'hi1) (List.getElem_mem _)
                have h2 := hL₂ (L₂[j - L₁.length]'(by rw [List.length_append] at hj; omega))
                  (List.getElem_mem _)
                omega
            · rw [List.getElem_append_right (by omega),
                List.getElem_append_right (by omega)]
              have h1 := hL₂ (L₂[i - L₁.length]'(by rw [List.length_append] at hi; omega))
                (List.getElem_mem _)
              have h2 := hL₂ (L₂[j - L₁.length]'(by rw [List.length_append] at hj; omega))
                (List.getElem_mem _)
              omega
      exact (hpart (G.numVerts + 1)).2
    have hsub_step : ∀ i (hi : i + 1 < sorted.length),
        G.attr {sorted[i]'(by omega)} ⊆ G.attr {sorted[i + 1]'hi} := by
      intro i hi
      have h1 : sorted[i]'(by omega) ∈ T := (hmem_sorted _).mp (List.getElem_mem _)
      have h2 : sorted[i + 1]'hi ∈ T := (hmem_sorted _).mp (List.getElem_mem _)
      have hcle := hcard_mono i (i + 1) (by omega) hi (Nat.le_succ i)
      rcases htot _ h1 _ h2 with hsub | hsub
      · exact hsub
      · exact (Finset.eq_of_subset_of_card_le hsub hcle).symm.subset
    let S : List (Finset (Fin G.numVerts)) := sorted.map fun t => {t}
    obtain ⟨σ, hσ⟩ := G.evWinsGenReach_chain S
      (fun h0 => by
        simp only [S, List.length_map] at h0
        simp only [S, List.getElem_map]
        exact hstart _ ((hmem_sorted _).mp (List.getElem_mem _)))
      (fun i hi => by
        simp only [S, List.length_map] at hi
        simp only [S, List.getElem_map, Finset.singleton_subset_iff]
        exact (G.mem_attr_singleton_iff_subset _ _).mpr (hsub_step i hi))
    refine ⟨σ, fun τ F hF => ?_⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨i, hi, hti⟩ := List.mem_iff_getElem.mp ((hmem_sorted t).mpr ht)
    have hv := hσ τ i (by simp [S, hi])
    simpa [S, hti] using hv

/-! ### Theorem 3 (`thm:genReachSingletons`): All-but-One-Singleton Characterization -/

/-- **Theorem 3 Characterization (`thm:genReachSingletons`, `main.tex:374–460`)**:
For singleton targets `t_0, …, t_{r-1}` (with `A_0 ⊆ … ⊆ A_{r-1}` where `A_j = Attr_Eve({t_j})`)
and one additional target set `F₀`, Eve wins from `u₀` if and only if there exists `i ∈ {0, …, r}`
such that `t_{i-1} ∈ Attr_Eve(A_i ∩ F₀)` (with `t_{-1} = u₀` and `A_r = univ`). -/
theorem evWinsGenReach_allButOne_chain_iff (u₀ : Fin G.numVerts)
    (ts : List (Fin G.numVerts)) (F₀ : Finset (Fin G.numVerts))
    (hmono : ∀ i (hi : i + 1 < ts.length),
      G.attr {ts[i]'(by omega)} ⊆ G.attr {ts[i + 1]'hi})
    (hstart : ∀ i (hi : i < ts.length), u₀ ∈ G.attr {ts[i]'hi}) :
    G.EvWinsGenReachFamilyFrom u₀ (insert F₀ (ts.toFinset.image fun t => {t})) ↔
      ∃ i : Fin (ts.length + 1),
        (if hi0 : i.val = 0 then u₀ else ts[i.val - 1]'(by omega)) ∈
          G.attr ((if hir : i.val < ts.length then G.attr {ts[i.val]'hir} else Finset.univ) ∩ F₀)
    := by
  have hmono_le : ∀ a b (ha : a < ts.length) (hb : b < ts.length), a ≤ b →
      G.attr {ts[a]'ha} ⊆ G.attr {ts[b]'hb} := by
    intro a b ha hb hab
    induction hab with
    | refl => exact Finset.Subset.refl _
    | @step m hle ih => exact (ih (by omega)).trans (hmono m hb)
  constructor
  · intro hwin
    by_contra hnone
    push Not at hnone
    classical
    let minUnvisited (vis : Finset (Fin G.numVerts)) : ℕ :=
      ((List.range ts.length).find? fun j =>
        if hj : j < ts.length then decide (ts[j]'hj ∉ vis) else false).getD ts.length
    have hmin_le : ∀ vis, minUnvisited vis ≤ ts.length := by
      intro vis
      unfold minUnvisited
      cases h : (List.range ts.length).find? _ with
      | none => exact le_rfl
      | some j => exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some h))
    have hmin_spec : ∀ vis,
        (∀ j (hj : j < ts.length), j < minUnvisited vis → ts[j]'hj ∈ vis) ∧
        (∀ hm : minUnvisited vis < ts.length, ts[minUnvisited vis]'hm ∉ vis) := by
      intro vis
      have hopt : ∀ opt, (List.range ts.length).find? (fun j =>
          if hj : j < ts.length then decide (ts[j]'hj ∉ vis) else false) = opt →
          (∀ j (hj : j < ts.length), j < opt.getD ts.length → ts[j]'hj ∈ vis) ∧
          (∀ hm : opt.getD ts.length < ts.length, ts[opt.getD ts.length]'hm ∉ vis) := by
        intro opt h
        cases opt with
        | none =>
          simp only [Option.getD_none, lt_irrefl, IsEmpty.forall_iff, and_true]
          intro j hj _
          have hf := List.find?_eq_none.mp h j (List.mem_range.mpr hj)
          simpa [hj] using hf
        | some m =>
          simp only [Option.getD_some]
          have hm_lt : m < ts.length := List.mem_range.mp (List.mem_of_find?_eq_some h)
          have hm_not : ts[m]'hm_lt ∉ vis := by simpa [hm_lt] using List.find?_some h
          refine ⟨fun j hj hjm => ?_, fun _ => hm_not⟩
          by_contra hnot
          obtain ⟨-, l₁, l₂, hl, hbefore⟩ := List.find?_eq_some_iff_append.mp h
          have hget : ∀ k (hk : k < ts.length), (l₁ ++ m :: l₂)[k]'(hl ▸ by simp [hk]) = k :=
            fun k hk => by simp [← hl]
          have hl1_len : l₁.length = m := by
            have := hget l₁.length (by
              have : l₁.length < (l₁ ++ m :: l₂).length := by simp
              rwa [← hl, List.length_range] at this)
            simpa using this.symm
          have hj1 : j < l₁.length := by omega
          have hgetj := hget j hj
          rw [List.getElem_append_left hj1] at hgetj
          have hjm_mem : j ∈ l₁ := hgetj ▸ List.getElem_mem _
          have hfalse := hbefore j hjm_mem
          simp [hj, hnot] at hfalse
      exact hopt _ rfl
    let Aof (p : ℕ) : Finset (Fin G.numVerts) :=
      if hp : p < ts.length then G.attr {ts[p]'hp} else Finset.univ
    let τ : G.AdamStrategy :=
      { move := fun h u =>
          let vis := (h ++ [u]).toFinset
          let p := minUnvisited vis
          if hp : p < ts.length ∧ u ∉ Aof p then
            (G.attrAdamSafetyStrategy {ts[p]'hp.1}).move h u
          else
            (G.attrAdamSafetyStrategy (Aof p ∩ F₀)).move h u
        valid := fun h u ha => by
          dsimp only
          split_ifs with hp
          · exact (G.attrAdamSafetyStrategy _).valid h u ha
          · exact (G.attrAdamSafetyStrategy _).valid h u ha }
    obtain ⟨σ, hσ⟩ := hwin
    let vis (k : ℕ) : Finset (Fin G.numVerts) :=
      ((G.playPrefix σ τ u₀ k).1 ++ [G.play σ τ u₀ k]).toFinset
    let P (k : ℕ) : ℕ := minUnvisited (vis k)
    have hP_bdd : ∀ k, P k ≤ ts.length := fun k => hmin_le (vis k)
    have hP_spec : ∀ k,
        (∀ j (hj : j < ts.length), j < P k → ts[j]'hj ∈ vis k) ∧
        (∀ hm : P k < ts.length, ts[P k]'hm ∉ vis k) := fun k => hmin_spec (vis k)
    have hvis_mem : ∀ k v, v ∈ vis k ↔ ∃ j ≤ k, G.play σ τ u₀ j = v := by
      intro k v
      simp only [vis, List.mem_toFinset, List.mem_append, List.mem_singleton,
        G.mem_playPrefix_fst_iff]
      constructor
      · rintro (⟨j, hj, rfl⟩ | rfl)
        · exact ⟨j, by omega, rfl⟩
        · exact ⟨k, le_rfl, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨j, hlt, rfl⟩
    have hvis_succ : ∀ k, vis (k + 1) = insert (G.play σ τ u₀ (k + 1)) (vis k) := by
      intro k
      ext v
      simp only [hvis_mem, Finset.mem_insert]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨j, by omega, rfl⟩
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨k + 1, le_rfl, rfl⟩
        · exact ⟨j, by omega, rfl⟩
    let Inv (k : ℕ) : Prop :=
      (P k < ts.length ∧ G.play σ τ u₀ k ∉ Aof (P k)) ∨
      ((∀ v ∈ vis k, v ∉ F₀) ∧
        G.play σ τ u₀ k ∉ G.attr (Aof (P k) ∩ F₀) ∧
        ∀ j (hj : j < ts.length), P k < j → ts[j]'hj ∈ vis k → ts[j]'hj ∈ Aof (P k))
    have hInv : ∀ k, Inv k := by
      intro k
      induction k with
      | zero =>
        right
        have hv0 : vis 0 = {u₀} := by
          ext v; simp [hvis_mem, play_zero, eq_comm]
        have hp0_le : P 0 ≤ ts.length := hP_bdd 0
        have hp0_spec := hP_spec 0
        have hu_not_attr : u₀ ∉ G.attr (Aof (P 0) ∩ F₀) := by
          have hcond := hnone ⟨P 0, by omega⟩
          by_cases hpz : P 0 = 0
          · simpa [hpz, Aof] using hcond
          · have hprev_mem : ts[P 0 - 1]'(by omega) ∈ vis 0 :=
              hp0_spec.1 (P 0 - 1) (by omega) (by omega)
            rw [hv0, Finset.mem_singleton] at hprev_mem
            rw [← hprev_mem]
            simpa [hpz, Aof] using hcond
        have hu_notF : u₀ ∉ F₀ := by
          intro hF
          apply hu_not_attr
          apply G.subset_attr
          refine Finset.mem_inter.mpr ⟨?_, hF⟩
          simp only [Aof]
          split_ifs with hlt
          · exact hstart (P 0) hlt
          · exact Finset.mem_univ _
        refine ⟨fun v hv => by rw [hv0, Finset.mem_singleton] at hv; exact hv ▸ hu_notF,
          hu_not_attr, fun j hj _ hjv => ?_⟩
        rw [hv0, Finset.mem_singleton] at hjv
        rw [hjv]
        simp only [Aof]
        split_ifs with hlt
        · exact hstart (P 0) hlt
        · exact Finset.mem_univ _
      | succ k ih =>
        set u := G.play σ τ u₀ k
        set v := G.play σ τ u₀ (k + 1)
        have hPk_le_len : P k ≤ ts.length := hP_bdd k
        have hPk1_le_len : P (k + 1) ≤ ts.length := hP_bdd (k + 1)
        have hP_le : P k ≤ P (k + 1) := by
          by_contra hlt
          have h1 : P (k + 1) < P k := by omega
          have h2 : ts[P (k + 1)]'(by omega) ∈ vis k :=
            (hP_spec k).1 (P (k + 1)) (by omega) h1
          have h3 : ts[P (k + 1)]'(by omega) ∈ vis (k + 1) := by
            rw [hvis_succ]; exact Finset.mem_insert_of_mem h2
          exact (hP_spec (k + 1)).2 (by omega) h3
        -- Helper for locking Case A once `v ∉ Aof (P k)` with `P k < ts.length`.
        have hcaseA_of_v : ∀ (hplt : P k < ts.length), v ∉ Aof (P k) → Inv (k + 1) := by
          intro hplt hvnot
          left
          have hv_ne : v ≠ ts[P k]'hplt := fun hEq =>
            hvnot (by
              simp only [Aof, hplt, ↓reduceDIte, hEq]
              exact G.subset_attr _ (Finset.mem_singleton_self _))
          have hP_eq : P (k + 1) = P k := by
            by_contra hne
            have hlt : P k < P (k + 1) := by omega
            have hmem : ts[P k]'hplt ∈ vis (k + 1) :=
              (hP_spec (k + 1)).1 (P k) hplt hlt
            rw [hvis_succ, Finset.mem_insert] at hmem
            rcases hmem with hEq | hmemk
            · exact hv_ne hEq.symm
            · exact (hP_spec k).2 hplt hmemk
          rw [hP_eq]
          exact ⟨hplt, hvnot⟩
        -- Helper for one Adam safety step outside `Aof (P k)`.
        have hstep_A : ∀ (hplt : P k < ts.length), u ∉ Aof (P k) → v ∉ Aof (P k) := by
          intro hplt hunot
          have hunot' : u ∉ G.attr {ts[P k]'hplt} := by simpa [Aof, hplt] using hunot
          simp only [Aof, hplt, ↓reduceDIte]
          have hstep : v = if G.isEve u then σ.move (G.playPrefix σ τ u₀ k).1 u
              else τ.move (G.playPrefix σ τ u₀ k).1 u := G.play_succ σ τ u₀ k
          rw [hstep]
          cases he : G.isEve u
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have htau : τ.move (G.playPrefix σ τ u₀ k).1 u =
                (G.attrAdamSafetyStrategy {ts[P k]'hplt}).move (G.playPrefix σ τ u₀ k).1 u := by
              change (if hp : P k < ts.length ∧ u ∉ Aof (P k) then
                (G.attrAdamSafetyStrategy {ts[P k]'hp.1}).move (G.playPrefix σ τ u₀ k).1 u
                else (G.attrAdamSafetyStrategy (Aof (P k) ∩ F₀)).move
                  (G.playPrefix σ τ u₀ k).1 u) = _
              split_ifs with hp
              · rfl
              · exact absurd ⟨hplt, hunot⟩ hp
            rw [htau]
            exact G.attrAdamSafetyStrategy_notMem_attr hunot' he
          · simp only [↓reduceIte]
            exact G.notMem_attr_of_isEve_edge hunot' he (σ.valid _ _ he)
        rcases ih with ⟨hplt, hunot⟩ | ⟨hnoF, hunot, hallj⟩
        · exact hcaseA_of_v hplt (hstep_A hplt hunot)
        · by_cases hA : P k < ts.length ∧ u ∉ Aof (P k)
          · exact hcaseA_of_v hA.1 (hstep_A hA.1 hA.2)
          · have hv_notAttr : v ∉ G.attr (Aof (P k) ∩ F₀) := by
              have hstep : v = if G.isEve u then σ.move (G.playPrefix σ τ u₀ k).1 u
                  else τ.move (G.playPrefix σ τ u₀ k).1 u := G.play_succ σ τ u₀ k
              rw [hstep]
              cases he : G.isEve u
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have htau : τ.move (G.playPrefix σ τ u₀ k).1 u =
                    (G.attrAdamSafetyStrategy (Aof (P k) ∩ F₀)).move
                      (G.playPrefix σ τ u₀ k).1 u := by
                  change (if hp : P k < ts.length ∧ u ∉ Aof (P k) then
                    (G.attrAdamSafetyStrategy {ts[P k]'hp.1}).move (G.playPrefix σ τ u₀ k).1 u
                    else (G.attrAdamSafetyStrategy (Aof (P k) ∩ F₀)).move
                      (G.playPrefix σ τ u₀ k).1 u) = _
                  split_ifs
                  · rfl
                rw [htau]
                exact G.attrAdamSafetyStrategy_notMem_attr hunot he
              · simp only [↓reduceIte]
                exact G.notMem_attr_of_isEve_edge hunot he (σ.valid _ _ he)
            by_cases hvF : v ∈ F₀
            · have hv_notA : v ∉ Aof (P k) := fun hvA =>
                hv_notAttr (G.subset_attr _ (Finset.mem_inter.mpr ⟨hvA, hvF⟩))
              have hplt : P k < ts.length := by
                by_contra hge
                exact hv_notA (by simp [Aof, hge])
              exact hcaseA_of_v hplt hv_notA
            · have hnoF1 : ∀ w ∈ vis (k + 1), w ∉ F₀ := by
                intro w hw
                rw [hvis_succ, Finset.mem_insert] at hw
                rcases hw with rfl | hwk
                · exact hvF
                · exact hnoF w hwk
              by_cases hvA : P k < ts.length ∧ v ∉ Aof (P k)
              · exact hcaseA_of_v hvA.1 hvA.2
              · right
                have hv_inA : v ∈ Aof (P k) := by
                  by_cases hplt : P k < ts.length
                  · by_contra hnot; exact hvA ⟨hplt, hnot⟩
                  · simp [Aof, hplt]
                have hA_mono : Aof (P k) ⊆ Aof (P (k + 1)) := by
                  simp only [Aof]
                  split_ifs with h1 h2
                  · exact hmono_le (P k) (P (k + 1)) h1 h2 hP_le
                  · exact Finset.subset_univ _
                  · omega
                  · exact Finset.Subset.refl _
                have hallj1 : ∀ j (hj : j < ts.length), P (k + 1) < j →
                    ts[j]'hj ∈ vis (k + 1) → ts[j]'hj ∈ Aof (P (k + 1)) := by
                  intro j hj hgt hjv
                  rw [hvis_succ, Finset.mem_insert] at hjv
                  rcases hjv with hEq | hjk
                  · rw [hEq]; exact hA_mono hv_inA
                  · exact hA_mono (hallj j hj (by omega) hjk)
                refine ⟨hnoF1, ?_, hallj1⟩
                by_cases hP_eq : P (k + 1) = P k
                · rwa [hP_eq]
                · have hPk_lt : P k < ts.length := by omega
                  have hPk_mem : ts[P k]'hPk_lt ∈ vis (k + 1) :=
                    (hP_spec (k + 1)).1 (P k) hPk_lt (by omega)
                  rw [hvis_succ, Finset.mem_insert] at hPk_mem
                  have hv_eq_tPk : v = ts[P k]'hPk_lt := by
                    rcases hPk_mem with hEq | hmemk
                    · exact hEq.symm
                    · exact absurd hmemk ((hP_spec k).2 hPk_lt)
                  have hj0_lt : P (k + 1) - 1 < ts.length := by omega
                  have hj0_in_APk : ts[P (k + 1) - 1]'hj0_lt ∈ G.attr {ts[P k]'hPk_lt} := by
                    by_cases hj0_eq : P (k + 1) - 1 = P k
                    · simp only [hj0_eq]; exact G.subset_attr _ (Finset.mem_singleton_self _)
                    · have hj0_mem : ts[P (k + 1) - 1]'hj0_lt ∈ vis (k + 1) :=
                        (hP_spec (k + 1)).1 (P (k + 1) - 1) hj0_lt (by omega)
                      rw [hvis_succ, Finset.mem_insert] at hj0_mem
                      rcases hj0_mem with hEq | hj0_k
                      · rw [hEq, ← show v = G.play σ τ u₀ (k + 1) from rfl, hv_eq_tPk]
                        exact G.subset_attr _ (Finset.mem_singleton_self _)
                      · have := hallj (P (k + 1) - 1) hj0_lt (by omega) hj0_k
                        simpa [Aof, hPk_lt] using this
                  intro hv_in
                  have hsub1 : G.attr {ts[P k]'hPk_lt} ⊆ G.attr (Aof (P (k + 1)) ∩ F₀) := by
                    rw [← G.attr_idem (Aof (P (k + 1)) ∩ F₀)]
                    exact G.attr_mono (Finset.singleton_subset_iff.mpr (hv_eq_tPk ▸ hv_in))
                  have hj0_in := hsub1 hj0_in_APk
                  have hcond := hnone ⟨P (k + 1), Nat.lt_succ_of_le hPk1_le_len⟩
                  have hne0 : P (k + 1) ≠ 0 := by omega
                  simp only [hne0, ↓reduceDIte] at hcond
                  exact hcond hj0_in
    obtain ⟨jF, hjF⟩ := hσ τ F₀ (Finset.mem_insert_self _ _)
    have hallT : ∀ i (hi : i < ts.length), ∃ j, G.play σ τ u₀ j = ts[i]'hi := by
      intro i hi
      have hmem : ({ts[i]'hi} : Finset (Fin G.numVerts)) ∈
          insert F₀ (ts.toFinset.image fun t => {t}) :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨ts[i]'hi, List.mem_toFinset.mpr (List.getElem_mem _), rfl⟩)
      obtain ⟨j, hj⟩ := hσ τ _ hmem
      exact ⟨j, Finset.mem_singleton.mp hj⟩
    let K :=
      max jF ((Finset.univ : Finset (Fin ts.length)).sup fun i => (hallT i.val i.isLt).choose)
    have hF_vis : G.play σ τ u₀ jF ∈ vis K :=
      (hvis_mem K _).mpr ⟨jF, le_max_left _ _, rfl⟩
    have hPK : P K = ts.length := by
      by_contra hne
      have hlt : P K < ts.length := lt_of_le_of_ne (hP_bdd K) hne
      let i : Fin ts.length := ⟨P K, hlt⟩
      have hj_le : (hallT i.val i.isLt).choose ≤ K :=
        le_trans (Finset.le_sup (f := fun x : Fin ts.length => (hallT x.val x.isLt).choose)
          (Finset.mem_univ i)) (le_max_right _ _)
      have ht_vis : ts[P K]'hlt ∈ vis K :=
        (hvis_mem K _).mpr ⟨(hallT i.val i.isLt).choose, hj_le, (hallT i.val i.isLt).choose_spec⟩
      exact (hmin_spec (vis K)).2 hlt ht_vis
    rcases hInv K with ⟨hlt, _⟩ | ⟨hnoF, _, _⟩
    · omega
    · exact hnoF _ hF_vis hjF
  · rintro ⟨⟨i, hi⟩, hcond⟩
    let S : List (Finset (Fin G.numVerts)) :=
      ((List.range i).map fun j => {ts.getD j u₀}) ++
        [(if hir : i < ts.length then G.attr {ts[i]'hir} else Finset.univ) ∩ F₀] ++
        ((List.range (ts.length - i)).map fun j => {ts.getD (i + j) u₀})
    have hS_len : S.length = ts.length + 1 := by simp [S]; omega
    have hS_get_lt : ∀ (m : ℕ) (hm : m < S.length) (hmi : m < i),
        S[m]'hm = {ts[m]'(by omega)} := by
      intro m hm hmi
      simp only [S, List.append_assoc]
      rw [List.getElem_append_left (by simp [hmi])]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show m < ts.length by omega)]
    have hS_get_eq : ∀ (hiS : i < S.length),
        S[i]'hiS = (if hir : i < ts.length then G.attr {ts[i]'hir} else Finset.univ) ∩ F₀ := by
      intro hiS
      simp only [S, List.append_assoc]
      rw [List.getElem_append_right (by simp)]
      simp
    have hS_get_gt : ∀ (m : ℕ) (hm : m < S.length) (hm1 : i < m),
        S[m]'hm = {ts[m - 1]'(by omega)} := by
      intro m hm hm1
      simp only [S, List.append_assoc]
      rw [List.getElem_append_right (by simp; omega)]
      cases hmi : m - i with
      | zero => omega
      | succ d =>
        have hlen1 :
            ((List.range i).map fun j => ({ts.getD j u₀} : Finset (Fin G.numVerts))).length = i :=
          by simp
        have hidx :
            m - ((List.range i).map fun j => ({ts.getD j u₀} : Finset (Fin G.numVerts))).length =
              d + 1 := by
          rw [hlen1]; exact hmi
        have heq : i + d = m - 1 := by omega
        simp only [hidx, List.cons_append, List.nil_append, List.getElem_cons_succ,
          List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        simp [heq]
    obtain ⟨σ, hσ⟩ := G.evWinsGenReach_chain S
      (fun h0 => by
        by_cases hi0 : i = 0
        · subst hi0
          rw [hS_get_eq h0]
          simpa using hcond
        · rw [hS_get_lt 0 h0 (by omega)]
          exact hstart 0 (by omega))
      (fun m hm => by
        have hm' : m + 1 < ts.length + 1 := hS_len ▸ hm
        by_cases h1 : m + 1 < i
        · rw [hS_get_lt m (by omega) (by omega), hS_get_lt (m + 1) hm h1,
            Finset.singleton_subset_iff]
          exact (G.mem_attr_singleton_iff_subset _ _).mpr (hmono m (by omega))
        · by_cases h2 : m + 1 = i
          · rw [hS_get_lt m (by omega) (by omega)]
            have hS_eq' : S[m + 1]'hm =
                (if hir : i < ts.length then G.attr {ts[i]'hir} else Finset.univ) ∩ F₀ := by
              subst h2; exact hS_get_eq hm
            rw [hS_eq', Finset.singleton_subset_iff]
            have hi0 : i ≠ 0 := by omega
            have hm_eq : i - 1 = m := by omega
            simpa [hi0, hm_eq] using hcond
          · by_cases h3 : m = i
            · subst h3
              rw [hS_get_eq (by omega), hS_get_gt (m + 1) hm (by omega)]
              have hir : m < ts.length := by omega
              simp only [hir, ↓reduceDIte, Nat.add_sub_cancel]
              exact Finset.inter_subset_left
            · rw [hS_get_gt m (by omega) (by omega), hS_get_gt (m + 1) hm (by omega),
                Finset.singleton_subset_iff]
              have hch := hmono (m - 1) (by omega)
              have hch' : G.attr {ts[m - 1]'(by omega)} ⊆ G.attr {ts[m]'(by omega)} := by
                rwa [getElem_congr_idx ts (show m - 1 + 1 < ts.length by omega)
                  (show m < ts.length by omega) (by omega)] at hch
              simpa [Nat.add_sub_cancel] using
                (G.mem_attr_singleton_iff_subset _ _).mpr hch')
    refine ⟨σ, fun τ F hF => ?_⟩
    rcases Finset.mem_insert.mp hF with rfl | hT
    · obtain ⟨j, hj⟩ := hσ τ i (by rw [hS_len]; omega)
      rw [hS_get_eq (by rw [hS_len]; omega)] at hj
      exact ⟨j, (Finset.mem_inter.mp hj).2⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ht)
      by_cases hmi : m < i
      · have hv := hσ τ m (by rw [hS_len]; omega)
        rwa [hS_get_lt m (by rw [hS_len]; omega) hmi] at hv
      · have hv := hσ τ (m + 1) (by rw [hS_len]; omega)
        have hgt := hS_get_gt (m + 1) (by rw [hS_len]; omega) (by omega)
        rw [hgt] at hv
        simpa [Nat.add_sub_cancel] using hv

/-! ### Attractor-Equivalence Deduplication (`main.tex:522–523`) -/

/-- **Attractor Deduplication Lemma (`main.tex:522–523`)**: if two singleton targets `t₁` and `t₂`
have the same Eve-attractor `Attr_Eve({t₁}) = Attr_Eve({t₂})`, then Eve wins the generalised
reachability family with both `{t₁}` and `{t₂}` if and only if she wins with `{t₁}` alone. -/
theorem evWinsGenReachFamily_dedup_iff (u₀ : Fin G.numVerts)
    (F' : Finset (Finset (Fin G.numVerts))) (t₁ t₂ : Fin G.numVerts)
    (heq : G.attr {t₁} = G.attr {t₂}) :
    G.EvWinsGenReachFamilyFrom u₀ (insert {t₂} (insert {t₁} F')) ↔
      G.EvWinsGenReachFamilyFrom u₀ (insert {t₁} F') := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, fun τ F hF => hσ τ F (Finset.mem_insert_of_mem hF)⟩
  · rintro ⟨σ, hσ⟩
    by_cases ht12 : t₁ = t₂
    · subst ht12; exact ⟨σ, fun τ F hF => hσ τ F (by simpa using hF)⟩
    classical
    let stateOf (l : List (Fin G.numVerts)) : ℕ × List (Fin G.numVerts) :=
      l.foldl (dedupStep t₁ t₂) (0, [])
    have hstate_append : ∀ l w, stateOf (l ++ [w]) = dedupStep t₁ t₂ (stateOf l) w := fun l w => by
      simp [stateOf]
    let σ' : G.EveStrategy :=
      { move := fun h u =>
          let st := stateOf (h ++ [u])
          match st.1 with
          | 0 => σ.move h u
          | 1 => (G.attrEveStrategy {t₂}).move h u
          | 2 => (G.attrEveStrategy {t₁}).move h u
          | _ => σ.move st.2.dropLast u
        valid := fun h u he => by
          dsimp only
          split
          · exact σ.valid _ _ he
          · exact (G.attrEveStrategy {t₂}).valid _ _ he
          · exact (G.attrEveStrategy {t₁}).valid _ _ he
          · exact σ.valid _ _ he }
    refine ⟨σ', fun τ => ?_⟩
    let st (k : ℕ) := stateOf ((G.playPrefix σ' τ u₀ k).1 ++ [G.play σ' τ u₀ k])
    have hst_succ : ∀ k, st (k + 1) = dedupStep t₁ t₂ (st k) (G.play σ' τ u₀ (k + 1)) :=
      fun k => by
        simp only [st, playPrefix_succ, hstate_append]; rfl
    have hmode0_eq : ∀ k, (∀ j ≤ k, (st j).1 = 0) →
        G.playPrefix σ' τ u₀ k = G.playPrefix σ τ u₀ k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hprev := ih (fun j hj => hk j (by omega))
        have hst0 : (st k).1 = 0 := hk k (by omega)
        simp only [playPrefix_succ, hprev]
        congr 1
        cases he : G.isEve (G.playPrefix σ τ u₀ k).2
        · simp
        · simp only [↓reduceIte, σ']
          have hst_eq : (stateOf ((G.playPrefix σ τ u₀ k).1 ++
              [(G.playPrefix σ τ u₀ k).2])).1 = 0 := by
            simpa [st, play_eq_playPrefix_snd, hprev] using hst0
          rw [hst_eq]
          rfl
    have hmode0_ends : ∃ k₁, (st k₁).1 = 1 ∧ G.play σ' τ u₀ k₁ = t₁ ∧
        (∀ j < k₁, (st j).1 = 0 ∧ G.play σ' τ u₀ j ≠ t₁) ∧
        (st k₁).2 = (G.playPrefix σ τ u₀ k₁).1 := by
      have hex : ∃ k, (st k).1 ≠ 0 := by
        by_contra hall
        push Not at hall
        obtain ⟨j, hj⟩ := hσ τ {t₁} (Finset.mem_insert_self _ _)
        rw [Finset.mem_singleton] at hj
        have hpref := hmode0_eq j (fun i _ => hall i)
        have hplay : G.play σ' τ u₀ j = t₁ := by rw [play_eq_playPrefix_snd, hpref]; exact hj
        cases j with
        | zero =>
          have hu0 : u₀ = t₁ := hplay
          have h0 : (st 0).1 = 1 := by
            simp [st, stateOf, dedupStep, playPrefix_zero, play_zero, hu0]
          have := hall 0; omega
        | succ j' =>
          have h1 : (st (j' + 1)).1 = 1 := by
            rw [hst_succ, hplay]
            have h0 := hall j'
            simp [dedupStep, h0]
          have := hall (j' + 1); omega
      let k₁ := Nat.find hex
      have hk₁_ne : (st k₁).1 ≠ 0 := Nat.find_spec hex
      have hk₁_lt : ∀ j < k₁, (st j).1 = 0 := fun j hj => by
        have := Nat.find_min hex hj; push Not at this; exact this
      have hacc0 : ∀ j < k₁, (st j).2 = (G.playPrefix σ' τ u₀ j).1 ++ [G.play σ' τ u₀ j] := by
        intro j hj
        induction j with
        | zero =>
          have h0 := hk₁_lt 0 hj
          have hne : u₀ ≠ t₁ := fun h => by
            have : (st 0).1 = 1 := by simp [st, stateOf, dedupStep, playPrefix_zero, play_zero, h]
            omega
          simp [st, stateOf, dedupStep, playPrefix_zero, play_zero, hne]
        | succ j ih =>
          have hprev := ih (by omega)
          have h0 := hk₁_lt (j + 1) hj
          have h0' := hk₁_lt j (by omega)
          have hne : G.play σ' τ u₀ (j + 1) ≠ t₁ := fun h => by
            have : (st (j + 1)).1 = 1 := by rw [hst_succ, h]; simp [dedupStep, h0']
            omega
          rw [hst_succ]
          dsimp only [dedupStep]
          simp only [h0', hne, ↓reduceIte, hprev]
          rfl
      have hne_lt : ∀ j < k₁, G.play σ' τ u₀ j ≠ t₁ := fun j hj hEq => by
        cases j with
        | zero =>
          have hu0 : u₀ = t₁ := hEq
          have : (st 0).1 = 1 := by simp [st, stateOf, dedupStep, playPrefix_zero, play_zero, hu0]
          have := hk₁_lt 0 hj; omega
        | succ j' =>
          have h0' := hk₁_lt j' (by omega)
          have : (st (j' + 1)).1 = 1 := by rw [hst_succ, hEq]; simp [dedupStep, h0']
          have := hk₁_lt (j' + 1) hj; omega
      cases hk : k₁ with
      | zero =>
        have hEq : u₀ = t₁ := by
          by_contra hne
          have : (st 0).1 = 0 := by simp [st, stateOf, dedupStep, playPrefix_zero, play_zero, hne]
          exact hk₁_ne (hk ▸ this)
        refine ⟨0, by simp [st, stateOf, dedupStep, playPrefix_zero, play_zero, hEq], hEq,
          fun j hj => by omega, by simp [st, stateOf, dedupStep, playPrefix_zero, play_zero, hEq]⟩
      | succ k' =>
        have h0' := hk₁_lt k' (by omega)
        have hEq : G.play σ' τ u₀ (k' + 1) = t₁ := by
          by_contra hne
          have : (st (k' + 1)).1 = 0 := by rw [hst_succ]; simp [dedupStep, h0', hne]
          exact hk₁_ne (hk ▸ this)
        have hst1 : (st (k' + 1)).1 = 1 := by rw [hst_succ, hEq]; simp [dedupStep, h0']
        have hst2 : (st (k' + 1)).2 = (G.playPrefix σ τ u₀ (k' + 1)).1 := by
          rw [hst_succ, hEq]
          simp only [dedupStep, h0', ↓reduceIte]
          rw [hacc0 k' (by omega)]
          have hpref' := hmode0_eq k' (fun j hj => hk₁_lt j (by omega))
          simp [playPrefix_succ, play_eq_playPrefix_snd, hpref']
        refine ⟨k' + 1, hst1, hEq, fun j hj => ⟨hk₁_lt j (by omega), hne_lt j (by omega)⟩, hst2⟩
    obtain ⟨k₁, hk₁_m, hk₁_v, hk₁_lt, hk₁_acc⟩ := hmode0_ends
    have ht1_in_A2 : t₁ ∈ G.attr {t₂} := by
      rw [← heq]; exact G.subset_attr {t₁} (Finset.mem_singleton_self t₁)
    have ht2_in_A1 : t₂ ∈ G.attr {t₁} := by
      rw [heq]; exact G.subset_attr {t₂} (Finset.mem_singleton_self t₂)
    have hmode1_ends : ∃ k₂ > k₁, (st k₂).1 = 2 ∧ G.play σ' τ u₀ k₂ = t₂ ∧
        (st k₂).2 = (st k₁).2 := by
      have hstay_rank : ∀ m, (∀ j ≤ m, (st (k₁ + j)).1 = 1) →
          ∃ hm : G.play σ' τ u₀ (k₁ + m) ∈ G.attr {t₂},
            G.attrRank {t₂} _ hm + m ≤ G.attrRank {t₂} t₁ ht1_in_A2 := by
        intro m
        induction m with
        | zero =>
          intro _
          have hm0 : G.play σ' τ u₀ (k₁ + 0) ∈ G.attr {t₂} := hk₁_v.symm ▸ ht1_in_A2
          refine ⟨hm0, ?_⟩
          rw [Nat.add_zero, attrRank_congr hm0 ht1_in_A2 hk₁_v]
        | succ m ih =>
          intro hstay
          obtain ⟨hm, hrm⟩ := ih (fun j hj => hstay j (by omega))
          have h1m := hstay m (by omega)
          have hnot : G.play σ' τ u₀ (k₁ + m) ≠ t₂ := fun hEq => by
            cases m with
            | zero => exact ht12 (hk₁_v.symm.trans hEq)
            | succ m' =>
              have hprev := hstay m' (by omega)
              have hEq' : G.play σ' τ u₀ (k₁ + m' + 1) = t₂ := by
                rwa [show k₁ + m' + 1 = k₁ + (m' + 1) by omega]
              have h2 : (st (k₁ + (m' + 1))).1 = 2 := by
                rw [show k₁ + (m' + 1) = (k₁ + m') + 1 by omega, hst_succ, hEq']
                simp [dedupStep, hprev]
              have := hstay (m' + 1) (by omega); omega
          obtain ⟨hv, hlt⟩ := G.attrEveStrategy_step_rank hm (by simpa using hnot)
            (G.playPrefix σ' τ u₀ (k₁ + m)).1 τ
          have hmove_eq : (if G.isEve (G.play σ' τ u₀ (k₁ + m)) then
              (G.attrEveStrategy {t₂}).move (G.playPrefix σ' τ u₀ (k₁ + m)).1
                (G.play σ' τ u₀ (k₁ + m))
              else τ.move (G.playPrefix σ' τ u₀ (k₁ + m)).1 (G.play σ' τ u₀ (k₁ + m))) =
              G.play σ' τ u₀ (k₁ + (m + 1)) := by
            rw [show k₁ + (m + 1) = (k₁ + m) + 1 by omega, play_succ]
            cases he : G.isEve (G.play σ' τ u₀ (k₁ + m))
            · simp
            · simp only [↓reduceIte, σ',
                show (stateOf ((G.playPrefix σ' τ u₀ (k₁ + m)).1 ++
                  [G.play σ' τ u₀ (k₁ + m)])).1 = 1 from h1m]
          have hmv : G.play σ' τ u₀ (k₁ + (m + 1)) ∈ G.attr {t₂} := hmove_eq ▸ hv
          refine ⟨hmv, ?_⟩
          have hlt' : G.attrRank {t₂} _ hmv < G.attrRank {t₂} _ hm := by
            rw [← attrRank_congr hv hmv hmove_eq]; exact hlt
          omega
      have hex : ∃ m, (st (k₁ + m)).1 ≠ 1 := by
        by_contra hall
        push Not at hall
        obtain ⟨_, hle⟩ := hstay_rank (G.attrRank {t₂} t₁ ht1_in_A2 + 1) (fun j _ => hall j)
        omega
      let m₂ := Nat.find hex
      have hm₂_ne : (st (k₁ + m₂)).1 ≠ 1 := Nat.find_spec hex
      have hm₂_pos : 0 < m₂ := by
        by_contra h0; have hm0 : m₂ = 0 := by omega
        rw [hm0] at hm₂_ne; exact hm₂_ne (by simpa using hk₁_m)
      have hm₂_lt : ∀ j < m₂, (st (k₁ + j)).1 = 1 := fun j hj => by
        have := Nat.find_min hex hj; push Not at this; exact this
      have hacc1 : ∀ j < m₂, (st (k₁ + j)).2 = (st k₁).2 := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ih =>
          have hprev := hm₂_lt j (by omega)
          rw [show k₁ + (j + 1) = (k₁ + j) + 1 by omega, hst_succ]
          simp only [dedupStep, hprev]
          split_ifs <;> exact ih (by omega)
      have hprev := hm₂_lt (m₂ - 1) (by omega)
      have hEq : G.play σ' τ u₀ (k₁ + m₂) = t₂ := by
        by_contra hne
        have hne' : G.play σ' τ u₀ (k₁ + (m₂ - 1) + 1) ≠ t₂ := by
          rwa [show k₁ + (m₂ - 1) + 1 = k₁ + m₂ by omega]
        have : (st (k₁ + m₂)).1 = 1 := by
          rw [show k₁ + m₂ = (k₁ + (m₂ - 1)) + 1 by omega, hst_succ]
          simp [dedupStep, hprev, hne']
        exact hm₂_ne this
      have hEq' : G.play σ' τ u₀ (k₁ + (m₂ - 1) + 1) = t₂ := by
        rwa [show k₁ + (m₂ - 1) + 1 = k₁ + m₂ by omega]
      refine ⟨k₁ + m₂, by omega, ?_, hEq, ?_⟩
      · rw [show k₁ + m₂ = (k₁ + (m₂ - 1)) + 1 by omega, hst_succ, hEq']
        simp [dedupStep, hprev]
      · rw [show k₁ + m₂ = (k₁ + (m₂ - 1)) + 1 by omega, hst_succ, hEq']
        simp [dedupStep, hprev, hacc1 (m₂ - 1) (by omega)]
    obtain ⟨k₂, hk₂_gt, hk₂_m, hk₂_v, hk₂_acc⟩ := hmode1_ends
    have hmode2_ends : ∃ k₃ > k₂, (st k₃).1 = 3 ∧ G.play σ' τ u₀ k₃ = t₁ ∧
        (st k₃).2 = (st k₁).2 ++ [t₁] := by
      have hstay_rank : ∀ m, (∀ j ≤ m, (st (k₂ + j)).1 = 2) →
          ∃ hm : G.play σ' τ u₀ (k₂ + m) ∈ G.attr {t₁},
            G.attrRank {t₁} _ hm + m ≤ G.attrRank {t₁} t₂ ht2_in_A1 := by
        intro m
        induction m with
        | zero =>
          intro _
          have hm0 : G.play σ' τ u₀ (k₂ + 0) ∈ G.attr {t₁} := hk₂_v.symm ▸ ht2_in_A1
          refine ⟨hm0, ?_⟩
          rw [Nat.add_zero, attrRank_congr hm0 ht2_in_A1 hk₂_v]
        | succ m ih =>
          intro hstay
          obtain ⟨hm, hrm⟩ := ih (fun j hj => hstay j (by omega))
          have h2m := hstay m (by omega)
          have hnot : G.play σ' τ u₀ (k₂ + m) ≠ t₁ := fun hEq => by
            cases m with
            | zero => exact ht12 (hEq.symm.trans hk₂_v)
            | succ m' =>
              have hprev := hstay m' (by omega)
              have hEq' : G.play σ' τ u₀ (k₂ + m' + 1) = t₁ := by
                rwa [show k₂ + m' + 1 = k₂ + (m' + 1) by omega]
              have h3 : (st (k₂ + (m' + 1))).1 = 3 := by
                rw [show k₂ + (m' + 1) = (k₂ + m') + 1 by omega, hst_succ, hEq']
                simp [dedupStep, hprev]
              have := hstay (m' + 1) (by omega); omega
          obtain ⟨hv, hlt⟩ := G.attrEveStrategy_step_rank hm (by simpa using hnot)
            (G.playPrefix σ' τ u₀ (k₂ + m)).1 τ
          have hmove_eq : (if G.isEve (G.play σ' τ u₀ (k₂ + m)) then
              (G.attrEveStrategy {t₁}).move (G.playPrefix σ' τ u₀ (k₂ + m)).1
                (G.play σ' τ u₀ (k₂ + m))
              else τ.move (G.playPrefix σ' τ u₀ (k₂ + m)).1 (G.play σ' τ u₀ (k₂ + m))) =
              G.play σ' τ u₀ (k₂ + (m + 1)) := by
            rw [show k₂ + (m + 1) = (k₂ + m) + 1 by omega, play_succ]
            cases he : G.isEve (G.play σ' τ u₀ (k₂ + m))
            · simp
            · simp only [↓reduceIte, σ',
                show (stateOf ((G.playPrefix σ' τ u₀ (k₂ + m)).1 ++
                  [G.play σ' τ u₀ (k₂ + m)])).1 = 2 from h2m]
          have hmv : G.play σ' τ u₀ (k₂ + (m + 1)) ∈ G.attr {t₁} := hmove_eq ▸ hv
          refine ⟨hmv, ?_⟩
          have hlt' : G.attrRank {t₁} _ hmv < G.attrRank {t₁} _ hm := by
            rw [← attrRank_congr hv hmv hmove_eq]; exact hlt
          omega
      have hex : ∃ m, (st (k₂ + m)).1 ≠ 2 := by
        by_contra hall
        push Not at hall
        obtain ⟨_, hle⟩ := hstay_rank (G.attrRank {t₁} t₂ ht2_in_A1 + 1) (fun j _ => hall j)
        omega
      let m₃ := Nat.find hex
      have hm₃_ne : (st (k₂ + m₃)).1 ≠ 2 := Nat.find_spec hex
      have hm₃_pos : 0 < m₃ := by
        by_contra h0; have hm0 : m₃ = 0 := by omega
        rw [hm0] at hm₃_ne; exact hm₃_ne (by simpa using hk₂_m)
      have hm₃_lt : ∀ j < m₃, (st (k₂ + j)).1 = 2 := fun j hj => by
        have := Nat.find_min hex hj; push Not at this; exact this
      have hacc2 : ∀ j < m₃, (st (k₂ + j)).2 = (st k₁).2 := by
        intro j hj
        induction j with
        | zero => exact hk₂_acc
        | succ j ih =>
          have hprev := hm₃_lt j (by omega)
          have hne : G.play σ' τ u₀ (k₂ + j + 1) ≠ t₁ := fun hEq => by
            have h3 : (st (k₂ + (j + 1))).1 = 3 := by
              rw [show k₂ + (j + 1) = (k₂ + j) + 1 by omega, hst_succ, hEq]
              simp [dedupStep, hprev]
            have := hm₃_lt (j + 1) hj; omega
          rw [show k₂ + (j + 1) = (k₂ + j) + 1 by omega, hst_succ]
          simp only [dedupStep, hprev, hne, ↓reduceIte]
          exact ih (by omega)
      have hprev := hm₃_lt (m₃ - 1) (by omega)
      have hEq : G.play σ' τ u₀ (k₂ + m₃) = t₁ := by
        by_contra hne
        have hne' : G.play σ' τ u₀ (k₂ + (m₃ - 1) + 1) ≠ t₁ := by
          rwa [show k₂ + (m₃ - 1) + 1 = k₂ + m₃ by omega]
        have : (st (k₂ + m₃)).1 = 2 := by
          rw [show k₂ + m₃ = (k₂ + (m₃ - 1)) + 1 by omega, hst_succ]
          simp [dedupStep, hprev, hne']
        exact hm₃_ne this
      have hEq' : G.play σ' τ u₀ (k₂ + (m₃ - 1) + 1) = t₁ := by
        rwa [show k₂ + (m₃ - 1) + 1 = k₂ + m₃ by omega]
      refine ⟨k₂ + m₃, by omega, ?_, hEq, ?_⟩
      · rw [show k₂ + m₃ = (k₂ + (m₃ - 1)) + 1 by omega, hst_succ, hEq']
        simp [dedupStep, hprev]
      · rw [show k₂ + m₃ = (k₂ + (m₃ - 1)) + 1 by omega, hst_succ, hEq']
        simp [dedupStep, hprev, hacc2 (m₃ - 1) (by omega)]
    obtain ⟨k₃, hk₃_gt, hk₃_m, hk₃_v, hk₃_acc⟩ := hmode2_ends
    let d := k₃ - k₁
    let τ_sim : G.AdamStrategy :=
      { move := fun h u =>
          if h.length < k₁ then τ.move h u
          else
            let t := h.length + d
            if u = G.play σ' τ u₀ t then G.play σ' τ u₀ (t + 1)
            else G.defaultAdamStrategy.move h u
        valid := fun h u ha => by
          dsimp only
          split_ifs with hlt heq
          · exact τ.valid h u ha
          · subst heq; exact G.play_adj σ' τ u₀ _
          · exact G.defaultAdamStrategy.valid h u ha }
    have hsim_lt : ∀ j ≤ k₁, G.playPrefix σ τ_sim u₀ j = G.playPrefix σ τ u₀ j := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        have hprev := ih (by omega)
        simp only [playPrefix_succ, hprev]
        congr 1
        cases he : G.isEve (G.playPrefix σ τ u₀ j).2
        · simp only [Bool.false_eq_true, ↓reduceIte, τ_sim, G.playPrefix_fst_length,
            show j < k₁ by omega, ↓reduceIte]
        · simp
    have hst3 : ∀ m, (st (k₃ + m)).1 = 3 ∧
        (st (k₃ + m)).2 = (G.playPrefix σ τ_sim u₀ (k₁ + m)).1 ++ [G.play σ τ_sim u₀ (k₁ + m)] ∧
        G.play σ' τ u₀ (k₃ + m) = G.play σ τ_sim u₀ (k₁ + m) := by
      intro m
      induction m with
      | zero =>
        have hpref1 : G.playPrefix σ τ_sim u₀ k₁ = G.playPrefix σ τ u₀ k₁ := hsim_lt k₁ le_rfl
        have hplay1 : G.play σ τ_sim u₀ k₁ = t₁ := by
          cases hk : k₁ with
          | zero =>
            rw [hk] at hk₁_v
            simpa [play_zero] using hk₁_v
          | succ k' =>
            have hprev := hmode0_eq k' (fun j hj => (hk₁_lt j (by omega)).1)
            have hstep : G.playPrefix σ' τ u₀ (k' + 1) = G.playPrefix σ τ u₀ (k' + 1) := by
              simp only [playPrefix_succ, hprev]
              congr 1
              cases he : G.isEve (G.playPrefix σ τ u₀ k').2
              · simp
              · simp only [↓reduceIte, σ',
                  show (stateOf ((G.playPrefix σ τ u₀ k').1 ++
                    [(G.playPrefix σ τ u₀ k').2])).1 = 0 by
                    simpa [st, play_eq_playPrefix_snd, hprev] using (hk₁_lt k' (by omega)).1]
            have hplay' : G.play σ τ u₀ k₁ = t₁ := by
              rw [hk, play_eq_playPrefix_snd, ← hstep]; exact hk ▸ hk₁_v
            rw [← hk, play_eq_playPrefix_snd, hpref1]; exact hplay'
        refine ⟨hk₃_m, ?_, hk₃_v.trans hplay1.symm⟩
        rw [Nat.add_zero, Nat.add_zero, hk₃_acc, hk₁_acc, ← hpref1, hplay1]
      | succ m ih =>
        obtain ⟨hm3, hacc, hplay_eq⟩ := ih
        have hnext_play : G.play σ' τ u₀ (k₃ + (m + 1)) = G.play σ τ_sim u₀ (k₁ + (m + 1)) := by
          rw [show k₃ + (m + 1) = (k₃ + m) + 1 by omega,
            show k₁ + (m + 1) = (k₁ + m) + 1 by omega, play_succ, play_succ, hplay_eq]
          cases he : G.isEve (G.play σ τ_sim u₀ (k₁ + m))
          · simp only [Bool.false_eq_true, ↓reduceIte, τ_sim, G.playPrefix_fst_length,
              show ¬ k₁ + m < k₁ by omega, ↓reduceIte,
              show k₁ + m + d = k₃ + m by omega, hplay_eq, ↓reduceIte]
            rw [play_succ, hplay_eq, he]
            rfl
          · simp only [↓reduceIte]
            rw [← hplay_eq]
            change (match (st (k₃ + m)).1 with
              | 0 => σ.move (G.playPrefix σ' τ u₀ (k₃ + m)).1 (G.play σ' τ u₀ (k₃ + m))
              | 1 => (G.attrEveStrategy {t₂}).move (G.playPrefix σ' τ u₀ (k₃ + m)).1
                  (G.play σ' τ u₀ (k₃ + m))
              | 2 => (G.attrEveStrategy {t₁}).move (G.playPrefix σ' τ u₀ (k₃ + m)).1
                  (G.play σ' τ u₀ (k₃ + m))
              | _ => σ.move (st (k₃ + m)).2.dropLast (G.play σ' τ u₀ (k₃ + m))) = _
            rw [hm3, hacc, dropLast_append_singleton, hplay_eq]
            rfl
        have hnext_play' : G.play σ' τ u₀ (k₃ + m + 1) = G.play σ τ_sim u₀ (k₁ + (m + 1)) := by
          rwa [show k₃ + m + 1 = k₃ + (m + 1) by omega]
        refine ⟨?_, ?_, hnext_play⟩
        · rw [show k₃ + (m + 1) = (k₃ + m) + 1 by omega, hst_succ]
          simp [dedupStep, hm3]
        · rw [show k₃ + (m + 1) = (k₃ + m) + 1 by omega, hst_succ, hnext_play']
          simp only [dedupStep, hm3, hacc]
          rfl
    intro F hF
    rcases Finset.mem_insert.mp hF with rfl | hF1
    · exact ⟨k₂, Finset.mem_singleton.mpr hk₂_v⟩
    · obtain ⟨j, hj⟩ := hσ τ_sim F hF1
      by_cases hjk : j < k₁
      · have hpref1 : G.playPrefix σ' τ u₀ j = G.playPrefix σ τ_sim u₀ j :=
          (hmode0_eq j (fun i hi => (hk₁_lt i (by omega)).1)).trans (hsim_lt j (by omega)).symm
        exact ⟨j, by rw [play_eq_playPrefix_snd, hpref1]; exact hj⟩
      · have hplay_eq := (hst3 (j - k₁)).2.2
        rw [Nat.add_sub_cancel' (by omega)] at hplay_eq
        exact ⟨k₃ + (j - k₁), hplay_eq.symm ▸ hj⟩

end GenReachGame

end Papers.arxiv_2509_14091
