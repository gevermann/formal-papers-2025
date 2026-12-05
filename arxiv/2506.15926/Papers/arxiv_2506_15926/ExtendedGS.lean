module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Basu, "Competing Bandits in Matching
   Markets via Super Stability", arXiv:2506.15926 (v2), https://arxiv.org/abs/2506.15926.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15926.Defs

import Mathlib.Tactic

/-!
# Extended Gale–Shapley Algorithm (`arxiv-2506.15926`, Apps. A–B)

Formalizes Algorithm 2 (`\label{alg:extended-GS}`, `appendix_algo.tex:10–40`) and Lemma 11.1
(`\label{lemm:oracle_correctness}`, `appendix_upper.tex:114–125`) from Soumya Basu,
*"Competing Bandits in Matching Markets via Super Stability"* (`arXiv:2506.15926v2`) under
standard Lean axioms:
- `transClosureB`, `userStrictPrefB`, `armStrictPrefB`, `isSuperStableMatchingB`: Boolean
  transitive closure and super-stability verifier.
- `Alg2State`, `alg2Init`, `alg2Proposes`, `alg2SourcesA`, `alg2Step`, `alg2HasEmptyUser`,
  `alg2Loop`, `alg2Terminal?`: faithful simultaneous Extended Gale–Shapley transition system
  with persistent historical proposers `H_j`.
- `extendedGSBool`, `extendedGS`, `extendedGSStepsBool`, `extendedGSSteps`: computable and
  abstract solver and phase-length step count.
- `extendedGS_sound`, `extendedGS_complete`, `one_le_extendedGSSteps`, `extendedGSSteps_le`,
  `extendedGSSteps_le_sq_add_one`, `lemm_oracle_correctness`: soundness, completeness (`N ≤ K`),
  and `N * K + 1` / `N^2 + 1` iteration bounds.
-/

public section

open Relation GameTheory

namespace Papers.arxiv_2506_15926

section TransitiveClosure

private def transClosureStep {m : ℕ} (adj r : Fin m → Fin m → Bool) (x y : Fin m) : Bool :=
  r x y || (List.finRange m).any fun z ↦ r x z && adj z y

/-- Computes the transitive closure of a Boolean adjacency matrix on `Fin m` in `m` steps. -/
def transClosureB {m : ℕ} (adj : Fin m → Fin m → Bool) : Fin m → Fin m → Bool :=
  (transClosureStep adj)^[m] adj

private theorem iterate_transClosureStep_sound {m : ℕ} (adj : Fin m → Fin m → Bool) :
    ∀ (n : ℕ) (x y : Fin m),
      (transClosureStep adj)^[n] adj x y = true → TransGen (fun a b ↦ adj a b = true) x y
  | 0, _, _, h => TransGen.single h
  | n + 1, x, y, h => by
    rw [Function.iterate_succ_apply'] at h
    simp only [transClosureStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨_, _, hxz, hzy⟩
    · exact iterate_transClosureStep_sound adj n x y h
    · exact (iterate_transClosureStep_sound adj n x _ hxz).tail hzy

/-- `transClosureB adj x y = true` iff `y` is reachable from `x` in `≥ 1` `adj`-steps. -/
@[simp] theorem transClosureB_eq_true_iff {m : ℕ} {adj : Fin m → Fin m → Bool} {x y : Fin m} :
    transClosureB adj x y = true ↔ TransGen (fun a b ↦ adj a b = true) x y := by
  refine ⟨iterate_transClosureStep_sound adj m x y, fun htr ↦ ?_⟩
  let S : ℕ → Finset (Fin m) :=
    fun n ↦ Finset.univ.filter fun z ↦ (transClosureStep adj)^[n] adj x z = true
  have hS_step : ∀ n z, z ∈ S (n + 1) ↔ z ∈ S n ∨ ∃ c ∈ S n, adj c z = true := fun n z ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Function.iterate_succ_apply',
      transClosureStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.mem_finRange]
  have hsub : ∀ n, S n ⊆ S (n + 1) := fun n z hz ↦ (hS_step n z).mpr (Or.inl hz)
  have h0m : ∀ n, S 0 ⊆ S n := Nat.rec Finset.Subset.rfl fun _ ih ↦ ih.trans (hsub _)
  obtain ⟨a, hxa, -⟩ := TransGen.head'_iff.mp htr
  have hstab : ∃ k < m, S (k + 1) = S k := by
    by_contra hno; push Not at hno
    have hcard : ∀ k ≤ m, 1 + k ≤ (S k).card := Nat.rec
      (fun _ ↦ Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa⟩⟩)
      fun k ih hk ↦ by
        rw [Nat.succ_eq_add_one] at *
        have := Finset.card_lt_card ((hsub k).ssubset_of_ne (hno k (by omega)).symm)
        have := ih (by omega); omega
    have := hcard m le_rfl; exact absurd (Finset.card_le_univ (S m)) (by simp; omega)
  obtain ⟨k, _, hk_eq⟩ := hstab
  have hfix : ∀ d, S (k + d) = S k := Nat.rec rfl fun d ih ↦ by
    ext z; rw [Nat.add_succ, Nat.succ_eq_add_one, hS_step, ih, ← hS_step, hk_eq]
  have hSm : S m = S k := by simpa [show k + (m - k) = m by omega] using hfix (m - k)
  suffices y ∈ S m by simpa [S, transClosureB] using this
  induction htr with
  | single hadj => exact h0m m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
  | tail _ hadj ih => rw [hSm, ← hk_eq, hS_step]; exact Or.inr ⟨_, hSm ▸ ih, hadj⟩

/-- Computable user strict-preference matrix `userStrictPrefB PuB i j j'` (`j >_{Pu, i} j'`). -/
def userStrictPrefB {N K : ℕ} (PuB : Fin N → Fin K → Fin K → Bool) (i : Fin N) :
    Fin K → Fin K → Bool := transClosureB (PuB i)

/-- Computable arm strict-preference matrix `armStrictPrefB PaB j i i'` (`i >_{Pa, j} i'`). -/
def armStrictPrefB {N K : ℕ} (PaB : Fin K → Fin N → Fin N → Bool) (j : Fin K) :
    Fin N → Fin N → Bool := transClosureB (PaB j)

@[simp] theorem userStrictPrefB_eq_true_iff {N K : ℕ} {Pu : Fin N → Digraph (Fin K)}
    [∀ i, DecidableRel (Pu i).Adj] {i : Fin N} {j j' : Fin K} :
    userStrictPrefB (fun u a b ↦ decide ((Pu u).Adj a b)) i j j' = true ↔
      userStrictPref Pu i j j' := by
  rw [userStrictPrefB, transClosureB_eq_true_iff, userStrictPref_def]; simp

@[simp] theorem armStrictPrefB_eq_true_iff {N K : ℕ} {Pa : Fin K → Digraph (Fin N)}
    [∀ j, DecidableRel (Pa j).Adj] {j : Fin K} {i i' : Fin N} :
    armStrictPrefB (fun a u v ↦ decide ((Pa a).Adj u v)) j i i' = true ↔
      armStrictPref Pa j i i' := by
  rw [armStrictPrefB, transClosureB_eq_true_iff, armStrictPref_def]; simp

/-- Boolean verifier checking whether `M : Fin N ≃. Fin K` is super-stable under strict
preference matrices `(uPref, aPref)`. -/
def isSuperStableMatchingB {N K : ℕ} (uPref : Fin N → Fin K → Fin K → Bool)
    (aPref : Fin K → Fin N → Fin N → Bool) (M : Fin N ≃. Fin K) : Bool :=
  (List.finRange N).all fun i ↦ (List.finRange K).all fun j ↦
    let uW := match M i with | none => true | some j₀ => j₀ != j && !uPref i j₀ j
    let aW := match M.symm j with | none => true | some i₀ => i₀ != i && !aPref j i₀ i
    !(uW && aW)

theorem isSuperStableMatchingB_eq_true_iff {N K : ℕ}
    {Pu : Fin N → Digraph (Fin K)} {Pa : Fin K → Digraph (Fin N)}
    {uPref : Fin N → Fin K → Fin K → Bool} {aPref : Fin K → Fin N → Fin N → Bool}
    (hu : ∀ i j j', uPref i j j' = true ↔ userStrictPref Pu i j j')
    (ha : ∀ j i i', aPref j i i' = true ↔ armStrictPref Pa j i i') {M : Fin N ≃. Fin K} :
    isSuperStableMatchingB uPref aPref M = true ↔ IsSuperStableMatching Pu Pa M := by
  have huf : ∀ i j, (match M i with | none => true | some j₀ => j₀ != j && !uPref i j₀ j) =
      true ↔ userWeaklyPrefers Pu M i j := fun i j ↦ by
    rw [userWeaklyPrefers_iff]; cases hm : M i <;> simp_all [← Bool.not_eq_true]
  have haf : ∀ j i, (match M.symm j with | none => true | some i₀ => i₀ != i && !aPref j i₀ i) =
      true ↔ armWeaklyPrefers Pa M j i := fun j i ↦ by
    rw [armWeaklyPrefers_iff]; cases hm : M.symm j <;> simp_all [← Bool.not_eq_true]
  rw [isSuperStableMatching_iff]
  simp only [isSuperStableMatchingB, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.not_eq_true', Bool.and_eq_false_iff, isWeakBlockingPair_iff, not_and, ← huf, ← haf]
  refine ⟨fun h i j huw haw ↦ (h i j).elim (by simp [huw]) (by simp [haw]), fun h i j ↦ by
    by_contra hb; push Not at hb
    exact h i j (Bool.eq_true_of_not_eq_false hb.1) (Bool.eq_true_of_not_eq_false hb.2)⟩

end TransitiveClosure

section Algorithm2

/-- State of Algorithm 2 (`appendix_algo.tex:10–40`): currently active `(user, arm)` pairs,
cumulative arm proposal histories `H_j`, and currently held proposals `m_i`. -/
@[ext]
structure Alg2State (N K : ℕ) where
  /-- `active i j = true` iff pair `(i, j)` has not been deleted from `P_{u,i}` and `P_{a,j}`. -/
  active : Fin N → Fin K → Bool
  /-- `hist j i = true` iff user `i` belongs to arm `j`'s historical proposer set `H_j`. -/
  hist : Fin K → Fin N → Bool
  /-- `prop i j = true` iff arm `j` currently holds a proposal from user `i` (`j ∈ m_i`). -/
  prop : Fin N → Fin K → Bool

/-- Initial state of Algorithm 2: all pairs active, `H_j = ∅`, and `m_i = ∅`. -/
def alg2Init (N K : ℕ) : Alg2State N K where
  active := fun _ _ ↦ true
  hist := fun _ _ ↦ false
  prop := fun _ _ ↦ false

@[simp] theorem alg2Init_active (N K : ℕ) (i : Fin N) (j : Fin K) :
    (alg2Init N K).active i j = true := by unfold alg2Init; rfl

@[simp] theorem alg2Init_hist (N K : ℕ) (j : Fin K) (i : Fin N) :
    (alg2Init N K).hist j i = false := by unfold alg2Init; rfl

@[simp] theorem alg2Init_prop (N K : ℕ) (i : Fin N) (j : Fin K) :
    (alg2Init N K).prop i j = false := by unfold alg2Init; rfl

/-- Simultaneous user proposal indicator: user `i` proposes to arm `j` iff `j` is a source
(maximal active element) in `i`'s active partial order. -/
def alg2Proposes {N K : ℕ} (uPref : Fin N → Fin K → Fin K → Bool)
    (active : Fin N → Fin K → Bool) (i : Fin N) (j : Fin K) : Bool :=
  active i j && (List.finRange K).all fun j' ↦ !(active i j' && uPref i j' j)

theorem alg2Proposes_def {N K : ℕ} (uPref : Fin N → Fin K → Fin K → Bool)
    (active : Fin N → Fin K → Bool) (i : Fin N) (j : Fin K) :
    alg2Proposes uPref active i j =
      (active i j && (List.finRange K).all fun j' ↦ !(active i j' && uPref i j' j)) := by
  unfold alg2Proposes; rfl

theorem alg2Proposes_eq_true_iff {N K : ℕ} {uPref : Fin N → Fin K → Fin K → Bool}
    {active : Fin N → Fin K → Bool} {i : Fin N} {j : Fin K} :
    alg2Proposes uPref active i j = true ↔
      active i j = true ∧ ∀ j' : Fin K, active i j' = true → uPref i j' j = false := by
  simp only [alg2Proposes, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.not_eq_true', Bool.eq_false_iff]
  refine ⟨fun ⟨ha, h⟩ ↦ ⟨ha, fun j' hj' he ↦ absurd (by simp [hj', he]) (h j')⟩,
    fun ⟨ha, h⟩ ↦ ⟨ha, fun j' hboth ↦ ?_⟩⟩
  rcases Bool.and_eq_true _ _ |>.mp hboth with ⟨hj', he⟩
  exact h j' hj' he

/-- Maximal (source) historical proposers `S(j)` in arm `j`'s frozen order restricted to `hist j`.
-/
def alg2SourcesA {N K : ℕ} (aPref : Fin K → Fin N → Fin N → Bool)
    (hist : Fin K → Fin N → Bool) (j : Fin K) (i : Fin N) : Bool :=
  hist j i && (List.finRange N).all fun i' ↦ !(hist j i' && aPref j i' i)

theorem alg2SourcesA_def {N K : ℕ} (aPref : Fin K → Fin N → Fin N → Bool)
    (hist : Fin K → Fin N → Bool) (j : Fin K) (i : Fin N) :
    alg2SourcesA aPref hist j i =
      (hist j i && (List.finRange N).all fun i' ↦ !(hist j i' && aPref j i' i)) := by
  unfold alg2SourcesA; rfl

theorem alg2SourcesA_eq_true_iff {N K : ℕ} {aPref : Fin K → Fin N → Fin N → Bool}
    {hist : Fin K → Fin N → Bool} {j : Fin K} {i : Fin N} :
    alg2SourcesA aPref hist j i = true ↔
      hist j i = true ∧ ∀ i' : Fin N, hist j i' = true → aPref j i' i = false := by
  simp only [alg2SourcesA, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.not_eq_true', Bool.eq_false_iff]
  refine ⟨fun ⟨hh, h⟩ ↦ ⟨hh, fun i' hi' he ↦ absurd (by simp [hi', he]) (h i')⟩,
    fun ⟨hh, h⟩ ↦ ⟨hh, fun i' hboth ↦ ?_⟩⟩
  rcases Bool.and_eq_true _ _ |>.mp hboth with ⟨hi', he⟩
  exact h i' hi' he

/-- Checks whether some user `i ∈ [N]` has an empty active list. -/
def alg2HasEmptyUser {N K : ℕ} (active : Fin N → Fin K → Bool) : Bool :=
  (List.finRange N).any fun i ↦ (List.finRange K).all fun j ↦ !active i j

theorem alg2HasEmptyUser_def {N K : ℕ} (active : Fin N → Fin K → Bool) :
    alg2HasEmptyUser active =
      ((List.finRange N).any fun i ↦ (List.finRange K).all fun j ↦ !active i j) := by
  unfold alg2HasEmptyUser; rfl

theorem alg2HasEmptyUser_eq_true_iff {N K : ℕ} {active : Fin N → Fin K → Bool} :
    alg2HasEmptyUser active = true ↔ ∃ i : Fin N, ∀ j : Fin K, active i j = false := by
  simp [alg2HasEmptyUser]

/-- Single simultaneous iteration of Algorithm 2 (`appendix_algo.tex:16–34`), returning
`(nextState, deletedAny)`. -/
def alg2Step {N K : ℕ} (uPref : Fin N → Fin K → Fin K → Bool)
    (aPref : Fin K → Fin N → Fin N → Bool) (st : Alg2State N K) : Alg2State N K × Bool :=
  let props := alg2Proposes uPref st.active
  let hist' : Fin K → Fin N → Bool := fun j i ↦ st.hist j i || props i j
  let srcA := alg2SourcesA aPref hist'
  let uniqSrc : Fin K → Bool := fun j ↦ ((List.finRange N).filter (srcA j)).length == 1
  let active' : Fin N → Fin K → Bool := fun i j ↦
    st.active i j &&
      ((List.finRange N).all fun s ↦ !(srcA j s && aPref j s i)) &&
      (uniqSrc j || !srcA j i)
  let prop' : Fin N → Fin K → Bool := fun i j ↦ srcA j i && uniqSrc j
  let deletedAny : Bool := (List.finRange N).any fun i ↦
    (List.finRange K).any fun j ↦ st.active i j && !active' i j
  ({ active := active', hist := hist', prop := prop' }, deletedAny)

theorem alg2Step_fst_hist {N K : ℕ} (uPref : Fin N → Fin K → Fin K → Bool)
    (aPref : Fin K → Fin N → Fin N → Bool) (st : Alg2State N K) (j : Fin K) (i : Fin N) :
    (alg2Step uPref aPref st).1.hist j i =
      (st.hist j i || alg2Proposes uPref st.active i j) := by
  unfold alg2Step; rfl

theorem alg2Step_fst_prop {N K : ℕ} (uPref : Fin N → Fin K → Fin K → Bool)
    (aPref : Fin K → Fin N → Fin N → Bool) (st : Alg2State N K) (i : Fin N) (j : Fin K) :
    let hist' := (alg2Step uPref aPref st).1.hist
    (alg2Step uPref aPref st).1.prop i j =
      (alg2SourcesA aPref hist' j i &&
        (((List.finRange N).filter (alg2SourcesA aPref hist' j)).length == 1)) := by
  unfold alg2Step; rfl

theorem alg2Step_fst_active {N K : ℕ} (uPref : Fin N → Fin K → Fin K → Bool)
    (aPref : Fin K → Fin N → Fin N → Bool) (st : Alg2State N K) (i : Fin N) (j : Fin K) :
    let hist' := (alg2Step uPref aPref st).1.hist
    let srcA := alg2SourcesA aPref hist'
    (alg2Step uPref aPref st).1.active i j =
      (st.active i j &&
        ((List.finRange N).all fun s ↦ !(srcA j s && aPref j s i)) &&
        (((List.finRange N).filter (srcA j)).length == 1 || !srcA j i)) := by
  unfold alg2Step; rfl

theorem alg2Step_snd_eq_true_iff {N K : ℕ} {uPref : Fin N → Fin K → Fin K → Bool}
    {aPref : Fin K → Fin N → Fin N → Bool} {st : Alg2State N K} :
    (alg2Step uPref aPref st).2 = true ↔
      ∃ (i : Fin N) (j : Fin K),
        st.active i j = true ∧ (alg2Step uPref aPref st).1.active i j = false := by
  simp only [alg2Step, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    Bool.not_eq_true']

/-- Repeat-until loop of Algorithm 2 (`appendix_algo.tex:15–35`) running at most `n` iterations,
stopping when `!deletedAny || alg2HasEmptyUser st'.active`, returning `(finalState, stepsUsed)`.
-/
def alg2Loop {N K : ℕ} (uPref : Fin N → Fin K → Fin K → Bool)
    (aPref : Fin K → Fin N → Fin N → Bool) : ℕ → Alg2State N K → Alg2State N K × ℕ
  | 0, st => (st, 0)
  | n + 1, st =>
    let res := alg2Step uPref aPref st
    if !res.2 || alg2HasEmptyUser res.1.active then (res.1, 1)
    else
      let tail := alg2Loop uPref aPref n res.1
      (tail.1, tail.2 + 1)

@[simp] theorem alg2Loop_zero {N K : ℕ} (uPref : Fin N → Fin K → Fin K → Bool)
    (aPref : Fin K → Fin N → Fin N → Bool) (st : Alg2State N K) :
    alg2Loop uPref aPref 0 st = (st, 0) := by unfold alg2Loop; rfl

theorem alg2Loop_succ {N K : ℕ} (uPref : Fin N → Fin K → Fin K → Bool)
    (aPref : Fin K → Fin N → Fin N → Bool) (n : ℕ) (st : Alg2State N K) :
    alg2Loop uPref aPref (n + 1) st =
      let res := alg2Step uPref aPref st
      if !res.2 || alg2HasEmptyUser res.1.active then (res.1, 1)
      else
        let tail := alg2Loop uPref aPref n res.1
        (tail.1, tail.2 + 1) := by
  rw [alg2Loop]

private def mkPEquiv {N K : ℕ} (f : Fin N → Option (Fin K))
    (hinj : ∀ i₁ i₂ j, f i₁ = some j → f i₂ = some j → i₁ = i₂) : Fin N ≃. Fin K where
  toFun := f
  invFun j := (List.finRange N).find? fun i ↦ f i == some j
  inv i j := ⟨fun h ↦ by simpa using List.find?_some h, fun h ↦ by
    cases hres : (List.finRange N).find? fun i' ↦ f i' == some j with
    | none => exact absurd h (by simpa using List.find?_eq_none.mp hres i (List.mem_finRange i))
    | some i' => exact congrArg some (hinj i' i j (by simpa using List.find?_some hres) h)⟩

/-- Terminal test of Algorithm 2 (`appendix_algo.tex:36–39`): checks that every `m_i` is a
singleton, no user has an empty active list, and every arm with `H_j ≠ ∅` holds a proposal,
returning `some M` directly from `st.prop` without verification search. -/
def alg2Terminal? {N K : ℕ} (st : Alg2State N K) : Option (Fin N ≃. Fin K) :=
  let noEmpty := !alg2HasEmptyUser st.active
  let userSing := (List.finRange N).all fun i ↦
    ((List.finRange K).filter fun j ↦ st.prop i j).length == 1
  let armCovered := (List.finRange K).all fun j ↦
    !((List.finRange N).any fun i ↦ st.hist j i) || (List.finRange N).any fun i ↦ st.prop i j
  if noEmpty && userSing && armCovered then
    let f : Fin N → Option (Fin K) := fun i ↦ (List.finRange K).find? fun j ↦ st.prop i j
    if hinj : ∀ i₁ i₂ j, f i₁ = some j → f i₂ = some j → i₁ = i₂ then
      some (mkPEquiv f hinj)
    else none
  else none

private theorem filter_finRange_length_eq_one_iff {m : ℕ} {p : Fin m → Bool} :
    ((List.finRange m).filter p).length = 1 ↔ ∃! x : Fin m, p x = true := by
  have hnodup : ((List.finRange m).filter p).Nodup := (List.nodup_finRange m).filter p
  have hto : ((List.finRange m).filter p).toFinset = Finset.univ.filter fun x ↦ p x = true := by
    ext x; simp
  rw [← List.toFinset_card_of_nodup hnodup, hto, Finset.card_eq_one]; constructor
  · rintro ⟨x, hx⟩; refine ⟨x, ?_, fun y hy ↦ ?_⟩
    · have : x ∈ Finset.univ.filter (fun z ↦ p z = true) := hx ▸ Finset.mem_singleton_self x
      exact (Finset.mem_filter.mp this).2
    · have : y ∈ ({x} : Finset (Fin m)) := hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
      exact Finset.mem_singleton.mp this
  · rintro ⟨x, hx, huniq⟩; refine ⟨x, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    · intro y hy; exact huniq y (Finset.mem_filter.mp hy).2

private theorem find?_finRange_eq_some_iff_of_unique {m : ℕ} {p : Fin m → Bool}
    (huniq : ∃! x : Fin m, p x = true) {x : Fin m} :
    (List.finRange m).find? p = some x ↔ p x = true := by
  obtain ⟨x₀, hx₀, hux₀⟩ := huniq
  cases hres : (List.finRange m).find? p with
  | none =>
    exact absurd hx₀ (by simpa using List.find?_eq_none.mp hres x₀ (List.mem_finRange x₀))
  | some y =>
    have hy : p y = true := List.find?_some hres
    have hy0 : y = x₀ := hux₀ y hy
    constructor
    · intro h; obtain rfl := Option.some.inj h; exact hy
    · intro hx; exact congrArg some (hy0.trans (hux₀ x hx).symm)

theorem alg2Terminal?_eq_some_iff {N K : ℕ} {st : Alg2State N K} {M : Fin N ≃. Fin K} :
    alg2Terminal? st = some M ↔
      (∀ i : Fin N, ∃ j : Fin K, st.active i j = true) ∧
      (∀ i : Fin N, ∃! j : Fin K, st.prop i j = true) ∧
      (∀ j : Fin K, (∃ i : Fin N, st.hist j i = true) → ∃ i : Fin N, st.prop i j = true) ∧
      (∀ i₁ i₂ j, st.prop i₁ j = true → st.prop i₂ j = true → i₁ = i₂) ∧
      (∀ i j, M i = some j ↔ st.prop i j = true) := by
  unfold alg2Terminal?; dsimp only
  have hnoEmpty : ((!alg2HasEmptyUser st.active) = true) ↔
      ∀ i : Fin N, ∃ j : Fin K, st.active i j = true := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, alg2HasEmptyUser_eq_true_iff]
    push Not; simp only [Bool.not_eq_false]
  have hcond_iff :
      ((!alg2HasEmptyUser st.active &&
        (List.finRange N).all
          (fun i ↦ ((List.finRange K).filter fun j ↦ st.prop i j).length == 1) &&
        (List.finRange K).all fun j ↦
          !((List.finRange N).any fun i ↦ st.hist j i) ||
            (List.finRange N).any fun i ↦ st.prop i j) = true) ↔
      ((∀ i : Fin N, ∃ j : Fin K, st.active i j = true) ∧
        (∀ i : Fin N, ∃! j : Fin K, st.prop i j = true) ∧
        (∀ j : Fin K, (∃ i : Fin N, st.hist j i = true) → ∃ i : Fin N, st.prop i j = true)) := by
    simp only [Bool.and_eq_true, hnoEmpty, List.all_eq_true, List.mem_finRange, true_implies,
      beq_iff_eq, filter_finRange_length_eq_one_iff, Bool.or_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, List.any_eq_true, or_iff_not_imp_left, not_not, and_assoc, true_and]
  constructor
  · intro h; split_ifs at h with hc hinj
    obtain ⟨hact, hsing, hcov⟩ := hcond_iff.mp hc
    have hf_iff : ∀ i j, ((List.finRange K).find? fun k ↦ st.prop i k) = some j ↔
        st.prop i j = true := fun i _ ↦ find?_finRange_eq_some_iff_of_unique (hsing i)
    have hM_eq : mkPEquiv (fun i ↦ (List.finRange K).find? fun j ↦ st.prop i j) hinj = M :=
      Option.some.inj h
    have hinj' : ∀ i₁ i₂ j, st.prop i₁ j = true → st.prop i₂ j = true → i₁ = i₂ :=
      fun i₁ i₂ j h₁ h₂ ↦ hinj i₁ i₂ j ((hf_iff i₁ j).mpr h₁) ((hf_iff i₂ j).mpr h₂)
    refine ⟨hact, hsing, hcov, hinj', fun i j ↦ ?_⟩
    rw [← hM_eq]; change ((List.finRange K).find? fun k ↦ st.prop i k) = some j ↔ _
    exact hf_iff i j
  · rintro ⟨hact, hsing, hcov, hinj', hM⟩
    have hc : ((!alg2HasEmptyUser st.active &&
        (List.finRange N).all
          (fun i ↦ ((List.finRange K).filter fun j ↦ st.prop i j).length == 1) &&
        (List.finRange K).all fun j ↦
          !((List.finRange N).any fun i ↦ st.hist j i) ||
            (List.finRange N).any fun i ↦ st.prop i j) = true) := hcond_iff.mpr ⟨hact, hsing, hcov⟩
    have hf_iff : ∀ i j, ((List.finRange K).find? fun k ↦ st.prop i k) = some j ↔
        st.prop i j = true := fun i _ ↦ find?_finRange_eq_some_iff_of_unique (hsing i)
    have hinj : ∀ i₁ i₂ j,
        ((List.finRange K).find? fun k ↦ st.prop i₁ k) = some j →
        ((List.finRange K).find? fun k ↦ st.prop i₂ k) = some j → i₁ = i₂ :=
      fun i₁ i₂ j h₁ h₂ ↦ hinj' i₁ i₂ j ((hf_iff i₁ j).mp h₁) ((hf_iff i₂ j).mp h₂)
    split_ifs
    rw [Option.some.injEq]
    refine PEquiv.ext fun i ↦ Option.ext fun j ↦ ?_
    change ((List.finRange K).find? fun k ↦ st.prop i k) = some j ↔ M i = some j
    rw [hf_iff, hM]

/-- Computable Algorithm 2 solver (`appendix_algo.tex:10–40`) on Boolean adjacency matrices
`(PuB, PaB)`. -/
def extendedGSBool {N K : ℕ} (PuB : Fin N → Fin K → Fin K → Bool)
    (PaB : Fin K → Fin N → Fin N → Bool) : Option (Fin N ≃. Fin K) :=
  let res := alg2Loop (userStrictPrefB PuB) (armStrictPrefB PaB) (N * K + 1) (alg2Init N K)
  alg2Terminal? res.1

theorem extendedGSBool_def {N K : ℕ} (PuB : Fin N → Fin K → Fin K → Bool)
    (PaB : Fin K → Fin N → Fin N → Bool) :
    extendedGSBool PuB PaB =
      alg2Terminal? (alg2Loop (userStrictPrefB PuB) (armStrictPrefB PaB) (N * K + 1)
        (alg2Init N K)).1 := by
  unfold extendedGSBool; rfl

/-- Algorithm 2 Extended Gale–Shapley super-stable matching solver (`appendix_algo.tex:10–40`)
on partial preference digraphs `(Pu, Pa)`. -/
noncomputable def extendedGS {N K : ℕ} (Pu : Fin N → Digraph (Fin K))
    (Pa : Fin K → Digraph (Fin N)) : Option (Fin N ≃. Fin K) := by
  classical
  exact extendedGSBool (fun i j j' ↦ decide ((Pu i).Adj j j'))
    (fun j i i' ↦ decide ((Pa j).Adj i i'))

theorem extendedGS_eq_extendedGSBool {N K : ℕ} (Pu : Fin N → Digraph (Fin K))
    (Pa : Fin K → Digraph (Fin N)) [∀ i, DecidableRel (Pu i).Adj]
    [∀ j, DecidableRel (Pa j).Adj] :
    extendedGS Pu Pa = extendedGSBool (fun i j j' ↦ decide ((Pu i).Adj j j'))
      (fun j i i' ↦ decide ((Pa j).Adj i i')) := by
  classical
  unfold extendedGS; congr 1 <;> (funext _ _ _; exact decide_eq_decide.mpr .rfl)

/-- Number of iterations executed by Algorithm 2 (`alg2Loop`) on Boolean adjacency matrices
`(PuB, PaB)` (capped at `N * K + 1`). -/
def extendedGSStepsBool {N K : ℕ} (PuB : Fin N → Fin K → Fin K → Bool)
    (PaB : Fin K → Fin N → Fin N → Bool) : ℕ :=
  (alg2Loop (userStrictPrefB PuB) (armStrictPrefB PaB) (N * K + 1) (alg2Init N K)).2

theorem extendedGSStepsBool_def {N K : ℕ} (PuB : Fin N → Fin K → Fin K → Bool)
    (PaB : Fin K → Fin N → Fin N → Bool) :
    extendedGSStepsBool PuB PaB =
      (alg2Loop (userStrictPrefB PuB) (armStrictPrefB PaB) (N * K + 1)
        (alg2Init N K)).2 := by
  unfold extendedGSStepsBool; rfl

/-- Number of iterations executed by Algorithm 2 on partial preference digraphs `(Pu, Pa)`. -/
noncomputable def extendedGSSteps {N K : ℕ} (Pu : Fin N → Digraph (Fin K))
    (Pa : Fin K → Digraph (Fin N)) : ℕ := by
  classical
  exact extendedGSStepsBool (fun i j j' ↦ decide ((Pu i).Adj j j'))
    (fun j i i' ↦ decide ((Pa j).Adj i i'))

theorem extendedGSSteps_eq_extendedGSStepsBool {N K : ℕ} (Pu : Fin N → Digraph (Fin K))
    (Pa : Fin K → Digraph (Fin N)) [∀ i, DecidableRel (Pu i).Adj]
    [∀ j, DecidableRel (Pa j).Adj] :
    extendedGSSteps Pu Pa = extendedGSStepsBool (fun i j j' ↦ decide ((Pu i).Adj j j'))
      (fun j i i' ↦ decide ((Pa j).Adj i i')) := by
  classical
  unfold extendedGSSteps; congr 1 <;> (funext _ _ _; exact decide_eq_decide.mpr .rfl)

theorem extendedGSStepsBool_empty_fin2 :
    extendedGSStepsBool (N := 2) (K := 2) (fun _ _ _ ↦ false) (fun _ _ _ ↦ false) = 1 := by
  decide

theorem extendedGSStepsBool_diag_fin2 :
    extendedGSStepsBool (N := 2) (K := 2)
      (fun i j' j ↦ if i = 0 then (j' == 0 && j == 1) else (j' == 1 && j == 0))
      (fun _ _ _ ↦ false) = 1 := by
  decide

theorem extendedGSStepsBool_half_fin2 :
    extendedGSStepsBool (N := 2) (K := 2)
      (fun i j' j ↦ if i = 0 then false else (j' == 1 && j == 0))
      (fun _ _ _ ↦ false) = 2 := by
  decide

theorem extendedGSBool_strict_fin3 :
    let PuB : Fin 3 → Fin 3 → Fin 3 → Bool := fun i j j' ↦ match i with
      | 0 => (j == 0 && j' == 1) || (j == 1 && j' == 2)
      | 1 => (j == 1 && j' == 2) || (j == 2 && j' == 0)
      | 2 => (j == 0 && j' == 2) || (j == 2 && j' == 1)
    let PaB : Fin 3 → Fin 3 → Fin 3 → Bool := fun j i i' ↦ match j with
      | 0 => (i == 2 && i' == 0) || (i == 0 && i' == 1)
      | _ => (i == 0 && i' == 1) || (i == 1 && i' == 2)
    extendedGSStepsBool PuB PaB = 4 ∧
      (extendedGSBool PuB PaB).map (fun M ↦ (M 0, M 1, M 2)) =
        some (some 1, some 2, some 0) := by
  decide

theorem extendedGSBool_empty_superStable_fin2_3 :
    let PuB : Fin 2 → Fin 3 → Fin 3 → Bool := fun i j j' ↦ i == 1 && j == 0 && j' == 1
    let PaB : Fin 3 → Fin 2 → Fin 2 → Bool := fun j i i' ↦
      if j == 2 then i == 1 && i' == 0 else i == 0 && i' == 1
    extendedGSStepsBool PuB PaB = 2 ∧ extendedGSBool PuB PaB = none := by
  decide

end Algorithm2

section LemmaOracleCorrectness

private def activeCard {N K : ℕ} (active : Fin N → Fin K → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin N × Fin K ↦ active p.1 p.2 = true).card

private def Alg2Inv {N K : ℕ} (aPref : Fin K → Fin N → Fin N → Bool) (st : Alg2State N K) : Prop :=
  (∀ i j, st.active i j = false →
    ∃ v : Fin N, st.hist j v = true ∧ v ≠ i ∧ aPref j i v = false) ∧
  (∀ i j, st.active i j = false → st.hist j i = true ∨
    ∃ s : Fin N, st.hist j s = true ∧ aPref j s i = true) ∧
  (∀ i j, st.prop i j = true →
    alg2SourcesA aPref st.hist j i = true ∧
      (∀ i' : Fin N, alg2SourcesA aPref st.hist j i' = true → i' = i)) ∧
  (∀ i j, st.prop i j = true → st.active i j = true) ∧
  (∀ i₀ j i, st.prop i₀ j = true → st.active i j = true → aPref j i₀ i = false)

private theorem alg2Init_inv {N K : ℕ} (aPref : Fin K → Fin N → Fin N → Bool) :
    Alg2Inv aPref (alg2Init N K) := by
  refine ⟨fun i j h ↦ ?_, fun i j h ↦ ?_, fun i j h ↦ ?_, fun i j h ↦ ?_,
    fun i₀ j i h _ ↦ ?_⟩ <;> simp [alg2Init] at h

private theorem acyclic_exists_maximal_ge {m : ℕ} {r : Fin m → Fin m → Bool}
    (hacyc : ∀ x : Fin m, ¬ TransGen (fun a b ↦ r a b = true) x x)
    (htrans : ∀ a b c : Fin m, r a b = true → r b c = true → r a c = true)
    {p : Fin m → Bool} {x : Fin m} (hx : p x = true) :
    ∃ s : Fin m, p s = true ∧ (∀ y : Fin m, p y = true → r y s = false) ∧
      (s = x ∨ r s x = true) := by
  classical
  have htr_tr : ∀ {a b : Fin m}, TransGen (fun u v ↦ r u v = true) a b → r a b = true := by
    intro a b hab; induction hab with
    | single h => exact h
    | tail _ hbc ih => exact htrans _ _ _ ih hbc
  let T : Finset (Fin m) := Finset.univ.filter fun y : Fin m ↦
    p y = true ∧ (y = x ∨ TransGen (fun a b ↦ r a b = true) y x)
  have hxT : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, Or.inl rfl⟩
  have hwell : ∃ z ∈ T, ∀ w ∈ T, r w z = false := by
    by_contra hno; push Not at hno
    have hstep : ∀ z ∈ T, ∃ w ∈ T, r w z = true := fun z hz ↦ by
      obtain ⟨w, hw, hwz⟩ := hno z hz
      exact ⟨w, hw, Bool.eq_true_of_not_eq_false hwz⟩
    let f : ℕ → Fin m := Nat.rec x fun _ y ↦
      if hy : y ∈ T then (hstep y hy).choose else y
    have hfT : ∀ n, f n ∈ T := Nat.rec hxT fun n ih ↦ by
      change (if hy : f n ∈ T then (hstep (f n) hy).choose else f n) ∈ T
      split_ifs
      exact (hstep (f n) ‹_›).choose_spec.1
    have hf_edge : ∀ n, r (f (n + 1)) (f n) = true := fun n ↦ by
      change r (if hy : f n ∈ T then (hstep (f n) hy).choose else f n) (f n) = true
      have hn : f n ∈ T := hfT n
      split_ifs
      exact (hstep (f n) ‹_›).choose_spec.2
    have hf_tr : ∀ a b, a < b → TransGen (fun u v ↦ r u v = true) (f b) (f a) := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
      induction d with
      | zero => exact TransGen.single (r := fun u v ↦ r u v = true) (hf_edge a)
      | succ d ih =>
        have hlt : a < a + d + 1 := by omega
        exact (TransGen.single (r := fun u v ↦ r u v = true) (hf_edge (a + d + 1))).trans (ih hlt)
    obtain ⟨a, b, hne_ab, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hne_ab with hab | hba
    · exact hacyc (f a) (heq ▸ hf_tr a b hab)
    · exact hacyc (f b) (heq.symm ▸ hf_tr b a hba)
  obtain ⟨z, hzT, hz_max⟩ := hwell
  dsimp only [T] at hzT
  obtain ⟨hzp, hzx⟩ := (Finset.mem_filter.mp hzT).2
  refine ⟨z, hzp, fun y hy ↦ ?_, hzx.elim Or.inl fun h ↦ Or.inr (htr_tr h)⟩
  by_contra hyz; have hyz' : r y z = true := Bool.eq_true_of_not_eq_false hyz
  have hyx : y = x ∨ TransGen (fun a b ↦ r a b = true) y x := by
    rcases hzx with rfl | hzx_tr
    · exact Or.inr (TransGen.single hyz')
    · exact Or.inr ((TransGen.single (r := fun a b ↦ r a b = true) hyz').trans hzx_tr)
  have hyT : y ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy, hyx⟩
  rw [hz_max y hyT] at hyz'; cases hyz'

private theorem not_all_not_and_exists {m : ℕ} {p q : Fin m → Bool}
    (h : ((List.finRange m).all fun s ↦ !(p s && q s)) = false) :
    ∃ s : Fin m, p s = true ∧ q s = true := by
  by_contra hno; push Not at hno
  have hall : ((List.finRange m).all fun s ↦ !(p s && q s)) = true := by
    rw [List.all_eq_true]; intro s _
    rw [Bool.not_eq_true', Bool.and_eq_false_iff]
    by_cases hp : p s = true
    · exact Or.inr (Bool.eq_false_iff.mpr (hno s hp))
    · exact Or.inl (Bool.eq_false_iff.mpr hp)
  rw [hall] at h; cases h

private theorem acyclic_unique_maximal_dom {m : ℕ} {r : Fin m → Fin m → Bool}
    (hacyc : ∀ x : Fin m, ¬ TransGen (fun a b ↦ r a b = true) x x)
    (htrans : ∀ a b c : Fin m, r a b = true → r b c = true → r a c = true)
    {p : Fin m → Bool} {s : Fin m}
    (huniq : ∀ x : Fin m, p x = true → (∀ y : Fin m, p y = true → r y x = false) → x = s)
    {x : Fin m} (hx : p x = true) (hne : x ≠ s) :
    r s x = true := by
  obtain ⟨z, hzp, hz_max, hzx⟩ := acyclic_exists_maximal_ge hacyc htrans hx
  obtain rfl : z = s := huniq z hzp hz_max
  exact hzx.resolve_left hne.symm

private theorem pref_acyc_trans {m : ℕ} {G : Digraph (Fin m)} (hG : G.IsAcyclic)
    {r : Fin m → Fin m → Bool} (hr : ∀ a b, r a b = true ↔ TransGen G.Adj a b) :
    (∀ x : Fin m, ¬ TransGen (fun a b ↦ r a b = true) x x) ∧
      (∀ a b c : Fin m, r a b = true → r b c = true → r a c = true) := by
  have htr : ∀ a b, TransGen (fun u v ↦ r u v = true) a b → TransGen G.Adj a b := by
    intro a b hab; induction hab with
    | single h => exact (hr _ _).mp h
    | tail _ hbc ih => exact ih.trans ((hr _ _).mp hbc)
  exact ⟨fun x hx ↦ hG x (htr x x hx),
    fun a b c hab hbc ↦ (hr a c).mpr (((hr a b).mp hab).trans ((hr b c).mp hbc))⟩

private theorem userPref_acyc_trans {N K : ℕ}
    {Pu : Fin N → Digraph (Fin K)} {Pa : Fin K → Digraph (Fin N)}
    (hP : IsPartialRank Pu Pa) {uPref : Fin N → Fin K → Fin K → Bool}
    (hu : ∀ i j j', uPref i j j' = true ↔ userStrictPref Pu i j j') (i : Fin N) :
    (∀ j, ¬ TransGen (fun a b ↦ uPref i a b = true) j j) ∧
      (∀ a b c, uPref i a b = true → uPref i b c = true → uPref i a c = true) :=
  pref_acyc_trans ((isPartialRank_iff.mp hP).1 i)
    fun a b ↦ (hu i a b).trans (by rw [userStrictPref_def])

private theorem armPref_acyc_trans {N K : ℕ}
    {Pu : Fin N → Digraph (Fin K)} {Pa : Fin K → Digraph (Fin N)}
    (hP : IsPartialRank Pu Pa) {aPref : Fin K → Fin N → Fin N → Bool}
    (ha : ∀ j i i', aPref j i i' = true ↔ armStrictPref Pa j i i') (j : Fin K) :
    (∀ i, ¬ TransGen (fun a b ↦ aPref j a b = true) i i) ∧
      (∀ a b c, aPref j a b = true → aPref j b c = true → aPref j a c = true) :=
  pref_acyc_trans ((isPartialRank_iff.mp hP).2 j)
    fun a b ↦ (ha j a b).trans (by rw [armStrictPref_def])

private theorem alg2Step_inv {N K : ℕ}
    {Pu : Fin N → Digraph (Fin K)} {Pa : Fin K → Digraph (Fin N)}
    (hP : IsPartialRank Pu Pa)
    {uPref : Fin N → Fin K → Fin K → Bool} {aPref : Fin K → Fin N → Fin N → Bool}
    (ha : ∀ j i i', aPref j i i' = true ↔ armStrictPref Pa j i i')
    {st : Alg2State N K} (hinv : Alg2Inv aPref st) :
    Alg2Inv aPref (alg2Step uPref aPref st).1 := by
  have ha_acyc := fun j ↦ (armPref_acyc_trans hP ha j).1
  have ha_trans := fun j ↦ (armPref_acyc_trans hP ha j).2
  have ha_irrefl : ∀ j a, aPref j a a = false := fun j a ↦
    Bool.eq_false_iff.mpr fun haa ↦ ha_acyc j a (TransGen.single haa)
  set res := alg2Step uPref aPref st
  set st' := res.1
  have hhist_mono : ∀ j i, st.hist j i = true → st'.hist j i = true := fun j i h ↦ by
    rw [alg2Step_fst_hist]; simp [h]
  have hstep_del_wit : ∀ i j, st.active i j = true → st'.active i j = false →
      (∃ v : Fin N, st'.hist j v = true ∧ v ≠ i ∧ aPref j i v = false) ∧
      (st'.hist j i = true ∨ ∃ s : Fin N, st'.hist j s = true ∧ aPref j s i = true) := by
    intro i j hact_t hact'
    rw [alg2Step_fst_active, Bool.and_eq_false_iff, Bool.and_eq_false_iff] at hact'
    rcases hact' with (hbad | hdom) | hmult
    · simp [hact_t] at hbad
    · obtain ⟨s, hsrc_s, hsi⟩ := not_all_not_and_exists hdom
      have hhs := (alg2SourcesA_eq_true_iff.mp hsrc_s).1
      have hne : s ≠ i := fun heq ↦ by subst heq; rw [ha_irrefl] at hsi; cases hsi
      have hno : aPref j i s = false := Bool.eq_false_iff.mpr fun his ↦
        ha_acyc j s ((TransGen.single (r := fun a b ↦ aPref j a b = true) hsi).trans
          (TransGen.single (r := fun a b ↦ aPref j a b = true) his))
      exact ⟨⟨s, hhs, hne, hno⟩, Or.inr ⟨s, hhs, hsi⟩⟩
    · rw [Bool.or_eq_false_iff, Bool.not_eq_false'] at hmult
      have hne_len : ((List.finRange N).filter (alg2SourcesA aPref st'.hist j)).length ≠ 1 :=
        by simpa using hmult.1
      have hsrc_t : alg2SourcesA aPref st'.hist j i = true := hmult.2
      have hlen_gt : 1 < ((List.finRange N).filter (alg2SourcesA aPref st'.hist j)).length := by
        have hmem : i ∈ (List.finRange N).filter (alg2SourcesA aPref st'.hist j) :=
          List.mem_filter.mpr ⟨List.mem_finRange i, hsrc_t⟩
        have hpos : 0 < ((List.finRange N).filter (alg2SourcesA aPref st'.hist j)).length :=
          List.length_pos_of_mem hmem
        omega
      obtain ⟨v, hv_mem, hvi⟩ :
          ∃ v ∈ (List.finRange N).filter (alg2SourcesA aPref st'.hist j), v ≠ i := by
        by_contra hno; push Not at hno
        have huniq : ∃! x : Fin N, alg2SourcesA aPref st'.hist j x = true :=
          ⟨i, hsrc_t, fun y hy ↦ hno y (List.mem_filter.mpr ⟨List.mem_finRange y, hy⟩)⟩
        exact absurd (filter_finRange_length_eq_one_iff.mpr huniq) (by omega)
      have hv_src := alg2SourcesA_eq_true_iff.mp (List.mem_filter.mp hv_mem).2
      exact ⟨⟨v, hv_src.1, hvi, hv_src.2 i (alg2SourcesA_eq_true_iff.mp hsrc_t).1⟩,
        Or.inl (alg2SourcesA_eq_true_iff.mp hsrc_t).1⟩
  refine ⟨fun i j hact' ↦ ?_, fun i j hact' ↦ ?_, fun i j hprop' ↦ ?_,
      fun i j hprop' ↦ ?_, fun i₀ j i hprop' hact' ↦ ?_⟩
  · by_cases hact : st.active i j = false
    · obtain ⟨v, hhv, hvne, hno⟩ := hinv.1 i j hact
      exact ⟨v, hhist_mono j v hhv, hvne, hno⟩
    · exact (hstep_del_wit i j (Bool.eq_true_of_not_eq_false hact) hact').1
  · by_cases hact : st.active i j = false
    · rcases hinv.2.1 i j hact with hh | ⟨s, hhs, hsi⟩
      · exact Or.inl (hhist_mono j i hh)
      · exact Or.inr ⟨s, hhist_mono j s hhs, hsi⟩
    · exact (hstep_del_wit i j (Bool.eq_true_of_not_eq_false hact) hact').2
  · rw [alg2Step_fst_prop, Bool.and_eq_true, beq_iff_eq,
      filter_finRange_length_eq_one_iff] at hprop'
    obtain ⟨hsrc, huniq⟩ := hprop'
    exact ⟨hsrc, fun i' hi' ↦ huniq.unique hi' hsrc⟩
  · rw [alg2Step_fst_prop, Bool.and_eq_true, beq_iff_eq,
      filter_finRange_length_eq_one_iff] at hprop'
    obtain ⟨hsrc, huniq⟩ := hprop'
    have hact_prev : st.active i j = true := by
      by_contra hact_f
      obtain ⟨v, hhv, hvne, hno⟩ := hinv.1 i j (Bool.eq_false_iff.mpr hact_f)
      have hdom : aPref j i v = true := acyclic_unique_maximal_dom (ha_acyc j) (ha_trans j)
        (fun x hx hx_max ↦ huniq.unique (alg2SourcesA_eq_true_iff.mpr ⟨hx, hx_max⟩) hsrc)
        (hhist_mono j v hhv) hvne
      rw [hdom] at hno; cases hno
    rw [alg2Step_fst_active, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
    refine ⟨⟨hact_prev, fun s _ ↦ ?_⟩, Or.inl (beq_iff_eq.mpr
      (filter_finRange_length_eq_one_iff.mpr huniq))⟩
    rw [Bool.not_eq_true', Bool.and_eq_false_iff]
    by_cases hs : alg2SourcesA aPref st'.hist j s = true
    · obtain rfl : s = i := huniq.unique hs hsrc
      exact Or.inr (by simp [ha_irrefl j s])
    · exact Or.inl (Bool.eq_false_iff.mpr hs)
  · rw [alg2Step_fst_prop, Bool.and_eq_true] at hprop'
    rw [alg2Step_fst_active, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hact'
    have hnd := hact'.1.2 i₀ (List.mem_finRange i₀)
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at hnd
    exact hnd.resolve_left (by simp [hprop'.1])

private theorem alg2Step_active_mono {N K : ℕ} {uPref : Fin N → Fin K → Fin K → Bool}
    {aPref : Fin K → Fin N → Fin N → Bool} {st : Alg2State N K} (i : Fin N) (j : Fin K)
    (h : (alg2Step uPref aPref st).1.active i j = true) : st.active i j = true := by
  rw [alg2Step_fst_active, Bool.and_eq_true, Bool.and_eq_true] at h
  exact h.1.1

private theorem alg2Loop_steps_pos {N K : ℕ} (uPref : Fin N → Fin K → Fin K → Bool)
    (aPref : Fin K → Fin N → Fin N → Bool) (n : ℕ) (st : Alg2State N K) :
    1 ≤ (alg2Loop uPref aPref (n + 1) st).2 := by
  rw [alg2Loop_succ]; dsimp only; split_ifs <;> omega

private theorem alg2Loop_steps_le {N K : ℕ} (uPref : Fin N → Fin K → Fin K → Bool)
    (aPref : Fin K → Fin N → Fin N → Bool) :
    ∀ (n : ℕ) (st : Alg2State N K), (alg2Loop uPref aPref n st).2 ≤ n
  | 0, _ => by rw [alg2Loop_zero]
  | n + 1, st => by
    rw [alg2Loop_succ]; dsimp only; split_ifs
    · omega
    · have := alg2Loop_steps_le uPref aPref n (alg2Step uPref aPref st).1; omega

private theorem activeCard_step_lt {N K : ℕ} {uPref : Fin N → Fin K → Fin K → Bool}
    {aPref : Fin K → Fin N → Fin N → Bool} {st : Alg2State N K}
    (hdel : (alg2Step uPref aPref st).2 = true) :
    activeCard (alg2Step uPref aPref st).1.active < activeCard st.active := by
  obtain ⟨i₀, j₀, h0, h0'⟩ := alg2Step_snd_eq_true_iff.mp hdel
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact alg2Step_active_mono p.1 p.2 hp
  · have hmem : (i₀, j₀) ∈ Finset.univ.filter fun p : Fin N × Fin K ↦ st.active p.1 p.2 = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
    rw [← heq] at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [hmem] at h0'; cases h0'

private theorem alg2Loop_inv_and_done {N K : ℕ}
    {Pu : Fin N → Digraph (Fin K)} {Pa : Fin K → Digraph (Fin N)}
    (hP : IsPartialRank Pu Pa)
    {uPref : Fin N → Fin K → Fin K → Bool} {aPref : Fin K → Fin N → Fin N → Bool}
    (ha : ∀ j i i', aPref j i i' = true ↔ armStrictPref Pa j i i') :
    ∀ (n : ℕ) (st : Alg2State N K), Alg2Inv aPref st → activeCard st.active ≤ n →
      let res := alg2Loop uPref aPref (n + 1) st
      Alg2Inv aPref res.1 ∧
        (alg2HasEmptyUser res.1.active = true ∨
          (∀ i j, alg2Proposes uPref res.1.active i j = true → res.1.hist j i = true)) := by
  intro n; induction n with
  | zero =>
    intro st hinv hcard
    rw [alg2Loop_succ]; dsimp only
    have hcard0 : activeCard st.active = 0 := Nat.le_zero.mp hcard
    have hno : (alg2Step uPref aPref st).2 = false := by
      by_contra hdel
      have := activeCard_step_lt (Bool.eq_true_of_not_eq_false hdel)
      omega
    have hstop : (!(alg2Step uPref aPref st).2 ||
        alg2HasEmptyUser (alg2Step uPref aPref st).1.active) = true := by simp [hno]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hstop h]
    refine ⟨alg2Step_inv hP ha hinv, Or.inr fun i j hprop ↦ ?_⟩
    have hact1 : (alg2Step uPref aPref st).1.active i j = true :=
      (alg2Proposes_eq_true_iff.mp hprop).1
    have hmem : (i, j) ∈ Finset.univ.filter fun p : Fin N × Fin K ↦ st.active p.1 p.2 = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, alg2Step_active_mono i j hact1⟩
    rw [Finset.card_eq_zero.mp hcard0] at hmem; simp at hmem
  | succ n ih =>
    intro st hinv hcard
    rw [alg2Loop_succ]; dsimp only
    by_cases hstop : (!(alg2Step uPref aPref st).2 ||
        alg2HasEmptyUser (alg2Step uPref aPref st).1.active) = true
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hstop h]
      refine ⟨alg2Step_inv hP ha hinv, ?_⟩
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hstop
      rcases hstop with hno | he
      · refine Or.inr fun i j hprop ↦ ?_
        have hno' : ∀ i' j', st.active i' j' = true →
            (alg2Step uPref aPref st).1.active i' j' = true :=
          fun i' j' hij ↦ Bool.eq_true_of_not_eq_false fun hf ↦ by
            have := alg2Step_snd_eq_true_iff.mpr ⟨i', j', hij, hf⟩
            rw [hno] at this; cases this
        have hact_eq : (alg2Step uPref aPref st).1.active = st.active := by
          funext i' j'; cases hs : st.active i' j' with
          | false =>
            cases hs' : (alg2Step uPref aPref st).1.active i' j' with
            | false => rfl
            | true => have := alg2Step_active_mono i' j' hs'; rw [hs] at this; cases this
          | true => exact hno' i' j' hs
        rw [hact_eq] at hprop
        rw [alg2Step_fst_hist]; simp [hprop]
      · exact Or.inl he
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hstop]
      have hdel : (alg2Step uPref aPref st).2 = true := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hstop
        exact Bool.eq_true_of_not_eq_false hstop.1
      have hlt := activeCard_step_lt hdel
      exact ih (alg2Step uPref aPref st).1 (alg2Step_inv hP ha hinv) (by omega)

private theorem alg2Terminal_sound_aux {N K : ℕ}
    {Pu : Fin N → Digraph (Fin K)} {Pa : Fin K → Digraph (Fin N)}
    (hP : IsPartialRank Pu Pa)
    {uPref : Fin N → Fin K → Fin K → Bool} {aPref : Fin K → Fin N → Fin N → Bool}
    (hu : ∀ i j j', uPref i j j' = true ↔ userStrictPref Pu i j j')
    (ha : ∀ j i i', aPref j i i' = true ↔ armStrictPref Pa j i i')
    {st : Alg2State N K} (hinv : Alg2Inv aPref st)
    (hdone : ∀ i j, alg2Proposes uPref st.active i j = true → st.hist j i = true)
    {M : Fin N ≃. Fin K} (hM : alg2Terminal? st = some M) :
    M ∈ superStableMatchings Pu Pa := by
  have hu_acyc := fun i ↦ (userPref_acyc_trans hP hu i).1
  have hu_trans := fun i ↦ (userPref_acyc_trans hP hu i).2
  have ha_acyc := fun j ↦ (armPref_acyc_trans hP ha j).1
  have ha_trans := fun j ↦ (armPref_acyc_trans hP ha j).2
  obtain ⟨_, hsing, hcov, _, hM_iff⟩ := alg2Terminal?_eq_some_iff.mp hM
  have hprop_of_src : ∀ i j', alg2Proposes uPref st.active i j' = true → st.prop i j' = true := by
    intro i j' hprop
    have hj'_act := (alg2Proposes_eq_true_iff.mp hprop).1
    have hj'_hist := hdone i j' hprop
    obtain ⟨i₀, hi₀_prop⟩ := hcov j' ⟨i, hj'_hist⟩
    obtain ⟨_, hi₀_uniq⟩ := hinv.2.2.1 i₀ j' hi₀_prop
    by_cases heq : i = i₀
    · exact heq ▸ hi₀_prop
    · have hdom : aPref j' i₀ i = true := acyclic_unique_maximal_dom (ha_acyc j') (ha_trans j')
        (fun x hx hx_max ↦ hi₀_uniq x (alg2SourcesA_eq_true_iff.mpr ⟨hx, hx_max⟩)) hj'_hist heq
      have hnd := hinv.2.2.2.2 i₀ j' i hi₀_prop hj'_act
      rw [hdom] at hnd; cases hnd
  have hmax_src : ∀ i j₀, st.prop i j₀ = true →
      ∀ j, j ≠ j₀ → st.active i j = true → uPref i j₀ j = true := by
    intro i j₀ hj₀ j hne hj_act
    have huniq_j : ∀ x : Fin K, st.active i x = true →
        (∀ y : Fin K, st.active i y = true → uPref i y x = false) → x = j₀ := by
      intro x hx hx_max
      have hx_prop := hprop_of_src i x (alg2Proposes_eq_true_iff.mpr ⟨hx, hx_max⟩)
      exact (hsing i).unique hx_prop hj₀
    exact acyclic_unique_maximal_dom (hu_acyc i) (hu_trans i) huniq_j hj_act hne
  rw [mem_superStableMatchings_iff, isSuperStableMatching_iff]
  intro i j hblk
  rw [isWeakBlockingPair_iff, userWeaklyPrefers_iff, armWeaklyPrefers_iff] at hblk
  obtain ⟨⟨hMi_ne, hMi_pref⟩, ⟨hMj_ne, hMj_pref⟩⟩ := hblk
  obtain ⟨j₀, hj₀_prop, _⟩ := hsing i
  have hMi₀ : M i = some j₀ := (hM_iff i j₀).mpr hj₀_prop
  by_cases hact_ij : st.active i j = true
  · have hne : j ≠ j₀ := fun heq ↦ hMi_ne (heq ▸ hMi₀)
    exact hMi_pref j₀ hMi₀ ((hu i j₀ j).mp (hmax_src i j₀ hj₀_prop j hne hact_ij))
  · have hact_f : st.active i j = false := Bool.eq_false_iff.mpr hact_ij
    have hdom_or : st.hist j i = true ∨ ∃ s : Fin N, st.hist j s = true ∧ aPref j s i = true :=
      hinv.2.1 i j hact_f
    have hhist_j : ∃ w : Fin N, st.hist j w = true := by
      rcases hdom_or with hh | ⟨s, hhs, _⟩
      · exact ⟨i, hh⟩
      · exact ⟨s, hhs⟩
    obtain ⟨i₀, hi₀_prop⟩ := hcov j hhist_j
    obtain ⟨_, hi₀_uniq⟩ := hinv.2.2.1 i₀ j hi₀_prop
    have hMi₀_arm : M.symm j = some i₀ := M.eq_some_iff.mpr ((hM_iff i₀ j).mpr hi₀_prop)
    have hne_i : i₀ ≠ i := fun heq ↦ hMj_ne (heq ▸ hMi₀_arm)
    have hdom : aPref j i₀ i = true := by
      rcases hdom_or with hh | ⟨s, hhs, hsi⟩
      · exact acyclic_unique_maximal_dom (ha_acyc j) (ha_trans j)
          (fun x hx hx_max ↦ hi₀_uniq x (alg2SourcesA_eq_true_iff.mpr ⟨hx, hx_max⟩)) hh hne_i.symm
      · by_cases hsi₀ : s = i₀
        · exact hsi₀ ▸ hsi
        · have hi₀_s : aPref j i₀ s = true := acyclic_unique_maximal_dom (ha_acyc j) (ha_trans j)
            (fun x hx hx_max ↦ hi₀_uniq x (alg2SourcesA_eq_true_iff.mpr ⟨hx, hx_max⟩)) hhs hsi₀
          exact ha_trans j i₀ s i hi₀_s hsi
    exact hMj_pref i₀ hMi₀_arm ((ha j i₀ i).mp hdom)

/-- **Soundness of `extendedGS` (`lemm:oracle_correctness`, `appendix_upper.tex:114–125`)**:
whenever `(Pu, Pa)` is acyclic and `extendedGS Pu Pa = some M`, `M` is super-stable under
`(Pu, Pa)`. -/
theorem extendedGS_sound {N K : ℕ} {Pu : Fin N → Digraph (Fin K)} {Pa : Fin K → Digraph (Fin N)}
    (hP : IsPartialRank Pu Pa) {M : Fin N ≃. Fin K} (hM : extendedGS Pu Pa = some M) :
    M ∈ superStableMatchings Pu Pa := by
  classical
  rw [extendedGS_eq_extendedGSBool] at hM; unfold extendedGSBool at hM; dsimp only at hM
  have hcard : activeCard (alg2Init N K).active ≤ N * K := by
    rw [activeCard]; calc
      (Finset.univ.filter fun p : Fin N × Fin K ↦ (alg2Init N K).active p.1 p.2 = true).card
        ≤ (Finset.univ : Finset (Fin N × Fin K)).card := Finset.card_filter_le _ _
      _ = N * K := by simp
  obtain ⟨hinv, hdone⟩ := alg2Loop_inv_and_done hP (fun _ _ _ ↦ armStrictPrefB_eq_true_iff)
    (N * K) (alg2Init N K) (alg2Init_inv _) hcard
  rcases hdone with hemp | hpro
  · obtain ⟨hact_ne, _, _, _, _⟩ := alg2Terminal?_eq_some_iff.mp hM
    obtain ⟨i, hi⟩ := alg2HasEmptyUser_eq_true_iff.mp hemp
    obtain ⟨j, hj⟩ := hact_ne i
    rw [hi j] at hj; cases hj
  · exact alg2Terminal_sound_aux hP (fun _ _ _ ↦ userStrictPrefB_eq_true_iff)
      (fun _ _ _ ↦ armStrictPrefB_eq_true_iff) hinv hpro hM

private theorem superStable_total_of_le {N K : ℕ} (hNK : N ≤ K)
    {Pu : Fin N → Digraph (Fin K)} {Pa : Fin K → Digraph (Fin N)}
    (hP : IsPartialRank Pu Pa) {M : Fin N ≃. Fin K} (hM : M ∈ superStableMatchings Pu Pa) :
    ∀ i : Fin N, (M i).isSome := by
  rw [superStableMatchings_eq_iInter_compatibleFullRanks hP] at hM
  obtain ⟨⟨Fu, Fa⟩, hF⟩ := nonempty_compatibleFullRanks hP
  exact fun i ↦ isSome_of_isStableMatching_of_card_le
    (mem_stableMatchings_iff.mp (Set.mem_iInter₂.mp hM (Fu, Fa) hF)) (by simpa using hNK) i

private def SuperInv {N K : ℕ} (uPref : Fin N → Fin K → Fin K → Bool)
    (M : Fin N ≃. Fin K) (st : Alg2State N K) : Prop :=
  (∀ i j, M i = some j → st.active i j = true) ∧
  (∀ j v, st.hist j v = true → ∃ j₀ : Fin K, M v = some j₀ ∧ uPref v j₀ j = false)

private theorem alg2Init_superInv {N K : ℕ} (uPref : Fin N → Fin K → Fin K → Bool)
    (M : Fin N ≃. Fin K) : SuperInv uPref M (alg2Init N K) :=
  ⟨fun _ _ _ ↦ rfl, fun j v h ↦ by simp [alg2Init] at h⟩

private theorem alg2Step_superInv {N K : ℕ}
    {Pu : Fin N → Digraph (Fin K)} {Pa : Fin K → Digraph (Fin N)}
    (hP : IsPartialRank Pu Pa)
    {uPref : Fin N → Fin K → Fin K → Bool} {aPref : Fin K → Fin N → Fin N → Bool}
    (hu : ∀ i j j', uPref i j j' = true ↔ userStrictPref Pu i j j')
    (ha : ∀ j i i', aPref j i i' = true ↔ armStrictPref Pa j i i')
    {M : Fin N ≃. Fin K} (hM : M ∈ superStableMatchings Pu Pa)
    (hM_tot : ∀ i : Fin N, (M i).isSome)
    {st : Alg2State N K} (hsi : SuperInv uPref M st) :
    SuperInv uPref M (alg2Step uPref aPref st).1 := by
  have ha_acyc := fun j ↦ (armPref_acyc_trans hP ha j).1
  have ha_irrefl : ∀ j a, aPref j a a = false := fun j a ↦
    Bool.eq_false_iff.mpr fun haa ↦ ha_acyc j a (TransGen.single haa)
  have hhist' : ∀ j v, (alg2Step uPref aPref st).1.hist j v = true →
      ∃ j₀ : Fin K, M v = some j₀ ∧ uPref v j₀ j = false := by
    intro j v hv
    rw [alg2Step_fst_hist, Bool.or_eq_true] at hv
    rcases hv with hv_old | hv_new
    · exact hsi.2 j v hv_old
    · obtain ⟨j₀, hj₀⟩ := Option.isSome_iff_exists.mp (hM_tot v)
      exact ⟨j₀, hj₀, (alg2Proposes_eq_true_iff.mp hv_new).2 j₀ (hsi.1 v j₀ hj₀)⟩
  have hno_blk : ∀ j w i₀, (alg2Step uPref aPref st).1.hist j w = true →
      M.symm j = some i₀ → w ≠ i₀ → aPref j w i₀ = false := by
    intro j w i₀ hhw hMi₀ hwne
    obtain ⟨j₀, hMw, hno⟩ := hhist' j w hhw
    by_contra hbad; have hbad' : aPref j w i₀ = true := Bool.eq_true_of_not_eq_false hbad
    exact isSuperStableMatching_iff.mp (mem_superStableMatchings_iff.mp hM) w j
      (isWeakBlockingPair_iff.mpr
        ⟨userWeaklyPrefers_iff.mpr ⟨fun heq ↦ hwne (Option.some.inj
            ((M.eq_some_iff.mpr heq).symm.trans hMi₀)),
          fun j' hj' hsp ↦ by
            rw [hMw, Option.some.injEq] at hj'; subst hj'
            rw [(hu w j₀ j).mpr hsp] at hno; cases hno⟩,
        armWeaklyPrefers_iff.mpr ⟨fun heq ↦ hwne (Option.some.inj (hMi₀.symm.trans heq)).symm,
          fun i' hi' hsp ↦ by
            rw [hMi₀, Option.some.injEq] at hi'; subst hi'
            have ha_i₀w : aPref j i₀ w = true := (ha j i₀ w).mpr hsp
            exact ha_acyc j w
              ((TransGen.single (r := fun a b ↦ aPref j a b = true) hbad').trans
                (TransGen.single (r := fun a b ↦ aPref j a b = true) ha_i₀w))⟩⟩)
  refine ⟨fun i j hij ↦ ?_, hhist'⟩
  have hsymm : M.symm j = some i := M.eq_some_iff.mpr hij
  rw [alg2Step_fst_active, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq]
  refine ⟨⟨hsi.1 i j hij, fun s _ ↦ ?_⟩, ?_⟩
  · rw [Bool.not_eq_true', Bool.and_eq_false_iff]
    by_cases hs : alg2SourcesA aPref (alg2Step uPref aPref st).1.hist j s = true
    · by_cases hsi_eq : s = i
      · exact Or.inr (by rw [hsi_eq, ha_irrefl])
      · have hs_hist := (alg2SourcesA_eq_true_iff.mp hs).1
        exact Or.inr (hno_blk j s i hs_hist hsymm hsi_eq)
    · exact Or.inl (Bool.eq_false_iff.mpr hs)
  · by_cases hsrc : alg2SourcesA aPref (alg2Step uPref aPref st).1.hist j i = true
    · refine Or.inl (filter_finRange_length_eq_one_iff.mpr ⟨i, hsrc, fun s hs ↦ ?_⟩)
      by_contra hsne
      have hs_hist := (alg2SourcesA_eq_true_iff.mp hs).1
      obtain ⟨j₀, hMs, hno_u⟩ := hhist' j s hs_hist
      have hno_a : aPref j i s = false :=
        (alg2SourcesA_eq_true_iff.mp hs).2 i (alg2SourcesA_eq_true_iff.mp hsrc).1
      exact isSuperStableMatching_iff.mp (mem_superStableMatchings_iff.mp hM) s j
        (isWeakBlockingPair_iff.mpr
          ⟨userWeaklyPrefers_iff.mpr ⟨fun heq ↦ hsne (Option.some.inj
              ((M.eq_some_iff.mpr heq).symm.trans hsymm)),
            fun j' hj' hsp ↦ by
              rw [hMs, Option.some.injEq] at hj'; subst hj'
              rw [(hu s j₀ j).mpr hsp] at hno_u; cases hno_u⟩,
          armWeaklyPrefers_iff.mpr ⟨fun heq ↦ hsne (Option.some.inj (hsymm.symm.trans heq)).symm,
            fun i' hi' hsp ↦ by
              rw [hsymm, Option.some.injEq] at hi'; subst hi'
              rw [(ha j i s).mpr hsp] at hno_a; cases hno_a⟩⟩)
    · exact Or.inr (by simp [hsrc])

private theorem superInv_hist_matched {N K : ℕ}
    {Pu : Fin N → Digraph (Fin K)} {Pa : Fin K → Digraph (Fin N)}
    {uPref : Fin N → Fin K → Fin K → Bool}
    (hu : ∀ i j j', uPref i j j' = true ↔ userStrictPref Pu i j j')
    {M : Fin N ≃. Fin K} (hM : M ∈ superStableMatchings Pu Pa)
    {st : Alg2State N K} (hsi : SuperInv uPref M st)
    {j : Fin K} {i : Fin N} (hhist : st.hist j i = true) : (M.symm j).isSome := by
  obtain ⟨j₀, hMi, hno⟩ := hsi.2 j i hhist
  by_contra hnone
  have hMj : M.symm j = none := Option.isNone_iff_eq_none.mp (by simpa using hnone)
  exact isSuperStableMatching_iff.mp (mem_superStableMatchings_iff.mp hM) i j
    (isWeakBlockingPair_iff.mpr
      ⟨userWeaklyPrefers_iff.mpr ⟨fun heq ↦ (by
          have := M.eq_some_iff.mpr heq; rw [hMj] at this; cases this),
        fun j' hj' hsp ↦ (by
          rw [hMi, Option.some.injEq] at hj'; subst hj'
          rw [(hu i j₀ j).mpr hsp] at hno; cases hno)⟩,
      armWeaklyPrefers_iff.mpr ⟨by simp [hMj], fun i₀ hi₀ _ ↦ (by
        rw [hMj] at hi₀; cases hi₀)⟩⟩)

private def matchedActiveCard {N K : ℕ} (M : Fin N ≃. Fin K) (active : Fin N → Fin K → Bool) :
    ℕ :=
  (Finset.univ.filter fun p : Fin N × Fin K ↦
    (M.symm p.2).isSome ∧ active p.1 p.2 = true).card

private theorem matchedActiveCard_le_sq {N K : ℕ} (M : Fin N ≃. Fin K)
    (active : Fin N → Fin K → Bool) :
    matchedActiveCard M active ≤ N * N := by
  let S : Finset (Fin K) := Finset.univ.filter fun j : Fin K ↦ (M.symm j).isSome
  let f : Fin N → Finset (Fin K) := fun i ↦ match M i with | none => ∅ | some j => {j}
  have hS_card : S.card ≤ N := by
    have hsub_S : S ⊆ (Finset.univ : Finset (Fin N)).biUnion f := by
      intro j hj
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj).2
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
      dsimp only [f]; rw [M.eq_some_iff.mp hi]; exact Finset.mem_singleton_self j
    calc S.card
        ≤ ((Finset.univ : Finset (Fin N)).biUnion f).card := Finset.card_le_card hsub_S
      _ ≤ ∑ i : Fin N, (f i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin N, (1 : ℕ) :=
          Finset.sum_le_sum fun i _ ↦ by dsimp only [f]; cases M i <;> simp
      _ = N := by simp
  have hsub_prod : (Finset.univ.filter fun p : Fin N × Fin K ↦
      (M.symm p.2).isSome ∧ active p.1 p.2 = true) ⊆ Finset.univ ×ˢ S := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_univ p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, hp.1⟩⟩
  calc matchedActiveCard M active
      ≤ (Finset.univ ×ˢ S).card := Finset.card_le_card hsub_prod
    _ = N * S.card := by simp [Finset.card_product]
    _ ≤ N * N := Nat.mul_le_mul_left N hS_card

private theorem matchedActiveCard_step_lt {N K : ℕ}
    {Pu : Fin N → Digraph (Fin K)} {Pa : Fin K → Digraph (Fin N)}
    {uPref : Fin N → Fin K → Fin K → Bool} {aPref : Fin K → Fin N → Fin N → Bool}
    (hu : ∀ i j j', uPref i j j' = true ↔ userStrictPref Pu i j j')
    {M : Fin N ≃. Fin K} (hM : M ∈ superStableMatchings Pu Pa)
    {st : Alg2State N K} (_hsi : SuperInv uPref M st)
    (hsi' : SuperInv uPref M (alg2Step uPref aPref st).1)
    (hdel : (alg2Step uPref aPref st).2 = true) :
    matchedActiveCard M (alg2Step uPref aPref st).1.active < matchedActiveCard M st.active := by
  obtain ⟨i₀, j₀, h0, h0'⟩ := alg2Step_snd_eq_true_iff.mp hdel
  have hsymm_j₀ : (M.symm j₀).isSome := by
    have h0_copy := h0'
    rw [alg2Step_fst_active, Bool.and_eq_false_iff, Bool.and_eq_false_iff] at h0_copy
    rcases h0_copy with (hbad | hdom) | hmult
    · simp [h0] at hbad
    · obtain ⟨s, hsrc_s, _⟩ := not_all_not_and_exists hdom
      exact superInv_hist_matched hu hM hsi' (alg2SourcesA_eq_true_iff.mp hsrc_s).1
    · rw [Bool.or_eq_false_iff, Bool.not_eq_false'] at hmult
      exact superInv_hist_matched hu hM hsi' (alg2SourcesA_eq_true_iff.mp hmult.2).1
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, alg2Step_active_mono p.1 p.2 hp.2⟩
  · have hmem : (i₀, j₀) ∈ Finset.univ.filter fun p : Fin N × Fin K ↦
        (M.symm p.2).isSome ∧ st.active p.1 p.2 = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsymm_j₀, h0⟩
    rw [← heq] at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [hmem.2] at h0'; cases h0'

private theorem alg2Terminal_isSome_of_superInv {N K : ℕ}
    {Pu : Fin N → Digraph (Fin K)} {Pa : Fin K → Digraph (Fin N)}
    (hP : IsPartialRank Pu Pa)
    {uPref : Fin N → Fin K → Fin K → Bool} {aPref : Fin K → Fin N → Fin N → Bool}
    (hu : ∀ i j j', uPref i j j' = true ↔ userStrictPref Pu i j j')
    (ha : ∀ j i i', aPref j i i' = true ↔ armStrictPref Pa j i i')
    {M : Fin N ≃. Fin K} (hM : M ∈ superStableMatchings Pu Pa)
    (hM_tot : ∀ i : Fin N, (M i).isSome)
    {st : Alg2State N K}
    (hno : (alg2Step uPref aPref st).2 = false)
    (hinv' : Alg2Inv aPref (alg2Step uPref aPref st).1)
    (hsi' : SuperInv uPref M (alg2Step uPref aPref st).1) :
    (alg2Terminal? (alg2Step uPref aPref st).1).isSome = true := by
  have hu_acyc := fun i ↦ (userPref_acyc_trans hP hu i).1
  have hu_trans := fun i ↦ (userPref_acyc_trans hP hu i).2
  have ha_acyc := fun j ↦ (armPref_acyc_trans hP ha j).1
  have ha_trans := fun j ↦ (armPref_acyc_trans hP ha j).2
  set st1 := (alg2Step uPref aPref st).1
  have hact_eq : st1.active = st.active := by
    funext i' j'; cases hs : st.active i' j' with
    | false =>
      cases hs' : st1.active i' j' with
      | false => rfl
      | true => have := alg2Step_active_mono i' j' hs'; rw [hs] at this; cases this
    | true =>
      exact Bool.eq_true_of_not_eq_false fun hf ↦ by
        have := alg2Step_snd_eq_true_iff.mpr ⟨i', j', hs, hf⟩
        rw [hno] at this; cases this
  have hact_ne : ∀ i : Fin N, ∃ j : Fin K, st1.active i j = true := fun i ↦ by
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (hM_tot i)
    exact ⟨j, hsi'.1 i j hj⟩
  have hex_prop : ∀ i : Fin N, ∃ j : Fin K, st1.prop i j = true := fun i ↦ by
    obtain ⟨j₀, hj₀⟩ := hact_ne i
    obtain ⟨j, hj_act, hj_max, _⟩ := acyclic_exists_maximal_ge (hu_acyc i) (hu_trans i) hj₀
    have hpro : alg2Proposes uPref st.active i j = true := by
      rw [← hact_eq]; exact alg2Proposes_eq_true_iff.mpr ⟨hj_act, hj_max⟩
    have hhist : st1.hist j i = true := by rw [alg2Step_fst_hist]; simp [hpro]
    obtain ⟨s, hs_hist, hs_max, hs_ge⟩ := acyclic_exists_maximal_ge (ha_acyc j) (ha_trans j) hhist
    have hsrc_s : alg2SourcesA aPref st1.hist j s = true :=
      alg2SourcesA_eq_true_iff.mpr ⟨hs_hist, hs_max⟩
    have hact1 := hj_act
    rw [alg2Step_fst_active, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true,
      Bool.or_eq_true] at hact1
    rcases hs_ge with rfl | hsi
    · have huniq := hact1.2.resolve_right (by simp [show alg2SourcesA aPref
        (alg2Step uPref aPref st).1.hist j s = true from hsrc_s])
      refine ⟨j, ?_⟩
      rw [alg2Step_fst_prop, Bool.and_eq_true]
      exact ⟨hsrc_s, huniq⟩
    · have hbad := hact1.1.2 s (List.mem_finRange s)
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, hsi] at hbad
      exact absurd hsrc_s (by simpa using hbad)
  have hinj' : ∀ i₁ i₂ j, st1.prop i₁ j = true → st1.prop i₂ j = true → i₁ = i₂ :=
    fun i₁ i₂ j h₁ h₂ ↦ (hinv'.2.2.1 i₂ j h₂).2 i₁ (hinv'.2.2.1 i₁ j h₁).1
  let S : Finset (Fin K) := Finset.univ.filter fun j : Fin K ↦ (M.symm j).isSome
  let fM : Fin N → Finset (Fin K) := fun i ↦ match M i with | none => ∅ | some j => {j}
  have hS_card : S.card ≤ N := by
    have hsub_S : S ⊆ (Finset.univ : Finset (Fin N)).biUnion fM := by
      intro j hj
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj).2
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
      dsimp only [fM]; rw [M.eq_some_iff.mp hi]; exact Finset.mem_singleton_self j
    calc S.card
        ≤ ((Finset.univ : Finset (Fin N)).biUnion fM).card := Finset.card_le_card hsub_S
      _ ≤ ∑ i : Fin N, (fM i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin N, (1 : ℕ) :=
          Finset.sum_le_sum fun i _ ↦ by dsimp only [fM]; cases M i <;> simp
      _ = N := by simp
  let uDeg : Fin N → ℕ := fun i ↦ (Finset.univ.filter fun j : Fin K ↦ st1.prop i j = true).card
  let aDeg : Fin K → ℕ := fun j ↦ (Finset.univ.filter fun i : Fin N ↦ st1.prop i j = true).card
  have huDeg_ge : ∀ i : Fin N, 1 ≤ uDeg i := fun i ↦ by
    obtain ⟨j, hj⟩ := hex_prop i
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have haDeg_le : ∀ j : Fin K, aDeg j ≤ 1 := fun j ↦
    Finset.card_le_one.mpr fun i₁ h₁ i₂ h₂ ↦
      hinj' i₁ i₂ j (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have haDeg_zero : ∀ j : Fin K, j ∉ S → aDeg j = 0 := fun j hjS ↦ by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hprop
    have hhist := (alg2SourcesA_eq_true_iff.mp (hinv'.2.2.1 i j hprop).1).1
    dsimp only [S] at hjS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjS
    exact hjS (superInv_hist_matched hu hM hsi' hhist)
  have hsum_eq : ∑ i : Fin N, uDeg i = ∑ j : Fin K, aDeg j := by
    simp only [uDeg, aDeg, Finset.card_filter]
    exact Finset.sum_comm
  have hsum_a_eq : ∑ j : Fin K, aDeg j = ∑ j ∈ S, aDeg j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ∈ S) aDeg]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ S), aDeg j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ haDeg_zero j (Finset.mem_filter.mp hj).2
    simp [h0]
  have hN_le : N ≤ ∑ i : Fin N, uDeg i := by
    calc N = ∑ _i : Fin N, (1 : ℕ) := by simp
      _ ≤ ∑ i : Fin N, uDeg i := Finset.sum_le_sum fun i _ ↦ huDeg_ge i
  have hS_le : ∑ j ∈ S, aDeg j ≤ S.card := by
    calc ∑ j ∈ S, aDeg j ≤ ∑ _j ∈ S, (1 : ℕ) := Finset.sum_le_sum fun j _ ↦ haDeg_le j
      _ = S.card := by simp
  have hsum_u_eq : ∑ i : Fin N, uDeg i = N := by omega
  have hsum_aS_eq : ∑ j ∈ S, aDeg j = S.card := by omega
  have huDeg_eq : ∀ i : Fin N, uDeg i = 1 := fun i ↦ by
    by_contra hne
    have hgt : 1 < uDeg i := Nat.lt_of_le_of_ne (huDeg_ge i) (Ne.symm hne)
    have hlt : N < ∑ i' : Fin N, uDeg i' := by
      have h1 : (∑ _i' : Fin N, (1 : ℕ)) < ∑ i' : Fin N, uDeg i' :=
        Finset.sum_lt_sum (fun i' _ ↦ huDeg_ge i') ⟨i, Finset.mem_univ i, hgt⟩
      simpa using h1
    omega
  have haDeg_eq : ∀ j ∈ S, aDeg j = 1 := fun j hjS ↦ by
    by_contra hne
    have hlt_j : aDeg j < 1 := Nat.lt_of_le_of_ne (haDeg_le j) hne
    have hlt : ∑ j' ∈ S, aDeg j' < S.card := by
      have h1 : ∑ j' ∈ S, aDeg j' < ∑ _j' ∈ S, (1 : ℕ) :=
        Finset.sum_lt_sum (fun j' _ ↦ haDeg_le j') ⟨j, hjS, hlt_j⟩
      simpa using h1
    omega
  have hsing : ∀ i : Fin N, ∃! j : Fin K, st1.prop i j = true := fun i ↦ by
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (huDeg_eq i)
    refine ⟨j, ?_, fun j' hj' ↦ ?_⟩
    · have : j ∈ Finset.univ.filter fun k ↦ st1.prop i k = true := hj ▸ Finset.mem_singleton_self j
      exact (Finset.mem_filter.mp this).2
    · have : j' ∈ ({j} : Finset (Fin K)) := hj ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj'⟩
      exact Finset.mem_singleton.mp this
  have hcov : ∀ j : Fin K,
      (∃ i : Fin N, st1.hist j i = true) → ∃ i : Fin N, st1.prop i j = true :=
    fun j ⟨i, hi⟩ ↦ by
      have hjS : j ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, superInv_hist_matched hu hM hsi' hi⟩
      have hpos : 0 < aDeg j := by rw [haDeg_eq j hjS]; omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
      exact ⟨i₀, (Finset.mem_filter.mp hi₀).2⟩
  let f : Fin N → Option (Fin K) := fun i ↦ (List.finRange K).find? fun j ↦ st1.prop i j
  have hf_iff : ∀ i j, f i = some j ↔ st1.prop i j = true := fun i _ ↦
    find?_finRange_eq_some_iff_of_unique (hsing i)
  let M' : Fin N ≃. Fin K := mkPEquiv f fun i₁ i₂ j h₁ h₂ ↦
    hinj' i₁ i₂ j ((hf_iff i₁ j).mp h₁) ((hf_iff i₂ j).mp h₂)
  have hM'_eq : alg2Terminal? st1 = some M' := alg2Terminal?_eq_some_iff.mpr
    ⟨hact_ne, hsing, hcov, hinj', fun i j ↦ hf_iff i j⟩
  rw [hM'_eq]; rfl

private theorem alg2Loop_sq_bound_and_complete {N K : ℕ}
    {Pu : Fin N → Digraph (Fin K)} {Pa : Fin K → Digraph (Fin N)}
    (hP : IsPartialRank Pu Pa)
    {uPref : Fin N → Fin K → Fin K → Bool} {aPref : Fin K → Fin N → Fin N → Bool}
    (hu : ∀ i j j', uPref i j j' = true ↔ userStrictPref Pu i j j')
    (ha : ∀ j i i', aPref j i i' = true ↔ armStrictPref Pa j i i')
    {M : Fin N ≃. Fin K} (hM : M ∈ superStableMatchings Pu Pa)
    (hM_tot : ∀ i : Fin N, (M i).isSome) :
    ∀ (n m : ℕ) (st : Alg2State N K),
      Alg2Inv aPref st → SuperInv uPref M st → matchedActiveCard M st.active ≤ m → m ≤ n →
      let res := alg2Loop uPref aPref (n + 1) st
      res.2 ≤ m + 1 ∧ (alg2Terminal? res.1).isSome = true := by
  intro n; induction n with
  | zero =>
    intro m st hinv hsi hcard hmn
    have hm0 : m = 0 := Nat.le_zero.mp hmn
    subst hm0
    rw [alg2Loop_succ]; dsimp only
    have hcard0 : matchedActiveCard M st.active = 0 := Nat.le_zero.mp hcard
    have hsi' := alg2Step_superInv hP hu ha hM hM_tot hsi
    have hinv' : Alg2Inv aPref (alg2Step uPref aPref st).1 := alg2Step_inv hP ha hinv
    have hno : (alg2Step uPref aPref st).2 = false := by
      by_contra hdel
      have := matchedActiveCard_step_lt hu hM hsi hsi' (Bool.eq_true_of_not_eq_false hdel)
      omega
    have hstop : (!(alg2Step uPref aPref st).2 ||
        alg2HasEmptyUser (alg2Step uPref aPref st).1.active) = true := by simp [hno]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hstop h]
    exact ⟨le_rfl, alg2Terminal_isSome_of_superInv hP hu ha hM hM_tot hno hinv' hsi'⟩
  | succ n ih =>
    intro m st hinv hsi hcard hmn
    have hsi' := alg2Step_superInv hP hu ha hM hM_tot hsi
    have hinv' : Alg2Inv aPref (alg2Step uPref aPref st).1 := alg2Step_inv hP ha hinv
    rw [alg2Loop_succ]; dsimp only
    by_cases hstop : (!(alg2Step uPref aPref st).2 ||
        alg2HasEmptyUser (alg2Step uPref aPref st).1.active) = true
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hstop h]
      have hne_emp : alg2HasEmptyUser (alg2Step uPref aPref st).1.active = false := by
        rw [Bool.eq_false_iff, ne_eq, alg2HasEmptyUser_eq_true_iff]; push Not
        intro i; obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (hM_tot i)
        exact ⟨j, by rw [hsi'.1 i j hj]; simp⟩
      have hno : (alg2Step uPref aPref st).2 = false := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', hne_emp] at hstop
        exact hstop.resolve_right (by decide)
      exact ⟨by omega, alg2Terminal_isSome_of_superInv hP hu ha hM hM_tot hno hinv' hsi'⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hstop]
      have hdel : (alg2Step uPref aPref st).2 = true := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hstop
        exact Bool.eq_true_of_not_eq_false hstop.1
      have hlt := matchedActiveCard_step_lt hu hM hsi hsi' hdel
      have hm_pos : 1 ≤ m := by omega
      obtain ⟨h1, h2⟩ := ih (m - 1) (alg2Step uPref aPref st).1 hinv' hsi' (by omega) (by omega)
      exact ⟨by omega, h2⟩

/-- **Lower step bound (`lemm:oracle_correctness`, `appendix_upper.tex:114–125`)**:
`extendedGSSteps Pu Pa` is always at least `1`. -/
theorem one_le_extendedGSSteps {N K : ℕ} (Pu : Fin N → Digraph (Fin K))
    (Pa : Fin K → Digraph (Fin N)) :
    1 ≤ extendedGSSteps Pu Pa := by
  classical
  rw [extendedGSSteps_eq_extendedGSStepsBool, extendedGSStepsBool]
  exact alg2Loop_steps_pos _ _ (N * K) _

/-- **Worst-case step bound (`lemm:oracle_correctness`, `appendix_upper.tex:114–125`)**:
`extendedGSSteps Pu Pa` never exceeds `N * K + 1`. -/
theorem extendedGSSteps_le {N K : ℕ} (Pu : Fin N → Digraph (Fin K))
    (Pa : Fin K → Digraph (Fin N)) :
    extendedGSSteps Pu Pa ≤ N * K + 1 := by
  classical
  rw [extendedGSSteps_eq_extendedGSStepsBool, extendedGSStepsBool]
  exact alg2Loop_steps_le _ _ (N * K + 1) _

/-- **Super-stable step bound (`lemm:oracle_correctness`, `appendix_upper.tex:114–125`)**:
whenever `(Pu, Pa)` is acyclic, `N ≤ K`, and `superStableMatchings Pu Pa` is nonempty,
`extendedGSSteps Pu Pa ≤ N ^ 2 + 1`. -/
theorem extendedGSSteps_le_sq_add_one {N K : ℕ} {Pu : Fin N → Digraph (Fin K)}
    {Pa : Fin K → Digraph (Fin N)} (hP : IsPartialRank Pu Pa) (hNK : N ≤ K)
    (hne : (superStableMatchings Pu Pa).Nonempty) :
    extendedGSSteps Pu Pa ≤ N ^ 2 + 1 := by
  classical
  obtain ⟨M, hM⟩ := hne
  have hM_tot := superStable_total_of_le hNK hP hM
  rw [extendedGSSteps_eq_extendedGSStepsBool, extendedGSStepsBool]
  have hcard : matchedActiveCard M (alg2Init N K).active ≤ N * N := matchedActiveCard_le_sq M _
  have hle : N * N ≤ N * K := Nat.mul_le_mul_left N hNK
  obtain ⟨hsteps, _⟩ := alg2Loop_sq_bound_and_complete hP
    (fun _ _ _ ↦ userStrictPrefB_eq_true_iff) (fun _ _ _ ↦ armStrictPrefB_eq_true_iff)
    hM hM_tot (N * K) (N * N) (alg2Init N K) (alg2Init_inv _) (alg2Init_superInv _ M)
    hcard hle
  simpa [Nat.pow_two] using hsteps

/-- **Completeness of `extendedGS` (`lemm:oracle_correctness`, `appendix_upper.tex:114–125`)**:
for any acyclic partial ranking `(Pu, Pa)` with `N ≤ K`, `extendedGS Pu Pa` returns `some _`
if and only if `superStableMatchings Pu Pa` is nonempty. -/
theorem extendedGS_complete {N K : ℕ} {Pu : Fin N → Digraph (Fin K)}
    {Pa : Fin K → Digraph (Fin N)} (hP : IsPartialRank Pu Pa) (hNK : N ≤ K) :
    (extendedGS Pu Pa).isSome ↔ (superStableMatchings Pu Pa).Nonempty := by
  classical
  refine ⟨fun hs ↦ let ⟨M, hM⟩ := Option.isSome_iff_exists.mp hs;
    ⟨M, extendedGS_sound hP hM⟩, ?_⟩
  rintro ⟨M, hM⟩
  have hM_tot := superStable_total_of_le hNK hP hM
  rw [extendedGS_eq_extendedGSBool]; unfold extendedGSBool; dsimp only
  have hcard : matchedActiveCard M (alg2Init N K).active ≤ N * N := matchedActiveCard_le_sq M _
  have hle : N * N ≤ N * K := Nat.mul_le_mul_left N hNK
  exact (alg2Loop_sq_bound_and_complete hP
    (fun _ _ _ ↦ userStrictPrefB_eq_true_iff) (fun _ _ _ ↦ armStrictPrefB_eq_true_iff)
    hM hM_tot (N * K) (N * N) (alg2Init N K) (alg2Init_inv _) (alg2Init_superInv _ M)
    hcard hle).2

/-- Existential characterization of `extendedGS` succeeding on acyclic partial rankings. -/
theorem exists_extendedGS_eq_some_iff {N K : ℕ} {Pu : Fin N → Digraph (Fin K)}
    {Pa : Fin K → Digraph (Fin N)} (hP : IsPartialRank Pu Pa) (hNK : N ≤ K) :
    (∃ M, extendedGS Pu Pa = some M) ↔ (superStableMatchings Pu Pa).Nonempty :=
  Option.isSome_iff_exists.symm.trans (extendedGS_complete hP hNK)

/-- Empty characterization: `extendedGS Pu Pa = none` iff `superStableMatchings Pu Pa = ∅`. -/
theorem extendedGS_eq_none_iff {N K : ℕ} {Pu : Fin N → Digraph (Fin K)}
    {Pa : Fin K → Digraph (Fin N)} (hP : IsPartialRank Pu Pa) (hNK : N ≤ K) :
    extendedGS Pu Pa = none ↔ superStableMatchings Pu Pa = ∅ := by
  rw [← not_iff_not, ← ne_eq, ← ne_eq, Option.ne_none_iff_isSome, ← Set.nonempty_iff_ne_empty]
  exact extendedGS_complete hP hNK

/-- Whenever `N ≤ K` and `(Pu, Pa)` is acyclic, every matching returned by `extendedGS` matches
all `N` users. -/
theorem extendedGS_isSome_of_le {N K : ℕ} (hNK : N ≤ K)
    {Pu : Fin N → Digraph (Fin K)} {Pa : Fin K → Digraph (Fin N)}
    (hP : IsPartialRank Pu Pa) {M : Fin N ≃. Fin K} (hM : extendedGS Pu Pa = some M)
    (i : Fin N) : (M i).isSome :=
  superStable_total_of_le hNK hP (extendedGS_sound hP hM) i

/-- **Lemma 11.1 (`\label{lemm:oracle_correctness}`, `appendix_upper.tex:114–125`)**:
for fixed acyclic partial rankings `(Pu, Pa)` on `N ≤ K` agents, Algorithm 2 (`extendedGS`) is
sound (`some M → M ∈ superStableMatchings Pu Pa`), complete (`isSome ↔ Nonempty`), terminates
within `N * K + 1` iterations, and terminates within `N ^ 2 + 1` iterations whenever a
super-stable matching exists. -/
theorem lemm_oracle_correctness {N K : ℕ} {Pu : Fin N → Digraph (Fin K)}
    {Pa : Fin K → Digraph (Fin N)} (hP : IsPartialRank Pu Pa) (hNK : N ≤ K) :
    (∀ M, extendedGS Pu Pa = some M → M ∈ superStableMatchings Pu Pa) ∧
      ((extendedGS Pu Pa).isSome ↔ (superStableMatchings Pu Pa).Nonempty) ∧
      extendedGSSteps Pu Pa ≤ N * K + 1 ∧
      ((superStableMatchings Pu Pa).Nonempty → extendedGSSteps Pu Pa ≤ N ^ 2 + 1) :=
  ⟨fun _ hM ↦ extendedGS_sound hP hM, extendedGS_complete hP hNK,
    extendedGSSteps_le Pu Pa, fun hne ↦ extendedGSSteps_le_sq_add_one hP hNK hne⟩

end LemmaOracleCorrectness

end Papers.arxiv_2506_15926

