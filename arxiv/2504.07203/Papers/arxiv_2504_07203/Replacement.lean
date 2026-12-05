module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuanglong Kan, Anthony W. Lin, "Certified
   Symbolic Finite Transducers: Formalization and Applications to String Analysis",
   arXiv:2504.07203, https://arxiv.org/abs/2504.07203. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07203.Product

/-! # Application to String Solving: Modeling the Replacement Operation

Formalizes Section 5.1 (Figures 12–14 and Listing 1, `main.tex:576–735`) of Kan and Lin,
*Certified Symbolic Finite Transducers: Formalization and Applications to String Analysis*
(`arXiv:2504.07203`).

## Main definitions

- `ReplaceMatch`, `ReplaceRel`: mathematical single-occurrence substring replacement
  semantics (both the match-replacement case and the no-match identity case, `main.tex:586–591`
  and `main.tex:708`).
- `patternSFT`: Step 1 pattern-consuming `ε`-output SFT from an SFA (Figure 12).
- `constEmitSFT`: Step 2 constant-string-emitting `ε`-input SFT (Figure 13).
- `replaceSFT`: Step 3 composed replacement SFT with connecting `ε`-transitions and
  prefix/suffix `(Σ, id)` self-loops (Figure 14).
- `digitsPatternSFA`, `numReplaceSFT`, `singletonSFA`: concrete instantiation for
  `replace(s, /[0-9]+/, "NUM")` (Figures 12–14 and Listing 1).

## Main results

- `patternSFT_translates_iff`: exact characterization of Step 1.
- `constEmitSFT_translates_iff`: exact characterization of Step 2.
- `replaceSFT_translates_iff`, `outputL_replaceSFT`, `productT_replaceSFT_language`:
  end-to-end semantic soundness and completeness of the Step 3 replacement SFT and its
  forward image `productT (replaceSFT A_P r) A liftOutput`.
- `digitsPatternSFA_language`, `numString_ascii`, `listing1_sat_example`: verification of
  Figures 12–14 and Listing 1 (`"2024,2025"` mapping to `"2024,NUM"` and `"NUM,2025"`).
-/

public section

namespace Papers.arxiv_2504_07203

open Cslib Cslib.Automata

/-! ## Mathematical Semantics of String Replacement (Section 5.1) -/

/-- Case 1 of string replacement (`main.tex:588`, `main.tex:708`): `w'` is obtained from `w`
by replacing one substring `s'` matching pattern language `P` with the replacement string `r`. -/
@[expose]
public def ReplaceMatch {α : Type*} (P : Language α) (r : List α) (w w' : List α) : Prop :=
  ∃ u s' v, w = u ++ s' ++ v ∧ s' ∈ P ∧ w' = u ++ r ++ v

/-- Full replacement semantics (`main.tex:586–590`): either some matching substring is replaced
by `r` (`ReplaceMatch`), or no substring matches `P` and `w` is returned unchanged.
Note: `replaceSFT` intentionally models Case 1 (`ReplaceMatch`) per `main.tex:592`. -/
@[expose]
public def ReplaceRel {α : Type*} (P : Language α) (r : List α) (w w' : List α) : Prop :=
  ReplaceMatch P r w w' ∨
    ((¬ ∃ u s' v, w = u ++ s' ++ v ∧ s' ∈ P) ∧ w' = w)

/-! ## Step 1: Pattern-Matching SFT (Figure 12) -/

/-- Step 1 (`main.tex:596`, Figure 12 `fig-snfa-pattern`): transforms a pattern SFA `A` into
an SFT that consumes strings matching `A` while emitting `ε` (`none`) on every transition. -/
public def patternSFT {Q α : Type*} (A : SFA Q α) : SFT Q α Unit α where
  states := A.states
  trans := { t | ∃ p σ q, (p, σ, q) ∈ A.trans ∧ t = (p, (some σ, ()), q) }
  init := A.init
  accept := A.accept
  labelMap := fun _ _ ↦ none

/-- `patternSFT` preserves well-formedness. -/
public theorem patternSFT_wellFormed {Q α : Type*} {A : SFA Q α} (hA : A.WellFormed) :
    (patternSFT A).WellFormed where
  init_subset := hA.init_subset
  accept_subset := hA.accept_subset
  trans_src_mem := by
    rintro p g f q ⟨p', σ, q', htr, hEq⟩
    cases hEq
    exact hA.trans_src_mem htr
  trans_dst_mem := by
    rintro p g f q ⟨p', σ, q', htr, hEq⟩
    cases hEq
    exact hA.trans_dst_mem htr

private theorem patternSFT_mtr_of_sfa {Q α : Type*} {A : SFA Q α} {p q : Q} {w : List α}
    (hrun : A.toNAFinAcc.MTr p w q) :
    (patternSFT A).LTTSReachable p (w.map fun a ↦ (some a, none)) q := by
  induction hrun with
  | refl => exact (patternSFT A).lttsReachable_refl _
  | @stepL s1 a s2 w s3 htr _ ih =>
    rw [SFA.toNAFinAcc_tr_iff] at htr
    rcases htr with ⟨σ, hmem, ha⟩
    refine (patternSFT A).lttsReachable_stepL ?_ ih
    exact ((patternSFT A).step_iff s1 (some a, none) s2).mpr
      ⟨some σ, (), ⟨s1, σ, s2, hmem, rfl⟩, ha, trivial⟩

private theorem sfa_of_patternSFT_mtr {Q α : Type*} {A : SFA Q α} {p q : Q}
    {π : List (Option α × Option α)} (hreach : (patternSFT A).LTTSReachable p π q) :
    A.toNAFinAcc.MTr p (inputE π) q ∧ outputE π = [] := by
  rw [SFT.lttsReachable_iff_mTr] at hreach
  induction hreach with
  | refl => exact ⟨LTS.MTr.refl, rfl⟩
  | @stepL s1 ab s2 π s3 hstep _ ih =>
    rw [SFT.toεTransducer_tr_iff, SFT.step_iff] at hstep
    rcases hstep with ⟨g, f, ⟨p', σ, q', hmem, hEq⟩, hguard, hout⟩
    rcases ab with ⟨aOpt, bOpt⟩
    cases hEq
    cases aOpt with
    | none => exact False.elim hguard
    | some a =>
      cases bOpt with
      | some _ => exact False.elim hout
      | none =>
        refine ⟨LTS.MTr.stepL ((A.toNAFinAcc_tr_iff s1 a s2).mpr ⟨σ, hmem, hguard⟩) ih.1, ih.2⟩

/-- Step 1 correctness (Figure 12): `patternSFT A` translates `w` to `w'` iff `w ∈ A.language`
and `w' = []`. -/
public theorem patternSFT_translates_iff {Q α : Type*} (A : SFA Q α) (w w' : List α) :
    (patternSFT A).Translates w w' ↔ w ∈ A.language ∧ w' = [] := by
  rw [SFT.translates_iff]
  constructor
  · rintro ⟨q, hq, q', hq', π, hreach, rfl, rfl⟩
    rcases sfa_of_patternSFT_mtr hreach with ⟨hrun, hout⟩
    exact ⟨(A.mem_language_iff _).mpr ⟨q, hq, q', hq', hrun⟩, hout⟩
  · rintro ⟨hw, rfl⟩
    rcases (A.mem_language_iff w).mp hw with ⟨q, hq, q', hq', hrun⟩
    refine ⟨q, hq, q', hq', w.map (fun a ↦ (some a, none)), patternSFT_mtr_of_sfa hrun, ?_, ?_⟩
    · clear hw hrun
      induction w with
      | nil => rfl
      | cons a l ih => simp [ih]
    · clear hw hrun
      induction w with
      | nil => rfl
      | cons a l ih => simp [ih]

/-! ## Step 2: Replacement-Emitting SFT (Figure 13) -/

/-- Step 2 (`main.tex:597`, Figure 13 `fig-snfa-replacement`): an SFT with `r.length + 1`
states whose `ε`-input transitions emit the characters of `r` sequentially. -/
public def constEmitSFT {α : Type*} (r : List α) :
    SFT (Fin (r.length + 1)) α (Fin r.length) α where
  states := Set.univ
  trans := { t | ∃ i : Fin r.length, t = (i.castSucc, (none, i), i.succ) }
  init := {0}
  accept := {Fin.last r.length}
  labelMap i aOpt := match aOpt with
    | none => some {r[i]}
    | some _ => none

/-- `constEmitSFT` is always well-formed. -/
public theorem constEmitSFT_wellFormed {α : Type*} (r : List α) :
    (constEmitSFT r).WellFormed :=
  ⟨Set.subset_univ _, Set.subset_univ _, fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _⟩

private theorem constEmitSFT_reach_from {α : Type*} (r : List α) :
    ∀ (k : ℕ) (hk : k ≤ r.length),
      ∃ π, (constEmitSFT r).LTTSReachable ⟨k, Nat.lt_succ_of_le hk⟩ π (Fin.last r.length) ∧
        inputE π = [] ∧ outputE π = r.drop k := by
  intro k hk
  induction hd : r.length - k generalizing k with
  | zero =>
    have hkeq : k = r.length := by omega
    subst hkeq
    exact ⟨[], (constEmitSFT r).lttsReachable_refl _, rfl, by simp⟩
  | succ m ih =>
    have hlt : k < r.length := by omega
    have hle1 : k + 1 ≤ r.length := hlt
    have hd' : r.length - (k + 1) = m := by omega
    rcases ih (k + 1) hle1 hd' with ⟨π, hreach, hin, hout⟩
    let idx : Fin r.length := ⟨k, hlt⟩
    have hstep : (constEmitSFT r).Step ⟨k, Nat.lt_succ_of_le hk⟩ (none, some r[idx])
        ⟨k + 1, Nat.lt_succ_of_le hle1⟩ := by
      rw [SFT.step_iff]
      refine ⟨none, idx, ⟨idx, rfl⟩, trivial, ?_⟩
      simp [constEmitSFT]
    refine ⟨(none, some r[idx]) :: π, (constEmitSFT r).lttsReachable_stepL hstep hreach, ?_, ?_⟩
    · simpa using hin
    · simp only [outputE_cons_some, hout, idx]
      exact List.getElem_cons_drop hlt

private theorem constEmitSFT_sound {α : Type*} (r : List α) {p : Fin (r.length + 1)}
    {π : List (Option α × Option α)}
    (hreach : (constEmitSFT r).LTTSReachable p π (Fin.last r.length)) :
    inputE π = [] ∧ outputE π = r.drop p.val := by
  rw [SFT.lttsReachable_iff_mTr] at hreach
  generalize hdst : Fin.last r.length = q at hreach
  induction hreach with
  | refl =>
    subst hdst
    exact ⟨rfl, by simp [Fin.last]⟩
  | @stepL s1 ab s2 π s3 hstep _ ih =>
    rw [SFT.toεTransducer_tr_iff, SFT.step_iff] at hstep
    rcases hstep with ⟨g, f, ⟨i, hEq⟩, hguard, hout⟩
    rcases ab with ⟨aOpt, bOpt⟩
    injection hEq with hs1 hrest
    injection hrest with hgf hs2
    injection hgf with hg hf
    subst hs1; subst hg; subst hf; subst hs2
    cases aOpt with
    | some _ => exact False.elim hguard
    | none =>
      cases bOpt with
      | none => exact False.elim hout
      | some b =>
        have hb : b = r[f] := by simpa [constEmitSFT] using hout
        rcases ih hdst with ⟨hin, hout'⟩
        refine ⟨by simpa using hin, ?_⟩
        simp only [outputE_cons_some, hb, hout', Fin.val_succ, Fin.val_castSucc]
        exact List.getElem_cons_drop f.isLt

/-- Step 2 correctness (Figure 13): `constEmitSFT r` translates `w` to `w'` iff `w = []`
and `w' = r`. -/
public theorem constEmitSFT_translates_iff {α : Type*} (r : List α) (w w' : List α) :
    (constEmitSFT r).Translates w w' ↔ w = [] ∧ w' = r := by
  rw [SFT.translates_iff]
  constructor
  · rintro ⟨q, hq, q', hq', π, hreach, rfl, rfl⟩
    simp only [constEmitSFT, Set.mem_singleton_iff] at hq hq'
    subst hq; subst hq'
    simpa using constEmitSFT_sound r hreach
  · rintro ⟨rfl, rfl⟩
    rcases constEmitSFT_reach_from w' 0 (Nat.zero_le _) with ⟨π, hreach, hin, hout⟩
    exact ⟨0, Set.mem_singleton 0, Fin.last w'.length, Set.mem_singleton _, π, hreach, hin,
      by simpa using hout⟩

/-! ## Step 3: Composed Replacement SFT (Figure 14) -/

/-- Output-function index type for `replaceSFT` (Figure 14):
- `noneOut`: the `ε`-output function `f = λ x. None`;
- `idOut`: the identity function `id = λ x. {x}` on `(Σ, id)` prefix/suffix self-loops;
- `emit i`: the `i`-th character emitter `g i` of the replacement string. -/
public inductive ReplaceIdx (n : ℕ)
  | noneOut : ReplaceIdx n
  | idOut : ReplaceIdx n
  | emit (i : Fin n) : ReplaceIdx n

/-- Indexed output map for `replaceSFT` (Figures 12–14). -/
@[expose]
public def replaceLabelMap {α : Type*} (r : List α) : ReplaceIdx r.length → Tlabel α α
  | .noneOut, _ => none
  | .idOut, some a => some {a}
  | .idOut, none => none
  | .emit i, none => some {r[i]}
  | .emit _, some _ => none

/-- Step 3 (`main.tex:598`, `main.tex:669–702`, Figure 14 `fig-rearranged-automata`):
composes the pattern-matching SFT (`Sum.inl`) and replacement-emitting SFT (`Sum.inr`) by
adding connecting `ε`-transitions `(inl q_f, (none, noneOut), inr 0)` for `q_f ∈ A_P.accept`,
prefix self-loops `(inl q_0, (some univ, idOut), inl q_0)` for `q_0 ∈ A_P.init`, and a
suffix self-loop `(inr (Fin.last r.length), (some univ, idOut), inr (Fin.last r.length))`. -/
public def replaceSFT {Q α : Type*} (A_P : SFA Q α) (r : List α) :
    SFT (Q ⊕ Fin (r.length + 1)) α (ReplaceIdx r.length) α where
  states := Sum.inl '' A_P.states ∪ Sum.inr '' Set.univ
  init := Sum.inl '' A_P.init
  accept := {Sum.inr (Fin.last r.length)}
  labelMap := replaceLabelMap r
  trans :=
    { t | ∃ p σ q, (p, σ, q) ∈ A_P.trans ∧
        t = (Sum.inl p, (some σ, .noneOut), Sum.inl q) } ∪
    { t | ∃ q₀ ∈ A_P.init,
        t = (Sum.inl q₀, (some Set.univ, .idOut), Sum.inl q₀) } ∪
    { t | ∃ qf ∈ A_P.accept,
        t = (Sum.inl qf, (none, .noneOut), Sum.inr 0) } ∪
    { t | ∃ i : Fin r.length,
        t = (Sum.inr i.castSucc, (none, .emit i), Sum.inr i.succ) } ∪
    { (Sum.inr (Fin.last r.length), (some Set.univ, .idOut), Sum.inr (Fin.last r.length)) }

/-- `replaceSFT` preserves well-formedness. -/
public theorem replaceSFT_wellFormed {Q α : Type*} {A_P : SFA Q α} {r : List α}
    (hP : A_P.WellFormed) : (replaceSFT A_P r).WellFormed where
  init_subset := by
    rintro _ ⟨q, hq, rfl⟩
    exact Or.inl ⟨q, hP.init_subset hq, rfl⟩
  accept_subset := by
    intro s hs
    rw [Set.mem_singleton_iff.mp hs]
    exact Or.inr ⟨Fin.last r.length, Set.mem_univ _, rfl⟩
  trans_src_mem := by
    rintro p g f q hmem
    rcases hmem with ((((⟨p', σ, q', htr, hEq⟩ | ⟨q₀, hq₀, hEq⟩) | ⟨qf, hqf, hEq⟩) |
      ⟨i, hEq⟩) | hEq)
    · cases hEq; exact Or.inl ⟨p', hP.trans_src_mem htr, rfl⟩
    · cases hEq; exact Or.inl ⟨q₀, hP.init_subset hq₀, rfl⟩
    · cases hEq; exact Or.inl ⟨qf, hP.accept_subset hqf, rfl⟩
    · cases hEq; exact Or.inr ⟨i.castSucc, Set.mem_univ _, rfl⟩
    · cases hEq; exact Or.inr ⟨Fin.last r.length, Set.mem_univ _, rfl⟩
  trans_dst_mem := by
    rintro p g f q hmem
    rcases hmem with ((((⟨p', σ, q', htr, hEq⟩ | ⟨q₀, hq₀, hEq⟩) | ⟨qf, hqf, hEq⟩) |
      ⟨i, hEq⟩) | hEq)
    · cases hEq; exact Or.inl ⟨q', hP.trans_dst_mem htr, rfl⟩
    · cases hEq; exact Or.inl ⟨q₀, hP.init_subset hq₀, rfl⟩
    · cases hEq; exact Or.inr ⟨0, Set.mem_univ _, rfl⟩
    · cases hEq; exact Or.inr ⟨i.succ, Set.mem_univ _, rfl⟩
    · cases hEq; exact Or.inr ⟨Fin.last r.length, Set.mem_univ _, rfl⟩

private theorem replaceSFT_prefix_loop {Q α : Type*} {A_P : SFA Q α} {r : List α}
    {q₀ : Q} (hq₀ : q₀ ∈ A_P.init) (u : List α) :
    (replaceSFT A_P r).LTTSReachable (Sum.inl q₀) (u.map fun a ↦ (some a, some a))
      (Sum.inl q₀) := by
  induction u with
  | nil => exact (replaceSFT A_P r).lttsReachable_refl _
  | cons a rest ih =>
    refine (replaceSFT A_P r).lttsReachable_stepL ?_ ih
    rw [SFT.step_iff]
    refine ⟨some Set.univ, .idOut, Or.inl (Or.inl (Or.inl (Or.inr ⟨q₀, hq₀, rfl⟩))),
      Set.mem_univ a, ?_⟩
    simp [replaceSFT, replaceLabelMap]

private theorem replaceSFT_suffix_loop {Q α : Type*} (A_P : SFA Q α) (r : List α) (v : List α) :
    (replaceSFT A_P r).LTTSReachable (Sum.inr (Fin.last r.length))
      (v.map fun a ↦ (some a, some a)) (Sum.inr (Fin.last r.length)) := by
  induction v with
  | nil => exact (replaceSFT A_P r).lttsReachable_refl _
  | cons a rest ih =>
    refine (replaceSFT A_P r).lttsReachable_stepL ?_ ih
    rw [SFT.step_iff]
    refine ⟨some Set.univ, .idOut, Or.inr rfl, Set.mem_univ a, ?_⟩
    simp [replaceSFT, replaceLabelMap]

private theorem replaceSFT_pattern_run {Q α : Type*} {A_P : SFA Q α} {r : List α}
    {p q : Q} {s' : List α} (hrun : A_P.toNAFinAcc.MTr p s' q) :
    (replaceSFT A_P r).LTTSReachable (Sum.inl p) (s'.map fun a ↦ (some a, none)) (Sum.inl q) := by
  induction hrun with
  | refl => exact (replaceSFT A_P r).lttsReachable_refl _
  | @stepL s1 a s2 w s3 htr _ ih =>
    rw [SFA.toNAFinAcc_tr_iff] at htr
    rcases htr with ⟨σ, hmem, ha⟩
    refine (replaceSFT A_P r).lttsReachable_stepL ?_ ih
    rw [SFT.step_iff]
    refine ⟨some σ, .noneOut, Or.inl (Or.inl (Or.inl (Or.inl ⟨s1, σ, s2, hmem, rfl⟩))), ha, ?_⟩
    simp [replaceSFT, replaceLabelMap]

private theorem replaceSFT_emit_run {Q α : Type*} (A_P : SFA Q α) (r : List α) :
    ∀ (k : ℕ) (hk : k ≤ r.length),
      ∃ π, (replaceSFT A_P r).LTTSReachable (Sum.inr ⟨k, Nat.lt_succ_of_le hk⟩) π
        (Sum.inr (Fin.last r.length)) ∧ inputE π = [] ∧ outputE π = r.drop k := by
  intro k hk
  induction hd : r.length - k generalizing k with
  | zero =>
    have hkeq : k = r.length := by omega
    subst hkeq
    exact ⟨[], (replaceSFT A_P r).lttsReachable_refl _, rfl, by simp⟩
  | succ m ih =>
    have hlt : k < r.length := by omega
    have hle1 : k + 1 ≤ r.length := hlt
    have hd' : r.length - (k + 1) = m := by omega
    rcases ih (k + 1) hle1 hd' with ⟨π, hreach, hin, hout⟩
    let idx : Fin r.length := ⟨k, hlt⟩
    have hstep : (replaceSFT A_P r).Step (Sum.inr ⟨k, Nat.lt_succ_of_le hk⟩) (none, some r[idx])
        (Sum.inr ⟨k + 1, Nat.lt_succ_of_le hle1⟩) := by
      rw [SFT.step_iff]
      refine ⟨none, .emit idx, Or.inl (Or.inr ⟨idx, rfl⟩), trivial, ?_⟩
      simp [replaceSFT, replaceLabelMap]
    refine ⟨(none, some r[idx]) :: π, (replaceSFT A_P r).lttsReachable_stepL hstep hreach, ?_, ?_⟩
    · simpa using hin
    · simp only [outputE_cons_some, hout, idx]
      exact List.getElem_cons_drop hlt

private theorem inputE_map_diag {α : Type*} (w : List α) :
    inputE (w.map fun a ↦ (some a, some a)) = w := by
  induction w with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem outputE_map_diag {α : Type*} (w : List α) :
    outputE (w.map fun a ↦ (some a, some a)) = w := by
  induction w with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem inputE_map_some_none {α : Type*} (w : List α) :
    inputE (w.map fun a ↦ (some a, (none : Option α))) = w := by
  induction w with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem outputE_map_some_none {α : Type*} (w : List α) :
    outputE (w.map fun a ↦ (some a, (none : Option α))) = [] := by
  induction w with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem replaceSFT_inr_sound {Q α : Type*} (A_P : SFA Q α) (r : List α)
    {k : Fin (r.length + 1)} {π : List (Option α × Option α)}
    (hreach : (replaceSFT A_P r).LTTSReachable (Sum.inr k) π (Sum.inr (Fin.last r.length))) :
    outputE π = r.drop k.val ++ inputE π := by
  rw [SFT.lttsReachable_iff_mTr] at hreach
  generalize hsrc : (Sum.inr k : Q ⊕ Fin (r.length + 1)) = s at hreach
  generalize hdst : (Sum.inr (Fin.last r.length) : Q ⊕ Fin (r.length + 1)) = t at hreach
  induction hreach generalizing k with
  | refl =>
    have hEq : k = Fin.last r.length := Sum.inr.inj (hsrc.trans hdst.symm)
    subst hEq
    simp [Fin.last]
  | @stepL s1 ab s2 π s3 hstep _ ih =>
    subst hsrc; subst hdst
    rw [SFT.toεTransducer_tr_iff, SFT.step_iff] at hstep
    rcases hstep with ⟨g, f, hmem, hguard, hout⟩
    rcases ab with ⟨aOpt, bOpt⟩
    rcases hmem with ((((⟨_, _, _, _, hEq⟩ | ⟨_, _, hEq⟩) | ⟨_, _, hEq⟩) | ⟨i, hEq⟩) | hEq)
    · cases hEq
    · cases hEq
    · cases hEq
    · injection hEq with h1 hrest
      injection hrest with hgf h2
      injection hgf with hg hf
      have hk : k = i.castSucc := Sum.inr.inj h1
      subst hk; subst hg; subst hf; subst h2
      cases aOpt with
      | some _ => exact False.elim hguard
      | none =>
        cases bOpt with
        | none => exact False.elim hout
        | some b =>
          have hb : b = r[i] := by simpa [replaceSFT, replaceLabelMap] using hout
          have hih := ih rfl rfl
          simp only [inputE_cons_none, outputE_cons_some, hb, hih, Fin.val_succ, Fin.val_castSucc]
          rw [← List.cons_append]
          exact congrArg (· ++ inputE π) (List.getElem_cons_drop i.isLt)
    · injection hEq with h1 hrest
      injection hrest with hgf h2
      injection hgf with hg hf
      have hk : k = Fin.last r.length := Sum.inr.inj h1
      subst hk; subst hg; subst hf; subst h2
      cases aOpt with
      | none => exact False.elim hguard
      | some a =>
        cases bOpt with
        | none => exact False.elim hout
        | some b =>
          have hb : b = a := by simpa [replaceSFT, replaceLabelMap] using hout
          have hih := ih rfl rfl
          simpa [hb, Fin.last] using hih

private theorem replaceSFT_inl_noninit_sound {Q α : Type*} {A_P : SFA Q α} {r : List α}
    (hnoIn : ∀ p σ q, (p, σ, q) ∈ A_P.trans → q ∉ A_P.init)
    {p : Q} (hp : p ∉ A_P.init) {π : List (Option α × Option α)}
    (hreach : (replaceSFT A_P r).LTTSReachable (Sum.inl p) π (Sum.inr (Fin.last r.length))) :
    ∃ s' v, inputE π = s' ++ v ∧ outputE π = r ++ v ∧
      ∃ qf ∈ A_P.accept, A_P.toNAFinAcc.MTr p s' qf := by
  rw [SFT.lttsReachable_iff_mTr] at hreach
  generalize hsrc : (Sum.inl p : Q ⊕ Fin (r.length + 1)) = s at hreach
  generalize hdst : (Sum.inr (Fin.last r.length) : Q ⊕ Fin (r.length + 1)) = t at hreach
  induction hreach generalizing p with
  | refl =>
    have hcontra := hsrc.trans hdst.symm
    cases hcontra
  | @stepL s1 ab s2 π s3 hstep hrest ih =>
    subst hsrc; subst hdst
    rw [SFT.toεTransducer_tr_iff, SFT.step_iff] at hstep
    rcases hstep with ⟨g, f, hmem, hguard, hout⟩
    rcases ab with ⟨aOpt, bOpt⟩
    rcases hmem with ((((⟨p', σ, q', htr, hEq⟩ | ⟨q₀, hq₀, hEq⟩) | ⟨qf, hqf, hEq⟩) |
      ⟨_, hEq⟩) | hEq)
    · injection hEq with h1 hrestEq
      injection hrestEq with hgf h2
      injection hgf with hg hf
      have hp' : p = p' := Sum.inl.inj h1
      subst hp'; subst hg; subst hf; subst h2
      cases aOpt with
      | none => exact False.elim hguard
      | some a =>
        cases bOpt with
        | some _ => exact False.elim hout
        | none =>
          have hq'not : q' ∉ A_P.init := hnoIn p σ q' htr
          rcases ih hq'not rfl rfl with ⟨s', v, hin, hout', qf, hqf, hmtr⟩
          refine ⟨a :: s', v, by simp [hin], by simpa using hout', qf, hqf, ?_⟩
          exact LTS.MTr.stepL ((A_P.toNAFinAcc_tr_iff p a q').mpr ⟨σ, htr, hguard⟩) hmtr
    · injection hEq with h1 _
      have hq₀p : p = q₀ := Sum.inl.inj h1
      subst hq₀p
      exact False.elim (hp hq₀)
    · injection hEq with h1 hrestEq
      injection hrestEq with hgf h2
      injection hgf with hg hf
      have hqfp : p = qf := Sum.inl.inj h1
      subst hqfp; subst hg; subst hf; subst h2
      cases aOpt with
      | some _ => exact False.elim hguard
      | none =>
        cases bOpt with
        | some _ => exact False.elim hout
        | none =>
          have hreach' : (replaceSFT A_P r).LTTSReachable (Sum.inr 0) π
              (Sum.inr (Fin.last r.length)) := (SFT.lttsReachable_iff_mTr _ _ _ _).mpr hrest
          have h_inr := replaceSFT_inr_sound A_P r hreach'
          refine ⟨[], inputE π, rfl, ?_, p, hqf, LTS.MTr.refl⟩
          simpa using h_inr
    · cases hEq
    · cases hEq

private theorem replaceSFT_inl_init_sound {Q α : Type*} {A_P : SFA Q α} {r : List α}
    (hnoIn : ∀ p σ q, (p, σ, q) ∈ A_P.trans → q ∉ A_P.init)
    {p : Q} (hp : p ∈ A_P.init) {π : List (Option α × Option α)}
    (hreach : (replaceSFT A_P r).LTTSReachable (Sum.inl p) π (Sum.inr (Fin.last r.length))) :
    ReplaceMatch A_P.language r (inputE π) (outputE π) := by
  rw [SFT.lttsReachable_iff_mTr] at hreach
  generalize hsrc : (Sum.inl p : Q ⊕ Fin (r.length + 1)) = s at hreach
  generalize hdst : (Sum.inr (Fin.last r.length) : Q ⊕ Fin (r.length + 1)) = t at hreach
  induction hreach generalizing p with
  | refl =>
    have hcontra := hsrc.trans hdst.symm
    cases hcontra
  | @stepL s1 ab s2 π s3 hstep hrest ih =>
    subst hsrc; subst hdst
    rw [SFT.toεTransducer_tr_iff, SFT.step_iff] at hstep
    rcases hstep with ⟨g, f, hmem, hguard, hout⟩
    rcases ab with ⟨aOpt, bOpt⟩
    rcases hmem with ((((⟨p', σ, q', htr, hEq⟩ | ⟨q₀, hq₀, hEq⟩) | ⟨qf, hqf, hEq⟩) |
      ⟨_, hEq⟩) | hEq)
    · injection hEq with h1 hrestEq
      injection hrestEq with hgf h2
      injection hgf with hg hf
      have hp' : p = p' := Sum.inl.inj h1
      subst hp'; subst hg; subst hf; subst h2
      cases aOpt with
      | none => exact False.elim hguard
      | some a =>
        cases bOpt with
        | some _ => exact False.elim hout
        | none =>
          have hreach' : (replaceSFT A_P r).LTTSReachable (Sum.inl q') π
              (Sum.inr (Fin.last r.length)) := (SFT.lttsReachable_iff_mTr _ _ _ _).mpr hrest
          rcases replaceSFT_inl_noninit_sound hnoIn (hnoIn p σ q' htr) hreach' with
            ⟨s', v, hin, hout', qf, hqf, hmtr⟩
          refine ⟨[], a :: s', v, by simp [hin], ?_, by simpa using hout'⟩
          exact (A_P.mem_language_iff _).mpr
            ⟨p, hp, qf, hqf, LTS.MTr.stepL ((A_P.toNAFinAcc_tr_iff p a q').mpr ⟨σ, htr, hguard⟩)
              hmtr⟩
    · injection hEq with h1 hrestEq
      injection hrestEq with hgf h2
      injection hgf with hg hf
      have hq₀p : p = q₀ := Sum.inl.inj h1
      subst hq₀p; subst hg; subst hf; subst h2
      cases aOpt with
      | none => exact False.elim hguard
      | some a =>
        cases bOpt with
        | none => exact False.elim hout
        | some b =>
          have hb : b = a := by simpa [replaceSFT, replaceLabelMap] using hout
          rcases ih hp rfl rfl with ⟨u, s', v, hin, hs', hout'⟩
          exact ⟨a :: u, s', v, by simp [hin], hs', by simp [hb, hout']⟩
    · injection hEq with h1 hrestEq
      injection hrestEq with hgf h2
      injection hgf with hg hf
      have hqfp : p = qf := Sum.inl.inj h1
      subst hqfp; subst hg; subst hf; subst h2
      cases aOpt with
      | some _ => exact False.elim hguard
      | none =>
        cases bOpt with
        | some _ => exact False.elim hout
        | none =>
          have hreach' : (replaceSFT A_P r).LTTSReachable (Sum.inr 0) π
              (Sum.inr (Fin.last r.length)) := (SFT.lttsReachable_iff_mTr _ _ _ _).mpr hrest
          have h_inr := replaceSFT_inr_sound A_P r hreach'
          refine ⟨[], [], inputE π, rfl,
            (A_P.mem_language_iff []).mpr ⟨p, hp, p, hqf, LTS.MTr.refl⟩,
            by simpa using h_inr⟩
    · cases hEq
    · cases hEq

/-- **Step 3 correctness (`main.tex:598`, Figure 14)**:
for any pattern SFA `A_P` whose initial states have no incoming transitions in `A_P`
(`hnoIn`, satisfied by Figure 12's pattern SFA) and any replacement string `r`,
`replaceSFT A_P r` translates `w` to `w'` if and only if `ReplaceMatch A_P.language r w w'`. -/
public theorem replaceSFT_translates_iff {Q α : Type*} {A_P : SFA Q α} {r : List α}
    (hnoIn : ∀ p σ q, (p, σ, q) ∈ A_P.trans → q ∉ A_P.init)
    (w w' : List α) :
    (replaceSFT A_P r).Translates w w' ↔ ReplaceMatch A_P.language r w w' := by
  rw [SFT.translates_iff]
  constructor
  · rintro ⟨s, ⟨q₀, hq₀, rfl⟩, t, ht, π, hreach, rfl, rfl⟩
    rw [Set.mem_singleton_iff.mp ht] at hreach
    exact replaceSFT_inl_init_sound hnoIn hq₀ hreach
  · rintro ⟨u, s', v, rfl, hs', rfl⟩
    rcases (A_P.mem_language_iff s').mp hs' with ⟨q₀, hq₀, qf, hqf, hrun⟩
    rcases replaceSFT_emit_run A_P r 0 (Nat.zero_le _) with ⟨π_r, hreach_r, hin_r, hout_r⟩
    have hpre := replaceSFT_prefix_loop (r := r) hq₀ u
    have hpat := replaceSFT_pattern_run (r := r) hrun
    have hconn : (replaceSFT A_P r).LTTSReachable (Sum.inl qf) [(none, none)] (Sum.inr 0) := by
      refine (replaceSFT A_P r).lttsReachable_stepL ?_ ((replaceSFT A_P r).lttsReachable_refl _)
      rw [SFT.step_iff]
      refine ⟨none, .noneOut, Or.inl (Or.inl (Or.inr ⟨qf, hqf, rfl⟩)), trivial, ?_⟩
      simp [replaceSFT, replaceLabelMap]
    have hsuf := replaceSFT_suffix_loop A_P r v
    let π := (u.map fun a ↦ (some a, some a)) ++
      (s'.map fun a ↦ (some a, none)) ++ [(none, none)] ++ π_r ++
      (v.map fun a ↦ (some a, some a))
    have hfull : (replaceSFT A_P r).LTTSReachable (Sum.inl q₀) π (Sum.inr (Fin.last r.length)) :=
      SFT.lttsReachable_comp
        (SFT.lttsReachable_comp
          (SFT.lttsReachable_comp (SFT.lttsReachable_comp hpre hpat) hconn) hreach_r) hsuf
    refine ⟨Sum.inl q₀, ⟨q₀, hq₀, rfl⟩, Sum.inr (Fin.last r.length), Set.mem_singleton _,
      π, hfull, ?_, ?_⟩
    · simp only [π, inputE_append, inputE_map_diag, inputE_map_some_none, hin_r,
        inputE_cons_none, inputE_nil, List.append_nil]
    · simp only [π, outputE_append, outputE_map_diag, outputE_map_some_none,
        outputE_cons_none, outputE_nil, List.append_nil]
      simpa using congrArg (fun x ↦ u ++ x ++ v) hout_r

/-- Output language of `replaceSFT A_P r` on any input SFA `A`. -/
public theorem outputL_replaceSFT {Q₁ Q₂ α : Type*} {A_P : SFA Q₁ α} {r : List α}
    (hnoIn : ∀ p σ q, (p, σ, q) ∈ A_P.trans → q ∉ A_P.init) (A : SFA Q₂ α) :
    outputL (replaceSFT A_P r) A =
      { w' | ∃ w ∈ A.language, ReplaceMatch A_P.language r w w' } := by
  rw [outputL_eq_image_translates]
  ext w'
  simp [replaceSFT_translates_iff hnoIn]

/-- End-to-end forward-image correctness for string solving (Section 5.1, `main.tex:705–706`):
the product automaton `productT (replaceSFT A_P r) A liftOutput` recognizes the exact forward
image of `A.language` under single-occurrence replacement of `A_P.language` by `r`. -/
public theorem productT_replaceSFT_language {Q₁ Q₂ α : Type*} {A_P : SFA Q₁ α} {r : List α}
    (hnoIn : ∀ p σ q, (p, σ, q) ∈ A_P.trans → q ∉ A_P.init)
    {A : SFA Q₂ α} (hA : A.WellFormed) :
    (productT (replaceSFT A_P r) A liftOutput).language =
      { w' | ∃ w ∈ A.language, ReplaceMatch A_P.language r w w' } := by
  rw [productT_correct _ A liftOutput liftOutput_ok1 liftOutput_ok2 hA,
    outputL_replaceSFT hnoIn A]

/-! ## Concrete Verification of Figures 12–14 and Listing 1 (`/[0-9]+/` → `"NUM"`) -/

/-- ASCII digit test (`'0' ≤ c ≤ '9'`). -/
@[expose]
public def isAsciiDigit (c : Char) : Bool :=
  decide ('0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat)

/-- Pattern SFA for `/[0-9]+/` (Figure 12 left, `fig-snfa-pattern`). -/
public def digitsPatternSFA : SFA (Fin 2) Char where
  states := Set.univ
  init := {0}
  accept := {1}
  trans :=
    { (0, { c | isAsciiDigit c = true }, 1),
      (1, { c | isAsciiDigit c = true }, 1) }

/-- `digitsPatternSFA` is well-formed. -/
public theorem digitsPatternSFA_wellFormed : digitsPatternSFA.WellFormed :=
  ⟨Set.subset_univ _, Set.subset_univ _, fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _⟩

/-- The initial state `0` of `digitsPatternSFA` has no incoming transitions. -/
public theorem digitsPatternSFA_noIncomingInit :
    ∀ p σ q, (p, σ, q) ∈ digitsPatternSFA.trans → q ∉ digitsPatternSFA.init := by
  rintro p σ q (hEq | hEq) hinit
  · cases hEq; simp [digitsPatternSFA] at hinit
  · cases hEq; simp [digitsPatternSFA] at hinit

private theorem digitsPatternSFA_mtr_one {w : List Char} (h : ∀ c ∈ w, isAsciiDigit c = true) :
    digitsPatternSFA.toNAFinAcc.MTr 1 w 1 := by
  induction w with
  | nil => exact LTS.MTr.refl
  | cons c rest ih =>
    refine LTS.MTr.stepL ?_ (ih fun d hd ↦ h d (List.mem_cons_of_mem c hd))
    exact (digitsPatternSFA.toNAFinAcc_tr_iff 1 c 1).mpr
      ⟨{ d | isAsciiDigit d = true }, Or.inr rfl, h c List.mem_cons_self⟩

private theorem digitsPatternSFA_mtr_sound {p q : Fin 2} {w : List Char}
    (hrun : digitsPatternSFA.toNAFinAcc.MTr p w q) :
    (∀ c ∈ w, isAsciiDigit c = true) ∧ (p = 0 → q = 1 → w ≠ []) := by
  induction hrun with
  | refl =>
    exact ⟨fun _ hc ↦ (by cases hc), fun h0 h1 ↦ (by cases h0.symm.trans h1)⟩
  | @stepL s1 c s2 w s3 htr _ ih =>
    rw [SFA.toNAFinAcc_tr_iff] at htr
    rcases htr with ⟨σ, hmem, hc⟩
    have hcDig : isAsciiDigit c = true := by
      rcases hmem with hEq | hEq <;> cases hEq <;> exact hc
    refine ⟨fun d hd ↦ ?_, fun _ _ ↦ List.cons_ne_nil c w⟩
    rcases List.mem_cons.mp hd with rfl | hd'
    · exact hcDig
    · exact ih.1 d hd'

/-- Exact language of `digitsPatternSFA`: nonempty strings of ASCII digits `/[0-9]+/`. -/
public theorem digitsPatternSFA_language (w : List Char) :
    w ∈ digitsPatternSFA.language ↔ w ≠ [] ∧ ∀ c ∈ w, isAsciiDigit c = true := by
  rw [SFA.mem_language_iff]
  constructor
  · rintro ⟨p, hp, q, hq, hrun⟩
    simp only [digitsPatternSFA, Set.mem_singleton_iff] at hp hq
    rcases digitsPatternSFA_mtr_sound hrun with ⟨hdig, hne⟩
    exact ⟨hne hp hq, hdig⟩
  · rintro ⟨hne, hdig⟩
    cases w with
    | nil => exact False.elim (hne rfl)
    | cons c rest =>
      refine ⟨0, Set.mem_singleton 0, 1, Set.mem_singleton 1, ?_⟩
      refine LTS.MTr.stepL ?_
        (digitsPatternSFA_mtr_one fun d hd ↦ hdig d (List.mem_cons_of_mem c hd))
      exact (digitsPatternSFA.toNAFinAcc_tr_iff 0 c 1).mpr
        ⟨{ d | isAsciiDigit d = true }, Or.inl rfl, hdig c List.mem_cons_self⟩

/-- The replacement string `"NUM"` of Figure 13 (`fig-snfa-replacement`). -/
@[expose]
public def numString : List Char := "NUM".toList

/-- Verification of the ASCII codes `(78, 85, 77)` for `"NUM"` (Figure 13, `main.tex:631–633`). -/
public theorem numString_ascii : numString.map Char.toNat = [78, 85, 77] := by
  decide

/-- The complete replacement SFT for `replace(s, /[0-9]+/, "NUM")` (Figure 14,
`fig-rearranged-automata`). -/
public def numReplaceSFT :
    SFT (Fin 2 ⊕ Fin (numString.length + 1)) Char (ReplaceIdx numString.length) Char :=
  replaceSFT digitsPatternSFA numString

/-- Exact singleton SFA recognizing `{w}` for a constant word `w : List α`. -/
public def singletonSFA {α : Type*} (w : List α) : SFA (Fin (w.length + 1)) α where
  states := Set.univ
  init := {0}
  accept := {Fin.last w.length}
  trans := { t | ∃ i : Fin w.length, t = (i.castSucc, {w[i]}, i.succ) }

/-- `singletonSFA w` is always well-formed. -/
public theorem singletonSFA_wellFormed {α : Type*} (w : List α) :
    (singletonSFA w).WellFormed :=
  ⟨Set.subset_univ _, Set.subset_univ _, fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _⟩

private theorem singletonSFA_reach_from {α : Type*} (w : List α) :
    ∀ (k : ℕ) (hk : k ≤ w.length),
      (singletonSFA w).toNAFinAcc.MTr ⟨k, Nat.lt_succ_of_le hk⟩ (w.drop k) (Fin.last w.length) := by
  intro k hk
  induction hd : w.length - k generalizing k with
  | zero =>
    have hkeq : k = w.length := by omega
    subst hkeq
    simp [Fin.last]
  | succ m ih =>
    have hlt : k < w.length := by omega
    have hle1 : k + 1 ≤ w.length := hlt
    have hd' : w.length - (k + 1) = m := by omega
    rw [← List.getElem_cons_drop hlt]
    let idx : Fin w.length := ⟨k, hlt⟩
    refine LTS.MTr.stepL ?_ (ih (k + 1) hle1 hd')
    exact ((singletonSFA w).toNAFinAcc_tr_iff _ _ _).mpr
      ⟨{w[idx]}, ⟨idx, rfl⟩, Set.mem_singleton _⟩

private theorem singletonSFA_sound {α : Type*} (w : List α) {p : Fin (w.length + 1)} {u : List α}
    (hrun : (singletonSFA w).toNAFinAcc.MTr p u (Fin.last w.length)) :
    u = w.drop p.val := by
  generalize hdst : Fin.last w.length = q at hrun
  induction hrun with
  | refl =>
    subst hdst
    simp [Fin.last]
  | @stepL s1 a s2 u s3 htr _ ih =>
    rw [SFA.toNAFinAcc_tr_iff] at htr
    rcases htr with ⟨σ, ⟨i, hEq⟩, ha⟩
    injection hEq with hs1 hrest
    injection hrest with hσ hs2
    subst hs1; subst hσ; subst hs2
    have haeq : a = w[i] := Set.mem_singleton_iff.mp ha
    rw [haeq, ih hdst]
    exact List.getElem_cons_drop i.isLt

/-- `singletonSFA w` recognizes exactly `{w}`. -/
public theorem singletonSFA_language {α : Type*} (w : List α) :
    (singletonSFA w).language = {w} := by
  ext u
  rw [SFA.mem_language_iff]
  change (∃ p ∈ (singletonSFA w).init, ∃ q ∈ (singletonSFA w).accept,
    (singletonSFA w).toNAFinAcc.MTr p u q) ↔ u = w
  constructor
  · rintro ⟨p, hp, q, hq, hrun⟩
    simp only [singletonSFA, Set.mem_singleton_iff] at hp hq
    subst hp; subst hq
    simpa using singletonSFA_sound w hrun
  · rintro rfl
    exact ⟨0, Set.mem_singleton 0, Fin.last u.length, Set.mem_singleton _,
      by simpa using singletonSFA_reach_from u 0 (Nat.zero_le _)⟩

/-- **Verification of Listing 1 (`lst-smtlib-code`, `main.tex:720–735`) and Figure 14**:
on input `"2024,2025"`, the forward image `productT numReplaceSFT (singletonSFA "2024,2025")`
contains both `"2024,NUM"` (matching `"2025"`, the Listing 1 satisfiability witness) and
`"NUM,2025"` (matching `"2024"`). -/
public theorem listing1_sat_example :
    "2024,NUM".toList ∈
      (productT numReplaceSFT (singletonSFA "2024,2025".toList) liftOutput).language ∧
    "NUM,2025".toList ∈
      (productT numReplaceSFT (singletonSFA "2024,2025".toList) liftOutput).language := by
  rw [numReplaceSFT, productT_replaceSFT_language digitsPatternSFA_noIncomingInit
    (singletonSFA_wellFormed _), singletonSFA_language]
  constructor
  · refine ⟨"2024,2025".toList, Set.mem_singleton _, "2024,".toList, "2025".toList, [],
      by decide, ?_, by decide⟩
    rw [digitsPatternSFA_language]
    refine ⟨by decide, fun c hc ↦ ?_⟩
    have hc' : c = '2' ∨ c = '0' ∨ c = '2' ∨ c = '5' := by simpa using hc
    rcases hc' with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨"2024,2025".toList, Set.mem_singleton _, [], "2024".toList, ",2025".toList,
      by decide, ?_, by decide⟩
    rw [digitsPatternSFA_language]
    refine ⟨by decide, fun c hc ↦ ?_⟩
    have hc' : c = '2' ∨ c = '0' ∨ c = '2' ∨ c = '4' := by simpa using hc
    rcases hc' with rfl | rfl | rfl | rfl <;> decide

end Papers.arxiv_2504_07203
