module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basel Khouri, Yakir Vizel, "Revisiting
   DRUP-based Interpolants with CaDiCaL 2.0", arXiv:2501.02608,
   https://arxiv.org/abs/2501.02608. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Resolution.TreeLike
public import Papers.arxiv_2501_02608.UnitPropagation

/-!
# DRUP Validation, Backward Trimming, Forward Replay, and Proof Lowering (`arXiv:2501.02608`)

This module formalizes the DRUP clausal proof format (`main.tex:231-235`), forward DRUP
validation, backward proof trimming (`trim()`, `main.tex:333-344`) with UNSAT core extraction
(`main.tex:385-387`), forward proof replay (`replay()` / `ResolutionProofIterator`,
`main.tex:345-362`) with clause color-range tracking (`main.tex:308`), and lowering of DRUP
refutations to `Cslib.Logic.PL.CNF.Derivation` and `Cslib.Logic.PL.CNF.IsProof`.

## Main definitions

- `validateDRUPForward`, `validateDRUPRefutation`: computable forward DRUP validator
  (`main.tex:231`).
- `TrimResult`, `trimDRUP`, `IsValidCoreProof`: computable backward DRUP trimming (`trim()`) and
  trimmed deletion-free core proofs (`main.tex:333-344`).
- `ReplayStep`, `replayCore`, `computeReplayRanges`: computable forward replay (`replay()`,
  `main.tex:345-362`) and clause color range propagation (`main.tex:308`).

## Main results

- `mem_activeBefore_nil_iff`: exact characterization of `k`-active clauses matching `main.tex:233`.
- `validateDRUPForward_eq_true_iff`, `validateDRUPRefutation_eq_true_iff`: soundness and
  completeness of computable forward DRUP validation.
- `trimDRUP_coreOriginal_subset`, `trimDRUP_isValidCoreProof`, `trimDRUP_extracts_unsat_core`:
  correctness of backward trimming and UNSAT core extraction (`main.tex:333-344, 385-387`).
- `replayCore_topological`: topological reporting invariant of `replay()` /
  `ResolutionProofIterator` (`main.tex:361, 394`).
- `isDRUPRefutation_toDerivation`, `isDRUPRefutation_exists_isProof`,
  `isDRUPRefutation_not_satisfiable`, `isDRUPRefutation_exists_derivationWitness`: soundness of
  DRUP refutations, resolution proof extraction, and exact derivation witnesses.
-/

public section

namespace Papers.arxiv_2501_02608

open Cslib.Logic.PL

section ActiveClausesAndValidation

variable {V : Type*} [DecidableEq V]

/-- Exact characterization of membership in `activeBefore [] π k`, matching `main.tex:233`:
`{α_j | (j < k ∧ d_j = ⊥) ∧ (∀ j < i < k : α_i ≠ α_j)}`. -/
theorem mem_activeBefore_nil_iff {π : List (DRUPStep V)} {k : ℕ} (hk : k ≤ π.length)
    {c : Clause V} :
    c ∈ activeBefore [] π k ↔
      ∃ (j : ℕ) (hj : j < k),
        (π[j]'(Nat.lt_of_lt_of_le hj hk)).clause = c ∧
        (π[j]'(Nat.lt_of_lt_of_le hj hk)).deleted = false ∧
        ∀ (i : ℕ), j < i → ∀ (hik : i < k),
          (π[i]'(Nat.lt_of_lt_of_le hik hk)).clause ≠ c := by
  induction k with
  | zero =>
    simp [activeBefore_zero]
  | succ m ih =>
    have hm : m ≤ π.length := Nat.le_of_lt hk
    rw [activeBefore_succ [] π hk]
    cases hdel : (π[m]).deleted with
    | true =>
      rw [activeStep_of_deleted _ hdel]
      simp only [List.mem_filter, decide_eq_true_eq, ih hm]
      constructor
      · rintro ⟨⟨j, hj, hcj, hdj, hall⟩, hne⟩
        refine ⟨j, Nat.lt_succ_of_lt hj, hcj, hdj, fun i hji him ↦ ?_⟩
        by_cases hil : i < m
        · exact hall i hji hil
        · have hieq : i = m := by omega
          subst hieq
          exact Ne.symm hne
      · rintro ⟨j, hj, hcj, hdj, hall⟩
        by_cases hjm : j < m
        · refine ⟨⟨j, hjm, hcj, hdj, fun i hji him ↦ hall i hji (Nat.lt_succ_of_lt him)⟩, ?_⟩
          exact Ne.symm (hall m hjm (Nat.lt_succ_self m))
        · have hjeq : j = m := by omega
          subst hjeq
          exact absurd (hdel.symm.trans hdj) (by decide)
    | false =>
      rw [activeStep_of_added _ hdel]
      simp only [List.mem_cons, ih hm]
      constructor
      · rintro (rfl | ⟨j, hj, hcj, hdj, hall⟩)
        · exact ⟨m, Nat.lt_succ_self m, rfl, hdel, fun i hmi him ↦ by omega⟩
        · by_cases hcm : (π[m]).clause = c
          · exact ⟨m, Nat.lt_succ_self m, hcm, hdel, fun i hmi him ↦ by omega⟩
          · refine ⟨j, Nat.lt_succ_of_lt hj, hcj, hdj, fun i hji him ↦ ?_⟩
            by_cases hil : i < m
            · exact hall i hji hil
            · have hieq : i = m := by omega
              subst hieq
              exact hcm
      · rintro ⟨j, hj, hcj, hdj, hall⟩
        by_cases hjm : j < m
        · right
          exact ⟨j, hjm, hcj, hdj, fun i hji him ↦ hall i hji (Nat.lt_succ_of_lt him)⟩
        · have hjeq : j = m := by omega
          subst hjeq
          exact Or.inl hcj.symm

/-- Find the largest step index `j < k` where clause `c` was added (`deleted = false`). -/
@[expose] def lastAddBefore (π : List (DRUPStep V)) : ℕ → Clause V → Option ℕ
  | 0, _ => none
  | m + 1, c =>
    match π[m]? with
    | some s =>
      if s.clause = c && !s.deleted then some m else lastAddBefore π m c
    | none => lastAddBefore π m c

/-- Any index returned by `lastAddBefore π k c` is `< k` and adds `c`. -/
theorem lastAddBefore_eq_some {π : List (DRUPStep V)} {k j : ℕ} {c : Clause V}
    (h : lastAddBefore π k c = some j) :
    ∃ (hj : j < π.length), j < k ∧ (π[j]).clause = c ∧ (π[j]).deleted = false := by
  induction k with
  | zero => simp [lastAddBefore] at h
  | succ m ih =>
    unfold lastAddBefore at h
    cases hget : π[m]? with
    | none =>
      rw [hget] at h
      obtain ⟨hj, hjm, hc, hd⟩ := ih h
      exact ⟨hj, Nat.lt_succ_of_lt hjm, hc, hd⟩
    | some s =>
      rw [hget] at h
      dsimp only at h
      by_cases hcond : (s.clause = c && !s.deleted) = true
      · rw [hcond] at h
        simp only [↓reduceIte, Option.some.injEq] at h
        subst h
        have hlt : m < π.length := (List.getElem?_eq_some_iff.1 hget).1
        have hseq : π[m] = s := (List.getElem?_eq_some_iff.1 hget).2
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
        exact ⟨hlt, Nat.lt_succ_self m, hseq ▸ hcond.1, hseq ▸ hcond.2⟩
      · have hcf : (s.clause = c && !s.deleted) = false := Bool.eq_false_iff.2 hcond
        rw [hcf] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hj, hjm, hc, hd⟩ := ih h
        exact ⟨hj, Nat.lt_succ_of_lt hjm, hc, hd⟩

/-- If `c ∈ activeBefore G π k` and `lastAddBefore π k c = none`, then `c ∈ G`. -/
theorem mem_of_activeBefore_of_lastAddBefore_none {G : CNF V} {π : List (DRUPStep V)}
    {k : ℕ} (hk : k ≤ π.length) {c : Clause V}
    (hact : c ∈ activeBefore G π k) (hnone : lastAddBefore π k c = none) : c ∈ G := by
  induction k with
  | zero => simpa [activeBefore_zero] using hact
  | succ m ih =>
    have hm : m ≤ π.length := Nat.le_of_lt hk
    rw [activeBefore_succ G π hk] at hact
    unfold lastAddBefore at hnone
    rw [List.getElem?_eq_getElem hk] at hnone
    cases hdel : (π[m]).deleted with
    | true =>
      rw [activeStep_of_deleted _ hdel] at hact
      simp only [List.mem_filter, decide_eq_true_eq] at hact
      simp only [hdel, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hnone
      exact ih hm hact.1 hnone
    | false =>
      rw [activeStep_of_added _ hdel] at hact
      simp only [List.mem_cons] at hact
      simp only [hdel, Bool.not_false, Bool.and_true] at hnone
      by_cases hceq : (π[m]).clause = c
      · simp [hceq] at hnone
      · simp only [decide_eq_false hceq, Bool.false_eq_true, ↓reduceIte] at hnone
        rcases hact with rfl | hact'
        · exact absurd rfl hceq
        · exact ih hm hact' hnone

/-- Computable forward DRUP validator helper (`main.tex:231`). -/
@[expose] def validateDRUPForwardAux (G active : CNF V) : List (DRUPStep V) → Bool
  | [] => true
  | s :: rest =>
    (if s.deleted then true else decide (s.clause ∈ G) || checkRUP active s.clause) &&
      validateDRUPForwardAux G (activeStep active s) rest

/-- Computable forward DRUP validator (`main.tex:231`). -/
@[expose] def validateDRUPForward (G : CNF V) (π : List (DRUPStep V)) : Bool :=
  validateDRUPForwardAux G G π

/-- Computable forward validator for complete DRUP refutations ending in `(□, ⊥)`. -/
@[expose] def validateDRUPRefutation (G : CNF V) (π : List (DRUPStep V)) : Bool :=
  validateDRUPForward G π && decide (π.getLast? = some ⟨[], false⟩)

private theorem validateDRUPForwardAux_eq_true_iff (G active : CNF V) (π : List (DRUPStep V)) :
    validateDRUPForwardAux G active π = true ↔
      ∀ (k : ℕ) (hk : k < π.length), (π[k]).deleted = false →
        (π[k]).clause ∈ G ∨ HasRUP ((π.take k).foldl activeStep active) (π[k]).clause := by
  induction π generalizing active with
  | nil =>
    simp [validateDRUPForwardAux]
  | cons s rest ih =>
    simp only [validateDRUPForwardAux, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hhead, htail⟩ k hk hdel
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero] at hdel ⊢
        simp only [hdel, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
          checkRUP_eq_true_iff] at hhead
        simpa [List.take] using hhead
      | succ k' =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
        simp only [List.getElem_cons_succ] at hdel ⊢
        simpa [List.take, List.foldl_cons] using htail k' hk hdel
    · intro h
      refine ⟨?_, ?_⟩
      · cases hs : s.deleted with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
            checkRUP_eq_true_iff]
          simpa [List.take] using h 0 (Nat.zero_lt_succ _) hs
      · intro k hk hdel
        simpa [List.take, List.foldl_cons] using h (k + 1) (Nat.succ_lt_succ hk) hdel

/-- Soundness and completeness of `validateDRUPForward` (`main.tex:231`). -/
theorem validateDRUPForward_eq_true_iff {G : CNF V} {π : List (DRUPStep V)} :
    validateDRUPForward G π = true ↔ IsValidDRUP G π := by
  rw [validateDRUPForward, isValidDRUP_iff]
  exact validateDRUPForwardAux_eq_true_iff G G π

/-- Soundness and completeness of `validateDRUPRefutation`. -/
theorem validateDRUPRefutation_eq_true_iff {G : CNF V} {π : List (DRUPStep V)} :
    validateDRUPRefutation G π = true ↔ IsDRUPRefutation G π := by
  rw [validateDRUPRefutation, Bool.and_eq_true, decide_eq_true_eq,
    validateDRUPForward_eq_true_iff, isDRUPRefutation_iff]

end ActiveClausesAndValidation

section SubsumptionLowering

variable {V : Type*} [DecidableEq V]

/-- Construct a `CNF.Derivation` of `resolveOn c₁ c₂ l` from derivations of `c₁` and `c₂`. -/
def derivationResolveOn {φ : CNF V} {c₁ c₂ : Clause V} {l : Literal V}
    (d₁ : φ.Derivation c₁) (d₂ : φ.Derivation c₂) (hl₁ : l ∈ c₁) (hl₂ : l.negate ∈ c₂) :
    φ.Derivation (resolveOn c₁ c₂ l) := by
  rcases l with ⟨v, b⟩
  cases b
  · rw [resolveOn_false]
    exact CNF.Derivation.resolvent v d₂ d₁ hl₂ hl₁
  · rw [resolveOn_true]
    exact CNF.Derivation.resolvent v d₁ d₂ hl₁ hl₂

/-- Lift a resolution step `resolveOn c₁ c₂ l` to subclauses `c₁' ⊆ c₁`, `c₂' ⊆ c₂`, producing a
derived clause `c' ⊆ resolveOn c₁ c₂ l`. -/
def liftResolveOn {φ : CNF V} {c₁ c₂ c₁' c₂' : Clause V} (l : Literal V)
    (d₁ : φ.Derivation c₁') (d₂ : φ.Derivation c₂')
    (h₁ : Subsumes c₁' c₁) (h₂ : Subsumes c₂' c₂) :
    Σ' (c' : Clause V), φ.Derivation c' ×' PLift (Subsumes c' (resolveOn c₁ c₂ l)) :=
  if hl₁ : l ∈ c₁' then
    if hl₂ : l.negate ∈ c₂' then
      ⟨resolveOn c₁' c₂' l, derivationResolveOn d₁ d₂ hl₁ hl₂, ⟨by
        rw [subsumes_iff]
        intro m hm
        rcases mem_resolveOn.1 hm with ⟨hm₁, hne⟩ | ⟨hm₂, hne⟩
        · exact mem_resolveOn.2 (Or.inl ⟨subsumes_iff.1 h₁ m hm₁, hne⟩)
        · exact mem_resolveOn.2 (Or.inr ⟨subsumes_iff.1 h₂ m hm₂, hne⟩)⟩⟩
    else
      ⟨c₂', d₂, ⟨by
        rw [subsumes_iff]
        intro m hm
        exact mem_resolveOn.2 (Or.inr ⟨subsumes_iff.1 h₂ m hm, fun hmeq ↦ hl₂ (hmeq ▸ hm)⟩)⟩⟩
  else
    ⟨c₁', d₁, ⟨by
      rw [subsumes_iff]
      intro m hm
      exact mem_resolveOn.2 (Or.inl ⟨subsumes_iff.1 h₁ m hm, fun hmeq ↦ hl₁ (hmeq ▸ hm)⟩)⟩⟩

/-- Lift a full `ChainResolves` step whose premises are subsumed by derived clauses of `φ` into a
`φ.Derivation` of a subclause of the chain resolvent. -/
theorem exists_derivation_of_chainResolves {φ : CNF V} {chain : List (Clause V)} {pivots : List V}
    {α : Clause V} (hcr : ChainResolves chain pivots α)
    (hprem : ∀ c ∈ chain, ∃ c', Nonempty (φ.Derivation c') ∧ Subsumes c' c) :
    ∃ α', Nonempty (φ.Derivation α') ∧ Subsumes α' α := by
  induction hcr with
  | single c => exact hprem c List.mem_cons_self
  | @step c₀ c₁ cs x b xs α _ _ _ _ ih =>
    obtain ⟨c₀', ⟨d₀⟩, hsub₀⟩ := hprem c₀ List.mem_cons_self
    obtain ⟨c₁', ⟨d₁⟩, hsub₁⟩ := hprem c₁ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨r', dr', ⟨hsubr⟩⟩ := liftResolveOn (x, b) d₀ d₁ hsub₀ hsub₁
    apply ih
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd'
    · exact ⟨r', ⟨dr'⟩, hsubr⟩
    · exact hprem d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd'))

omit [DecidableEq V] in
/-- Under a consistent trail, every falsified clause is non-tautological. -/
theorem nonTaut_of_isFalsifiedClause {τ : List (Literal V)} (hcons : IsConsistentTrail τ)
    {d : Clause V} (hf : IsFalsifiedClause τ d) : NonTaut d := by
  rw [nonTaut_iff]
  intro l hl hneg
  have h1 : l.negate ∈ τ := isFalsifiedClause_iff.1 hf l hl
  have h2 : l ∈ τ := by
    have := isFalsifiedClause_iff.1 hf l.negate hneg
    rwa [negate_negate] at this
  exact isConsistentTrail_iff.1 hcons l h2 h1

omit [DecidableEq V] in
/-- Under a consistent trail, every reason clause firing in `UPReasonTrace` is non-tautological. -/
theorem UPReasonTrace.nonTaut_reason {G : CNF V} {τ₀ : List (Literal V)}
    {steps : List (Literal V × Clause V)}
    (htrace : UPReasonTrace G τ₀ steps) (hcons : IsConsistentTrail τ₀) :
    ∀ p ∈ steps, NonTaut p.2 := by
  induction htrace with
  | nil => intro p hp; simp at hp
  | @cons steps' l reason htr _ hl hfresh hfalse ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp'
    · rw [nonTaut_iff]
      intro m hm hneg
      have htrcons := htr.consistent hcons
      have ⟨hn1, hn2⟩ := not_mem_and_negate_of_fst_not_mem hfresh
      by_cases hml : m = l
      · subst hml
        have hne : m.negate ≠ m := by
          rcases m with ⟨v, b⟩
          cases b <;> simp [Std.Sat.Literal.negate]
        have hmem := hfalse m.negate hneg hne
        rw [negate_negate] at hmem
        exact hn1 hmem
      · by_cases hnl : m.negate = l
        · have hmem := hfalse m hm hml
          exact hn1 (hnl ▸ hmem)
        · have h1 := hfalse m hm hml
          have h2 := hfalse m.negate hneg hnl
          rw [negate_negate] at h2
          exact isConsistentTrail_iff.1 htrcons m h2 h1
    · exact ih p hp'

/-- Any `NonTaut` clause with `HasRUP G c` yields a `φ.Derivation` of a subclause `c' ⊆ c`
whenever every non-tautological clause of `G` is subsumed by a derived clause of `φ`. -/
theorem exists_derivation_of_hasRUP {φ G : CNF V} {c : Clause V}
    (hnt : NonTaut c) (hrup : HasRUP G c)
    (hG : ∀ d ∈ G, NonTaut d → ∃ d', Nonempty (φ.Derivation d') ∧ Subsumes d' d) :
    ∃ c', Nonempty (φ.Derivation c') ∧ Subsumes c' c := by
  have hcons : IsConsistentTrail (c.map Std.Sat.Literal.negate) :=
    isConsistentTrail_map_negate_iff.2 hnt
  have hsome := (runUPWithStrategy_isSome_iff standardUnitStrategy hcons).2 (hasRUP_iff.1 hrup)
  obtain ⟨⟨steps, d_conf⟩, hrun⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨htrace, hdG, hfd⟩ := runUPWithStrategy_spec hrun
  obtain ⟨hcs, _, hcr, hf0⟩ := analyzeConflictTail_spec htrace hfd
  have hsub_res : Subsumes (analyzeConflictTail steps d_conf).2.2 c := by
    rw [subsumes_iff]
    intro l hl
    have hneg := isFalsifiedClause_iff.1 hf0 l hl
    rw [List.mem_map] at hneg
    obtain ⟨m, hm, heq⟩ := hneg
    have : l = m := by
      calc l = l.negate.negate := (negate_negate l).symm
        _ = m.negate.negate := congrArg Std.Sat.Literal.negate heq.symm
        _ = m := negate_negate m
    exact this ▸ hm
  have hchain : ∀ d ∈ d_conf :: (analyzeConflictTail steps d_conf).1,
      ∃ d', Nonempty (φ.Derivation d') ∧ Subsumes d' d := by
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd'
    · exact hG d hdG (nonTaut_of_isFalsifiedClause (htrace.consistent hcons) hfd)
    · have hm := hcs d hd'
      rw [List.mem_map] at hm
      obtain ⟨p, hp, rfl⟩ := hm
      exact hG p.2 (htrace.reason_mem p hp) (htrace.nonTaut_reason hcons p hp)
  obtain ⟨c', hd', hsub'⟩ := exists_derivation_of_chainResolves hcr hchain
  exact ⟨c', hd', subsumes_trans hsub' hsub_res⟩

end SubsumptionLowering

section BackwardTrimming

variable {V : Type*} [DecidableEq V]

/-- Result of backward DRUP trimming (`trim()`, `main.tex:333-344`): sorted core step indices in
forward order and the extracted original UNSAT core `coreOriginal ⊆ G`. -/
structure TrimResult (V : Type*) where
  /-- Step indices of `π` marked as `core`, in strictly increasing order. -/
  coreIndices : List ℕ
  /-- Original clauses of `G` participating in the core proof (`UNSAT core`). -/
  coreOriginal : CNF V

/-- The forward list of core clauses selected by `res` from DRUP proof `π`. -/
@[expose] def TrimResult.trimmedClauses (res : TrimResult V) (π : List (DRUPStep V)) :
    List (Clause V) :=
  res.coreIndices.filterMap (fun i ↦ (π[i]?).map DRUPStep.clause)

/-- A deletion-free trimmed core proof over `coreOrig` (`main.tex:337-344`): every clause is
either original in `coreOrig`, tautological, or RUP from `coreOrig` and strictly earlier core
clauses, ending in `[]`. -/
def IsValidCoreProof (coreOrig : CNF V) (coreClauses : List (Clause V)) : Prop :=
  coreClauses.getLast? = some [] ∧
  ∀ (k : ℕ) (hk : k < coreClauses.length),
    coreClauses[k] ∈ coreOrig ∨ ¬ NonTaut coreClauses[k] ∨
      HasRUP (coreOrig ++ coreClauses.take k) coreClauses[k]

omit [DecidableEq V] in
/-- Characterization of `IsValidCoreProof`. -/
theorem isValidCoreProof_iff {coreOrig : CNF V} {coreClauses : List (Clause V)} :
    IsValidCoreProof coreOrig coreClauses ↔
      coreClauses.getLast? = some [] ∧
      ∀ (k : ℕ) (hk : k < coreClauses.length),
        coreClauses[k] ∈ coreOrig ∨ ¬ NonTaut coreClauses[k] ∨
          HasRUP (coreOrig ++ coreClauses.take k) coreClauses[k] :=
  Iff.rfl

private def markChainClauses (π : List (DRUPStep V)) (k : ℕ) :
    List (Clause V) → List ℕ → CNF V → List ℕ × CNF V
  | [], marked, orig => (marked, orig)
  | d :: ds, marked, orig =>
    match lastAddBefore π k d with
    | some j => markChainClauses π k ds (j :: marked) orig
    | none => markChainClauses π k ds marked (d :: orig)

private theorem markChainClauses_spec {G : CNF V} {π : List (DRUPStep V)} {k : ℕ}
    (hk : k ≤ π.length) (ds : List (Clause V)) (hds : ∀ d ∈ ds, d ∈ activeBefore G π k)
    (marked : List ℕ) (orig : CNF V) :
    let res := markChainClauses π k ds marked orig
    marked ⊆ res.1 ∧ orig ⊆ res.2 ∧
    (∀ j ∈ res.1, j ∈ marked ∨ (∃ (hj : j < π.length), j < k ∧ (π[j]).deleted = false)) ∧
    (∀ c ∈ res.2, c ∈ orig ∨ c ∈ G) ∧
    (∀ d ∈ ds, d ∈ res.2 ∨ ∃ (j : ℕ) (hj : j < π.length),
      j ∈ res.1 ∧ j < k ∧ (π[j]).clause = d) := by
  induction ds generalizing marked orig with
  | nil =>
    exact ⟨List.Subset.refl _, List.Subset.refl _, fun _ h ↦ Or.inl h, fun _ h ↦ Or.inl h,
      fun _ h ↦ absurd h List.not_mem_nil⟩
  | cons d rest ih =>
    have hd : d ∈ activeBefore G π k := hds d List.mem_cons_self
    have hrest : ∀ e ∈ rest, e ∈ activeBefore G π k := fun e he ↦
      hds e (List.mem_cons_of_mem _ he)
    unfold markChainClauses
    cases hlast : lastAddBefore π k d with
    | some j =>
      obtain ⟨hjlt, hjk, hcj, hdj⟩ := lastAddBefore_eq_some hlast
      obtain ⟨hmsub, hosub, hmnew, honew, hcov⟩ := ih hrest (j :: marked) orig
      refine ⟨fun x hx ↦ hmsub (List.mem_cons_of_mem _ hx), hosub, ?_, honew, ?_⟩
      · intro x hx
        rcases hmnew x hx with hx' | hx'
        · rcases List.mem_cons.1 hx' with rfl | hx''
          · exact Or.inr ⟨hjlt, hjk, hdj⟩
          · exact Or.inl hx''
        · exact Or.inr hx'
      · intro e he
        rcases List.mem_cons.1 he with rfl | he'
        · exact Or.inr ⟨j, hjlt, hmsub List.mem_cons_self, hjk, hcj⟩
        · exact hcov e he'
    | none =>
      have hdG : d ∈ G := mem_of_activeBefore_of_lastAddBefore_none hk hd hlast
      obtain ⟨hmsub, hosub, hmnew, honew, hcov⟩ := ih hrest marked (d :: orig)
      refine ⟨hmsub, fun x hx ↦ hosub (List.mem_cons_of_mem _ hx), hmnew, ?_, ?_⟩
      · intro c hc
        rcases honew c hc with hc' | hc'
        · rcases List.mem_cons.1 hc' with rfl | hc''
          · exact Or.inr hdG
          · exact Or.inl hc''
        · exact Or.inr hc'
      · intro e he
        rcases List.mem_cons.1 he with rfl | he'
        · exact Or.inl (hosub List.mem_cons_self)
        · exact hcov e he'

private def trimAux (strat : UnitSelectionStrategy V) (G : CNF V) (π : List (DRUPStep V)) :
    ℕ → List ℕ → CNF V → List ℕ × CNF V
  | 0, marked, orig => (marked, orig)
  | m + 1, marked, orig =>
    match π[m]? with
    | none => trimAux strat G π m marked orig
    | some s =>
      if m ∈ marked && !s.deleted then
        if s.clause ∈ G then
          trimAux strat G π m marked (s.clause :: orig)
        else if isNonTautBool s.clause then
          match runUPWithStrategy strat (activeBefore G π m)
              (s.clause.map Std.Sat.Literal.negate) with
          | some (steps, d_conf) =>
            let tail := (analyzeConflictTail steps d_conf).1
            let next := markChainClauses π m (d_conf :: tail) marked orig
            trimAux strat G π m next.1 next.2
          | none => trimAux strat G π m marked orig
        else
          trimAux strat G π m marked orig
      else
        trimAux strat G π m marked orig

/-- **Computable backward DRUP trimming (`trim()`, `main.tex:333-344`)**: traverses the DRUP proof
stack backwards from the final empty clause, running `RUP()` / `analyze_core()` on each marked
derived clause and marking its resolution chain as `core`, returning the sorted core indices and
the extracted original UNSAT core `coreOriginal`. -/
def trimDRUP (strat : UnitSelectionStrategy V) (G : CNF V) (π : List (DRUPStep V)) :
    TrimResult V :=
  match π.length with
  | 0 => ⟨[], []⟩
  | n + 1 =>
    let res := trimAux strat G π (n + 1) [n] []
    ⟨(List.range (n + 1)).filter (fun i ↦ decide (i ∈ res.1)), res.2⟩

private def TrimInv (G : CNF V) (π : List (DRUPStep V)) (k : ℕ) (marked : List ℕ)
    (orig : CNF V) : Prop :=
  orig ⊆ G ∧
  (∀ i ∈ marked, ∃ (hi : i < π.length), (π[i]).deleted = false) ∧
  (∀ (i : ℕ) (hi : i < π.length), i ∈ marked → k ≤ i →
    (π[i]).clause ∈ orig ∨ ¬ NonTaut (π[i]).clause ∨
      HasRUP (orig ++ (marked.filter (fun j ↦ decide (j < i))).filterMap
        (fun j ↦ (π[j]?).map DRUPStep.clause)) (π[i]).clause)

private theorem trimAux_preserves_inv {strat : UnitSelectionStrategy V} {G : CNF V}
    {π : List (DRUPStep V)} (hvalid : IsValidDRUP G π) :
    ∀ (k : ℕ) (_ : k ≤ π.length) (marked : List ℕ) (orig : CNF V),
      TrimInv G π k marked orig →
      let res := trimAux strat G π k marked orig
      marked ⊆ res.1 ∧ TrimInv G π 0 res.1 res.2 := by
  intro k
  induction k with
  | zero =>
    intro _ marked orig hinv
    exact ⟨List.Subset.refl _, hinv⟩
  | succ m ih =>
    intro hmk marked orig hinv
    have hmlt : m < π.length := hmk
    have hmle : m ≤ π.length := Nat.le_of_lt hmk
    unfold trimAux
    rw [List.getElem?_eq_getElem hmlt]
    dsimp only
    obtain ⟨horigG, hmarkValid, hmarkStep⟩ := hinv
    have hstep_pass : ∀ (marked' : List ℕ) (orig' : CNF V),
        marked ⊆ marked' → orig ⊆ orig' →
        (∀ j ∈ marked', j ∈ marked ∨ (∃ (hj : j < π.length), j < m ∧ (π[j]).deleted = false)) →
        (∀ c ∈ orig', c ∈ orig ∨ c ∈ G) →
        (m ∈ marked' → (π[m]).clause ∈ orig' ∨ ¬ NonTaut (π[m]).clause ∨
          HasRUP (orig' ++ (marked'.filter (fun j ↦ decide (j < m))).filterMap
            (fun j ↦ (π[j]?).map DRUPStep.clause)) (π[m]).clause) →
        marked ⊆ (trimAux strat G π m marked' orig').1 ∧
          TrimInv G π 0 (trimAux strat G π m marked' orig').1
            (trimAux strat G π m marked' orig').2 := by
      intro marked' orig' hmsub hosub hmnew honew hm_ok
      have hinv' : TrimInv G π m marked' orig' := by
        refine ⟨fun c hc ↦ (honew c hc).elim (fun h ↦ horigG h) id, ?_, ?_⟩
        · intro j hj
          rcases hmnew j hj with hjm | ⟨hjlt, _, hdj⟩
          · exact hmarkValid j hjm
          · exact ⟨hjlt, hdj⟩
        · intro i hi him hmi
          by_cases heq : i = m
          · subst heq
            exact hm_ok him
          · have hge : m + 1 ≤ i := by omega
            have him_old : i ∈ marked := by
              rcases hmnew i him with h | ⟨_, hlt, _⟩
              · exact h
              · omega
            rcases hmarkStep i hi him_old hge with hor | hnt | hrup
            · exact Or.inl (hosub hor)
            · exact Or.inr (Or.inl hnt)
            · refine Or.inr (Or.inr (hrup.mono ?_))
              intro c hc
              rcases List.mem_append.1 hc with hc1 | hc2
              · exact List.mem_append_left _ (hosub hc1)
              · apply List.mem_append_right
                rw [List.mem_filterMap] at hc2 ⊢
                obtain ⟨j, hjf, hjc⟩ := hc2
                rw [List.mem_filter] at hjf
                exact ⟨j, List.mem_filter.2 ⟨hmsub hjf.1, hjf.2⟩, hjc⟩
      obtain ⟨hsub2, hinv0⟩ := ih hmle marked' orig' hinv'
      exact ⟨List.Subset.trans hmsub hsub2, hinv0⟩
    by_cases hcond : (m ∈ marked && !(π[m]).deleted) = true
    · rw [hcond]
      simp only [↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      by_cases hmG : (π[m]).clause ∈ G
      · simp only [hmG, ↓reduceIte]
        apply hstep_pass marked ((π[m]).clause :: orig) (List.Subset.refl _)
          (fun _ hx ↦ List.mem_cons_of_mem _ hx) (fun _ hx ↦ Or.inl hx)
          (fun c hc ↦ (List.mem_cons.1 hc).elim (fun heq ↦ Or.inr (heq ▸ hmG)) Or.inl)
          (fun _ ↦ Or.inl List.mem_cons_self)
      · simp only [hmG, ↓reduceIte]
        cases hntb : isNonTautBool (π[m]).clause with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply hstep_pass marked orig (List.Subset.refl _) (List.Subset.refl _)
            (fun _ hx ↦ Or.inl hx) (fun _ hx ↦ Or.inl hx)
          intro _
          refine Or.inr (Or.inl (fun hnt ↦ ?_))
          exact Bool.noConfusion (hntb.symm.trans (isNonTautBool_eq_true_iff.2 hnt))
        | true =>
          simp only [↓reduceIte]
          have hnt : NonTaut (π[m]).clause := isNonTautBool_eq_true_iff.1 hntb
          have hrup_m : HasRUP (activeBefore G π m) (π[m]).clause := by
            rcases isValidDRUP_iff.1 hvalid m hmlt hcond.2 with hmem | hrup
            · exact absurd hmem hmG
            · exact hrup
          have hcons : IsConsistentTrail ((π[m]).clause.map Std.Sat.Literal.negate) :=
            isConsistentTrail_map_negate_iff.2 hnt
          have hsome := (runUPWithStrategy_isSome_iff strat hcons).2 (hasRUP_iff.1 hrup_m)
          obtain ⟨⟨steps, d_conf⟩, hrun⟩ := Option.isSome_iff_exists.1 hsome
          rw [hrun]
          obtain ⟨htrace, hdact, hfd⟩ := runUPWithStrategy_spec hrun
          obtain ⟨hcs, _, hcr, hf0⟩ := analyzeConflictTail_spec htrace hfd
          have hchain_act : ∀ d ∈ d_conf :: (analyzeConflictTail steps d_conf).1,
              d ∈ activeBefore G π m := by
            intro d hd
            rcases List.mem_cons.1 hd with rfl | hd'
            · exact hdact
            · have hm := hcs d hd'
              rw [List.mem_map] at hm
              obtain ⟨p, hp, rfl⟩ := hm
              exact htrace.reason_mem p hp
          obtain ⟨hmsub, hosub, hmnew, honew, hcov⟩ :=
            markChainClauses_spec hmle (d_conf :: (analyzeConflictTail steps d_conf).1)
              hchain_act marked orig
          apply hstep_pass _ _ hmsub hosub hmnew honew
          intro _
          right; right
          rw [rup_iff_derivesTVR hnt, derivesTVR_iff]
          refine ⟨(analyzeConflictTail steps d_conf).2.2,
            derivesTVRExact_iff.2 ⟨d_conf :: (analyzeConflictTail steps d_conf).1,
              (analyzeConflictTail steps d_conf).2.1, ?_, hcr⟩, subsumes_iff.2 ?_⟩
          · intro d hd
            rcases hcov d hd with hor | ⟨j, hjlt, hjm, hjm_lt, hcj⟩
            · exact List.mem_append_left _ hor
            · apply List.mem_append_right
              rw [List.mem_filterMap]
              exact ⟨j, List.mem_filter.2 ⟨hjm, decide_eq_true hjm_lt⟩,
                by simp [List.getElem?_eq_getElem hjlt, hcj]⟩
          · intro l hl
            have hneg := isFalsifiedClause_iff.1 hf0 l hl
            rw [List.mem_map] at hneg
            obtain ⟨k', hk', heq⟩ := hneg
            have : l = k' := by
              calc l = l.negate.negate := (negate_negate l).symm
                _ = k'.negate.negate := congrArg Std.Sat.Literal.negate heq.symm
                _ = k' := negate_negate k'
            exact this ▸ hk'
    · have hcf : (m ∈ marked && !(π[m]).deleted) = false := Bool.eq_false_iff.2 hcond
      rw [hcf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply hstep_pass marked orig (List.Subset.refl _) (List.Subset.refl _)
        (fun _ hx ↦ Or.inl hx) (fun _ hx ↦ Or.inl hx)
      intro hmm
      exfalso
      obtain ⟨_, hdel⟩ := hmarkValid m hmm
      apply hcond
      simp [hmm, hdel]

/-- **Original-core inclusion (`main.tex:380, 385`)**: every original clause extracted by `trimDRUP`
belongs to `G`. -/
theorem trimDRUP_coreOriginal_subset (strat : UnitSelectionStrategy V) {G : CNF V}
    {π : List (DRUPStep V)} (href : IsDRUPRefutation G π) :
    (trimDRUP strat G π).coreOriginal ⊆ G := by
  obtain ⟨hvalid, hlast⟩ := isDRUPRefutation_iff.1 href
  cases hlen : π.length with
  | zero =>
    have hnil : π = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp at hlast
  | succ n =>
    unfold trimDRUP
    rw [hlen]
    have hlast_eq : π[n]'(by omega) = ⟨[], false⟩ := by
      have := List.getLast?_eq_some_iff.1 hlast
      obtain ⟨xs, hxs⟩ := this
      have hlen' : xs.length = n := by
        have := congrArg List.length hxs
        simp [hlen] at this
        omega
      have : π[n]'(by omega) = (xs ++ [⟨[], false⟩])[xs.length]'(by simp) := by
        simp [hxs, hlen']
      simpa using this
    have hinit : TrimInv G π (n + 1) [n] [] := by
      refine ⟨List.nil_subset G, ?_, ?_⟩
      · intro i hi
        rw [List.mem_singleton] at hi
        subst hi
        exact ⟨by omega, by simp [hlast_eq]⟩
      · intro i hi _ hge
        omega
    exact (trimAux_preserves_inv (strat := strat) hvalid (n + 1) (by omega) [n] [] hinit).2.1

/-- **Correctness of backward trimming (`trim()`, `main.tex:333-344`)**: on any valid DRUP
refutation `π` of `G`, `trimDRUP` produces a valid deletion-free core proof of `[]` from
`coreOriginal`. -/
theorem trimDRUP_isValidCoreProof (strat : UnitSelectionStrategy V) {G : CNF V}
    {π : List (DRUPStep V)} (href : IsDRUPRefutation G π) :
    IsValidCoreProof (trimDRUP strat G π).coreOriginal
      ((trimDRUP strat G π).trimmedClauses π) := by
  obtain ⟨hvalid, hlast⟩ := isDRUPRefutation_iff.1 href
  cases hlen : π.length with
  | zero =>
    have hnil : π = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp at hlast
  | succ n =>
    have hlast_eq : π[n]'(by omega) = ⟨[], false⟩ := by
      obtain ⟨xs, hxs⟩ := List.getLast?_eq_some_iff.1 hlast
      have hlen' : xs.length = n := by
        have := congrArg List.length hxs
        simp [hlen] at this
        omega
      have : π[n]'(by omega) = (xs ++ [⟨[], false⟩])[xs.length]'(by simp) := by
        simp [hxs, hlen']
      simpa using this
    have hinit : TrimInv G π (n + 1) [n] [] := by
      refine ⟨List.nil_subset G, ?_, ?_⟩
      · intro i hi
        rw [List.mem_singleton] at hi
        subst hi
        exact ⟨by omega, by simp [hlast_eq]⟩
      · intro i hi _ hge
        omega
    obtain ⟨hsub_n, ⟨_, hmarkValid, hmarkStep⟩⟩ :=
      trimAux_preserves_inv (strat := strat) hvalid (n + 1) (by omega) [n] [] hinit
    set res := trimAux strat G π (n + 1) [n] []
    set idxs := (List.range (n + 1)).filter (fun i ↦ decide (i ∈ res.1))
    have htrim_eq : (trimDRUP strat G π).coreOriginal = res.2 ∧
        (trimDRUP strat G π).coreIndices = idxs := by
      simp [trimDRUP, hlen, res, idxs]
    have hne_n : n ∈ res.1 := hsub_n List.mem_cons_self
    have hidxs_lt : ∀ i ∈ idxs, i < π.length := by
      intro i hi
      rw [List.mem_filter, List.mem_range] at hi
      omega
    have hidxs_sorted : idxs.Pairwise (· < ·) :=
      List.pairwise_lt_range.filter _
    have hclauses_eq : (trimDRUP strat G π).trimmedClauses π =
        idxs.map (fun i ↦ (π[i]?).map DRUPStep.clause |>.getD []) := by
      rw [TrimResult.trimmedClauses, htrim_eq.2]
      have : ∀ l : List ℕ, (∀ i ∈ l, i < π.length) →
          l.filterMap (fun i ↦ (π[i]?).map DRUPStep.clause) =
          l.map (fun i ↦ ((π[i]?).map DRUPStep.clause).getD []) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a as iha =>
          have ha : a < π.length := hl a List.mem_cons_self
          simp only [List.filterMap_cons, List.getElem?_eq_getElem ha, Option.map_some,
            List.map_cons, Option.getD_some]
          rw [iha (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))]
      exact this idxs hidxs_lt
    have hclauses_len : ((trimDRUP strat G π).trimmedClauses π).length = idxs.length := by
      rw [hclauses_eq, List.length_map]
    have hclauses_get : ∀ (k : ℕ) (hk : k < idxs.length),
        ((trimDRUP strat G π).trimmedClauses π)[k]'(by omega) =
          (π[idxs[k]]'(hidxs_lt _ (List.getElem_mem hk))).clause := by
      intro k hk
      have hilt : idxs[k] < π.length := hidxs_lt _ (List.getElem_mem hk)
      simp only [hclauses_eq, List.getElem_map, List.getElem?_eq_getElem hilt,
        Option.map_some, Option.getD_some]
    rw [isValidCoreProof_iff, htrim_eq.1]
    constructor
    · have hidxs_last : idxs.getLast? = some n := by
        have hsplit : List.range (n + 1) = List.range n ++ [n] := List.range_succ
        have : idxs = (List.range n).filter (fun i ↦ decide (i ∈ res.1)) ++ [n] := by
          simp [idxs, hsplit, List.filter_append, hne_n]
        rw [this, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rfl
      rw [hclauses_eq, List.getLast?_map, hidxs_last]
      simp [List.getElem?_eq_getElem (by omega : n < π.length), hlast_eq]
    · intro k hk
      have hk' : k < idxs.length := by omega
      have hidx_mem : idxs[k] ∈ idxs := List.getElem_mem hk'
      have hidx_lt : idxs[k] < π.length := hidxs_lt _ hidx_mem
      have hidx_res : idxs[k] ∈ res.1 := by
        rw [List.mem_filter] at hidx_mem
        exact of_decide_eq_true hidx_mem.2
      rw [hclauses_get k hk']
      rcases hmarkStep idxs[k] hidx_lt hidx_res (Nat.zero_le _) with hor | hnt | hrup
      · exact Or.inl hor
      · exact Or.inr (Or.inl hnt)
      · right; right
        refine hrup.mono ?_
        intro c hc
        rcases List.mem_append.1 hc with hc1 | hc2
        · exact List.mem_append_left _ hc1
        · apply List.mem_append_right
          rw [List.mem_filterMap] at hc2
          obtain ⟨j, hjf, hjc⟩ := hc2
          rw [List.mem_filter, decide_eq_true_eq] at hjf
          have hjlt : j < π.length := (hmarkValid j hjf.1).1
          have hjeq : (π[j]).clause = c := by
            simp only [List.getElem?_eq_getElem hjlt, Option.map_some, Option.some.injEq] at hjc
            exact hjc
          have hj_in_idxs : j ∈ idxs :=
            List.mem_filter.2 ⟨List.mem_range.2 (by omega), decide_eq_true hjf.1⟩
          obtain ⟨p, hp, hpj⟩ := List.getElem_of_mem hj_in_idxs
          have hpk : p < k := by
            by_contra hge
            have hkp : k ≤ p := Nat.le_of_not_lt hge
            rcases Nat.eq_or_lt_of_le hkp with rfl | hlt'
            · omega
            · have := List.pairwise_iff_getElem.1 hidxs_sorted k p hk' hp hlt'
              omega
          have hmem_take : ((trimDRUP strat G π).trimmedClauses π)[p]'(by omega) ∈
              ((trimDRUP strat G π).trimmedClauses π).take k := by
            have : p < (((trimDRUP strat G π).trimmedClauses π).take k).length := by
              simp [List.length_take]; omega
            have hget := List.getElem_take (xs := (trimDRUP strat G π).trimmedClauses π)
              (j := k) (i := p) (h := this)
            rw [← hget]
            exact List.getElem_mem this
          rw [hclauses_get p hp] at hmem_take
          simpa [hpj, hjeq] using hmem_take

end BackwardTrimming

section ForwardReplayAndSoundness

variable {V : Type*} [DecidableEq V]

/-- One chain-resolution notification emitted during `replay()` (`ResolutionProofIterator`,
`main.tex:349-362`). `chain = []` indicates an original core clause. -/
structure ReplayStep (V : Type*) where
  /-- Reported clause (`[]` for the final empty-clause notification). -/
  resolvent : Clause V
  /-- Premise chain deriving `resolvent` (empty for original clauses). -/
  chain : List (Clause V)
  /-- Chain pivots (`chain.length = pivots.length + 1` for derived steps). -/
  pivots : List V

private def replayCoreAux (strat : UnitSelectionStrategy V) (coreOrig : CNF V) :
    List (Clause V) → List (Clause V) → List (ReplayStep V)
  | [], _ => []
  | c :: rest, seen =>
    if c ∈ coreOrig then
      ⟨c, [], []⟩ :: replayCoreAux strat coreOrig rest (seen ++ [c])
    else if isNonTautBool c then
      match runUPWithStrategy strat (coreOrig ++ seen) (c.map Std.Sat.Literal.negate) with
      | some (steps, d_conf) =>
        let res := analyzeConflictTail steps d_conf
        ⟨c, d_conf :: res.1, res.2.1⟩ :: replayCoreAux strat coreOrig rest (seen ++ [c])
      | none =>
        replayCoreAux strat coreOrig rest (seen ++ [c])
    else
      replayCoreAux strat coreOrig rest (seen ++ [c])

/-- **Computable forward replay (`replay()`, `main.tex:345-362`)**: traverses the trimmed core
clauses forwards, invoking `RUP()` (with pluggable strategy `strat`, such as
`colorOrderedUnitStrategy`) on each non-tautological learned clause and emitting chain resolution
notifications to `ResolutionProofIterator` in topological order. -/
def replayCore (strat : UnitSelectionStrategy V) (coreOrig : CNF V)
    (coreClauses : List (Clause V)) : List (ReplayStep V) :=
  replayCoreAux strat coreOrig coreClauses []

private theorem replayCoreAux_spec (strat : UnitSelectionStrategy V) {coreOrig : CNF V}
    (rest seen : List (Clause V))
    (hvalid : ∀ (k : ℕ) (hk : k < rest.length),
      rest[k] ∈ coreOrig ∨ ¬ NonTaut rest[k] ∨
        HasRUP (coreOrig ++ seen ++ rest.take k) rest[k]) :
    let out := replayCoreAux strat coreOrig rest seen
    (∀ (i : ℕ) (hi : i < out.length),
      ((out[i]).chain = [] → (out[i]).resolvent ∈ coreOrig) ∧
      ((out[i]).chain ≠ [] →
        (∀ d ∈ (out[i]).chain,
          (d ∈ coreOrig ∨ (d ∈ seen ∧ NonTaut d) ∨
            ∃ (j : ℕ) (hj : j < i), (out[j]'(Nat.lt_trans hj hi)).resolvent = d)) ∧
        ∃ c', ChainResolves (out[i]).chain (out[i]).pivots c' ∧
          Subsumes c' (out[i]).resolvent)) ∧
    (rest.getLast? = some [] → ∃ s, out.getLast? = some s ∧ s.resolvent = []) := by
  induction rest generalizing seen with
  | nil =>
    refine ⟨fun i hi ↦ by simp [replayCoreAux] at hi, fun h ↦ by simp at h⟩
  | cons c cs ih =>
    have hvalid_cs : ∀ (k : ℕ) (hk : k < cs.length),
        cs[k] ∈ coreOrig ∨ ¬ NonTaut cs[k] ∨
          HasRUP (coreOrig ++ (seen ++ [c]) ++ cs.take k) cs[k] := by
      intro k hk
      have h' := hvalid (k + 1) (Nat.succ_lt_succ hk)
      simp only [List.getElem_cons_succ, List.take_succ_cons] at h'
      rcases h' with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · right; right
        refine h3.mono ?_
        intro d hd
        simp only [List.mem_append, List.mem_cons] at hd ⊢
        tauto
    obtain ⟨ih_inv, ih_last⟩ := ih (seen ++ [c]) hvalid_cs
    have hcons_inv : ∀ (step : ReplayStep V),
        (step.chain = [] → step.resolvent ∈ coreOrig) →
        (step.chain ≠ [] →
          (∀ d ∈ step.chain, d ∈ coreOrig ∨ (d ∈ seen ∧ NonTaut d)) ∧
          ∃ c', ChainResolves step.chain step.pivots c' ∧ Subsumes c' step.resolvent) →
        step.resolvent = c →
        let out := step :: replayCoreAux strat coreOrig cs (seen ++ [c])
        (∀ (i : ℕ) (hi : i < out.length),
          ((out[i]).chain = [] → (out[i]).resolvent ∈ coreOrig) ∧
          ((out[i]).chain ≠ [] →
            (∀ d ∈ (out[i]).chain,
              (d ∈ coreOrig ∨ (d ∈ seen ∧ NonTaut d) ∨
                ∃ (j : ℕ) (hj : j < i), (out[j]'(Nat.lt_trans hj hi)).resolvent = d)) ∧
            ∃ c', ChainResolves (out[i]).chain (out[i]).pivots c' ∧
              Subsumes c' (out[i]).resolvent)) ∧
        ((c :: cs).getLast? = some [] → ∃ s, out.getLast? = some s ∧ s.resolvent = []) := by
      intro step hch0 hchne hres_eq
      constructor
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          refine ⟨hch0, fun hne ↦ ?_⟩
          obtain ⟨hd, hcr⟩ := hchne hne
          exact ⟨fun d hdm ↦ (hd d hdm).imp_right Or.inl, hcr⟩
        | succ i' =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
          simp only [List.getElem_cons_succ]
          obtain ⟨h0, hne_ih⟩ := ih_inv i' hi
          refine ⟨h0, fun hne ↦ ?_⟩
          obtain ⟨hd_ih, hcr_ih⟩ := hne_ih hne
          refine ⟨fun d hdm ↦ ?_, hcr_ih⟩
          rcases hd_ih d hdm with hor | ⟨hseen', hntd⟩ | ⟨j, hj, hjeq⟩
          · exact Or.inl hor
          · rcases List.mem_append.1 hseen' with hs | hc'
            · exact Or.inr (Or.inl ⟨hs, hntd⟩)
            · rw [List.mem_singleton] at hc'
              exact Or.inr (Or.inr ⟨0, Nat.zero_lt_succ i', by simpa [hres_eq] using hc'.symm⟩)
          · exact Or.inr (Or.inr ⟨j + 1, Nat.succ_lt_succ hj, hjeq⟩)
      · intro hlast
        cases cs with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          exact ⟨step, by simp [replayCoreAux], hres_eq.trans hlast⟩
        | cons c' cs' =>
          have hlast_cs : (c' :: cs').getLast? = some [] := by simpa using hlast
          obtain ⟨s, hs, hsres⟩ := ih_last hlast_cs
          have hne_tail : replayCoreAux strat coreOrig (c' :: cs') (seen ++ [c]) ≠ [] := by
            intro hempty
            rw [hempty] at hs
            simp at hs
          refine ⟨s, ?_, hsres⟩
          rw [List.getLast?_cons_of_ne_nil hne_tail]
          exact hs
    unfold replayCoreAux
    by_cases hcG : c ∈ coreOrig
    · simp only [hcG, ↓reduceIte]
      exact hcons_inv ⟨c, [], []⟩ (fun _ ↦ hcG) (fun h ↦ absurd rfl h) rfl
    · simp only [hcG, ↓reduceIte]
      cases hntb : isNonTautBool c with
      | true =>
        simp only [↓reduceIte]
        have hnt : NonTaut c := isNonTautBool_eq_true_iff.1 hntb
        have hrup : HasRUP (coreOrig ++ seen) c := by
          have h0 := hvalid 0 (Nat.zero_lt_succ _)
          simp only [List.getElem_cons_zero, List.take_zero, List.append_nil] at h0
          rcases h0 with hmem | hnotnt | hrup'
          · exact absurd hmem hcG
          · exact absurd hnt hnotnt
          · exact hrup'
        have hcons : IsConsistentTrail (c.map Std.Sat.Literal.negate) :=
          isConsistentTrail_map_negate_iff.2 hnt
        have hsome := (runUPWithStrategy_isSome_iff strat hcons).2 (hasRUP_iff.1 hrup)
        obtain ⟨⟨steps, d_conf⟩, hrun⟩ := Option.isSome_iff_exists.1 hsome
        rw [hrun]
        obtain ⟨htrace, hdmem, hfd⟩ := runUPWithStrategy_spec hrun
        obtain ⟨hcs, _, hcr, hf0⟩ := analyzeConflictTail_spec htrace hfd
        apply hcons_inv ⟨c, d_conf :: (analyzeConflictTail steps d_conf).1,
          (analyzeConflictTail steps d_conf).2.1⟩ (fun h ↦ by simp at h)
        · intro _
          refine ⟨?_, (analyzeConflictTail steps d_conf).2.2, hcr, subsumes_iff.2 ?_⟩
          · intro d hd
            have hd_in : d ∈ coreOrig ++ seen ∧ NonTaut d := by
              rcases List.mem_cons.1 hd with rfl | hd'
              · exact ⟨hdmem, nonTaut_of_isFalsifiedClause (htrace.consistent hcons) hfd⟩
              · have hm := hcs d hd'
                rw [List.mem_map] at hm
                obtain ⟨p, hp, rfl⟩ := hm
                exact ⟨htrace.reason_mem p hp, htrace.nonTaut_reason hcons p hp⟩
            rcases List.mem_append.1 hd_in.1 with h1 | h2
            · exact Or.inl h1
            · exact Or.inr ⟨h2, hd_in.2⟩
          · intro l hl
            have hneg := isFalsifiedClause_iff.1 hf0 l hl
            rw [List.mem_map] at hneg
            obtain ⟨m, hm, heq⟩ := hneg
            have : l = m := by
              calc l = l.negate.negate := (negate_negate l).symm
                _ = m.negate.negate := congrArg Std.Sat.Literal.negate heq.symm
                _ = m := negate_negate m
            exact this ▸ hm
        · rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnotnt : ¬ NonTaut c := fun h ↦
          Bool.noConfusion (hntb.symm.trans (isNonTautBool_eq_true_iff.2 h))
        constructor
        · intro i hi
          obtain ⟨h0, hne_ih⟩ := ih_inv i hi
          refine ⟨h0, fun hne ↦ ?_⟩
          obtain ⟨hd_ih, hcr_ih⟩ := hne_ih hne
          refine ⟨fun d hdm ↦ ?_, hcr_ih⟩
          rcases hd_ih d hdm with hor | ⟨hseen', hntd⟩ | ⟨j, hj, hjeq⟩
          · exact Or.inl hor
          · rcases List.mem_append.1 hseen' with hs | hc'
            · exact Or.inr (Or.inl ⟨hs, hntd⟩)
            · rw [List.mem_singleton] at hc'
              exact absurd (hc' ▸ hntd) hnotnt
          · exact Or.inr (Or.inr ⟨j, hj, hjeq⟩)
        · intro hlast
          cases cs with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hlast
            exact absurd (hlast ▸ nonTaut_nil) hnotnt
          | cons c' cs' =>
            exact ih_last (by simpa using hlast)

/-- **Topological reporting invariant of `replay()` (`ResolutionProofIterator`,
`main.tex:361, 394`)**: for any valid core proof over `coreOrig` and any UP strategy `strat`
(including `colorOrderedUnitStrategy`), `replayCore` emits every chain resolution step in strict
topological order (every premise is either original in `coreOrig` or was reported at a strictly
earlier step) and concludes with the empty clause `[]`. -/
theorem replayCore_topological (strat : UnitSelectionStrategy V) {coreOrig : CNF V}
    {coreClauses : List (Clause V)} (hcore : IsValidCoreProof coreOrig coreClauses) :
    let out := replayCore strat coreOrig coreClauses
    (∀ (i : ℕ) (hi : i < out.length),
      ((out[i]).chain = [] → (out[i]).resolvent ∈ coreOrig) ∧
      ((out[i]).chain ≠ [] →
        (∀ d ∈ (out[i]).chain,
          d ∈ coreOrig ∨
            ∃ (j : ℕ) (hj : j < i), (out[j]'(Nat.lt_trans hj hi)).resolvent = d) ∧
        ∃ c', ChainResolves (out[i]).chain (out[i]).pivots c' ∧
          Subsumes c' (out[i]).resolvent)) ∧
    ∃ s, out.getLast? = some s ∧ s.resolvent = [] := by
  obtain ⟨hlast, hsteps⟩ := isValidCoreProof_iff.1 hcore
  have hvalid : ∀ (k : ℕ) (hk : k < coreClauses.length),
      coreClauses[k] ∈ coreOrig ∨ ¬ NonTaut coreClauses[k] ∨
        HasRUP (coreOrig ++ [] ++ coreClauses.take k) coreClauses[k] := by
    intro k hk
    simpa using hsteps k hk
  obtain ⟨hinv, hlast_out⟩ := replayCoreAux_spec strat coreClauses [] hvalid
  refine ⟨fun i hi ↦ ?_, hlast_out hlast⟩
  obtain ⟨h0, hne⟩ := hinv i hi
  refine ⟨h0, fun hch ↦ ?_⟩
  obtain ⟨hd, hcr⟩ := hne hch
  refine ⟨fun d hdm ↦ ?_, hcr⟩
  rcases hd d hdm with h1 | ⟨h2, _⟩ | h3
  · exact Or.inl h1
  · exact absurd h2 List.not_mem_nil
  · exact Or.inr h3

/-- Lookup the clause color range of `c` in an already-computed table, defaulting to the
original color singleton `ClauseRange.singleton (G.color c)` (`main.tex:308`). -/
@[expose] def lookupClauseRange {N : ℕ} (G : ColoredCNF V N)
    (table : List (Clause V × ClauseRange N)) (c : Clause V) : ClauseRange N :=
  match table.find? (fun p ↦ decide (p.1 = c)) with
  | some p => p.2
  | none => ClauseRange.singleton (G.color c)

/-- Compute the clause color range `(κ_↓, κ_↑)` of every step emitted by `replay()`
(`main.tex:308`): singleton `(k, k)` for original clauses, and interval join of premise ranges
for learned clauses. -/
@[expose] def computeReplayRangesAux {N : ℕ} (G : ColoredCNF V N)
    (table : List (Clause V × ClauseRange N)) :
    List (ReplayStep V) → List (Clause V × ClauseRange N)
  | [] => []
  | s :: rest =>
    let r : ClauseRange N :=
      match h : s.chain with
      | [] => ClauseRange.singleton (G.color s.resolvent)
      | d :: ds =>
        ClauseRange.joinList ((d :: ds).map (lookupClauseRange G table)) (by simp)
    (s.resolvent, r) :: computeReplayRangesAux G ((s.resolvent, r) :: table) rest

/-- Compute the list of `(clause, ClauseRange)` pairs along a replayed proof (`main.tex:308`). -/
@[expose] def computeReplayRanges {N : ℕ} (G : ColoredCNF V N) (steps : List (ReplayStep V)) :
    List (Clause V × ClauseRange N) :=
  computeReplayRangesAux G [] steps

/-- `computeReplayRangesAux` preserves the length of the replayed proof. -/
theorem length_computeReplayRangesAux {N : ℕ} (G : ColoredCNF V N)
    (table : List (Clause V × ClauseRange N)) (steps : List (ReplayStep V)) :
    (computeReplayRangesAux G table steps).length = steps.length := by
  induction steps generalizing table with
  | nil => rfl
  | cons s rest ih =>
    dsimp only [computeReplayRangesAux]
    rw [List.length_cons, ih, List.length_cons]

/-- Every original clause in `computeReplayRanges` receives its singleton range
`(G.color c, G.color c)` (`main.tex:308`), and every derived clause's range encloses the range
of every premise in its chain. -/
theorem computeReplayRangesAux_spec {N : ℕ} (G : ColoredCNF V N)
    (table : List (Clause V × ClauseRange N)) (steps : List (ReplayStep V)) :
    ∀ (i : ℕ) (hi : i < steps.length),
      let r := ((computeReplayRangesAux G table steps)[i]'(by
        rw [length_computeReplayRangesAux]; exact hi)).2
      (steps[i].chain = [] → r = ClauseRange.singleton (G.color steps[i].resolvent)) ∧
      (steps[i].chain ≠ [] →
        ∀ d ∈ steps[i].chain,
          let prev := ((computeReplayRangesAux G table steps).take i).reverse ++ table
          r.lo ≤ (lookupClauseRange G prev d).lo ∧
          (lookupClauseRange G prev d).hi ≤ r.hi) := by
  induction steps generalizing table with
  | nil =>
    intro _ hi
    simp at hi
  | cons s rest ih =>
    set r₀ : ClauseRange N :=
      match h : s.chain with
      | [] => ClauseRange.singleton (G.color s.resolvent)
      | d :: ds =>
        ClauseRange.joinList ((d :: ds).map (lookupClauseRange G table)) (by simp)
    have hrest := ih ((s.resolvent, r₀) :: table)
    intro i hi
    cases i with
    | zero =>
      dsimp only [computeReplayRangesAux]
      simp only [List.getElem_cons_zero, List.take_zero, List.reverse_nil, List.nil_append]
      constructor
      · intro hnil
        change r₀ = ClauseRange.singleton (G.color s.resolvent)
        unfold r₀
        cases hch : s.chain with
        | nil => rfl
        | cons _ _ => exact absurd (hnil.symm.trans hch) (List.cons_ne_nil _ _).symm
      · intro hne d hd
        change r₀.lo ≤ (lookupClauseRange G table d).lo ∧
          (lookupClauseRange G table d).hi ≤ r₀.hi
        unfold r₀
        cases hch : s.chain with
        | nil => exact absurd hch hne
        | cons d₀ ds =>
          have hmem : lookupClauseRange G table d ∈ (d₀ :: ds).map (lookupClauseRange G table) :=
            List.mem_map_of_mem (hch ▸ hd)
          exact ClauseRange.mem_le_joinList (by simp) hmem
    | succ i' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      obtain ⟨h0, hne⟩ := hrest i' hi
      refine ⟨?_, ?_⟩
      · intro hnil
        exact h0 hnil
      · intro hch d hd
        have hprev :
            ((computeReplayRangesAux G table (s :: rest)).take (i' + 1)).reverse ++ table =
            ((computeReplayRangesAux G ((s.resolvent, r₀) :: table) rest).take i').reverse ++
              ((s.resolvent, r₀) :: table) := by
          dsimp only [computeReplayRangesAux]
          simp only [List.take_succ_cons, List.reverse_cons, List.append_assoc,
            List.singleton_append]
          rfl
        simpa [computeReplayRangesAux, r₀, hprev] using hne hch d hd

/-- Any valid deletion-free core proof `IsValidCoreProof coreOrig coreClauses` lowers to an exact
`Cslib.Logic.PL.CNF.Derivation coreOrig []`. -/
theorem isValidCoreProof_nonempty_derivation {coreOrig : CNF V} {coreClauses : List (Clause V)}
    (hcore : IsValidCoreProof coreOrig coreClauses) :
    Nonempty (coreOrig.Derivation []) := by
  obtain ⟨hlast, hsteps⟩ := isValidCoreProof_iff.1 hcore
  have hall : ∀ (k : ℕ) (hk : k < coreClauses.length), NonTaut coreClauses[k] →
      ∃ c', Nonempty (coreOrig.Derivation c') ∧ Subsumes c' coreClauses[k] := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk hnt
      rcases hsteps k hk with hor | hnotnt | hrup
      · exact ⟨coreClauses[k], ⟨CNF.Derivation.mem hor⟩, subsumes_refl _⟩
      · exact absurd hnt hnotnt
      · apply exists_derivation_of_hasRUP hnt hrup
        intro d hd hntd
        rcases List.mem_append.1 hd with hdO | hdT
        · exact ⟨d, ⟨CNF.Derivation.mem hdO⟩, subsumes_refl d⟩
        · obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hdT
          have hjlt : j < k := by
            have := List.length_take (i := k) (l := coreClauses)
            omega
          have hjlen : j < coreClauses.length := Nat.lt_trans hjlt hk
          have hd_eq : coreClauses[j] = d := by
            simpa [List.getElem_take] using hjeq
          exact hd_eq ▸ ih j hjlt hjlen (hd_eq ▸ hntd)
  have hnil_mem : [] ∈ coreClauses := List.mem_of_getLast? hlast
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hnil_mem
  obtain ⟨c', hc', hsub⟩ := hall k hk (hkeq ▸ nonTaut_nil)
  have hc'_nil : c' = [] := eq_nil_of_subsumes_nil (hkeq ▸ hsub)
  exact hc'_nil ▸ hc'

/-- **UNSAT Core Extraction Soundness (`main.tex:385-387`)**: on any valid DRUP refutation `π` of
`G`, `trimDRUP` extracts an UNSAT core `coreOriginal ⊆ G` that is itself unsatisfiable. -/
theorem trimDRUP_extracts_unsat_core (strat : UnitSelectionStrategy V) {G : CNF V}
    {π : List (DRUPStep V)} (href : IsDRUPRefutation G π) :
    (trimDRUP strat G π).coreOriginal ⊆ G ∧ ¬ (trimDRUP strat G π).coreOriginal.Satisfiable := by
  refine ⟨trimDRUP_coreOriginal_subset strat href, ?_⟩
  obtain ⟨d⟩ := isValidCoreProof_nonempty_derivation (trimDRUP_isValidCoreProof strat href)
  exact d.derives.not_satisfiable

/-- **DRUP to `CNF.Derivation` over the extracted UNSAT core**: any valid DRUP refutation `π` of
`G` compiles (via `trimDRUP`) into a tree-like resolution refutation `Derivation []` using only
the extracted original core clauses. -/
theorem isDRUPRefutation_toCoreDerivation (strat : UnitSelectionStrategy V) {G : CNF V}
    {π : List (DRUPStep V)} (href : IsDRUPRefutation G π) :
    Nonempty ((trimDRUP strat G π).coreOriginal.Derivation []) :=
  isValidCoreProof_nonempty_derivation (trimDRUP_isValidCoreProof strat href)

/-- **DRUP to `CNF.Derivation` over `G`**: any valid DRUP refutation `π` of `G` compiles into a
`Cslib.Logic.PL.CNF.Derivation G []`. -/
theorem isDRUPRefutation_toDerivation {G : CNF V} {π : List (DRUPStep V)}
    (href : IsDRUPRefutation G π) : Nonempty (G.Derivation []) := by
  obtain ⟨d⟩ := isDRUPRefutation_toCoreDerivation standardUnitStrategy href
  have hsub := trimDRUP_coreOriginal_subset standardUnitStrategy href
  exact CNF.derives_iff_nonempty_derivation.1 (d.derives.mono hsub)

/-- **DRUP to `CNF.IsProof` (`main.tex:233, 345-362`)**: any valid DRUP refutation `π` of `G`
produces an exact resolution proof `ls` (`Cslib.Logic.PL.CNF.IsProof G ls`) with `[] ∈ ls`. -/
theorem isDRUPRefutation_exists_isProof {G : CNF V} {π : List (DRUPStep V)}
    (href : IsDRUPRefutation G π) : ∃ ls, G.IsProof ls ∧ [] ∈ ls := by
  obtain ⟨d⟩ := isDRUPRefutation_toDerivation href
  obtain ⟨ls, hp, hnil, _⟩ := d.exists_isProof
  exact ⟨ls, hp, hnil⟩

/-- **Soundness of DRUP refutations (`main.tex:233`)**: if `G` admits a valid DRUP refutation,
then `G` is unsatisfiable. -/
theorem isDRUPRefutation_not_satisfiable {G : CNF V} {π : List (DRUPStep V)}
    (href : IsDRUPRefutation G π) : ¬ G.Satisfiable := by
  obtain ⟨d⟩ := isDRUPRefutation_toDerivation href
  exact d.derives.not_satisfiable

/-- Any forward resolution derivation `IsResolutionDerivation G ρ` admits an exact
`DerivationWitness G ρ` (`main.tex:204-210`). -/
theorem isResolutionDerivation_nonempty_derivationWitness {G : CNF V} {ρ : List (Clause V)}
    (hres : IsResolutionDerivation G ρ) : Nonempty (DerivationWitness G ρ) := by
  classical
  have hstep : ∀ k : Fin ρ.length,
      ∃ (ch : List (Clause V)) (pv : List V),
        (∀ d ∈ ch, d ∈ ρ.take k.val) ∧
        (ch = [] → ρ[k.val] ∈ G) ∧
        (ch ≠ [] → ChainResolves ch pv ρ[k.val]) := by
    intro k
    rcases isResolutionDerivation_iff.1 hres k.val k.isLt with
      hmem | ⟨i, hi, j, hj, l, hl₁, hl₂, heq⟩
    · exact ⟨[], [], fun _ h ↦ absurd h List.not_mem_nil, fun _ ↦ hmem, fun h ↦ absurd rfl h⟩
    · refine ⟨[ρ[i]'(Nat.lt_trans hi k.isLt), ρ[j]'(Nat.lt_trans hj k.isLt)], [l.1], ?_,
        fun h ↦ by simp at h, fun _ ↦ ?_⟩
      · intro d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · have hi' : i < (ρ.take k.val).length := by simp [List.length_take]; omega
          rw [← List.getElem_take (xs := ρ) (j := k.val) (i := i) (h := hi')]
          exact List.getElem_mem hi'
        · have hj' : j < (ρ.take k.val).length := by simp [List.length_take]; omega
          rw [← List.getElem_take (xs := ρ) (j := k.val) (i := j) (h := hj')]
          exact List.getElem_mem hj'
      · rw [heq]
        rcases l with ⟨v, b⟩
        exact ChainResolves.step hl₁ hl₂ List.not_mem_nil (ChainResolves.single _)
  choose ch pv hch hempty hne using hstep
  exact ⟨⟨ch, pv, hch, hempty, hne⟩⟩

/-- **DRUP to exact derivation witness (`main.tex:204-212, 345-362`)**: any valid DRUP refutation
`π` of `G` yields a forward chain derivation `ρ` ending in `[]` together with an exact
`DerivationWitness` over the extracted UNSAT core `(trimDRUP strat G π).coreOriginal`. -/
theorem isDRUPRefutation_exists_derivationWitness (strat : UnitSelectionStrategy V) {G : CNF V}
    {π : List (DRUPStep V)} (href : IsDRUPRefutation G π) :
    ∃ ρ : List (Clause V),
      [] ∈ ρ ∧ Nonempty (DerivationWitness (trimDRUP strat G π).coreOriginal ρ) := by
  obtain ⟨d⟩ := isDRUPRefutation_toCoreDerivation strat href
  obtain ⟨ls, hp, hnil, _⟩ := d.exists_isProof
  have hres : IsResolutionDerivation (trimDRUP strat G π).coreOriginal ls.reverse :=
    isResolutionDerivation_iff_isProof_reverse.2 (by simpa using hp)
  exact ⟨ls.reverse, List.mem_reverse.2 hnil,
    isResolutionDerivation_nonempty_derivationWitness hres⟩

end ForwardReplayAndSoundness

end Papers.arxiv_2501_02608

