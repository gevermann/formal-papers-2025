module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Nicol, Markus Frohme, "Deconstructing
   Subset Construction -- Reducing While Determinizing", arXiv:2505.10319,
   https://arxiv.org/abs/2505.10319. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2505_10319.Automata

import Mathlib.Data.Finset.Card

/-!
# Partial DFAs and Signature-Respecting On-The-Fly Minimization

Formalizes the partially constructed DFA `A'`, the initial exploration signature `sig`
(Algorithm 1 lines 313–321), and the signature-respecting partition-refinement minimization
procedure `minimize(A', sig)` (`main.tex:312-325, 353-358, 376-379`) of John Nicol and Markus
Frohme, *Deconstructing Subset Construction -- Reducing While Determinizing* (`arXiv:2505.10319`).

## Main definitions

* `Papers.arxiv_2505_10319.PartialDFA`: partially constructed DFA `(S', s₀', F', E', δ', cntr)`
  tracked during Algorithm 1.
* `Papers.arxiv_2505_10319.PartialDFA.WellFormed` and
  `Papers.arxiv_2505_10319.PartialDFA.LangConsistent`: structural and semantic invariants
  maintained throughout OTF exploration and intermediate minimization.
* `Papers.arxiv_2505_10319.StateSignature` and `Papers.arxiv_2505_10319.PartialDFA.signature`:
  initial partition assigning `exploredAccept`/`exploredReject` to explored states and unique IDs
  to unexplored states (`main.tex:313-321`).
* `Papers.arxiv_2505_10319.PartialDFA.minimize`: concrete partition-refinement minimization
  returning the minimized `PartialDFA` and merged state pairs for `UNIFY`
  (`main.tex:322-324, 355-358`).
* `Papers.arxiv_2505_10319.reachableDA`: restriction of a total `DA.FinAcc` to states reachable
  from its start state.

## Main results

* `Papers.arxiv_2505_10319.PartialDFA.language_toDAFinAcc_eq`: once all states are explored, a
  `LangConsistent` partial DFA becomes a total DFA accepting the exact target language `L₀`.
* `Papers.arxiv_2505_10319.PartialDFA.refineEquiv_unexplored_iff`: unexplored states remain in
  singleton blocks and are never merged (`main.tex:376-377`).
* `Papers.arxiv_2505_10319.PartialDFA.refineEquiv_lang_eq`: merged explored states are truly
  language-equivalent (`main.tex:378-379`).
* `Papers.arxiv_2505_10319.PartialDFA.minimize_wellFormed` and
  `Papers.arxiv_2505_10319.PartialDFA.minimize_langConsistent`: intermediate minimization
  preserves all structural and semantic invariants.
* `Papers.arxiv_2505_10319.PartialDFA.minimize_isMinimal_of_explored`: final minimization of a
  fully explored reachable partial DFA yields a canonical minimal DFA (`main.tex:362-363`).
-/

public section

namespace Papers.arxiv_2505_10319

open Cslib Cslib.Automata Cslib.Automata.Acceptor Cslib.LTS

section ReachableDA

variable {State α : Type*}

/-- Sub-DFA obtained by restricting a total `DA.FinAcc` to states reachable from `M.start`. -/
@[expose]
def reachableDA (M : DA.FinAcc State α) :
    DA.FinAcc {s : State // ∃ w : List α, M.mtr M.start w = s} α where
  tr s i := ⟨M.tr s.val i, by
    rcases s.prop with ⟨w, hw⟩
    exact ⟨w ++ [i], by rw [FLTS.mtr_concat_eq, hw]⟩⟩
  start := ⟨M.start, [], rfl⟩
  accept := {s | s.val ∈ M.accept}

/-- Evaluating `reachableDA M` matches evaluating `M` on the underlying state. -/
theorem reachableDA_mtr_val (M : DA.FinAcc State α)
    (s : {q : State // ∃ w : List α, M.mtr M.start w = q}) (w : List α) :
    ((reachableDA M).mtr s w).val = M.mtr s.val w := by
  induction w generalizing s with
  | nil => rfl
  | cons i xs ih => exact ih ((reachableDA M).tr s i)

/-- Every state of `reachableDA M` is reachable from its start state. -/
theorem reachableDA_all_reachable (M : DA.FinAcc State α)
    (s : {q : State // ∃ w : List α, M.mtr M.start w = q}) :
    ∃ w : List α, (reachableDA M).mtr (reachableDA M).start w = s := by
  rcases s with ⟨q, w, hw⟩
  refine ⟨w, Subtype.ext ?_⟩
  rw [reachableDA_mtr_val]
  exact hw

/-- Restricting a total DFA to its reachable states preserves its accepted language. -/
theorem reachableDA_language_eq (M : DA.FinAcc State α) :
    language (reachableDA M) = language M := by
  ext w
  simp only [Acceptor.mem_language, Acceptor.Accepts]
  change ((reachableDA M).mtr (reachableDA M).start w).val ∈ M.accept ↔ M.mtr M.start w ∈ M.accept
  rw [reachableDA_mtr_val]
  rfl

end ReachableDA

section PartialDFA

variable {α : Type*}

/-- Partially constructed DFA maintained during Algorithm 1 (`main.tex:275-330`):
states `S' ⊆ ℕ`, start state `s₀'`, accepting states `F'`, explored states `E'`,
partial transition function `δ' : ℕ → α → Option ℕ`, and highest allocated state ID `cntr`. -/
@[ext]
structure PartialDFA (α : Type*) where
  /-- Current set of active DFA state identifiers `S'`. -/
  states : Finset ℕ
  /-- Initial state identifier `s₀'` (corresponding to `S'₀ = {s₀'}`). -/
  start : ℕ
  /-- Accepting state identifiers `F'`. -/
  accept : Finset ℕ
  /-- Fully explored state identifiers `E'`. -/
  explored : Finset ℕ
  /-- Partial deterministic transition function `δ'`. -/
  trans : ℕ → α → Option ℕ
  /-- Counter upper-bounding all allocated state identifiers. -/
  cntr : ℕ

namespace PartialDFA

/-- Structural well-formedness of a `PartialDFA`. -/
structure WellFormed (D : PartialDFA α) : Prop where
  /-- The initial state belongs to `states`. -/
  start_mem : D.start ∈ D.states
  /-- Accepting states are a subset of `states`. -/
  accept_sub : D.accept ⊆ D.states
  /-- Explored states are a subset of `states`. -/
  explored_sub : D.explored ⊆ D.states
  /-- Every active state ID is bounded by `cntr`. -/
  le_cntr : ∀ q ∈ D.states, q ≤ D.cntr
  /-- Every explored state has a defined transition on every symbol into `states`. -/
  explored_total : ∀ q ∈ D.explored, ∀ i : α, ∃ r ∈ D.states, D.trans q i = some r
  /-- Every defined transition from an active state lands in `states`. -/
  trans_closed : ∀ q ∈ D.states, ∀ i : α, ∀ r : ℕ, D.trans q i = some r → r ∈ D.states

/-- Semantic consistency of a `PartialDFA` with a target language `L₀` and state-language
assignment `lang : ℕ → Language α`. -/
structure LangConsistent (D : PartialDFA α) (L₀ : Language α) (lang : ℕ → Language α) : Prop where
  /-- The start state represents the target language `L₀`. -/
  start_lang : lang D.start = L₀
  /-- Acceptance of every active state matches membership of the empty word `[]`. -/
  accept_iff : ∀ q ∈ D.states, q ∈ D.accept ↔ [] ∈ lang q
  /-- Every transition from an explored state matches the one-symbol left quotient. -/
  trans_explored : ∀ q ∈ D.explored, ∀ i : α,
    ∃ r ∈ D.states, D.trans q i = some r ∧ lang r = (lang q).leftQuotient [i]

/-- View a `PartialDFA` as a (possibly partial) finite automaton `NA.FinAcc ℕ α`
(`main.tex:176, 356`). -/
@[expose]
def toNAFinAcc (D : PartialDFA α) : NA.FinAcc ℕ α where
  Tr q i r := q ∈ D.states ∧ D.trans q i = some r
  start := {D.start}
  accept := (D.accept : Set ℕ)

/-- Reachability inside a `PartialDFA` via defined transitions. -/
@[expose]
def Reachable (D : PartialDFA α) (q : ℕ) : Prop :=
  ∃ w : List α, D.toNAFinAcc.MTr D.start w q

/-- Every `PartialDFA` is deterministic in the sense of Definition 1 (`main.tex:176`). -/
theorem isDFA_toNAFinAcc (D : PartialDFA α) : IsDFA D.toNAFinAcc := by
  refine ⟨⟨D.start, Set.mem_singleton D.start, fun s hs ↦ hs⟩, ⟨fun s i s₁ s₂ h₁ h₂ ↦ ?_⟩⟩
  change s ∈ D.states ∧ D.trans s i = some s₁ at h₁
  change s ∈ D.states ∧ D.trans s i = some s₂ at h₂
  exact Option.some.inj (h₁.2.symm.trans h₂.2)

/-- Convert a fully explored well-formed `PartialDFA` into a total `DA.FinAcc` on its active
states `{q : ℕ // q ∈ D.states}`. -/
@[expose]
def toDAFinAcc (D : PartialDFA α) (hwf : D.WellFormed) (htot : D.states ⊆ D.explored) :
    DA.FinAcc {q : ℕ // q ∈ D.states} α where
  tr q i :=
    match h : D.trans q.val i with
    | some r => ⟨r, hwf.trans_closed q.val q.prop i r h⟩
    | none =>
      False.elim (by
        obtain ⟨r, _, hr⟩ := hwf.explored_total q.val (htot q.prop) i
        rw [hr] at h
        cases h)
  start := ⟨D.start, hwf.start_mem⟩
  accept := {q | q.val ∈ D.accept}

/-- Transition step equation for `toDAFinAcc`. -/
theorem toDAFinAcc_tr_eq (D : PartialDFA α) (hwf : D.WellFormed) (htot : D.states ⊆ D.explored)
    (q : {x : ℕ // x ∈ D.states}) (i : α) {r : ℕ} (hr : D.trans q.val i = some r) :
    ((D.toDAFinAcc hwf htot).tr q i).val = r := by
  change (match h : D.trans q.val i with
    | some r' => ⟨r', hwf.trans_closed q.val q.prop i r' h⟩
    | none => _ : {x : ℕ // x ∈ D.states}).val = r
  split
  · rename_i r' hr'
    exact Option.some.inj (hr'.symm.trans hr)
  · rename_i hnone
    rw [hr] at hnone
    cases hnone

/-- A fully explored `LangConsistent` `PartialDFA` recognizes `lang q` from every state `q`. -/
theorem stateLang_toDAFinAcc_eq (D : PartialDFA α) (hwf : D.WellFormed)
    (htot : D.states ⊆ D.explored) {L₀ : Language α} {lang : ℕ → Language α}
    (hcons : D.LangConsistent L₀ lang) (q : {x : ℕ // x ∈ D.states}) :
    stateLang (D.toDAFinAcc hwf htot).toNAFinAcc q = lang q.val := by
  ext w
  rw [mem_stateLang_daFinAcc]
  induction w generalizing q with
  | nil =>
    change q.val ∈ D.accept ↔ [] ∈ lang q.val
    exact hcons.accept_iff q.val q.prop
  | cons i xs ih =>
    obtain ⟨r, hr_mem, hr_tr, hr_lang⟩ := hcons.trans_explored q.val (htot q.prop) i
    have hstep : (D.toDAFinAcc hwf htot).tr q i = ⟨r, hr_mem⟩ :=
      Subtype.ext (toDAFinAcc_tr_eq D hwf htot q i hr_tr)
    change (D.toDAFinAcc hwf htot).mtr ((D.toDAFinAcc hwf htot).tr q i) xs ∈
        (D.toDAFinAcc hwf htot).accept ↔ (i :: xs) ∈ lang q.val
    rw [hstep, ih ⟨r, hr_mem⟩, hr_lang, Language.mem_leftQuotient]
    rfl

/-- Once fully explored, a `LangConsistent` `PartialDFA` accepts the exact target language `L₀`
(`main.tex:281, 379`). -/
theorem language_toDAFinAcc_eq (D : PartialDFA α) (hwf : D.WellFormed)
    (htot : D.states ⊆ D.explored) {L₀ : Language α} {lang : ℕ → Language α}
    (hcons : D.LangConsistent L₀ lang) :
    language (D.toDAFinAcc hwf htot) = L₀ := by
  ext w
  have h := stateLang_toDAFinAcc_eq D hwf htot hcons ⟨D.start, hwf.start_mem⟩
  have hmem : w ∈ stateLang (D.toDAFinAcc hwf htot).toNAFinAcc ⟨D.start, hwf.start_mem⟩ ↔
      w ∈ lang D.start := by rw [h]
  rw [mem_stateLang_daFinAcc, hcons.start_lang] at hmem
  exact hmem

/-- `toDAFinAcc` and `toNAFinAcc` accept the same language when `D` is fully explored. -/
theorem language_toDAFinAcc_eq_toNAFinAcc (D : PartialDFA α) (hwf : D.WellFormed)
    (htot : D.states ⊆ D.explored) :
    language (D.toDAFinAcc hwf htot) = language D.toNAFinAcc := by
  have hm : ∀ (w : List α) (q : {x : ℕ // x ∈ D.states}) (r : ℕ),
      D.toNAFinAcc.MTr q.val w r ↔ ((D.toDAFinAcc hwf htot).mtr q w).val = r := by
    intro w
    induction w with
    | nil =>
      intro q r
      simp [LTS.MTr.nil_iff, FLTS.mtr_nil_eq]
    | cons i xs ih =>
      intro q r
      obtain ⟨q', hq'mem, hq'tr⟩ := hwf.explored_total q.val (htot q.prop) i
      have hstep : (D.toDAFinAcc hwf htot).tr q i = ⟨q', hq'mem⟩ :=
        Subtype.ext (toDAFinAcc_tr_eq D hwf htot q i hq'tr)
      rw [LTS.MTr.cons_iff]
      change (∃ s, (q.val ∈ D.states ∧ D.trans q.val i = some s) ∧ D.toNAFinAcc.MTr s xs r) ↔
        ((D.toDAFinAcc hwf htot).mtr ((D.toDAFinAcc hwf htot).tr q i) xs).val = r
      rw [hstep]
      constructor
      · rintro ⟨s, ⟨_, hs⟩, hrest⟩
        have hsEq : s = q' := Option.some.inj (hs.symm.trans hq'tr)
        subst hsEq
        exact (ih ⟨s, hq'mem⟩ r).mp hrest
      · intro hrest
        exact ⟨q', ⟨q.prop, hq'tr⟩, (ih ⟨q', hq'mem⟩ r).mpr hrest⟩
  ext w
  simp only [Acceptor.mem_language, Acceptor.Accepts]
  change ((D.toDAFinAcc hwf htot).mtr ⟨D.start, hwf.start_mem⟩ w).val ∈ D.accept ↔
    ∃ s ∈ ({D.start} : Set ℕ), ∃ t ∈ (D.accept : Set ℕ), D.toNAFinAcc.MTr s w t
  simp only [Set.mem_singleton_iff, exists_eq_left, Finset.mem_coe, hm w ⟨D.start, hwf.start_mem⟩]
  exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨t, ht, heq⟩ ↦ heq ▸ ht⟩

end PartialDFA

end PartialDFA

section SignatureMinimization

/-- Initial partition signature `sig[i]` for intermediate minimization (`main.tex:313-321`):
explored states are split into accepting (`exploredAccept`) and non-accepting (`exploredReject`),
while every unexplored state receives a unique block identifier (`unexplored id`). -/
inductive StateSignature where
  | exploredAccept : StateSignature
  | exploredReject : StateSignature
  | unexplored (id : ℕ) : StateSignature
  deriving DecidableEq

/-- Lifting a binary relation `R` on `ℕ` to `Option ℕ` (treating `none` as the implicit sink
state from `main.tex:356`). -/
@[expose]
def optionRel (R : ℕ → ℕ → Prop) : Option ℕ → Option ℕ → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

instance instDecidableOptionRel (R : ℕ → ℕ → Prop) [DecidableRel R] :
    DecidableRel (optionRel R)
  | none, none => isTrue trivial
  | none, some _ => isFalse id
  | some _, none => isFalse id
  | some a, some b => ‹DecidableRel R› a b

private lemma optionRel_refl {R : ℕ → ℕ → Prop} (hrefl : ∀ x, R x x) (o : Option ℕ) :
    optionRel R o o := by
  cases o with
  | none => trivial
  | some a => exact hrefl a

private lemma optionRel_symm {R : ℕ → ℕ → Prop} (hsymm : ∀ {x y}, R x y → R y x)
    {o₁ o₂ : Option ℕ} (h : optionRel R o₁ o₂) : optionRel R o₂ o₁ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => trivial
    | some _ => exact h.elim
  | some a =>
    cases o₂ with
    | none => exact h.elim
    | some b => exact hsymm h

private lemma optionRel_trans {R : ℕ → ℕ → Prop}
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {o₁ o₂ o₃ : Option ℕ} (h₁ : optionRel R o₁ o₂) (h₂ : optionRel R o₂ o₃) :
    optionRel R o₁ o₃ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none =>
      cases o₃ with
      | none => trivial
      | some _ => exact h₂.elim
    | some _ => exact h₁.elim
  | some a =>
    cases o₂ with
    | none => exact h₁.elim
    | some b =>
      cases o₃ with
      | none => exact h₂.elim
      | some c => exact htrans h₁ h₂

namespace PartialDFA

variable {α : Type*}

/-- Initial state signature `sig[i]` from Algorithm 1 lines 313–321 (`main.tex:313-321`). -/
@[expose]
def signature (D : PartialDFA α) (q : ℕ) : StateSignature :=
  if q ∈ D.accept ∧ q ∈ D.explored then .exploredAccept
  else if q ∈ D.states ∧ q ∈ D.explored then .exploredReject
  else .unexplored q

/-- An unexplored state has a unique signature equal to `.unexplored q`. -/
theorem signature_unexplored {D : PartialDFA α} {q : ℕ} (hq : q ∉ D.explored) :
    D.signature q = .unexplored q := by
  simp [signature, hq]

/-- Signature equality forces unexplored states to be equal (`main.tex:376-377`). -/
theorem eq_of_signature_eq_of_not_explored {D : PartialDFA α} {q₁ q₂ : ℕ}
    (hq₁ : q₁ ∉ D.explored) (hsig : D.signature q₁ = D.signature q₂) : q₁ = q₂ := by
  rw [signature_unexplored hq₁] at hsig
  unfold signature at hsig
  split_ifs at hsig
  exact StateSignature.unexplored.inj hsig

/-- Two active states with equal signatures agree on exploredness and acceptance. -/
theorem explored_and_accept_iff_of_signature_eq {D : PartialDFA α}
    {q₁ q₂ : ℕ} (hq₁ : q₁ ∈ D.states) (hq₂ : q₂ ∈ D.states)
    (hsig : D.signature q₁ = D.signature q₂) :
    (q₁ ∈ D.explored ↔ q₂ ∈ D.explored) ∧ (q₁ ∈ D.accept ↔ q₂ ∈ D.accept) := by
  by_cases he₁ : q₁ ∈ D.explored
  · by_cases he₂ : q₂ ∈ D.explored
    · refine ⟨⟨fun _ ↦ he₂, fun _ ↦ he₁⟩, ?_⟩
      by_cases ha₁ : q₁ ∈ D.accept <;> by_cases ha₂ : q₂ ∈ D.accept <;>
        simp [signature, hq₁, hq₂, he₁, he₂, ha₁, ha₂] at hsig ⊢
    · have hEq := (eq_of_signature_eq_of_not_explored he₂ hsig.symm).symm
      subst hEq
      exact (he₂ he₁).elim
  · have hEq := eq_of_signature_eq_of_not_explored he₁ hsig
    subst hEq
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- Signature equality characterized by a 3-way natural-number code (`0` for accepting explored,
`1` for non-accepting explored, `q + 2` for unexplored). -/
theorem signature_eq_iff_codes (D : PartialDFA α) (q₁ q₂ : ℕ) :
    D.signature q₁ = D.signature q₂ ↔
      (if q₁ ∈ D.accept ∧ q₁ ∈ D.explored then 0
        else if q₁ ∈ D.states ∧ q₁ ∈ D.explored then 1 else q₁ + 2) =
      (if q₂ ∈ D.accept ∧ q₂ ∈ D.explored then 0
        else if q₂ ∈ D.states ∧ q₂ ∈ D.explored then 1 else q₂ + 2) := by
  unfold signature
  split_ifs <;> simp

/-- `k`-step partition-refinement equivalence relation starting from `D.signature`
(`main.tex:322, 355-356`). -/
@[expose]
def refineRel (D : PartialDFA α) : ℕ → ℕ → ℕ → Prop
  | 0, q₁, q₂ => D.signature q₁ = D.signature q₂
  | k + 1, q₁, q₂ =>
      refineRel D k q₁ q₂ ∧ ∀ i : α, optionRel (refineRel D k) (D.trans q₁ i) (D.trans q₂ i)

instance instDecidableRefineRel [Fintype α] (D : PartialDFA α) (k : ℕ) :
    DecidableRel (refineRel D k) := by
  induction k with
  | zero =>
    intro q₁ q₂
    unfold refineRel
    infer_instance
  | succ k ih =>
    intro q₁ q₂
    unfold refineRel
    exact @instDecidableAnd _ _ (ih q₁ q₂)
      (@Fintype.decidableForallFintype α _ (fun i ↦ @instDecidableOptionRel _ ih _ _) _)

/-- `refineRel D k` is an equivalence relation for every `k`. -/
theorem refineRel_equivalence (D : PartialDFA α) (k : ℕ) : Equivalence (refineRel D k) := by
  induction k with
  | zero =>
    exact ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  | succ k ih =>
    refine ⟨fun q ↦ ⟨ih.refl q, fun i ↦ optionRel_refl ih.refl (D.trans q i)⟩,
      fun h ↦ ⟨ih.symm h.1, fun i ↦ optionRel_symm (R := refineRel D k) ih.symm (h.2 i)⟩,
      fun h₁ h₂ ↦ ⟨ih.trans h₁.1 h₂.1,
        fun i ↦ optionRel_trans (R := refineRel D k) ih.trans (h₁.2 i) (h₂.2 i)⟩⟩

/-- `refineRel D k` refines `D.signature`. -/
theorem signature_eq_of_refineRel {D : PartialDFA α} {k q₁ q₂ : ℕ}
    (h : refineRel D k q₁ q₂) : D.signature q₁ = D.signature q₂ := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.1

/-- `refineRel` is antitone in the step index `k`. -/
theorem refineRel_antitone {D : PartialDFA α} {j k : ℕ} (hjk : j ≤ k) {q₁ q₂ : ℕ}
    (h : refineRel D k q₁ q₂) : refineRel D j q₁ q₂ := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact ih h.1

/-- Depth-`1` partition refinement coincides with matching signatures and matching target
signatures on every alphabet symbol. -/
theorem refineRel_one_iff (D : PartialDFA α) (q₁ q₂ : ℕ) :
    refineRel D 1 q₁ q₂ ↔
      D.signature q₁ = D.signature q₂ ∧
        ∀ i : α, optionRel (fun a b ↦ D.signature a = D.signature b)
          (D.trans q₁ i) (D.trans q₂ i) :=
  Iff.rfl

/-- Unexplored states are isolated in singleton blocks at every refinement step
(`main.tex:376-377`). -/
theorem refineRel_unexplored_iff {D : PartialDFA α} {k q₁ q₂ : ℕ} (hq₁ : q₁ ∉ D.explored) :
    refineRel D k q₁ q₂ ↔ q₁ = q₂ :=
  ⟨fun h ↦ eq_of_signature_eq_of_not_explored hq₁ (signature_eq_of_refineRel h),
    fun h ↦ h ▸ (refineRel_equivalence D k).refl q₁⟩

/-- Stabilized signature-respecting equivalence relation on a `PartialDFA`:
defined at depth `D.states.card`, where partition refinement has guaranteed stabilization. -/
@[expose]
def refineEquiv (D : PartialDFA α) (q₁ q₂ : ℕ) : Prop :=
  refineRel D D.states.card q₁ q₂

instance instDecidableRefineEquiv [Fintype α] (D : PartialDFA α) :
    DecidableRel (refineEquiv D) :=
  instDecidableRefineRel D D.states.card

/-- `refineEquiv D` is an equivalence relation. -/
theorem refineEquiv_equivalence (D : PartialDFA α) : Equivalence (refineEquiv D) :=
  refineRel_equivalence D D.states.card

private noncomputable def blockOf (D : PartialDFA α) (k q : ℕ) : Finset ℕ := by
  classical
  exact D.states.filter (refineRel D k q)

private noncomputable def partitionOf (D : PartialDFA α) (k : ℕ) : Finset (Finset ℕ) :=
  D.states.image (blockOf D k)

private lemma mem_blockOf_iff {D : PartialDFA α} {k q r : ℕ} :
    r ∈ blockOf D k q ↔ r ∈ D.states ∧ refineRel D k q r := by
  classical
  simp [blockOf]

private lemma mem_blockOf_self {D : PartialDFA α} {k q : ℕ} (hq : q ∈ D.states) :
    q ∈ blockOf D k q :=
  mem_blockOf_iff.mpr ⟨hq, (refineRel_equivalence D k).refl q⟩

private lemma blockOf_eq_iff {D : PartialDFA α} {k q₁ q₂ : ℕ}
    (hq₂ : q₂ ∈ D.states) :
    blockOf D k q₁ = blockOf D k q₂ ↔ refineRel D k q₁ q₂ := by
  constructor
  · intro hEq
    have hmem : q₂ ∈ blockOf D k q₁ := hEq ▸ mem_blockOf_self hq₂
    exact (mem_blockOf_iff.mp hmem).2
  · intro hrel
    ext r
    simp only [mem_blockOf_iff]
    exact ⟨fun ⟨hr, h₁⟩ ↦ ⟨hr, (refineRel_equivalence D k).trans
      ((refineRel_equivalence D k).symm hrel) h₁⟩,
      fun ⟨hr, h₂⟩ ↦ ⟨hr, (refineRel_equivalence D k).trans hrel h₂⟩⟩

private lemma partitionOf_card_le (D : PartialDFA α) (k : ℕ) :
    (partitionOf D k).card ≤ D.states.card :=
  Finset.card_image_le

private lemma partitionOf_image_coarsen (D : PartialDFA α) (k : ℕ) :
    let coarsen : Finset ℕ → Finset ℕ :=
      fun B ↦ if h : B.Nonempty then blockOf D k (B.min' h) else ∅
    (partitionOf D (k + 1)).image coarsen = partitionOf D k := by
  intro coarsen
  ext B
  simp only [Finset.mem_image, partitionOf]
  constructor
  · rintro ⟨B', ⟨q, hq, rfl⟩, rfl⟩
    have hnon : (blockOf D (k + 1) q).Nonempty := ⟨q, mem_blockOf_self hq⟩
    have hm_mem : (blockOf D (k + 1) q).min' hnon ∈ blockOf D (k + 1) q := Finset.min'_mem _ hnon
    have hm_st : (blockOf D (k + 1) q).min' hnon ∈ D.states := (mem_blockOf_iff.mp hm_mem).1
    have hrel : refineRel D k q ((blockOf D (k + 1) q).min' hnon) :=
      ((mem_blockOf_iff.mp hm_mem).2).1
    refine ⟨q, hq, ?_⟩
    simp only [coarsen, hnon, ↓reduceDIte]
    exact (blockOf_eq_iff hm_st).mpr hrel
  · rintro ⟨q, hq, rfl⟩
    refine ⟨blockOf D (k + 1) q, ⟨q, hq, rfl⟩, ?_⟩
    have hnon : (blockOf D (k + 1) q).Nonempty := ⟨q, mem_blockOf_self hq⟩
    have hm_mem : (blockOf D (k + 1) q).min' hnon ∈ blockOf D (k + 1) q := Finset.min'_mem _ hnon
    have hm_st : (blockOf D (k + 1) q).min' hnon ∈ D.states := (mem_blockOf_iff.mp hm_mem).1
    have hrel : refineRel D k q ((blockOf D (k + 1) q).min' hnon) :=
      ((mem_blockOf_iff.mp hm_mem).2).1
    simp only [coarsen, hnon, ↓reduceDIte]
    exact ((blockOf_eq_iff hm_st).mpr hrel).symm

private lemma partitionOf_card_lt_of_strict (D : PartialDFA α) (k : ℕ)
    {q₁ q₂ : ℕ} (hq₁ : q₁ ∈ D.states) (hq₂ : q₂ ∈ D.states)
    (hrel : refineRel D k q₁ q₂) (hnot : ¬ refineRel D (k + 1) q₁ q₂) :
    (partitionOf D k).card < (partitionOf D (k + 1)).card := by
  let coarsen : Finset ℕ → Finset ℕ :=
    fun B ↦ if h : B.Nonempty then blockOf D k (B.min' h) else ∅
  have himg : (partitionOf D (k + 1)).image coarsen = partitionOf D k :=
    partitionOf_image_coarsen D k
  have hle : ((partitionOf D (k + 1)).image coarsen).card ≤ (partitionOf D (k + 1)).card :=
    Finset.card_image_le
  rw [himg] at hle
  refine lt_of_le_of_ne hle ?_
  intro hEq
  have hinj : Set.InjOn coarsen (partitionOf D (k + 1) : Set (Finset ℕ)) :=
    Finset.card_image_iff.mp (by rw [himg, hEq])
  have hB₁ : blockOf D (k + 1) q₁ ∈ (partitionOf D (k + 1) : Set (Finset ℕ)) :=
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q₁, hq₁, rfl⟩)
  have hB₂ : blockOf D (k + 1) q₂ ∈ (partitionOf D (k + 1) : Set (Finset ℕ)) :=
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q₂, hq₂, rfl⟩)
  have hcoarsen_eq : ∀ q ∈ D.states, coarsen (blockOf D (k + 1) q) = blockOf D k q := by
    intro q hq
    have hnon : (blockOf D (k + 1) q).Nonempty := ⟨q, mem_blockOf_self hq⟩
    have hm_mem : (blockOf D (k + 1) q).min' hnon ∈ blockOf D (k + 1) q := Finset.min'_mem _ hnon
    have hm_st : (blockOf D (k + 1) q).min' hnon ∈ D.states := (mem_blockOf_iff.mp hm_mem).1
    have hr : refineRel D k q ((blockOf D (k + 1) q).min' hnon) :=
      ((mem_blockOf_iff.mp hm_mem).2).1
    simp only [coarsen, hnon, ↓reduceDIte]
    exact ((blockOf_eq_iff hm_st).mpr hr).symm
  have hfeq : coarsen (blockOf D (k + 1) q₁) = coarsen (blockOf D (k + 1) q₂) := by
    rw [hcoarsen_eq q₁ hq₁, hcoarsen_eq q₂ hq₂]
    exact (blockOf_eq_iff hq₂).mpr hrel
  have hBeq : blockOf D (k + 1) q₁ = blockOf D (k + 1) q₂ := hinj hB₁ hB₂ hfeq
  exact hnot ((blockOf_eq_iff hq₂).mp hBeq)

private lemma refineRel_propagate (D : PartialDFA α) (hwf : D.WellFormed) (k : ℕ)
    (hstab : ∀ q₁ ∈ D.states, ∀ q₂ ∈ D.states, refineRel D k q₁ q₂ → refineRel D (k + 1) q₁ q₂) :
    ∀ m : ℕ, ∀ q₁ ∈ D.states, ∀ q₂ ∈ D.states,
      refineRel D (k + m) q₁ q₂ ↔ refineRel D k q₁ q₂ := by
  intro m
  induction m with
  | zero => intro _ _ _ _; exact Iff.rfl
  | succ m ih =>
    intro q₁ hq₁ q₂ hq₂
    constructor
    · intro h
      exact (ih q₁ hq₁ q₂ hq₂).mp h.1
    · intro h
      have hkm : refineRel D (k + m) q₁ q₂ := (ih q₁ hq₁ q₂ hq₂).mpr h
      refine ⟨hkm, fun i ↦ ?_⟩
      have hstep := (hstab q₁ hq₁ q₂ hq₂ h).2 i
      cases h₁ : D.trans q₁ i with
      | none =>
        cases h₂ : D.trans q₂ i with
        | none => trivial
        | some _ => rw [h₁, h₂] at hstep; exact hstep.elim
      | some r₁ =>
        cases h₂ : D.trans q₂ i with
        | none => rw [h₁, h₂] at hstep; exact hstep.elim
        | some r₂ =>
          rw [h₁, h₂] at hstep
          exact (ih r₁ (hwf.trans_closed q₁ hq₁ i r₁ h₁)
            r₂ (hwf.trans_closed q₂ hq₂ i r₂ h₂)).mpr hstep

/-- Partition refinement stabilizes within at most `D.states.card` steps on `D.states`. -/
theorem refineEquiv_stabilizes (D : PartialDFA α) (hwf : D.WellFormed)
    {q₁ q₂ : ℕ} (hq₁ : q₁ ∈ D.states) (hq₂ : q₂ ∈ D.states) :
    refineRel D (D.states.card + 1) q₁ q₂ ↔ refineEquiv D q₁ q₂ := by
  constructor
  · exact fun h ↦ h.1
  · intro hrel
    by_contra hnot
    have hstrict : ∀ j ≤ D.states.card,
        ∃ a ∈ D.states, ∃ b ∈ D.states, refineRel D j a b ∧ ¬ refineRel D (j + 1) a b := by
      intro j hj
      by_contra hno
      push Not at hno
      have hprop := refineRel_propagate D hwf j hno
      have hN : D.states.card = j + (D.states.card - j) := (Nat.add_sub_of_le hj).symm
      have hN1 : D.states.card + 1 = j + (D.states.card - j + 1) := by omega
      have h₁ : refineRel D j q₁ q₂ := by
        rw [← hprop (D.states.card - j) q₁ hq₁ q₂ hq₂, ← hN]
        exact hrel
      have h₂ : refineRel D (D.states.card + 1) q₁ q₂ := by
        rw [hN1, hprop (D.states.card - j + 1) q₁ hq₁ q₂ hq₂]
        exact h₁
      exact hnot h₂
    have hcard_lb : ∀ j ≤ D.states.card + 1, j + 1 ≤ (partitionOf D j).card := by
      intro j
      induction j with
      | zero =>
        intro _
        have hmem : blockOf D 0 q₁ ∈ partitionOf D 0 :=
          Finset.mem_image.mpr ⟨q₁, hq₁, rfl⟩
        exact Finset.card_pos.mpr ⟨_, hmem⟩
      | succ j ih =>
        intro hj
        obtain ⟨a, ha, b, hb, hab, hnab⟩ := hstrict j (by omega)
        have hlt := partitionOf_card_lt_of_strict D j ha hb hab hnab
        have hprev := ih (by omega)
        omega
    have hboom := hcard_lb D.states.card (Nat.le_succ _)
    have htop := partitionOf_card_le D D.states.card
    omega

/-- `refineEquiv D` is a transition congruence on `D.states` (treating `none` as the implicit sink
state from `main.tex:356`). -/
theorem refineEquiv_trans {D : PartialDFA α} (hwf : D.WellFormed)
    {q₁ q₂ : ℕ} (hq₁ : q₁ ∈ D.states) (hq₂ : q₂ ∈ D.states) (h : refineEquiv D q₁ q₂) (i : α) :
    optionRel (refineEquiv D) (D.trans q₁ i) (D.trans q₂ i) :=
  ((refineEquiv_stabilizes D hwf hq₁ hq₂).mpr h).2 i

/-- Unexplored states are never merged by `refineEquiv` (`main.tex:376-377`). -/
theorem refineEquiv_unexplored_iff {D : PartialDFA α} {q₁ q₂ : ℕ} (hq₁ : q₁ ∉ D.explored) :
    refineEquiv D q₁ q₂ ↔ q₁ = q₂ :=
  refineRel_unexplored_iff hq₁

/-- `refineEquiv D` is the coarsest `signature`-respecting transition congruence on `D.states`. -/
theorem le_refineEquiv_of_congr {D : PartialDFA α} (hwf : D.WellFormed) {R : ℕ → ℕ → Prop}
    (hsig : ∀ q₁ ∈ D.states, ∀ q₂ ∈ D.states, R q₁ q₂ → D.signature q₁ = D.signature q₂)
    (htr : ∀ q₁ ∈ D.states, ∀ q₂ ∈ D.states, R q₁ q₂ →
      ∀ i : α, optionRel R (D.trans q₁ i) (D.trans q₂ i))
    {q₁ q₂ : ℕ} (hq₁ : q₁ ∈ D.states) (hq₂ : q₂ ∈ D.states) (hR : R q₁ q₂) :
    refineEquiv D q₁ q₂ := by
  have hle : ∀ k, ∀ a ∈ D.states, ∀ b ∈ D.states, R a b → refineRel D k a b := by
    intro k
    induction k with
    | zero => exact hsig
    | succ k ih =>
      intro a ha b hb hab
      refine ⟨ih a ha b hb hab, fun i ↦ ?_⟩
      have hstep := htr a ha b hb hab i
      cases h₁ : D.trans a i with
      | none =>
        cases h₂ : D.trans b i with
        | none => trivial
        | some _ => rw [h₁, h₂] at hstep; exact hstep.elim
      | some r₁ =>
        cases h₂ : D.trans b i with
        | none => rw [h₁, h₂] at hstep; exact hstep.elim
        | some r₂ =>
          rw [h₁, h₂] at hstep
          exact ih r₁ (hwf.trans_closed a ha i r₁ h₁) r₂ (hwf.trans_closed b hb i r₂ h₂) hstep
  exact hle D.states.card q₁ hq₁ q₂ hq₂ hR

/-- Soundness of intermediate minimization (`main.tex:376-379`):
any two states merged by `refineEquiv` in a `LangConsistent` partial DFA have identical target
languages (`lang q₁ = lang q₂`), even when transitions lead to unexplored states. -/
theorem refineEquiv_lang_eq {D : PartialDFA α} (hwf : D.WellFormed)
    {L₀ : Language α} {lang : ℕ → Language α} (hcons : D.LangConsistent L₀ lang)
    {q₁ q₂ : ℕ} (hq₁ : q₁ ∈ D.states) (hq₂ : q₂ ∈ D.states) (h : refineEquiv D q₁ q₂) :
    lang q₁ = lang q₂ := by
  ext w
  induction w generalizing q₁ q₂ with
  | nil =>
    have hacc := (explored_and_accept_iff_of_signature_eq hq₁ hq₂
      (signature_eq_of_refineRel h)).2
    rw [← hcons.accept_iff q₁ hq₁, ← hcons.accept_iff q₂ hq₂]
    exact hacc
  | cons i xs ih =>
    by_cases he₁ : q₁ ∈ D.explored
    · have he₂ : q₂ ∈ D.explored :=
        (explored_and_accept_iff_of_signature_eq hq₁ hq₂ (signature_eq_of_refineRel h)).1.mp he₁
      obtain ⟨r₁, hr₁_mem, hr₁_tr, hr₁_lang⟩ := hcons.trans_explored q₁ he₁ i
      obtain ⟨r₂, hr₂_mem, hr₂_tr, hr₂_lang⟩ := hcons.trans_explored q₂ he₂ i
      have hrel := refineEquiv_trans hwf hq₁ hq₂ h i
      rw [hr₁_tr, hr₂_tr] at hrel
      have hih := ih hr₁_mem hr₂_mem hrel
      change xs ∈ (lang q₁).leftQuotient [i] ↔ xs ∈ (lang q₂).leftQuotient [i]
      rw [← hr₁_lang, ← hr₂_lang]
      exact hih
    · have hEq := (refineEquiv_unexplored_iff he₁).mp h
      subst hEq
      exact Iff.rfl

section ConcreteMinimize

variable [Fintype α]

/-- Canonical block representative of state `q` under `refineEquiv D`:
the minimum state ID in `q`'s equivalence class within `D.states`. -/
@[expose]
def refineRep (D : PartialDFA α) (q : ℕ) : ℕ :=
  if h : q ∈ D.states then
    (D.states.filter (refineEquiv D q)).min' ⟨q, Finset.mem_filter.mpr
      ⟨h, (refineEquiv_equivalence D).refl q⟩⟩
  else q

/-- For `q ∈ D.states`, `refineRep D q ∈ D.states` and `refineEquiv D q (refineRep D q)`. -/
theorem refineRep_spec {D : PartialDFA α} {q : ℕ} (hq : q ∈ D.states) :
    refineRep D q ∈ D.states ∧ refineEquiv D q (refineRep D q) := by
  simp only [refineRep, hq, ↓reduceDIte]
  exact Finset.mem_filter.mp (Finset.min'_mem _ _)

/-- Two active states have the same canonical representative iff they are `refineEquiv`. -/
theorem refineRep_eq_iff {D : PartialDFA α} {q₁ q₂ : ℕ}
    (hq₁ : q₁ ∈ D.states) (hq₂ : q₂ ∈ D.states) :
    refineRep D q₁ = refineRep D q₂ ↔ refineEquiv D q₁ q₂ := by
  constructor
  · intro hEq
    have h₁ := (refineRep_spec hq₁).2
    have h₂ := (refineRep_spec hq₂).2
    rw [hEq] at h₁
    exact (refineEquiv_equivalence D).trans h₁ ((refineEquiv_equivalence D).symm h₂)
  · intro hrel
    simp only [refineRep, hq₁, hq₂, ↓reduceDIte]
    have hfilter : D.states.filter (refineEquiv D q₁) = D.states.filter (refineEquiv D q₂) := by
      ext r
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hr, h₁⟩ ↦ ⟨hr, (refineEquiv_equivalence D).trans
        ((refineEquiv_equivalence D).symm hrel) h₁⟩,
        fun ⟨hr, h₂⟩ ↦ ⟨hr, (refineEquiv_equivalence D).trans hrel h₂⟩⟩
    congr 1

/-- `refineRep D` is idempotent on `D.states`. -/
theorem refineRep_idem {D : PartialDFA α} {q : ℕ} (hq : q ∈ D.states) :
    refineRep D (refineRep D q) = refineRep D q :=
  (refineRep_eq_iff (refineRep_spec hq).1 hq).mpr
    ((refineEquiv_equivalence D).symm (refineRep_spec hq).2)

/-- Every unexplored state is fixed by `refineRep D` (`main.tex:376-377`). -/
theorem refineRep_unexplored {D : PartialDFA α} {q : ℕ} (hq : q ∉ D.explored) :
    refineRep D q = q := by
  by_cases hmem : q ∈ D.states
  · exact ((refineEquiv_unexplored_iff hq).mp (refineRep_spec hmem).2).symm
  · simp [refineRep, hmem]

/-- `refineRep D` preserves membership in `D.explored`. -/
theorem refineRep_explored_iff {D : PartialDFA α} {q : ℕ}
    (hq : q ∈ D.states) : refineRep D q ∈ D.explored ↔ q ∈ D.explored := by
  have hspec := refineRep_spec hq
  exact (explored_and_accept_iff_of_signature_eq hq hspec.1
    (signature_eq_of_refineRel hspec.2)).1.symm

/-- `refineRep D` preserves membership in `D.accept`. -/
theorem refineRep_accept_iff {D : PartialDFA α} {q : ℕ}
    (hq : q ∈ D.states) : refineRep D q ∈ D.accept ↔ q ∈ D.accept := by
  have hspec := refineRep_spec hq
  exact (explored_and_accept_iff_of_signature_eq hq hspec.1
    (signature_eq_of_refineRel hspec.2)).2.symm

/-- Concrete signature-respecting minimization of a `PartialDFA` (`main.tex:322-324, 355-358`):
quotients `D` by `refineEquiv D` using canonical representatives `refineRep D`, and returns the
minimized `PartialDFA` together with the list of merged pairs `(rep q, q)` for `UNIFY`. -/
@[expose]
def minimize (D : PartialDFA α) : PartialDFA α × List (ℕ × ℕ) :=
  let rep := refineRep D
  let states' := D.states.image rep
  let D' : PartialDFA α :=
    { states := states'
      start := rep D.start
      accept := D.accept.image rep
      explored := D.explored.image rep
      trans := fun q i ↦ if q ∈ states' then (D.trans q i).map rep else none
      cntr := D.cntr }
  let pairs := ((List.range (D.cntr + 1)).filter (fun q ↦ q ∈ D.states ∧ rep q ≠ q)).map
    (fun q ↦ (rep q, q))
  (D', pairs)

/-- Exact characterization of the merged pairs `(s', t')` returned by `D.minimize` for `UNIFY`. -/
theorem mem_minimize_pairs_iff (D : PartialDFA α) (hwf : D.WellFormed) (s' t' : ℕ) :
    (s', t') ∈ (D.minimize).2 ↔ t' ∈ D.states ∧ s' = refineRep D t' ∧ s' ≠ t' := by
  simp only [minimize, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨q, ⟨_, hq, hne⟩, hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact ⟨hq, rfl, hne⟩
  · rintro ⟨ht, rfl, hne⟩
    exact ⟨t', ⟨Nat.lt_succ_of_le (hwf.le_cntr t' ht), ht, hne⟩, rfl⟩

/-- Every pair `(s', t')` emitted by `D.minimize` merges two explored states (`main.tex:377-378`)
with `s'` surviving in `(D.minimize).1.states` and `t'` removed from `(D.minimize).1.states`. -/
theorem minimize_pairs_explored {D : PartialDFA α} (hwf : D.WellFormed)
    {s' t' : ℕ} (hp : (s', t') ∈ (D.minimize).2) :
    s' ∈ (D.minimize).1.states ∧ s' ∈ D.explored ∧ t' ∈ D.explored ∧
      t' ∉ (D.minimize).1.states ∧ refineEquiv D s' t' := by
  rcases (mem_minimize_pairs_iff D hwf s' t').mp hp with ⟨ht, rfl, hne⟩
  have hte : t' ∈ D.explored := by
    by_contra hnot
    exact hne (refineRep_unexplored hnot)
  have hse : refineRep D t' ∈ D.explored := (refineRep_explored_iff ht).mpr hte
  have hs_mem : refineRep D t' ∈ (D.minimize).1.states := Finset.mem_image.mpr ⟨t', ht, rfl⟩
  have ht_not : t' ∉ (D.minimize).1.states := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨q, hq, hqt⟩
    have hre : refineRep D t' = t' := by
      rw [← hqt]
      exact refineRep_idem hq
    exact hne hre
  exact ⟨hs_mem, hse, hte, ht_not, (refineEquiv_equivalence D).symm (refineRep_spec ht).2⟩

/-- Membership in `(D.minimize).1.states` is equivalent to being a fixed point of `refineRep D` in
`D.states`. -/
theorem mem_minimize_states_iff {D : PartialDFA α} {q : ℕ} :
    q ∈ (D.minimize).1.states ↔ q ∈ D.states ∧ refineRep D q = q := by
  simp only [minimize, Finset.mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨(refineRep_spec hr).1, refineRep_idem hr⟩
  · rintro ⟨hq, hfix⟩
    exact ⟨q, hq, hfix⟩

/-- `D.minimize` preserves `WellFormed`. -/
theorem minimize_wellFormed (D : PartialDFA α) (hwf : D.WellFormed) :
    (D.minimize).1.WellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨D.start, hwf.start_mem, rfl⟩
  · exact Finset.image_subset_image hwf.accept_sub
  · exact Finset.image_subset_image hwf.explored_sub
  · intro q hq
    exact hwf.le_cntr q (mem_minimize_states_iff.mp hq).1
  · intro q hq i
    rcases Finset.mem_image.mp hq with ⟨q₀, hq₀e, rfl⟩
    have hq₀s : q₀ ∈ D.states := hwf.explored_sub hq₀e
    have hrep_e : refineRep D q₀ ∈ D.explored := (refineRep_explored_iff hq₀s).mpr hq₀e
    obtain ⟨r, hr_s, hr_tr⟩ := hwf.explored_total (refineRep D q₀) hrep_e i
    refine ⟨refineRep D r, Finset.mem_image.mpr ⟨r, hr_s, rfl⟩, ?_⟩
    have hmem' : refineRep D q₀ ∈ (D.minimize).1.states :=
      Finset.mem_image.mpr ⟨q₀, hq₀s, rfl⟩
    simp only [minimize] at hmem' ⊢
    simp only [hmem', ↓reduceIte, hr_tr, Option.map_some]
  · intro q _ i r htr
    simp only [minimize] at htr
    split_ifs at htr with hq'
    cases horig : D.trans q i with
    | none => rw [horig] at htr; cases htr
    | some r₀ =>
      rw [horig] at htr
      have hEq : refineRep D r₀ = r := Option.some.inj htr
      subst hEq
      have hqs : q ∈ D.states := (mem_minimize_states_iff.mp hq').1
      exact Finset.mem_image.mpr ⟨r₀, hwf.trans_closed q hqs i r₀ horig, rfl⟩

/-- `D.minimize` preserves `LangConsistent L₀ lang` with the exact same `lang` map
(`main.tex:378-379`). -/
theorem minimize_langConsistent (D : PartialDFA α) (hwf : D.WellFormed)
    {L₀ : Language α} {lang : ℕ → Language α} (hcons : D.LangConsistent L₀ lang) :
    (D.minimize).1.LangConsistent L₀ lang := by
  refine ⟨?_, ?_, ?_⟩
  · have hEq := refineEquiv_lang_eq hwf hcons hwf.start_mem (refineRep_spec hwf.start_mem).1
      (refineRep_spec hwf.start_mem).2
    exact hEq.symm.trans hcons.start_lang
  · intro q hq
    rcases mem_minimize_states_iff.mp hq with ⟨hqs, hfix⟩
    have hacc_iff : q ∈ (D.minimize).1.accept ↔ q ∈ D.accept := by
      simp only [minimize, Finset.mem_image]
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact (refineRep_accept_iff (hwf.accept_sub hr)).mpr hr
      · intro hqa
        exact ⟨q, hqa, hfix⟩
    rw [hacc_iff]
    exact hcons.accept_iff q hqs
  · intro q hq i
    rcases Finset.mem_image.mp hq with ⟨q₀, hq₀e, rfl⟩
    have hq₀s : q₀ ∈ D.states := hwf.explored_sub hq₀e
    have hrep_e : refineRep D q₀ ∈ D.explored := (refineRep_explored_iff hq₀s).mpr hq₀e
    obtain ⟨r, hr_s, hr_tr, hr_lang⟩ := hcons.trans_explored (refineRep D q₀) hrep_e i
    have hrep_lang : lang (refineRep D r) = lang r :=
      (refineEquiv_lang_eq hwf hcons hr_s (refineRep_spec hr_s).1 (refineRep_spec hr_s).2).symm
    refine ⟨refineRep D r, Finset.mem_image.mpr ⟨r, hr_s, rfl⟩, ?_, hrep_lang.trans hr_lang⟩
    have hmem' : refineRep D q₀ ∈ (D.minimize).1.states :=
      Finset.mem_image.mpr ⟨q₀, hq₀s, rfl⟩
    simp only [minimize] at hmem' ⊢
    simp only [hmem', ↓reduceIte, hr_tr, Option.map_some]

/-- `D.minimize` preserves full exploration (`states ⊆ explored`). -/
theorem minimize_explored_of_explored (D : PartialDFA α) (htot : D.states ⊆ D.explored) :
    (D.minimize).1.states ⊆ (D.minimize).1.explored :=
  Finset.image_subset_image htot

/-- `D.minimize` preserves transitions along `refineRep D` in `toNAFinAcc`. -/
theorem minimize_mtr_of_mtr (D : PartialDFA α) (hwf : D.WellFormed)
    {q r : ℕ} {w : List α} (hmtr : D.toNAFinAcc.MTr q w r) :
    (D.minimize).1.toNAFinAcc.MTr (refineRep D q) w (refineRep D r) := by
  induction hmtr with
  | refl => exact MTr.refl
  | @stepL a i b xs c htr _ ih =>
    change a ∈ D.states ∧ D.trans a i = some b at htr
    have ha : a ∈ D.states := htr.1
    have hb : b ∈ D.states := hwf.trans_closed a ha i b htr.2
    have hrep_a : refineRep D a ∈ D.states := (refineRep_spec ha).1
    have htrans_rel := refineEquiv_trans hwf ha hrep_a (refineRep_spec ha).2 i
    rw [htr.2] at htrans_rel
    cases hrep_tr : D.trans (refineRep D a) i with
    | none => rw [hrep_tr] at htrans_rel; exact htrans_rel.elim
    | some b' =>
      rw [hrep_tr] at htrans_rel
      have hb' : b' ∈ D.states := hwf.trans_closed (refineRep D a) hrep_a i b' hrep_tr
      have hrep_b : refineRep D b' = refineRep D b :=
        ((refineRep_eq_iff hb hb').mpr htrans_rel).symm
      have ha' : refineRep D a ∈ (D.minimize).1.states := Finset.mem_image.mpr ⟨a, ha, rfl⟩
      have hstep : (D.minimize).1.toNAFinAcc.Tr (refineRep D a) i (refineRep D b) := by
        refine ⟨ha', ?_⟩
        simp only [minimize] at ha' ⊢
        simp only [ha', ↓reduceIte, hrep_tr, Option.map_some, hrep_b]
      exact MTr.stepL hstep ih

/-- `refineRep D q` is the minimum state in the `refineEquiv D`-class of `q` on `D.states`. -/
theorem refineRep_le {D : PartialDFA α} {q r : ℕ}
    (hq : q ∈ D.states) (hr : r ∈ D.states) (hrel : refineEquiv D q r) :
    refineRep D q ≤ r := by
  simp only [refineRep, hq, ↓reduceDIte]
  exact Finset.min'_le _ r (Finset.mem_filter.mpr ⟨hr, hrel⟩)

/-- `D.minimize` preserves reachability of all active states. -/
theorem minimize_all_reachable (D : PartialDFA α) (hwf : D.WellFormed)
    (hreach : ∀ q ∈ D.states, D.Reachable q) :
    ∀ q ∈ (D.minimize).1.states, (D.minimize).1.Reachable q := by
  intro q hq
  rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
  rcases hreach q₀ hq₀ with ⟨w, hw⟩
  exact ⟨w, minimize_mtr_of_mtr D hwf hw⟩

/-- Second projections of the merge-pair list `(D.minimize).2` equal the filtered range of
non-representative active states. -/
theorem minimize_pairs_map_snd (D : PartialDFA α) :
    (D.minimize).2.map Prod.snd =
      (List.range (D.cntr + 1)).filter (fun q ↦ decide (q ∈ D.states ∧ D.refineRep q ≠ q)) := by
  simp [minimize, List.map_map, Function.comp_def]

/-- Substituting an explicit representative function `rep` agreeing with `D.refineRep` on
`D.states` simplifies `D.minimize` componentwise. -/
theorem minimize_eq_of_refineRep_eq {D : PartialDFA α} {rep : ℕ → ℕ}
    (hstart : D.start ∈ D.states) (hacc : D.accept ⊆ D.states) (hexp : D.explored ⊆ D.states)
    (hclosed : ∀ q ∈ D.states, ∀ i : α, ∀ t, D.trans q i = some t → t ∈ D.states)
    (hrep : ∀ q ∈ D.states, D.refineRep q = rep q)
    (hrep_mem : ∀ q ∈ D.states, rep q ∈ D.states) :
    D.minimize =
      ({ states := D.states.image rep
         start := rep D.start
         accept := D.accept.image rep
         explored := D.explored.image rep
         trans := fun q i ↦ if q ∈ D.states.image rep then (D.trans q i).map rep else none
         cntr := D.cntr },
       ((List.range (D.cntr + 1)).filter (fun q ↦ decide (q ∈ D.states ∧ rep q ≠ q))).map
         (fun q ↦ (rep q, q))) := by
  have hstates : D.states.image D.refineRep = D.states.image rep := Finset.image_congr hrep
  have hpairs : (D.minimize).2 =
      ((List.range (D.cntr + 1)).filter (fun q ↦ decide (q ∈ D.states ∧ rep q ≠ q))).map
        (fun q ↦ (rep q, q)) := by
    unfold minimize
    dsimp only
    have hfilt : (List.range (D.cntr + 1)).filter
        (fun q ↦ decide (q ∈ D.states ∧ D.refineRep q ≠ q)) =
        (List.range (D.cntr + 1)).filter (fun q ↦ decide (q ∈ D.states ∧ rep q ≠ q)) := by
      refine List.filter_congr fun q _ ↦ ?_
      by_cases hq : q ∈ D.states <;> simp [hq, hrep]
    rw [hfilt]
    refine List.map_congr_left fun q hq ↦ ?_
    have hqD : q ∈ D.states := (of_decide_eq_true (List.mem_filter.mp hq).2).1
    rw [hrep q hqD]
  refine Prod.ext ?_ hpairs
  unfold minimize
  dsimp only
  apply PartialDFA.ext
  · exact hstates
  · exact hrep D.start hstart
  · exact Finset.image_congr (fun q hq ↦ hrep q (hacc hq))
  · exact Finset.image_congr (fun q hq ↦ hrep q (hexp hq))
  · funext q i
    dsimp only
    rw [hstates]
    split_ifs with hq
    · rcases Finset.mem_image.mp hq with ⟨u, hu, rfl⟩
      have hru : rep u ∈ D.states := hrep_mem u hu
      cases ht : D.trans (rep u) i with
      | none => rfl
      | some t => simp only [Option.map_some, hrep t (hclosed (rep u) hru i t ht)]
    · rfl
  · rfl

end ConcreteMinimize

/-- Final minimization theorem (`main.tex:362-363`):
if `D` is a well-formed, fully explored, reachable `PartialDFA` over a finite alphabet `α`, then
`(D.minimize).1.toDAFinAcc` is a canonical minimal DFA accepting `language D.toNAFinAcc`. -/
theorem minimize_isMinimal_of_explored {α : Type} [Fintype α] (D : PartialDFA α)
    (hwf : D.WellFormed) (htot : D.states ⊆ D.explored)
    (hreach : ∀ q ∈ D.states, D.Reachable q) :
    ((D.minimize).1.toDAFinAcc (minimize_wellFormed D hwf)
      (minimize_explored_of_explored D htot)).IsMinimalAutomaton (language D.toNAFinAcc) := by
  let D' := (D.minimize).1
  have hwf' : D'.WellFormed := minimize_wellFormed D hwf
  have htot' : D'.states ⊆ D'.explored := minimize_explored_of_explored D htot
  let M := D.toDAFinAcc hwf htot
  let M' := D'.toDAFinAcc hwf' htot'
  let lang : ℕ → Language α := fun q ↦
    if hq : q ∈ D.states then stateLang M.toNAFinAcc ⟨q, hq⟩ else 0
  have hconsD : D.LangConsistent (language D.toNAFinAcc) lang := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [lang, hwf.start_mem, ↓reduceDIte]
      rw [← language_toDAFinAcc_eq_toNAFinAcc D hwf htot]
      ext w
      exact mem_stateLang_daFinAcc M ⟨D.start, hwf.start_mem⟩ w
    · intro q hq
      simp only [lang, hq, ↓reduceDIte, mem_stateLang_daFinAcc]
      rfl
    · intro q hqe i
      have hqs : q ∈ D.states := hwf.explored_sub hqe
      obtain ⟨r, hrs, hrtr⟩ := hwf.explored_total q hqe i
      refine ⟨r, hrs, hrtr, ?_⟩
      simp only [lang, hrs, hqs, ↓reduceDIte]
      ext w
      rw [Language.mem_leftQuotient, mem_stateLang_daFinAcc, mem_stateLang_daFinAcc]
      have hstep : M.tr ⟨q, hqs⟩ i = ⟨r, hrs⟩ :=
        Subtype.ext (toDAFinAcc_tr_eq D hwf htot ⟨q, hqs⟩ i hrtr)
      change M.mtr ⟨r, hrs⟩ w ∈ M.accept ↔ M.mtr (M.tr ⟨q, hqs⟩ i) w ∈ M.accept
      rw [hstep]
  have hcons' : D'.LangConsistent (language D.toNAFinAcc) lang :=
    minimize_langConsistent D hwf hconsD
  have hlang' : language M' = language D.toNAFinAcc :=
    language_toDAFinAcc_eq D' hwf' htot' hcons'
  refine ⟨hlang', ?_⟩
  have hle : Nat.card (language D.toNAFinAcc).NerodeQuotient ≤
      Nat.card {q : ℕ // q ∈ D'.states} := by
    rw [← hlang']
    exact Language.dfa_num_state_min (M := M')
  have hreach' : ∀ s : {q : ℕ // q ∈ D'.states}, ∃ w : List α, M'.mtr M'.start w = s := by
    intro s
    obtain ⟨w, hw⟩ := minimize_all_reachable D hwf hreach s.val s.prop
    refine ⟨w, Subtype.ext ?_⟩
    have hm : ∀ (u : List α) (a : {q : ℕ // q ∈ D'.states}) (b : ℕ),
        D'.toNAFinAcc.MTr a.val u b → (M'.mtr a u).val = b := by
      intro u
      induction u with
      | nil =>
        intro a b h
        exact LTS.MTr.nil_eq D'.toNAFinAcc.toLTS h
      | cons i xs ih =>
        intro a b h
        rcases LTS.MTr.cons_iff.mp h with ⟨c, htr, hrest⟩
        change a.val ∈ D'.states ∧ D'.trans a.val i = some c at htr
        have hc : c ∈ D'.states := hwf'.trans_closed a.val a.prop i c htr.2
        have hstep : M'.tr a i = ⟨c, hc⟩ :=
          Subtype.ext (toDAFinAcc_tr_eq D' hwf' htot' a i htr.2)
        change (M'.mtr (M'.tr a i) xs).val = b
        rw [hstep]
        exact ih ⟨c, hc⟩ b hrest
    exact hm w M'.start s.val hw
  classical
  let witness : {q : ℕ // q ∈ D'.states} → List α := fun s ↦ Classical.choose (hreach' s)
  have hwitness : ∀ s, M'.mtr M'.start (witness s) = s := fun s ↦ Classical.choose_spec (hreach' s)
  let f : {q : ℕ // q ∈ D'.states} → (language D.toNAFinAcc).NerodeQuotient :=
    fun s ↦ ⟦witness s⟧
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ hEq
    have hner : ((language D.toNAFinAcc).NerodeCongruence).r (witness s₁) (witness s₂) :=
      Quotient.exact hEq
    rw [← hlang', Language.da_nerodeCongruence_iff M', hwitness s₁, hwitness s₂] at hner
    have hlang_eq : lang s₁.val = lang s₂.val := by
      rw [← stateLang_toDAFinAcc_eq D' hwf' htot' hcons' s₁,
        ← stateLang_toDAFinAcc_eq D' hwf' htot' hcons' s₂]
      ext z
      rw [mem_stateLang_daFinAcc, mem_stateLang_daFinAcc]
      exact hner z
    have hs₁D : s₁.val ∈ D.states ∧ refineRep D s₁.val = s₁.val :=
      mem_minimize_states_iff.mp s₁.prop
    have hs₂D : s₂.val ∈ D.states ∧ refineRep D s₂.val = s₂.val :=
      mem_minimize_states_iff.mp s₂.prop
    have hlang_congr : refineEquiv D s₁.val s₂.val := by
      refine le_refineEquiv_of_congr hwf (R := fun a b ↦ lang a = lang b) ?_ ?_
        hs₁D.1 hs₂D.1 hlang_eq
      · intro a ha b hb hab
        have hae : a ∈ D.explored := htot ha
        have hbe : b ∈ D.explored := htot hb
        have hacc : a ∈ D.accept ↔ b ∈ D.accept := by
          rw [hconsD.accept_iff a ha, hconsD.accept_iff b hb, hab]
        by_cases haa : a ∈ D.accept
        · simp [signature, hae, hbe, haa, hacc.mp haa]
        · simp [signature, ha, hb, hae, hbe, haa, mt hacc.mpr haa]
      · intro a ha b hb hab i
        obtain ⟨ra, _, hra_tr, hra_lang⟩ := hconsD.trans_explored a (htot ha) i
        obtain ⟨rb, _, hrb_tr, hrb_lang⟩ := hconsD.trans_explored b (htot hb) i
        rw [hra_tr, hrb_tr]
        change lang ra = lang rb
        rw [hra_lang, hrb_lang, hab]
    have hrep_eq : refineRep D s₁.val = refineRep D s₂.val :=
      (refineRep_eq_iff hs₁D.1 hs₂D.1).mpr hlang_congr
    exact Subtype.ext (hs₁D.2.symm.trans (hrep_eq.trans hs₂D.2))
  have hge : Nat.card {q : ℕ // q ∈ D'.states} ≤
      Nat.card (language D.toNAFinAcc).NerodeQuotient := by
    have hreg : (language D.toNAFinAcc).IsRegular :=
      Cslib.Language.IsRegular.iff_dfa.mpr ⟨{q : ℕ // q ∈ D'.states}, inferInstance, M', hlang'⟩
    have : Finite (language D.toNAFinAcc).NerodeQuotient :=
      Language.IsRegular.finite_nerodeQuotient hreg
    exact Nat.card_le_card_of_injective f hf_inj
  exact le_antisymm hge hle

end PartialDFA

end SignatureMinimization

end Papers.arxiv_2505_10319
