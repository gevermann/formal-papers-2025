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

public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_2505_10319.PartialMinimize

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# The OTF Framework: Equivalence Registries, Algorithm 1, Termination, and Correctness

Formalizes Section 3 (The OTF Framework; `main.tex:233-380`) of John Nicol and Markus Frohme,
*Deconstructing Subset Construction -- Reducing While Determinizing* (`arXiv:2505.10319`),
including Definition 4 (Equivalence Registry, `main.tex:248-258`), Algorithm 1 (On-The-Fly
Determinization, `main.tex:275-330`), Section 3.2 (Termination and Correctness, `main.tex:366-380`),
and classic 1-to-1 subset construction recovery (`main.tex:261, 368`).

## Main definitions

* `Papers.arxiv_2505_10319.EquivalenceRegistry`: abstract registry interface supporting `init`,
  `get`, `put`, and `unify` (`main.tex:248-258`).
* `Papers.arxiv_2505_10319.RegistrySpec` and
  `Papers.arxiv_2505_10319.RegistryBindingPreserving`: operational soundness, liveness, coverage
  monotonicity, and unexplored-binding preservation laws for an equivalence registry.
* `Papers.arxiv_2505_10319.ThresholdPred`: stateful or stateless threshold predicate
  (`main.tex:239, 312, 350-352`).
* `Papers.arxiv_2505_10319.otfRun`: faithful formalization of Algorithm 1 (`main.tex:275-330`).
* `Papers.arxiv_2505_10319.hashRegistry` and `Papers.arxiv_2505_10319.hashRegistryNoOp`:
  one-to-one equivalence registries recovering classic subset construction (`main.tex:261, 368`).

## Main results

* `Papers.arxiv_2505_10319.otfRun_terminates_and_correct`: for any `RegistryBindingPreserving`
  registry and arbitrary threshold predicate, Algorithm 1 terminates in at most `2 ^ |S|`
  exploration iterations and returns a well-formed, fully explored, reachable DFA accepting
  `language A` (`main.tex:281, 366-380, 388`).
* `Papers.arxiv_2505_10319.otfCanonize_isMinimal`: Algorithm 1 followed by final minimization
  yields a canonical minimal DFA accepting `language A` (`main.tex:362-363`).
* `Papers.arxiv_2505_10319.hashRegistry_bindingPreserving` and
  `Papers.arxiv_2505_10319.subsetConstruction_via_otf`: classic 1-to-1 subset construction
  recovery (`main.tex:261, 368`).
-/

public section

namespace Papers.arxiv_2505_10319

open Cslib Cslib.Automata Cslib.Automata.Acceptor Cslib.LTS

section RegistryInterface

/-- Abstract equivalence registry interface (`main.tex:248-258`, Definition 4) mapping finite
metastates `Q : Finset S` to DFA state identifiers `ℕ`. -/
structure EquivalenceRegistry (S : Type*) [DecidableEq S] where
  /-- Internal state type of the registry. -/
  State : Type*
  /-- Initial empty registry state. -/
  init : State
  /-- `GET(Q)`: returns a language-equivalent active DFA state identifier, or `none`. -/
  get : State → Finset S → Option ℕ
  /-- `PUT(Q, q)`: binds metastate `Q` to fresh DFA state `q`. -/
  put : State → Finset S → ℕ → State
  /-- `UNIFY(s', t')`: merges equivalent DFA states `s'` (surviving) and `t'` (removed). -/
  unify : State → ℕ → ℕ → State

variable {S α : Type*} [DecidableEq S]

/-- Core operational soundness specification for an `EquivalenceRegistry` with respect to an NFA
`A`: language soundness, active-state liveness, and monotone coverage under `put` and `unify`. -/
structure RegistrySpec (A : NA.FinAcc S α) (reg : EquivalenceRegistry S) where
  /-- Internal registry invariant tracking active DFA states and their target languages. -/
  Inv : reg.State → Finset ℕ → (ℕ → Language α) → Prop
  /-- The initial registry satisfies `Inv` with no active states. -/
  init_inv : ∀ lang, Inv reg.init ∅ lang
  /-- Every returned representative is active and language-equivalent to `M` (`main.tex:253`). -/
  get_sound : ∀ {r active lang M q}, Inv r active lang → reg.get r M = some q →
    q ∈ active ∧ metastateLang A (M : Set S) = lang q
  /-- `PUT(M, n')` for an uncovered `M` and fresh `n'` preserves `Inv`. -/
  put_inv : ∀ {r active lang M n'}, Inv r active lang → reg.get r M = none → n' ∉ active →
    Inv (reg.put r M n') (insert n' active)
      (Function.update lang n' (metastateLang A (M : Set S)))
  /-- Immediately after `PUT(M, n')`, `GET(M)` returns `some n'`. -/
  put_get_self : ∀ {r active lang M n'}, Inv r active lang → reg.get r M = none → n' ∉ active →
    reg.get (reg.put r M n') M = some n'
  /-- `PUT` never un-covers any previously covered metastate. -/
  put_covers_mono : ∀ {r active lang M n' X}, Inv r active lang → reg.get r M = none →
    n' ∉ active → (reg.get r X).isSome → (reg.get (reg.put r M n') X).isSome
  /-- `UNIFY(s', t')` for distinct language-equivalent active states preserves `Inv`. -/
  unify_inv : ∀ {r active lang s' t'}, Inv r active lang →
    s' ∈ active → t' ∈ active → s' ≠ t' → lang s' = lang t' →
    Inv (reg.unify r s' t') (active.erase t') lang
  /-- `UNIFY` never un-covers any previously covered metastate. -/
  unify_covers_mono : ∀ {r active lang s' t' X}, Inv r active lang →
    s' ∈ active → t' ∈ active → s' ≠ t' → lang s' = lang t' →
    (reg.get r X).isSome → (reg.get (reg.unify r s' t') X).isSome

/-- Stronger registry law ensuring that queued unexplored bindings `GET(X) = some q` are
preserved across `put` and across `unify` of unrelated explored states `s', t' ≠ q`
(needed by Algorithm 1 line 14 `c' ← get_R(C)`). -/
structure RegistryBindingPreserving (A : NA.FinAcc S α) (reg : EquivalenceRegistry S)
    extends RegistrySpec A reg where
  /-- `PUT` for an uncovered metastate `M` does not alter existing `GET(X)` bindings. -/
  put_preserves_get : ∀ {r active lang M n' X q}, Inv r active lang →
    reg.get r M = none → n' ∉ active → reg.get r X = some q →
    reg.get (reg.put r M n') X = some q
  /-- `UNIFY(s', t')` does not alter `GET(X) = some q` when `q ∉ {s', t'}`. -/
  unify_preserves_other : ∀ {r active lang s' t' X q}, Inv r active lang →
    s' ∈ active → t' ∈ active → s' ≠ t' → lang s' = lang t' →
    q ≠ s' → q ≠ t' → reg.get r X = some q →
    reg.get (reg.unify r s' t') X = some q

/-- The initial empty registry returns `none` on every metastate. -/
theorem RegistrySpec.get_init_eq_none {A : NA.FinAcc S α} {reg : EquivalenceRegistry S}
    (hspec : RegistrySpec A reg) (M : Finset S) : reg.get reg.init M = none := by
  cases h : reg.get reg.init M with
  | none => rfl
  | some q =>
    have hmem := (hspec.get_sound (hspec.init_inv (fun _ ↦ 0)) h).1
    exact (Finset.notMem_empty q hmem).elim

end RegistryInterface

section ThresholdInterface

/-- Possibly stateful threshold predicate (`main.tex:239, 312, 350-352`) deciding whether to
trigger intermediate minimization on the current `PartialDFA`. -/
structure ThresholdPred (α : Type*) where
  /-- Internal threshold state (e.g., adaptive minimization interval). -/
  State : Type*
  /-- Initial threshold state. -/
  init : State
  /-- Evaluates whether minimization should trigger, returning the updated threshold state. -/
  check : State → PartialDFA α → Bool × State

/-- Constant-`false` threshold disabling intermediate minimizations (`main.tex:368, 508`). -/
@[expose]
def neverThreshold (α : Type*) : ThresholdPred α where
  State := Unit
  init := ()
  check _ _ := (false, ())

/-- Constant-`true` threshold triggering minimization after every exploration step. -/
@[expose]
def alwaysThreshold (α : Type*) : ThresholdPred α where
  State := Unit
  init := ()
  check _ _ := (true, ())

/-- Initial state of `alwaysThreshold`. -/
theorem alwaysThreshold_init (α : Type*) : (alwaysThreshold α).init = () := rfl

/-- `alwaysThreshold` always triggers minimization and leaves its `Unit` state unchanged. -/
theorem alwaysThreshold_check {α : Type*} (st : Unit) (D : PartialDFA α) :
    (alwaysThreshold α).check st D = (true, ()) := rfl

end ThresholdInterface

section FiniteNFAHelpers

/-- Finite-set one-symbol successor `δ(C, i)` of a metastate `C : Finset S` in `A`. -/
noncomputable def nfaStepFinset {S α : Type*} [Fintype S]
    (A : NA.FinAcc S α) (C : Finset S) (i : α) : Finset S := by
  classical
  exact Finset.univ.filter (fun t ↦ ∃ s ∈ C, A.Tr s i t)

/-- Coercion of `nfaStepFinset A C i` to `Set S` equals `A.setImage (C : Set S) i`. -/
theorem coe_nfaStepFinset {S α : Type*} [Fintype S]
    (A : NA.FinAcc S α) (C : Finset S) (i : α) :
    ((nfaStepFinset A C i : Finset S) : Set S) = A.setImage (C : Set S) i := by
  classical
  ext t
  simp [nfaStepFinset, LTS.mem_setImage]

/-- Finite initial metastate `S₀` of `A` as a `Finset S`. -/
noncomputable def nfaStartFinset {S α : Type*} [Fintype S] (A : NA.FinAcc S α) : Finset S := by
  classical
  exact Finset.univ.filter (fun s ↦ s ∈ A.start)

/-- Coercion of `nfaStartFinset A` to `Set S` equals `A.start`. -/
theorem coe_nfaStartFinset {S α : Type*} [Fintype S] (A : NA.FinAcc S α) :
    ((nfaStartFinset A : Finset S) : Set S) = A.start := by
  classical
  ext s
  simp [nfaStartFinset]

/-- Decidable acceptance test `Q ∩ F ≠ ∅` for a finite metastate `Q : Finset S`. -/
noncomputable def isAcceptingMetastate {S α : Type*} (A : NA.FinAcc S α) (Q : Finset S) : Bool := by
  classical
  exact decide (∃ s ∈ Q, s ∈ A.accept)

/-- `isAcceptingMetastate A Q = true` iff `[] ∈ metastateLang A Q`. -/
theorem isAcceptingMetastate_eq_true_iff {S α : Type*} (A : NA.FinAcc S α) (Q : Finset S) :
    isAcceptingMetastate A Q = true ↔ [] ∈ metastateLang A (Q : Set S) := by
  classical
  simp only [isAcceptingMetastate, decide_eq_true_eq, nil_mem_metastateLang_iff, Set.Nonempty,
    Set.mem_inter_iff, Finset.mem_coe]

/-- Apply `UNIFY(s', t')` across all merged state pairs emitted by `minimize`
(Algorithm 1 lines 322–324). -/
@[expose]
def applyUnifyPairs {S : Type*} [DecidableEq S] (reg : EquivalenceRegistry S) (r : reg.State)
    (pairs : List (ℕ × ℕ)) : reg.State :=
  pairs.foldl (fun acc p ↦ reg.unify acc p.1 p.2) r

/-- Monotonicity of uncovered metastate counts under coverage-monotone registry transitions. -/
theorem uncovered_card_mono {S : Type*} [Fintype S] [DecidableEq S]
    {reg : EquivalenceRegistry S} {r r' : reg.State}
    (hmono : ∀ X, (reg.get r X).isSome → (reg.get r' X).isSome) :
    ((Finset.univ : Finset (Finset S)).filter (fun M ↦ (reg.get r' M).isNone)).card ≤
    ((Finset.univ : Finset (Finset S)).filter (fun M ↦ (reg.get r M).isNone)).card := by
  refine Finset.card_le_card ?_
  intro M hM
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ M, ?_⟩
  have hnone' := (Finset.mem_filter.mp hM).2
  cases h : reg.get r M with
  | none => rfl
  | some _ =>
    have hsome' := hmono M (by simp [h])
    rw [Option.isNone_iff_eq_none] at hnone'
    rw [hnone'] at hsome'
    cases hsome'

/-- Strictly decreasing uncovered count when a newly uncovered metastate `N` becomes covered. -/
theorem uncovered_card_put_le {S : Type*} [Fintype S] [DecidableEq S]
    {reg : EquivalenceRegistry S} {r r' : reg.State} {N : Finset S}
    (hnone : reg.get r N = none) (hsome : (reg.get r' N).isSome)
    (hmono : ∀ X, (reg.get r X).isSome → (reg.get r' X).isSome) :
    ((Finset.univ : Finset (Finset S)).filter (fun M ↦ (reg.get r' M).isNone)).card + 1 ≤
    ((Finset.univ : Finset (Finset S)).filter (fun M ↦ (reg.get r M).isNone)).card := by
  let S₁ := (Finset.univ : Finset (Finset S)).filter (fun M ↦ (reg.get r M).isNone)
  let S₂ := (Finset.univ : Finset (Finset S)).filter (fun M ↦ (reg.get r' M).isNone)
  have hN1 : N ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ N, by simp [hnone]⟩
  have hsub : S₂ ⊆ S₁.erase N := by
    intro M hM
    have hMnone' := (Finset.mem_filter.mp hM).2
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ M, ?_⟩⟩
    · intro hEq
      subst hEq
      rw [Option.isNone_iff_eq_none] at hMnone'
      rw [hMnone'] at hsome
      cases hsome
    · cases h : reg.get r M with
      | none => rfl
      | some _ =>
        have hs := hmono M (by simp [h])
        rw [Option.isNone_iff_eq_none] at hMnone'
        rw [hMnone'] at hs
        cases hs
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hN1] at hle
  have hpos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨N, hN1⟩
  change S₂.card + 1 ≤ S₁.card
  omega

/-- Applying `UNIFY` over all pairs returned by `D.minimize` preserves `RegistrySpec.Inv` and
coverage monotonicity. -/
theorem applyUnifyPairs_preserves {S α : Type*} [DecidableEq S] [Fintype α]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S)
    (hspec : RegistrySpec A reg)
    {D : PartialDFA α} (hwf : D.WellFormed) {lang : ℕ → Language α}
    (hcons : D.LangConsistent (language A) lang)
    {r : reg.State} (hinv : hspec.Inv r D.states lang) :
    let (D', pairs) := D.minimize
    let r' := applyUnifyPairs reg r pairs
    hspec.Inv r' D'.states lang ∧
    (∀ X, (reg.get r X).isSome → (reg.get r' X).isSome) := by
  let D' := (D.minimize).1
  let pairs := (D.minimize).2
  have hnodup : (pairs.map Prod.snd).Nodup := by
    rw [show pairs.map Prod.snd = (D.minimize).2.map Prod.snd from rfl,
      PartialDFA.minimize_pairs_map_snd]
    exact List.Nodup.filter _ List.nodup_range
  have hstep : ∀ (ps : List (ℕ × ℕ)) (act : Finset ℕ) (r₀ : reg.State),
      (ps.map Prod.snd).Nodup →
      (∀ p ∈ ps, p.1 ∈ act ∧ p.2 ∈ act ∧ p.1 ≠ p.2 ∧ lang p.1 = lang p.2) →
      (∀ p ∈ ps, ∀ q ∈ ps, p.1 ≠ q.2) →
      hspec.Inv r₀ act lang →
      let act' := ps.foldl (fun s p ↦ s.erase p.2) act
      let r₁ := applyUnifyPairs reg r₀ ps
      hspec.Inv r₁ act' lang ∧ (∀ X, (reg.get r₀ X).isSome → (reg.get r₁ X).isSome) := by
    intro ps
    induction ps with
    | nil =>
      intro act r₀ _ _ _ hinv₀
      exact ⟨hinv₀, fun _ h ↦ h⟩
    | cons p rest ih =>
      intro act r₀ hnd hprop hdisj hinv₀
      have hp := hprop p (List.mem_cons_self ..)
      have hinv₁ := hspec.unify_inv hinv₀ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
      have hmono₁ : ∀ X, (reg.get r₀ X).isSome → (reg.get (reg.unify r₀ p.1 p.2) X).isSome :=
        fun X hX ↦ hspec.unify_covers_mono hinv₀ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hX
      have hnd_rest : (rest.map Prod.snd).Nodup := (List.nodup_cons.mp hnd).2
      have hp2_not : p.2 ∉ rest.map Prod.snd := (List.nodup_cons.mp hnd).1
      have hprop_rest : ∀ q ∈ rest, q.1 ∈ act.erase p.2 ∧ q.2 ∈ act.erase p.2 ∧
          q.1 ≠ q.2 ∧ lang q.1 = lang q.2 := by
        intro q hq
        have hqp := hprop q (List.mem_cons_of_mem p hq)
        have hq1_ne : q.1 ≠ p.2 := hdisj q (List.mem_cons_of_mem p hq) p (List.mem_cons_self ..)
        have hq2_ne : q.2 ≠ p.2 := fun hEq ↦ hp2_not (List.mem_map.mpr ⟨q, hq, hEq⟩)
        exact ⟨Finset.mem_erase.mpr ⟨hq1_ne, hqp.1⟩, Finset.mem_erase.mpr ⟨hq2_ne, hqp.2.1⟩,
          hqp.2.2⟩
      have hdisj_rest : ∀ a ∈ rest, ∀ b ∈ rest, a.1 ≠ b.2 :=
        fun a ha b hb ↦ hdisj a (List.mem_cons_of_mem p ha) b (List.mem_cons_of_mem p hb)
      obtain ⟨hinv_end, hmono_end⟩ :=
        ih (act.erase p.2) (reg.unify r₀ p.1 p.2) hnd_rest hprop_rest hdisj_rest hinv₁
      exact ⟨hinv_end, fun X hX ↦ hmono_end X (hmono₁ X hX)⟩
  have hprop_all : ∀ p ∈ pairs, p.1 ∈ D.states ∧ p.2 ∈ D.states ∧ p.1 ≠ p.2 ∧
      lang p.1 = lang p.2 := by
    intro p hp
    have hpe := PartialDFA.minimize_pairs_explored hwf hp
    have hp_iff := (PartialDFA.mem_minimize_pairs_iff D hwf p.1 p.2).mp hp
    have hp1_st : p.1 ∈ D.states := (PartialDFA.mem_minimize_states_iff.mp hpe.1).1
    have hlang_eq : lang p.1 = lang p.2 :=
      PartialDFA.refineEquiv_lang_eq hwf hcons hp1_st hp_iff.1 hpe.2.2.2.2
    exact ⟨hp1_st, hp_iff.1, hp_iff.2.2, hlang_eq⟩
  have hdisj_all : ∀ a ∈ pairs, ∀ b ∈ pairs, a.1 ≠ b.2 := by
    intro a ha b hb hEq
    exact (PartialDFA.minimize_pairs_explored hwf hb).2.2.2.1
      (hEq ▸ (PartialDFA.minimize_pairs_explored hwf ha).1)
  have hact_eq : pairs.foldl (fun s p ↦ s.erase p.2) D.states = D'.states := by
    have hfold_mem : ∀ (ps : List (ℕ × ℕ)) (s : Finset ℕ) (x : ℕ),
        x ∈ ps.foldl (fun t p ↦ t.erase p.2) s ↔ x ∈ s ∧ ∀ p ∈ ps, x ≠ p.2 := by
      intro ps
      induction ps with
      | nil => intro s x; simp
      | cons p rest ih =>
        intro s x
        simp only [List.foldl_cons, ih, Finset.mem_erase, List.mem_cons, forall_eq_or_imp]
        tauto
    ext x
    rw [hfold_mem, PartialDFA.mem_minimize_states_iff]
    constructor
    · rintro ⟨hxD, hnot⟩
      refine ⟨hxD, ?_⟩
      by_contra hne
      exact hnot (D.refineRep x, x)
        ((PartialDFA.mem_minimize_pairs_iff D hwf (D.refineRep x) x).mpr ⟨hxD, rfl, hne⟩) rfl
    · rintro ⟨hxD, hfix⟩
      refine ⟨hxD, fun p hp hEq ↦ ?_⟩
      subst hEq
      have hne := (PartialDFA.mem_minimize_pairs_iff D hwf p.1 p.2).mp hp
      exact hne.2.2 (hne.2.1.trans hfix)
  obtain ⟨hinv_end, hmono_end⟩ := hstep pairs D.states r hnodup hprop_all hdisj_all hinv
  rw [hact_eq] at hinv_end
  exact ⟨hinv_end, hmono_end⟩

private lemma applyUnifyPairs_preserves_unexplored {S α : Type*} [DecidableEq S] [Fintype α]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S)
    (hbp : RegistryBindingPreserving A reg)
    {D : PartialDFA α} (hwf : D.WellFormed) {lang : ℕ → Language α}
    (hcons : D.LangConsistent (language A) lang)
    {r : reg.State} (hinv : hbp.Inv r D.states lang) :
    ∀ X q, q ∉ D.explored → reg.get r X = some q →
      reg.get (applyUnifyPairs reg r (D.minimize).2) X = some q := by
  let pairs := (D.minimize).2
  have hnodup : (pairs.map Prod.snd).Nodup := by
    rw [show pairs.map Prod.snd = (D.minimize).2.map Prod.snd from rfl,
      PartialDFA.minimize_pairs_map_snd]
    exact List.Nodup.filter _ List.nodup_range
  have hstep : ∀ (ps : List (ℕ × ℕ)) (act : Finset ℕ) (r₀ : reg.State),
      (ps.map Prod.snd).Nodup →
      (∀ p ∈ ps, p.1 ∈ act ∧ p.2 ∈ act ∧ p.1 ≠ p.2 ∧ p.1 ∈ D.explored ∧ p.2 ∈ D.explored ∧
        lang p.1 = lang p.2) →
      (∀ p ∈ ps, ∀ q ∈ ps, p.1 ≠ q.2) →
      hbp.Inv r₀ act lang →
      ∀ X q, q ∉ D.explored → reg.get r₀ X = some q →
        reg.get (applyUnifyPairs reg r₀ ps) X = some q := by
    intro ps
    induction ps with
    | nil => intro _ _ _ _ _ _ _ _ _ h; exact h
    | cons p rest ih =>
      intro act r₀ hnd hprop hdisj hinv₀ X q hq hget
      have hp := hprop p (List.mem_cons_self ..)
      have hqs : q ≠ p.1 := fun hEq ↦ hq (hEq ▸ hp.2.2.2.1)
      have hqt : q ≠ p.2 := fun hEq ↦ hq (hEq ▸ hp.2.2.2.2.1)
      have hinv₁ := hbp.unify_inv hinv₀ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.2.2
      have hget₁ := hbp.unify_preserves_other hinv₀ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.2.2 hqs hqt hget
      have hnd_rest : (rest.map Prod.snd).Nodup := (List.nodup_cons.mp hnd).2
      have hp2_not : p.2 ∉ rest.map Prod.snd := (List.nodup_cons.mp hnd).1
      have hprop_rest : ∀ q' ∈ rest, q'.1 ∈ act.erase p.2 ∧ q'.2 ∈ act.erase p.2 ∧
          q'.1 ≠ q'.2 ∧ q'.1 ∈ D.explored ∧ q'.2 ∈ D.explored ∧ lang q'.1 = lang q'.2 := by
        intro q' hq'
        have hqp := hprop q' (List.mem_cons_of_mem p hq')
        have hq1_ne : q'.1 ≠ p.2 := hdisj q' (List.mem_cons_of_mem p hq') p (List.mem_cons_self ..)
        have hq2_ne : q'.2 ≠ p.2 := fun hEq ↦ hp2_not (List.mem_map.mpr ⟨q', hq', hEq⟩)
        exact ⟨Finset.mem_erase.mpr ⟨hq1_ne, hqp.1⟩, Finset.mem_erase.mpr ⟨hq2_ne, hqp.2.1⟩,
          hqp.2.2⟩
      have hdisj_rest : ∀ a ∈ rest, ∀ b ∈ rest, a.1 ≠ b.2 :=
        fun a ha b hb ↦ hdisj a (List.mem_cons_of_mem p ha) b (List.mem_cons_of_mem p hb)
      exact ih (act.erase p.2) (reg.unify r₀ p.1 p.2) hnd_rest hprop_rest hdisj_rest hinv₁ X q hq
        hget₁
  have hprop_all : ∀ p ∈ pairs, p.1 ∈ D.states ∧ p.2 ∈ D.states ∧ p.1 ≠ p.2 ∧
      p.1 ∈ D.explored ∧ p.2 ∈ D.explored ∧ lang p.1 = lang p.2 := by
    intro p hp
    have hpe := PartialDFA.minimize_pairs_explored hwf hp
    have hp_iff := (PartialDFA.mem_minimize_pairs_iff D hwf p.1 p.2).mp hp
    have hp1_st : p.1 ∈ D.states := (PartialDFA.mem_minimize_states_iff.mp hpe.1).1
    have hlang_eq : lang p.1 = lang p.2 :=
      PartialDFA.refineEquiv_lang_eq hwf hcons hp1_st hp_iff.1 hpe.2.2.2.2
    exact ⟨hp1_st, hp_iff.1, hp_iff.2.2, hpe.2.1, hpe.2.2.1, hlang_eq⟩
  have hdisj_all : ∀ a ∈ pairs, ∀ b ∈ pairs, a.1 ≠ b.2 := by
    intro a ha b hb hEq
    exact (PartialDFA.minimize_pairs_explored hwf hb).2.2.2.1
      (hEq ▸ (PartialDFA.minimize_pairs_explored hwf ha).1)
  exact hstep pairs D.states r hnodup hprop_all hdisj_all hinv

end FiniteNFAHelpers

section Algorithm1

/-- Complete runtime state of Algorithm 1 (`main.tex:275-330`):
partially constructed DFA `dfa`, registry state `regState`, LIFO worklist `queue`,
threshold state `threshState`, and completed iteration count `steps`. -/
structure OTFState (S α RState TState : Type*) [DecidableEq S] where
  /-- Current partial DFA `A'`. -/
  dfa : PartialDFA α
  /-- Current equivalence registry state `R`. -/
  regState : RState
  /-- Pending metastates `Q` (LIFO stack per `main.tex:335`). -/
  queue : List (Finset S)
  /-- Current threshold predicate state. -/
  threshState : TState
  /-- Number of exploration loop iterations executed so far. -/
  steps : ℕ

/-- Initialization block of Algorithm 1 lines 1–11 (`main.tex:282-292`). -/
@[expose]
noncomputable def otfInit {S α : Type*} [Fintype S] [DecidableEq S]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S)
    (thresh : ThresholdPred α) : OTFState S α reg.State thresh.State :=
  let s0 := nfaStartFinset A
  let acc : Finset ℕ := if isAcceptingMetastate A s0 then {0} else ∅
  { dfa :=
      { states := {0}
        start := 0
        accept := acc
        explored := ∅
        trans := fun _ _ ↦ none
        cntr := 0 }
    regState := reg.put reg.init s0 0
    queue := [s0]
    threshState := thresh.init
    steps := 0 }

/-- Single symbol transition step inside Algorithm 1 lines 15–29 (`main.tex:296-310`). -/
@[expose]
noncomputable def otfStepSymbol {S α : Type*} [Fintype S] [DecidableEq S]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S)
    (C : Finset S) (c' : ℕ) (acc : PartialDFA α × reg.State × List (Finset S)) (i : α) :
    PartialDFA α × reg.State × List (Finset S) := by
  classical
  let D := acc.1
  let r := acc.2.1
  let q := acc.2.2
  let N := nfaStepFinset A C i
  exact match reg.get r N with
    | some n' =>
      let D' : PartialDFA α :=
        { D with trans := fun s a ↦ if s = c' ∧ a = i then some n' else D.trans s a }
      (D', r, q)
    | none =>
      let n' := D.cntr + 1
      let D' : PartialDFA α :=
        { states := insert n' D.states
          start := D.start
          accept := if isAcceptingMetastate A N then insert n' D.accept else D.accept
          explored := D.explored
          trans := fun s a ↦ if s = c' ∧ a = i then some n' else D.trans s a
          cntr := n' }
      (D', reg.put r N n', N :: q)

/-- Single iteration of the `while Q ≠ ∅` loop in Algorithm 1 (`main.tex:293-326`), given an
exhaustive symbol list `alphabet` for `α`. -/
@[expose]
noncomputable def otfStep {S α : Type*} [Fintype S] [DecidableEq S] [Fintype α]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S)
    (thresh : ThresholdPred α) (alphabet : List α)
    (st : OTFState S α reg.State thresh.State) : OTFState S α reg.State thresh.State :=
  match st.queue with
  | [] => st
  | C :: rest =>
    match reg.get st.regState C with
    | none => { st with queue := rest, steps := st.steps + 1 }
    | some c' =>
      let res := alphabet.foldl (otfStepSymbol A reg C c') (st.dfa, st.regState, rest)
      let D₁ : PartialDFA α := { res.1 with explored := insert c' res.1.explored }
      let r₁ := res.2.1
      let q₁ := res.2.2
      let (trig, t') := thresh.check st.threshState D₁
      if trig then
        let (D₂, pairs) := D₁.minimize
        let r₂ := applyUnifyPairs reg r₁ pairs
        { dfa := D₂, regState := r₂, queue := q₁, threshState := t', steps := st.steps + 1 }
      else
        { dfa := D₁, regState := r₁, queue := q₁, threshState := t', steps := st.steps + 1 }

/-- Fuel-bounded execution of Algorithm 1 stopping immediately once `queue = []`. -/
@[expose]
noncomputable def otfRunFuel {S α : Type*} [Fintype S] [DecidableEq S] [Fintype α]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S)
    (thresh : ThresholdPred α) (alphabet : List α) :
    ℕ → OTFState S α reg.State thresh.State → OTFState S α reg.State thresh.State
  | 0, st => st
  | fuel + 1, st =>
    if st.queue.isEmpty then st
    else otfRunFuel A reg thresh alphabet fuel (otfStep A reg thresh alphabet st)

/-- Canonical Algorithm 1 execution (`main.tex:275-330`) with worst-case iteration budget
`2 ^ Fintype.card S`. -/
@[expose]
noncomputable def otfRun {S α : Type*} [Fintype S] [DecidableEq S] [Fintype α]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S)
    (thresh : ThresholdPred α) (alphabet : List α) : OTFState S α reg.State thresh.State :=
  otfRunFuel A reg thresh alphabet (2 ^ Fintype.card S) (otfInit A reg thresh)

/-- Explicit form of `otfInit` given the start metastate `Q₀` and its acceptance flag `b`. -/
theorem otfInit_eq_of_start {S α : Type*} [Fintype S] [DecidableEq S]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S) (thresh : ThresholdPred α)
    {Q₀ : Finset S} {b : Bool}
    (hstart : nfaStartFinset A = Q₀) (hacc : isAcceptingMetastate A Q₀ = b) :
    otfInit A reg thresh =
      { dfa :=
          { states := {0}, start := 0, accept := if b then {0} else ∅
            explored := ∅, trans := fun _ _ ↦ none, cntr := 0 }
        regState := reg.put reg.init Q₀ 0
        queue := [Q₀], threshState := thresh.init, steps := 0 } := by
  simp only [otfInit, hstart, hacc]

/-- Single-symbol OTF step when the target metastate is already covered by `reg`. -/
theorem otfStepSymbol_eq_some {S α : Type*} [Fintype S] [DecidableEq S] [DecidableEq α]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S) (C : Finset S) (c' : ℕ)
    (acc : PartialDFA α × reg.State × List (Finset S)) (i : α) {n' : ℕ}
    (hget : reg.get acc.2.1 (nfaStepFinset A C i) = some n') :
    otfStepSymbol A reg C c' acc i =
      ({ acc.1 with trans := fun s a ↦
          if s = c' ∧ a = i then some n' else acc.1.trans s a }, acc.2.1, acc.2.2) := by
  simp only [otfStepSymbol, hget]
  refine Prod.ext ?_ rfl
  apply PartialDFA.ext <;> try rfl
  funext s a
  by_cases h : s = c' ∧ a = i <;> simp [h]

/-- Single-symbol OTF step when the target metastate is not yet covered by `reg`. -/
theorem otfStepSymbol_eq_none {S α : Type*} [Fintype S] [DecidableEq S] [DecidableEq α]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S) (C : Finset S) (c' : ℕ)
    (acc : PartialDFA α × reg.State × List (Finset S)) (i : α)
    (hget : reg.get acc.2.1 (nfaStepFinset A C i) = none) :
    let N := nfaStepFinset A C i
    let n' := acc.1.cntr + 1
    otfStepSymbol A reg C c' acc i =
      ({ states := insert n' acc.1.states, start := acc.1.start
         accept := if isAcceptingMetastate A N then insert n' acc.1.accept else acc.1.accept
         explored := acc.1.explored
         trans := fun s a ↦ if s = c' ∧ a = i then some n' else acc.1.trans s a
         cntr := n' }, reg.put acc.2.1 N n', N :: acc.2.2) := by
  simp only [otfStepSymbol, hget]
  refine Prod.ext ?_ rfl
  apply PartialDFA.ext <;> try rfl
  funext s a
  by_cases h : s = c' ∧ a = i <;> simp [h]

/-- One OTF step when popping `C :: rest` with `reg.get st.regState C = some c'` and minimization
triggered (`(thresh.check st.threshState D₁).1 = true`). -/
theorem otfStep_cons_some_trigger {S α : Type*} [Fintype S] [DecidableEq S] [Fintype α]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S) (thresh : ThresholdPred α)
    (alphabet : List α) (st : OTFState S α reg.State thresh.State)
    {C : Finset S} {rest : List (Finset S)} {c' : ℕ} {t' : thresh.State}
    (hq : st.queue = C :: rest) (hget : reg.get st.regState C = some c')
    (res : PartialDFA α × reg.State × List (Finset S))
    (hres : alphabet.foldl (otfStepSymbol A reg C c') (st.dfa, st.regState, rest) = res)
    (htr : thresh.check st.threshState { res.1 with explored := insert c' res.1.explored } =
      (true, t')) :
    let D₁ : PartialDFA α := { res.1 with explored := insert c' res.1.explored }
    otfStep A reg thresh alphabet st =
      { dfa := (D₁.minimize).1
        regState := applyUnifyPairs reg res.2.1 (D₁.minimize).2
        queue := res.2.2, threshState := t', steps := st.steps + 1 } := by
  simp only [otfStep, hq, hget, hres, htr, ↓reduceIte]

/-- Executing `otfRun` matches running `otfRunFuel` for `k = 2 ^ Fintype.card S` iterations from
`otfInit`. -/
theorem otfRun_eq_runFuel_of_card {S α : Type*} [Fintype S] [DecidableEq S] [Fintype α]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S)
    (thresh : ThresholdPred α) (alphabet : List α) {k : ℕ} (hk : 2 ^ Fintype.card S = k) :
    otfRun A reg thresh alphabet =
      otfRunFuel A reg thresh alphabet k (otfInit A reg thresh) := by
  rw [← hk]; rfl

/-- Potential function `Φ = |uncovered metastates| + |Q|` proving termination in at most
`2 ^ |S|` iterations. -/
@[expose]
noncomputable def otfPotential {S : Type*} [Fintype S] [DecidableEq S]
    (reg : EquivalenceRegistry S) (r : reg.State) (q : List (Finset S)) : ℕ :=
  ((Finset.univ : Finset (Finset S)).filter (fun M ↦ (reg.get r M).isNone)).card + q.length

/-- Main loop invariant of Algorithm 1 (`main.tex:293-326`) with respect to a target language
assignment `lang : ℕ → Language α`. -/
structure OTFInv {S α : Type*} [DecidableEq S] (A : NA.FinAcc S α) (reg : EquivalenceRegistry S)
    (hspec : RegistrySpec A reg) {TState : Type*}
    (st : OTFState S α reg.State TState) (lang : ℕ → Language α) : Prop where
  /-- Partial DFA is structurally well-formed. -/
  wf : st.dfa.WellFormed
  /-- Partial DFA is semantically consistent with `language A` and `lang`. -/
  cons : st.dfa.LangConsistent (language A) lang
  /-- Equivalence registry satisfies its soundness invariant. -/
  reg_inv : hspec.Inv st.regState st.dfa.states lang
  /-- Every active state is reachable from `start`. -/
  reachable : ∀ q ∈ st.dfa.states, st.dfa.Reachable q
  /-- Unexplored states have no outgoing transitions yet. -/
  unexplored_trans_none : ∀ q, q ∉ st.dfa.explored → ∀ i : α, st.dfa.trans q i = none
  /-- Every queued metastate maps to an active unexplored state. -/
  queue_unexplored : ∀ M ∈ st.queue, ∃ q, reg.get st.regState M = some q ∧ q ∉ st.dfa.explored
  /-- Distinct entries in the queue map to distinct state identifiers. -/
  queue_inj : st.queue.Pairwise (fun M₁ M₂ ↦ reg.get st.regState M₁ ≠ reg.get st.regState M₂)
  /-- Every unexplored active state is represented in the queue. -/
  unexplored_queued : ∀ q ∈ st.dfa.states, q ∉ st.dfa.explored →
    ∃ M ∈ st.queue, reg.get st.regState M = some q

/-- Initialization satisfies `OTFInv`. -/
theorem otfInit_inv {S α : Type*} [Fintype S] [DecidableEq S]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S)
    (thresh : ThresholdPred α) (hspec : RegistrySpec A reg) :
    OTFInv A reg hspec (otfInit A reg thresh)
      (Function.update (fun _ : ℕ ↦ (0 : Language α)) 0
        (metastateLang A (nfaStartFinset A : Set S))) := by
  let s0 := nfaStartFinset A
  let base : ℕ → Language α := fun _ ↦ 0
  let lang := Function.update base 0 (metastateLang A (s0 : Set S))
  have hget0 : reg.get reg.init s0 = none := hspec.get_init_eq_none s0
  have hput0 : reg.get (reg.put reg.init s0 0) s0 = some 0 :=
    hspec.put_get_self (hspec.init_inv base) hget0 (Finset.notMem_empty 0)
  have hwf : (otfInit A reg thresh).dfa.WellFormed := by
    refine ⟨Finset.mem_singleton_self 0, ?_, Finset.empty_subset _, ?_, ?_, ?_⟩
    · intro q hq
      simp only [otfInit] at hq
      split_ifs at hq
      · exact hq
      · exact (Finset.notMem_empty q hq).elim
    · intro q hq
      rw [Finset.mem_singleton.mp hq]
      exact le_rfl
    · intro q hq; exact (Finset.notMem_empty q hq).elim
    · intro _ _ _ _ htr; cases htr
  refine ⟨hwf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp only [otfInit, Function.update_self, coe_nfaStartFinset,
        language_eq_metastateLang_start]
    · intro q hq
      have hq0 : q = 0 := Finset.mem_singleton.mp hq
      subst hq0
      simp only [otfInit, Function.update_self]
      cases hacc : isAcceptingMetastate A s0 with
      | true =>
        simp only [↓reduceIte, Finset.mem_singleton, true_iff]
        exact (isAcceptingMetastate_eq_true_iff A s0).mp hacc
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty, false_iff]
        intro hmem
        have htr := (isAcceptingMetastate_eq_true_iff A s0).mpr hmem
        rw [hacc] at htr
        cases htr
    · intro q hq; exact (Finset.notMem_empty q hq).elim
  · exact hspec.put_inv (hspec.init_inv base) hget0 (Finset.notMem_empty 0)
  · intro q hq
    have hq0 : q = 0 := Finset.mem_singleton.mp hq
    subst hq0
    exact ⟨[], MTr.refl⟩
  · intro _ _ _; rfl
  · intro M hM
    have hMs : M = s0 := List.mem_singleton.mp hM
    subst hMs
    exact ⟨0, hput0, Finset.notMem_empty 0⟩
  · exact List.pairwise_singleton _ _
  · intro q hq _
    have hq0 : q = 0 := Finset.mem_singleton.mp hq
    subst hq0
    exact ⟨s0, List.mem_singleton_self _, hput0⟩

/-- Initial potential is bounded by `2 ^ |S|`. -/
theorem otfInit_potential_le {S α : Type*} [Fintype S] [DecidableEq S]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S)
    (thresh : ThresholdPred α) (hspec : RegistrySpec A reg) :
    otfPotential reg (otfInit A reg thresh).regState (otfInit A reg thresh).queue ≤
      2 ^ Fintype.card S := by
  let s0 := nfaStartFinset A
  have hput0 : reg.get (reg.put reg.init s0 0) s0 = some 0 :=
    hspec.put_get_self (hspec.init_inv (fun _ ↦ 0)) (hspec.get_init_eq_none s0)
      (Finset.notMem_empty 0)
  have hsub : (Finset.univ : Finset (Finset S)).filter
      (fun M ↦ (reg.get (reg.put reg.init s0 0) M).isNone) ⊆
      (Finset.univ : Finset (Finset S)).erase s0 := by
    intro M hM
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ M⟩
    intro hEq
    subst hEq
    have hnone := (Finset.mem_filter.mp hM).2
    rw [hput0] at hnone
    cases hnone
  have hcard_univ : (Finset.univ : Finset (Finset S)).card = 2 ^ Fintype.card S := by
    rw [Finset.card_univ, Fintype.card_finset]
  have hcard_erase : ((Finset.univ : Finset (Finset S)).erase s0).card =
      2 ^ Fintype.card S - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ s0), hcard_univ]
  have hle := Finset.card_le_card hsub
  rw [hcard_erase] at hle
  have hpos : 1 ≤ 2 ^ Fintype.card S := Nat.one_le_two_pow
  change ((Finset.univ : Finset (Finset S)).filter
    (fun M ↦ (reg.get (reg.put reg.init s0 0) M).isNone)).card + 1 ≤ 2 ^ Fintype.card S
  omega

private lemma reachable_of_tr_mono {α : Type*} (D D' : PartialDFA α)
    (hstart : D'.start = D.start)
    (htr : ∀ a i b, D.toNAFinAcc.Tr a i b → D'.toNAFinAcc.Tr a i b)
    {q : ℕ} (hr : D.Reachable q) : D'.Reachable q := by
  have hmtr : ∀ s w t, D.toNAFinAcc.MTr s w t → D'.toNAFinAcc.MTr s w t := by
    intro s w t h
    induction h with
    | refl => exact MTr.refl
    | stepL hstep _ ih => exact MTr.stepL (htr _ _ _ hstep) ih
  rcases hr with ⟨w, hw⟩
  exact ⟨w, hstart.symm ▸ hmtr D.start w q hw⟩

private lemma otfStepSymbol_preserves {S α : Type*} [Fintype S] [DecidableEq S]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S)
    (hbp : RegistryBindingPreserving A reg)
    {C : Finset S} {c' : ℕ} {done : List α} {i : α}
    {D : PartialDFA α} {r : reg.State} {qList : List (Finset S)} {L : ℕ → Language α}
    (hwf : D.WellFormed) (hcons : D.LangConsistent (language A) L)
    (hr : hbp.Inv r D.states L) (hreach : ∀ q ∈ D.states, D.Reachable q)
    (hunexp_tr : ∀ q, q ∉ D.explored → q ≠ c' → ∀ j : α, D.trans q j = none)
    (hmatch : ∀ j t, D.trans c' j = some t → reg.get r (nfaStepFinset A C j) = some t)
    (hc's : c' ∈ D.states) (hc'e : c' ∉ D.explored)
    (hc'L : L c' = metastateLang A (C : Set S))
    (hdone : ∀ j ∈ done, ∃ r' ∈ D.states, D.trans c' j = some r' ∧ L r' = (L c').leftQuotient [j])
    (hqU : ∀ M ∈ qList, ∃ q, reg.get r M = some q ∧ q ∉ D.explored ∧ q ≠ c')
    (hqI : qList.Pairwise (fun M₁ M₂ ↦ reg.get r M₁ ≠ reg.get r M₂))
    (hunexp : ∀ q ∈ D.states, q ∉ D.explored → q ≠ c' → ∃ M ∈ qList, reg.get r M = some q) :
    let res := otfStepSymbol A reg C c' (D, r, qList) i
    ∃ L',
      res.1.WellFormed ∧
      res.1.LangConsistent (language A) L' ∧
      hbp.Inv res.2.1 res.1.states L' ∧
      (∀ q ∈ res.1.states, res.1.Reachable q) ∧
      (∀ q, q ∉ res.1.explored → q ≠ c' → ∀ j : α, res.1.trans q j = none) ∧
      (∀ j t, res.1.trans c' j = some t → reg.get res.2.1 (nfaStepFinset A C j) = some t) ∧
      c' ∈ res.1.states ∧
      c' ∉ res.1.explored ∧
      L' c' = metastateLang A (C : Set S) ∧
      (∀ j ∈ i :: done, ∃ r' ∈ res.1.states, res.1.trans c' j = some r' ∧
        L' r' = (L' c').leftQuotient [j]) ∧
      (∀ M ∈ res.2.2, ∃ q, reg.get res.2.1 M = some q ∧ q ∉ res.1.explored ∧ q ≠ c') ∧
      res.2.2.Pairwise (fun M₁ M₂ ↦ reg.get res.2.1 M₁ ≠ reg.get res.2.1 M₂) ∧
      (∀ q ∈ res.1.states, q ∉ res.1.explored → q ≠ c' →
        ∃ M ∈ res.2.2, reg.get res.2.1 M = some q) ∧
      otfPotential reg res.2.1 res.2.2 ≤ otfPotential reg r qList := by
  classical
  let N := nfaStepFinset A C i
  have hNlang : metastateLang A (N : Set S) = (L c').leftQuotient [i] := by
    rw [hc'L, coe_nfaStepFinset, leftQuotient_metastateLang_singleton]
  cases hget : reg.get r N with
  | some n' =>
    obtain ⟨hn'st, hn'lang⟩ := hbp.get_sound hr hget
    let D' : PartialDFA α :=
      { D with trans := fun s a ↦ if s = c' ∧ a = i then some n' else D.trans s a }
    have hstep_eq : otfStepSymbol A reg C c' (D, r, qList) i = (D', r, qList) := by
      simp only [otfStepSymbol, N, hget, D']
    rw [hstep_eq]
    have htr_mono : ∀ a j b, D.toNAFinAcc.Tr a j b → D'.toNAFinAcc.Tr a j b := by
      intro a j b hab
      change a ∈ D.states ∧ D.trans a j = some b at hab
      refine ⟨hab.1, ?_⟩
      change (if a = c' ∧ j = i then some n' else D.trans a j) = some b
      split_ifs with hci
      · rcases hci with ⟨rfl, rfl⟩
        exact hget.symm.trans (hmatch j b hab.2)
      · exact hab.2
    refine ⟨L, ?_, ?_, hr, ?_, ?_, ?_, hc's, hc'e, hc'L, ?_, hqU, hqI, hunexp, le_rfl⟩
    · refine ⟨hwf.start_mem, hwf.accept_sub, hwf.explored_sub, hwf.le_cntr, ?_, ?_⟩
      · intro q hqe j
        have hqne : q ≠ c' := fun hEq ↦ hc'e (hEq ▸ hqe)
        obtain ⟨t, ht_st, ht_tr⟩ := hwf.explored_total q hqe j
        exact ⟨t, ht_st, by simp [D', hqne, ht_tr]⟩
      · intro q hqs j t ht
        change (if q = c' ∧ j = i then some n' else D.trans q j) = some t at ht
        split_ifs at ht
        · exact Option.some.inj ht ▸ hn'st
        · exact hwf.trans_closed q hqs j t ht
    · refine ⟨hcons.start_lang, hcons.accept_iff, ?_⟩
      intro q hqe j
      have hqne : q ≠ c' := fun hEq ↦ hc'e (hEq ▸ hqe)
      obtain ⟨t, ht_st, ht_tr, ht_lang⟩ := hcons.trans_explored q hqe j
      exact ⟨t, ht_st, by simp [D', hqne, ht_tr], ht_lang⟩
    · intro q hq
      exact reachable_of_tr_mono D D' rfl htr_mono (hreach q hq)
    · intro q hqe hqne j
      simp [D', hqne, hunexp_tr q hqe hqne j]
    · intro j t ht
      change (if c' = c' ∧ j = i then some n' else D.trans c' j) = some t at ht
      split_ifs at ht with hci
      · rcases hci with ⟨_, rfl⟩
        exact (Option.some.inj ht) ▸ hget
      · exact hmatch j t ht
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hjdone
      · exact ⟨n', hn'st, by simp [D'], hn'lang.symm.trans hNlang⟩
      · by_cases hji : j = i
        · subst hji
          exact ⟨n', hn'st, by simp [D'], hn'lang.symm.trans hNlang⟩
        · obtain ⟨t, ht_st, ht_tr, ht_lang⟩ := hdone j hjdone
          exact ⟨t, ht_st, by simp [D', hji, ht_tr], ht_lang⟩
  | none =>
    let n' := D.cntr + 1
    have hn'fresh : n' ∉ D.states := by
      intro hmem
      have hle := hwf.le_cntr n' hmem
      omega
    have hn'ne_c' : n' ≠ c' := by
      intro hEq
      rw [hEq] at hn'fresh
      exact hn'fresh hc's
    have hn'unexp : n' ∉ D.explored := fun hmem ↦ hn'fresh (hwf.explored_sub hmem)
    let D' : PartialDFA α :=
      { states := insert n' D.states
        start := D.start
        accept := if isAcceptingMetastate A N then insert n' D.accept else D.accept
        explored := D.explored
        trans := fun s a ↦ if s = c' ∧ a = i then some n' else D.trans s a
        cntr := n' }
    let r' := reg.put r N n'
    let L' := Function.update L n' (metastateLang A (N : Set S))
    have hstep_eq : otfStepSymbol A reg C c' (D, r, qList) i = (D', r', N :: qList) := by
      simp only [otfStepSymbol, N, hget, D', r', n']
    rw [hstep_eq]
    have hL'old : ∀ q ∈ D.states, L' q = L q := by
      intro q hq
      exact Function.update_of_ne (fun hEq ↦ hn'fresh (by rwa [← hEq])) _ _
    have hL'n' : L' n' = metastateLang A (N : Set S) := Function.update_self ..
    have hr'inv : hbp.Inv r' D'.states L' := hbp.put_inv hr hget hn'fresh
    have hput_self : reg.get r' N = some n' := hbp.put_get_self hr hget hn'fresh
    have htr_mono : ∀ a j b, D.toNAFinAcc.Tr a j b → D'.toNAFinAcc.Tr a j b := by
      intro a j b hab
      change a ∈ D.states ∧ D.trans a j = some b at hab
      refine ⟨Finset.mem_insert_of_mem hab.1, ?_⟩
      change (if a = c' ∧ j = i then some n' else D.trans a j) = some b
      split_ifs with hci
      · rcases hci with ⟨rfl, rfl⟩
        have hEq := hmatch j b hab.2
        rw [hget] at hEq
        cases hEq
      · exact hab.2
    have hD'wf : D'.WellFormed := by
      refine ⟨Finset.mem_insert_of_mem hwf.start_mem, ?_,
        hwf.explored_sub.trans (Finset.subset_insert _ _), ?_, ?_, ?_⟩
      · intro q hq
        change q ∈ (if isAcceptingMetastate A N then insert n' D.accept else D.accept) at hq
        split_ifs at hq
        · rcases Finset.mem_insert.mp hq with rfl | hqa
          · exact Finset.mem_insert_self ..
          · exact Finset.mem_insert_of_mem (hwf.accept_sub hqa)
        · exact Finset.mem_insert_of_mem (hwf.accept_sub hq)
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqs
        · exact le_rfl
        · exact Nat.le_succ_of_le (hwf.le_cntr q hqs)
      · intro q hqe j
        have hqne : q ≠ c' := fun hEq ↦ hc'e (hEq ▸ hqe)
        obtain ⟨t, ht_st, ht_tr⟩ := hwf.explored_total q hqe j
        exact ⟨t, Finset.mem_insert_of_mem ht_st, by simp [D', hqne, ht_tr]⟩
      · intro q hqs j t ht
        change (if q = c' ∧ j = i then some n' else D.trans q j) = some t at ht
        split_ifs at ht
        · exact Option.some.inj ht ▸ Finset.mem_insert_self ..
        · rcases Finset.mem_insert.mp hqs with rfl | hqD
          · rw [hunexp_tr n' hn'unexp hn'ne_c' j] at ht; cases ht
          · exact Finset.mem_insert_of_mem (hwf.trans_closed q hqD j t ht)
    have hD'cons : D'.LangConsistent (language A) L' := by
      refine ⟨(hL'old D.start hwf.start_mem).trans hcons.start_lang, ?_, ?_⟩
      · intro q hqs
        rcases Finset.mem_insert.mp hqs with rfl | hqD
        · rw [hL'n']
          change n' ∈ (if isAcceptingMetastate A N then insert n' D.accept else D.accept) ↔ _
          cases hacc : isAcceptingMetastate A N with
          | true =>
            simp only [↓reduceIte, Finset.mem_insert_self, true_iff]
            exact (isAcceptingMetastate_eq_true_iff A N).mp hacc
          | false =>
            have hnot : n' ∉ D.accept := fun h ↦ hn'fresh (hwf.accept_sub h)
            simp only [Bool.false_eq_true, ↓reduceIte, hnot, false_iff]
            intro hmem
            have htr := (isAcceptingMetastate_eq_true_iff A N).mpr hmem
            rw [hacc] at htr
            cases htr
        · rw [hL'old q hqD]
          have hqne : q ≠ n' := fun hEq ↦ hn'fresh (hEq ▸ hqD)
          have hacc_iff : q ∈ D'.accept ↔ q ∈ D.accept := by
            change q ∈ (if isAcceptingMetastate A N then insert n' D.accept else D.accept) ↔ _
            split_ifs
            · exact ⟨fun h ↦ (Finset.mem_insert.mp h).resolve_left hqne, Finset.mem_insert_of_mem⟩
            · exact Iff.rfl
          rw [hacc_iff]
          exact hcons.accept_iff q hqD
      · intro q hqe j
        have hqne : q ≠ c' := fun hEq ↦ hc'e (hEq ▸ hqe)
        have hqD : q ∈ D.states := hwf.explored_sub hqe
        obtain ⟨t, ht_st, ht_tr, ht_lang⟩ := hcons.trans_explored q hqe j
        refine ⟨t, Finset.mem_insert_of_mem ht_st, by simp [D', hqne, ht_tr], ?_⟩
        rw [hL'old t ht_st, hL'old q hqD]
        exact ht_lang
    have hD'reach : ∀ q ∈ D'.states, D'.Reachable q := by
      intro q hqs
      rcases Finset.mem_insert.mp hqs with rfl | hqD
      · rcases reachable_of_tr_mono D D' rfl htr_mono (hreach c' hc's) with ⟨w, hw⟩
        have hstep : D'.toNAFinAcc.Tr c' i n' :=
          ⟨Finset.mem_insert_of_mem hc's, by simp [D']⟩
        exact ⟨w ++ [i], LTS.MTr.stepR D'.toNAFinAcc.toLTS hw hstep⟩
      · exact reachable_of_tr_mono D D' rfl htr_mono (hreach q hqD)
    have hpot : otfPotential reg r' (N :: qList) ≤ otfPotential reg r qList := by
      unfold otfPotential
      have hsomeN : (reg.get r' N).isSome := by rw [hput_self]; rfl
      have hcard := uncovered_card_put_le (r' := r') hget hsomeN
        (fun X hX ↦ hbp.put_covers_mono hr hget hn'fresh hX)
      simp only [List.length_cons]
      omega
    refine ⟨L', hD'wf, hD'cons, hr'inv, hD'reach, ?_, ?_, Finset.mem_insert_of_mem hc's, hc'e,
      (hL'old c' hc's).trans hc'L, ?_, ?_, ?_, ?_, hpot⟩
    · intro q hqe hqne j
      simp [D', hqne, hunexp_tr q hqe hqne j]
    · intro j t ht
      change (if c' = c' ∧ j = i then some n' else D.trans c' j) = some t at ht
      split_ifs at ht with hci
      · rcases hci with ⟨_, rfl⟩
        exact (Option.some.inj ht) ▸ hput_self
      · exact hbp.put_preserves_get hr hget hn'fresh (hmatch j t ht)
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hjdone
      · refine ⟨n', Finset.mem_insert_self .., by simp [D'], ?_⟩
        rw [hL'n', hL'old c' hc's]
        exact hNlang
      · by_cases hji : j = i
        · subst hji
          refine ⟨n', Finset.mem_insert_self .., by simp [D'], ?_⟩
          rw [hL'n', hL'old c' hc's]
          exact hNlang
        · obtain ⟨t, ht_st, ht_tr, ht_lang⟩ := hdone j hjdone
          refine ⟨t, Finset.mem_insert_of_mem ht_st, by simp [D', hji, ht_tr], ?_⟩
          rw [hL'old t ht_st, hL'old c' hc's]
          exact ht_lang
    · intro M hM
      rcases List.mem_cons.mp hM with rfl | hMq
      · exact ⟨n', hput_self, hn'unexp, hn'ne_c'⟩
      · obtain ⟨q, hqget, hqe, hqne⟩ := hqU M hMq
        exact ⟨q, hbp.put_preserves_get hr hget hn'fresh hqget, hqe, hqne⟩
    · refine List.pairwise_cons.mpr ⟨?_, ?_⟩
      · intro M hM hEq
        obtain ⟨q, hqget, _, _⟩ := hqU M hM
        have hqst : q ∈ D.states := (hbp.get_sound hr hqget).1
        have hgetM : reg.get r' M = some q := hbp.put_preserves_get hr hget hn'fresh hqget
        rw [hput_self, hgetM] at hEq
        exact hn'fresh (Option.some.inj hEq ▸ hqst)
      · refine hqI.imp_of_mem ?_
        intro M₁ M₂ hM₁ hM₂ hne
        obtain ⟨q₁, hq₁, _, _⟩ := hqU M₁ hM₁
        obtain ⟨q₂, hq₂, _, _⟩ := hqU M₂ hM₂
        rw [hbp.put_preserves_get hr hget hn'fresh hq₁,
          hbp.put_preserves_get hr hget hn'fresh hq₂]
        rw [hq₁, hq₂] at hne
        exact hne
    · intro q hqs hqe hqne
      rcases Finset.mem_insert.mp hqs with rfl | hqD
      · exact ⟨N, List.mem_cons_self .., hput_self⟩
      · obtain ⟨M, hMq, hMget⟩ := hunexp q hqD hqe hqne
        exact ⟨M, List.mem_cons_of_mem N hMq, hbp.put_preserves_get hr hget hn'fresh hMget⟩

private lemma otfStep_preserves_and_decreases {S α : Type*} [Fintype S] [DecidableEq S] [Fintype α]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S) (thresh : ThresholdPred α)
    (hbp : RegistryBindingPreserving A reg) (alphabet : List α)
    (hα : ∀ i : α, i ∈ alphabet)
    {st : OTFState S α reg.State thresh.State} {lang : ℕ → Language α}
    (hinv : OTFInv A reg hbp.toRegistrySpec st lang) (hnon : st.queue ≠ []) :
    ∃ lang',
      OTFInv A reg hbp.toRegistrySpec (otfStep A reg thresh alphabet st) lang' ∧
      otfPotential reg (otfStep A reg thresh alphabet st).regState
        (otfStep A reg thresh alphabet st).queue + 1 ≤
        otfPotential reg st.regState st.queue ∧
      (otfStep A reg thresh alphabet st).steps = st.steps + 1 := by
  cases hq : st.queue with
  | nil => exact (hnon hq).elim
  | cons C rest =>
    obtain ⟨c', hc'get, hc'unexp⟩ := hinv.queue_unexplored C (hq ▸ List.mem_cons_self ..)
    obtain ⟨hc'st, hc'lang⟩ := hbp.get_sound hinv.reg_inv hc'get
    have hq_pw := hinv.queue_inj
    rw [hq, List.pairwise_cons] at hq_pw
    have hrest_inj : rest.Pairwise (fun M₁ M₂ ↦ reg.get st.regState M₁ ≠ reg.get st.regState M₂) :=
      hq_pw.2
    have hrest_ne_c' : ∀ M ∈ rest, reg.get st.regState M ≠ some c' := by
      intro M hM hEq
      exact hq_pw.1 M hM (hc'get.trans hEq.symm)
    have hinner : ∀ (syms done : List α)
        (D : PartialDFA α) (r : reg.State) (qList : List (Finset S)) (L : ℕ → Language α),
        D.WellFormed →
        D.LangConsistent (language A) L →
        hbp.Inv r D.states L →
        (∀ q ∈ D.states, D.Reachable q) →
        (∀ q, q ∉ D.explored → q ≠ c' → ∀ j : α, D.trans q j = none) →
        (∀ j t, D.trans c' j = some t → reg.get r (nfaStepFinset A C j) = some t) →
        c' ∈ D.states →
        c' ∉ D.explored →
        L c' = metastateLang A (C : Set S) →
        (∀ j ∈ done, ∃ r' ∈ D.states, D.trans c' j = some r' ∧ L r' = (L c').leftQuotient [j]) →
        (∀ M ∈ qList, ∃ q, reg.get r M = some q ∧ q ∉ D.explored ∧ q ≠ c') →
        qList.Pairwise (fun M₁ M₂ ↦ reg.get r M₁ ≠ reg.get r M₂) →
        (∀ q ∈ D.states, q ∉ D.explored → q ≠ c' → ∃ M ∈ qList, reg.get r M = some q) →
        ∃ L',
          let res := syms.foldl (otfStepSymbol A reg C c') (D, r, qList)
          res.1.WellFormed ∧
          res.1.LangConsistent (language A) L' ∧
          hbp.Inv res.2.1 res.1.states L' ∧
          (∀ q ∈ res.1.states, res.1.Reachable q) ∧
          (∀ q, q ∉ res.1.explored → q ≠ c' → ∀ j : α, res.1.trans q j = none) ∧
          c' ∈ res.1.states ∧
          c' ∉ res.1.explored ∧
          (∀ j ∈ syms ++ done, ∃ r' ∈ res.1.states, res.1.trans c' j = some r' ∧
            L' r' = (L' c').leftQuotient [j]) ∧
          (∀ M ∈ res.2.2, ∃ q, reg.get res.2.1 M = some q ∧ q ∉ res.1.explored ∧ q ≠ c') ∧
          res.2.2.Pairwise (fun M₁ M₂ ↦ reg.get res.2.1 M₁ ≠ reg.get res.2.1 M₂) ∧
          (∀ q ∈ res.1.states, q ∉ res.1.explored → q ≠ c' →
            ∃ M ∈ res.2.2, reg.get res.2.1 M = some q) ∧
          otfPotential reg res.2.1 res.2.2 ≤ otfPotential reg r qList := by
      intro syms
      induction syms with
      | nil =>
        intro done D r qList L hwf hcons hr hreach huntr _ hc's hc'e _ hdone hqU hqI hunexp
        exact ⟨L, hwf, hcons, hr, hreach, huntr, hc's, hc'e, hdone, hqU, hqI, hunexp, le_rfl⟩
      | cons i tail ih =>
        intro done D r qList L hwf hcons hr hreach huntr hmatch hc's hc'e hc'L hdone hqU hqI hunexp
        obtain ⟨L₁, hwf₁, hcons₁, hr₁, hreach₁, huntr₁, hmatch₁, hc's₁, hc'e₁, hc'L₁,
          hdone₁, hqU₁, hqI₁, hunexp₁, hpot₁⟩ :=
          otfStepSymbol_preserves A reg hbp hwf hcons hr hreach huntr hmatch hc's hc'e hc'L
            hdone hqU hqI hunexp
        obtain ⟨L₂, hwf₂, hcons₂, hr₂, hreach₂, huntr₂, hc's₂, hc'e₂, hdone₂, hqU₂, hqI₂,
          hunexp₂, hpot₂⟩ :=
          ih (i :: done) _ _ _ L₁ hwf₁ hcons₁ hr₁ hreach₁ huntr₁ hmatch₁ hc's₁ hc'e₁ hc'L₁
            hdone₁ hqU₁ hqI₁ hunexp₁
        refine ⟨L₂, hwf₂, hcons₂, hr₂, hreach₂, huntr₂, hc's₂, hc'e₂, ?_, hqU₂, hqI₂, hunexp₂,
          hpot₂.trans hpot₁⟩
        intro j hj
        have hj' : j ∈ tail ++ i :: done := by
          simp only [List.mem_append, List.mem_cons] at hj ⊢
          tauto
        exact hdone₂ j hj'
    have hmatch₀ : ∀ j t, st.dfa.trans c' j = some t →
        reg.get st.regState (nfaStepFinset A C j) = some t := by
      intro j t ht
      rw [hinv.unexplored_trans_none c' hc'unexp j] at ht
      cases ht
    have hqU₀ : ∀ M ∈ rest, ∃ q, reg.get st.regState M = some q ∧ q ∉ st.dfa.explored ∧ q ≠ c' := by
      intro M hM
      obtain ⟨q, hqget, hqe⟩ := hinv.queue_unexplored M (hq ▸ List.mem_cons_of_mem C hM)
      refine ⟨q, hqget, hqe, fun hEq ↦ hrest_ne_c' M hM (hEq ▸ hqget)⟩
    have hunexp₀ : ∀ q ∈ st.dfa.states, q ∉ st.dfa.explored → q ≠ c' →
        ∃ M ∈ rest, reg.get st.regState M = some q := by
      intro q hqs hqe hqne
      obtain ⟨M, hMq, hMget⟩ := hinv.unexplored_queued q hqs hqe
      rw [hq] at hMq
      rcases List.mem_cons.mp hMq with rfl | hMr
      · rw [hc'get] at hMget
        exact (hqne (Option.some.inj hMget).symm).elim
      · exact ⟨M, hMr, hMget⟩
    obtain ⟨L₁, hwf₁, hcons₁, hr₁, hreach₁, huntr₁, hc's₁, _, hall₁, hqU₁, hqI₁, hunexp₁,
      hpot₁⟩ :=
      hinner alphabet [] st.dfa st.regState rest lang hinv.wf hinv.cons hinv.reg_inv hinv.reachable
        (fun q hqe _ j ↦ hinv.unexplored_trans_none q hqe j) hmatch₀ hc'st hc'unexp hc'lang.symm
        (fun _ h ↦ (List.not_mem_nil h).elim) hqU₀ hrest_inj hunexp₀
    let res := alphabet.foldl (otfStepSymbol A reg C c') (st.dfa, st.regState, rest)
    let D₁ : PartialDFA α := { res.1 with explored := insert c' res.1.explored }
    let r₁ := res.2.1
    let q₁ := res.2.2
    have hD₁wf : D₁.WellFormed := by
      refine ⟨hwf₁.start_mem, hwf₁.accept_sub,
        Finset.insert_subset_iff.mpr ⟨hc's₁, hwf₁.explored_sub⟩,
        hwf₁.le_cntr, ?_, hwf₁.trans_closed⟩
      intro q hqe i
      rcases Finset.mem_insert.mp hqe with rfl | hqe'
      · obtain ⟨t, ht_st, ht_tr, _⟩ := hall₁ i (List.mem_append_left [] (hα i))
        exact ⟨t, ht_st, ht_tr⟩
      · exact hwf₁.explored_total q hqe' i
    have hD₁cons : D₁.LangConsistent (language A) L₁ := by
      refine ⟨hcons₁.start_lang, hcons₁.accept_iff, ?_⟩
      intro q hqe i
      rcases Finset.mem_insert.mp hqe with rfl | hqe'
      · exact hall₁ i (List.mem_append_left [] (hα i))
      · exact hcons₁.trans_explored q hqe' i
    have hD₁inv_for : ∀ t' : thresh.State, OTFInv A reg hbp.toRegistrySpec
        { dfa := D₁, regState := r₁, queue := q₁,
          threshState := t', steps := st.steps + 1 } L₁ := by
      intro t'
      refine ⟨hD₁wf, hD₁cons, hr₁, hreach₁, ?_, ?_, hqI₁, ?_⟩
      · intro q hqe j
        have hnot : q ∉ res.1.explored ∧ q ≠ c' := by
          simp only [D₁, Finset.mem_insert, not_or] at hqe
          exact ⟨hqe.2, hqe.1⟩
        exact huntr₁ q hnot.1 hnot.2 j
      · intro M hM
        obtain ⟨q, hqget, hqe, hqne⟩ := hqU₁ M hM
        refine ⟨q, hqget, ?_⟩
        simp only [D₁, Finset.mem_insert, not_or]
        exact ⟨hqne, hqe⟩
      · intro q hqs hqe
        simp only [D₁, Finset.mem_insert, not_or] at hqe
        exact hunexp₁ q hqs hqe.2 hqe.1
    have hpot_drop : otfPotential reg r₁ q₁ + 1 ≤ otfPotential reg st.regState st.queue := by
      have hpop : otfPotential reg st.regState rest + 1 =
          otfPotential reg st.regState st.queue := by
        unfold otfPotential
        rw [hq, List.length_cons]
        omega
      change otfPotential reg r₁ q₁ ≤ otfPotential reg st.regState rest at hpot₁
      omega
    have hstep_unfold : otfStep A reg thresh alphabet st =
        let (trig, t') := thresh.check st.threshState D₁
        if trig then
          let (D₂, pairs) := D₁.minimize
          { dfa := D₂, regState := applyUnifyPairs reg r₁ pairs, queue := q₁,
            threshState := t', steps := st.steps + 1 }
        else
          { dfa := D₁, regState := r₁, queue := q₁, threshState := t', steps := st.steps + 1 } := by
      simp only [otfStep, hq, hc'get, res, D₁, r₁, q₁]
    rw [hstep_unfold]
    cases htr : thresh.check st.threshState D₁ with
    | mk trig t' =>
      cases trig with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨L₁, hD₁inv_for t', hq ▸ hpot_drop, trivial⟩
      | true =>
        simp only [↓reduceIte]
        have hD₁inv := hD₁inv_for t'
        obtain ⟨hr₂, hmono₂⟩ := applyUnifyPairs_preserves A reg hbp.toRegistrySpec hD₁wf hD₁cons hr₁
        have hpres₂ := applyUnifyPairs_preserves_unexplored A reg hbp hD₁wf hD₁cons hr₁
        let D₂ := (D₁.minimize).1
        let r₂ := applyUnifyPairs reg r₁ (D₁.minimize).2
        have hD₂inv : OTFInv A reg hbp.toRegistrySpec
            { dfa := D₂, regState := r₂, queue := q₁,
              threshState := t', steps := st.steps + 1 } L₁ := by
          refine ⟨PartialDFA.minimize_wellFormed D₁ hD₁wf,
            PartialDFA.minimize_langConsistent D₁ hD₁wf hD₁cons,
            hr₂, PartialDFA.minimize_all_reachable D₁ hD₁wf hreach₁, ?_, ?_, ?_, ?_⟩
          · intro q hqe j
            change (if q ∈ D₂.states then (D₁.trans q j).map D₁.refineRep else none) = none
            split_ifs with hqs
            · have hqD₁ := PartialDFA.mem_minimize_states_iff.mp hqs
              have hq_unexp : q ∉ D₁.explored := fun hmem ↦
                hqe (Finset.mem_image.mpr ⟨q, hmem, hqD₁.2⟩)
              rw [hD₁inv.unexplored_trans_none q hq_unexp j]
              rfl
            · rfl
          · intro M hM
            obtain ⟨q, hqget, hqe⟩ := hD₁inv.queue_unexplored M hM
            have hqget₂ : reg.get r₂ M = some q := hpres₂ M q hqe hqget
            have hq_unexp₂ : q ∉ D₂.explored := by
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨u, hu, huq⟩
              have hu_st : u ∈ D₁.states := hD₁wf.explored_sub hu
              have hre := (PartialDFA.refineRep_explored_iff hu_st).mpr hu
              exact hqe (huq ▸ hre)
            exact ⟨q, hqget₂, hq_unexp₂⟩
          · refine hqI₁.imp_of_mem ?_
            intro M₁ M₂ hM₁ hM₂ hne
            obtain ⟨q₁', hq₁g, hq₁e⟩ := hD₁inv.queue_unexplored M₁ hM₁
            obtain ⟨q₂', hq₂g, hq₂e⟩ := hD₁inv.queue_unexplored M₂ hM₂
            rw [hpres₂ M₁ q₁' hq₁e hq₁g, hpres₂ M₂ q₂' hq₂e hq₂g]
            rw [hq₁g, hq₂g] at hne
            exact hne
          · intro q hqs hqe
            have hqD₁ := PartialDFA.mem_minimize_states_iff.mp hqs
            have hq_unexp₁ : q ∉ D₁.explored := fun hmem ↦
              hqe (Finset.mem_image.mpr ⟨q, hmem, hqD₁.2⟩)
            obtain ⟨M, hMq, hMget⟩ := hD₁inv.unexplored_queued q hqD₁.1 hq_unexp₁
            exact ⟨M, hMq, hpres₂ M q hq_unexp₁ hMget⟩
        have hpot₂ : otfPotential reg r₂ q₁ ≤ otfPotential reg r₁ q₁ := by
          unfold otfPotential
          have hle : (Finset.univ.filter (fun M : Finset S ↦ (reg.get r₂ M).isNone)).card ≤
              (Finset.univ.filter (fun M : Finset S ↦ (reg.get r₁ M).isNone)).card :=
            uncovered_card_mono hmono₂
          omega
        refine ⟨L₁, hD₂inv, ?_, trivial⟩
        have hdrop' : otfPotential reg r₂ q₁ + 1 ≤ otfPotential reg st.regState st.queue := by
          omega
        exact hq ▸ hdrop'

private lemma otfRunFuel_terminates_and_inv {S α : Type*} [Fintype S] [DecidableEq S] [Fintype α]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S) (thresh : ThresholdPred α)
    (hbp : RegistryBindingPreserving A reg) (alphabet : List α)
    (hα : ∀ i : α, i ∈ alphabet) :
    ∀ (fuel : ℕ) (st : OTFState S α reg.State thresh.State) (lang : ℕ → Language α),
      OTFInv A reg hbp.toRegistrySpec st lang →
      otfPotential reg st.regState st.queue ≤ fuel →
      ∃ lang',
        let fin := otfRunFuel A reg thresh alphabet fuel st
        OTFInv A reg hbp.toRegistrySpec fin lang' ∧
        fin.queue = [] ∧
        fin.steps ≤ st.steps + otfPotential reg st.regState st.queue := by
  intro fuel
  induction fuel with
  | zero =>
    intro st lang hinv hpot
    have hq_nil : st.queue = [] := by
      have hlen : st.queue.length = 0 := by
        unfold otfPotential at hpot
        omega
      exact List.eq_nil_of_length_eq_zero hlen
    exact ⟨lang, hinv, hq_nil, Nat.le_add_right ..⟩
  | succ fuel ih =>
    intro st lang hinv hpot
    by_cases hemp : st.queue.isEmpty
    · have hq_nil : st.queue = [] := List.isEmpty_iff.mp hemp
      simp only [otfRunFuel, hemp, ↓reduceIte]
      exact ⟨lang, hinv, hq_nil, Nat.le_add_right ..⟩
    · have hnon : st.queue ≠ [] := fun h ↦ hemp (List.isEmpty_iff.mpr h)
      obtain ⟨lang₁, hinv₁, hdrop, hsteps₁⟩ :=
        otfStep_preserves_and_decreases A reg thresh hbp alphabet hα hinv hnon
      obtain ⟨lang₂, hinv₂, hnil₂, hsteps₂⟩ :=
        ih (otfStep A reg thresh alphabet st) lang₁ hinv₁ (by omega)
      have hf : st.queue.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [otfRunFuel, hf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨lang₂, hinv₂, hnil₂, ?_⟩
      omega

/-- **Main Termination and Correctness Theorem for Algorithm 1** (`main.tex:275-330, 366-390`):
for any NFA `A`, any `RegistryBindingPreserving` equivalence registry `reg`, any threshold
predicate `thresh`, and any exhaustive list `alphabet` of `α`, `otfRun` terminates in at most
`2 ^ Fintype.card S` iterations with an empty worklist, producing a well-formed, fully explored,
reachable DFA whose accepted language equals `language A`. -/
theorem otfRun_terminates_and_correct {S α : Type*} [Fintype S] [DecidableEq S] [Fintype α]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S) (thresh : ThresholdPred α)
    (hbp : RegistryBindingPreserving A reg) (alphabet : List α)
    (hα : ∀ i : α, i ∈ alphabet) :
    let fin := otfRun A reg thresh alphabet
    fin.queue = [] ∧
    fin.steps ≤ 2 ^ Fintype.card S ∧
    ∃ (hwf : fin.dfa.WellFormed) (htot : fin.dfa.states ⊆ fin.dfa.explored),
      (∀ q ∈ fin.dfa.states, fin.dfa.Reachable q) ∧
      language (fin.dfa.toDAFinAcc hwf htot) = language A := by
  obtain ⟨lang, hinv, hnil, hsteps⟩ :=
    otfRunFuel_terminates_and_inv A reg thresh hbp alphabet hα (2 ^ Fintype.card S)
      (otfInit A reg thresh) _ (otfInit_inv A reg thresh hbp.toRegistrySpec)
      (otfInit_potential_le A reg thresh hbp.toRegistrySpec)
  have hpot0 := otfInit_potential_le A reg thresh hbp.toRegistrySpec
  have htot : (otfRun A reg thresh alphabet).dfa.states ⊆
      (otfRun A reg thresh alphabet).dfa.explored := by
    intro q hqs
    by_contra hqe
    obtain ⟨M, hMq, _⟩ := hinv.unexplored_queued q hqs hqe
    rw [hnil] at hMq
    exact List.not_mem_nil hMq
  refine ⟨hnil, ?_, hinv.wf, htot, hinv.reachable,
    PartialDFA.language_toDAFinAcc_eq _ hinv.wf htot hinv.cons⟩
  unfold otfRun
  have h0 : (otfInit A reg thresh).steps = 0 := rfl
  omega

/-- **Canonization Theorem for OTF** (`main.tex:362-363`):
running Algorithm 1 with any `RegistryBindingPreserving` registry and threshold predicate, followed
by final minimization `PartialDFA.minimize`, yields a canonical minimal DFA accepting
`language A`. -/
theorem otfCanonize_isMinimal {S α : Type} [Fintype S] [DecidableEq S] [Fintype α]
    (A : NA.FinAcc S α) (reg : EquivalenceRegistry S) (thresh : ThresholdPred α)
    (hbp : RegistryBindingPreserving A reg) (alphabet : List α)
    (hα : ∀ i : α, i ∈ alphabet) :
    let D := (otfRun A reg thresh alphabet).dfa
    ∃ (hwf' : (D.minimize).1.WellFormed)
      (htot' : (D.minimize).1.states ⊆ (D.minimize).1.explored),
      ((D.minimize).1.toDAFinAcc hwf' htot').IsMinimalAutomaton (language A) := by
  obtain ⟨_, _, hwf, htot, hreach, hlang⟩ :=
    otfRun_terminates_and_correct A reg thresh hbp alphabet hα
  let D := (otfRun A reg thresh alphabet).dfa
  have hmin := PartialDFA.minimize_isMinimal_of_explored D hwf htot hreach
  have hlangNA : language D.toNAFinAcc = language A :=
    (PartialDFA.language_toDAFinAcc_eq_toNAFinAcc D hwf htot).symm.trans hlang
  rw [hlangNA] at hmin
  exact ⟨PartialDFA.minimize_wellFormed D hwf,
    PartialDFA.minimize_explored_of_explored D htot, hmin⟩

end Algorithm1

section HashRegistry

/-- One-to-one hash-table equivalence registry (`main.tex:261, 368`) with `UNIFY(s', t')`
remapping `t'` to `s'` so it remains sound under arbitrary thresholds as well. -/
@[expose]
def hashRegistry (S : Type*) [DecidableEq S] : EquivalenceRegistry S where
  State := List (Finset S × ℕ)
  init := []
  get r M := r.lookup M
  put r M q := (M, q) :: r
  unify r s' t' := r.map (fun p ↦ (p.1, if p.2 = t' then s' else p.2))

/-- One-to-one hash-table equivalence registry with `UNIFY` implemented literally as a no-op
(`main.tex:261`), replicating classic subset construction when `threshold = neverThreshold`. -/
@[expose]
def hashRegistryNoOp (S : Type*) [DecidableEq S] : EquivalenceRegistry S where
  State := List (Finset S × ℕ)
  init := []
  get r M := r.lookup M
  put r M q := (M, q) :: r
  unify r _ _ := r

variable {S α : Type*} [DecidableEq S]

private lemma mem_of_lookup_eq_some {β γ : Type*} [DecidableEq β]
    {l : List (β × γ)} {k : β} {v : γ} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [List.lookup_cons] at h
    cases hk : (k == a) with
    | true =>
      rw [hk] at h; cases h; rw [beq_iff_eq.mp hk]; exact List.mem_cons_self ..
    | false => rw [hk] at h; exact List.mem_cons_of_mem (a, b) (ih h)

private lemma lookup_map_snd {β : Type*} [DecidableEq β] {l : List (β × ℕ)} (f : ℕ → ℕ) (k : β) :
    (l.map (fun p ↦ (p.1, f p.2))).lookup k = (l.lookup k).map f := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [List.map_cons, List.lookup_cons]
    cases (k == a) <;> [exact ih; rfl]

/-- `hashRegistry` satisfies full `RegistryBindingPreserving` for every NFA `A`. -/
def hashRegistrySpec (A : NA.FinAcc S α) :
    RegistryBindingPreserving A (hashRegistry S) where
  Inv (r : List (Finset S × ℕ)) active lang :=
    ∀ p ∈ r, p.2 ∈ active ∧ metastateLang A (p.1 : Set S) = lang p.2
  init_inv _ _ hp := (List.not_mem_nil hp).elim
  get_sound {r active lang M q} hinv hget :=
    hinv (M, q) (mem_of_lookup_eq_some (l := (r : List (Finset S × ℕ))) hget)
  put_inv {r active lang M n'} hinv _ hfresh p hp := by
    change p ∈ (M, n') :: (r : List (Finset S × ℕ)) at hp
    rcases List.mem_cons.mp hp with rfl | hpr
    · exact ⟨Finset.mem_insert_self ..,
        (Function.update_self n' (metastateLang A (M : Set S)) lang).symm⟩
    · obtain ⟨hact, hlang⟩ := hinv p hpr
      have hne : p.2 ≠ n' := fun hEq ↦ hfresh (hEq ▸ hact)
      exact ⟨Finset.mem_insert_of_mem hact, hlang.trans (Function.update_of_ne hne _ _).symm⟩
  put_get_self {r _ _ M n'} _ _ _ := by
    let r' : List (Finset S × ℕ) := r
    change List.lookup M ((M, n') :: r') = some n'
    simp only [List.lookup_cons, beq_self_eq_true]
  put_covers_mono {r _ _ M n' X} _ hnone _ hsome := by
    let r' : List (Finset S × ℕ) := r
    have hne : X ≠ M := by
      rintro rfl
      change List.lookup X r' = none at hnone
      change (List.lookup X r').isSome = true at hsome
      rw [hnone] at hsome; cases hsome
    change (List.lookup X ((M, n') :: r')).isSome = true
    simp only [List.lookup_cons, beq_false_of_ne hne]; exact hsome
  unify_inv {r active lang s' t'} hinv hs _ hne hlang p hp := by
    change p ∈ (r : List (Finset S × ℕ)).map (fun q ↦ (q.1, if q.2 = t' then s' else q.2)) at hp
    rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
    obtain ⟨hact₀, hlang₀⟩ := hinv p₀ hp₀
    dsimp only
    split_ifs with ht
    · refine ⟨Finset.mem_erase.mpr ⟨hne, hs⟩, ?_⟩
      rw [hlang, ← ht]; exact hlang₀
    · exact ⟨Finset.mem_erase.mpr ⟨ht, hact₀⟩, hlang₀⟩
  unify_covers_mono {r _ _ s' t' X} _ _ _ _ _ hsome := by
    change (List.lookup X
      ((r : List (Finset S × ℕ)).map (fun p ↦ (p.1, if p.2 = t' then s' else p.2)))).isSome = true
    change (List.lookup X (r : List (Finset S × ℕ))).isSome = true at hsome
    rw [lookup_map_snd (l := (r : List (Finset S × ℕ))) (f := fun q ↦ if q = t' then s' else q) X]
    cases h : List.lookup X (r : List (Finset S × ℕ)) with
    | none => rw [h] at hsome; cases hsome
    | some _ => rfl
  put_preserves_get {r _ _ M n' X q} _ hnone _ hget := by
    let r' : List (Finset S × ℕ) := r
    have hne : X ≠ M := by
      rintro rfl
      change List.lookup X r' = none at hnone
      change List.lookup X r' = some q at hget
      rw [hnone] at hget; cases hget
    change List.lookup X ((M, n') :: r') = some q
    simp only [List.lookup_cons, beq_false_of_ne hne]; exact hget
  unify_preserves_other {r _ _ s' t' X q} _ _ _ _ _ _ hqt hget := by
    change List.lookup X
      ((r : List (Finset S × ℕ)).map (fun p ↦ (p.1, if p.2 = t' then s' else p.2))) = some q
    change List.lookup X (r : List (Finset S × ℕ)) = some q at hget
    rw [lookup_map_snd (l := (r : List (Finset S × ℕ))) (f := fun v ↦ if v = t' then s' else v) X,
      hget]
    simp only [Option.map_some, hqt, ↓reduceIte]

/-- With `neverThreshold` (constant `false`), `hashRegistryNoOp` produces the exact same OTF trace
as `hashRegistry` because `unify` is never invoked (`main.tex:261, 368`). -/
theorem otfRun_hashRegistryNoOp_eq [Fintype S] [Fintype α]
    (A : NA.FinAcc S α) (alphabet : List α) :
    (otfRun A (hashRegistryNoOp S) (neverThreshold α) alphabet).dfa =
      (otfRun A (hashRegistry S) (neverThreshold α) alphabet).dfa ∧
    (otfRun A (hashRegistryNoOp S) (neverThreshold α) alphabet).queue =
      (otfRun A (hashRegistry S) (neverThreshold α) alphabet).queue ∧
    (otfRun A (hashRegistryNoOp S) (neverThreshold α) alphabet).steps =
      (otfRun A (hashRegistry S) (neverThreshold α) alphabet).steps := by
  have hstep : ∀ (st₁ : OTFState S α (hashRegistryNoOp S).State (neverThreshold α).State)
      (st₂ : OTFState S α (hashRegistry S).State (neverThreshold α).State),
      st₁.dfa = st₂.dfa → st₁.regState = st₂.regState → st₁.queue = st₂.queue →
      st₁.steps = st₂.steps →
      let n₁ := otfStep A (hashRegistryNoOp S) (neverThreshold α) alphabet st₁
      let n₂ := otfStep A (hashRegistry S) (neverThreshold α) alphabet st₂
      n₁.dfa = n₂.dfa ∧ n₁.regState = n₂.regState ∧ n₁.queue = n₂.queue ∧ n₁.steps = n₂.steps := by
    rintro ⟨d₁, r₁, q₁, t₁, s₁⟩ ⟨d₂, r₂, q₂, t₂, s₂⟩ rfl rfl rfl rfl
    cases q₁ with
    | nil => exact ⟨rfl, rfl, rfl, rfl⟩
    | cons C rest =>
      simp only [otfStep, neverThreshold, Bool.false_eq_true, ↓reduceIte]
      have hget_eq : (hashRegistryNoOp S).get r₁ C = (hashRegistry S).get r₁ C := rfl
      rw [hget_eq]
      cases (hashRegistry S).get r₁ C with
      | none => exact ⟨rfl, rfl, rfl, rfl⟩
      | some c' =>
        have hfold : ∀ (syms : List α)
            (acc₁ : PartialDFA α × (hashRegistryNoOp S).State × List (Finset S))
            (acc₂ : PartialDFA α × (hashRegistry S).State × List (Finset S)),
            acc₁.1 = acc₂.1 → acc₁.2.1 = acc₂.2.1 → acc₁.2.2 = acc₂.2.2 →
            let f₁ := syms.foldl (otfStepSymbol A (hashRegistryNoOp S) C c') acc₁
            let f₂ := syms.foldl (otfStepSymbol A (hashRegistry S) C c') acc₂
            f₁.1 = f₂.1 ∧ f₁.2.1 = f₂.2.1 ∧ f₁.2.2 = f₂.2.2 := by
          intro syms
          induction syms with
          | nil => intro _ _ h1 h2 h3; exact ⟨h1, h2, h3⟩
          | cons i tl ih =>
            intro ⟨da, ra, qa⟩ ⟨db, rb, qb⟩ h1 h2 h3
            dsimp only at h1 h2 h3
            subst h1 h2 h3
            simp only [List.foldl_cons]
            exact ih _ _ rfl rfl rfl
        obtain ⟨hd', hr', hq'⟩ := hfold alphabet (d₁, r₁, rest) (d₁, r₁, rest) rfl rfl rfl
        dsimp only
        refine ⟨?_, hr', hq', rfl⟩
        rw [hd']
  have hfuel : ∀ n (st₁ : OTFState S α (hashRegistryNoOp S).State (neverThreshold α).State)
      (st₂ : OTFState S α (hashRegistry S).State (neverThreshold α).State),
      st₁.dfa = st₂.dfa → st₁.regState = st₂.regState → st₁.queue = st₂.queue →
      st₁.steps = st₂.steps →
      let f₁ := otfRunFuel A (hashRegistryNoOp S) (neverThreshold α) alphabet n st₁
      let f₂ := otfRunFuel A (hashRegistry S) (neverThreshold α) alphabet n st₂
      f₁.dfa = f₂.dfa ∧ f₁.regState = f₂.regState ∧ f₁.queue = f₂.queue ∧ f₁.steps = f₂.steps := by
    intro n
    induction n with
    | zero => intro _ _ hd hr hq hs; exact ⟨hd, hr, hq, hs⟩
    | succ n ih =>
      intro st₁ st₂ hd hr hq hs
      simp only [otfRunFuel, hq]
      split_ifs
      · exact ⟨hd, hr, hq, hs⟩
      · obtain ⟨hd', hr', hq', hs'⟩ := hstep st₁ st₂ hd hr hq hs
        exact ih _ _ hd' hr' hq' hs'
  obtain ⟨hd, _, hq, hs⟩ := hfuel (2 ^ Fintype.card S)
    (otfInit A (hashRegistryNoOp S) (neverThreshold α))
    (otfInit A (hashRegistry S) (neverThreshold α)) rfl rfl rfl rfl
  exact ⟨hd, hq, hs⟩

/-- Classic subset construction recovery (`main.tex:261, 368`):
running Algorithm 1 with `hashRegistryNoOp` and `neverThreshold` terminates in at most
`2 ^ |S|` iterations and outputs a language-equivalent reachable DFA. -/
theorem subsetConstruction_via_otf [Fintype S] [Fintype α]
    (A : NA.FinAcc S α) (alphabet : List α) (hα : ∀ i : α, i ∈ alphabet) :
    let fin := otfRun A (hashRegistryNoOp S) (neverThreshold α) alphabet
    fin.queue = [] ∧
    fin.steps ≤ 2 ^ Fintype.card S ∧
    ∃ (hwf : fin.dfa.WellFormed) (htot : fin.dfa.states ⊆ fin.dfa.explored),
      (∀ q ∈ fin.dfa.states, fin.dfa.Reachable q) ∧
      language (fin.dfa.toDAFinAcc hwf htot) = language A := by
  obtain ⟨hd, hq, hs⟩ := otfRun_hashRegistryNoOp_eq A alphabet
  have hmain := otfRun_terminates_and_correct A (hashRegistry S) (neverThreshold α)
    (hashRegistrySpec A) alphabet hα
  dsimp only
  rw [hd, hq, hs]
  exact hmain

end HashRegistry

end Papers.arxiv_2505_10319
