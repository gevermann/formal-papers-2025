module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhao Zhou, Stavros Tripakis, "Towards
   Language Model Guided TLA+ Proof Automation", arXiv:2512.09758,
   https://arxiv.org/abs/2512.09758. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import Cslib.Foundations.Logic.Operators
public import Cslib.Logics.Propositional.Defs
public import Cslib.Logics.Propositional.NaturalDeduction.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2512_09758.Defs
public import Papers.arxiv_2512_09758.ProofTreeSoundness

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # Direct LLM and Hierarchical Recursive Proof Generation Algorithms

Formalizes Algorithms 1 and 2 (`alg:direct_llm`, `main.tex:500-513`; `alg:proof_generation`,
`main.tex:554-578`) and the combined-baseline dominance relations of Section 4.4
(`main.tex:725-749`) in Yuhao Zhou and Stavros Tripakis, *Towards Language Model Guided TLA+
Proof Automation* (`arXiv:2512.09758`).

## Main definitions

- `directLLMProveObligation`: Algorithm 1 (`DirectLLM-ProveObligation`, `main.tex:500-513`).
- `findValidDecomposition`: the bounded verification-feedback decomposition loop of Algorithm 2
  (`main.tex:563-566`).
- `proveObligation`: fuel-indexed hierarchical recursive proof generation (Algorithm 2,
  `main.tex:554-578`) with explicit failure propagation.
- `proveObligationWF`: fuel-free well-founded recursive LMGPA when decompositions strictly
  decrease a rank measure `μ : Proposition Atom → ℕ`.
- `sapgProved`, `dlpgProved`, `lmgpaProved`, `sapgPlusDlpgProved`, `totalCombinedProved`:
  proved-theorem benchmark sets from Section 4.4 (`main.tex:725-749`).

## Main results

- `directLLMProveObligation_sound`, `directLLMProveObligation_queries_le`,
  `directLLMProveObligation_queries_eq_of_not_proved`, `directLLMProveObligation_first_try`.
- `findValidDecomposition_sound`, `findValidDecomposition_queries_le`,
  `findValidDecomposition_queries_eq_of_none`.
- `proveObligation_auto_zero_queries`, `proveObligation_isCompleteProof`,
  `proveObligation_derivableIn`, `proveObligation_validInCtx`, `proveObligation_depth_le`,
  `proveObligation_queries_bound`.
- `proveObligationWF_isCompleteProof`, `proveObligationWF_derivableIn`.
- `self_decomposition_derivable`, `bySubclaims_not_complete_of_unproved_child`.
- `sapgProved_subset_lmgpaProved`, `totalCombinedProved_eq_dlpg_union_lmgpa`,
  `card_sapgProved_le_card_lmgpaProved`, `card_sapgPlusDlpg_le_card_totalCombined`.
-/

public section

namespace Papers.arxiv_2512_09758

open Cslib.Logic Cslib.Logic.InferenceSystem Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction

universe u v w

/-! ## Algorithm 1: Direct LLM-Based Proof Generation (`alg:direct_llm`, `main.tex:500-513`) -/

section DirectLLM

variable {Atom : Type u} {DefId : Type v} {Feedback : Type w}

/-- Inner retry loop of Algorithm 1 (`main.tex:506-509`), executing at most `rem` attempts while
threading verification feedback from `verifyByTLAPM` into subsequent calls of `llmGenProof`. -/
def directLLMLoop
    (llmGenProof : Ctx Atom → Proposition Atom → Option Feedback → ℕ → ProofTree Atom DefId)
    (verifyByTLAPM : Ctx Atom → Proposition Atom → ProofTree Atom DefId → Bool × Option Feedback)
    (Γ : Ctx Atom) (goal : Proposition Atom) :
    ℕ → ℕ → Option Feedback → ProofTree Atom DefId → DirectLLMOutcome Atom DefId
  | 0, _, _, lastProof => ⟨false, lastProof, 0⟩
  | rem + 1, attempt, feedback, _ =>
      let candidate := llmGenProof Γ goal feedback attempt
      let res := verifyByTLAPM Γ goal candidate
      if res.1 then
        ⟨true, candidate, 1⟩
      else
        let next := directLLMLoop llmGenProof verifyByTLAPM Γ goal rem (attempt + 1) res.2 candidate
        ⟨next.proved, next.proof, next.queries + 1⟩

/-- Algorithm 1 (`DirectLLM-ProveObligation`, `main.tex:500-513`): prompt an LLM up to
`maxRetries` times with verifier feedback until TLAPS accepts the generated proof. -/
def directLLMProveObligation (maxRetries : ℕ)
    (llmGenProof : Ctx Atom → Proposition Atom → Option Feedback → ℕ → ProofTree Atom DefId)
    (verifyByTLAPM : Ctx Atom → Proposition Atom → ProofTree Atom DefId → Bool × Option Feedback)
    (Γ : Ctx Atom) (goal : Proposition Atom) : DirectLLMOutcome Atom DefId :=
  directLLMLoop llmGenProof verifyByTLAPM Γ goal maxRetries 0 none (.unproved goal)

/-- Step equation for `directLLMLoop` at `0` remaining retries. -/
@[simp]
theorem directLLMLoop_zero
    (llmGenProof : Ctx Atom → Proposition Atom → Option Feedback → ℕ → ProofTree Atom DefId)
    (verifyByTLAPM : Ctx Atom → Proposition Atom → ProofTree Atom DefId → Bool × Option Feedback)
    (Γ : Ctx Atom) (goal : Proposition Atom) (attempt : ℕ) (fb : Option Feedback)
    (last : ProofTree Atom DefId) :
    directLLMLoop llmGenProof verifyByTLAPM Γ goal 0 attempt fb last = ⟨false, last, 0⟩ := by rfl

/-- Step equation for `directLLMLoop` when an attempt fails verification. -/
theorem directLLMLoop_succ_of_false
    (llmGenProof : Ctx Atom → Proposition Atom → Option Feedback → ℕ → ProofTree Atom DefId)
    (verifyByTLAPM : Ctx Atom → Proposition Atom → ProofTree Atom DefId → Bool × Option Feedback)
    (Γ : Ctx Atom) (goal : Proposition Atom) (rem attempt : ℕ) (fb : Option Feedback)
    (last : ProofTree Atom DefId)
    (hFail : (verifyByTLAPM Γ goal (llmGenProof Γ goal fb attempt)).1 = false) :
    directLLMLoop llmGenProof verifyByTLAPM Γ goal (rem + 1) attempt fb last =
      let next := directLLMLoop llmGenProof verifyByTLAPM Γ goal rem (attempt + 1)
        (verifyByTLAPM Γ goal (llmGenProof Γ goal fb attempt)).2 (llmGenProof Γ goal fb attempt)
      ⟨next.proved, next.proof, next.queries + 1⟩ := by
  simp [directLLMLoop, hFail]

/-- Step equation for `directLLMLoop` when an attempt passes verification. -/
theorem directLLMLoop_succ_of_true
    (llmGenProof : Ctx Atom → Proposition Atom → Option Feedback → ℕ → ProofTree Atom DefId)
    (verifyByTLAPM : Ctx Atom → Proposition Atom → ProofTree Atom DefId → Bool × Option Feedback)
    (Γ : Ctx Atom) (goal : Proposition Atom) (rem attempt : ℕ) (fb : Option Feedback)
    (last : ProofTree Atom DefId)
    (hOk : (verifyByTLAPM Γ goal (llmGenProof Γ goal fb attempt)).1 = true) :
    directLLMLoop llmGenProof verifyByTLAPM Γ goal (rem + 1) attempt fb last =
      ⟨true, llmGenProof Γ goal fb attempt, 1⟩ := by
  simp [directLLMLoop, hOk]

/-- Unfolding `directLLMProveObligation` to its initial loop state. -/
theorem directLLMProveObligation_eq_loop (maxRetries : ℕ)
    (llmGenProof : Ctx Atom → Proposition Atom → Option Feedback → ℕ → ProofTree Atom DefId)
    (verifyByTLAPM : Ctx Atom → Proposition Atom → ProofTree Atom DefId → Bool × Option Feedback)
    (Γ : Ctx Atom) (goal : Proposition Atom) :
    directLLMProveObligation maxRetries llmGenProof verifyByTLAPM Γ goal =
      directLLMLoop llmGenProof verifyByTLAPM Γ goal maxRetries 0 none (.unproved goal) := by rfl

private theorem directLLMLoop_queries_le
    (llmGenProof : Ctx Atom → Proposition Atom → Option Feedback → ℕ → ProofTree Atom DefId)
    (verifyByTLAPM : Ctx Atom → Proposition Atom → ProofTree Atom DefId → Bool × Option Feedback)
    (Γ : Ctx Atom) (goal : Proposition Atom) :
    ∀ (rem attempt : ℕ) (fb : Option Feedback) (last : ProofTree Atom DefId),
      (directLLMLoop llmGenProof verifyByTLAPM Γ goal rem attempt fb last).queries ≤ rem
  | 0, _, _, _ => by simp [directLLMLoop]
  | rem + 1, attempt, fb, last => by
    simp only [directLLMLoop]
    split
    · dsimp only
      omega
    · dsimp only
      have ih := directLLMLoop_queries_le llmGenProof verifyByTLAPM Γ goal rem (attempt + 1)
        (verifyByTLAPM Γ goal (llmGenProof Γ goal fb attempt)).2
        (llmGenProof Γ goal fb attempt)
      omega

/-- Algorithm 1 never issues more than `maxRetries` LLM queries (`main.tex:506-509`). -/
theorem directLLMProveObligation_queries_le (maxRetries : ℕ)
    (llmGenProof : Ctx Atom → Proposition Atom → Option Feedback → ℕ → ProofTree Atom DefId)
    (verifyByTLAPM : Ctx Atom → Proposition Atom → ProofTree Atom DefId → Bool × Option Feedback)
    (Γ : Ctx Atom) (goal : Proposition Atom) :
    (directLLMProveObligation maxRetries llmGenProof verifyByTLAPM Γ goal).queries ≤ maxRetries :=
  directLLMLoop_queries_le llmGenProof verifyByTLAPM Γ goal maxRetries 0 none (.unproved goal)

private theorem directLLMLoop_queries_eq_of_not_proved
    (llmGenProof : Ctx Atom → Proposition Atom → Option Feedback → ℕ → ProofTree Atom DefId)
    (verifyByTLAPM : Ctx Atom → Proposition Atom → ProofTree Atom DefId → Bool × Option Feedback)
    (Γ : Ctx Atom) (goal : Proposition Atom) :
    ∀ (rem attempt : ℕ) (fb : Option Feedback) (last : ProofTree Atom DefId),
      (directLLMLoop llmGenProof verifyByTLAPM Γ goal rem attempt fb last).proved = false →
      (directLLMLoop llmGenProof verifyByTLAPM Γ goal rem attempt fb last).queries = rem
  | 0, _, _, _, _ => by simp [directLLMLoop]
  | rem + 1, attempt, fb, last, hfail => by
    simp only [directLLMLoop] at hfail ⊢
    split at hfail
    · cases hfail
    · rename_i hneg
      split
      · rename_i hpos
        exact absurd hpos hneg
      · dsimp only
        have ih := directLLMLoop_queries_eq_of_not_proved llmGenProof verifyByTLAPM Γ goal rem
          (attempt + 1)
          (verifyByTLAPM Γ goal (llmGenProof Γ goal fb attempt)).2
          (llmGenProof Γ goal fb attempt) hfail
        omega

/-- When Algorithm 1 fails to prove a theorem, it exhausts all `maxRetries` LLM queries. -/
theorem directLLMProveObligation_queries_eq_of_not_proved (maxRetries : ℕ)
    (llmGenProof : Ctx Atom → Proposition Atom → Option Feedback → ℕ → ProofTree Atom DefId)
    (verifyByTLAPM : Ctx Atom → Proposition Atom → ProofTree Atom DefId → Bool × Option Feedback)
    (Γ : Ctx Atom) (goal : Proposition Atom)
    (hfail : (directLLMProveObligation maxRetries llmGenProof verifyByTLAPM Γ goal).proved =
      false) :
    (directLLMProveObligation maxRetries llmGenProof verifyByTLAPM Γ goal).queries = maxRetries :=
  directLLMLoop_queries_eq_of_not_proved llmGenProof verifyByTLAPM Γ goal maxRetries 0 none
    (.unproved goal) hfail

private theorem directLLMLoop_verified
    (llmGenProof : Ctx Atom → Proposition Atom → Option Feedback → ℕ → ProofTree Atom DefId)
    (verifyByTLAPM : Ctx Atom → Proposition Atom → ProofTree Atom DefId → Bool × Option Feedback)
    (Γ : Ctx Atom) (goal : Proposition Atom) :
    ∀ (rem attempt : ℕ) (fb : Option Feedback) (last : ProofTree Atom DefId),
      (directLLMLoop llmGenProof verifyByTLAPM Γ goal rem attempt fb last).proved = true →
      (verifyByTLAPM Γ goal
        (directLLMLoop llmGenProof verifyByTLAPM Γ goal rem attempt fb last).proof).1 = true
  | 0, _, _, _, h => by simp [directLLMLoop] at h
  | rem + 1, attempt, fb, last, h => by
    simp only [directLLMLoop] at h ⊢
    split at h
    · rename_i hok
      split
      · exact hok
      · rename_i hneg
        exact absurd hok hneg
    · rename_i hneg
      split
      · rename_i hok
        exact absurd hok hneg
      · exact directLLMLoop_verified llmGenProof verifyByTLAPM Γ goal rem (attempt + 1)
          (verifyByTLAPM Γ goal (llmGenProof Γ goal fb attempt)).2
          (llmGenProof Γ goal fb attempt) h

/-- Soundness of Algorithm 1 (`alg:direct_llm`): whenever `verifyByTLAPM` certifies completeness
and `directLLMProveObligation` returns `proved = true`, the returned proof tree is a complete
proof of `(Γ, goal)`. -/
theorem directLLMProveObligation_isCompleteProof (maxRetries : ℕ)
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (llmGenProof : Ctx Atom → Proposition Atom → Option Feedback → ℕ → ProofTree Atom DefId)
    (verifyByTLAPM : Ctx Atom → Proposition Atom → ProofTree Atom DefId → Bool × Option Feedback)
    (Γ : Ctx Atom) (goal : Proposition Atom)
    (hVerSound : ∀ t, (verifyByTLAPM Γ goal t).1 = true →
      IsCompleteProof verifyAuto verifyDecomp ⟨Γ, goal⟩ t)
    (hProved :
      (directLLMProveObligation maxRetries llmGenProof verifyByTLAPM Γ goal).proved = true) :
    IsCompleteProof verifyAuto verifyDecomp ⟨Γ, goal⟩
      (directLLMProveObligation maxRetries llmGenProof verifyByTLAPM Γ goal).proof :=
  hVerSound _ (directLLMLoop_verified llmGenProof verifyByTLAPM Γ goal maxRetries 0 none
    (.unproved goal) hProved)

/-- End-to-end logical soundness of Algorithm 1 into `Cslib.Logic.PL.NaturalDeduction`. -/
theorem directLLMProveObligation_derivableIn [DecidableEq Atom] {T : Set (Proposition Atom)}
    (maxRetries : ℕ)
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (llmGenProof : Ctx Atom → Proposition Atom → Option Feedback → ℕ → ProofTree Atom DefId)
    (verifyByTLAPM : Ctx Atom → Proposition Atom → ProofTree Atom DefId → Bool × Option Feedback)
    (Γ : Ctx Atom) (goal : Proposition Atom)
    (hAutoSound : ∀ c d, verifyAuto Γ c d = true → DerivableIn (ND T) (Γ ⊢ c))
    (hDecompSound : ∀ c sub, verifyDecomp Γ c sub = true →
      DerivableIn (ND T) (Γ ⊢ ((⋀sub) → c)))
    (hVerSound : ∀ t, (verifyByTLAPM Γ goal t).1 = true →
      IsCompleteProof verifyAuto verifyDecomp ⟨Γ, goal⟩ t)
    (hProved :
      (directLLMProveObligation maxRetries llmGenProof verifyByTLAPM Γ goal).proved = true) :
    DerivableIn (ND T) (Γ ⊢ goal) :=
  (directLLMProveObligation_isCompleteProof maxRetries verifyAuto verifyDecomp llmGenProof
    verifyByTLAPM Γ goal hVerSound hProved).derivableIn hAutoSound hDecompSound

/-- Early exit on first attempt: if `1 ≤ maxRetries` and the initial LLM proof passes
verification, Algorithm 1 stops immediately after 1 query. -/
theorem directLLMProveObligation_first_try {maxRetries : ℕ} (hPos : 1 ≤ maxRetries)
    (llmGenProof : Ctx Atom → Proposition Atom → Option Feedback → ℕ → ProofTree Atom DefId)
    (verifyByTLAPM : Ctx Atom → Proposition Atom → ProofTree Atom DefId → Bool × Option Feedback)
    (Γ : Ctx Atom) (goal : Proposition Atom)
    (hFirst : (verifyByTLAPM Γ goal (llmGenProof Γ goal none 0)).1 = true) :
    directLLMProveObligation maxRetries llmGenProof verifyByTLAPM Γ goal =
      ⟨true, llmGenProof Γ goal none 0, 1⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hPos
  simp [directLLMProveObligation, directLLMLoop, hFirst]

end DirectLLM

/-! ## Algorithm 2: Hierarchical Proof Generation (`alg:proof_generation`, `main.tex:554-578`) -/

section HierarchicalLMGPA

variable {Atom : Type u} {DefId : Type v} {Feedback : Type w}

/-- Inner `repeat ... until` decomposition-verification loop of Algorithm 2 (`main.tex:563-566`).
-/
def findValidDecompositionLoop
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (Γ : Ctx Atom) (goal : Proposition Atom) :
    ℕ → ℕ → Option Feedback → DecompAttemptOutcome Atom
  | 0, _, _ => ⟨none, 0⟩
  | rem + 1, attempt, fb =>
      let subClaims := decompose Γ goal fb attempt
      if verifyDecomp Γ goal subClaims then
        ⟨some subClaims, 1⟩
      else
        let next := findValidDecompositionLoop decompose decompFeedback verifyDecomp Γ goal
          rem (attempt + 1) (decompFeedback Γ goal subClaims)
        ⟨next.subclaims, next.queries + 1⟩

/-- Bounded decomposition search for `(Γ, goal)` with up to `maxRetries` LLM calls
(`main.tex:563-566`). -/
def findValidDecomposition (maxRetries : ℕ)
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (Γ : Ctx Atom) (goal : Proposition Atom) : DecompAttemptOutcome Atom :=
  findValidDecompositionLoop decompose decompFeedback verifyDecomp Γ goal maxRetries 0 none

private theorem findValidDecompositionLoop_sound
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (Γ : Ctx Atom) (goal : Proposition Atom) :
    ∀ (rem attempt : ℕ) (fb : Option Feedback) {subs : List (Proposition Atom)},
      (findValidDecompositionLoop decompose decompFeedback verifyDecomp
        Γ goal rem attempt fb).subclaims = some subs →
      verifyDecomp Γ goal subs = true
  | 0, _, _, _, h => by simp [findValidDecompositionLoop] at h
  | rem + 1, attempt, fb, subs, h => by
    simp only [findValidDecompositionLoop] at h
    split at h
    · rename_i hok
      injection h with hEq
      rw [← hEq]
      exact hok
    · exact findValidDecompositionLoop_sound decompose decompFeedback verifyDecomp Γ goal
        rem (attempt + 1) (decompFeedback Γ goal (decompose Γ goal fb attempt)) h

/-- Every decomposition returned by `findValidDecomposition` passes `verifyDecomp`. -/
theorem findValidDecomposition_sound (maxRetries : ℕ)
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (Γ : Ctx Atom) (goal : Proposition Atom) {subs : List (Proposition Atom)}
    (h : (findValidDecomposition maxRetries decompose decompFeedback verifyDecomp
      Γ goal).subclaims = some subs) :
    verifyDecomp Γ goal subs = true :=
  findValidDecompositionLoop_sound decompose decompFeedback verifyDecomp Γ goal maxRetries 0 none h

private theorem findValidDecompositionLoop_queries_le
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (Γ : Ctx Atom) (goal : Proposition Atom) :
    ∀ (rem attempt : ℕ) (fb : Option Feedback),
      (findValidDecompositionLoop decompose decompFeedback verifyDecomp
        Γ goal rem attempt fb).queries ≤ rem
  | 0, _, _ => by simp [findValidDecompositionLoop]
  | rem + 1, attempt, fb => by
    simp only [findValidDecompositionLoop]
    split
    · dsimp only
      omega
    · dsimp only
      have ih := findValidDecompositionLoop_queries_le decompose decompFeedback verifyDecomp Γ goal
        rem (attempt + 1) (decompFeedback Γ goal (decompose Γ goal fb attempt))
      omega

/-- The decomposition retry loop issues at most `maxRetries` LLM queries. -/
theorem findValidDecomposition_queries_le (maxRetries : ℕ)
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (Γ : Ctx Atom) (goal : Proposition Atom) :
    (findValidDecomposition maxRetries decompose decompFeedback verifyDecomp Γ goal).queries ≤
      maxRetries :=
  findValidDecompositionLoop_queries_le decompose decompFeedback verifyDecomp Γ goal
    maxRetries 0 none

private theorem findValidDecompositionLoop_queries_eq_of_none
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (Γ : Ctx Atom) (goal : Proposition Atom) :
    ∀ (rem attempt : ℕ) (fb : Option Feedback),
      (findValidDecompositionLoop decompose decompFeedback verifyDecomp
        Γ goal rem attempt fb).subclaims = none →
      (findValidDecompositionLoop decompose decompFeedback verifyDecomp
        Γ goal rem attempt fb).queries = rem
  | 0, _, _, _ => by simp [findValidDecompositionLoop]
  | rem + 1, attempt, fb, hnone => by
    simp only [findValidDecompositionLoop] at hnone ⊢
    split at hnone
    · cases hnone
    · rename_i hneg
      split
      · rename_i hpos
        exact absurd hpos hneg
      · dsimp only
        have ih := findValidDecompositionLoop_queries_eq_of_none decompose decompFeedback
          verifyDecomp Γ goal rem (attempt + 1)
          (decompFeedback Γ goal (decompose Γ goal fb attempt)) hnone
        omega

/-- When decomposition fails to find a valid split, it uses exactly `maxRetries` queries. -/
theorem findValidDecomposition_queries_eq_of_none (maxRetries : ℕ)
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (Γ : Ctx Atom) (goal : Proposition Atom)
    (hnone : (findValidDecomposition maxRetries decompose decompFeedback verifyDecomp
      Γ goal).subclaims = none) :
    (findValidDecomposition maxRetries decompose decompFeedback verifyDecomp Γ goal).queries =
      maxRetries :=
  findValidDecompositionLoop_queries_eq_of_none decompose decompFeedback verifyDecomp Γ goal
    maxRetries 0 none hnone

/-- Recursively invoke `solveChild` on every sub-claim in `subClaims`, propagating failure if any
sub-claim fails while summing LLM queries (`main.tex:570-575`). -/
def proveSubclaims (solveChild : Proposition Atom → LMGPAOutcome Atom DefId) :
    List (Proposition Atom) → Option (List (ProofTree Atom DefId)) × ℕ
  | [] => (some [], 0)
  | c :: cs =>
      let r := solveChild c
      let rest := proveSubclaims solveChild cs
      match r.proof, rest.1 with
      | some t, some ts => (some (t :: ts), r.queries + rest.2)
      | _, _ => (none, r.queries + rest.2)

private theorem proveSubclaims_queries (solveChild : Proposition Atom → LMGPAOutcome Atom DefId) :
    ∀ cs : List (Proposition Atom),
      (proveSubclaims solveChild cs).2 = (cs.map (fun c ↦ (solveChild c).queries)).sum
  | [] => rfl
  | c :: cs => by
    simp only [proveSubclaims, List.map_cons, List.sum_cons]
    have ih := proveSubclaims_queries solveChild cs
    cases (solveChild c).proof <;> cases (proveSubclaims solveChild cs).1 <;> simp [ih]

private theorem proveSubclaims_some_mem (solveChild : Proposition Atom → LMGPAOutcome Atom DefId) :
    ∀ {cs : List (Proposition Atom)} {ts : List (ProofTree Atom DefId)},
      (proveSubclaims solveChild cs).1 = some ts →
      ∀ t ∈ ts, ∃ c ∈ cs, (solveChild c).proof = some t
  | [], ts, h, t, ht => by
    simp only [proveSubclaims, Option.some.injEq] at h
    rw [← h] at ht
    cases ht
  | c :: cs, ts, h, t, ht => by
    simp only [proveSubclaims] at h
    cases hr : (solveChild c).proof with
    | none => simp [hr] at h
    | some t₀ =>
      cases hrest : (proveSubclaims solveChild cs).1 with
      | none => simp [hr, hrest] at h
      | some ts₀ =>
        simp only [hr, hrest, Option.some.injEq] at h
        rw [← h] at ht
        rcases List.mem_cons.mp ht with rfl | hmem
        · exact ⟨c, List.mem_cons_self, hr⟩
        · rcases proveSubclaims_some_mem solveChild hrest t hmem with ⟨c', hc', hsc'⟩
          exact ⟨c', List.mem_cons_of_mem c hc', hsc'⟩

private theorem proveSubclaims_some_map_rootClaim
    (solveChild : Proposition Atom → LMGPAOutcome Atom DefId)
    (hRoot : ∀ c t, (solveChild c).proof = some t → t.rootClaim = c) :
    ∀ {cs : List (Proposition Atom)} {ts : List (ProofTree Atom DefId)},
      (proveSubclaims solveChild cs).1 = some ts →
      ts.map ProofTree.rootClaim = cs
  | [], ts, h => by
    simp only [proveSubclaims, Option.some.injEq] at h
    rw [← h]
    rfl
  | c :: cs, ts, h => by
    simp only [proveSubclaims] at h
    cases hr : (solveChild c).proof with
    | none => simp [hr] at h
    | some t₀ =>
      cases hrest : (proveSubclaims solveChild cs).1 with
      | none => simp [hr, hrest] at h
      | some ts₀ =>
        simp only [hr, hrest, Option.some.injEq] at h
        rw [← h, List.map_cons, hRoot c t₀ hr,
          proveSubclaims_some_map_rootClaim solveChild hRoot hrest]

/-- Algorithm 2 (`ProveObligation`, `main.tex:554-578`): depth-bounded hierarchical recursive
proof generation combining symbolic auto proofs (`GenerateAutoProof` / `VerifyProof`) with
LLM-guided claim decomposition (`DecomposeIntoSubclaims` / `VerifyDecomp`). -/
def proveObligation (maxRetries : ℕ)
    (genAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId)
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool) :
    ℕ → Ctx Atom → Proposition Atom → LMGPAOutcome Atom DefId
  | 0, _, _ => ⟨none, 0⟩
  | fuel + 1, Γ, goal =>
      let autoProof := genAuto Γ goal
      if verifyAuto Γ goal autoProof then
        ⟨some (.auto goal autoProof), 0⟩
      else
        let dec := findValidDecomposition maxRetries decompose decompFeedback verifyDecomp Γ goal
        match dec.subclaims with
        | none => ⟨none, dec.queries⟩
        | some subs =>
            let recRes := proveSubclaims
              (proveObligation maxRetries genAuto verifyAuto decompose decompFeedback
                verifyDecomp fuel Γ) subs
            match recRes.1 with
            | none => ⟨none, dec.queries + recRes.2⟩
            | some children => ⟨some (.bySubclaims goal children), dec.queries + recRes.2⟩

/-- Symbolic auto-proof shortcut (Algorithm 2, `main.tex:559-562`): whenever `GenerateAutoProof`
is accepted by `VerifyProof` and `fuel ≥ 1`, LMGPA succeeds immediately with `0` LLM queries. -/
theorem proveObligation_auto_zero_queries (maxRetries fuel : ℕ)
    (genAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId)
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (Γ : Ctx Atom) (goal : Proposition Atom)
    (hAuto : verifyAuto Γ goal (genAuto Γ goal) = true) :
    proveObligation maxRetries genAuto verifyAuto decompose decompFeedback verifyDecomp
      (fuel + 1) Γ goal = ⟨some (.auto goal (genAuto Γ goal)), 0⟩ := by
  simp [proveObligation, hAuto]

/-- Step equation for `proveObligation` when auto-proof verification fails and a valid
decomposition is found whose recursive subcalls all succeed. -/
theorem proveObligation_decomp_step (maxRetries fuel : ℕ)
    (genAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId)
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (Γ : Ctx Atom) (goal : Proposition Atom)
    {subs : List (Proposition Atom)} {children : List (ProofTree Atom DefId)} {qDec qSub : ℕ}
    (hAutoFalse : verifyAuto Γ goal (genAuto Γ goal) = false)
    (hDec : findValidDecomposition maxRetries decompose decompFeedback verifyDecomp Γ goal =
      ⟨some subs, qDec⟩)
    (hRec : proveSubclaims (proveObligation maxRetries genAuto verifyAuto decompose decompFeedback
      verifyDecomp fuel Γ) subs = (some children, qSub)) :
    proveObligation maxRetries genAuto verifyAuto decompose decompFeedback verifyDecomp
      (fuel + 1) Γ goal = ⟨some (.bySubclaims goal children), qDec + qSub⟩ := by
  simp [proveObligation, hAutoFalse, hDec, hRec]

/-- Step equation for `findValidDecomposition` when the first attempt fails and the second
attempt succeeds (`2 ≤ maxRetries`). -/
theorem findValidDecomposition_second_try {maxRetries : ℕ} (hTwo : 2 ≤ maxRetries)
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (Γ : Ctx Atom) (goal : Proposition Atom)
    (hFail0 : verifyDecomp Γ goal (decompose Γ goal none 0) = false)
    (hOk1 : verifyDecomp Γ goal
      (decompose Γ goal (decompFeedback Γ goal (decompose Γ goal none 0)) 1) = true) :
    findValidDecomposition maxRetries decompose decompFeedback verifyDecomp Γ goal =
      ⟨some (decompose Γ goal (decompFeedback Γ goal (decompose Γ goal none 0)) 1), 2⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hTwo
  simp [findValidDecomposition, findValidDecompositionLoop, hFail0, hOk1]

/-- Step equation for `proveSubclaims` on an empty list. -/
@[simp]
theorem proveSubclaims_nil (solveChild : Proposition Atom → LMGPAOutcome Atom DefId) :
    proveSubclaims solveChild [] = (some [], 0) := by rfl

/-- Step equation for `proveSubclaims` on a cons list when both head and tail succeed. -/
theorem proveSubclaims_cons_some (solveChild : Proposition Atom → LMGPAOutcome Atom DefId)
    (c : Proposition Atom) (cs : List (Proposition Atom))
    {t : ProofTree Atom DefId} {ts : List (ProofTree Atom DefId)} {q1 q2 : ℕ}
    (hHead : solveChild c = ⟨some t, q1⟩)
    (hTail : proveSubclaims solveChild cs = (some ts, q2)) :
    proveSubclaims solveChild (c :: cs) = (some (t :: ts), q1 + q2) := by
  simp [proveSubclaims, hHead, hTail]

/-- Completeness of Algorithm 2 outputs (`alg:proof_generation`, `main.tex:554-578`): every proof
tree returned by `proveObligation` is a complete proof of `(Γ, goal)`. -/
theorem proveObligation_isCompleteProof (maxRetries : ℕ)
    (genAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId)
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool) :
    ∀ (fuel : ℕ) (Γ : Ctx Atom) (goal : Proposition Atom) {t : ProofTree Atom DefId},
      (proveObligation maxRetries genAuto verifyAuto decompose decompFeedback verifyDecomp
        fuel Γ goal).proof = some t →
      IsCompleteProof verifyAuto verifyDecomp ⟨Γ, goal⟩ t
  | 0, _, _, _, h => by simp [proveObligation] at h
  | fuel + 1, Γ, goal, t, h => by
    simp only [proveObligation] at h
    split at h
    · rename_i hAuto
      injection h with hEq
      rw [← hEq]
      exact IsCompleteProof.mk rfl (IsProved.auto hAuto)
    · cases hDec : (findValidDecomposition maxRetries decompose decompFeedback verifyDecomp Γ
        goal).subclaims with
      | none => simp [hDec] at h
      | some subs =>
        simp only [hDec] at h
        cases hRec : (proveSubclaims (proveObligation maxRetries genAuto verifyAuto decompose
          decompFeedback verifyDecomp fuel Γ) subs).1 with
        | none => simp [hRec] at h
        | some children =>
          simp only [hRec, Option.some.injEq] at h
          rw [← h]
          refine IsCompleteProof.mk rfl (IsProved.bySubclaims ?_ ?_)
          · intro child hmem
            rcases proveSubclaims_some_mem _ hRec child hmem with ⟨c, _, hc⟩
            exact (proveObligation_isCompleteProof maxRetries genAuto verifyAuto decompose
              decompFeedback verifyDecomp fuel Γ c hc).isProved
          · have hMap : children.map ProofTree.rootClaim = subs :=
              proveSubclaims_some_map_rootClaim _
                (fun c tc htc ↦ (proveObligation_isCompleteProof maxRetries genAuto verifyAuto
                  decompose decompFeedback verifyDecomp fuel Γ c htc).rootClaim_eq) hRec
            rw [hMap]
            exact findValidDecomposition_sound maxRetries decompose decompFeedback verifyDecomp
              Γ goal hDec

/-- End-to-end syntactic soundness of Algorithm 2 (`ProveObligation`) into
`Cslib.Logic.PL.NaturalDeduction`. -/
theorem proveObligation_derivableIn [DecidableEq Atom] {T : Set (Proposition Atom)}
    (maxRetries fuel : ℕ)
    (genAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId)
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (Γ : Ctx Atom) (goal : Proposition Atom) {t : ProofTree Atom DefId}
    (hAutoSound : ∀ c d, verifyAuto Γ c d = true → DerivableIn (ND T) (Γ ⊢ c))
    (hDecompSound : ∀ c sub, verifyDecomp Γ c sub = true →
      DerivableIn (ND T) (Γ ⊢ ((⋀sub) → c)))
    (hRun : (proveObligation maxRetries genAuto verifyAuto decompose decompFeedback verifyDecomp
      fuel Γ goal).proof = some t) :
    DerivableIn (ND T) (Γ ⊢ goal) :=
  (proveObligation_isCompleteProof maxRetries genAuto verifyAuto decompose decompFeedback
    verifyDecomp fuel Γ goal hRun).derivableIn hAutoSound hDecompSound

/-- End-to-end Boolean semantic soundness of Algorithm 2 (`ProveObligation`) under `CPL Atom`. -/
theorem proveObligation_validInCtx [DecidableEq Atom] (maxRetries fuel : ℕ)
    (genAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId)
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (Γ : Ctx Atom) (goal : Proposition Atom) {t : ProofTree Atom DefId}
    (hAutoSound : ∀ c d, verifyAuto Γ c d = true → DerivableIn (ND (CPL Atom)) (Γ ⊢ c))
    (hDecompSound : ∀ c sub, verifyDecomp Γ c sub = true →
      DerivableIn (ND (CPL Atom)) (Γ ⊢ ((⋀sub) → c)))
    (hRun : (proveObligation maxRetries genAuto verifyAuto decompose decompFeedback verifyDecomp
      fuel Γ goal).proof = some t) :
    ValidInCtx Γ goal :=
  derivableIn_cpl_sound
    (proveObligation_derivableIn maxRetries fuel genAuto verifyAuto decompose decompFeedback
      verifyDecomp Γ goal hAutoSound hDecompSound hRun)

/-- Depth bound: any proof tree produced by `proveObligation` with fuel `fuel` has tree depth
at most `fuel` (sharp even when an empty decomposition `[]` succeeds at fuel `1`). -/
theorem proveObligation_depth_le (maxRetries : ℕ)
    (genAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId)
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool) :
    ∀ (fuel : ℕ) (Γ : Ctx Atom) (goal : Proposition Atom) {t : ProofTree Atom DefId},
      (proveObligation maxRetries genAuto verifyAuto decompose decompFeedback verifyDecomp
        fuel Γ goal).proof = some t →
      t.depth ≤ fuel
  | 0, _, _, _, h => by simp [proveObligation] at h
  | fuel + 1, Γ, goal, t, h => by
    simp only [proveObligation] at h
    split at h
    · injection h with hEq
      rw [← hEq, ProofTree.depth_auto]
      exact Nat.zero_le _
    · cases hDec : (findValidDecomposition maxRetries decompose decompFeedback verifyDecomp Γ
        goal).subclaims with
      | none => simp [hDec] at h
      | some subs =>
        simp only [hDec] at h
        cases hRec : (proveSubclaims (proveObligation maxRetries genAuto verifyAuto decompose
          decompFeedback verifyDecomp fuel Γ) subs).1 with
        | none => simp [hRec] at h
        | some children =>
          simp only [hRec, Option.some.injEq] at h
          rw [← h]
          refine ProofTree.depth_bySubclaims_le ?_
          intro child hmem
          rcases proveSubclaims_some_mem _ hRec child hmem with ⟨c, _, hc⟩
          exact proveObligation_depth_le maxRetries genAuto verifyAuto decompose decompFeedback
            verifyDecomp fuel Γ c hc

/-- Helper: summing a list bounded elementwise by `M` is at most `l.length * M`. -/
private theorem list_sum_map_le {α : Type*} (f : α → ℕ) (M : ℕ) :
    ∀ (l : List α), (∀ a ∈ l, f a ≤ M) → (l.map f).sum ≤ l.length * M
  | [], _ => by simp
  | a :: as, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := h a List.mem_cons_self
    have ih := list_sum_map_le f M as (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
    nlinarith

/-- Geometric-sum query bound for Algorithm 2: if every verified decomposition produces at most
`branchBound` sub-claims and each decomposition search makes at most `maxRetries` retries, then
running `proveObligation` with depth fuel `fuel` issues at most
`maxRetries * ∑ i ∈ Finset.range fuel, branchBound ^ i` LLM queries. -/
theorem proveObligation_queries_bound (maxRetries branchBound : ℕ)
    (genAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId)
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (hBranch : ∀ Γ c subs, verifyDecomp Γ c subs = true → subs.length ≤ branchBound) :
    ∀ (fuel : ℕ) (Γ : Ctx Atom) (goal : Proposition Atom),
      (proveObligation maxRetries genAuto verifyAuto decompose decompFeedback verifyDecomp
        fuel Γ goal).queries ≤ maxRetries * ∑ i ∈ Finset.range fuel, branchBound ^ i
  | 0, _, _ => by simp [proveObligation]
  | fuel + 1, Γ, goal => by
    simp only [proveObligation]
    split
    · exact Nat.zero_le _
    · have hDecLe := findValidDecomposition_queries_le maxRetries decompose decompFeedback
        verifyDecomp Γ goal
      have hGeom :
          ∑ i ∈ Finset.range (fuel + 1), branchBound ^ i =
            1 + branchBound * ∑ i ∈ Finset.range fuel, branchBound ^ i := by
        rw [Finset.sum_range_succ', pow_zero, add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        rw [pow_succ']
      cases hDec : (findValidDecomposition maxRetries decompose decompFeedback verifyDecomp Γ
        goal).subclaims with
      | none =>
        dsimp only
        rw [hGeom, mul_add, mul_one]
        exact le_trans hDecLe (Nat.le_add_right _ _)
      | some subs =>
        dsimp only
        have hSubLen : subs.length ≤ branchBound :=
          hBranch Γ goal subs (findValidDecomposition_sound maxRetries decompose decompFeedback
            verifyDecomp Γ goal hDec)
        have hSubQ :
            (proveSubclaims (proveObligation maxRetries genAuto verifyAuto decompose decompFeedback
              verifyDecomp fuel Γ) subs).2 ≤
              subs.length * (maxRetries * ∑ i ∈ Finset.range fuel, branchBound ^ i) := by
          rw [proveSubclaims_queries]
          exact list_sum_map_le _ _ subs (fun c _ ↦
            proveObligation_queries_bound maxRetries branchBound genAuto verifyAuto decompose
              decompFeedback verifyDecomp hBranch fuel Γ c)
        have hQMul :
            subs.length * (maxRetries * ∑ i ∈ Finset.range fuel, branchBound ^ i) ≤
              branchBound * (maxRetries * ∑ i ∈ Finset.range fuel, branchBound ^ i) :=
          Nat.mul_le_mul_right _ hSubLen
        have hTotal :
            (findValidDecomposition maxRetries decompose decompFeedback verifyDecomp Γ goal).queries
              + (proveSubclaims (proveObligation maxRetries genAuto verifyAuto decompose
                decompFeedback verifyDecomp fuel Γ) subs).2 ≤
              maxRetries * ∑ i ∈ Finset.range (fuel + 1), branchBound ^ i := by
          rw [hGeom, mul_add, mul_one, ← mul_assoc, mul_comm maxRetries branchBound, mul_assoc]
          exact Nat.add_le_add hDecLe (le_trans hSubQ hQMul)
        cases (proveSubclaims (proveObligation maxRetries genAuto verifyAuto decompose
          decompFeedback verifyDecomp fuel Γ) subs).1 with
        | none => exact hTotal
        | some _ => exact hTotal

/-! ### Fuel-Free Well-Founded LMGPA under a Strictly Decreasing Rank Measure -/

/-- Well-founded (fuel-free) version of Algorithm 2 (`ProveObligation`): whenever valid
decompositions strictly decrease a rank measure `μ : Proposition Atom → ℕ`, recursion terminates
without any artificial depth limit. -/
def proveObligationWF (maxRetries : ℕ)
    (genAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId)
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (μ : Proposition Atom → ℕ)
    (hDecr : ∀ Γ g subs, verifyDecomp Γ g subs = true → ∀ c ∈ subs, μ c < μ g)
    (Γ : Ctx Atom) (goal : Proposition Atom) : Option (ProofTree Atom DefId) :=
  let autoProof := genAuto Γ goal
  if verifyAuto Γ goal autoProof then
    some (.auto goal autoProof)
  else
    let dec := findValidDecomposition maxRetries decompose decompFeedback verifyDecomp Γ goal
    match _hSub : dec.subclaims with
    | none => none
    | some subs =>
        let childrenOpt : Option (List (ProofTree Atom DefId)) :=
          subs.attach.mapM fun ⟨c, _hc⟩ ↦
            proveObligationWF maxRetries genAuto verifyAuto decompose decompFeedback
              verifyDecomp μ hDecr Γ c
        childrenOpt.map (ProofTree.bySubclaims goal)
termination_by μ goal
decreasing_by
  exact hDecr Γ goal subs
    (findValidDecomposition_sound maxRetries decompose decompFeedback verifyDecomp
      Γ goal _hSub) c _hc

private theorem list_mapM_option_some {α β : Type*} {f : α → Option β} :
    ∀ {l : List α} {bs : List β},
      l.mapM f = some bs →
      bs.length = l.length ∧
        ∀ (i : ℕ) (h1 : i < bs.length) (h2 : i < l.length), f (l[i]'h2) = some (bs[i]'h1)
  | [], bs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i h1 _ ↦ by simp at h1⟩
  | a :: as, bs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    rcases h with ⟨b, hb, ts, hts, rfl⟩
    rcases list_mapM_option_some hts with ⟨hlen, hidx⟩
    refine ⟨by simp [hlen], fun i h1 h2 ↦ ?_⟩
    cases i with
    | zero => simpa using hb
    | succ j => exact hidx j (by simpa using h1) (by simpa using h2)

/-- Every proof tree returned by fuel-free `proveObligationWF` is a complete proof of `(Γ, goal)`.
-/
theorem proveObligationWF_isCompleteProof (maxRetries : ℕ)
    (genAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId)
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (μ : Proposition Atom → ℕ)
    (hDecr : ∀ Γ g subs, verifyDecomp Γ g subs = true → ∀ c ∈ subs, μ c < μ g)
    (Γ : Ctx Atom) (goal : Proposition Atom) {t : ProofTree Atom DefId}
    (hRun : proveObligationWF maxRetries genAuto verifyAuto decompose decompFeedback
      verifyDecomp μ hDecr Γ goal = some t) :
    IsCompleteProof verifyAuto verifyDecomp ⟨Γ, goal⟩ t := by
  suffices hAll : ∀ (k : ℕ) (g : Proposition Atom) (u : ProofTree Atom DefId),
      μ g = k →
      proveObligationWF maxRetries genAuto verifyAuto decompose decompFeedback
        verifyDecomp μ hDecr Γ g = some u →
      IsCompleteProof verifyAuto verifyDecomp ⟨Γ, g⟩ u from
    hAll (μ goal) goal t rfl hRun
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro g u hμ hEqRun
    unfold proveObligationWF at hEqRun
    dsimp only at hEqRun
    split at hEqRun
    · rename_i hAuto
      injection hEqRun with hEq
      rw [← hEq]
      exact IsCompleteProof.mk rfl (IsProved.auto hAuto)
    · split at hEqRun
      · cases hEqRun
      · rename_i subs hSub
        rw [Option.map_eq_some_iff] at hEqRun
        rcases hEqRun with ⟨children, hMapM, rfl⟩
        rcases list_mapM_option_some hMapM with ⟨hLen, hIdx⟩
        have hLen' : children.length = subs.length := by simpa using hLen
        have hEach : ∀ (i : ℕ) (h1 : i < children.length) (h2 : i < subs.length),
            IsCompleteProof verifyAuto verifyDecomp ⟨Γ, subs[i]'h2⟩ (children[i]'h1) := by
          intro i h1 h2
          have hSubCall := hIdx i h1 (by simpa using h2)
          have hlt : μ (subs[i]'h2) < k := by
            rw [← hμ]
            exact hDecr Γ g subs
              (findValidDecomposition_sound maxRetries decompose decompFeedback verifyDecomp
                Γ g hSub) (subs[i]'h2) (List.getElem_mem h2)
          exact ih (μ (subs[i]'h2)) hlt (subs[i]'h2) (children[i]'h1) rfl
            (by simpa using hSubCall)
        refine IsCompleteProof.mk rfl (IsProved.bySubclaims ?_ ?_)
        · intro child hmem
          rcases List.getElem_of_mem hmem with ⟨i, hi, rfl⟩
          exact (hEach i hi (hLen' ▸ hi)).isProved
        · have hMap : children.map ProofTree.rootClaim = subs := by
            refine List.ext_getElem (by simpa using hLen') (fun i h1 h2 ↦ ?_)
            rw [List.getElem_map]
            exact (hEach i (by simpa using h1) h2).rootClaim_eq
          rw [hMap]
          exact findValidDecomposition_sound maxRetries decompose decompFeedback verifyDecomp
            Γ g hSub

/-- End-to-end syntactic soundness of fuel-free `proveObligationWF` into
`Cslib.Logic.PL.NaturalDeduction`. -/
theorem proveObligationWF_derivableIn [DecidableEq Atom] {T : Set (Proposition Atom)}
    (maxRetries : ℕ)
    (genAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId)
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (μ : Proposition Atom → ℕ)
    (hDecr : ∀ Γ g subs, verifyDecomp Γ g subs = true → ∀ c ∈ subs, μ c < μ g)
    (Γ : Ctx Atom) (goal : Proposition Atom) {t : ProofTree Atom DefId}
    (hAutoSound : ∀ c d, verifyAuto Γ c d = true → DerivableIn (ND T) (Γ ⊢ c))
    (hDecompSound : ∀ c sub, verifyDecomp Γ c sub = true →
      DerivableIn (ND T) (Γ ⊢ ((⋀sub) → c)))
    (hRun : proveObligationWF maxRetries genAuto verifyAuto decompose decompFeedback
      verifyDecomp μ hDecr Γ goal = some t) :
    DerivableIn (ND T) (Γ ⊢ goal) :=
  (proveObligationWF_isCompleteProof maxRetries genAuto verifyAuto decompose decompFeedback
    verifyDecomp μ hDecr Γ goal hRun).derivableIn hAutoSound hDecompSound

/-! ### Structural Analysis of Algorithm 2 Termination and Failure Propagation -/

/-- Self-decomposition `[goal]` is always logically valid (`Γ ⊢ (⋀[goal] → goal)`), demonstrating
why unbounded recursion in Algorithm 2 requires either a depth cap or a strictly decreasing rank
measure to guarantee termination. -/
theorem self_decomposition_derivable [DecidableEq Atom] {T : Set (Proposition Atom)}
    (Γ : Ctx Atom) (goal : Proposition Atom) :
    DerivableIn (ND T) (Γ ⊢ ((⋀[goal]) → goal)) := by
  rw [derivableIn_finiteAnd_imp_iff]
  exact ⟨Derivation.ass (Finset.mem_union_right Γ (List.mem_toFinset.mpr List.mem_cons_self))⟩

/-- If an unchecked sub-claim failure inserts an `.unproved` child into `bySubclaims` (as could
happen in lines 571–575 of Algorithm 2 if subcall failure is not propagated), the resulting tree
is not a complete proof. -/
theorem bySubclaims_not_complete_of_unproved_child
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool)
    (obl : ProofObligation Atom) (children : List (ProofTree Atom DefId))
    (badClaim : Proposition Atom) (hMem : ProofTree.unproved badClaim ∈ children) :
    ¬ IsCompleteProof verifyAuto verifyDecomp obl (.bySubclaims obl.goal children) := by
  intro hComp
  cases hComp.isProved with
  | bySubclaims hChildren _ =>
    exact not_isProved_unproved verifyAuto verifyDecomp obl.context badClaim
      (hChildren (.unproved badClaim) hMem)

end HierarchicalLMGPA

/-! ## Section 4.4: Combined Baseline Dominance Relations (`main.tex:725-749`) -/

section CombinedBaselines

variable {Atom : Type u} {DefId : Type v} {Feedback : Type w}

/-- Set of benchmark obligations proved by Symbolic Auto Proof Generation (`SAPG`, §3.4 & §4.3).
-/
def sapgProved (bench : Finset (ProofObligation Atom))
    (genAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId)
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool) :
    Finset (ProofObligation Atom) :=
  bench.filter (fun obl ↦ verifyAuto obl.context obl.goal (genAuto obl.context obl.goal))

/-- Set of benchmark obligations proved by Direct LLM Proof Generation (`DLPG`, Algorithm 1). -/
def dlpgProved (bench : Finset (ProofObligation Atom)) (maxRetries : ℕ)
    (llmGenProof : Ctx Atom → Proposition Atom → Option Feedback → ℕ → ProofTree Atom DefId)
    (verifyByTLAPM : Ctx Atom → Proposition Atom → ProofTree Atom DefId → Bool × Option Feedback) :
    Finset (ProofObligation Atom) :=
  bench.filter (fun obl ↦
    (directLLMProveObligation maxRetries llmGenProof verifyByTLAPM obl.context obl.goal).proved)

/-- Set of benchmark obligations proved by Language Model Guided Proof Automation (`LMGPA`,
Algorithm 2). -/
def lmgpaProved (bench : Finset (ProofObligation Atom)) (maxRetries fuel : ℕ)
    (genAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId)
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool) :
    Finset (ProofObligation Atom) :=
  bench.filter (fun obl ↦
    (proveObligation maxRetries genAuto verifyAuto decompose decompFeedback verifyDecomp
      fuel obl.context obl.goal).proof.isSome)

/-- Combined baseline `SAPG+DLPG` (`main.tex:727`): obligations proved by either SAPG or DLPG. -/
def sapgPlusDlpgProved [DecidableEq Atom]
    (sapg dlpg : Finset (ProofObligation Atom)) : Finset (ProofObligation Atom) :=
  sapg ∪ dlpg

/-- `Total Combined` approach (`main.tex:728`): obligations proved by SAPG, DLPG, or LMGPA. -/
def totalCombinedProved [DecidableEq Atom]
    (sapg dlpg lmgpa : Finset (ProofObligation Atom)) : Finset (ProofObligation Atom) :=
  sapg ∪ dlpg ∪ lmgpa

/-- Because Algorithm 2 attempts `GenerateAutoProof` + `VerifyProof` first (`main.tex:559-562`),
LMGPA with `fuel ≥ 1` provably subsumes SAPG on every benchmark suite. -/
theorem sapgProved_subset_lmgpaProved (bench : Finset (ProofObligation Atom))
    (maxRetries : ℕ) {fuel : ℕ} (hFuel : 1 ≤ fuel)
    (genAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId)
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool) :
    sapgProved bench genAuto verifyAuto ⊆
      lmgpaProved bench maxRetries fuel genAuto verifyAuto decompose decompFeedback verifyDecomp :=
by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hFuel
  intro obl hmem
  rw [sapgProved, Finset.mem_filter] at hmem
  rw [lmgpaProved, Finset.mem_filter]
  refine ⟨hmem.1, ?_⟩
  rw [proveObligation_auto_zero_queries maxRetries d genAuto verifyAuto decompose decompFeedback
    verifyDecomp obl.context obl.goal hmem.2]
  rfl

/-- Because `SAPG ⊆ LMGPA`, the `Total Combined` benchmark set `SAPG ∪ DLPG ∪ LMGPA` equals
`DLPG ∪ LMGPA`. -/
theorem totalCombinedProved_eq_dlpg_union_lmgpa [DecidableEq Atom]
    {sapg dlpg lmgpa : Finset (ProofObligation Atom)} (hSub : sapg ⊆ lmgpa) :
    totalCombinedProved sapg dlpg lmgpa = dlpg ∪ lmgpa := by
  ext x
  simp only [totalCombinedProved, Finset.mem_union]
  constructor
  · rintro ((hs | hd) | hl)
    · exact Or.inr (hSub hs)
    · exact Or.inl hd
    · exact Or.inr hl
  · rintro (hd | hl)
    · exact Or.inl (Or.inr hd)
    · exact Or.inr hl

/-- LMGPA proves at least as many benchmark theorems as SAPG (`main.tex:684, 701, 710-715`). -/
theorem card_sapgProved_le_card_lmgpaProved (bench : Finset (ProofObligation Atom))
    (maxRetries : ℕ) {fuel : ℕ} (hFuel : 1 ≤ fuel)
    (genAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId)
    (verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool)
    (decompose : Ctx Atom → Proposition Atom → Option Feedback → ℕ → List (Proposition Atom))
    (decompFeedback : Ctx Atom → Proposition Atom → List (Proposition Atom) → Option Feedback)
    (verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool) :
    (sapgProved bench genAuto verifyAuto).card ≤
      (lmgpaProved bench maxRetries fuel genAuto verifyAuto decompose decompFeedback
        verifyDecomp).card :=
  Finset.card_le_card (sapgProved_subset_lmgpaProved bench maxRetries hFuel genAuto verifyAuto
    decompose decompFeedback verifyDecomp)

/-- `Total Combined` proves at least as many benchmark theorems as `SAPG+DLPG`
(`main.tex:727-749`). -/
theorem card_sapgPlusDlpg_le_card_totalCombined [DecidableEq Atom]
    (sapg dlpg lmgpa : Finset (ProofObligation Atom)) :
    (sapgPlusDlpgProved sapg dlpg).card ≤ (totalCombinedProved sapg dlpg lmgpa).card :=
  Finset.card_le_card Finset.subset_union_left

end CombinedBaselines

end Papers.arxiv_2512_09758

end
