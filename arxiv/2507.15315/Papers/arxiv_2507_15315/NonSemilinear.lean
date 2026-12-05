module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto, "On
   Repetitive Finite Automata with Translucent Words", arXiv:2507.15315,
   https://arxiv.org/abs/2507.15315, DOI: https://doi.org/10.4204/EPTCS.422.5. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15315.Defs
public import Papers.arxiv_2507_15315.Semilinear

import Mathlib.Tactic.Linarith

/-!
# Non-Semilinear Language Accepted by an `RDFAwtw`

Formalizes the non-semilinearity results in Section 2 of František Mráz and Friedrich Otto,
*On Repetitive Finite Automata with Translucent Words* (`arXiv:2507.15315`):

* `Papers.arxiv_2507_15315.automatonEx`: the 9-state `RDFAwtw` `A_ex` (`main.tex:521-537`)
  accepting `L_ex = { (ab)^{2^n} | n ≥ 1 }`.
* `Papers.arxiv_2507_15315.claim1_abab_mem`: Claim 1 (`main.tex:543`), `abab ∈ L(A_ex)`.
* `Papers.arxiv_2507_15315.claim2_halving`: Claim 2 (`main.tex:560`),
  `q_1 (abab)^n ⊢* q_3 (bab)^n ⊢* q_1 (ab)^n` for all `n ≥ 2`.
* `Papers.arxiv_2507_15315.claim3_odd_notMem`: Claim 3 (`main.tex:606`),
  `(ab)^{2n+1} ∉ L(A_ex)` for all `n ≥ 1`.
* `Papers.arxiv_2507_15315.thmNonSemiLin`: Theorem `ThmNonSemiLin` (`main.tex:515-518`),
  existence of an `RDFAwtw` over `{a, b}` whose language is not semi-linear.
* `Papers.arxiv_2507_15315.corNonSemiLin`: Corollary `CorNonSemiLin` (`main.tex:633-636`),
  `L(RDFAwtw)` contains non-semi-linear languages.
* `Papers.arxiv_2507_15315.corInclRDFA`: Corollary `CorInclRDFA` (`main.tex:640-644`),
  strict inclusions `L(DFAwtw) ⊂ L(RDFAwtw)` and `L(NFAwtw) ⊂ L(RNFAwtw)`.
-/

public section

namespace Papers.arxiv_2507_15315

open scoped Computability

/-! ### The 9-state `RDFAwtw` `A_ex` (`main.tex:521-537`) -/

/-- States of the 9-state `RDFAwtw` `A_ex` accepting `L_ex = { (ab)^{2^n} | n ≥ 1 }`. -/
inductive ExState : Type where
  /-- Initial state: checks `w ∈ {ab}*` and jumps to `q1`. -/
  | q0 : ExState
  /-- Reads leading `a` (`τ = ∅`) and moves to `q2`. -/
  | q1 : ExState
  /-- Skips `{bab}*` and deletes `a` (self-loop), or on `◁` jumps to `q3`. -/
  | q2 : ExState
  /-- Reads leading `b` (`τ = ∅`) and moves to `q4`. -/
  | q3 : ExState
  /-- Skips `{ab}*` and deletes `b` to `q5`, or on `◁` jumps to `q6`. -/
  | q4 : ExState
  /-- Skips `{ab}*` and deletes `b` (self-loop), or on `◁` jumps back to `q1`. -/
  | q5 : ExState
  /-- Reads `a` (`τ = ∅`) to `q7`. -/
  | q6 : ExState
  /-- Reads `b` (`τ = ∅`) to `qf`. -/
  | q7 : ExState
  /-- Accepting state (`τ = ∅`, accepts `[]`). -/
  | qf : ExState
deriving DecidableEq

/-- `Fintype` instance for `ExState`. -/
instance instFintypeExState : Fintype ExState where
  elems := {.q0, .q1, .q2, .q3, .q4, .q5, .q6, .q7, .qf}
  complete x := by cases x <;> simp

/-- The 9-state `RDFAwtw` `A_ex` from Theorem `ThmNonSemiLin` (`main.tex:521-537`). -/
def automatonEx : RNFAwtw ExState BinChar where
  init := {.q0}
  tau
    | .q0 => {[.a, .b]}
    | .q2 => {[.b, .a, .b]}
    | .q4 => {[.a, .b]}
    | .q5 => {[.a, .b]}
    | _ => 0
  delta
    | .q1, .a => {.q2}
    | .q2, .a => {.q2}
    | .q3, .b => {.q4}
    | .q4, .b => {.q5}
    | .q5, .b => {.q5}
    | .q6, .a => {.q7}
    | .q7, .b => {.qf}
    | _, _ => ∅
  sentinel
    | .q0 => .goto {.q1}
    | .q2 => .goto {.q3}
    | .q4 => .goto {.q6}
    | .q5 => .goto {.q1}
    | .qf => .accept
    | _ => .reject
  tau_finite
    | .q0 => Set.finite_singleton _
    | .q2 => Set.finite_singleton _
    | .q4 => Set.finite_singleton _
    | .q5 => Set.finite_singleton _
    | .q1 | .q3 | .q6 | .q7 | .qf => Set.finite_empty
  tau_prefixCode
    | .q0 => IsPrefixCode.singleton (List.cons_ne_nil _ _)
    | .q2 => IsPrefixCode.singleton (List.cons_ne_nil _ _)
    | .q4 => IsPrefixCode.singleton (List.cons_ne_nil _ _)
    | .q5 => IsPrefixCode.singleton (List.cons_ne_nil _ _)
    | .q1 | .q3 | .q6 | .q7 | .qf => IsPrefixCode.empty
  tau_disjoint_readable q u hu c hne := by
    cases q with
    | q0 => simp at hne
    | q2 => have : u = [.b, .a, .b] := hu; subst this; cases c <;> simp at hne ⊢
    | q4 => have : u = [.a, .b] := hu; subst this; cases c <;> simp at hne ⊢
    | q5 => have : u = [.a, .b] := hu; subst this; cases c <;> simp at hne ⊢
    | q1 | q3 | q6 | q7 | qf => exact hu.elim

/-- `automatonEx` is deterministic (`RDFAwtw`). -/
theorem automatonEx_isDeterministic : automatonEx.IsDeterministic := by
  rw [RNFAwtw.isDeterministic_iff]
  refine ⟨⟨.q0, rfl, fun _ h ↦ h⟩, ?_, ?_⟩
  · intro q c
    cases q <;> cases c <;> simp [automatonEx, Set.subsingleton_singleton]
  · intro q S hS
    cases q with
    | q0 | q2 | q4 | q5 => cases hS; exact Set.subsingleton_singleton
    | q1 | q3 | q6 | q7 | qf => cases hS

/-! ### Helper lemmas for computations of `A_ex` -/

private theorem mem_kstar_ab_bin_iff {w : List BinChar} :
    w ∈ ({[.a, .b]} : Language BinChar)∗ ↔ ∃ n, w = wordPow [.a, .b] n := by
  constructor
  · intro hw
    rw [Language.mem_kstar] at hw
    rcases hw with ⟨S, rfl, hS⟩
    refine ⟨S.length, ?_⟩
    induction S with
    | nil => rw [List.flatten_nil, List.length_nil, wordPow_zero]
    | cons x S' ih =>
      have hx : x = [.a, .b] := hS x List.mem_cons_self
      subst hx
      rw [List.flatten_cons, List.length_cons, wordPow_succ,
        ih fun y hy ↦ hS y (List.mem_cons_of_mem _ hy)]
  · rintro ⟨n, rfl⟩
    exact wordPow_mem_kstar rfl n

private theorem wordPow_ab_two_mul (n : ℕ) :
    wordPow [BinChar.a, BinChar.b] (2 * n) =
      wordPow [BinChar.a, BinChar.b, BinChar.a, BinChar.b] n := by
  induction n with
  | zero => rw [Nat.mul_zero, wordPow_zero, wordPow_zero]
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n) + 2 by omega, wordPow_add, ih,
      wordPow_succ_right (w := [BinChar.a, BinChar.b, BinChar.a, BinChar.b])]
    congr 1
    rw [wordPow_succ, wordPow_succ, wordPow_zero]
    rfl

private theorem automatonEx_q2_loop :
    ∀ (m k : ℕ) (r : List BinChar),
      automatonEx.Steps
        (.state .q2 (wordPow [.b, .a, .b] k ++ wordPow [.a, .b, .a, .b] m ++ r))
        (.state .q2 (wordPow [.b, .a, .b] (k + m) ++ r)) := by
  intro m
  induction m with
  | zero =>
    intro k r
    rw [wordPow_zero, List.append_nil, Nat.add_zero]
    exact automatonEx.steps_refl _
  | succ m ih =>
    intro k r
    have h1 : wordPow [BinChar.b, BinChar.a, BinChar.b] k ++
          wordPow [BinChar.a, BinChar.b, BinChar.a, BinChar.b] (m + 1) ++ r =
        wordPow [BinChar.b, BinChar.a, BinChar.b] k ++
          BinChar.a :: ([BinChar.b, BinChar.a, BinChar.b] ++
            wordPow [BinChar.a, BinChar.b, BinChar.a, BinChar.b] m ++ r) := by
      rw [wordPow_succ]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have h2 : wordPow [BinChar.b, BinChar.a, BinChar.b] k ++
          ([BinChar.b, BinChar.a, BinChar.b] ++
            wordPow [BinChar.a, BinChar.b, BinChar.a, BinChar.b] m ++ r) =
        wordPow [BinChar.b, BinChar.a, BinChar.b] (k + 1) ++
          wordPow [BinChar.a, BinChar.b, BinChar.a, BinChar.b] m ++ r := by
      rw [wordPow_succ_right]
      simp only [List.append_assoc]
    have hstep : automatonEx.Step
        (.state .q2 (wordPow [.b, .a, .b] k ++ wordPow [.a, .b, .a, .b] (m + 1) ++ r))
        (.state .q2 (wordPow [.b, .a, .b] (k + 1) ++ wordPow [.a, .b, .a, .b] m ++ r)) := by
      rw [← h2]
      exact RNFAwtw.Step.read h1 (wordPow_mem_kstar (L := automatonEx.tau .q2) rfl k) rfl
    have hrest := ih (k + 1) r
    rw [show k + 1 + m = k + (m + 1) by omega] at hrest
    exact automatonEx.steps_head hstep hrest

private theorem automatonEx_q5_loop :
    ∀ (m k : ℕ),
      automatonEx.Steps
        (.state .q5 (wordPow [.a, .b] k ++ wordPow [.b, .a, .b] m))
        (.state .q5 (wordPow [.a, .b] (k + m))) := by
  intro m
  induction m with
  | zero =>
    intro k
    rw [wordPow_zero, List.append_nil, Nat.add_zero]
    exact automatonEx.steps_refl _
  | succ m ih =>
    intro k
    have h1 : wordPow [BinChar.a, BinChar.b] k ++
          wordPow [BinChar.b, BinChar.a, BinChar.b] (m + 1) =
        wordPow [BinChar.a, BinChar.b] k ++
          BinChar.b :: ([BinChar.a, BinChar.b] ++
            wordPow [BinChar.b, BinChar.a, BinChar.b] m) := by
      rw [wordPow_succ]
      simp only [List.cons_append, List.nil_append]
    have h2 : wordPow [BinChar.a, BinChar.b] k ++
          ([BinChar.a, BinChar.b] ++ wordPow [BinChar.b, BinChar.a, BinChar.b] m) =
        wordPow [BinChar.a, BinChar.b] (k + 1) ++ wordPow [BinChar.b, BinChar.a, BinChar.b] m := by
      rw [wordPow_succ_right, List.append_assoc]
    have hstep : automatonEx.Step
        (.state .q5 (wordPow [.a, .b] k ++ wordPow [.b, .a, .b] (m + 1)))
        (.state .q5 (wordPow [.a, .b] (k + 1) ++ wordPow [.b, .a, .b] m)) := by
      rw [← h2]
      exact RNFAwtw.Step.read h1 (wordPow_mem_kstar (L := automatonEx.tau .q5) rfl k) rfl
    have hrest := ih (k + 1)
    rw [show k + 1 + m = k + (m + 1) by omega] at hrest
    exact automatonEx.steps_head hstep hrest

/-! ### Claims 1, 2, 3 and `L(A_ex) = L_ex` -/

private theorem automatonEx_q1_abab_accept :
    automatonEx.Steps (.state .q1 (wordPow [.a, .b] 2)) .accept := by
  have h2 : wordPow [BinChar.a, BinChar.b] 2 = [.a, .b, .a, .b] := by
    rw [wordPow_succ, wordPow_succ, wordPow_zero]; rfl
  rw [h2]
  refine automatonEx.steps_head
    (RNFAwtw.Step.read (u := []) (a := .a) (v := [.b, .a, .b]) rfl
      (Language.nil_mem_kstar _) rfl) ?_
  rw [List.nil_append]
  refine automatonEx.steps_head
    (RNFAwtw.Step.gotoSentinel (S := {.q3}) (mem_kstar_of_mem rfl) rfl rfl) ?_
  refine automatonEx.steps_head
    (RNFAwtw.Step.read (u := []) (a := .b) (v := [.a, .b]) rfl (Language.nil_mem_kstar _) rfl) ?_
  rw [List.nil_append]
  refine automatonEx.steps_head
    (RNFAwtw.Step.gotoSentinel (S := {.q6}) (mem_kstar_of_mem rfl) rfl rfl) ?_
  refine automatonEx.steps_head
    (RNFAwtw.Step.read (u := []) (a := .a) (v := [.b]) rfl (Language.nil_mem_kstar _) rfl) ?_
  rw [List.nil_append]
  refine automatonEx.steps_head
    (RNFAwtw.Step.read (u := []) (a := .b) (v := []) rfl (Language.nil_mem_kstar _) rfl) ?_
  rw [List.nil_append]
  exact automatonEx.steps_single (RNFAwtw.Step.acceptSentinel (Language.nil_mem_kstar _) rfl)

/-- **Claim 1** (`main.tex:543`): `abab = (ab)^{2^1} ∈ L(A_ex)`. -/
theorem claim1_abab_mem : wordPow [.a, .b] 2 ∈ automatonEx.language := by
  rw [RNFAwtw.mem_language_iff]
  refine ⟨.q0, rfl, ?_⟩
  refine automatonEx.steps_head
    (RNFAwtw.Step.gotoSentinel (S := {.q1})
      (wordPow_mem_kstar (L := automatonEx.tau .q0) rfl 2) rfl rfl) ?_
  exact automatonEx_q1_abab_accept

/-- **Claim 2** (`main.tex:560`): for all `n ≥ 2`,
`q_1 (abab)^n ⊢_{A_ex}^* q_3 (bab)^n ⊢_{A_ex}^* q_1 (ab)^n`. -/
theorem claim2_halving {n : ℕ} (hn : 2 ≤ n) :
    automatonEx.Steps (.state .q1 (wordPow [.a, .b, .a, .b] n))
      (.state .q3 (wordPow [.b, .a, .b] n)) ∧
    automatonEx.Steps (.state .q3 (wordPow [.b, .a, .b] n))
      (.state .q1 (wordPow [.a, .b] n)) := by
  constructor
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hq1 : automatonEx.Step
        (.state .q1 (wordPow [.a, .b, .a, .b] (m + 1)))
        (.state .q2 (wordPow [.b, .a, .b] 1 ++ wordPow [.a, .b, .a, .b] m ++ [])) := by
      have hw : wordPow [BinChar.a, BinChar.b, BinChar.a, BinChar.b] (m + 1) =
          [] ++ BinChar.a :: (wordPow [BinChar.b, BinChar.a, BinChar.b] 1 ++
            wordPow [BinChar.a, BinChar.b, BinChar.a, BinChar.b] m ++ []) := by
        rw [wordPow_succ, wordPow_succ, wordPow_zero]
        simp only [List.append_nil, List.nil_append, List.cons_append]
      have hres : [] ++ (wordPow [BinChar.b, BinChar.a, BinChar.b] 1 ++
            wordPow [BinChar.a, BinChar.b, BinChar.a, BinChar.b] m ++ []) =
          wordPow [BinChar.b, BinChar.a, BinChar.b] 1 ++
            wordPow [BinChar.a, BinChar.b, BinChar.a, BinChar.b] m ++ [] := rfl
      rw [← hres]
      exact RNFAwtw.Step.read hw (Language.nil_mem_kstar _) rfl
    have hloop := automatonEx_q2_loop m 1 []
    rw [List.append_nil, List.append_nil, show 1 + m = m + 1 by omega] at hloop
    have hq3 : automatonEx.Step
        (.state .q2 (wordPow [.b, .a, .b] (m + 1)))
        (.state .q3 (wordPow [.b, .a, .b] (m + 1))) :=
      RNFAwtw.Step.gotoSentinel (S := {.q3})
        (wordPow_mem_kstar (L := automatonEx.tau .q2) rfl (m + 1)) rfl rfl
    have hq1' : automatonEx.Step
        (.state .q1 (wordPow [.a, .b, .a, .b] (m + 1)))
        (.state .q2 (wordPow [.b, .a, .b] 1 ++ wordPow [.a, .b, .a, .b] m)) := by
      rwa [List.append_nil] at hq1
    exact automatonEx.steps_head hq1' (automatonEx.steps_trans hloop (automatonEx.steps_single hq3))
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hq3 : automatonEx.Step
        (.state .q3 (wordPow [.b, .a, .b] (m + 2)))
        (.state .q4 (wordPow [.a, .b] 1 ++ wordPow [.b, .a, .b] (m + 1))) := by
      have hw : wordPow [BinChar.b, BinChar.a, BinChar.b] (m + 2) =
          [] ++ BinChar.b :: (wordPow [BinChar.a, BinChar.b] 1 ++
            wordPow [BinChar.b, BinChar.a, BinChar.b] (m + 1)) := by
        rw [wordPow_succ (w := [BinChar.b, BinChar.a, BinChar.b]) (m + 1),
          wordPow_succ (w := [BinChar.a, BinChar.b]) 0, wordPow_zero]
        simp only [List.append_nil, List.nil_append, List.cons_append]
      exact RNFAwtw.Step.read (u := []) (a := .b) hw (Language.nil_mem_kstar _) rfl
    have hq4 : automatonEx.Step
        (.state .q4 (wordPow [.a, .b] 1 ++ wordPow [.b, .a, .b] (m + 1)))
        (.state .q5 (wordPow [.a, .b] 2 ++ wordPow [.b, .a, .b] m)) := by
      have hw : wordPow [BinChar.a, BinChar.b] 1 ++
            wordPow [BinChar.b, BinChar.a, BinChar.b] (m + 1) =
          wordPow [BinChar.a, BinChar.b] 1 ++
            BinChar.b :: ([BinChar.a, BinChar.b] ++
              wordPow [BinChar.b, BinChar.a, BinChar.b] m) := by
        rw [wordPow_succ (w := [BinChar.b, BinChar.a, BinChar.b]) m]
        simp only [List.cons_append, List.nil_append]
      have hres : wordPow [BinChar.a, BinChar.b] 1 ++
            ([BinChar.a, BinChar.b] ++ wordPow [BinChar.b, BinChar.a, BinChar.b] m) =
          wordPow [BinChar.a, BinChar.b] 2 ++ wordPow [BinChar.b, BinChar.a, BinChar.b] m := by
        rw [wordPow_succ (w := [BinChar.a, BinChar.b]) 1,
          wordPow_succ (w := [BinChar.a, BinChar.b]) 0, wordPow_zero]
        simp only [List.append_nil, List.append_assoc]
      rw [← hres]
      exact RNFAwtw.Step.read hw (wordPow_mem_kstar (L := automatonEx.tau .q4) rfl 1) rfl
    have hloop := automatonEx_q5_loop m 2
    rw [show 2 + m = m + 2 by omega] at hloop
    have hq1 : automatonEx.Step
        (.state .q5 (wordPow [.a, .b] (m + 2)))
        (.state .q1 (wordPow [.a, .b] (m + 2))) :=
      RNFAwtw.Step.gotoSentinel (S := {.q1})
        (wordPow_mem_kstar (L := automatonEx.tau .q5) rfl (m + 2)) rfl rfl
    exact automatonEx.steps_head hq3 (automatonEx.steps_head hq4
      (automatonEx.steps_trans hloop (automatonEx.steps_single hq1)))

private theorem automatonEx_q1_odd_reject (n : ℕ) :
    automatonEx.Steps (.state .q1 (wordPow [.a, .b] (2 * n + 1))) .reject := by
  have hsplit : wordPow [BinChar.a, BinChar.b] (2 * n + 1) =
      wordPow [BinChar.a, BinChar.b, BinChar.a, BinChar.b] n ++ [.a, .b] := by
    rw [wordPow_succ_right, wordPow_ab_two_mul]
  rw [hsplit]
  cases n with
  | zero =>
    rw [wordPow_zero, List.nil_append]
    refine automatonEx.steps_head
      (RNFAwtw.Step.read (u := []) (a := .a) (v := [.b]) rfl (Language.nil_mem_kstar _) rfl) ?_
    rw [List.nil_append]
    refine automatonEx.steps_single
      (RNFAwtw.Step.rejectRead (u := []) (a := .b) (v := []) rfl (Language.nil_mem_kstar _) rfl ?_)
    rintro x rfl hp
    have := hp.length_le; simp at this
  | succ m =>
    have hq1 : automatonEx.Step
        (.state .q1 (wordPow [.a, .b, .a, .b] (m + 1) ++ [.a, .b]))
        (.state .q2 (wordPow [.b, .a, .b] 1 ++ wordPow [.a, .b, .a, .b] m ++ [.a, .b])) := by
      have hw : wordPow [BinChar.a, BinChar.b, BinChar.a, BinChar.b] (m + 1) ++ [.a, .b] =
          [] ++ BinChar.a :: (wordPow [BinChar.b, BinChar.a, BinChar.b] 1 ++
            wordPow [BinChar.a, BinChar.b, BinChar.a, BinChar.b] m ++ [.a, .b]) := by
        rw [wordPow_succ, wordPow_succ, wordPow_zero]
        simp only [List.append_nil, List.nil_append, List.cons_append]
      exact RNFAwtw.Step.read (u := []) (a := .a) hw (Language.nil_mem_kstar _) rfl
    have hloop := automatonEx_q2_loop m 1 [.a, .b]
    rw [show 1 + m = m + 1 by omega] at hloop
    have hreach := automatonEx.steps_head hq1 hloop
    have hq2_a : automatonEx.Step
        (.state .q2 (wordPow [.b, .a, .b] (m + 1) ++ [.a, .b]))
        (.state .q2 (wordPow [.b, .a, .b] (m + 1) ++ [.b])) :=
      RNFAwtw.Step.read (u := wordPow [BinChar.b, BinChar.a, BinChar.b] (m + 1)) (a := BinChar.a)
        (v := [BinChar.b]) rfl
        (wordPow_mem_kstar (L := automatonEx.tau .q2) rfl (m + 1)) rfl
    have hq2_rej : automatonEx.Step
        (.state .q2 (wordPow [.b, .a, .b] (m + 1) ++ [.b])) .reject := by
      refine RNFAwtw.Step.rejectRead (u := wordPow [BinChar.b, BinChar.a, BinChar.b] (m + 1))
        (a := BinChar.b) (v := []) rfl
        (wordPow_mem_kstar (L := automatonEx.tau .q2) rfl (m + 1)) rfl ?_
      rintro x rfl hp
      have := hp.length_le; simp at this
    exact automatonEx.steps_trans hreach
      (automatonEx.steps_head hq2_a (automatonEx.steps_single hq2_rej))

/-- **Claim 3** (`main.tex:607`): for every `n : ℕ` (in particular all `n ≥ 1`),
`(ab)^{2n+1} ∉ L(A_ex)`. -/
theorem claim3_odd_notMem (n : ℕ) :
    wordPow [.a, .b] (2 * n + 1) ∉ automatonEx.language := by
  intro hmem
  rcases (RNFAwtw.mem_language_iff automatonEx).mp hmem with ⟨q₀, hq₀, hst⟩
  have : q₀ = .q0 := hq₀; subst this
  have hstep0 : automatonEx.Step
      (.state .q0 (wordPow [.a, .b] (2 * n + 1)))
      (.state .q1 (wordPow [.a, .b] (2 * n + 1))) :=
    RNFAwtw.Step.gotoSentinel (S := {.q1})
      (wordPow_mem_kstar (L := automatonEx.tau .q0) rfl (2 * n + 1)) rfl rfl
  exact automatonEx_isDeterministic.not_steps_accept_of_steps_reject
    (automatonEx.steps_head hstep0 (automatonEx_q1_odd_reject n)) hst

/-- Exact language characterization of `A_ex`: `L(A_ex) = L_ex = { (ab)^{2^n} | n ≥ 1 }`
(`main.tex:539`). -/
theorem automatonEx_language : automatonEx.language = langEx := by
  ext w
  rw [RNFAwtw.mem_language_iff, mem_langEx_iff]
  constructor
  · rintro ⟨q₀, hq₀, hst⟩
    have : q₀ = .q0 := hq₀; subst this
    rw [RNFAwtw.steps_iff_exists_stepsN] at hst
    rcases hst with ⟨t, ht⟩
    cases t with
    | zero => rw [RNFAwtw.stepsN_zero_iff] at ht; cases ht
    | succ t' =>
      rw [RNFAwtw.stepsN_succ_iff] at ht
      rcases ht with ⟨cfg, hstep, ht'⟩
      cases hstep with
      | read _ _ hq' => cases ‹BinChar› <;> simp [automatonEx] at hq'
      | rejectRead _ _ _ _ =>
        cases (automatonEx.steps_from_reject_iff).mp
          ((automatonEx.steps_iff_exists_stepsN).mpr ⟨t', ht'⟩)
      | acceptSentinel _ hacc => simp [automatonEx] at hacc
      | rejectSentinel _ hrej => simp [automatonEx] at hrej
      | gotoSentinel hw_ks hgoto hq' =>
        simp only [automatonEx, SentinelAction.goto.injEq] at hgoto
        subst hgoto
        have : _ = ExState.q1 := hq'; subst this
        obtain ⟨m, rfl⟩ := mem_kstar_ab_bin_iff.mp hw_ks
        have hq1 : automatonEx.Steps (.state .q1 (wordPow [.a, .b] m)) .accept :=
          (automatonEx.steps_iff_exists_stepsN).mpr ⟨t', ht'⟩
        suffices ∀ m, automatonEx.Steps (.state .q1 (wordPow [.a, .b] m)) .accept →
            ∃ k, 1 ≤ k ∧ m = 2 ^ k by
          obtain ⟨k, hk, rfl⟩ := this m hq1
          exact ⟨k, hk, rfl⟩
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro hacc
          match m with
          | 0 =>
            exfalso
            rw [wordPow_zero] at hacc
            exact automatonEx_isDeterministic.not_steps_accept_of_steps_reject
              (automatonEx.steps_single
                (RNFAwtw.Step.rejectSentinel (Language.nil_mem_kstar _) rfl))
              hacc
          | 1 =>
            exfalso
            exact automatonEx_isDeterministic.not_steps_accept_of_steps_reject
              (automatonEx_q1_odd_reject 0) hacc
          | 2 => exact ⟨1, le_rfl, rfl⟩
          | m' + 3 =>
            rcases Nat.even_or_odd (m' + 3) with ⟨r, hr⟩ | ⟨r, hr⟩
            · have hr2 : 2 ≤ r := by omega
              have hmeq : m' + 3 = 2 * r := by omega
              rw [hmeq, wordPow_ab_two_mul] at hacc
              have hhalf := claim2_halving hr2
              have hq1_r := automatonEx_isDeterministic.steps_of_steps_accept
                (automatonEx.steps_trans hhalf.1 hhalf.2) hacc
              obtain ⟨k, hk, hrk⟩ := ih r (by omega) hq1_r
              exact ⟨k + 1, by omega, by rw [hmeq, hrk, pow_succ']⟩
            · exfalso
              rw [hr] at hacc
              exact automatonEx_isDeterministic.not_steps_accept_of_steps_reject
                (automatonEx_q1_odd_reject r) hacc
  · rintro ⟨n, hn, rfl⟩
    refine ⟨.q0, rfl, ?_⟩
    refine automatonEx.steps_head
      (RNFAwtw.Step.gotoSentinel (S := {.q1})
        (wordPow_mem_kstar (L := automatonEx.tau .q0) rfl (2 ^ n)) rfl rfl) ?_
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    clear hn
    induction k with
    | zero => exact automatonEx_q1_abab_accept
    | succ k ih =>
      rw [pow_succ', wordPow_ab_two_mul]
      have hge : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hhalf := claim2_halving hge
      exact automatonEx.steps_trans (automatonEx.steps_trans hhalf.1 hhalf.2) ih

/-! ### Non-semilinearity of `L_ex` and Theorems `ThmNonSemiLin`, `CorNonSemiLin`, `CorInclRDFA` -/

/-- The language `L_ex = { (ab)^{2^n} | n ≥ 1 }` is not semi-linear. -/
theorem not_isSemilinearLanguage_langEx : ¬ IsSemilinearLanguage langEx := by
  intro hsem
  rw [isSemilinearLanguage_iff] at hsem
  let evalA : (BinChar → ℕ) →+ ℕ := ⟨⟨fun v ↦ v .a, rfl⟩, fun _ _ ↦ rfl⟩
  have himg : IsSemilinearSet (evalA '' parikhImage langEx) := hsem.image evalA
  have hcnt : ∀ k, (wordPow [BinChar.a, BinChar.b] k).count BinChar.a = k := by
    intro k
    induction k with
    | zero => rw [wordPow_zero]; rfl
    | succ k ih =>
      rw [wordPow_succ, List.count_append, ih]
      have : ([BinChar.a, BinChar.b]).count BinChar.a = 1 := rfl
      rw [this]; omega
  have hset : evalA '' parikhImage langEx = { m : ℕ | ∃ n, 1 ≤ n ∧ m = 2 ^ n } := by
    ext m
    simp only [Set.mem_image, mem_parikhImage_iff, mem_langEx_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, ⟨w, ⟨n, hn, rfl⟩, rfl⟩, rfl⟩
      refine ⟨n, hn, ?_⟩
      change parikh (wordPow [BinChar.a, BinChar.b] (2 ^ n)) BinChar.a = 2 ^ n
      rw [parikh_apply]
      exact hcnt (2 ^ n)
    · rintro ⟨n, hn, rfl⟩
      refine ⟨parikh (wordPow [.a, .b] (2 ^ n)),
        ⟨wordPow [.a, .b] (2 ^ n), ⟨n, hn, rfl⟩, rfl⟩, ?_⟩
      change parikh (wordPow [BinChar.a, BinChar.b] (2 ^ n)) BinChar.a = 2 ^ n
      rw [parikh_apply]
      exact hcnt (2 ^ n)
  rw [hset, Nat.isSemilinearSet_iff_ultimately_periodic] at himg
  rcases himg with ⟨k, p, hp, hper⟩
  let N := max k p + 1
  have h2N_ge_k : k ≤ 2 ^ N := by
    have : N < 2 ^ N := Nat.lt_two_pow_self
    omega
  have h2N_gt_p : p < 2 ^ N := by
    have : N < 2 ^ N := Nat.lt_two_pow_self
    omega
  have hmem : 2 ^ N + p ∈ { m : ℕ | ∃ n, 1 ≤ n ∧ m = 2 ^ n } :=
    (hper (2 ^ N) h2N_ge_k).mp ⟨N, by omega, rfl⟩
  rcases hmem with ⟨m, _, hm⟩
  have hlt1 : 2 ^ N < 2 ^ m := by omega
  have hlt2 : 2 ^ m < 2 ^ (N + 1) := by rw [pow_succ']; omega
  have hNm : N < m := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt1
  have hmN : m < N + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt2
  omega

/-- **Theorem `ThmNonSemiLin`** (`main.tex:515-518`): there exists an `RDFAwtw` `A_ex` over a
binary alphabet `{a, b}` such that the language `L(A_ex)` is not semi-linear. -/
theorem thmNonSemiLin :
    ∃ (Q : Type) (_ : Finite Q) (A : RNFAwtw Q BinChar),
      A.IsDeterministic ∧ ¬ IsSemilinearLanguage A.language :=
  ⟨ExState, inferInstance, automatonEx, automatonEx_isDeterministic, by
    rw [automatonEx_language]
    exact not_isSemilinearLanguage_langEx⟩

/-- **Corollary `CorNonSemiLin`** (`main.tex:633-636`): the language class `L(RDFAwtw)` contains
languages that are not semi-linear. -/
theorem corNonSemiLin :
    ∃ L ∈ ClassRDFAwtw BinChar, ¬ IsSemilinearLanguage L :=
  ⟨langEx, (mem_classRDFAwtw_iff).mpr
    ⟨ExState, inferInstance, automatonEx, automatonEx_isDeterministic, automatonEx_language⟩,
    not_isSemilinearLanguage_langEx⟩

/-- **Corollary `CorInclRDFA`** (`main.tex:640-644`): the inclusions
`L(DFAwtw) ⊂ L(RDFAwtw)` and `L(NFAwtw) ⊂ L(RNFAwtw)` are proper (witnessed over `{a, b}`). -/
theorem corInclRDFA :
    ClassDFAwtw BinChar ⊂ ClassRDFAwtw BinChar ∧
    ClassNFAwtw BinChar ⊂ ClassRNFAwtw BinChar := by
  have hEx_RDFA : langEx ∈ ClassRDFAwtw BinChar :=
    (mem_classRDFAwtw_iff).mpr
      ⟨ExState, inferInstance, automatonEx, automatonEx_isDeterministic, automatonEx_language⟩
  have hEx_notNFA : langEx ∉ ClassNFAwtw BinChar := fun h ↦
    not_isSemilinearLanguage_langEx (corSemiLin h)
  refine ⟨⟨classDFAwtw_subset_classRDFAwtw BinChar, fun hsub ↦ ?_⟩,
    ⟨classNFAwtw_subset_classRNFAwtw BinChar, fun hsub ↦ ?_⟩⟩
  · exact hEx_notNFA (classDFAwtw_subset_classNFAwtw BinChar (hsub hEx_RDFA))
  · exact hEx_notNFA (hsub (classRDFAwtw_subset_classRNFAwtw BinChar hEx_RDFA))

end Papers.arxiv_2507_15315
