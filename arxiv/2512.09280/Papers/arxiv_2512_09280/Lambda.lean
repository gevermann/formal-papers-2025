module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Ramos, Anjolina Oliveira, Ruy de
   Queiroz, Tiago de Veras, "A Modular Lean 4 Framework for Confluence and Strong Normalization
   of Lambda Calculi with Products and Sums", arXiv:2512.09280,
   https://arxiv.org/abs/2512.09280. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09280.Rewriting

/-!
# Untyped Lambda Calculus with De Bruijn Indices and Church-Rosser Confluence

This module formalizes Section 4.1 (`sec:lambda`) and Appendix A (`app:debruijn`) of
`arXiv:2512.09280`: untyped lambda terms in pure de Bruijn notation, complete shifting and
substitution lemmas, parallel reduction, Takahashi's complete development, and confluence of
$\beta$-reduction via the generic one-step diamond theorem from `Rewriting`.

## Main definitions

* `Term`: untyped lambda terms (`var`, `app`, `lam`) with de Bruijn indices.
* `shift`, `subst`, `subst0`: de Bruijn shifting and single-variable substitution.
* `liftSubst`, `consSubst`, `multiSubst`: parallel substitution infrastructure for STLC.
* `BetaStep`, `ParRed`, `complete`: single-step $\beta$-reduction, parallel reduction, and
  Takahashi's complete development.

## Main results

* `shift_zero`, `shift_shift`, `shift_shift_comm`, `shift_shift_succ`: shifting lemmas
  (`main.tex:283-290, 678-690`).
* `shift_subst_le`, `shift_subst_ge`, `subst_shift_cancel`: shift-substitution interaction
  (`main.tex:695-703`, splitting the cutoff cases `c ≤ k` and `k ≤ c`).
* `subst_subst_gen`, `subst_subst`: substitution composition (`main.tex:292-294, 710-719`).
* `parRed_complete`, `parRed_diamond`, `parRed_confluent`, `beta_confluent`: Takahashi's
  method and the Church-Rosser theorem (`main.tex:324-327`).
* `not_substLiteral_subst`, `not_shiftInt_shift`, `not_printed_shift_subst`,
  `not_printed_subst_subst_gen_full`: counterexamples to printed listing discrepancies in
  `main.tex:268-278, 681, 696-698, 711-715`.
-/

public section

namespace Papers.arxiv_2512_09280.Lambda

open Papers.arxiv_2512_09280.Rewriting

/-- Untyped lambda terms with de Bruijn indices (`main.tex:259`). -/
public inductive Term : Type where
  /-- Bound or free variable with de Bruijn index `n`. -/
  | var (n : Nat) : Term
  /-- Application `M N`. -/
  | app (M N : Term) : Term
  /-- Lambda abstraction `λ M`. -/
  | lam (M : Term) : Term
  deriving DecidableEq, Repr

/-- De Bruijn shifting: increments all variables with index `≥ c` by `d` (`main.tex:268-271`,
specialized to non-negative shift amounts `d : Nat`). -/
@[expose] public def shift (d c : Nat) : Term → Term
  | .var n => .var (if n < c then n else n + d)
  | .app M N => .app (shift d c M) (shift d c N)
  | .lam M => .lam (shift d (c + 1) M)

/-- De Bruijn single-variable substitution `subst k N M`, replacing index `k` with `N` and
decrementing indices `> k` (repaired from `main.tex:273-278` by omitting the redundant
`shift k 0` in the `n = k` branch since `lam` already shifts `N` under each binder). -/
@[expose] public def subst (k : Nat) (N : Term) : Term → Term
  | .var n => if n < k then .var n else if n = k then N else .var (n - 1)
  | .app M₁ M₂ => .app (subst k N M₁) (subst k N M₂)
  | .lam M => .lam (subst (k + 1) (shift 1 0 N) M)

/-- Top-level substitution `M[N] := subst 0 N M`. -/
public abbrev subst0 (M N : Term) : Term :=
  subst 0 N M

/-- Substitution leaves variables below the target index unchanged. -/
@[simp] public theorem subst_var_lt {k n : Nat} (h : n < k) (N : Term) :
    subst k N (.var n) = .var n := by
  simp only [subst, h, ↓reduceIte]

/-- Substitution replaces the variable at the target index with `N`. -/
@[simp] public theorem subst_var_eq (k : Nat) (N : Term) :
    subst k N (.var k) = N := by
  simp only [subst, Nat.lt_irrefl, ↓reduceIte]

/-- Substitution decrements variables strictly above the target index. -/
@[simp] public theorem subst_var_gt {k n : Nat} (h : k < n) (N : Term) :
    subst k N (.var n) = .var (n - 1) := by
  have h1 : ¬ n < k := by omega
  have h2 : n ≠ k := by omega
  simp only [subst, h1, h2, ↓reduceIte]

/-! ### Shifting Lemmas (`main.tex:283-290, 678-690`) -/

/-- Shifting by `0` is the identity (`shift_zero`, `main.tex:285, 678`). -/
@[simp] public theorem shift_zero (c : Nat) (M : Term) : shift 0 c M = M := by
  induction M generalizing c with
  | var n =>
    simp only [shift]
    split <;> simp
  | app M₁ M₂ ih₁ ih₂ => simp only [shift, ih₁, ih₂]
  | lam M ih => simp only [shift, ih]

/-- Composing two shifts at the same cutoff adds their amounts (`shift_shift`,
`main.tex:286, 681`). -/
public theorem shift_shift (d1 d2 c : Nat) (M : Term) :
    shift d1 c (shift d2 c M) = shift (d1 + d2) c M := by
  induction M generalizing c with
  | var n =>
    simp only [shift]
    by_cases h : n < c
    · simp only [h, ↓reduceIte]
    · have h2 : ¬ n + d2 < c := by omega
      simp only [h, ↓reduceIte, h2]
      congr 1
      omega
  | app M₁ M₂ ih₁ ih₂ => simp only [shift, ih₁, ih₂]
  | lam M ih => simp only [shift, ih]

/-- Commutation of shifts at ordered cutoffs `c1 ≤ c2` (`shift_shift_comm`,
`main.tex:287-288, 684-685`). -/
public theorem shift_shift_comm {d1 d2 c1 c2 : Nat} (hc : c1 ≤ c2) (M : Term) :
    shift d1 c1 (shift d2 c2 M) = shift d2 (c2 + d1) (shift d1 c1 M) := by
  induction M generalizing c1 c2 with
  | var n =>
    simp only [shift]
    by_cases h1 : n < c1
    · have h2 : n < c2 := by omega
      have h3 : n < c2 + d1 := by omega
      simp only [h1, h2, h3, ↓reduceIte]
    · by_cases h2 : n < c2
      · have h3 : n + d1 < c2 + d1 := by omega
        simp only [h1, h2, h3, ↓reduceIte]
      · have h3 : ¬ n + d2 < c1 := by omega
        have h4 : ¬ n + d1 < c2 + d1 := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte]
        congr 1
        omega
  | app M₁ M₂ ih₁ ih₂ => simp only [shift, ih₁ hc, ih₂ hc]
  | lam M ih =>
    simp only [shift]
    have hc' : c1 + 1 ≤ c2 + 1 := by omega
    have hstep := ih hc'
    have heq : c2 + 1 + d1 = c2 + d1 + 1 := by omega
    rw [heq] at hstep
    exact congrArg Term.lam hstep

/-- Shifting by `1` at `c` then by `1` at `c + 1` equals shifting by `2` at `c`
(`shift_shift_succ`, `main.tex:688-689`). -/
public theorem shift_shift_succ (c : Nat) (M : Term) :
    shift 1 (c + 1) (shift 1 c M) = shift 2 c M := by
  have h := (shift_shift_comm (d1 := 1) (d2 := 1) (c1 := c) (c2 := c) (Nat.le_refl c) M).symm
  rw [h, shift_shift]

/-! ### Shift-Substitution Interaction (`main.tex:695-703`) -/

/-- Shift-substitution interaction when the shift cutoff is below or equal to the substitution
index (`c ≤ k`). -/
public theorem shift_subst_le {d c k : Nat} (hck : c ≤ k) (N M : Term) :
    shift d c (subst k N M) = subst (k + d) (shift d c N) (shift d c M) := by
  induction M generalizing c k N with
  | var n =>
    simp only [subst, shift]
    by_cases hnk : n < k
    · by_cases hnc : n < c
      · have h1 : n < k + d := by omega
        simp only [hnk, hnc, h1, ↓reduceIte, shift]
      · have h1 : n + d < k + d := by omega
        simp only [hnk, hnc, h1, ↓reduceIte, shift]
    · by_cases hneq : n = k
      · subst hneq
        have hnc : ¬ n < c := by omega
        have hlt : ¬ n + d < n + d := Nat.lt_irrefl _
        simp only [hnk, ↓reduceIte, hnc, hlt]
      · have hnc : ¬ n < c := by omega
        have hnc1 : ¬ n - 1 < c := by omega
        have hgt : ¬ n + d < k + d := by omega
        have hne : n + d ≠ k + d := by omega
        simp only [hnk, hneq, hnc, hnc1, hgt, hne, ↓reduceIte, shift]
        congr 1
        omega
  | app M₁ M₂ ih₁ ih₂ => simp only [subst, shift, ih₁ hck, ih₂ hck]
  | lam M ih =>
    simp only [subst, shift]
    have hck' : c + 1 ≤ k + 1 := by omega
    have hcomm : shift d (c + 1) (shift 1 0 N) = shift 1 0 (shift d c N) := by
      have := (shift_shift_comm (d1 := 1) (d2 := d) (c1 := 0) (c2 := c) (Nat.zero_le c) N).symm
      simpa only [Nat.add_comm] using this
    have heq : k + 1 + d = k + d + 1 := by omega
    rw [ih hck', hcomm, heq]

/-- Shift-substitution interaction when the substitution index is below or equal to the shift
cutoff (`k ≤ c`). -/
public theorem shift_subst_ge {d c k : Nat} (hkc : k ≤ c) (N M : Term) :
    shift d c (subst k N M) = subst k (shift d c N) (shift d (c + 1) M) := by
  induction M generalizing c k N with
  | var n =>
    simp only [subst, shift]
    by_cases hnk : n < k
    · have hnc : n < c := by omega
      have hnc1 : n < c + 1 := by omega
      simp only [hnk, hnc, hnc1, ↓reduceIte, shift]
    · by_cases hneq : n = k
      · subst hneq
        have hnc1 : n < c + 1 := by omega
        simp only [hnk, hnc1, ↓reduceIte]
      · by_cases hnc1 : n < c + 1
        · have hnc : n - 1 < c := by omega
          simp only [hnk, hneq, hnc1, hnc, ↓reduceIte, shift]
        · have hnc : ¬ n - 1 < c := by omega
          have hlt : ¬ n + d < k := by omega
          have hne : n + d ≠ k := by omega
          simp only [hnk, hneq, hnc1, hnc, hlt, hne, ↓reduceIte, shift]
          congr 1
          omega
  | app M₁ M₂ ih₁ ih₂ => simp only [subst, shift, ih₁ hkc, ih₂ hkc]
  | lam M ih =>
    simp only [subst, shift]
    have hkc' : k + 1 ≤ c + 1 := by omega
    have hcomm : shift d (c + 1) (shift 1 0 N) = shift 1 0 (shift d c N) := by
      have := (shift_shift_comm (d1 := 1) (d2 := d) (c1 := 0) (c2 := c) (Nat.zero_le c) N).symm
      simpa only [Nat.add_comm] using this
    rw [ih hkc', hcomm]

/-- Substituting at index `k` after shifting by `1` at cutoff `k` cancels (`subst_shift_cancel`,
`main.tex:701-702`). -/
public theorem subst_shift_cancel (k : Nat) (N M : Term) :
    subst k N (shift 1 k M) = M := by
  induction M generalizing k N with
  | var n =>
    simp only [shift, subst]
    by_cases hnk : n < k
    · simp only [hnk, ↓reduceIte]
    · have hlt : ¬ n + 1 < k := by omega
      have hne : n + 1 ≠ k := by omega
      simp only [hnk, hlt, hne, ↓reduceIte, Nat.add_sub_cancel]
  | app M₁ M₂ ih₁ ih₂ => simp only [shift, subst, ih₁, ih₂]
  | lam M ih => simp only [shift, subst, ih]

/-! ### Substitution Composition (`main.tex:292-294, 710-719`) -/

/-- Generalized substitution composition for arbitrary nesting depth `k` and offset `j`. -/
public theorem subst_subst_gen (k j : Nat) (M N P : Term) :
    subst (k + j) P (subst k N M) =
      subst k (subst (k + j) P N) (subst (k + j + 1) (shift 1 k P) M) := by
  induction M generalizing k j N P with
  | var n =>
    simp only [subst]
    by_cases hnk : n < k
    · have h1 : n < k + j := by omega
      have h2 : n < k + j + 1 := by omega
      simp only [hnk, h1, h2, ↓reduceIte, subst]
    · by_cases hneq : n = k
      · subst hneq
        have h2 : n < n + j + 1 := by omega
        simp only [hnk, h2, ↓reduceIte, subst]
      · by_cases hmid : n < k + j + 1
        · have h1 : n - 1 < k + j := by omega
          simp only [hnk, hneq, hmid, h1, ↓reduceIte, subst]
        · by_cases htop : n = k + j + 1
          · subst htop
            have h2 : k + j + 1 - 1 = k + j := by omega
            simp only [hnk, hneq, hmid, h2, ↓reduceIte, subst, Nat.lt_irrefl, subst_shift_cancel]
          · have h1 : ¬ (n - 1) < k + j := by omega
            have h2 : n - 1 ≠ k + j := by omega
            have h3 : ¬ (n - 1) < k := by omega
            have h4 : n - 1 ≠ k := by omega
            simp only [hnk, hneq, hmid, htop, h1, h2, h3, h4, ↓reduceIte, subst]
  | app M₁ M₂ ih₁ ih₂ => simp only [subst, ih₁, ih₂]
  | lam M ih =>
    simp only [subst]
    have hshift : shift 1 0 (subst (k + j) P N) =
        subst (k + 1 + j) (shift 1 0 P) (shift 1 0 N) := by
      have h := shift_subst_le (d := 1) (c := 0) (k := k + j) (Nat.zero_le _) P N
      have heq : k + j + 1 = k + 1 + j := by omega
      simpa only [heq] using h
    have hcomm : shift 1 0 (shift 1 k P) = shift 1 (k + 1) (shift 1 0 P) :=
      shift_shift_comm (d1 := 1) (d2 := 1) (c1 := 0) (c2 := k) (Nat.zero_le k) P
    have heq1 : k + j + 1 = k + 1 + j := by omega
    rw [heq1, hshift, hcomm]
    exact congrArg Term.lam (ih (k + 1) j (shift 1 0 N) (shift 1 0 P))

/-- Substitution composition lemma (`subst_subst`, `main.tex:292-294, 718`):
`(M[N])[P] = (subst 1 (shift 1 0 P) M)[N[P]]`. -/
public theorem subst_subst (M N P : Term) :
    subst0 (subst0 M N) P = subst0 (subst 1 (shift 1 0 P) M) (subst0 N P) :=
  subst_subst_gen 0 0 M N P

/-! ### Parallel Substitution Infrastructure -/

/-- Lift a parallel substitution under one lambda binder. -/
@[expose] public def liftSubst (σ : Nat → Term) : Nat → Term
  | 0 => .var 0
  | n + 1 => shift 1 0 (σ n)

/-- Prepend a term at index `0` of a parallel substitution. -/
@[expose] public def consSubst (N : Term) (σ : Nat → Term) : Nat → Term
  | 0 => N
  | n + 1 => σ n

/-- Simultaneous (parallel) substitution of all variables in a term. -/
@[expose] public def multiSubst (σ : Nat → Term) : Term → Term
  | .var n => σ n
  | .app M₁ M₂ => .app (multiSubst σ M₁) (multiSubst σ M₂)
  | .lam M => .lam (multiSubst (liftSubst σ) M)

/-- Parallel substitution under a lambda binder lifts the substitution. -/
@[simp] public theorem multiSubst_lam (σ : Nat → Term) (M : Term) :
    multiSubst σ (.lam M) = .lam (multiSubst (liftSubst σ) M) := rfl

/-- Extensionality for `multiSubst`. -/
public theorem multiSubst_congr {σ τ : Nat → Term} (h : ∀ n, σ n = τ n) (M : Term) :
    multiSubst σ M = multiSubst τ M := by
  induction M generalizing σ τ with
  | var n => exact h n
  | app M₁ M₂ ih₁ ih₂ => simp only [multiSubst, ih₁ h, ih₂ h]
  | lam M ih =>
    simp only [multiSubst]
    refine congrArg Term.lam (ih ?_)
    intro n
    cases n with
    | zero => rfl
    | succ k => simp only [liftSubst, h k]

/-- Applying the identity substitution leaves a term unchanged. -/
@[simp] public theorem multiSubst_id (M : Term) : multiSubst Term.var M = M := by
  induction M with
  | var n => rfl
  | app M₁ M₂ ih₁ ih₂ => simp only [multiSubst, ih₁, ih₂]
  | lam M ih =>
    simp only [multiSubst]
    have hlift : ∀ n, liftSubst Term.var n = Term.var n := by
      intro n
      cases n with
      | zero => rfl
      | succ k => simp [liftSubst, shift]
    rw [multiSubst_congr hlift, ih]

/-- Shifting is an instance of parallel substitution. -/
public theorem shift_eq_multiSubst (d c : Nat) (M : Term) :
    shift d c M = multiSubst (fun n ↦ .var (if n < c then n else n + d)) M := by
  induction M generalizing c with
  | var n => rfl
  | app M₁ M₂ ih₁ ih₂ => simp only [shift, multiSubst, ih₁, ih₂]
  | lam M ih =>
    simp only [shift, multiSubst]
    rw [ih (c + 1)]
    refine congrArg Term.lam (multiSubst_congr ?_ M)
    intro n
    cases n with
    | zero => simp [liftSubst]
    | succ k =>
      simp only [liftSubst, shift]
      by_cases h : k < c
      · have h1 : k + 1 < c + 1 := by omega
        have h0 : ¬ k < 0 := Nat.not_lt_zero _
        simp only [h, h1, h0, ↓reduceIte]
      · have h1 : ¬ k + 1 < c + 1 := by omega
        have h0 : ¬ (k + d) < 0 := Nat.not_lt_zero _
        simp only [h, h1, h0, ↓reduceIte]
        congr 1
        omega

/-- Shifting commutes with `multiSubst` when the substitution is shifted pointwise. -/
public theorem shift_multiSubst (d c : Nat) (σ : Nat → Term) (M : Term) :
    shift d c (multiSubst σ M) =
      multiSubst (fun n ↦ shift d c (σ n)) M := by
  induction M generalizing c σ with
  | var n => rfl
  | app M₁ M₂ ih₁ ih₂ => simp only [multiSubst, shift, ih₁, ih₂]
  | lam M ih =>
    simp only [multiSubst, shift, ih]
    refine congrArg Term.lam (multiSubst_congr ?_ M)
    intro n
    cases n with
    | zero => simp [liftSubst, shift]
    | succ k =>
      simp only [liftSubst]
      have hcomm :=
        (shift_shift_comm (d1 := 1) (d2 := d) (c1 := 0) (c2 := c) (Nat.zero_le c) (σ k)).symm
      simpa only [Nat.add_comm] using hcomm

/-- Shifting a term before applying `multiSubst` shifts the lookup indices. -/
public theorem multiSubst_shift (d c : Nat) (σ : Nat → Term) (M : Term) :
    multiSubst σ (shift d c M) =
      multiSubst (fun n ↦ σ (if n < c then n else n + d)) M := by
  induction M generalizing c σ with
  | var n => rfl
  | app M₁ M₂ ih₁ ih₂ => simp only [shift, multiSubst, ih₁, ih₂]
  | lam M ih =>
    simp only [shift, multiSubst, ih]
    refine congrArg Term.lam (multiSubst_congr ?_ M)
    intro n
    cases n with
    | zero => simp [liftSubst]
    | succ k =>
      by_cases h : k < c
      · have h1 : k + 1 < c + 1 := by omega
        simp only [h, h1, ↓reduceIte, liftSubst]
      · have h1 : ¬ k + 1 < c + 1 := by omega
        have h2 : k + 1 + d = k + d + 1 := by omega
        simp only [h, h1, h2, ↓reduceIte, liftSubst]

/-- Composition of two parallel substitutions. -/
public theorem multiSubst_comp (τ σ : Nat → Term) (M : Term) :
    multiSubst τ (multiSubst σ M) = multiSubst (fun n ↦ multiSubst τ (σ n)) M := by
  induction M generalizing τ σ with
  | var n => rfl
  | app M₁ M₂ ih₁ ih₂ => simp only [multiSubst, ih₁, ih₂]
  | lam M ih =>
    simp only [multiSubst, ih]
    refine congrArg Term.lam (multiSubst_congr ?_ M)
    intro n
    cases n with
    | zero => rfl
    | succ k =>
      simp only [liftSubst]
      rw [multiSubst_shift, shift_multiSubst]
      refine multiSubst_congr ?_ (σ k)
      intro m
      simp [liftSubst]

/-- Top-level `subst0` is a special case of `multiSubst`. -/
public theorem subst0_eq_multiSubst (M N : Term) :
    subst0 M N = multiSubst (consSubst N Term.var) M := by
  suffices ∀ (k : Nat) (N M : Term),
      subst k N M =
        multiSubst (fun n ↦ if n < k then .var n else if n = k then N else .var (n - 1)) M by
    rw [subst0, this 0 N M]
    refine multiSubst_congr ?_ M
    intro n
    cases n with
    | zero => simp [consSubst]
    | succ m => simp [consSubst]
  intro k N M
  induction M generalizing k N with
  | var n => rfl
  | app M₁ M₂ ih₁ ih₂ => simp only [subst, multiSubst, ih₁, ih₂]
  | lam M ih =>
    simp only [subst, multiSubst, ih]
    refine congrArg Term.lam (multiSubst_congr ?_ M)
    intro n
    cases n with
    | zero => simp [liftSubst]
    | succ m =>
      simp only [liftSubst]
      by_cases hmk : m < k
      · have h1 : m + 1 < k + 1 := by omega
        simp only [hmk, h1, ↓reduceIte, shift]
        have h0 : ¬ m < 0 := Nat.not_lt_zero _
        simp only [h0, ↓reduceIte]
      · by_cases hmeq : m = k
        · subst hmeq
          simp only [hmk, ↓reduceIte]
          have h1 : ¬ m + 1 < m + 1 := Nat.lt_irrefl _
          simp only [h1, ↓reduceIte]
        · have h1 : ¬ m + 1 < k + 1 := by omega
          have h2 : m + 1 ≠ k + 1 := by omega
          have h0 : ¬ (m - 1) < 0 := Nat.not_lt_zero _
          simp only [hmk, hmeq, h1, h2, ↓reduceIte, shift, h0]
          congr 1
          omega

/-- Applying `subst0` to a lifted parallel substitution prepends the argument to `σ`. -/
public theorem subst0_multiSubst_lift (σ : Nat → Term) (M N : Term) :
    subst0 (multiSubst (liftSubst σ) M) N = multiSubst (consSubst N σ) M := by
  rw [subst0_eq_multiSubst, multiSubst_comp]
  refine multiSubst_congr ?_ M
  intro n
  cases n with
  | zero => rfl
  | succ k =>
    simp only [liftSubst, consSubst]
    rw [← subst0_eq_multiSubst, subst0, subst_shift_cancel]

/-! ### Single-Step Beta Reduction, Parallel Reduction & Takahashi's Method -/

/-- Full single-step $\beta$-reduction (`BetaStep`, `main.tex:326`). -/
public inductive BetaStep : Term → Term → Prop where
  /-- Top-level $\beta$-contraction `(λ M) N → M[N]`. -/
  | beta (M N : Term) : BetaStep (.app (.lam M) N) (subst0 M N)
  /-- Left congruence for application. -/
  | appL {M M' : Term} (N : Term) : BetaStep M M' → BetaStep (.app M N) (.app M' N)
  /-- Right congruence for application. -/
  | appR (M : Term) {N N' : Term} : BetaStep N N' → BetaStep (.app M N) (.app M N')
  /-- Congruence under lambda abstraction. -/
  | lam {M M' : Term} : BetaStep M M' → BetaStep (.lam M) (.lam M')

/-- Shifting preserves single-step $\beta$-reduction. -/
public theorem betaStep_shift {M M' : Term} (d c : Nat) (h : BetaStep M M') :
    BetaStep (shift d c M) (shift d c M') := by
  induction h generalizing c with
  | beta M N =>
    simp only [shift, subst0]
    rw [shift_subst_ge (Nat.zero_le c)]
    exact .beta _ _
  | appL N _ ih => exact .appL _ (ih c)
  | appR M _ ih => exact .appR _ (ih c)
  | lam _ ih => exact .lam (ih (c + 1))

/-- Substitution preserves single-step $\beta$-reduction in the target term. -/
public theorem betaStep_subst {M M' : Term} (k : Nat) (N : Term) (h : BetaStep M M') :
    BetaStep (subst k N M) (subst k N M') := by
  induction h generalizing k N with
  | beta A B =>
    simp only [subst, subst0]
    have hcomp := subst_subst_gen 0 k A B N
    simp only [Nat.zero_add] at hcomp
    rw [hcomp]
    exact .beta _ _
  | appL B _ ih => exact .appL _ (ih k N)
  | appR A _ ih => exact .appR _ (ih k N)
  | lam _ ih => exact .lam (ih (k + 1) (shift 1 0 N))

/-- Parallel reduction (`ParRed`, `main.tex:306-312`). -/
public inductive ParRed : Term → Term → Prop where
  /-- Variables reduce to themselves. -/
  | var (n : Nat) : ParRed (.var n) (.var n)
  /-- Parallel reduction in both subterms of an application. -/
  | app {M M' N N' : Term} : ParRed M M' → ParRed N N' → ParRed (.app M N) (.app M' N')
  /-- Parallel reduction under a lambda binder. -/
  | lam {M M' : Term} : ParRed M M' → ParRed (.lam M) (.lam M')
  /-- Simultaneous $\beta$-contraction with parallel reduction in subterms. -/
  | beta {M M' N N' : Term} : ParRed M M' → ParRed N N' →
      ParRed (.app (.lam M) N) (subst0 M' N')

/-- Complete development $M^*$ contracting all redexes simultaneously (`complete`,
`main.tex:317-322`). -/
@[expose] public def complete : Term → Term
  | .var n => .var n
  | .lam M => .lam (complete M)
  | .app (.lam M) N => subst0 (complete M) (complete N)
  | .app M N => .app (complete M) (complete N)

/-- Reflexivity of parallel reduction. -/
public theorem parRed_refl (M : Term) : ParRed M M := by
  induction M with
  | var n => exact .var n
  | app M₁ M₂ ih₁ ih₂ => exact .app ih₁ ih₂
  | lam M ih => exact .lam ih

/-- Shifting preserves parallel reduction. -/
public theorem parRed_shift {M M' : Term} (d c : Nat) (h : ParRed M M') :
    ParRed (shift d c M) (shift d c M') := by
  induction h generalizing c with
  | var n => exact .var _
  | app _ _ ih₁ ih₂ => exact .app (ih₁ c) (ih₂ c)
  | lam _ ih => exact .lam (ih (c + 1))
  | beta _ _ ih₁ ih₂ =>
    simp only [shift, subst0]
    rw [shift_subst_ge (Nat.zero_le c)]
    exact .beta (ih₁ (c + 1)) (ih₂ c)

/-- Substitution preserves parallel reduction. -/
public theorem parRed_subst {M M' N N' : Term} (k : Nat)
    (hM : ParRed M M') (hN : ParRed N N') :
    ParRed (subst k N M) (subst k N' M') := by
  induction hM generalizing k N N' with
  | var n =>
    simp only [subst]
    split
    · exact .var n
    · split
      · exact hN
      · exact .var (n - 1)
  | app _ _ ih₁ ih₂ => exact .app (ih₁ k hN) (ih₂ k hN)
  | lam _ ih => exact .lam (ih (k + 1) (parRed_shift 1 0 hN))
  | @beta A A' B B' _ _ ih₁ ih₂ =>
    simp only [subst, subst0]
    have hcomp := subst_subst_gen 0 k A' B' N'
    simp only [Nat.zero_add] at hcomp
    rw [hcomp]
    exact .beta (ih₁ (k + 1) (parRed_shift 1 0 hN)) (ih₂ k hN)

/-- Takahashi's theorem (`main.tex:324-327`): if `M ⇒ N`, then `N ⇒ M*`. -/
public theorem parRed_complete {M N : Term} (h : ParRed M N) : ParRed N (complete M) := by
  induction h with
  | var n => exact .var n
  | @app M₁ M₁' N₁ N₁' hM hN ihM ihN =>
    cases M₁ with
    | lam A =>
      cases hM with
      | lam hA =>
        cases ihM with
        | lam hA' => exact .beta hA' ihN
    | var n => exact .app ihM ihN
    | app A B => exact .app ihM ihN
  | lam _ ih => exact .lam ih
  | beta _ _ ihM ihN => exact parRed_subst 0 ihM ihN

/-- Parallel reduction satisfies the one-step diamond property (`main.tex:325-326`). -/
public theorem parRed_diamond : OneStepDiamond ParRed := by
  intro M N₁ N₂ h1 h2
  exact ⟨complete M, parRed_complete h1, parRed_complete h2⟩

/-- Parallel reduction is confluent (`main.tex:325-326`). -/
public theorem parRed_confluent : Confluent ParRed :=
  confluent_of_diamond parRed_diamond

/-- Single-step $\beta$-reduction implies parallel reduction. -/
public theorem beta_le_parRed {M N : Term} (h : BetaStep M N) : ParRed M N := by
  induction h with
  | beta M N => exact .beta (parRed_refl M) (parRed_refl N)
  | appL N _ ih => exact .app ih (parRed_refl N)
  | appR M _ ih => exact .app (parRed_refl M) ih
  | lam _ ih => exact .lam ih

private lemma betaStar_appL {M M' : Term} (N : Term) (h : Star BetaStep M M') :
    Star BetaStep (.app M N) (.app M' N) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.appL N hstep)

private lemma betaStar_appR (M : Term) {N N' : Term} (h : Star BetaStep N N') :
    Star BetaStep (.app M N) (.app M N') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.appR M hstep)

private lemma betaStar_lam {M M' : Term} (h : Star BetaStep M M') :
    Star BetaStep (.lam M) (.lam M') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.lam hstep)

/-- Parallel reduction is contained in multi-step $\beta$-reduction. -/
public theorem parRed_le_betaStar {M N : Term} (h : ParRed M N) : Star BetaStep M N := by
  induction h with
  | var n => exact .refl
  | app _ _ ih₁ ih₂ => exact (betaStar_appL _ ih₁).trans (betaStar_appR _ ih₂)
  | lam _ ih => exact betaStar_lam ih
  | @beta M M' N N' _ _ ih₁ ih₂ =>
    have h1 : Star BetaStep (.app (.lam M) N) (.app (.lam M') N) :=
      betaStar_appL N (betaStar_lam ih₁)
    have h2 : Star BetaStep (.app (.lam M') N) (.app (.lam M') N') :=
      betaStar_appR (.lam M') ih₂
    exact (h1.trans h2).tail (.beta M' N')

/-- Church-Rosser theorem (`main.tex:324-327`): $\beta$-reduction on untyped lambda terms is
confluent. -/
public theorem beta_confluent : Confluent BetaStep :=
  confluent_of_sandwich_diamond (fun _ _ ↦ beta_le_parRed) (fun _ _ ↦ parRed_le_betaStar)
    parRed_diamond

/-! ### Formalization Note Counterexamples (`main.tex:268-278, 681, 696-698, 711-715`) -/

/-- Literal integer-shift variant modeling `shift (d : Int)` from `main.tex:268-271`. -/
@[expose] public def shiftInt (d : Int) (c : Nat) : Term → Term
  | .var n => .var (if n < c then n else ((n : Int) + d).toNat)
  | .app M N => .app (shiftInt d c M) (shiftInt d c N)
  | .lam M => .lam (shiftInt d (c + 1) M)

/-- Counterexample showing `shift_shift` (`main.tex:286, 681`) fails for negative integer shifts
even without underflow (`n + d2 = 0 ≥ 0`): `shiftInt 1 1 (shiftInt (-1) 1 (var 1)) = var 0`,
whereas `shiftInt (1 + (-1)) 1 (var 1) = var 1`. -/
public theorem not_shiftInt_shift :
    shiftInt 1 1 (shiftInt (-1) 1 (.var 1)) ≠ shiftInt (1 + (-1)) 1 (.var 1) := by
  decide

/-- Literal double-shifting `subst` as printed in `main.tex:273-278` (applying `shift k 0 N` at
`n = k` AND `shift 1 0 N` under `lam`). -/
@[expose] public def substLiteral (k : Nat) (N : Term) : Term → Term
  | .var n => if n < k then .var n else if n = k then shift k 0 N else .var (n - 1)
  | .app M₁ M₂ => .app (substLiteral k N M₁) (substLiteral k N M₂)
  | .lam M => .lam (substLiteral (k + 1) (shift 1 0 N) M)

/-- Counterexample showing the literal `subst` of `main.tex:273-278` falsifies Theorem
`Substitution Composition` (`main.tex:292-294, 718`) at `M = var 1, N = var 0, P = var 0`. -/
public theorem not_substLiteral_subst :
    substLiteral 0 (.var 0) (substLiteral 0 (.var 0) (.var 1)) ≠
      substLiteral 0 (substLiteral 0 (.var 0) (.var 0))
        (substLiteral 1 (shift 1 0 (.var 0)) (.var 1)) := by
  decide

/-- Counterexample showing the printed `shift_subst` identity of `main.tex:696-698` fails for
both `c ≤ k` (`c = 0, k = 0`) and `k < c` (`c = 1, k = 0`). -/
public theorem not_printed_shift_subst :
    (shift 1 0 (subst 0 (.var 0) (.var 0)) ≠
      subst (0 + 1) (shift 1 0 (.var 0)) (shift 1 (0 + 1) (.var 0))) ∧
    (shift 1 1 (subst 0 (.var 5) (.var 1)) ≠
      subst (0 + 1) (shift 1 1 (.var 5)) (shift 1 (1 + 1) (.var 1))) := by
  constructor <;> decide

/-- Counterexample showing the printed `subst_subst_gen_full` identity of `main.tex:711-715`
fails at `l = 0, k = 0, j = 0, M = var 1, N = var 0, P = var 10`. -/
public theorem not_printed_subst_subst_gen_full :
    subst 0 (shift 0 0 (.var 10))
        (subst (0 + 0 + 1) (shift (0 + 0 + 1) 0 (.var 0)) (.var 1)) ≠
      subst (0 + 0) (shift 0 0 (subst 0 (.var 0) (.var 10)))
        (subst 0 (shift (0 + 1) 0 (.var 10)) (.var 1)) := by
  decide

/-- Non-vacuity witness for `beta_confluent`: a genuine diverging two-redex lambda term
`(λ. 0 0) ((λ. 0) (var 5))` whose distinct single-step reducts join in `Star BetaStep`. -/
public theorem beta_confluent_nonvacuity :
    ∃ M N₁ N₂ : Term,
      BetaStep M N₁ ∧ BetaStep M N₂ ∧ N₁ ≠ N₂ ∧ Joinable BetaStep N₁ N₂ := by
  let idT : Term := .lam (.var 0)
  let dup : Term := .lam (.app (.var 0) (.var 0))
  let arg : Term := .app idT (.var 5)
  let M' : Term := .app dup arg
  let R₁ : Term := .app arg arg
  let R₂ : Term := .app dup (.var 5)
  have h1 : BetaStep M' R₁ := BetaStep.beta (.app (.var 0) (.var 0)) arg
  have h2 : BetaStep M' R₂ := BetaStep.appR dup (BetaStep.beta (.var 0) (.var 5))
  refine ⟨M', R₁, R₂, h1, h2, by decide, beta_confluent (.single h1) (.single h2)⟩

end Papers.arxiv_2512_09280.Lambda
