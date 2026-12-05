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
# Extended STLC with Products and Sums: Syntax, Typing, Subject Reduction, and Progress

This module formalizes Sections 6.1, 6.2, and 6.5 (`sec:stlcext`, `main.tex:435-476, 555-566`)
and Appendices C and D (`app:typing`, `app:reduction`, `main.tex:768-824`) of `arXiv:2512.09280`:
extended simple types with products (`A × B`) and sums (`A + B`), de Bruijn terms with pairs,
projections, injections, and binding `case` elimination, complete shifting and parallel
substitution lemmas, full operational semantics (5 computational + 12 congruence rules), typing
rules, subject reduction, and progress.

## Main definitions

* `Ty`: extended simple types (`base`, `arr`, `prod`, `sum`).
* `Term`: extended de Bruijn lambda terms (`var`, `lam`, `app`, `pair`, `fst`, `snd`, `inl`,
  `inr`, `case`).
* `shift`, `subst`, `subst0`, `liftSubst`, `consSubst`, `multiSubst`: de Bruijn shifting and
  substitution for extended terms (respecting the binder in `lam` and both branches of `case`).
* `Step`: full single-step reduction relation (`main.tex:797-823`).
* `HasType`: typing relation `Γ ⊢ M : A` (`main.tex:768-795`).
* `IsValue`: value predicate for closed terms (`main.tex:563`).

## Main results

* `shift_zero`, `shift_shift`, `shift_shift_comm`, `shift_subst_le`, `shift_subst_ge`,
  `subst_shift_cancel`, `subst_subst_gen`, `subst0_multiSubst_lift`: complete de Bruijn
  infrastructure for `STLCext`.
* `step_shift`, `step_subst`: reduction is preserved under shifting and substitution.
* `subject_reduction`: type preservation under `Step`.
* `progress`: every closed well-typed `STLCext` term is a value or takes a step
  (`main.tex:559-561`).
-/

public section

namespace Papers.arxiv_2512_09280.STLCext

open Papers.arxiv_2512_09280.Rewriting

/-- Extended simple types with products and sums (`main.tex:437`). -/
public inductive Ty : Type where
  /-- Base type indexed by `n : Nat`. -/
  | base (n : Nat) : Ty
  /-- Function type `A → B`. -/
  | arr (A B : Ty) : Ty
  /-- Product type `A × B`. -/
  | prod (A B : Ty) : Ty
  /-- Sum type `A + B`. -/
  | sum (A B : Ty) : Ty
  deriving DecidableEq, Repr

/-- Extended STLC terms with de Bruijn indices, pairs, projections, injections, and case
analysis (`main.tex:440-444`). -/
public inductive Term : Type where
  /-- De Bruijn variable `var n`. -/
  | var (n : Nat) : Term
  /-- Lambda abstraction `λ M`. -/
  | lam (M : Term) : Term
  /-- Application `M N`. -/
  | app (M N : Term) : Term
  /-- Pair `(M, N)`. -/
  | pair (M N : Term) : Term
  /-- First projection `fst M`. -/
  | fst (M : Term) : Term
  /-- Second projection `snd M`. -/
  | snd (M : Term) : Term
  /-- Left injection `inl M`. -/
  | inl (M : Term) : Term
  /-- Right injection `inr M`. -/
  | inr (M : Term) : Term
  /-- Case elimination `case M N₁ N₂` (binding variable `0` in both `N₁` and `N₂`). -/
  | case (M N₁ N₂ : Term) : Term
  deriving DecidableEq, Repr

/-- De Bruijn shifting on `STLCext` terms (incrementing cutoff under `lam` and both branches of
`case`). -/
@[expose] public def shift (d c : Nat) : Term → Term
  | .var n => .var (if n < c then n else n + d)
  | .lam M => .lam (shift d (c + 1) M)
  | .app M N => .app (shift d c M) (shift d c N)
  | .pair M N => .pair (shift d c M) (shift d c N)
  | .fst M => .fst (shift d c M)
  | .snd M => .snd (shift d c M)
  | .inl M => .inl (shift d c M)
  | .inr M => .inr (shift d c M)
  | .case M N₁ N₂ => .case (shift d c M) (shift d (c + 1) N₁) (shift d (c + 1) N₂)

/-- De Bruijn single-variable substitution on `STLCext` terms. -/
@[expose] public def subst (k : Nat) (N : Term) : Term → Term
  | .var n => if n < k then .var n else if n = k then N else .var (n - 1)
  | .lam M => .lam (subst (k + 1) (shift 1 0 N) M)
  | .app M₁ M₂ => .app (subst k N M₁) (subst k N M₂)
  | .pair M₁ M₂ => .pair (subst k N M₁) (subst k N M₂)
  | .fst M => .fst (subst k N M)
  | .snd M => .snd (subst k N M)
  | .inl M => .inl (subst k N M)
  | .inr M => .inr (subst k N M)
  | .case M N₁ N₂ =>
    .case (subst k N M) (subst (k + 1) (shift 1 0 N) N₁) (subst (k + 1) (shift 1 0 N) N₂)

/-- Top-level substitution `M[N] := subst 0 N M`. -/
public abbrev subst0 (M N : Term) : Term :=
  subst 0 N M

/-! ### De Bruijn Shifting and Substitution Lemmas -/

/-- Shifting by `0` is the identity on `STLCext` terms. -/
@[simp] public theorem shift_zero (c : Nat) (M : Term) : shift 0 c M = M := by
  induction M generalizing c with
  | var n => simp only [shift]; split <;> simp
  | lam M ih => simp only [shift, ih]
  | app _ _ ih₁ ih₂ => simp only [shift, ih₁, ih₂]
  | pair _ _ ih₁ ih₂ => simp only [shift, ih₁, ih₂]
  | fst _ ih => simp only [shift, ih]
  | snd _ ih => simp only [shift, ih]
  | inl _ ih => simp only [shift, ih]
  | inr _ ih => simp only [shift, ih]
  | case _ _ _ ihM ih₁ ih₂ => simp only [shift, ihM, ih₁, ih₂]

/-- Composing shifts at the same cutoff adds their amounts. -/
public theorem shift_shift (d1 d2 c : Nat) (M : Term) :
    shift d1 c (shift d2 c M) = shift (d1 + d2) c M := by
  induction M generalizing c with
  | var n =>
    simp only [shift]
    by_cases h : n < c
    · simp only [h, ↓reduceIte]
    · have h2 : ¬ n + d2 < c := by omega
      simp only [h, h2, ↓reduceIte]
      congr 1; omega
  | lam _ ih => simp only [shift, ih]
  | app _ _ ih₁ ih₂ => simp only [shift, ih₁, ih₂]
  | pair _ _ ih₁ ih₂ => simp only [shift, ih₁, ih₂]
  | fst _ ih => simp only [shift, ih]
  | snd _ ih => simp only [shift, ih]
  | inl _ ih => simp only [shift, ih]
  | inr _ ih => simp only [shift, ih]
  | case _ _ _ ihM ih₁ ih₂ => simp only [shift, ihM, ih₁, ih₂]

/-- Commutation of shifts at ordered cutoffs `c1 ≤ c2`. -/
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
        congr 1; omega
  | lam _ ih =>
    simp only [shift]
    have hc' : c1 + 1 ≤ c2 + 1 := by omega
    have hstep := ih hc'
    have heq : c2 + 1 + d1 = c2 + d1 + 1 := by omega
    rw [heq] at hstep
    exact congrArg Term.lam hstep
  | app _ _ ih₁ ih₂ => simp only [shift, ih₁ hc, ih₂ hc]
  | pair _ _ ih₁ ih₂ => simp only [shift, ih₁ hc, ih₂ hc]
  | fst _ ih => simp only [shift, ih hc]
  | snd _ ih => simp only [shift, ih hc]
  | inl _ ih => simp only [shift, ih hc]
  | inr _ ih => simp only [shift, ih hc]
  | case _ _ _ ihM ih₁ ih₂ =>
    simp only [shift]
    have hc' : c1 + 1 ≤ c2 + 1 := by omega
    have heq : c2 + 1 + d1 = c2 + d1 + 1 := by omega
    have h1 := ih₁ hc'
    have h2 := ih₂ hc'
    rw [heq] at h1 h2
    rw [ihM hc, h1, h2]

/-- Shift-substitution interaction when `c ≤ k`. -/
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
        simp only [hnk, hnc, hlt, ↓reduceIte]
      · have hnc : ¬ n < c := by omega
        have hnc1 : ¬ n - 1 < c := by omega
        have hgt : ¬ n + d < k + d := by omega
        have hne : n + d ≠ k + d := by omega
        simp only [hnk, hneq, hnc, hnc1, hgt, hne, ↓reduceIte, shift]
        congr 1; omega
  | lam _ ih =>
    simp only [subst, shift]
    have hck' : c + 1 ≤ k + 1 := by omega
    have hcomm : shift d (c + 1) (shift 1 0 N) = shift 1 0 (shift d c N) := by
      have := (shift_shift_comm (d1 := 1) (d2 := d) (c1 := 0) (c2 := c) (Nat.zero_le c) N).symm
      simpa only [Nat.add_comm] using this
    have heq : k + 1 + d = k + d + 1 := by omega
    rw [ih hck', hcomm, heq]
  | app _ _ ih₁ ih₂ => simp only [subst, shift, ih₁ hck, ih₂ hck]
  | pair _ _ ih₁ ih₂ => simp only [subst, shift, ih₁ hck, ih₂ hck]
  | fst _ ih => simp only [subst, shift, ih hck]
  | snd _ ih => simp only [subst, shift, ih hck]
  | inl _ ih => simp only [subst, shift, ih hck]
  | inr _ ih => simp only [subst, shift, ih hck]
  | case _ _ _ ihM ih₁ ih₂ =>
    simp only [subst, shift]
    have hck' : c + 1 ≤ k + 1 := by omega
    have hcomm : shift d (c + 1) (shift 1 0 N) = shift 1 0 (shift d c N) := by
      have := (shift_shift_comm (d1 := 1) (d2 := d) (c1 := 0) (c2 := c) (Nat.zero_le c) N).symm
      simpa only [Nat.add_comm] using this
    have heq : k + 1 + d = k + d + 1 := by omega
    rw [ihM hck, ih₁ hck', ih₂ hck', hcomm, heq]

/-- Shift-substitution interaction when `k ≤ c`. -/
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
          congr 1; omega
  | lam _ ih =>
    simp only [subst, shift]
    have hkc' : k + 1 ≤ c + 1 := by omega
    have hcomm : shift d (c + 1) (shift 1 0 N) = shift 1 0 (shift d c N) := by
      have := (shift_shift_comm (d1 := 1) (d2 := d) (c1 := 0) (c2 := c) (Nat.zero_le c) N).symm
      simpa only [Nat.add_comm] using this
    rw [ih hkc', hcomm]
  | app _ _ ih₁ ih₂ => simp only [subst, shift, ih₁ hkc, ih₂ hkc]
  | pair _ _ ih₁ ih₂ => simp only [subst, shift, ih₁ hkc, ih₂ hkc]
  | fst _ ih => simp only [subst, shift, ih hkc]
  | snd _ ih => simp only [subst, shift, ih hkc]
  | inl _ ih => simp only [subst, shift, ih hkc]
  | inr _ ih => simp only [subst, shift, ih hkc]
  | case _ _ _ ihM ih₁ ih₂ =>
    simp only [subst, shift]
    have hkc' : k + 1 ≤ c + 1 := by omega
    have hcomm : shift d (c + 1) (shift 1 0 N) = shift 1 0 (shift d c N) := by
      have := (shift_shift_comm (d1 := 1) (d2 := d) (c1 := 0) (c2 := c) (Nat.zero_le c) N).symm
      simpa only [Nat.add_comm] using this
    rw [ihM hkc, ih₁ hkc', ih₂ hkc', hcomm]

/-- Substituting at index `k` after shifting by `1` at cutoff `k` cancels. -/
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
  | lam _ ih => simp only [shift, subst, ih]
  | app _ _ ih₁ ih₂ => simp only [shift, subst, ih₁, ih₂]
  | pair _ _ ih₁ ih₂ => simp only [shift, subst, ih₁, ih₂]
  | fst _ ih => simp only [shift, subst, ih]
  | snd _ ih => simp only [shift, subst, ih]
  | inl _ ih => simp only [shift, subst, ih]
  | inr _ ih => simp only [shift, subst, ih]
  | case _ _ _ ihM ih₁ ih₂ => simp only [shift, subst, ihM, ih₁, ih₂]

/-- Generalized substitution composition for `STLCext`. -/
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
  | lam _ ih =>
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
  | app _ _ ih₁ ih₂ => simp only [subst, ih₁, ih₂]
  | pair _ _ ih₁ ih₂ => simp only [subst, ih₁, ih₂]
  | fst _ ih => simp only [subst, ih]
  | snd _ ih => simp only [subst, ih]
  | inl _ ih => simp only [subst, ih]
  | inr _ ih => simp only [subst, ih]
  | case _ _ _ ihM ih₁ ih₂ =>
    simp only [subst]
    have hshift : shift 1 0 (subst (k + j) P N) =
        subst (k + 1 + j) (shift 1 0 P) (shift 1 0 N) := by
      have h := shift_subst_le (d := 1) (c := 0) (k := k + j) (Nat.zero_le _) P N
      have heq : k + j + 1 = k + 1 + j := by omega
      simpa only [heq] using h
    have hcomm : shift 1 0 (shift 1 k P) = shift 1 (k + 1) (shift 1 0 P) :=
      shift_shift_comm (d1 := 1) (d2 := 1) (c1 := 0) (c2 := k) (Nat.zero_le k) P
    have heq1 : k + j + 1 = k + 1 + j := by omega
    rw [ihM k j N P, heq1, hshift, hcomm,
      ih₁ (k + 1) j (shift 1 0 N) (shift 1 0 P),
      ih₂ (k + 1) j (shift 1 0 N) (shift 1 0 P)]

/-! ### Parallel Substitution Infrastructure for `STLCext` -/

/-- Lift a parallel substitution under one binder (`lam` or `case` branch). -/
@[expose] public def liftSubst (σ : Nat → Term) : Nat → Term
  | 0 => .var 0
  | n + 1 => shift 1 0 (σ n)

/-- Prepend a term at index `0` of a parallel substitution. -/
@[expose] public def consSubst (N : Term) (σ : Nat → Term) : Nat → Term
  | 0 => N
  | n + 1 => σ n

/-- Simultaneous (parallel) substitution on `STLCext` terms. -/
@[expose] public def multiSubst (σ : Nat → Term) : Term → Term
  | .var n => σ n
  | .lam M => .lam (multiSubst (liftSubst σ) M)
  | .app M₁ M₂ => .app (multiSubst σ M₁) (multiSubst σ M₂)
  | .pair M₁ M₂ => .pair (multiSubst σ M₁) (multiSubst σ M₂)
  | .fst M => .fst (multiSubst σ M)
  | .snd M => .snd (multiSubst σ M)
  | .inl M => .inl (multiSubst σ M)
  | .inr M => .inr (multiSubst σ M)
  | .case M N₁ N₂ =>
    .case (multiSubst σ M) (multiSubst (liftSubst σ) N₁) (multiSubst (liftSubst σ) N₂)

/-- Parallel substitution under a lambda binder lifts the substitution. -/
@[simp] public theorem multiSubst_lam (σ : Nat → Term) (M : Term) :
    multiSubst σ (.lam M) = .lam (multiSubst (liftSubst σ) M) := rfl

/-- Parallel substitution on a `case` term lifts the substitution in both branches. -/
@[simp] public theorem multiSubst_case (σ : Nat → Term) (M N₁ N₂ : Term) :
    multiSubst σ (.case M N₁ N₂) =
      .case (multiSubst σ M) (multiSubst (liftSubst σ) N₁) (multiSubst (liftSubst σ) N₂) := rfl

/-- Extensionality for `multiSubst`. -/
public theorem multiSubst_congr {σ τ : Nat → Term} (h : ∀ n, σ n = τ n) (M : Term) :
    multiSubst σ M = multiSubst τ M := by
  induction M generalizing σ τ with
  | var n => exact h n
  | lam _ ih =>
    simp only [multiSubst]
    refine congrArg Term.lam (ih ?_)
    intro n; cases n with
    | zero => rfl
    | succ k => simp only [liftSubst, h k]
  | app _ _ ih₁ ih₂ => simp only [multiSubst, ih₁ h, ih₂ h]
  | pair _ _ ih₁ ih₂ => simp only [multiSubst, ih₁ h, ih₂ h]
  | fst _ ih => simp only [multiSubst, ih h]
  | snd _ ih => simp only [multiSubst, ih h]
  | inl _ ih => simp only [multiSubst, ih h]
  | inr _ ih => simp only [multiSubst, ih h]
  | case _ _ _ ihM ih₁ ih₂ =>
    have hl : ∀ n, liftSubst σ n = liftSubst τ n := by
      intro n; cases n with
      | zero => rfl
      | succ k => simp only [liftSubst, h k]
    simp only [multiSubst, ihM h, ih₁ hl, ih₂ hl]

/-- Identity parallel substitution leaves every `STLCext` term unchanged. -/
@[simp] public theorem multiSubst_id (M : Term) : multiSubst Term.var M = M := by
  have hlift : ∀ n, liftSubst Term.var n = Term.var n := by
    intro n; cases n with
    | zero => rfl
    | succ k => simp [liftSubst, shift]
  induction M with
  | var _ => rfl
  | lam _ ih => simp only [multiSubst]; rw [multiSubst_congr hlift, ih]
  | app _ _ ih₁ ih₂ => simp only [multiSubst, ih₁, ih₂]
  | pair _ _ ih₁ ih₂ => simp only [multiSubst, ih₁, ih₂]
  | fst _ ih => simp only [multiSubst, ih]
  | snd _ ih => simp only [multiSubst, ih]
  | inl _ ih => simp only [multiSubst, ih]
  | inr _ ih => simp only [multiSubst, ih]
  | case _ _ _ ihM ih₁ ih₂ =>
    simp only [multiSubst]
    rw [ihM, multiSubst_congr hlift, multiSubst_congr hlift, ih₁, ih₂]

/-- Shifting commutes with `multiSubst`. -/
public theorem shift_multiSubst (d c : Nat) (σ : Nat → Term) (M : Term) :
    shift d c (multiSubst σ M) = multiSubst (fun n ↦ shift d c (σ n)) M := by
  induction M generalizing c σ with
  | var _ => rfl
  | lam _ ih =>
    simp only [multiSubst, shift, ih]
    refine congrArg Term.lam (multiSubst_congr ?_ _)
    intro n; cases n with
    | zero => simp [liftSubst, shift]
    | succ k =>
      simp only [liftSubst]
      have hcomm :=
        (shift_shift_comm (d1 := 1) (d2 := d) (c1 := 0) (c2 := c) (Nat.zero_le c) (σ k)).symm
      simpa only [Nat.add_comm] using hcomm
  | app _ _ ih₁ ih₂ => simp only [multiSubst, shift, ih₁, ih₂]
  | pair _ _ ih₁ ih₂ => simp only [multiSubst, shift, ih₁, ih₂]
  | fst _ ih => simp only [multiSubst, shift, ih]
  | snd _ ih => simp only [multiSubst, shift, ih]
  | inl _ ih => simp only [multiSubst, shift, ih]
  | inr _ ih => simp only [multiSubst, shift, ih]
  | case _ _ _ ihM ih₁ ih₂ =>
    have hstep : ∀ n, shift d (c + 1) (liftSubst σ n) =
        liftSubst (fun m ↦ shift d c (σ m)) n := by
      intro n; cases n with
      | zero => simp [liftSubst, shift]
      | succ k =>
        simp only [liftSubst]
        have hcomm :=
          (shift_shift_comm (d1 := 1) (d2 := d) (c1 := 0) (c2 := c) (Nat.zero_le c) (σ k)).symm
        simpa only [Nat.add_comm] using hcomm
    simp only [multiSubst, shift, ihM, ih₁, ih₂]
    rw [multiSubst_congr hstep, multiSubst_congr hstep]

/-- Shifting a term before applying `multiSubst` shifts the lookup indices. -/
public theorem multiSubst_shift (d c : Nat) (σ : Nat → Term) (M : Term) :
    multiSubst σ (shift d c M) =
      multiSubst (fun n ↦ σ (if n < c then n else n + d)) M := by
  induction M generalizing c σ with
  | var _ => rfl
  | lam _ ih =>
    simp only [shift, multiSubst, ih]
    refine congrArg Term.lam (multiSubst_congr ?_ _)
    intro n; cases n with
    | zero => simp [liftSubst]
    | succ k =>
      by_cases h : k < c
      · have h1 : k + 1 < c + 1 := by omega
        simp only [h, h1, ↓reduceIte, liftSubst]
      · have h1 : ¬ k + 1 < c + 1 := by omega
        have h2 : k + 1 + d = k + d + 1 := by omega
        simp only [h, h1, h2, ↓reduceIte, liftSubst]
  | app _ _ ih₁ ih₂ => simp only [shift, multiSubst, ih₁, ih₂]
  | pair _ _ ih₁ ih₂ => simp only [shift, multiSubst, ih₁, ih₂]
  | fst _ ih => simp only [shift, multiSubst, ih]
  | snd _ ih => simp only [shift, multiSubst, ih]
  | inl _ ih => simp only [shift, multiSubst, ih]
  | inr _ ih => simp only [shift, multiSubst, ih]
  | case _ _ _ ihM ih₁ ih₂ =>
    have hstep : ∀ n, liftSubst σ (if n < c + 1 then n else n + d) =
        liftSubst (fun m ↦ σ (if m < c then m else m + d)) n := by
      intro n; cases n with
      | zero => simp [liftSubst]
      | succ k =>
        by_cases h : k < c
        · have h1 : k + 1 < c + 1 := by omega
          simp only [h, h1, ↓reduceIte, liftSubst]
        · have h1 : ¬ k + 1 < c + 1 := by omega
          have h2 : k + 1 + d = k + d + 1 := by omega
          simp only [h, h1, h2, ↓reduceIte, liftSubst]
    simp only [shift, multiSubst, ihM, ih₁, ih₂]
    rw [multiSubst_congr hstep, multiSubst_congr hstep]

/-- Composition of two parallel substitutions on `STLCext` terms. -/
public theorem multiSubst_comp (τ σ : Nat → Term) (M : Term) :
    multiSubst τ (multiSubst σ M) = multiSubst (fun n ↦ multiSubst τ (σ n)) M := by
  induction M generalizing τ σ with
  | var _ => rfl
  | lam _ ih =>
    simp only [multiSubst, ih]
    refine congrArg Term.lam (multiSubst_congr ?_ _)
    intro n; cases n with
    | zero => rfl
    | succ k =>
      simp only [liftSubst]
      rw [multiSubst_shift, shift_multiSubst]
      exact multiSubst_congr (fun m ↦ by simp [liftSubst]) (σ k)
  | app _ _ ih₁ ih₂ => simp only [multiSubst, ih₁, ih₂]
  | pair _ _ ih₁ ih₂ => simp only [multiSubst, ih₁, ih₂]
  | fst _ ih => simp only [multiSubst, ih]
  | snd _ ih => simp only [multiSubst, ih]
  | inl _ ih => simp only [multiSubst, ih]
  | inr _ ih => simp only [multiSubst, ih]
  | case _ _ _ ihM ih₁ ih₂ =>
    have hstep : ∀ n, multiSubst (liftSubst τ) (liftSubst σ n) =
        liftSubst (fun m ↦ multiSubst τ (σ m)) n := by
      intro n; cases n with
      | zero => rfl
      | succ k =>
        simp only [liftSubst]
        rw [multiSubst_shift, shift_multiSubst]
        exact multiSubst_congr (fun m ↦ by simp [liftSubst]) (σ k)
    simp only [multiSubst, ihM, ih₁, ih₂]
    rw [multiSubst_congr hstep, multiSubst_congr hstep]

/-- Top-level `subst0` is a special case of `multiSubst`. -/
public theorem subst0_eq_multiSubst (M N : Term) :
    subst0 M N = multiSubst (consSubst N Term.var) M := by
  suffices ∀ (k : Nat) (N M : Term),
      subst k N M =
        multiSubst (fun n ↦ if n < k then .var n else if n = k then N else .var (n - 1)) M by
    rw [subst0, this 0 N M]
    refine multiSubst_congr ?_ M
    intro n; cases n <;> simp [consSubst]
  intro k N M
  induction M generalizing k N with
  | var _ => rfl
  | lam _ ih =>
    simp only [subst, multiSubst, ih]
    refine congrArg Term.lam (multiSubst_congr ?_ _)
    intro n; cases n with
    | zero => simp [liftSubst]
    | succ m =>
      simp only [liftSubst]
      by_cases hmk : m < k
      · have h1 : m + 1 < k + 1 := by omega
        have h0 : ¬ m < 0 := Nat.not_lt_zero _
        simp only [hmk, h1, h0, ↓reduceIte, shift]
      · by_cases hmeq : m = k
        · subst hmeq
          have h1 : ¬ m + 1 < m + 1 := Nat.lt_irrefl _
          simp only [hmk, h1, ↓reduceIte]
        · have h1 : ¬ m + 1 < k + 1 := by omega
          have h2 : m + 1 ≠ k + 1 := by omega
          have h0 : ¬ (m - 1) < 0 := Nat.not_lt_zero _
          simp only [hmk, hmeq, h1, h2, h0, ↓reduceIte, shift]
          congr 1; omega
  | app _ _ ih₁ ih₂ => simp only [subst, multiSubst, ih₁, ih₂]
  | pair _ _ ih₁ ih₂ => simp only [subst, multiSubst, ih₁, ih₂]
  | fst _ ih => simp only [subst, multiSubst, ih]
  | snd _ ih => simp only [subst, multiSubst, ih]
  | inl _ ih => simp only [subst, multiSubst, ih]
  | inr _ ih => simp only [subst, multiSubst, ih]
  | case _ _ _ ihM ih₁ ih₂ =>
    have hstep : ∀ n,
        (if n < k + 1 then Term.var n
          else if n = k + 1 then shift 1 0 N else Term.var (n - 1)) =
        liftSubst (fun m ↦ if m < k then .var m else if m = k then N else .var (m - 1)) n := by
      intro n; cases n with
      | zero => simp [liftSubst]
      | succ m =>
        simp only [liftSubst]
        by_cases hmk : m < k
        · have h1 : m + 1 < k + 1 := by omega
          have h0 : ¬ m < 0 := Nat.not_lt_zero _
          simp only [hmk, h1, h0, ↓reduceIte, shift]
        · by_cases hmeq : m = k
          · subst hmeq
            have h1 : ¬ m + 1 < m + 1 := Nat.lt_irrefl _
            simp only [hmk, h1, ↓reduceIte]
          · have h1 : ¬ m + 1 < k + 1 := by omega
            have h2 : m + 1 ≠ k + 1 := by omega
            have h0 : ¬ (m - 1) < 0 := Nat.not_lt_zero _
            simp only [hmk, hmeq, h1, h2, h0, ↓reduceIte, shift]
            congr 1; omega
    simp only [subst, multiSubst, ihM, ih₁, ih₂]
    rw [multiSubst_congr hstep, multiSubst_congr hstep]

/-- Applying `subst0` to a lifted parallel substitution prepends the argument to `σ`. -/
public theorem subst0_multiSubst_lift (σ : Nat → Term) (M N : Term) :
    subst0 (multiSubst (liftSubst σ) M) N = multiSubst (consSubst N σ) M := by
  rw [subst0_eq_multiSubst, multiSubst_comp]
  refine multiSubst_congr ?_ M
  intro n; cases n with
  | zero => rfl
  | succ k =>
    simp only [liftSubst, consSubst]
    rw [← subst0_eq_multiSubst, subst0, subst_shift_cancel]

/-! ### Operational Semantics (`main.tex:464-475, 797-823`) -/

/-- Full single-step reduction for `STLCext` (5 computational + 12 congruence rules,
Appendix D, `main.tex:800-823`). -/
public inductive Step : Term → Term → Prop where
  /-- `(λ M) N → M[N]`. -/
  | beta (M N : Term) : Step (.app (.lam M) N) (subst0 M N)
  /-- `fst (M, N) → M`. -/
  | fstPair (M N : Term) : Step (.fst (.pair M N)) M
  /-- `snd (M, N) → N`. -/
  | sndPair (M N : Term) : Step (.snd (.pair M N)) N
  /-- `case (inl V) N₁ N₂ → N₁[V]`. -/
  | caseInl (V N₁ N₂ : Term) : Step (.case (.inl V) N₁ N₂) (subst0 N₁ V)
  /-- `case (inr V) N₁ N₂ → N₂[V]`. -/
  | caseInr (V N₁ N₂ : Term) : Step (.case (.inr V) N₁ N₂) (subst0 N₂ V)
  /-- Left congruence for application. -/
  | appL {M M' : Term} (N : Term) : Step M M' → Step (.app M N) (.app M' N)
  /-- Right congruence for application. -/
  | appR (M : Term) {N N' : Term} : Step N N' → Step (.app M N) (.app M N')
  /-- Congruence under lambda abstraction. -/
  | lam {M M' : Term} : Step M M' → Step (.lam M) (.lam M')
  /-- Left congruence for pairs. -/
  | pairL {M M' : Term} (N : Term) : Step M M' → Step (.pair M N) (.pair M' N)
  /-- Right congruence for pairs. -/
  | pairR (M : Term) {N N' : Term} : Step N N' → Step (.pair M N) (.pair M N')
  /-- Congruence for `fst`. -/
  | fst {M M' : Term} : Step M M' → Step (.fst M) (.fst M')
  /-- Congruence for `snd`. -/
  | snd {M M' : Term} : Step M M' → Step (.snd M) (.snd M')
  /-- Congruence for `inl`. -/
  | inl {M M' : Term} : Step M M' → Step (.inl M) (.inl M')
  /-- Congruence for `inr`. -/
  | inr {M M' : Term} : Step M M' → Step (.inr M) (.inr M')
  /-- Scrutinee congruence for `case`. -/
  | caseM {M M' : Term} (N₁ N₂ : Term) : Step M M' → Step (.case M N₁ N₂) (.case M' N₁ N₂)
  /-- First-branch congruence for `case`. -/
  | caseN1 (M : Term) {N₁ N₁' : Term} (N₂ : Term) :
      Step N₁ N₁' → Step (.case M N₁ N₂) (.case M N₁' N₂)
  /-- Second-branch congruence for `case`. -/
  | caseN2 (M N₁ : Term) {N₂ N₂' : Term} :
      Step N₂ N₂' → Step (.case M N₁ N₂) (.case M N₁ N₂')

/-- Shifting preserves single-step reduction in `STLCext`. -/
public theorem step_shift {M M' : Term} (d c : Nat) (h : Step M M') :
    Step (shift d c M) (shift d c M') := by
  induction h generalizing c with
  | beta M N =>
    simp only [shift, subst0]
    rw [shift_subst_ge (Nat.zero_le c)]
    exact .beta _ _
  | fstPair _ _ => exact .fstPair _ _
  | sndPair _ _ => exact .sndPair _ _
  | caseInl V N₁ N₂ =>
    simp only [shift, subst0]
    rw [shift_subst_ge (Nat.zero_le c)]
    exact .caseInl _ _ _
  | caseInr V N₁ N₂ =>
    simp only [shift, subst0]
    rw [shift_subst_ge (Nat.zero_le c)]
    exact .caseInr _ _ _
  | appL _ _ ih => exact .appL _ (ih c)
  | appR _ _ ih => exact .appR _ (ih c)
  | lam _ ih => exact .lam (ih (c + 1))
  | pairL _ _ ih => exact .pairL _ (ih c)
  | pairR _ _ ih => exact .pairR _ (ih c)
  | fst _ ih => exact .fst (ih c)
  | snd _ ih => exact .snd (ih c)
  | inl _ ih => exact .inl (ih c)
  | inr _ ih => exact .inr (ih c)
  | caseM _ _ _ ih => exact .caseM _ _ (ih c)
  | caseN1 _ _ _ ih => exact .caseN1 _ _ (ih (c + 1))
  | caseN2 _ _ _ ih => exact .caseN2 _ _ (ih (c + 1))

/-- Substitution preserves single-step reduction in the target term. -/
public theorem step_subst {M M' : Term} (k : Nat) (N : Term) (h : Step M M') :
    Step (subst k N M) (subst k N M') := by
  induction h generalizing k N with
  | beta A B =>
    simp only [subst, subst0]
    have hcomp := subst_subst_gen 0 k A B N
    simp only [Nat.zero_add] at hcomp
    rw [hcomp]
    exact .beta _ _
  | fstPair _ _ => exact .fstPair _ _
  | sndPair _ _ => exact .sndPair _ _
  | caseInl V N₁ N₂ =>
    simp only [subst, subst0]
    have hcomp := subst_subst_gen 0 k N₁ V N
    simp only [Nat.zero_add] at hcomp
    rw [hcomp]
    exact .caseInl _ _ _
  | caseInr V N₁ N₂ =>
    simp only [subst, subst0]
    have hcomp := subst_subst_gen 0 k N₂ V N
    simp only [Nat.zero_add] at hcomp
    rw [hcomp]
    exact .caseInr _ _ _
  | appL _ _ ih => exact .appL _ (ih k N)
  | appR _ _ ih => exact .appR _ (ih k N)
  | lam _ ih => exact .lam (ih (k + 1) (shift 1 0 N))
  | pairL _ _ ih => exact .pairL _ (ih k N)
  | pairR _ _ ih => exact .pairR _ (ih k N)
  | fst _ ih => exact .fst (ih k N)
  | snd _ ih => exact .snd (ih k N)
  | inl _ ih => exact .inl (ih k N)
  | inr _ ih => exact .inr (ih k N)
  | caseM _ _ _ ih => exact .caseM _ _ (ih k N)
  | caseN1 _ _ _ ih => exact .caseN1 _ _ (ih (k + 1) (shift 1 0 N))
  | caseN2 _ _ _ ih => exact .caseN2 _ _ (ih (k + 1) (shift 1 0 N))

/-! ### Typing Rules, Subject Reduction, and Progress (`main.tex:446-462, 555-566, 768-795`) -/

/-- Typing judgment `Γ ⊢ M : A` for `STLCext` (Appendix C, `main.tex:771-795`). -/
public inductive HasType : List Ty → Term → Ty → Prop where
  /-- Variable typing rule. -/
  | var {Γ : List Ty} {n : Nat} {A : Ty} : Γ[n]? = some A → HasType Γ (.var n) A
  /-- Lambda abstraction typing rule. -/
  | lam {Γ : List Ty} {M : Term} {A B : Ty} :
      HasType (A :: Γ) M B → HasType Γ (.lam M) (.arr A B)
  /-- Application typing rule. -/
  | app {Γ : List Ty} {M N : Term} {A B : Ty} :
      HasType Γ M (.arr A B) → HasType Γ N A → HasType Γ (.app M N) B
  /-- Pair typing rule. -/
  | pair {Γ : List Ty} {M N : Term} {A B : Ty} :
      HasType Γ M A → HasType Γ N B → HasType Γ (.pair M N) (.prod A B)
  /-- First projection typing rule. -/
  | fst {Γ : List Ty} {M : Term} {A B : Ty} :
      HasType Γ M (.prod A B) → HasType Γ (.fst M) A
  /-- Second projection typing rule. -/
  | snd {Γ : List Ty} {M : Term} {A B : Ty} :
      HasType Γ M (.prod A B) → HasType Γ (.snd M) B
  /-- Left injection typing rule. -/
  | inl {Γ : List Ty} {M : Term} {A B : Ty} :
      HasType Γ M A → HasType Γ (.inl M) (.sum A B)
  /-- Right injection typing rule. -/
  | inr {Γ : List Ty} {M : Term} {A B : Ty} :
      HasType Γ M B → HasType Γ (.inr M) (.sum A B)
  /-- Case analysis typing rule. -/
  | case {Γ : List Ty} {M N₁ N₂ : Term} {A B C : Ty} :
      HasType Γ M (.sum A B) → HasType (A :: Γ) N₁ C → HasType (B :: Γ) N₂ C →
      HasType Γ (.case M N₁ N₂) C

private lemma getElem?_append_insert {α : Type*} (Γ₁ Δ Γ₂ : List α) (n : Nat) :
    (Γ₁ ++ Δ ++ Γ₂)[if n < Γ₁.length then n else n + Δ.length]? = (Γ₁ ++ Γ₂)[n]? := by
  by_cases h : n < Γ₁.length
  · simp only [h, ↓reduceIte, List.append_assoc]
    rw [List.getElem?_append_left h, List.getElem?_append_left h]
  · simp only [h, ↓reduceIte, List.append_assoc]
    have h1 : Γ₁.length ≤ n := Nat.le_of_not_lt h
    have h2 : Γ₁.length ≤ n + Δ.length := by omega
    rw [List.getElem?_append_right h2, List.getElem?_append_right h1]
    have h3 : Δ.length ≤ n + Δ.length - Γ₁.length := by omega
    rw [List.getElem?_append_right h3]
    congr 1; omega

/-- Weakening under de Bruijn shifting for `STLCext`. -/
public theorem hasType_shift_gen {Γ₁ Δ Γ₂ : List Ty} {M : Term} {A : Ty}
    (h : HasType (Γ₁ ++ Γ₂) M A) :
    HasType (Γ₁ ++ Δ ++ Γ₂) (shift Δ.length Γ₁.length M) A := by
  generalize hctx : Γ₁ ++ Γ₂ = Γ at h
  induction h generalizing Γ₁ Γ₂ with
  | var hget =>
    subst hctx
    refine HasType.var ?_
    rw [getElem?_append_insert]
    exact hget
  | lam _ ih =>
    subst hctx
    exact HasType.lam (ih (Γ₁ := _ :: Γ₁) (Γ₂ := Γ₂) rfl)
  | app _ _ ihM ihN => exact HasType.app (ihM hctx) (ihN hctx)
  | pair _ _ ihM ihN => exact HasType.pair (ihM hctx) (ihN hctx)
  | fst _ ih => exact HasType.fst (ih hctx)
  | snd _ ih => exact HasType.snd (ih hctx)
  | inl _ ih => exact HasType.inl (ih hctx)
  | inr _ ih => exact HasType.inr (ih hctx)
  | case _ _ _ ihM ih₁ ih₂ =>
    subst hctx
    exact HasType.case (ihM rfl)
      (ih₁ (Γ₁ := _ :: Γ₁) (Γ₂ := Γ₂) rfl)
      (ih₂ (Γ₁ := _ :: Γ₁) (Γ₂ := Γ₂) rfl)

/-- Single-binder weakening for `STLCext`. -/
public theorem hasType_weaken {Γ : List Ty} {M : Term} {A B : Ty}
    (h : HasType Γ M A) : HasType (B :: Γ) (shift 1 0 M) A :=
  hasType_shift_gen (Γ₁ := []) (Δ := [B]) (Γ₂ := Γ) h

/-- Generalized typing substitution lemma for `STLCext`. -/
public theorem hasType_subst_gen {Γ₁ Γ₂ : List Ty} {M N : Term} {A B : Ty}
    (hM : HasType (Γ₁ ++ A :: Γ₂) M B) (hN : HasType (Γ₁ ++ Γ₂) N A) :
    HasType (Γ₁ ++ Γ₂) (subst Γ₁.length N M) B := by
  generalize hctx : Γ₁ ++ A :: Γ₂ = Γ at hM
  induction hM generalizing Γ₁ Γ₂ N with
  | @var Γ n B hget =>
    subst hctx
    simp only [subst]
    by_cases hlt : n < Γ₁.length
    · simp only [hlt, ↓reduceIte]
      refine HasType.var ?_
      rw [List.getElem?_append_left hlt] at hget ⊢
      exact hget
    · by_cases heq : n = Γ₁.length
      · subst heq
        simp only [hlt, ↓reduceIte]
        rw [List.getElem?_append_right (Nat.le_refl _)] at hget
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        exact hN
      · simp only [hlt, heq, ↓reduceIte]
        refine HasType.var ?_
        have hle1 : Γ₁.length ≤ n := by omega
        have hle2 : Γ₁.length ≤ n - 1 := by omega
        rw [List.getElem?_append_right hle1] at hget
        rw [List.getElem?_append_right hle2]
        have hsub : n - Γ₁.length = (n - 1 - Γ₁.length) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ] at hget
        exact hget
  | lam _ ih =>
    subst hctx
    exact HasType.lam (ih (Γ₁ := _ :: Γ₁) (Γ₂ := Γ₂) (hasType_weaken hN) rfl)
  | app _ _ ihM ihN => exact HasType.app (ihM hN hctx) (ihN hN hctx)
  | pair _ _ ihM ihN => exact HasType.pair (ihM hN hctx) (ihN hN hctx)
  | fst _ ih => exact HasType.fst (ih hN hctx)
  | snd _ ih => exact HasType.snd (ih hN hctx)
  | inl _ ih => exact HasType.inl (ih hN hctx)
  | inr _ ih => exact HasType.inr (ih hN hctx)
  | case _ _ _ ihM ih₁ ih₂ =>
    subst hctx
    exact HasType.case (ihM hN rfl)
      (ih₁ (Γ₁ := _ :: Γ₁) (Γ₂ := Γ₂) (hasType_weaken hN) rfl)
      (ih₂ (Γ₁ := _ :: Γ₁) (Γ₂ := Γ₂) (hasType_weaken hN) rfl)

/-- Single-variable typing substitution lemma for `STLCext`. -/
public theorem hasType_subst {Γ : List Ty} {M N : Term} {A B : Ty}
    (hM : HasType (A :: Γ) M B) (hN : HasType Γ N A) :
    HasType Γ (subst0 M N) B :=
  hasType_subst_gen (Γ₁ := []) (Γ₂ := Γ) hM hN

/-- Subject reduction (type preservation) for `STLCext`. -/
public theorem subject_reduction {Γ : List Ty} {M N : Term} {A : Ty}
    (ht : HasType Γ M A) (hstep : Step M N) : HasType Γ N A := by
  induction hstep generalizing Γ A with
  | beta _ _ =>
    cases ht with
    | app hlam hN =>
      cases hlam with
      | lam hbody => exact hasType_subst hbody hN
  | fstPair _ _ =>
    cases ht with
    | fst hp =>
      cases hp with
      | pair hM _ => exact hM
  | sndPair _ _ =>
    cases ht with
    | snd hp =>
      cases hp with
      | pair _ hN => exact hN
  | caseInl _ _ _ =>
    cases ht with
    | case hM h₁ _ =>
      cases hM with
      | inl hV => exact hasType_subst h₁ hV
  | caseInr _ _ _ =>
    cases ht with
    | case hM _ h₂ =>
      cases hM with
      | inr hV => exact hasType_subst h₂ hV
  | appL _ _ ih => cases ht with | app hM hN => exact .app (ih hM) hN
  | appR _ _ ih => cases ht with | app hM hN => exact .app hM (ih hN)
  | lam _ ih => cases ht with | lam hM => exact .lam (ih hM)
  | pairL _ _ ih => cases ht with | pair hM hN => exact .pair (ih hM) hN
  | pairR _ _ ih => cases ht with | pair hM hN => exact .pair hM (ih hN)
  | fst _ ih => cases ht with | fst hM => exact .fst (ih hM)
  | snd _ ih => cases ht with | snd hM => exact .snd (ih hM)
  | inl _ ih => cases ht with | inl hM => exact .inl (ih hM)
  | inr _ ih => cases ht with | inr hM => exact .inr (ih hM)
  | caseM _ _ _ ih => cases ht with | case hM h₁ h₂ => exact .case (ih hM) h₁ h₂
  | caseN1 _ _ _ ih => cases ht with | case hM h₁ h₂ => exact .case hM (ih h₁) h₂
  | caseN2 _ _ _ ih => cases ht with | case hM h₁ h₂ => exact .case hM h₁ (ih h₂)

/-- Values in `STLCext`: lambda abstractions, pairs of values, and injections of values
(`main.tex:563`). -/
@[expose] public def IsValue : Term → Prop
  | .lam _ => True
  | .pair M N => IsValue M ∧ IsValue N
  | .inl M => IsValue M
  | .inr M => IsValue M
  | _ => False

/-- Progress theorem for `STLCext` (`progress`, `main.tex:559-561`): every closed well-typed
term is either a value or can take a reduction step. -/
public theorem progress {M : Term} {A : Ty} (ht : HasType [] M A) :
    IsValue M ∨ ∃ N, Step M N := by
  generalize hctx : ([] : List Ty) = Γ at ht
  induction ht with
  | var hget =>
    subst hctx
    simp at hget
  | lam _ _ => exact Or.inl trivial
  | app hM _ ihM _ =>
    rcases ihM hctx with hval | ⟨M', hstep⟩
    · subst hctx
      cases hM with
      | lam _ => exact Or.inr ⟨_, .beta _ _⟩
      | var hget => simp at hget
      | app _ _ => exact False.elim hval
      | fst _ => exact False.elim hval
      | snd _ => exact False.elim hval
      | case _ _ _ => exact False.elim hval
    · exact Or.inr ⟨_, .appL _ hstep⟩
  | pair _ _ ihM ihN =>
    rcases ihM hctx with hvalM | ⟨M', hstepM⟩
    · rcases ihN hctx with hvalN | ⟨N', hstepN⟩
      · exact Or.inl ⟨hvalM, hvalN⟩
      · exact Or.inr ⟨_, .pairR _ hstepN⟩
    · exact Or.inr ⟨_, .pairL _ hstepM⟩
  | fst hM ihM =>
    rcases ihM hctx with hval | ⟨M', hstep⟩
    · subst hctx
      cases hM with
      | pair _ _ => exact Or.inr ⟨_, .fstPair _ _⟩
      | var hget => simp at hget
      | app _ _ => exact False.elim hval
      | fst _ => exact False.elim hval
      | snd _ => exact False.elim hval
      | case _ _ _ => exact False.elim hval
    · exact Or.inr ⟨_, .fst hstep⟩
  | snd hM ihM =>
    rcases ihM hctx with hval | ⟨M', hstep⟩
    · subst hctx
      cases hM with
      | pair _ _ => exact Or.inr ⟨_, .sndPair _ _⟩
      | var hget => simp at hget
      | app _ _ => exact False.elim hval
      | fst _ => exact False.elim hval
      | snd _ => exact False.elim hval
      | case _ _ _ => exact False.elim hval
    · exact Or.inr ⟨_, .snd hstep⟩
  | inl _ ihM =>
    rcases ihM hctx with hval | ⟨M', hstep⟩
    · exact Or.inl hval
    · exact Or.inr ⟨_, .inl hstep⟩
  | inr _ ihM =>
    rcases ihM hctx with hval | ⟨M', hstep⟩
    · exact Or.inl hval
    · exact Or.inr ⟨_, .inr hstep⟩
  | case hM _ _ ihM _ _ =>
    rcases ihM hctx with hval | ⟨M', hstep⟩
    · subst hctx
      cases hM with
      | inl _ => exact Or.inr ⟨_, .caseInl _ _ _⟩
      | inr _ => exact Or.inr ⟨_, .caseInr _ _ _⟩
      | var hget => simp at hget
      | app _ _ => exact False.elim hval
      | fst _ => exact False.elim hval
      | snd _ => exact False.elim hval
      | case _ _ _ => exact False.elim hval
    · exact Or.inr ⟨_, .caseM _ _ hstep⟩

end Papers.arxiv_2512_09280.STLCext
