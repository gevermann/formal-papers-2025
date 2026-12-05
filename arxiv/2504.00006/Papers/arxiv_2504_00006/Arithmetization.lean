module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Allen Alexander, "Self-graphing
   equations", arXiv:2504.00006 (v1), https://arxiv.org/abs/2504.00006v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.List
public import Mathlib.Logic.Godel.GodelBetaFunction

import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-Order Arithmetic Definability of Primitive Recursive Predicates

This module formalizes the arithmetization background used in Section 5 of Samuel Allen Alexander,
*Self-graphing equations* (`arXiv:2504.00006v1`), proving under standard Lean axioms that every
primitive recursive function and predicate over `ℕ` is definable by a formula in the first-order
language of Peano arithmetic `(0, 1, +, ·, =, ≤)`.

## Main declarations

- `NatTerm`, `NatTerm.eval`: syntax and semantics of first-order arithmetic terms over `ℕ`.
- `NatFormula`, `NatFormula.Holds`: syntax and semantics of first-order arithmetic formulas.
- `NatTerm.maxVar`, `NatFormula.maxVar`, `NatFormula.holds_congr`: upper bounds on variable
  indices and environment agreement theorems.
- `NatTerm.subst`, `NatFormula.subst`, `NatFormula.holds_subst`: capture-avoiding simultaneous
  term substitution into terms and formulas.
- `betaHoldsFormula`, `betaHoldsFormula_holds_iff`: arithmetic formula encoding Gödel's
  `β`-function via Euclidean division remainder.
- `exists_natFormula_of_primrec'`: arithmetic definability of all `k`-ary primitive recursive
  functions `Nat.Primrec'` by structural induction, using Gödel's `β`-function for primitive
  recursion.
- `exists_natFormula_of_primrec`, `exists_natFormula_of_primrecPred`,
  `exists_natFormula_of_primrecPred_vec`: arithmetic definability of unary primitive recursive
  functions and unary/`k`-ary primitive recursive predicates.

## Source correspondence

- `Alexander_ACMS2024.tex` (`arXiv:2504.00006v1`):
  - Section 5, lines 617–621 and 698–703: first-order arithmetic definability of primitive
    recursive relations and computations in `(0, 1, +, ·, =, ≤)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00006

/-! ### First-Order Arithmetic Terms and Formulas -/

/-- First-order arithmetic terms over `ℕ` built from variables, numerals, addition, and
multiplication. -/
inductive NatTerm where
  | var (v : ℕ)
  | const (n : ℕ)
  | add (t₁ t₂ : NatTerm)
  | mul (t₁ t₂ : NatTerm)
  deriving DecidableEq, Repr

/-- Evaluation of a `NatTerm` in a variable assignment `env : ℕ → ℕ`. -/
def NatTerm.eval (env : ℕ → ℕ) : NatTerm → ℕ
  | .var v => env v
  | .const n => n
  | .add t₁ t₂ => t₁.eval env + t₂.eval env
  | .mul t₁ t₂ => t₁.eval env * t₂.eval env

@[simp]
theorem NatTerm.eval_var (env : ℕ → ℕ) (v : ℕ) :
    (NatTerm.var v).eval env = env v := by
  simp [NatTerm.eval]

@[simp]
theorem NatTerm.eval_const (env : ℕ → ℕ) (n : ℕ) :
    (NatTerm.const n).eval env = n := by
  simp [NatTerm.eval]

@[simp]
theorem NatTerm.eval_add (env : ℕ → ℕ) (t₁ t₂ : NatTerm) :
    (NatTerm.add t₁ t₂).eval env = t₁.eval env + t₂.eval env := by
  simp [NatTerm.eval]

@[simp]
theorem NatTerm.eval_mul (env : ℕ → ℕ) (t₁ t₂ : NatTerm) :
    (NatTerm.mul t₁ t₂).eval env = t₁.eval env * t₂.eval env := by
  simp [NatTerm.eval]

/-- First-order arithmetic formulas over `ℕ` with equality, order, propositional connectives, and
unbounded existential and universal quantifiers. -/
inductive NatFormula where
  | eq (t₁ t₂ : NatTerm)
  | le (t₁ t₂ : NatTerm)
  | not (φ : NatFormula)
  | and (φ ψ : NatFormula)
  | or (φ ψ : NatFormula)
  | ex (v : ℕ) (φ : NatFormula)
  | all (v : ℕ) (φ : NatFormula)
  deriving DecidableEq, Repr

/-- Tarskian satisfaction of a `NatFormula` in a variable assignment `env : ℕ → ℕ`. -/
def NatFormula.Holds (env : ℕ → ℕ) : NatFormula → Prop
  | .eq t₁ t₂ => t₁.eval env = t₂.eval env
  | .le t₁ t₂ => t₁.eval env ≤ t₂.eval env
  | .not φ => ¬ φ.Holds env
  | .and φ ψ => φ.Holds env ∧ ψ.Holds env
  | .or φ ψ => φ.Holds env ∨ ψ.Holds env
  | .ex v φ => ∃ x : ℕ, φ.Holds (Function.update env v x)
  | .all v φ => ∀ x : ℕ, φ.Holds (Function.update env v x)

@[simp]
theorem NatFormula.holds_eq (env : ℕ → ℕ) (t₁ t₂ : NatTerm) :
    (NatFormula.eq t₁ t₂).Holds env ↔ t₁.eval env = t₂.eval env := by
  simp [NatFormula.Holds]

@[simp]
theorem NatFormula.holds_le (env : ℕ → ℕ) (t₁ t₂ : NatTerm) :
    (NatFormula.le t₁ t₂).Holds env ↔ t₁.eval env ≤ t₂.eval env := by
  simp [NatFormula.Holds]

@[simp]
theorem NatFormula.holds_not (env : ℕ → ℕ) (φ : NatFormula) :
    (NatFormula.not φ).Holds env ↔ ¬ φ.Holds env := by
  simp [NatFormula.Holds]

@[simp]
theorem NatFormula.holds_and (env : ℕ → ℕ) (φ ψ : NatFormula) :
    (NatFormula.and φ ψ).Holds env ↔ φ.Holds env ∧ ψ.Holds env := by
  simp [NatFormula.Holds]

@[simp]
theorem NatFormula.holds_or (env : ℕ → ℕ) (φ ψ : NatFormula) :
    (NatFormula.or φ ψ).Holds env ↔ φ.Holds env ∨ ψ.Holds env := by
  simp [NatFormula.Holds]

@[simp]
theorem NatFormula.holds_ex (env : ℕ → ℕ) (v : ℕ) (φ : NatFormula) :
    (NatFormula.ex v φ).Holds env ↔ ∃ x : ℕ, φ.Holds (Function.update env v x) := by
  simp [NatFormula.Holds]

@[simp]
theorem NatFormula.holds_all (env : ℕ → ℕ) (v : ℕ) (φ : NatFormula) :
    (NatFormula.all v φ).Holds env ↔ ∀ x : ℕ, φ.Holds (Function.update env v x) := by
  simp [NatFormula.Holds]

/-! ### Variable Bounds and Capture-Avoiding Substitution -/

/-- An upper bound on all variable indices occurring in a `NatTerm`. -/
def NatTerm.maxVar : NatTerm → ℕ
  | .var v => v
  | .const _ => 0
  | .add t₁ t₂ => max t₁.maxVar t₂.maxVar
  | .mul t₁ t₂ => max t₁.maxVar t₂.maxVar

@[simp]
theorem NatTerm.maxVar_var (v : ℕ) : (NatTerm.var v).maxVar = v := by
  simp [NatTerm.maxVar]

@[simp]
theorem NatTerm.maxVar_const (n : ℕ) : (NatTerm.const n).maxVar = 0 := by
  simp [NatTerm.maxVar]

@[simp]
theorem NatTerm.maxVar_add (t₁ t₂ : NatTerm) :
    (NatTerm.add t₁ t₂).maxVar = max t₁.maxVar t₂.maxVar := by
  simp [NatTerm.maxVar]

@[simp]
theorem NatTerm.maxVar_mul (t₁ t₂ : NatTerm) :
    (NatTerm.mul t₁ t₂).maxVar = max t₁.maxVar t₂.maxVar := by
  simp [NatTerm.maxVar]

/-- Term evaluation depends only on variable assignments up to `t.maxVar`. -/
theorem NatTerm.eval_congr {env₁ env₂ : ℕ → ℕ} (t : NatTerm)
    (h : ∀ v ≤ t.maxVar, env₁ v = env₂ v) : t.eval env₁ = t.eval env₂ := by
  induction t with
  | var v => exact h v (le_refl v)
  | const _ => rfl
  | add t₁ t₂ ih₁ ih₂ =>
      simp only [eval_add]
      rw [ih₁ fun v hv ↦ h v (le_trans hv (le_max_left _ _)),
        ih₂ fun v hv ↦ h v (le_trans hv (le_max_right _ _))]
  | mul t₁ t₂ ih₁ ih₂ =>
      simp only [eval_mul]
      rw [ih₁ fun v hv ↦ h v (le_trans hv (le_max_left _ _)),
        ih₂ fun v hv ↦ h v (le_trans hv (le_max_right _ _))]

/-- An upper bound on all variable indices (free or bound) occurring in a `NatFormula`. -/
def NatFormula.maxVar : NatFormula → ℕ
  | .eq t₁ t₂ => max t₁.maxVar t₂.maxVar
  | .le t₁ t₂ => max t₁.maxVar t₂.maxVar
  | .not φ => φ.maxVar
  | .and φ ψ => max φ.maxVar ψ.maxVar
  | .or φ ψ => max φ.maxVar ψ.maxVar
  | .ex v φ => max v φ.maxVar
  | .all v φ => max v φ.maxVar

@[simp]
theorem NatFormula.maxVar_eq (t₁ t₂ : NatTerm) :
    (NatFormula.eq t₁ t₂).maxVar = max t₁.maxVar t₂.maxVar := by
  simp [NatFormula.maxVar]

@[simp]
theorem NatFormula.maxVar_le (t₁ t₂ : NatTerm) :
    (NatFormula.le t₁ t₂).maxVar = max t₁.maxVar t₂.maxVar := by
  simp [NatFormula.maxVar]

@[simp]
theorem NatFormula.maxVar_not (φ : NatFormula) :
    (NatFormula.not φ).maxVar = φ.maxVar := by
  simp [NatFormula.maxVar]

@[simp]
theorem NatFormula.maxVar_and (φ ψ : NatFormula) :
    (NatFormula.and φ ψ).maxVar = max φ.maxVar ψ.maxVar := by
  simp [NatFormula.maxVar]

@[simp]
theorem NatFormula.maxVar_or (φ ψ : NatFormula) :
    (NatFormula.or φ ψ).maxVar = max φ.maxVar ψ.maxVar := by
  simp [NatFormula.maxVar]

@[simp]
theorem NatFormula.maxVar_ex (v : ℕ) (φ : NatFormula) :
    (NatFormula.ex v φ).maxVar = max v φ.maxVar := by
  simp [NatFormula.maxVar]

@[simp]
theorem NatFormula.maxVar_all (v : ℕ) (φ : NatFormula) :
    (NatFormula.all v φ).maxVar = max v φ.maxVar := by
  simp [NatFormula.maxVar]

/-- Formula satisfaction depends only on variable assignments up to `φ.maxVar`. -/
theorem NatFormula.holds_congr {env₁ env₂ : ℕ → ℕ} (φ : NatFormula)
    (h : ∀ v ≤ φ.maxVar, env₁ v = env₂ v) : φ.Holds env₁ ↔ φ.Holds env₂ := by
  induction φ generalizing env₁ env₂ with
  | eq t₁ t₂ =>
      simp only [holds_eq]
      rw [t₁.eval_congr fun v hv ↦ h v (le_trans hv (le_max_left _ _)),
        t₂.eval_congr fun v hv ↦ h v (le_trans hv (le_max_right _ _))]
  | le t₁ t₂ =>
      simp only [holds_le]
      rw [t₁.eval_congr fun v hv ↦ h v (le_trans hv (le_max_left _ _)),
        t₂.eval_congr fun v hv ↦ h v (le_trans hv (le_max_right _ _))]
  | not φ ih =>
      simp only [holds_not]
      exact not_congr (ih h)
  | and φ ψ ih₁ ih₂ =>
      simp only [holds_and]
      exact and_congr (ih₁ fun v hv ↦ h v (le_trans hv (le_max_left _ _)))
        (ih₂ fun v hv ↦ h v (le_trans hv (le_max_right _ _)))
  | or φ ψ ih₁ ih₂ =>
      simp only [holds_or]
      exact or_congr (ih₁ fun v hv ↦ h v (le_trans hv (le_max_left _ _)))
        (ih₂ fun v hv ↦ h v (le_trans hv (le_max_right _ _)))
  | ex v φ ih =>
      simp only [holds_ex]
      refine exists_congr fun x ↦ ih fun u hu ↦ ?_
      by_cases huv : u = v
      · subst huv
        simp
      · simp [Function.update_of_ne huv, h u (le_trans hu (le_max_right _ _))]
  | all v φ ih =>
      simp only [holds_all]
      refine forall_congr' fun x ↦ ih fun u hu ↦ ?_
      by_cases huv : u = v
      · subst huv
        simp
      · simp [Function.update_of_ne huv, h u (le_trans hu (le_max_right _ _))]

/-- Simultaneous substitution of terms `σ : ℕ → NatTerm` for variables in a `NatTerm`. -/
def NatTerm.subst (σ : ℕ → NatTerm) : NatTerm → NatTerm
  | .var v => σ v
  | .const n => .const n
  | .add t₁ t₂ => .add (t₁.subst σ) (t₂.subst σ)
  | .mul t₁ t₂ => .mul (t₁.subst σ) (t₂.subst σ)

/-- Semantic evaluation of a substituted term `t.subst σ`. -/
theorem NatTerm.eval_subst (env : ℕ → ℕ) (σ : ℕ → NatTerm) (t : NatTerm) :
    (t.subst σ).eval env = t.eval (fun v ↦ (σ v).eval env) := by
  induction t with
  | var _ => rfl
  | const _ => rfl
  | add t₁ t₂ ih₁ ih₂ => simp [NatTerm.subst, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [NatTerm.subst, ih₁, ih₂]

private def supUpTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n + 1 => max (supUpTo f n) (f (n + 1))

private lemma le_supUpTo (f : ℕ → ℕ) {u n : ℕ} (hu : u ≤ n) : f u ≤ supUpTo f n := by
  induction n with
  | zero =>
      cases Nat.eq_zero_of_le_zero hu
      exact le_refl _
  | succ n ih =>
      rcases Nat.of_le_succ hu with hun | rfl
      · exact le_trans (ih hun) (le_max_left _ _)
      · exact le_max_right _ _

private def freshForSubst (σ : ℕ → NatTerm) (φ : NatFormula) : ℕ :=
  supUpTo (fun u ↦ (σ u).maxVar) φ.maxVar + 1

private lemma maxVar_lt_freshForSubst (σ : ℕ → NatTerm) (φ : NatFormula) {u : ℕ}
    (hu : u ≤ φ.maxVar) : (σ u).maxVar < freshForSubst σ φ :=
  Nat.lt_succ_of_le (le_supUpTo (fun w ↦ (σ w).maxVar) hu)

/-- Capture-avoiding simultaneous substitution of terms `σ : ℕ → NatTerm` into a `NatFormula`,
renaming bound variables above the maximum variable appearing in `σ` on `[0, φ.maxVar]`. -/
def NatFormula.subst (σ : ℕ → NatTerm) : NatFormula → NatFormula
  | .eq t₁ t₂ => .eq (t₁.subst σ) (t₂.subst σ)
  | .le t₁ t₂ => .le (t₁.subst σ) (t₂.subst σ)
  | .not φ => .not (φ.subst σ)
  | .and φ ψ => .and (φ.subst σ) (ψ.subst σ)
  | .or φ ψ => .or (φ.subst σ) (ψ.subst σ)
  | .ex v φ =>
      let v' := freshForSubst σ φ
      .ex v' (φ.subst (Function.update σ v (.var v')))
  | .all v φ =>
      let v' := freshForSubst σ φ
      .all v' (φ.subst (Function.update σ v (.var v')))

/-- Substitution lemma: `(φ.subst σ).Holds env ↔ φ.Holds (fun v ↦ (σ v).eval env)`. -/
theorem NatFormula.holds_subst (env : ℕ → ℕ) (σ : ℕ → NatTerm) (φ : NatFormula) :
    (φ.subst σ).Holds env ↔ φ.Holds (fun v ↦ (σ v).eval env) := by
  induction φ generalizing env σ with
  | eq t₁ t₂ =>
      simp [NatFormula.subst, NatTerm.eval_subst]
  | le t₁ t₂ =>
      simp [NatFormula.subst, NatTerm.eval_subst]
  | not φ ih =>
      simp only [NatFormula.subst, holds_not]
      exact not_congr (ih env σ)
  | and φ ψ ih₁ ih₂ =>
      simp only [NatFormula.subst, holds_and]
      exact and_congr (ih₁ env σ) (ih₂ env σ)
  | or φ ψ ih₁ ih₂ =>
      simp only [NatFormula.subst, holds_or]
      exact or_congr (ih₁ env σ) (ih₂ env σ)
  | ex v φ ih =>
      simp only [NatFormula.subst, holds_ex]
      refine exists_congr fun x ↦ ?_
      rw [ih (Function.update env (freshForSubst σ φ) x)
        (Function.update σ v (.var (freshForSubst σ φ)))]
      refine φ.holds_congr fun u hu ↦ ?_
      by_cases huv : u = v
      · subst huv
        simp
      · have hlt : (σ u).maxVar < freshForSubst σ φ := maxVar_lt_freshForSubst σ φ hu
        simp only [Function.update_of_ne huv]
        exact (σ u).eval_congr fun w hw ↦
          Function.update_of_ne (Nat.ne_of_lt (lt_of_le_of_lt hw hlt)) _ _
  | all v φ ih =>
      simp only [NatFormula.subst, holds_all]
      refine forall_congr' fun x ↦ ?_
      rw [ih (Function.update env (freshForSubst σ φ) x)
        (Function.update σ v (.var (freshForSubst σ φ)))]
      refine φ.holds_congr fun u hu ↦ ?_
      by_cases huv : u = v
      · subst huv
        simp
      · have hlt : (σ u).maxVar < freshForSubst σ φ := maxVar_lt_freshForSubst σ φ hu
        simp only [Function.update_of_ne huv]
        exact (σ u).eval_congr fun w hw ↦
          Function.update_of_ne (Nat.ne_of_lt (lt_of_le_of_lt hw hlt)) _ _

/-! ### Arithmetization of Gödel's `β`-Function -/

/-- First-order arithmetic formula expressing `c % ((i + 1) * d + 1) = z` via Euclidean division
`∃ q r, c = q * ((i + 1) * d + 1) + r ∧ r + 1 ≤ (i + 1) * d + 1 ∧ r = z` with fresh bound
variables `q, r`. -/
def betaHoldsFormula (c d i z : NatTerm) : NatFormula :=
  let M := max (max c.maxVar d.maxVar) (max i.maxVar z.maxVar)
  let q := M + 1
  let r := M + 2
  let denom := NatTerm.add (NatTerm.mul (NatTerm.add i (NatTerm.const 1)) d) (NatTerm.const 1)
  .ex q (.ex r (.and (.eq c (.add (.mul (.var q) denom) (.var r)))
    (.and (.le (.add (.var r) (.const 1)) denom) (.eq (.var r) z))))

/-- `betaHoldsFormula c d i z` holds in `env` if and only if
`c.eval env % ((i.eval env + 1) * d.eval env + 1) = z.eval env`. -/
theorem betaHoldsFormula_holds_iff (c d i z : NatTerm) (env : ℕ → ℕ) :
    (betaHoldsFormula c d i z).Holds env ↔
      c.eval env % ((i.eval env + 1) * d.eval env + 1) = z.eval env := by
  let M := max (max c.maxVar d.maxVar) (max i.maxVar z.maxVar)
  let q := M + 1
  let r := M + 2
  have hqr : q ≠ r := by omega
  have hcM : c.maxVar ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hdM : d.maxVar ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hiM : i.maxVar ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hzM : z.maxVar ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have heval (xq xr : ℕ) :
      let env' := Function.update (Function.update env q xq) r xr
      c.eval env' = c.eval env ∧ d.eval env' = d.eval env ∧
        i.eval env' = i.eval env ∧ z.eval env' = z.eval env := by
    intro env'
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine c.eval_congr fun v hv ↦ ?_
      have hvr : v ≠ r := by omega
      have hvq : v ≠ q := by omega
      simp [env', Function.update_of_ne hvr, Function.update_of_ne hvq]
    · refine d.eval_congr fun v hv ↦ ?_
      have hvr : v ≠ r := by omega
      have hvq : v ≠ q := by omega
      simp [env', Function.update_of_ne hvr, Function.update_of_ne hvq]
    · refine i.eval_congr fun v hv ↦ ?_
      have hvr : v ≠ r := by omega
      have hvq : v ≠ q := by omega
      simp [env', Function.update_of_ne hvr, Function.update_of_ne hvq]
    · refine z.eval_congr fun v hv ↦ ?_
      have hvr : v ≠ r := by omega
      have hvq : v ≠ q := by omega
      simp [env', Function.update_of_ne hvr, Function.update_of_ne hvq]
  simp only [betaHoldsFormula, NatFormula.holds_ex, NatFormula.holds_and, NatFormula.holds_eq,
    NatFormula.holds_le, NatTerm.eval_add, NatTerm.eval_mul, NatTerm.eval_var, NatTerm.eval_const,
    Function.update_self]
  dsimp only [q, r, M] at heval
  constructor
  · rintro ⟨xq, xr, hdiv, hlt, hr⟩
    obtain ⟨hc, hd, hi, hz⟩ := heval xq xr
    rw [hc] at hdiv
    rw [hd, hi] at hdiv hlt
    rw [hz] at hr
    subst hr
    rw [hdiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_of_succ_le hlt)]
  · intro hmod
    let B := (i.eval env + 1) * d.eval env + 1
    refine ⟨c.eval env / B, z.eval env, ?_⟩
    obtain ⟨hc, hd, hi, hz⟩ := heval (c.eval env / B) (z.eval env)
    rw [hc, hd, hi, hz]
    refine ⟨?_, ?_, rfl⟩
    · rw [Function.update_of_ne (by omega), Function.update_self, ← hmod, Nat.mul_comm,
        Nat.div_add_mod]
    · rw [← hmod]
      exact Nat.succ_le_of_lt (Nat.mod_lt _ (Nat.succ_pos _))

/-- Equivalence between `betaHoldsFormula c d i z` and
`Nat.beta (Nat.pair (c.eval env) (d.eval env)) (i.eval env) = z.eval env`. -/
theorem betaHoldsFormula_holds_pair_iff (c d i z : NatTerm) (env : ℕ → ℕ) :
    (betaHoldsFormula c d i z).Holds env ↔
      Nat.beta (Nat.pair (c.eval env) (d.eval env)) (i.eval env) = z.eval env := by
  rw [betaHoldsFormula_holds_iff]
  simp [Nat.beta, Nat.unpair_pair]

/-! ### Arithmetic Definability of `Nat.Primrec'` and `PrimrecPred` -/

/-- Canonical variable assignment placing inputs `v[0], ..., v[k-1]` in variables `0, ..., k-1`,
the output `z` in variable `k`, and falling back to `env idx` for `idx > k`. -/
def vecEnv {k : ℕ} (env : ℕ → ℕ) (v : List.Vector ℕ k) (z : ℕ) (idx : ℕ) : ℕ :=
  if h : idx < k then v.get ⟨idx, h⟩ else if idx = k then z else env idx

@[simp]
theorem vecEnv_lt {k : ℕ} (env : ℕ → ℕ) (v : List.Vector ℕ k) (z : ℕ) {idx : ℕ} (h : idx < k) :
    vecEnv env v z idx = v.get ⟨idx, h⟩ := by
  simp [vecEnv, h]

@[simp]
theorem vecEnv_eq {k : ℕ} (env : ℕ → ℕ) (v : List.Vector ℕ k) (z : ℕ) :
    vecEnv env v z k = z := by
  simp [vecEnv]

@[simp]
theorem vecEnv_gt {k : ℕ} (env : ℕ → ℕ) (v : List.Vector ℕ k) (z : ℕ) {idx : ℕ} (h : k < idx) :
    vecEnv env v z idx = env idx := by
  have hlt : ¬ idx < k := Nat.not_lt_of_gt h
  have hne : idx ≠ k := Nat.ne_of_gt h
  simp [vecEnv, hlt, hne]

private def exVars (base : ℕ) : ℕ → NatFormula → NatFormula
  | 0, body => body
  | j + 1, body => .ex (base + j) (exVars base j body)

private def updateRange (env : ℕ → ℕ) (base : ℕ) : (j : ℕ) → (Fin j → ℕ) → (ℕ → ℕ)
  | 0, _ => env
  | j + 1, ws =>
      Function.update (updateRange env base j (fun i ↦ ws i.castSucc))
        (base + j) (ws (Fin.last j))

private lemma updateRange_update_of_ge (env : ℕ → ℕ) (base : ℕ) :
    ∀ (j : ℕ) (ws : Fin j → ℕ) {u : ℕ}, base + j ≤ u → ∀ (x : ℕ),
      updateRange (Function.update env u x) base j ws =
        Function.update (updateRange env base j ws) u x
  | 0, _, _, _, _ => rfl
  | j + 1, ws, u, hu, x => by
      have hne : base + j ≠ u := Nat.ne_of_lt (Nat.lt_of_succ_le hu)
      simp only [updateRange]
      rw [updateRange_update_of_ge env base j _ (le_trans (Nat.le_succ _) hu) x,
        Function.update_comm hne]

private lemma holds_exVars (env : ℕ → ℕ) (base : ℕ) :
    ∀ (j : ℕ) (body : NatFormula),
      (exVars base j body).Holds env ↔ ∃ ws : Fin j → ℕ, body.Holds (updateRange env base j ws)
  | 0, body => by
      simp only [exVars, updateRange]
      exact ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | j + 1, body => by
      simp only [exVars, NatFormula.holds_ex]
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨ws₀, hws₀⟩ := (holds_exVars (Function.update env (base + j) x) base j body).mp hx
        refine ⟨Fin.snoc ws₀ x, ?_⟩
        simp only [updateRange, Fin.snoc_castSucc, Fin.snoc_last]
        rwa [updateRange_update_of_ge env base j ws₀ (le_refl _) x] at hws₀
      · rintro ⟨ws, hws⟩
        refine ⟨ws (Fin.last j),
          (holds_exVars (Function.update env (base + j) (ws (Fin.last j))) base j body).mpr
            ⟨fun i ↦ ws i.castSucc, ?_⟩⟩
        rw [updateRange_update_of_ge env base j _ (le_refl _) (ws (Fin.last j))]
        exact hws

private lemma updateRange_add (env : ℕ → ℕ) (base : ℕ) :
    ∀ (j : ℕ) (ws : Fin j → ℕ) {idx : ℕ} (h : idx < j),
      updateRange env base j ws (base + idx) = ws ⟨idx, h⟩
  | 0, _, _, h => (Nat.not_lt_zero _ h).elim
  | j + 1, ws, idx, h => by
      simp only [updateRange]
      have hle : idx ≤ j := by omega
      rcases lt_or_eq_of_le hle with hlt | rfl
      · have hne : base + idx ≠ base + j := Nat.ne_of_lt (Nat.add_lt_add_left hlt base)
        rw [Function.update_of_ne hne, updateRange_add env base j _ hlt]
        rfl
      · rw [Function.update_self]
        rfl

private lemma updateRange_of_lt (env : ℕ → ℕ) (base : ℕ) :
    ∀ (j : ℕ) (ws : Fin j → ℕ) {u : ℕ}, u < base →
      updateRange env base j ws u = env u
  | 0, _, _, _ => rfl
  | j + 1, ws, u, hu => by
      have hne : u ≠ base + j := Nat.ne_of_lt (lt_of_lt_of_le hu (Nat.le_add_right base j))
      simp [updateRange, Function.update_of_ne hne, updateRange_of_lt env base j _ hu]

private def conjRange {n : ℕ} (ψ : Fin n → NatFormula) : ℕ → NatFormula
  | 0 => .eq (.const 0) (.const 0)
  | j + 1 => if hj : j < n then .and (conjRange ψ j) (ψ ⟨j, hj⟩) else conjRange ψ j

private lemma holds_conjRange {n : ℕ} (ψ : Fin n → NatFormula) (env : ℕ → ℕ) :
    ∀ j : ℕ, (conjRange ψ j).Holds env ↔ ∀ (i : Fin n), i.1 < j → (ψ i).Holds env
  | 0 => by
      simp [conjRange]
  | j + 1 => by
      simp only [conjRange]
      split_ifs with hj
      · rw [NatFormula.holds_and, holds_conjRange ψ env j]
        constructor
        · rintro ⟨hprev, hcur⟩ i hi
          have hle : i.1 ≤ j := by omega
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact hprev i hlt
          · have hi_eq : i = ⟨j, hj⟩ := Fin.ext heq
            subst hi_eq
            exact hcur
        · intro hall
          exact ⟨fun i hi ↦ hall i (Nat.lt_succ_of_lt hi), hall ⟨j, hj⟩ (Nat.lt_succ_self j)⟩
      · rw [holds_conjRange ψ env j]
        constructor
        · intro hprev i hi
          have hne : i.1 ≠ j := fun heq ↦ hj (heq ▸ i.2)
          have hlt : i.1 < j := by omega
          exact hprev i hlt
        · intro hall i hi
          exact hall i (Nat.lt_succ_of_lt hi)

private def compStepFormula {m n : ℕ} (φ_f : NatFormula) (φ_g : Fin n → NatFormula) : NatFormula :=
  let base := m + 1
  let σ_f : ℕ → NatTerm := fun idx ↦
    if idx < n then .var (base + idx) else if idx = n then .var m else .var idx
  let σ_g : Fin n → ℕ → NatTerm := fun i idx ↦
    if idx < m then .var idx else if idx = m then .var (base + i.1) else .var idx
  exVars base n (.and (conjRange (fun i ↦ (φ_g i).subst (σ_g i)) n) (φ_f.subst σ_f))

private lemma holds_compStepFormula {m n : ℕ} {f : List.Vector ℕ n → ℕ}
    {g : Fin n → List.Vector ℕ m → ℕ} {φ_f : NatFormula} {φ_g : Fin n → NatFormula}
    (hφ_f : ∀ (env : ℕ → ℕ) (w : List.Vector ℕ n) (z : ℕ),
      φ_f.Holds (vecEnv env w z) ↔ f w = z)
    (hφ_g : ∀ (i : Fin n) (env : ℕ → ℕ) (v : List.Vector ℕ m) (z : ℕ),
      (φ_g i).Holds (vecEnv env v z) ↔ g i v = z)
    (env : ℕ → ℕ) (v : List.Vector ℕ m) (z : ℕ) :
    (@compStepFormula m n φ_f φ_g).Holds (vecEnv env v z) ↔
      f (List.Vector.ofFn fun i ↦ g i v) = z := by
  let base := m + 1
  let σ_f : ℕ → NatTerm := fun idx ↦
    if idx < n then .var (base + idx) else if idx = n then .var m else .var idx
  let σ_g : Fin n → ℕ → NatTerm := fun i idx ↦
    if idx < m then .var idx else if idx = m then .var (base + i.1) else .var idx
  change (exVars base n (.and (conjRange (fun i ↦ (φ_g i).subst (σ_g i)) n) (φ_f.subst σ_f))).Holds
    (vecEnv env v z) ↔ _
  rw [holds_exVars]
  refine ⟨?_, ?_⟩
  · rintro ⟨ws, hand⟩
    rw [NatFormula.holds_and, holds_conjRange, NatFormula.holds_subst] at hand
    rcases hand with ⟨hallG, hF⟩
    let E := updateRange (vecEnv env v z) base n ws
    have hws_eq : ∀ i : Fin n, g i v = ws i := by
      intro i
      have hi := hallG i i.2
      rw [NatFormula.holds_subst] at hi
      have henv_g : (fun idx ↦ (σ_g i idx).eval E) = vecEnv E v (ws i) := by
        funext idx
        by_cases hlt : idx < m
        · have hlt_base : idx < base := Nat.lt_succ_of_lt hlt
          simp [σ_g, hlt, E, updateRange_of_lt _ base n ws hlt_base]
        · by_cases heq : idx = m
          · rw [heq]
            simp [σ_g, E, updateRange_add _ base n ws i.2]
          · simp [σ_g, hlt, heq, vecEnv, E]
      rw [henv_g, hφ_g i] at hi
      exact hi
    have henv_f : (fun idx ↦ (σ_f idx).eval E) = vecEnv E (List.Vector.ofFn ws) z := by
      funext idx
      by_cases hlt : idx < n
      · simp [σ_f, hlt, E, updateRange_add _ base n ws hlt]
      · by_cases heq : idx = n
        · rw [heq]
          have hm_base : m < base := Nat.lt_succ_self m
          simp [σ_f, E, updateRange_of_lt _ base n ws hm_base]
        · simp [σ_f, hlt, heq, vecEnv, E]
    rw [henv_f, hφ_f] at hF
    have hvec : (List.Vector.ofFn fun i ↦ g i v) = List.Vector.ofFn ws := by
      ext i
      simp [hws_eq i]
    rw [hvec]
    exact hF
  · intro hfz
    let ws : Fin n → ℕ := fun i ↦ g i v
    refine ⟨ws, ?_⟩
    rw [NatFormula.holds_and, holds_conjRange, NatFormula.holds_subst]
    let E := updateRange (vecEnv env v z) base n ws
    refine ⟨?_, ?_⟩
    · intro i _
      rw [NatFormula.holds_subst]
      have henv_g : (fun idx ↦ (σ_g i idx).eval E) = vecEnv E v (ws i) := by
        funext idx
        by_cases hlt : idx < m
        · have hlt_base : idx < base := Nat.lt_succ_of_lt hlt
          simp [σ_g, hlt, E, updateRange_of_lt _ base n ws hlt_base]
        · by_cases heq : idx = m
          · rw [heq]
            simp [σ_g, E, updateRange_add _ base n ws i.2]
          · simp [σ_g, hlt, heq, vecEnv, E]
      rw [henv_g, hφ_g i]
    · have henv_f : (fun idx ↦ (σ_f idx).eval E) = vecEnv E (List.Vector.ofFn ws) z := by
        funext idx
        by_cases hlt : idx < n
        · simp [σ_f, hlt, E, updateRange_add _ base n ws hlt]
        · by_cases heq : idx = n
          · rw [heq]
            have hm_base : m < base := Nat.lt_succ_self m
            simp [σ_f, E, updateRange_of_lt _ base n ws hm_base]
          · simp [σ_f, hlt, heq, vecEnv, E]
      rw [henv_f, hφ_f]
      exact hfz

private def precStepFormula (n : ℕ) (φ_f φ_g : NatFormula) : NatFormula :=
  let c := n + 2
  let d := n + 3
  let i := n + 4
  let cur := n + 5
  let nxt := n + 6
  let σ_f : ℕ → NatTerm := fun idx ↦
    if idx < n then .var (idx + 1) else if idx = n then .var cur else .var idx
  let σ_g : ℕ → NatTerm := fun idx ↦
    if idx = 0 then .var i
    else if idx = 1 then .var cur
    else if idx < n + 2 then .var (idx - 1)
    else if idx = n + 2 then .var nxt
    else .var idx
  let baseClause :=
    .ex cur (.and (betaHoldsFormula (.var c) (.var d) (.const 0) (.var cur)) (φ_f.subst σ_f))
  let stepBody :=
    .ex cur (.ex nxt (.and (betaHoldsFormula (.var c) (.var d) (.var i) (.var cur))
      (.and (betaHoldsFormula (.var c) (.var d) (.add (.var i) (.const 1)) (.var nxt))
        (φ_g.subst σ_g))))
  let stepClause :=
    .all i (.or (.not (.le (.add (.var i) (.const 1)) (.var 0))) stepBody)
  let outClause :=
    betaHoldsFormula (.var c) (.var d) (.var 0) (.var (n + 1))
  .ex c (.ex d (.and baseClause (.and stepClause outClause)))

private lemma holds_precStepFormula {n : ℕ} {f : List.Vector ℕ n → ℕ}
    {g : List.Vector ℕ (n + 2) → ℕ} {φ_f φ_g : NatFormula}
    (hφ_f : ∀ (env : ℕ → ℕ) (w : List.Vector ℕ n) (z : ℕ),
      φ_f.Holds (vecEnv env w z) ↔ f w = z)
    (hφ_g : ∀ (env : ℕ → ℕ) (w : List.Vector ℕ (n + 2)) (z : ℕ),
      φ_g.Holds (vecEnv env w z) ↔ g w = z)
    (env : ℕ → ℕ) (v : List.Vector ℕ (n + 1)) (z : ℕ) :
    (precStepFormula n φ_f φ_g).Holds (vecEnv env v z) ↔
      v.head.rec (f v.tail) (fun y IH ↦ g (y ::ᵥ IH ::ᵥ v.tail)) = z := by
  let c := n + 2
  let d := n + 3
  let i := n + 4
  let cur := n + 5
  let nxt := n + 6
  let σ_f : ℕ → NatTerm := fun idx ↦
    if idx < n then .var (idx + 1) else if idx = n then .var cur else .var idx
  let σ_g : ℕ → NatTerm := fun idx ↦
    if idx = 0 then .var i
    else if idx = 1 then .var cur
    else if idx < n + 2 then .var (idx - 1)
    else if idx = n + 2 then .var nxt
    else .var idx
  have hBase (xc xd : ℕ) :
      (NatFormula.ex cur (.and (betaHoldsFormula (.var c) (.var d) (.const 0) (.var cur))
        (φ_f.subst σ_f))).Holds
          (Function.update (Function.update (vecEnv env v z) c xc) d xd) ↔
        Nat.beta (Nat.pair xc xd) 0 = f v.tail := by
    let E := Function.update (Function.update (vecEnv env v z) c xc) d xd
    change (NatFormula.ex cur (.and (betaHoldsFormula (.var c) (.var d) (.const 0) (.var cur))
      (φ_f.subst σ_f))).Holds E ↔ _
    simp only [NatFormula.holds_ex, NatFormula.holds_and, betaHoldsFormula_holds_pair_iff,
      NatTerm.eval_var, NatTerm.eval_const, NatFormula.holds_subst]
    have hc : c ≠ d := by omega
    have hccur : c ≠ cur := by omega
    have hdcur : d ≠ cur := by omega
    have henv_f (xcur : ℕ) : (fun idx ↦ (σ_f idx).eval (Function.update E cur xcur)) =
        vecEnv (Function.update E cur xcur) v.tail xcur := by
      funext idx
      by_cases hlt : idx < n
      · have h1 : idx + 1 ≠ cur := by omega
        have h2 : idx + 1 ≠ d := by omega
        have h3 : idx + 1 ≠ c := by omega
        have h4 : idx + 1 < n + 1 := Nat.succ_lt_succ hlt
        simp [σ_f, hlt, E, h1, h2, h3, h4]
      · by_cases heq : idx = n
        · subst heq
          simp [σ_f]
        · simp [σ_f, hlt, heq, vecEnv]
    constructor
    · rintro ⟨xcur, hbeta, hf⟩
      have hEc : Function.update E cur xcur c = xc := by simp [E, hccur, hc]
      have hEd : Function.update E cur xcur d = xd := by simp [E, hdcur]
      have hEcur : Function.update E cur xcur cur = xcur := Function.update_self _ _ _
      rw [hEc, hEd, hEcur] at hbeta
      rw [henv_f xcur, hφ_f] at hf
      exact hbeta.trans hf.symm
    · intro hbeta
      refine ⟨f v.tail, ?_, ?_⟩
      · have hEc : Function.update E cur (f v.tail) c = xc := by simp [E, hccur, hc]
        have hEd : Function.update E cur (f v.tail) d = xd := by simp [E, hdcur]
        have hEcur : Function.update E cur (f v.tail) cur = f v.tail := Function.update_self _ _ _
        rw [hEc, hEd, hEcur]
        exact hbeta
      · rw [henv_f (f v.tail), hφ_f]
  have hStep (xc xd : ℕ) :
      (NatFormula.all i (.or (.not (.le (.add (.var i) (.const 1)) (.var 0)))
        (.ex cur (.ex nxt (.and (betaHoldsFormula (.var c) (.var d) (.var i) (.var cur))
          (.and (betaHoldsFormula (.var c) (.var d) (.add (.var i) (.const 1)) (.var nxt))
            (φ_g.subst σ_g))))))).Holds
          (Function.update (Function.update (vecEnv env v z) c xc) d xd) ↔
        ∀ xi < v.head, Nat.beta (Nat.pair xc xd) (xi + 1) =
          g (xi ::ᵥ Nat.beta (Nat.pair xc xd) xi ::ᵥ v.tail) := by
    let E := Function.update (Function.update (vecEnv env v z) c xc) d xd
    change (NatFormula.all i (.or (.not (.le (.add (.var i) (.const 1)) (.var 0)))
      (.ex cur (.ex nxt (.and (betaHoldsFormula (.var c) (.var d) (.var i) (.var cur))
        (.and (betaHoldsFormula (.var c) (.var d) (.add (.var i) (.const 1)) (.var nxt))
          (φ_g.subst σ_g))))))).Holds E ↔ _
    simp only [NatFormula.holds_all, NatFormula.holds_or, NatFormula.holds_not,
      NatFormula.holds_le, NatFormula.holds_ex, NatFormula.holds_and,
      betaHoldsFormula_holds_pair_iff, NatTerm.eval_add, NatTerm.eval_var, NatTerm.eval_const,
      NatFormula.holds_subst]
    have h0 : E 0 = v.head := by
      have h0d : (0 : ℕ) ≠ d := by omega
      have h0c : (0 : ℕ) ≠ c := by omega
      simp [E, h0d, h0c]
    have hEnvStep (xi xcur xnxt : ℕ) :
        let E' := Function.update (Function.update (Function.update E i xi) cur xcur) nxt xnxt
        E' c = xc ∧ E' d = xd ∧ E' i = xi ∧ E' cur = xcur ∧ E' nxt = xnxt ∧
          (fun idx ↦ (σ_g idx).eval E') = vecEnv E' (xi ::ᵥ xcur ::ᵥ v.tail) xnxt := by
      intro E'
      have hEc : E' c = xc := by
        have : c ≠ nxt ∧ c ≠ cur ∧ c ≠ i ∧ c ≠ d := by omega
        simp [E', E, this.1, this.2.1, this.2.2.1, this.2.2.2]
      have hEd : E' d = xd := by
        have : d ≠ nxt ∧ d ≠ cur ∧ d ≠ i := by omega
        simp [E', E, this.1, this.2.1, this.2.2]
      have hEi : E' i = xi := by
        have : i ≠ nxt ∧ i ≠ cur := by omega
        simp [E', this.1, this.2]
      have hEcur : E' cur = xcur := by
        have hne : cur ≠ nxt := by omega
        simp [E', hne]
      have hEnxt : E' nxt = xnxt := Function.update_self _ _ _
      refine ⟨hEc, hEd, hEi, hEcur, hEnxt, ?_⟩
      funext idx
      rcases idx with _ | _ | idx'
      · simp [σ_g, hEi]
      · simp [σ_g, hEcur]
        rfl
      · by_cases hlt : idx' < n
        · have h1 : idx' + 1 ≠ nxt := by omega
          have h2 : idx' + 1 ≠ cur := by omega
          have h3 : idx' + 1 ≠ i := by omega
          have h4 : idx' + 1 ≠ d := by omega
          have h5 : idx' + 1 ≠ c := by omega
          have h6 : idx' + 1 < n + 1 := Nat.succ_lt_succ hlt
          have hlt2 : idx' + 2 < n + 2 := Nat.add_lt_add_right hlt 2
          have hget : (xi ::ᵥ xcur ::ᵥ v.tail).get ⟨idx' + 2, hlt2⟩ = v.tail.get ⟨idx', hlt⟩ := rfl
          simp [σ_g, E', E, h1, h2, h3, h4, h5, h6, hlt2, hget]
        · by_cases heq : idx' = n
          · rw [heq]
            simp [σ_g, hEnxt]
          · simp [σ_g, hlt, heq, vecEnv]
    constructor
    · intro hall xi hxi
      have hi0 : (0 : ℕ) ≠ i := by omega
      have hle : Function.update E i xi i + 1 ≤ Function.update E i xi 0 := by
        simp only [Function.update_self, Function.update_of_ne hi0, h0]
        exact Nat.succ_le_of_lt hxi
      rcases hall xi with hnot | ⟨xcur, xnxt, hb1, hb2, hg⟩
      · exact (hnot hle).elim
      · obtain ⟨hEc, hEd, hEi, hEcur, hEnxt, henv_g⟩ := hEnvStep xi xcur xnxt
        rw [hEc, hEd, hEi, hEcur] at hb1
        rw [hEc, hEd, hEi, hEnxt] at hb2
        rw [henv_g, hφ_g] at hg
        rw [hb2, ← hg, hb1]
    · intro hstep xi
      by_cases hxi : xi < v.head
      · right
        let xcur := Nat.beta (Nat.pair xc xd) xi
        let xnxt := g (xi ::ᵥ xcur ::ᵥ v.tail)
        refine ⟨xcur, xnxt, ?_⟩
        let E' := Function.update (Function.update (Function.update E i xi) cur xcur) nxt xnxt
        obtain ⟨hEc, hEd, hEi, hEcur, hEnxt, henv_g⟩ := hEnvStep xi xcur xnxt
        refine ⟨?_, ?_, ?_⟩
        · change Nat.beta (Nat.pair (E' c) (E' d)) (E' i) = E' cur
          dsimp only [E']
          rw [hEc, hEd, hEi, hEcur]
        · change Nat.beta (Nat.pair (E' c) (E' d)) (E' i + 1) = E' nxt
          dsimp only [E']
          rw [hEc, hEd, hEi, hEnxt]
          exact hstep xi hxi
        · change NatFormula.Holds (fun v ↦ NatTerm.eval E' (σ_g v)) φ_g
          dsimp only [E']
          rw [henv_g, hφ_g]
      · left
        have hi0 : (0 : ℕ) ≠ i := by omega
        simp only [Function.update_self, Function.update_of_ne hi0, h0]
        omega
  have hOut (xc xd : ℕ) :
      (betaHoldsFormula (.var c) (.var d) (.var 0) (.var (n + 1))).Holds
        (Function.update (Function.update (vecEnv env v z) c xc) d xd) ↔
        Nat.beta (Nat.pair xc xd) v.head = z := by
    let E := Function.update (Function.update (vecEnv env v z) c xc) d xd
    change (betaHoldsFormula (.var c) (.var d) (.var 0) (.var (n + 1))).Holds E ↔ _
    simp only [betaHoldsFormula_holds_pair_iff, NatTerm.eval_var]
    have hcd : c ≠ d := by omega
    have h0d : (0 : ℕ) ≠ d := by omega
    have h0c : (0 : ℕ) ≠ c := by omega
    have h1d : n + 1 ≠ d := by omega
    have h1c : n + 1 ≠ c := by omega
    have hEc : E c = xc := by simp [E, hcd]
    have hEd : E d = xd := Function.update_self _ _ _
    have hE0 : E 0 = v.head := by simp [E, h0d, h0c]
    have hE1 : E (n + 1) = z := by simp [E, h1d, h1c]
    rw [hEc, hEd, hE0, hE1]
  simp only [precStepFormula, NatFormula.holds_ex, NatFormula.holds_and]
  constructor
  · rintro ⟨xc, xd, hb, hs, ho⟩
    have hbase := (hBase xc xd).mp (by simpa [NatFormula.holds_ex, NatFormula.holds_and] using hb)
    have hstep := (hStep xc xd).mp hs
    have hout := (hOut xc xd).mp ho
    have hrec : ∀ y ≤ v.head,
        Nat.beta (Nat.pair xc xd) y = y.rec (f v.tail) fun m IH ↦ g (m ::ᵥ IH ::ᵥ v.tail) := by
      intro y hy
      induction y with
      | zero => exact hbase
      | succ m ih =>
          have hm : m < v.head := Nat.lt_of_succ_le hy
          rw [hstep m hm, ih (le_of_lt hm)]
    rw [← hout, hrec v.head (le_refl _)]
  · intro hrec
    let seqVal : ℕ → ℕ := fun y ↦ y.rec (f v.tail) fun m IH ↦ g (m ::ᵥ IH ::ᵥ v.tail)
    let l : List ℕ := List.ofFn fun idx : Fin (v.head + 1) ↦ seqVal idx.1
    let u := Nat.unbeta l
    refine ⟨u.unpair.1, u.unpair.2, ?_, ?_, ?_⟩
    · have h0 : 0 < l.length := by simp [l]
      have hb0 : Nat.beta (Nat.pair u.unpair.1 u.unpair.2) 0 = f v.tail := by
        rw [Nat.pair_unpair, Nat.beta_unbeta_coe l ⟨0, h0⟩]
        simp [l, seqVal]
      simpa [NatFormula.holds_ex, NatFormula.holds_and] using (hBase u.unpair.1 u.unpair.2).mpr hb0
    · rw [hStep, Nat.pair_unpair]
      intro xi hxi
      have h1 : xi < l.length := by
        simp only [l, List.length_ofFn]
        exact Nat.lt_succ_of_lt hxi
      have h2 : xi + 1 < l.length := by
        simp only [l, List.length_ofFn]
        exact Nat.succ_lt_succ hxi
      have hb1 : Nat.beta u xi = l[xi] := Nat.beta_unbeta_coe l ⟨xi, h1⟩
      have hb2 : Nat.beta u (xi + 1) = l[xi + 1] := Nat.beta_unbeta_coe l ⟨xi + 1, h2⟩
      rw [hb1, hb2]
      simp only [l, List.getElem_ofFn]
      rfl
    · rw [hOut, Nat.pair_unpair]
      have hh : v.head < l.length := by simp [l]
      have hbh : Nat.beta u v.head = l[v.head] := Nat.beta_unbeta_coe l ⟨v.head, hh⟩
      rw [hbh]
      simp only [l, List.getElem_ofFn]
      exact hrec

/-- Every `k`-ary primitive recursive function `f : List.Vector ℕ k → ℕ` (`Nat.Primrec' f`) is
definable by a first-order arithmetic formula `φ : NatFormula` with inputs in variables
`0, ..., k-1` and output in variable `k`. -/
theorem exists_natFormula_of_primrec' {k : ℕ} {f : List.Vector ℕ k → ℕ}
    (hf : Nat.Primrec' f) :
    ∃ φ : NatFormula, ∀ (env : ℕ → ℕ) (v : List.Vector ℕ k) (z : ℕ),
      φ.Holds (fun idx ↦ if h : idx < k then v.get ⟨idx, h⟩ else if idx = k then z else env idx) ↔
        f v = z := by
  induction hf with
  | zero =>
      refine ⟨.eq (.var 0) (.const 0), fun env v z ↦ ?_⟩
      simp [eq_comm]
  | succ =>
      refine ⟨.eq (.var 1) (.add (.var 0) (.const 1)), fun env v z ↦ ?_⟩
      simp [List.Vector.get_zero, eq_comm]
  | @get m i =>
      refine ⟨.eq (.var m) (.var i.1), fun env v z ↦ ?_⟩
      simp [i.2, eq_comm]
  | @comp m n f g _ _ ih_f ih_g =>
      obtain ⟨φ_f, hφ_f⟩ := ih_f
      refine ⟨@compStepFormula m n φ_f (fun i ↦ (ih_g i).choose), fun env v z ↦ ?_⟩
      exact holds_compStepFormula hφ_f (fun i ↦ (ih_g i).choose_spec) env v z
  | @prec n f g _ _ ih_f ih_g =>
      obtain ⟨φ_f, hφ_f⟩ := ih_f
      obtain ⟨φ_g, hφ_g⟩ := ih_g
      refine ⟨precStepFormula n φ_f φ_g, fun env v z ↦ ?_⟩
      exact holds_precStepFormula hφ_f hφ_g env v z

/-- Every unary primitive recursive function `f : ℕ → ℕ` is definable by a `NatFormula` with input
in variable `0` and output in variable `1`. -/
theorem exists_natFormula_of_primrec {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ φ : NatFormula, ∀ (env : ℕ → ℕ) (x z : ℕ),
      φ.Holds (Function.update (Function.update env 0 x) 1 z) ↔ f x = z := by
  have hf' : @Nat.Primrec' 1 fun v : List.Vector ℕ 1 ↦ f v.head :=
    Nat.Primrec'.of_prim (hf.comp Primrec.vector_head)
  obtain ⟨φ, hφ⟩ := exists_natFormula_of_primrec' hf'
  refine ⟨φ, fun env x z ↦ ?_⟩
  have henv : (fun idx ↦ if h : idx < 1 then (x ::ᵥ List.Vector.nil).get ⟨idx, h⟩
      else if idx = 1 then z else env idx) = Function.update (Function.update env 0 x) 1 z := by
    funext idx
    rcases idx with _ | _ | idx'
    · simp
    · simp
    · simp
  rw [← henv]
  exact hφ env (x ::ᵥ List.Vector.nil) z

/-- Every unary primitive recursive predicate `P : ℕ → Prop` (`PrimrecPred P`) is definable by a
`NatFormula` in variable `0`. -/
theorem exists_natFormula_of_primrecPred {P : ℕ → Prop} (hP : PrimrecPred P) :
    ∃ φ : NatFormula, ∀ (env : ℕ → ℕ) (n : ℕ),
      φ.Holds (Function.update env 0 n) ↔ P n := by
  have hchar : Primrec fun n : ℕ ↦
      @ite _ (P n) (Classical.dec (P n)) (0 : ℕ) 1 :=
    @Primrec.ite ℕ ℕ _ _ P (Classical.decPred P) _ _ hP (Primrec.const 0) (Primrec.const 1)
  obtain ⟨ψ, hψ⟩ := exists_natFormula_of_primrec hchar
  let σ : ℕ → NatTerm := fun idx ↦
    if idx = 0 then .var 0 else if idx = 1 then .const 0 else .var idx
  refine ⟨ψ.subst σ, fun env n ↦ ?_⟩
  rw [NatFormula.holds_subst]
  have henv : (fun idx ↦ (σ idx).eval (Function.update env 0 n)) =
      Function.update (Function.update env 0 n) 1 0 := by
    funext idx
    rcases idx with _ | _ | idx'
    · simp [σ]
    · simp [σ]
    · simp [σ]
  rw [henv, hψ]
  by_cases hPn : P n <;> simp [hPn]

/-- Every `k`-ary primitive recursive predicate `P : List.Vector ℕ k → Prop` (`PrimrecPred P`) is
definable by a `NatFormula` in variables `0, ..., k-1`. -/
theorem exists_natFormula_of_primrecPred_vec {k : ℕ} {P : List.Vector ℕ k → Prop}
    (hP : PrimrecPred P) :
    ∃ φ : NatFormula, ∀ (env : ℕ → ℕ) (v : List.Vector ℕ k),
      φ.Holds (fun idx ↦ if h : idx < k then v.get ⟨idx, h⟩ else env idx) ↔ P v := by
  have hchar : @Nat.Primrec' k fun v : List.Vector ℕ k ↦
      @ite _ (P v) (Classical.dec (P v)) (0 : ℕ) 1 :=
    Nat.Primrec'.of_prim
      (@Primrec.ite (List.Vector ℕ k) ℕ _ _ P (Classical.decPred P) _ _ hP
        (Primrec.const 0) (Primrec.const 1))
  obtain ⟨ψ, hψ⟩ := exists_natFormula_of_primrec' hchar
  let σ : ℕ → NatTerm := fun idx ↦
    if idx < k then .var idx else if idx = k then .const 0 else .var idx
  refine ⟨ψ.subst σ, fun env v ↦ ?_⟩
  rw [NatFormula.holds_subst]
  let env' := fun idx ↦ if h : idx < k then v.get ⟨idx, h⟩ else env idx
  have henv : (fun idx ↦ (σ idx).eval env') =
      (fun idx ↦ if h : idx < k then v.get ⟨idx, h⟩ else if idx = k then 0 else env idx) := by
    funext idx
    by_cases hlt : idx < k
    · simp [σ, env', hlt]
    · by_cases heq : idx = k
      · rw [heq]
        simp [σ]
      · simp [σ, env', hlt, heq]
  rw [henv, hψ]
  by_cases hPv : P v <;> simp [hPv]

end Papers.arxiv_2504_00006

end
