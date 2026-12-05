module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Greenfeld, Terence Tao, "Some
   variants of the periodic tiling conjecture", arXiv:2505.06757,
   https://arxiv.org/abs/2505.06757. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2505_06757.ShiftProjection

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Rationalization of Linear Systems, Inequalities, and Non-Degenerate Maps (`arXiv:2505.06757v1`)

This module formalizes Section 7 ("Transforming real solutions to rational solutions") of Rachel
Greenfeld and Terence Tao, *Some variants of the periodic tiling conjecture*
(`arXiv:2505.06757v1`), proving rationalizability of linear systems via $\mathbb{Q}$-retractions
(Proposition 7.1), local $\mathcal{L}$-definability and rationalizability of linear inequalities
(Definition 7.2, Examples 7.3, Proposition 7.4), constructive Fourier–Motzkin quantifier elimination
(Remark 7.5), and non-degenerate rationalization in $\mathrm{Hom}_1(\mathbb{Q}^{d+1}, \mathbb{R})$
(Proposition 7.6). All declarations in this module hold under standard Lean axioms.

## Source correspondence

* `ptc_variants.tex:678-692`: `rationalizable_linear_system`,
  `exists_real_sq_eq_two_and_not_exists_rat`.
* `ptc_variants.tex:696-704`: `LinRelOp`, `LinIneqFormula`,
  `IsGloballyDefinableLinIneq`, `IsLocallyDefinableLinIneq`.
* `ptc_variants.tex:706-724`: `example_7_3_i`, `example_7_3_ii`, `example_7_3_iii`,
  `example_7_3_iv_locally_definable`, `example_7_3_iv_not_globally_definable`.
* `ptc_variants.tex:726-733`: `exists_rat_of_isLocallyDefinableLinIneq`.
* `ptc_variants.tex:735-740`: `FOLinIneqFormula`,
  `FOLinIneqFormula.elimQuantifiers`, `FOLinIneqFormula.eval_elimQuantifiers`,
  `remark_7_5_example_real`.
* `ptc_variants.tex:742-776`: `Hom1`, `hom1Equiv`,
  `not_int_linComb_of_padicValRat_lt`, `exists_rat_hom1_nondeg`.

## Formalization notes

* `ptc_variants.tex:721-722` (Example 7.3(iv)): the formula $S_{[0,2]}(x) : ((x \ge 0) \wedge (x <
  0.5)) \vee ((x \ge 1) \wedge (x < 1.5))$ agrees with $\{x\} < 0.5$ on $[0, 2)$
  (`example_7_3_iv_paper_agree_Ico_zero_two`), but omits $x = 2 \in [0, 2]$ where $\{2\} = 0 < 0.5$
  while $S_{[0,2]}(2)$ is false (`example_7_3_iv_paper_counterexample_at_two`). Adding $(x = 2)$
  gives exact agreement on $[0, 2]$ (`example_7_3_iv_agree_Icc_zero_two`).
-/

public section

namespace Papers.arxiv_2505_06757

/-! ### 1. Linear Equations Are Rationalizable (Proposition 7.1) -/

/-- Proposition 7.1: a linear system over $\mathbb{Q}$ in $d$ real unknowns
admitting a real solution also admits a rational solution. -/
theorem rationalizable_linear_system {ι : Type*} (d : ℕ) (a : ι → Fin d → ℚ) (b : ι → ℚ)
    (hx : ∃ x : Fin d → ℝ, ∀ j : ι, ∑ i : Fin d, (a j i : ℝ) * x i = (b j : ℝ)) :
    ∃ xQ : Fin d → ℚ, ∀ j : ι, ∑ i : Fin d, a j i * xQ i = b j := by
  rcases hx with ⟨x, hx⟩
  refine ⟨fun i ↦ ratRetractionReal (x i), fun j ↦ ?_⟩
  have h1 := congrArg ratRetractionReal (hx j)
  rw [map_sum, ratRetractionReal_ratCast] at h1
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h1
  rw [← Rat.smul_def, LinearMap.map_smul, smul_eq_mul]

/-- Benchmark remark (`ptc_variants.tex:678`): $x^2 = 2$ has a real solution ($\sqrt{2}$) and no
rational solution. -/
theorem exists_real_sq_eq_two_and_not_exists_rat :
    (∃ x : ℝ, x ^ 2 = 2) ∧ ¬ ∃ q : ℚ, q ^ 2 = 2 := by
  refine ⟨⟨Real.sqrt 2, Real.sq_sqrt (by norm_num)⟩, ?_⟩
  rintro ⟨q, hq⟩
  have hreal : (q : ℝ) ^ 2 = (Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; exact_mod_cast hq
  have habs : |(q : ℝ)| = Real.sqrt 2 := by
    rw [← Real.sqrt_sq_eq_abs, hreal, Real.sqrt_sq (Real.sqrt_nonneg 2)]
  exact (habs ▸ irrational_sqrt_two) ⟨|q|, by simp [Rat.cast_abs]⟩

/-! ### 2. Language $\mathcal{L}$ of Linear Inequalities over $\mathbb{Q}$ (Definition 7.2) -/

/-- Comparison operators $? \in \{=, \neq, <, >, \leq, \geq\}$ in $\mathcal{L}$. -/
inductive LinRelOp : Type | eq | ne | lt | gt | le | ge deriving DecidableEq, Repr

/-- Evaluation of `LinRelOp` on an ordered type. -/
def LinRelOp.eval {α : Type*} [LT α] [LE α] : LinRelOp → α → α → Prop
  | .eq, u, v => u = v | .ne, u, v => u ≠ v | .lt, u, v => u < v
  | .gt, u, v => u > v | .le, u, v => u ≤ v | .ge, u, v => u ≥ v

section LinRelOpSimp
variable {α : Type*} [LT α] [LE α] (u v : α)
@[simp] lemma LinRelOp.eval_eq : LinRelOp.eq.eval u v ↔ u = v := by rfl
@[simp] lemma LinRelOp.eval_ne : LinRelOp.ne.eval u v ↔ u ≠ v := by rfl
@[simp] lemma LinRelOp.eval_lt : LinRelOp.lt.eval u v ↔ u < v := by rfl
@[simp] lemma LinRelOp.eval_gt : LinRelOp.gt.eval u v ↔ u > v := by rfl
@[simp] lemma LinRelOp.eval_le : LinRelOp.le.eval u v ↔ u ≤ v := by rfl
@[simp] lemma LinRelOp.eval_ge : LinRelOp.ge.eval u v ↔ u ≥ v := by rfl
end LinRelOpSimp

private lemma linRelOp_eval_sub_right (op : LinRelOp) (u v w : ℝ) :
    op.eval (u - v) (w - v) ↔ op.eval u w := by
  cases op <;> simp [sub_left_inj, sub_lt_sub_iff_right]

private lemma linRelOp_iff_of_same_sign (op : LinRelOp) {u₁ u₂ b : ℝ}
    (h : (u₁ < b ∧ u₂ < b) ∨ (b < u₁ ∧ b < u₂)) : op.eval u₁ b ↔ op.eval u₂ b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases op <;> simp [h1.ne, h2.ne, h1.ne', h2.ne',
    h1, h2, h1.le, h2.le, not_lt.mpr h1.le, not_lt.mpr h2.le, not_le.mpr h1, not_le.mpr h2]

/-- Zeroth-order formulas in the language $\mathcal{L}$. -/
inductive LinIneqFormula (d : ℕ) : Type
  | atom (a : Fin d → ℚ) (op : LinRelOp) (b : ℚ) | top | bot
  | not (φ : LinIneqFormula d) | and (φ ψ : LinIneqFormula d) | or (φ ψ : LinIneqFormula d)

/-- Material implication in $\mathcal{L}$. -/
def LinIneqFormula.imp {d : ℕ} (φ ψ : LinIneqFormula d) : LinIneqFormula d := .or (.not φ) ψ
/-- Material equivalence in $\mathcal{L}$. -/
def LinIneqFormula.iff {d : ℕ} (φ ψ : LinIneqFormula d) : LinIneqFormula d :=
  .and (.imp φ ψ) (.imp ψ φ)
/-- Finite conjunction of a list of $\mathcal{L}$-formulas. -/
def LinIneqFormula.bigAnd {d : ℕ} (l : List (LinIneqFormula d)) : LinIneqFormula d :=
  l.foldr .and .top
/-- Finite disjunction of a list of $\mathcal{L}$-formulas. -/
def LinIneqFormula.bigOr {d : ℕ} (l : List (LinIneqFormula d)) : LinIneqFormula d :=
  l.foldr .or .bot
/-- Finite conjunction over a `Finset`. -/
noncomputable def LinIneqFormula.finsetAnd {d : ℕ} {α : Type*} (s : Finset α)
    (f : α → LinIneqFormula d) : LinIneqFormula d := .bigAnd (s.toList.map f)
/-- Finite disjunction over a `Finset`. -/
noncomputable def LinIneqFormula.finsetOr {d : ℕ} {α : Type*} (s : Finset α)
    (f : α → LinIneqFormula d) : LinIneqFormula d := .bigOr (s.toList.map f)

/-- Evaluation of a zeroth-order $\mathcal{L}$-formula at $x \in R^d$. -/
def LinIneqFormula.Eval {d : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    LinIneqFormula d → (Fin d → R) → Prop
  | .atom a op b, x => op.eval (∑ i : Fin d, (a i : R) * x i) (b : R)
  | .top, _ => True | .bot, _ => False | .not φ, x => ¬ φ.Eval x
  | .and φ ψ, x => φ.Eval x ∧ ψ.Eval x | .or φ ψ, x => φ.Eval x ∨ ψ.Eval x

section LinIneqSimp
variable {d : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

@[simp] lemma LinIneqFormula.eval_atom (a : Fin d → ℚ) (op : LinRelOp) (b : ℚ) (x : Fin d → R) :
    (LinIneqFormula.atom a op b).Eval x ↔ op.eval (∑ i : Fin d, (a i : R) * x i) (b : R) := by rfl
@[simp] lemma LinIneqFormula.eval_top (x : Fin d → R) :
    (LinIneqFormula.top : LinIneqFormula d).Eval x ↔ True := by rfl
@[simp] lemma LinIneqFormula.eval_bot (x : Fin d → R) :
    (LinIneqFormula.bot : LinIneqFormula d).Eval x ↔ False := by rfl
@[simp] lemma LinIneqFormula.eval_not (φ : LinIneqFormula d) (x : Fin d → R) :
    (LinIneqFormula.not φ).Eval x ↔ ¬ φ.Eval x := by rfl
@[simp] lemma LinIneqFormula.eval_and (φ ψ : LinIneqFormula d) (x : Fin d → R) :
    (LinIneqFormula.and φ ψ).Eval x ↔ φ.Eval x ∧ ψ.Eval x := by rfl
@[simp] lemma LinIneqFormula.eval_or (φ ψ : LinIneqFormula d) (x : Fin d → R) :
    (LinIneqFormula.or φ ψ).Eval x ↔ φ.Eval x ∨ ψ.Eval x := by rfl
@[simp] lemma LinIneqFormula.eval_imp (φ ψ : LinIneqFormula d) (x : Fin d → R) :
    (φ.imp ψ).Eval x ↔ (φ.Eval x → ψ.Eval x) := by simp [LinIneqFormula.imp, imp_iff_not_or]
@[simp] lemma LinIneqFormula.eval_iff (φ ψ : LinIneqFormula d) (x : Fin d → R) :
    (φ.iff ψ).Eval x ↔ (φ.Eval x ↔ ψ.Eval x) := by simp [LinIneqFormula.iff]; tauto

@[simp] lemma LinIneqFormula.eval_bigAnd (l : List (LinIneqFormula d)) (x : Fin d → R) :
    (LinIneqFormula.bigAnd l).Eval x ↔ ∀ φ ∈ l, φ.Eval x := by
  induction l with
  | nil => simp [LinIneqFormula.bigAnd]
  | cons φ l ih => change φ.Eval x ∧ (LinIneqFormula.bigAnd l).Eval x ↔ _; rw [ih]; simp

@[simp] lemma LinIneqFormula.eval_bigOr (l : List (LinIneqFormula d)) (x : Fin d → R) :
    (LinIneqFormula.bigOr l).Eval x ↔ ∃ φ ∈ l, φ.Eval x := by
  induction l with
  | nil => simp [LinIneqFormula.bigOr]
  | cons φ l ih => change φ.Eval x ∨ (LinIneqFormula.bigOr l).Eval x ↔ _; rw [ih]; simp

@[simp] lemma LinIneqFormula.eval_finsetAnd {α : Type*} (s : Finset α)
    (f : α → LinIneqFormula d) (x : Fin d → R) :
    (LinIneqFormula.finsetAnd s f).Eval x ↔ ∀ a ∈ s, (f a).Eval x := by
  simp [LinIneqFormula.finsetAnd]

@[simp] lemma LinIneqFormula.eval_finsetOr {α : Type*} (s : Finset α)
    (f : α → LinIneqFormula d) (x : Fin d → R) :
    (LinIneqFormula.finsetOr s f).Eval x ↔ ∃ a ∈ s, (f a).Eval x := by
  simp [LinIneqFormula.finsetOr]
end LinIneqSimp

/-- Compatibility of `LinIneqFormula.Eval` between rational points and their real casts. -/
theorem LinIneqFormula.eval_ratCast {d : ℕ} (φ : LinIneqFormula d) (q : Fin d → ℚ) :
    φ.Eval (fun i ↦ (q i : ℝ)) ↔ φ.Eval q := by
  induction φ with
  | atom a op b =>
      have hsum : (∑ i : Fin d, (a i : ℝ) * (q i : ℝ)) = ((∑ i : Fin d, a i * q i : ℚ) : ℝ) := by
        push_cast; rfl
      simp only [eval_atom, hsum, Rat.cast_id]
      cases op <;> simp only [LinRelOp.eval_eq, LinRelOp.eval_ne, LinRelOp.eval_lt,
        LinRelOp.eval_gt, LinRelOp.eval_le, LinRelOp.eval_ge, gt_iff_lt, ge_iff_le,
        ne_eq, Rat.cast_inj, Rat.cast_lt, Rat.cast_le]
  | top | bot => rfl
  | not _ ih => exact not_congr ih
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂

/-- Syntactic substitution of a rational affine map $y_j = c_j + \sum_i A_{j,i} x_i$. -/
def LinIneqFormula.substAffine {d n : ℕ} (A : Fin n → Fin d → ℚ) (c : Fin n → ℚ) :
    LinIneqFormula n → LinIneqFormula d
  | .atom a op b => .atom (fun i ↦ ∑ j : Fin n, a j * A j i) op (b - ∑ j : Fin n, a j * c j)
  | .top => .top | .bot => .bot | .not φ => .not (φ.substAffine A c)
  | .and φ ψ => .and (φ.substAffine A c) (ψ.substAffine A c)
  | .or φ ψ => .or (φ.substAffine A c) (ψ.substAffine A c)

@[simp] theorem LinIneqFormula.eval_substAffine {d n : ℕ} (A : Fin n → Fin d → ℚ) (c : Fin n → ℚ)
    (φ : LinIneqFormula n) (x : Fin d → ℝ) :
    (φ.substAffine A c).Eval x ↔
      φ.Eval (fun j ↦ (c j : ℝ) + ∑ i : Fin d, (A j i : ℝ) * x i) := by
  induction φ with
  | atom a op b =>
      simp only [substAffine, eval_atom]
      have hlin : (∑ i : Fin d, ((∑ j : Fin n, a j * A j i : ℚ) : ℝ) * x i) =
          (∑ j : Fin n, (a j : ℝ) * ((c j : ℝ) + ∑ i : Fin d, (A j i : ℝ) * x i)) -
            ((∑ j : Fin n, a j * c j : ℚ) : ℝ) := by
        push_cast
        simp only [Finset.sum_mul, mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
        rw [Finset.sum_comm]; abel
      rw [hlin, Rat.cast_sub]; exact linRelOp_eval_sub_right op _ _ _
  | top | bot => rfl
  | not _ ih => exact not_congr ih
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂

/-- Global definability in the language $\mathcal{L}$. -/
def IsGloballyDefinableLinIneq {d : ℕ} (P : (Fin d → ℝ) → Prop) : Prop :=
  ∃ S : LinIneqFormula d, ∀ x : Fin d → ℝ, P x ↔ S.Eval x

lemma isGloballyDefinableLinIneq_def {d : ℕ} (P : (Fin d → ℝ) → Prop) :
    IsGloballyDefinableLinIneq P =
      (∃ S : LinIneqFormula d, ∀ x : Fin d → ℝ, P x ↔ S.Eval x) := by rfl

@[simp] lemma isGloballyDefinableLinIneq_iff {d : ℕ} {P : (Fin d → ℝ) → Prop} :
    IsGloballyDefinableLinIneq P ↔
      ∃ S : LinIneqFormula d, ∀ x : Fin d → ℝ, P x ↔ S.Eval x := by rfl

/-- Definition 7.2: local definability in $\mathcal{L}$ on compact sets. -/
def IsLocallyDefinableLinIneq {d : ℕ} (P : (Fin d → ℝ) → Prop) : Prop :=
  ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ S : LinIneqFormula d, ∀ x ∈ K, P x ↔ S.Eval x

lemma isLocallyDefinableLinIneq_def {d : ℕ} (P : (Fin d → ℝ) → Prop) :
    IsLocallyDefinableLinIneq P =
      (∀ K : Set (Fin d → ℝ), IsCompact K →
        ∃ S : LinIneqFormula d, ∀ x ∈ K, P x ↔ S.Eval x) := by rfl

@[simp] lemma isLocallyDefinableLinIneq_iff {d : ℕ} {P : (Fin d → ℝ) → Prop} :
    IsLocallyDefinableLinIneq P ↔
      ∀ K : Set (Fin d → ℝ), IsCompact K →
        ∃ S : LinIneqFormula d, ∀ x ∈ K, P x ↔ S.Eval x := by rfl

theorem IsGloballyDefinableLinIneq.isLocallyDefinableLinIneq {d : ℕ}
    {P : (Fin d → ℝ) → Prop} (hP : IsGloballyDefinableLinIneq P) : IsLocallyDefinableLinIneq P :=
  let ⟨S, hS⟩ := hP; fun _ _ ↦ ⟨S, fun x _ ↦ hS x⟩

theorem isGloballyDefinableLinIneq_const {d : ℕ} (p : Prop) :
    IsGloballyDefinableLinIneq (fun _ : Fin d → ℝ ↦ p) := by
  classical
  exact if hp : p then ⟨.top, fun _ ↦ iff_true_intro hp⟩ else ⟨.bot, fun _ ↦ iff_false_intro hp⟩

theorem isLocallyDefinableLinIneq_const {d : ℕ} (p : Prop) :
    IsLocallyDefinableLinIneq (fun _ : Fin d → ℝ ↦ p) :=
  (isGloballyDefinableLinIneq_const p).isLocallyDefinableLinIneq

theorem isGloballyDefinableLinIneq_atom {d : ℕ} (a : Fin d → ℚ) (op : LinRelOp) (b : ℚ) :
    IsGloballyDefinableLinIneq
      (fun x : Fin d → ℝ ↦ op.eval (∑ i : Fin d, (a i : ℝ) * x i) (b : ℝ)) :=
  ⟨.atom a op b, fun _ ↦ Iff.rfl⟩

theorem isLocallyDefinableLinIneq_atom {d : ℕ} (a : Fin d → ℚ) (op : LinRelOp) (b : ℚ) :
    IsLocallyDefinableLinIneq
      (fun x : Fin d → ℝ ↦ op.eval (∑ i : Fin d, (a i : ℝ) * x i) (b : ℝ)) :=
  (isGloballyDefinableLinIneq_atom a op b).isLocallyDefinableLinIneq

theorem isGloballyDefinableLinIneq_affineAtom {d : ℕ} (a : Fin d → ℚ) (c : ℚ)
    (op : LinRelOp) (b : ℚ) :
    IsGloballyDefinableLinIneq
      (fun x : Fin d → ℝ ↦ op.eval ((c : ℝ) + ∑ i : Fin d, (a i : ℝ) * x i) (b : ℝ)) := by
  refine ⟨.atom a op (b - c), fun x ↦ ?_⟩
  simpa [Rat.cast_sub, add_sub_cancel_left] using (linRelOp_eval_sub_right op
    ((c : ℝ) + ∑ i : Fin d, (a i : ℝ) * x i) (c : ℝ) (b : ℝ)).symm

theorem isLocallyDefinableLinIneq_affineAtom {d : ℕ} (a : Fin d → ℚ) (c : ℚ)
    (op : LinRelOp) (b : ℚ) :
    IsLocallyDefinableLinIneq
      (fun x : Fin d → ℝ ↦ op.eval ((c : ℝ) + ∑ i : Fin d, (a i : ℝ) * x i) (b : ℝ)) :=
  (isGloballyDefinableLinIneq_affineAtom a c op b).isLocallyDefinableLinIneq

theorem IsGloballyDefinableLinIneq.congr {d : ℕ} {P Q : (Fin d → ℝ) → Prop}
    (hP : IsGloballyDefinableLinIneq P) (hPQ : ∀ x, P x ↔ Q x) : IsGloballyDefinableLinIneq Q :=
  let ⟨S, hS⟩ := hP; ⟨S, fun x ↦ (hPQ x).symm.trans (hS x)⟩

theorem IsLocallyDefinableLinIneq.congr {d : ℕ} {P Q : (Fin d → ℝ) → Prop}
    (hP : IsLocallyDefinableLinIneq P) (hPQ : ∀ x, P x ↔ Q x) : IsLocallyDefinableLinIneq Q :=
  fun K hK ↦ let ⟨S, hS⟩ := hP K hK; ⟨S, fun x hx ↦ (hPQ x).symm.trans (hS x hx)⟩

theorem IsGloballyDefinableLinIneq.not {d : ℕ} {P : (Fin d → ℝ) → Prop}
    (hP : IsGloballyDefinableLinIneq P) : IsGloballyDefinableLinIneq (fun x ↦ ¬ P x) :=
  let ⟨S, hS⟩ := hP; ⟨.not S, fun x ↦ not_congr (hS x)⟩

theorem IsGloballyDefinableLinIneq.and {d : ℕ} {P Q : (Fin d → ℝ) → Prop}
    (hP : IsGloballyDefinableLinIneq P) (hQ : IsGloballyDefinableLinIneq Q) :
    IsGloballyDefinableLinIneq (fun x ↦ P x ∧ Q x) :=
  let ⟨SP, hSP⟩ := hP; let ⟨SQ, hSQ⟩ := hQ; ⟨.and SP SQ, fun x ↦ and_congr (hSP x) (hSQ x)⟩

theorem IsGloballyDefinableLinIneq.or {d : ℕ} {P Q : (Fin d → ℝ) → Prop}
    (hP : IsGloballyDefinableLinIneq P) (hQ : IsGloballyDefinableLinIneq Q) :
    IsGloballyDefinableLinIneq (fun x ↦ P x ∨ Q x) :=
  let ⟨SP, hSP⟩ := hP; let ⟨SQ, hSQ⟩ := hQ; ⟨.or SP SQ, fun x ↦ or_congr (hSP x) (hSQ x)⟩

theorem IsLocallyDefinableLinIneq.not {d : ℕ} {P : (Fin d → ℝ) → Prop}
    (hP : IsLocallyDefinableLinIneq P) : IsLocallyDefinableLinIneq (fun x ↦ ¬ P x) := fun K hK ↦
  let ⟨S, hS⟩ := hP K hK; ⟨.not S, fun x hx ↦ not_congr (hS x hx)⟩

theorem IsLocallyDefinableLinIneq.and {d : ℕ} {P Q : (Fin d → ℝ) → Prop}
    (hP : IsLocallyDefinableLinIneq P) (hQ : IsLocallyDefinableLinIneq Q) :
    IsLocallyDefinableLinIneq (fun x ↦ P x ∧ Q x) := fun K hK ↦
  let ⟨SP, hSP⟩ := hP K hK; let ⟨SQ, hSQ⟩ := hQ K hK
  ⟨.and SP SQ, fun x hx ↦ and_congr (hSP x hx) (hSQ x hx)⟩

theorem IsLocallyDefinableLinIneq.or {d : ℕ} {P Q : (Fin d → ℝ) → Prop}
    (hP : IsLocallyDefinableLinIneq P) (hQ : IsLocallyDefinableLinIneq Q) :
    IsLocallyDefinableLinIneq (fun x ↦ P x ∨ Q x) := fun K hK ↦
  let ⟨SP, hSP⟩ := hP K hK; let ⟨SQ, hSQ⟩ := hQ K hK
  ⟨.or SP SQ, fun x hx ↦ or_congr (hSP x hx) (hSQ x hx)⟩

theorem IsLocallyDefinableLinIneq.imp {d : ℕ} {P Q : (Fin d → ℝ) → Prop}
    (hP : IsLocallyDefinableLinIneq P) (hQ : IsLocallyDefinableLinIneq Q) :
    IsLocallyDefinableLinIneq (fun x ↦ P x → Q x) :=
  (hP.not.or hQ).congr fun _ ↦ imp_iff_not_or.symm

theorem IsLocallyDefinableLinIneq.iff {d : ℕ} {P Q : (Fin d → ℝ) → Prop}
    (hP : IsLocallyDefinableLinIneq P) (hQ : IsLocallyDefinableLinIneq Q) :
    IsLocallyDefinableLinIneq (fun x ↦ P x ↔ Q x) :=
  ((hP.imp hQ).and (hQ.imp hP)).congr fun _ ↦ iff_iff_implies_and_implies.symm

theorem isLocallyDefinableLinIneq_finset_all {d : ℕ} {α : Type*} (s : Finset α)
    (P : α → (Fin d → ℝ) → Prop) (hP : ∀ a ∈ s, IsLocallyDefinableLinIneq (P a)) :
    IsLocallyDefinableLinIneq (fun x ↦ ∀ a ∈ s, P a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (isLocallyDefinableLinIneq_const True).congr fun _ ↦ by simp
  | insert a s _ ih =>
      exact ((hP a (Finset.mem_insert_self a s)).and
        (ih fun b hb ↦ hP b (Finset.mem_insert_of_mem hb))).congr fun _ ↦ by simp

theorem isLocallyDefinableLinIneq_finset_exists {d : ℕ} {α : Type*} (s : Finset α)
    (P : α → (Fin d → ℝ) → Prop) (hP : ∀ a ∈ s, IsLocallyDefinableLinIneq (P a)) :
    IsLocallyDefinableLinIneq (fun x ↦ ∃ a ∈ s, P a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (isLocallyDefinableLinIneq_const False).congr fun _ ↦ by simp
  | insert a s _ ih =>
      exact ((hP a (Finset.mem_insert_self a s)).or
        (ih fun b hb ↦ hP b (Finset.mem_insert_of_mem hb))).congr fun _ ↦ by simp

theorem isLocallyDefinableLinIneq_finite_all {d : ℕ} {α : Type*} [Finite α]
    (P : α → (Fin d → ℝ) → Prop) (hP : ∀ a : α, IsLocallyDefinableLinIneq (P a)) :
    IsLocallyDefinableLinIneq (fun x ↦ ∀ a : α, P a x) :=
  let _ := Fintype.ofFinite α
  (isLocallyDefinableLinIneq_finset_all Finset.univ P fun a _ ↦ hP a).congr fun _ ↦ by simp

theorem isLocallyDefinableLinIneq_finite_exists {d : ℕ} {α : Type*} [Finite α]
    (P : α → (Fin d → ℝ) → Prop) (hP : ∀ a : α, IsLocallyDefinableLinIneq (P a)) :
    IsLocallyDefinableLinIneq (fun x ↦ ∃ a : α, P a x) :=
  let _ := Fintype.ofFinite α
  (isLocallyDefinableLinIneq_finset_exists Finset.univ P fun a _ ↦ hP a).congr fun _ ↦ by simp

theorem IsGloballyDefinableLinIneq.comp_affine {d n : ℕ} {Q : (Fin n → ℝ) → Prop}
    (hQ : IsGloballyDefinableLinIneq Q) (A : Fin n → Fin d → ℚ) (c : Fin n → ℚ) :
    IsGloballyDefinableLinIneq
      (fun x : Fin d → ℝ ↦ Q (fun j ↦ (c j : ℝ) + ∑ i : Fin d, (A j i : ℝ) * x i)) :=
  let ⟨S, hS⟩ := hQ
  ⟨S.substAffine A c, fun x ↦ (hS _).trans (LinIneqFormula.eval_substAffine A c S x).symm⟩

theorem IsLocallyDefinableLinIneq.comp_affine {d n : ℕ} {Q : (Fin n → ℝ) → Prop}
    (hQ : IsLocallyDefinableLinIneq Q) (A : Fin n → Fin d → ℚ) (c : Fin n → ℚ) :
    IsLocallyDefinableLinIneq
      (fun x : Fin d → ℝ ↦ Q (fun j ↦ (c j : ℝ) + ∑ i : Fin d, (A j i : ℝ) * x i)) := fun K hK ↦
  let T : (Fin d → ℝ) → (Fin n → ℝ) := fun x j ↦ (c j : ℝ) + ∑ i : Fin d, (A j i : ℝ) * x i
  let ⟨S, hS⟩ := hQ (T '' K) (hK.image (continuous_pi fun _ ↦ by fun_prop))
  ⟨S.substAffine A c, fun x hx ↦
    (hS (T x) ⟨x, hx, rfl⟩).trans (LinIneqFormula.eval_substAffine A c S x).symm⟩

theorem isLocallyDefinableLinIneq_of_cover {d : ℕ} {P : (Fin d → ℝ) → Prop}
    (hcover : ∀ K : Set (Fin d → ℝ), IsCompact K →
      ∃ (ι : Type) (_ : Finite ι) (C Q : ι → (Fin d → ℝ) → Prop),
        (∀ x ∈ K, ∃ i : ι, C i x) ∧ (∀ i : ι, ∀ x ∈ K, C i x → (P x ↔ Q i x)) ∧
        (∀ i : ι, IsLocallyDefinableLinIneq (C i)) ∧ (∀ i : ι, IsLocallyDefinableLinIneq (Q i))) :
    IsLocallyDefinableLinIneq P := fun K hK ↦ by
  obtain ⟨ι, hfin, C, Q, hcov, hag, hC, hQ⟩ := hcover K hK; let _ : Finite ι := hfin
  obtain ⟨S, hS⟩ := isLocallyDefinableLinIneq_finite_exists (fun i x ↦ C i x ∧ Q i x)
    (fun i ↦ (hC i).and (hQ i)) K hK
  refine ⟨S, fun x hx ↦ Iff.trans ⟨fun hPx ↦ ?_, fun ⟨i, hCi, hQi⟩ ↦ (hag i x hx hCi).mpr hQi⟩
    (hS x hx)⟩
  rcases hcov x hx with ⟨i, hCi⟩; exact ⟨i, hCi, (hag i x hx hCi).mp hPx⟩

/-- General local definability for predicates depending on finitely many integer floors
$\lfloor L_k(x) \rfloor$ of rational affine forms. -/
theorem isLocallyDefinableLinIneq_comp_floor {d r : ℕ} (A : Fin r → Fin d → ℚ) (c : Fin r → ℚ)
    (F : (Fin d → ℝ) → (Fin r → ℤ) → Prop)
    (hF : ∀ m : Fin r → ℤ, IsLocallyDefinableLinIneq (fun x ↦ F x m)) :
    IsLocallyDefinableLinIneq
      (fun x : Fin d → ℝ ↦ F x (fun k ↦ ⌊(c k : ℝ) + ∑ i : Fin d, (A k i : ℝ) * x i⌋)) := by
  let L : Fin r → (Fin d → ℝ) → ℝ := fun k x ↦ (c k : ℝ) + ∑ i : Fin d, (A k i : ℝ) * x i
  intro K hK
  have hL_cont : Continuous (fun x k ↦ L k x) := continuous_pi fun k ↦ by fun_prop
  obtain ⟨R, hR⟩ := (hK.image hL_cont).isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := exists_nat_ge R
  let box : Finset (Fin r → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-(M : ℤ) - 1) (M : ℤ)
  have hfloor_mem : ∀ x ∈ K, (fun k ↦ ⌊L k x⌋) ∈ box := fun x hx ↦
    Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_Icc.mpr <| by
      have hnorm : |L k x| ≤ R := (Real.norm_eq_abs _ ▸ norm_le_pi_norm (fun j ↦ L j x) k).trans
        (by simpa [dist_zero_right] using hR ⟨x, hx, rfl⟩)
      have habs := abs_le.mp (hnorm.trans hM)
      exact ⟨Int.le_floor.mpr (by push_cast; linarith),
        Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by push_cast; linarith))⟩
  have hcell : ∀ m : Fin r → ℤ, IsLocallyDefinableLinIneq (fun x ↦ ∀ k : Fin r, ⌊L k x⌋ = m k) :=
    fun m ↦ (isLocallyDefinableLinIneq_finite_all _ fun k ↦
      (isLocallyDefinableLinIneq_affineAtom (A k) (c k) .ge (m k : ℚ)).and
        (isLocallyDefinableLinIneq_affineAtom (A k) (c k) .lt (m k + 1 : ℚ))).congr
      fun x ↦ (forall_congr' fun k ↦ by simp [L, Int.floor_eq_iff]).symm
  obtain ⟨S, hS⟩ := isLocallyDefinableLinIneq_finset_exists box
    (fun m x ↦ (∀ k : Fin r, ⌊L k x⌋ = m k) ∧ F x m) (fun m _ ↦ (hcell m).and (hF m)) K hK
  refine ⟨S, fun x hx ↦ Iff.trans ⟨fun hFx ↦ ⟨_, hfloor_mem x hx, fun _ ↦ rfl, hFx⟩, ?_⟩ (hS x hx)⟩
  rintro ⟨m, _, hm, hFm⟩; rwa [show m = fun k ↦ ⌊L k x⌋ from funext fun k ↦ (hm k).symm] at hFm

/-- Substitution of fractional parts `Int.fract (L_k x)` into any locally $\mathcal{L}$-definable
predicate `G : (Fin (d + r) → ℝ) → Prop`. -/
theorem isLocallyDefinableLinIneq_subst_fract {d r : ℕ} (A : Fin r → Fin d → ℚ) (c : Fin r → ℚ)
    {G : (Fin (d + r) → ℝ) → Prop} (hG : IsLocallyDefinableLinIneq G) :
    IsLocallyDefinableLinIneq (fun x : Fin d → ℝ ↦
      G (Fin.append x (fun k ↦ Int.fract ((c k : ℝ) + ∑ i : Fin d, (A k i : ℝ) * x i)))) := by
  refine (isLocallyDefinableLinIneq_comp_floor A c
    (fun x m ↦ G (Fin.append x (fun k ↦
      ((c k : ℝ) + ∑ i : Fin d, (A k i : ℝ) * x i) - (m k : ℝ)))) fun m ↦ ?_).congr
    fun _ ↦ Iff.rfl
  let A' : Fin (d + r) → Fin d → ℚ :=
    Fin.addCases (fun i₀ i ↦ if i₀ = i then 1 else 0) (fun k i ↦ A k i)
  let c' : Fin (d + r) → ℚ := Fin.addCases (fun _ ↦ 0) (fun k ↦ c k - (m k : ℚ))
  refine (hG.comp_affine A' c').congr fun x ↦ (congrArg G (funext <| Fin.addCases
    (fun i₀ ↦ by
      simp only [A', c', Fin.addCases_left, Fin.append_left, Rat.cast_zero, zero_add]
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp)
    (fun k ↦ by simp [A', c']; ring))).to_iff

/-- Local definability of a fractional-part linear comparison. -/
theorem isLocallyDefinableLinIneq_fract_rel {d : ℕ} (a : Fin d → ℚ) (c : ℚ)
    (op : LinRelOp) (b : ℚ) :
    IsLocallyDefinableLinIneq (fun x : Fin d → ℝ ↦
      op.eval (Int.fract ((c : ℝ) + ∑ i : Fin d, (a i : ℝ) * x i)) (b : ℝ)) := by
  let w : Fin (d + 1) → ℚ := Fin.append 0 (fun _ : Fin 1 ↦ 1)
  refine (isLocallyDefinableLinIneq_subst_fract (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ c)
    (isLocallyDefinableLinIneq_atom w op b)).congr fun x ↦ ?_
  simp [w, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-! ### 3. Proposition 7.4 -/

private theorem exists_pos_forall_ball_eval_iff {d : ℕ} (S : LinIneqFormula d)
    (y₀ : Fin d → ℝ)
    (hindep : ∀ (c₀ : ℚ) (c : Fin d → ℚ),
      (c₀ : ℝ) + ∑ r : Fin d, (c r : ℝ) * y₀ r = 0 → c₀ = 0 ∧ ∀ r : Fin d, c r = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Metric.ball y₀ δ, S.Eval y ↔ S.Eval y₀ := by
  induction S with
  | top | bot => exact ⟨1, zero_lt_one, fun _ _ ↦ Iff.rfl⟩
  | not _ ih => obtain ⟨δ, hδ, h⟩ := ih; exact ⟨δ, hδ, fun y hy ↦ not_congr (h y hy)⟩
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
      obtain ⟨δ₁, hδ₁, h₁⟩ := ih₁; obtain ⟨δ₂, hδ₂, h₂⟩ := ih₂
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
      first
      | exact and_congr (h₁ y (Metric.ball_subset_ball (min_le_left _ _) hy))
          (h₂ y (Metric.ball_subset_ball (min_le_right _ _) hy))
      | exact or_congr (h₁ y (Metric.ball_subset_ball (min_le_left _ _) hy))
          (h₂ y (Metric.ball_subset_ball (min_le_right _ _) hy))
  | atom a op b =>
      let L : (Fin d → ℝ) → ℝ := fun y ↦ (∑ r : Fin d, (a r : ℝ) * y r) - (b : ℝ)
      have hL : Continuous L := by fun_prop
      rcases lt_trichotomy (L y₀) 0 with hlt | heq | hgt
      · obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp (isOpen_lt hL continuous_const) y₀ hlt
        exact ⟨δ, hδ, fun y hy ↦ linRelOp_iff_of_same_sign op
          (Or.inl ⟨sub_lt_zero.mp (hb hy), sub_lt_zero.mp hlt⟩)⟩
      · obtain ⟨hb0, ha0⟩ := hindep (-b) a (by rw [Rat.cast_neg]; linarith [show L y₀ = 0 from heq])
        exact ⟨1, zero_lt_one, fun _ _ ↦ by simp [neg_eq_zero.mp hb0, ha0]⟩
      · obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hL) y₀ hgt
        exact ⟨δ, hδ, fun y hy ↦ linRelOp_iff_of_same_sign op
          (Or.inr ⟨sub_pos.mp (hb hy), sub_pos.mp hgt⟩)⟩

private lemma exists_rat_affine_indep_param {d : ℕ} (xR : Fin d → ℝ) :
    ∃ (d' : ℕ) (y₀ : Fin d' → ℝ) (C : Fin d → Fin d' → ℚ) (c₀ : Fin d → ℚ),
      (∀ (q₀ : ℚ) (q : Fin d' → ℚ),
        (q₀ : ℝ) + ∑ r : Fin d', (q r : ℝ) * y₀ r = 0 → q₀ = 0 ∧ ∀ r : Fin d', q r = 0) ∧
      (∀ i : Fin d, xR i = (c₀ i : ℝ) + ∑ r : Fin d', (C i r : ℝ) * y₀ r) := by
  let V : Submodule ℚ ℝ := Submodule.span ℚ ({(1 : ℝ)} ∪ Set.range xR)
  let _ : Module.Finite ℚ V := Module.Finite.iff_fg.mpr <| Submodule.fg_span
    ((Set.finite_singleton (1 : ℝ)).union (Set.finite_range xR))
  let u₁ : V := ⟨1, Submodule.subset_span (Or.inl rfl)⟩
  let L : Submodule ℚ V := Submodule.span ℚ {u₁}
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl L
  let bW := Module.finBasis ℚ W; let d' : ℕ := Module.finrank ℚ W
  let y₀ : Fin d' → ℝ := fun r ↦ ((bW r : W) : ℝ)
  have hW_coe : ∀ c : Fin d' → ℚ,
      ((∑ r : Fin d', c r • bW r : W) : ℝ) = ∑ r : Fin d', (c r : ℝ) * y₀ r :=
    fun c ↦ by simp [Rat.smul_def, y₀]
  have hindep : ∀ (q₀ : ℚ) (q : Fin d' → ℚ),
      (q₀ : ℝ) + ∑ r : Fin d', (q r : ℝ) * y₀ r = 0 → q₀ = 0 ∧ ∀ r : Fin d', q r = 0 := by
    intro q₀ q hsum; let lV : V := q₀ • u₁; let wW : W := ∑ r : Fin d', q r • bW r
    have hV_eq : lV + (wW : V) = 0 := Subtype.ext <| by
      change (q₀ • (1 : ℝ)) + ((wW : W) : ℝ) = 0; rw [hW_coe, Rat.smul_def, mul_one]; exact hsum
    have hmem : lV ∈ L ⊓ W := ⟨Submodule.smul_mem L q₀ (Submodule.subset_span rfl),
      (eq_neg_of_add_eq_zero_left hV_eq).symm ▸ W.neg_mem wW.2⟩
    have hl0 : lV = 0 := by rwa [hW.inf_eq_bot, Submodule.mem_bot] at hmem
    have hq₀ : q₀ = 0 := by
      have h1 : q₀ • (1 : ℝ) = 0 := congrArg Subtype.val hl0
      simpa [Rat.smul_def] using h1
    exact ⟨hq₀, Fintype.linearIndependent_iff.mp bW.linearIndependent q
      (Subtype.ext (by rwa [hl0, zero_add] at hV_eq))⟩
  have hdecomp : ∀ i : Fin d, ∃ (c₀i : ℚ) (Ci : Fin d' → ℚ),
      xR i = (c₀i : ℝ) + ∑ r : Fin d', (Ci r : ℝ) * y₀ r := fun i ↦ by
    let vi : V := ⟨xR i, Submodule.subset_span (Or.inr ⟨i, rfl⟩)⟩
    obtain ⟨l, hl, w, hw, hlw⟩ :=
      Submodule.mem_sup.mp (hW.sup_eq_top ▸ Submodule.mem_top : vi ∈ L ⊔ W)
    obtain ⟨c₀i, rfl⟩ := Submodule.mem_span_singleton.mp hl
    let wW : W := ⟨w, hw⟩; refine ⟨c₀i, fun r ↦ bW.repr wW r, ?_⟩
    have hval : xR i = (c₀i • (1 : ℝ)) + ((wW : W) : ℝ) := congrArg Subtype.val hlw.symm
    rw [hval, ← hW_coe, bW.sum_repr wW, Rat.smul_def, mul_one]
  choose c₀ C hC using hdecomp; exact ⟨d', y₀, C, c₀, hindep, hC⟩

/-- Proposition 7.4: every locally $\mathcal{L}$-definable predicate with a
real solution admits a rational solution. -/
theorem exists_rat_of_isLocallyDefinableLinIneq {d : ℕ} {P : (Fin d → ℝ) → Prop}
    (hP : IsLocallyDefinableLinIneq P) (hx : ∃ xR : Fin d → ℝ, P xR) :
    ∃ xQ : Fin d → ℚ, P (fun i ↦ (xQ i : ℝ)) := by
  obtain ⟨xR, hxR⟩ := hx
  obtain ⟨S, hS⟩ := hP (Metric.closedBall xR 1) (isCompact_closedBall xR 1)
  obtain ⟨d', y₀, C, c₀, hindep, hC⟩ := exists_rat_affine_indep_param xR
  let T : (Fin d' → ℝ) → (Fin d → ℝ) := fun y i ↦ (c₀ i : ℝ) + ∑ r : Fin d', (C i r : ℝ) * y r
  have hTy₀ : T y₀ = xR := funext fun i ↦ (hC i).symm
  have hS'_y₀ : (S.substAffine C c₀).Eval y₀ := by
    rw [LinIneqFormula.eval_substAffine]; change S.Eval (T y₀)
    rwa [hTy₀, ← hS xR (Metric.mem_closedBall_self zero_le_one)]
  obtain ⟨δ₁, hδ₁, hball₁⟩ := exists_pos_forall_ball_eval_iff (S.substAffine C c₀) y₀ hindep
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp
    (Metric.isOpen_ball.preimage (continuous_pi fun _ ↦ by fun_prop : Continuous T)) y₀
    (show T y₀ ∈ Metric.ball xR 1 by rw [hTy₀]; exact Metric.mem_ball_self zero_lt_one)
  let δ : ℝ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hyQ : ∀ r : Fin d', ∃ q : ℚ, dist (q : ℝ) (y₀ r) < δ := fun r ↦ by
    obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_dist_lt (y₀ r) hδ
    exact ⟨q, dist_comm (q : ℝ) (y₀ r) ▸ hq⟩
  choose yQ hyQ using hyQ
  have hyQR : (fun r ↦ (yQ r : ℝ)) ∈ Metric.ball y₀ δ := (dist_pi_lt_iff hδ).mpr hyQ
  let xQ : Fin d → ℚ := fun i ↦ c₀ i + ∑ r : Fin d', C i r * yQ r
  have hxQ_eq : (fun i ↦ (xQ i : ℝ)) = T (fun r ↦ (yQ r : ℝ)) := by ext i; simp [xQ, T]
  refine ⟨xQ, ?_⟩
  rw [hxQ_eq, hS _ (Metric.ball_subset_closedBall
    (hball₂ (Metric.ball_subset_ball (min_le_right _ _) hyQR))), ← LinIneqFormula.eval_substAffine]
  exact (hball₁ _ (Metric.ball_subset_ball (min_le_left _ _) hyQR)).mpr hS'_y₀

/-! ### 4. Examples 7.3(i)–(iv) (`ptc_variants.tex:706-724`) -/

/-- Example 7.3(i): $x_1 - \frac{1}{2} x_2 \in \{0, 1\}$ is globally $\mathcal{L}$-definable. -/
theorem example_7_3_i :
    IsGloballyDefinableLinIneq
      (fun x : Fin 2 → ℝ ↦ x 0 - (1 / 2 : ℝ) * x 1 ∈ ({0, 1} : Set ℝ)) := by
  let a : Fin 2 → ℚ := ![1, -(1 / 2)]
  refine ⟨.or (.atom a .eq 0) (.atom a .eq 1), fun x ↦ ?_⟩
  simp [a, Fin.sum_univ_two]; ring_nf

/-- Example 7.3(ii): $(x_1, x_2) \in [0, 1)^2$ is globally $\mathcal{L}$-definable. -/
theorem example_7_3_ii :
    IsGloballyDefinableLinIneq
      (fun x : Fin 2 → ℝ ↦ (x 0, x 1) ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) := by
  refine ⟨.bigAnd [.atom ![1, 0] .ge 0, .atom ![1, 0] .lt 1,
    .atom ![0, 1] .ge 0, .atom ![0, 1] .lt 1], fun x ↦ ?_⟩
  simp [Fin.sum_univ_two]; tauto

/-- Example 7.3(iii): $x^2 = 2$ is neither locally nor globally $\mathcal{L}$-definable. -/
theorem example_7_3_iii :
    ¬ IsLocallyDefinableLinIneq (fun x : Fin 1 → ℝ ↦ x 0 ^ 2 = 2) ∧
      ¬ IsGloballyDefinableLinIneq (fun x : Fin 1 → ℝ ↦ x 0 ^ 2 = 2) := by
  have hnot : ¬ IsLocallyDefinableLinIneq (fun x : Fin 1 → ℝ ↦ x 0 ^ 2 = 2) := fun hloc ↦ by
    obtain ⟨xQ, hxQ⟩ := exists_rat_of_isLocallyDefinableLinIneq hloc
      ⟨fun _ ↦ Real.sqrt 2, by simp [Real.sq_sqrt]⟩
    exact exists_real_sq_eq_two_and_not_exists_rat.2
      ⟨xQ 0, by exact_mod_cast (show ((xQ 0 : ℝ) ^ 2 = 2) from hxQ)⟩
  exact ⟨hnot, fun hglob ↦ hnot hglob.isLocallyDefinableLinIneq⟩

/-- Paper formula $S_{[0,2]}$ from `ptc_variants.tex:722`. -/
def formula_7_3_iv_paper_Icc_zero_two : LinIneqFormula 1 :=
  .or (.and (.atom ![1] .ge 0) (.atom ![1] .lt (1 / 2)))
      (.and (.atom ![1] .ge 1) (.atom ![1] .lt (3 / 2)))

/-- Repaired formula on $[0, 2]$ including the right endpoint $x = 2$. -/
def formula_7_3_iv_Icc_zero_two : LinIneqFormula 1 :=
  .or formula_7_3_iv_paper_Icc_zero_two (.atom ![1] .eq 2)

theorem example_7_3_iv_paper_agree_Ico_zero_two (x : Fin 1 → ℝ) (hx : x 0 ∈ Set.Ico (0 : ℝ) 2) :
    Int.fract (x 0) < 1 / 2 ↔ formula_7_3_iv_paper_Icc_zero_two.Eval x := by
  simp only [formula_7_3_iv_paper_Icc_zero_two, LinIneqFormula.eval_or, LinIneqFormula.eval_and,
    LinIneqFormula.eval_atom, LinRelOp.eval_ge, LinRelOp.eval_lt, Fin.sum_univ_one,
    Matrix.cons_val_zero, Rat.cast_one, one_mul, Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat]
  by_cases hx1 : x 0 < 1
  · rw [Int.fract_eq_self.mpr ⟨hx.1, hx1⟩]
    exact ⟨fun h ↦ Or.inl ⟨hx.1, h⟩, fun h ↦ h.elim (fun p ↦ p.2) (fun p ↦ by linarith)⟩
  · push Not at hx1
    have hfl : (⌊x 0⌋ : ℝ) = 1 := by
      exact_mod_cast Int.floor_eq_iff.mpr ⟨by simpa using hx1, by push_cast; linarith [hx.2]⟩
    rw [show Int.fract (x 0) = x 0 - 1 by linarith [Int.fract_add_floor (x 0), hfl]]
    exact ⟨fun h ↦ Or.inr ⟨hx1, by linarith⟩,
      fun h ↦ h.elim (fun p ↦ by linarith) (fun p ↦ by linarith)⟩

/-- Boundary counterexample at $x = 2 \in [0, 2]$ for the formula in `ptc_variants.tex:722`. -/
theorem example_7_3_iv_paper_counterexample_at_two :
    let x : Fin 1 → ℝ := fun _ ↦ 2
    x 0 ∈ Set.Icc (0 : ℝ) 2 ∧ Int.fract (x 0) < 1 / 2 ∧
      ¬ formula_7_3_iv_paper_Icc_zero_two.Eval x := by
  refine ⟨⟨by norm_num, le_rfl⟩, ?_, by simp [formula_7_3_iv_paper_Icc_zero_two]; norm_num⟩
  rw [show Int.fract (2 : ℝ) = 0 from Int.fract_intCast 2]; norm_num

theorem example_7_3_iv_agree_Icc_zero_two (x : Fin 1 → ℝ) (hx : x 0 ∈ Set.Icc (0 : ℝ) 2) :
    Int.fract (x 0) < 1 / 2 ↔ formula_7_3_iv_Icc_zero_two.Eval x := by
  rcases eq_or_lt_of_le hx.2 with h2 | hlt2
  · simp [formula_7_3_iv_Icc_zero_two, formula_7_3_iv_paper_Icc_zero_two, h2]
  · have h := example_7_3_iv_paper_agree_Ico_zero_two x ⟨hx.1, hlt2⟩
    simp only [formula_7_3_iv_Icc_zero_two, LinIneqFormula.eval_or, LinIneqFormula.eval_atom,
      LinRelOp.eval_eq, Fin.sum_univ_one, Matrix.cons_val_zero, Rat.cast_one, one_mul,
      Rat.cast_ofNat]
    exact ⟨fun hfr ↦ Or.inl (h.mp hfr), fun hp ↦ hp.elim h.mpr (fun heq2 ↦ by linarith)⟩

theorem example_7_3_iv_locally_definable :
    IsLocallyDefinableLinIneq (fun x : Fin 1 → ℝ ↦ Int.fract (x 0) < 1 / 2) := by
  simpa using isLocallyDefinableLinIneq_fract_rel ![1] 0 .lt (1 / 2)

private noncomputable def LinIneqFormula.atomBound : LinIneqFormula 1 → ℝ
  | .atom a _ b => if a 0 = 0 then 0 else |(b : ℝ) / (a 0 : ℝ)| + 1
  | .top | .bot => 0 | .not φ => φ.atomBound | .and φ ψ | .or φ ψ => max φ.atomBound ψ.atomBound

private lemma LinIneqFormula.eval_const_eq_of_gt_atomBound (φ : LinIneqFormula 1) {t₁ t₂ : ℝ}
    (ht₁ : φ.atomBound < t₁) (ht₂ : φ.atomBound < t₂) :
    φ.Eval (fun _ ↦ t₁) ↔ φ.Eval (fun _ ↦ t₂) := by
  induction φ with
  | top | bot => rfl
  | not _ ih => exact not_congr (ih ht₁ ht₂)
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
      simp only [atomBound, max_lt_iff] at ht₁ ht₂
      first | exact and_congr (ih₁ ht₁.1 ht₂.1) (ih₂ ht₁.2 ht₂.2)
            | exact or_congr (ih₁ ht₁.1 ht₂.1) (ih₂ ht₁.2 ht₂.2)
  | atom a op b =>
      simp only [atomBound] at ht₁ ht₂; simp only [eval_atom, Fin.sum_univ_one]
      split_ifs at ht₁ ht₂ with ha0
      · simp [ha0]
      · have haR : (a 0 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr ha0
        have hb1 : (b : ℝ) / (a 0 : ℝ) < t₁ := lt_of_le_of_lt (le_abs_self _) (by linarith)
        have hb2 : (b : ℝ) / (a 0 : ℝ) < t₂ := lt_of_le_of_lt (le_abs_self _) (by linarith)
        rcases lt_or_gt_of_ne haR with hneg | hpos
        · exact linRelOp_iff_of_same_sign op <| Or.inl
            ⟨by rw [mul_comm]; exact (div_lt_iff_of_neg hneg).mp hb1,
             by rw [mul_comm]; exact (div_lt_iff_of_neg hneg).mp hb2⟩
        · exact linRelOp_iff_of_same_sign op <| Or.inr
            ⟨by rw [mul_comm]; exact (div_lt_iff₀ hpos).mp hb1,
             by rw [mul_comm]; exact (div_lt_iff₀ hpos).mp hb2⟩

theorem example_7_3_iv_not_globally_definable :
    ¬ IsGloballyDefinableLinIneq (fun x : Fin 1 → ℝ ↦ Int.fract (x 0) < 1 / 2) := by
  rintro ⟨S, hS⟩; obtain ⟨N, hN⟩ := exists_nat_gt S.atomBound
  have heq : Int.fract ((N : ℝ) + 1 / 4) < 1 / 2 ↔ Int.fract ((N : ℝ) + 3 / 4) < 1 / 2 :=
    (hS _).trans ((S.eval_const_eq_of_gt_atomBound (by linarith) (by linarith)).trans (hS _).symm)
  rw [Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩,
    Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩] at heq
  norm_num at heq

/-! ### 5. First-Order Quantifier Elimination (Remark 7.5) -/

/-- First-order formulas in $\mathcal{L}$. -/
inductive FOLinIneqFormula : ℕ → Type
  | atom {d : ℕ} (a : Fin d → ℚ) (op : LinRelOp) (b : ℚ) : FOLinIneqFormula d
  | top {d : ℕ} : FOLinIneqFormula d | bot {d : ℕ} : FOLinIneqFormula d
  | not {d : ℕ} (φ : FOLinIneqFormula d) : FOLinIneqFormula d
  | and {d : ℕ} (φ ψ : FOLinIneqFormula d) : FOLinIneqFormula d
  | or {d : ℕ} (φ ψ : FOLinIneqFormula d) : FOLinIneqFormula d
  | existsQ {d : ℕ} (φ : FOLinIneqFormula (d + 1)) : FOLinIneqFormula d
  | forallQ {d : ℕ} (φ : FOLinIneqFormula (d + 1)) : FOLinIneqFormula d

/-- Material implication in first-order $\mathcal{L}$. -/
def FOLinIneqFormula.imp {d : ℕ} (φ ψ : FOLinIneqFormula d) : FOLinIneqFormula d := .or (.not φ) ψ

/-- Embedding of a zeroth-order `LinIneqFormula` into `FOLinIneqFormula`. -/
def FOLinIneqFormula.ofLinIneq {d : ℕ} : LinIneqFormula d → FOLinIneqFormula d
  | .atom a op b => .atom a op b | .top => .top | .bot => .bot
  | .not φ => .not (ofLinIneq φ)
  | .and φ ψ => .and (ofLinIneq φ) (ofLinIneq ψ) | .or φ ψ => .or (ofLinIneq φ) (ofLinIneq ψ)

/-- Evaluation of a first-order $\mathcal{L}$-formula at $x \in \mathbb{R}^d$. -/
def FOLinIneqFormula.Eval : ∀ {d : ℕ}, FOLinIneqFormula d → (Fin d → ℝ) → Prop
  | _, .atom a op b, x => op.eval (∑ i, (a i : ℝ) * x i) (b : ℝ)
  | _, .top, _ => True | _, .bot, _ => False | _, .not φ, x => ¬ φ.Eval x
  | _, .and φ ψ, x => φ.Eval x ∧ ψ.Eval x | _, .or φ ψ, x => φ.Eval x ∨ ψ.Eval x
  | _, .existsQ φ, x => ∃ y : ℝ, φ.Eval (Fin.snoc x y)
  | _, .forallQ φ, x => ∀ y : ℝ, φ.Eval (Fin.snoc x y)

@[simp] lemma FOLinIneqFormula.eval_atom {d : ℕ} (a : Fin d → ℚ) (op : LinRelOp) (b : ℚ)
    (x : Fin d → ℝ) :
    (FOLinIneqFormula.atom a op b).Eval x ↔ op.eval (∑ i : Fin d, (a i : ℝ) * x i) (b : ℝ) := by
  rfl
@[simp] lemma FOLinIneqFormula.eval_top {d : ℕ} (x : Fin d → ℝ) :
    (FOLinIneqFormula.top : FOLinIneqFormula d).Eval x ↔ True := by rfl
@[simp] lemma FOLinIneqFormula.eval_bot {d : ℕ} (x : Fin d → ℝ) :
    (FOLinIneqFormula.bot : FOLinIneqFormula d).Eval x ↔ False := by rfl
@[simp] lemma FOLinIneqFormula.eval_not {d : ℕ} (φ : FOLinIneqFormula d) (x : Fin d → ℝ) :
    (FOLinIneqFormula.not φ).Eval x ↔ ¬ φ.Eval x := by rfl
@[simp] lemma FOLinIneqFormula.eval_and {d : ℕ} (φ ψ : FOLinIneqFormula d) (x : Fin d → ℝ) :
    (FOLinIneqFormula.and φ ψ).Eval x ↔ φ.Eval x ∧ ψ.Eval x := by rfl
@[simp] lemma FOLinIneqFormula.eval_or {d : ℕ} (φ ψ : FOLinIneqFormula d) (x : Fin d → ℝ) :
    (FOLinIneqFormula.or φ ψ).Eval x ↔ φ.Eval x ∨ ψ.Eval x := by rfl
@[simp] lemma FOLinIneqFormula.eval_imp {d : ℕ} (φ ψ : FOLinIneqFormula d) (x : Fin d → ℝ) :
    (φ.imp ψ).Eval x ↔ (φ.Eval x → ψ.Eval x) := by simp [FOLinIneqFormula.imp, imp_iff_not_or]
@[simp] lemma FOLinIneqFormula.eval_existsQ {d : ℕ} (φ : FOLinIneqFormula (d + 1)) (x : Fin d → ℝ) :
    (FOLinIneqFormula.existsQ φ).Eval x ↔ ∃ y : ℝ, φ.Eval (Fin.snoc x y) := by rfl
@[simp] lemma FOLinIneqFormula.eval_forallQ {d : ℕ} (φ : FOLinIneqFormula (d + 1)) (x : Fin d → ℝ) :
    (FOLinIneqFormula.forallQ φ).Eval x ↔ ∀ y : ℝ, φ.Eval (Fin.snoc x y) := by rfl

@[simp] lemma FOLinIneqFormula.eval_ofLinIneq {d : ℕ} (φ : LinIneqFormula d) (x : Fin d → ℝ) :
    (FOLinIneqFormula.ofLinIneq φ).Eval x ↔ φ.Eval x := by
  induction φ with
  | atom | top | bot => rfl
  | not _ ih => exact not_congr ih
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂

private inductive PosLit (d : ℕ) : Type
  | eq (a : Fin d → ℚ) (b : ℚ) | lt (a : Fin d → ℚ) (b : ℚ)

private def PosLit.Eval {d : ℕ} : PosLit d → (Fin d → ℝ) → Prop
  | .eq a b, x => ∑ i : Fin d, (a i : ℝ) * x i = (b : ℝ)
  | .lt a b, x => ∑ i : Fin d, (a i : ℝ) * x i < (b : ℝ)

private def PosLit.toFormula {d : ℕ} : PosLit d → LinIneqFormula d
  | .eq a b => .atom a .eq b | .lt a b => .atom a .lt b

private lemma PosLit.eval_toFormula {d : ℕ} (l : PosLit d) (x : Fin d → ℝ) :
    l.toFormula.Eval x ↔ l.Eval x := by cases l <;> rfl

private def LinRelOp.negate : LinRelOp → LinRelOp
  | .eq => .ne | .ne => .eq | .lt => .ge | .gt => .le | .le => .gt | .ge => .lt

private lemma LinRelOp.eval_negate (op : LinRelOp) (u v : ℝ) :
    op.negate.eval u v ↔ ¬ op.eval u v := by cases op <;> simp [LinRelOp.negate, not_lt, not_le]

private def dnfAnd {d : ℕ} (d1 d2 : List (List (PosLit d))) : List (List (PosLit d)) :=
  d1.flatMap fun c1 ↦ d2.map fun c2 ↦ c1 ++ c2

private def evalDNF {d : ℕ} (dnf : List (List (PosLit d))) (x : Fin d → ℝ) : Prop :=
  ∃ c ∈ dnf, ∀ l ∈ c, l.Eval x

private lemma evalDNF_append {d : ℕ} (d1 d2 : List (List (PosLit d))) (x : Fin d → ℝ) :
    evalDNF (d1 ++ d2) x ↔ evalDNF d1 x ∨ evalDNF d2 x := by
  simp only [evalDNF, List.mem_append, or_and_right, exists_or]

private lemma evalDNF_dnfAnd {d : ℕ} (d1 d2 : List (List (PosLit d))) (x : Fin d → ℝ) :
    evalDNF (dnfAnd d1 d2) x ↔ evalDNF d1 x ∧ evalDNF d2 x := by
  simp only [evalDNF, dnfAnd, List.mem_flatMap, List.mem_map]
  exact ⟨fun ⟨_, ⟨c1, hc1, c2, hc2, rfl⟩, hl⟩ ↦
      ⟨⟨c1, hc1, fun l h ↦ hl l (List.mem_append_left _ h)⟩,
       ⟨c2, hc2, fun l h ↦ hl l (List.mem_append_right _ h)⟩⟩,
    fun ⟨⟨c1, hc1, h1⟩, ⟨c2, hc2, h2⟩⟩ ↦ ⟨c1 ++ c2, ⟨c1, hc1, c2, hc2, rfl⟩,
      fun l hl ↦ (List.mem_append.mp hl).elim (h1 l) (h2 l)⟩⟩

private def atomToPosDNF {d : ℕ} (a : Fin d → ℚ) : LinRelOp → ℚ → List (List (PosLit d))
  | .eq, b => [[.eq a b]] | .ne, b => [[.lt a b], [.lt (-a) (-b)]] | .lt, b => [[.lt a b]]
  | .gt, b => [[.lt (-a) (-b)]] | .le, b => [[.lt a b], [.eq a b]]
  | .ge, b => [[.lt (-a) (-b)], [.eq a b]]

private lemma eval_atomToPosDNF {d : ℕ} (a : Fin d → ℚ) (op : LinRelOp) (b : ℚ) (x : Fin d → ℝ) :
    evalDNF (atomToPosDNF a op b) x ↔ op.eval (∑ i : Fin d, (a i : ℝ) * x i) (b : ℝ) := by
  have hneg : (∑ i : Fin d, ((-a) i : ℝ) * x i) = -(∑ i : Fin d, (a i : ℝ) * x i) := by
    simp [Finset.sum_neg_distrib]
  cases op <;> simp only [atomToPosDNF, evalDNF, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, forall_eq, PosLit.Eval, hneg, LinRelOp.eval_eq,
    LinRelOp.eval_ne, LinRelOp.eval_lt, LinRelOp.eval_gt, LinRelOp.eval_le, LinRelOp.eval_ge,
    Rat.cast_neg]
  · exact ⟨fun h ↦ h.elim (fun h ↦ by linarith) (fun h ↦ by linarith),
      fun h ↦ (lt_or_gt_of_ne h).elim Or.inl (fun h ↦ Or.inr (by linarith))⟩
  · exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ h.elim (fun h ↦ by linarith) (fun h ↦ by linarith),
      fun h ↦ (lt_or_eq_of_le h).elim Or.inl Or.inr⟩
  · exact ⟨fun h ↦ h.elim (fun h ↦ by linarith) (fun h ↦ by linarith),
      fun h ↦ (lt_or_eq_of_le h).elim (fun h ↦ Or.inl (by linarith)) (fun h ↦ Or.inr h.symm)⟩

private def toDNF {d : ℕ} : Bool → LinIneqFormula d → List (List (PosLit d))
  | false, .top => [[]] | true, .top => [] | false, .bot => [] | true, .bot => [[]]
  | b, .not φ => toDNF (!b) φ
  | false, .and φ ψ => dnfAnd (toDNF false φ) (toDNF false ψ)
  | true, .and φ ψ => toDNF true φ ++ toDNF true ψ
  | false, .or φ ψ => toDNF false φ ++ toDNF false ψ
  | true, .or φ ψ => dnfAnd (toDNF true φ) (toDNF true ψ)
  | neg, .atom a op b => atomToPosDNF a (if neg then op.negate else op) b

private lemma eval_toDNF {d : ℕ} (neg : Bool) (φ : LinIneqFormula d) (x : Fin d → ℝ) :
    evalDNF (toDNF neg φ) x ↔ (if neg then ¬ φ.Eval x else φ.Eval x) := by
  induction φ generalizing neg with
  | top | bot => cases neg <;> simp [toDNF, evalDNF]
  | not _ ih => rw [toDNF, ih (!neg)]; cases neg <;> simp
  | and _ _ ih₁ ih₂ =>
      cases neg <;> simp [toDNF, evalDNF_dnfAnd, evalDNF_append, ih₁, ih₂]; tauto
  | or _ _ ih₁ ih₂ =>
      cases neg <;> simp [toDNF, evalDNF_dnfAnd, evalDNF_append, ih₁, ih₂, not_or]
  | atom a op b => rw [toDNF, eval_atomToPosDNF]; cases neg <;> simp [LinRelOp.eval_negate]

private lemma exists_lt_and_lt_iff_forall_lt (L U : List ℝ) :
    (∃ y : ℝ, (∀ a ∈ L, a < y) ∧ (∀ b ∈ U, y < b)) ↔ (∀ a ∈ L, ∀ b ∈ U, a < b) := by
  classical
  refine ⟨fun ⟨y, hL, hU⟩ a ha b hb ↦ (hL a ha).trans (hU b hb), fun hLU ↦ ?_⟩
  rcases L, U with ⟨_ | ⟨a₀, L'⟩, _ | ⟨b₀, U'⟩⟩
  · exact ⟨0, by simp, by simp⟩
  · let sU := (b₀ :: U').toFinset
    exact ⟨sU.min' ⟨b₀, by simp [sU]⟩ - 1, by simp,
      fun b hb ↦ by linarith [Finset.min'_le sU b (List.mem_toFinset.mpr hb)]⟩
  · let sL := (a₀ :: L').toFinset
    exact ⟨sL.max' ⟨a₀, by simp [sL]⟩ + 1,
      fun a ha ↦ by linarith [Finset.le_max' sL a (List.mem_toFinset.mpr ha)], by simp⟩
  · let sL := (a₀ :: L').toFinset; let sU := (b₀ :: U').toFinset
    have hMm := hLU _ (List.mem_toFinset.mp (Finset.max'_mem sL ⟨a₀, by simp [sL]⟩))
      _ (List.mem_toFinset.mp (Finset.min'_mem sU ⟨b₀, by simp [sU]⟩))
    exact ⟨(sL.max' ⟨a₀, by simp [sL]⟩ + sU.min' ⟨b₀, by simp [sU]⟩) / 2,
      fun a ha ↦ by linarith [Finset.le_max' sL a (List.mem_toFinset.mpr ha)],
      fun b hb ↦ by linarith [Finset.min'_le sU b (List.mem_toFinset.mpr hb)]⟩

private def findPivotEq {d : ℕ} : List (PosLit (d + 1)) → Option ((Fin d → ℚ) × ℚ)
  | [] => none
  | .eq a b :: rest =>
      let k := a (Fin.last d)
      if k = 0 then findPivotEq rest else some (fun i ↦ -(Fin.init a i / k), b / k)
  | .lt _ _ :: rest => findPivotEq rest

private def substPosLit {d : ℕ} (v : Fin d → ℚ) (c₀ : ℚ) : PosLit (d + 1) → PosLit d
  | .eq a b => .eq (fun i ↦ Fin.init a i + a (Fin.last d) * v i) (b - a (Fin.last d) * c₀)
  | .lt a b => .lt (fun i ↦ Fin.init a i + a (Fin.last d) * v i) (b - a (Fin.last d) * c₀)

private lemma eval_substPosLit {d : ℕ} (v : Fin d → ℚ) (c₀ : ℚ) (l : PosLit (d + 1))
    (x : Fin d → ℝ) (y : ℝ) (hy : y = (c₀ : ℝ) + ∑ i : Fin d, (v i : ℝ) * x i) :
    (substPosLit v c₀ l).Eval x ↔ l.Eval (Fin.snoc x y) := by
  have hsum : ∀ a : Fin (d + 1) → ℚ,
      ∑ j : Fin (d + 1), (a j : ℝ) * (Fin.snoc x y : Fin (d + 1) → ℝ) j =
        (∑ i : Fin d, ((Fin.init a i + a (Fin.last d) * v i : ℚ) : ℝ) * x i) +
          (a (Fin.last d) : ℝ) * (c₀ : ℝ) := fun a ↦ by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.init_def, hy, Rat.cast_add, Rat.cast_mul,
      add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum, mul_assoc]; abel
  cases l with
  | eq a b | lt a b =>
      simp only [substPosLit, PosLit.Eval, hsum a, Rat.cast_sub, Rat.cast_mul]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma sum_snoc_pivot {d : ℕ} (a : Fin (d + 1) → ℚ) (b : ℚ)
    (hk : a (Fin.last d) ≠ 0) (x : Fin d → ℝ) (y : ℝ) :
    (∑ j : Fin (d + 1), (a j : ℝ) * (Fin.snoc x y : Fin (d + 1) → ℝ) j) - (b : ℝ) =
      (a (Fin.last d) : ℝ) * (y - (((b / a (Fin.last d) : ℚ) : ℝ) +
        ∑ i : Fin d, ((-(Fin.init a i / a (Fin.last d)) : ℚ) : ℝ) * x i)) := by
  have hkR : (a (Fin.last d) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hk
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.init_def, Rat.cast_div, Rat.cast_neg,
    neg_mul, Finset.sum_neg_distrib]
  rw [mul_sub, mul_add, mul_neg, Finset.mul_sum, mul_div_cancel₀ _ hkR]
  have h1 : ∀ i : Fin d,
      (a (Fin.last d) : ℝ) * ((a i.castSucc : ℝ) / (a (Fin.last d) : ℝ) * x i) =
        (a i.castSucc : ℝ) * x i := fun i ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hkR]
  simp_rw [h1]; ring

private lemma findPivotEq_some_spec {d : ℕ} (c : List (PosLit (d + 1))) (v : Fin d → ℚ) (c₀ : ℚ)
    (hpiv : findPivotEq c = some (v, c₀)) :
    (∃ l ∈ c, ∀ (x : Fin d → ℝ) (y : ℝ),
      l.Eval (Fin.snoc x y) → y = (c₀ : ℝ) + ∑ i : Fin d, (v i : ℝ) * x i) ∧
    (∀ (x : Fin d → ℝ) (y : ℝ), y = (c₀ : ℝ) + ∑ i : Fin d, (v i : ℝ) * x i →
        ∀ l ∈ c, l.Eval (Fin.snoc x y) ↔ (substPosLit v c₀ l).Eval x) := by
  refine ⟨?_, fun x y hy l _ ↦ (eval_substPosLit v c₀ l x y hy).symm⟩
  induction c with
  | nil => simp [findPivotEq] at hpiv
  | cons l rest ih =>
      cases l with
      | lt a b => obtain ⟨l₀, hl₀, hs⟩ := ih hpiv; exact ⟨l₀, List.mem_cons_of_mem _ hl₀, hs⟩
      | eq a b =>
          simp only [findPivotEq] at hpiv; split_ifs at hpiv with hk
          · obtain ⟨l₀, hl₀, hs⟩ := ih hpiv; exact ⟨l₀, List.mem_cons_of_mem _ hl₀, hs⟩
          · injection hpiv with hp; injection hp with hv hc₀
            refine ⟨.eq a b, List.mem_cons_self, fun x y hl ↦ ?_⟩
            have hz := sum_snoc_pivot a b hk x y
            rw [sub_eq_zero.mpr hl] at hz
            have hkR : (a (Fin.last d) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hk
            rw [← hv, ← hc₀]; exact sub_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_left hkR)

private def splitLits {d : ℕ} : List (PosLit (d + 1)) →
    List (PosLit d) × List ((Fin d → ℚ) × ℚ) × List ((Fin d → ℚ) × ℚ)
  | [] => ([], [], [])
  | .eq a b :: rest =>
      let (indep, lower, upper) := splitLits rest; (.eq (Fin.init a) b :: indep, lower, upper)
  | .lt a b :: rest =>
      let (indep, lower, upper) := splitLits rest; let k := a (Fin.last d)
      if k = 0 then (.lt (Fin.init a) b :: indep, lower, upper)
      else if k < 0 then (indep, (fun i ↦ -(Fin.init a i / k), b / k) :: lower, upper)
      else (indep, lower, (fun i ↦ -(Fin.init a i / k), b / k) :: upper)

private lemma posLit_lt_snoc_iff {d : ℕ} (a : Fin (d + 1) → ℚ) (b : ℚ) (x : Fin d → ℝ) (y : ℝ)
    (hk : a (Fin.last d) ≠ 0) :
    let rhs := ((b / a (Fin.last d) : ℚ) : ℝ) +
      ∑ i : Fin d, ((-(Fin.init a i / a (Fin.last d)) : ℚ) : ℝ) * x i
    ((0 < a (Fin.last d) → ((PosLit.lt a b).Eval (Fin.snoc x y) ↔ y < rhs)) ∧
     (a (Fin.last d) < 0 → ((PosLit.lt a b).Eval (Fin.snoc x y) ↔ rhs < y))) := by
  refine ⟨fun hkpos ↦ ?_, fun hkneg ↦ ?_⟩ <;>
    simp only [PosLit.Eval] <;> rw [← sub_lt_zero, sum_snoc_pivot a b hk x y, mul_neg_iff]
  · have hpos : (0 : ℝ) < (a (Fin.last d) : ℝ) := by exact_mod_cast hkpos
    exact ⟨fun h ↦ h.elim (fun p ↦ sub_neg.mp p.2) (fun p ↦ by linarith),
      fun h ↦ Or.inl ⟨hpos, sub_neg.mpr h⟩⟩
  · have hneg : (a (Fin.last d) : ℝ) < 0 := by exact_mod_cast hkneg
    exact ⟨fun h ↦ h.elim (fun p ↦ by linarith) (fun p ↦ sub_pos.mp p.2),
      fun h ↦ Or.inr ⟨hneg, sub_pos.mpr h⟩⟩

private lemma splitLits_spec {d : ℕ} (c : List (PosLit (d + 1)))
    (hno_eq : findPivotEq c = none) (x : Fin d → ℝ) (y : ℝ) :
    (∀ l ∈ c, l.Eval (Fin.snoc x y)) ↔
      (∀ l ∈ (splitLits c).1, l.Eval x) ∧
      (∀ p ∈ (splitLits c).2.1, (p.2 : ℝ) + ∑ i : Fin d, (p.1 i : ℝ) * x i < y) ∧
      (∀ p ∈ (splitLits c).2.2, y < (p.2 : ℝ) + ∑ i : Fin d, (p.1 i : ℝ) * x i) := by
  induction c with
  | nil => simp [splitLits]
  | cons l rest ih =>
      cases l with
      | eq a b =>
          simp only [findPivotEq] at hno_eq; split_ifs at hno_eq with hk
          have heq : (PosLit.eq a b).Eval (Fin.snoc x y) ↔ (PosLit.eq (Fin.init a) b).Eval x := by
            simp [PosLit.Eval, Fin.sum_univ_castSucc, Fin.init_def, hk]
          simp only [splitLits, List.mem_cons, forall_eq_or_imp, heq, ih hno_eq]; tauto
      | lt a b =>
          simp only [findPivotEq] at hno_eq; have ih' := ih hno_eq; simp only [splitLits]
          split_ifs with hk0 hkneg
          · have hlt : (PosLit.lt a b).Eval (Fin.snoc x y) ↔ (PosLit.lt (Fin.init a) b).Eval x := by
              simp [PosLit.Eval, Fin.sum_univ_castSucc, Fin.init_def, hk0]
            simp only [List.mem_cons, forall_eq_or_imp, hlt, ih']; tauto
          · simp only [List.mem_cons, forall_eq_or_imp,
              (posLit_lt_snoc_iff a b x y (ne_of_lt hkneg)).2 hkneg, ih']; tauto
          · simp only [List.mem_cons, forall_eq_or_imp, (posLit_lt_snoc_iff a b x y hk0).1
              (lt_of_le_of_ne (not_lt.mp hkneg) (Ne.symm hk0)), ih']; tauto

private def elimPairs {d : ℕ} (lower upper : List ((Fin d → ℚ) × ℚ)) : List (LinIneqFormula d) :=
  lower.flatMap fun pA ↦ upper.map fun pB ↦ .atom (fun i ↦ pA.1 i - pB.1 i) .lt (pB.2 - pA.2)

private lemma eval_bigAnd_elimPairs {d : ℕ} (lower upper : List ((Fin d → ℚ) × ℚ))
    (x : Fin d → ℝ) :
    (LinIneqFormula.bigAnd (elimPairs lower upper)).Eval x ↔
      ∀ pA ∈ lower, ∀ pB ∈ upper,
        ((pA.2 : ℝ) + ∑ i : Fin d, (pA.1 i : ℝ) * x i) <
          ((pB.2 : ℝ) + ∑ i : Fin d, (pB.1 i : ℝ) * x i) := by
  rw [LinIneqFormula.eval_bigAnd]; simp only [elimPairs, List.mem_flatMap, List.mem_map]
  refine ⟨fun h pA hpA pB hpB ↦ ?_, fun h _ ⟨pA, hpA, pB, hpB, heq⟩ ↦ ?_⟩
  · have h1 := h _ ⟨pA, hpA, pB, hpB, rfl⟩
    simp only [LinIneqFormula.eval_atom, LinRelOp.eval_lt, Rat.cast_sub, sub_mul,
      Finset.sum_sub_distrib] at h1; linarith
  · subst heq; simp only [LinIneqFormula.eval_atom, LinRelOp.eval_lt, Rat.cast_sub, sub_mul,
      Finset.sum_sub_distrib]; linarith [h pA hpA pB hpB]

private def elimConj {d : ℕ} (c : List (PosLit (d + 1))) : LinIneqFormula d :=
  match findPivotEq c with
  | some (v, c₀) => .bigAnd (c.map fun l ↦ (substPosLit v c₀ l).toFormula)
  | none => .and (.bigAnd ((splitLits c).1.map PosLit.toFormula))
      (.bigAnd (elimPairs (splitLits c).2.1 (splitLits c).2.2))

private lemma eval_elimConj {d : ℕ} (c : List (PosLit (d + 1))) (x : Fin d → ℝ) :
    (elimConj c).Eval x ↔ ∃ y : ℝ, ∀ l ∈ c, l.Eval (Fin.snoc x y) := by
  unfold elimConj
  cases hpiv : findPivotEq c with
  | some p =>
      rcases p with ⟨v, c₀⟩
      obtain ⟨⟨l₀, hl₀, hsol⟩, hsubst⟩ := findPivotEq_some_spec c v c₀ hpiv
      simp only [LinIneqFormula.eval_bigAnd, List.mem_map, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂, PosLit.eval_toFormula]
      exact ⟨fun h ↦ ⟨(c₀ : ℝ) + ∑ i, (v i : ℝ) * x i,
          fun l hl ↦ (hsubst x _ rfl l hl).mpr (h l hl)⟩,
        fun ⟨y, hy⟩ l hl ↦ (hsubst x y (hsol x y (hy l₀ hl₀)) l hl).mp (hy l hl)⟩
  | none =>
      rw [LinIneqFormula.eval_and, eval_bigAnd_elimPairs, LinIneqFormula.eval_bigAnd]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        PosLit.eval_toFormula, splitLits_spec c hpiv]
      have hLU := exists_lt_and_lt_iff_forall_lt
        ((splitLits c).2.1.map fun p ↦ (p.2 : ℝ) + ∑ i : Fin d, (p.1 i : ℝ) * x i)
        ((splitLits c).2.2.map fun p ↦ (p.2 : ℝ) + ∑ i : Fin d, (p.1 i : ℝ) * x i)
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hLU
      exact ⟨fun ⟨h1, h2⟩ ↦ let ⟨y, hy⟩ := hLU.mpr h2; ⟨y, h1, hy.1, hy.2⟩,
        fun ⟨y, h1, h2, h3⟩ ↦ ⟨h1, hLU.mp ⟨y, h2, h3⟩⟩⟩

private def elimExists1 {d : ℕ} (φ : LinIneqFormula (d + 1)) : LinIneqFormula d :=
  .bigOr ((toDNF false φ).map elimConj)

private lemma eval_elimExists1 {d : ℕ} (φ : LinIneqFormula (d + 1)) (x : Fin d → ℝ) :
    (elimExists1 φ).Eval x ↔ ∃ y : ℝ, φ.Eval (Fin.snoc x y) := by
  simp only [elimExists1, LinIneqFormula.eval_bigOr, List.mem_map, exists_exists_and_eq_and,
    eval_elimConj]
  have hd : ∀ y, φ.Eval (Fin.snoc x y) ↔ ∃ c ∈ toDNF false φ, ∀ l ∈ c, l.Eval (Fin.snoc x y) :=
    fun y ↦ by simpa [evalDNF] using (eval_toDNF false φ (Fin.snoc x y)).symm
  simp only [hd]; tauto

/-- Remark 7.5: constructive Fourier–Motzkin quantifier elimination. -/
def FOLinIneqFormula.elimQuantifiers : ∀ {d : ℕ}, FOLinIneqFormula d → LinIneqFormula d
  | _, .atom a op b => .atom a op b | _, .top => .top | _, .bot => .bot
  | _, .not φ => .not (elimQuantifiers φ)
  | _, .and φ ψ => .and (elimQuantifiers φ) (elimQuantifiers ψ)
  | _, .or φ ψ => .or (elimQuantifiers φ) (elimQuantifiers ψ)
  | _, .existsQ φ => elimExists1 (elimQuantifiers φ)
  | _, .forallQ φ => .not (elimExists1 (.not (elimQuantifiers φ)))

theorem FOLinIneqFormula.eval_elimQuantifiers :
    ∀ {d : ℕ} (φ : FOLinIneqFormula d) (x : Fin d → ℝ),
      (FOLinIneqFormula.elimQuantifiers φ).Eval x ↔ φ.Eval x
  | _, .atom _ _ _, _ | _, .top, _ | _, .bot, _ => Iff.rfl
  | _, .not φ, x => not_congr (eval_elimQuantifiers φ x)
  | _, .and φ ψ, x => and_congr (eval_elimQuantifiers φ x) (eval_elimQuantifiers ψ x)
  | _, .or φ ψ, x => or_congr (eval_elimQuantifiers φ x) (eval_elimQuantifiers ψ x)
  | _, .existsQ φ, x => by
      rw [elimQuantifiers, eval_elimExists1]
      exact exists_congr fun y ↦ eval_elimQuantifiers φ (Fin.snoc x y)
  | _, .forallQ φ, x => by
      rw [elimQuantifiers, LinIneqFormula.eval_not, eval_elimExists1]
      simp only [LinIneqFormula.eval_not, eval_elimQuantifiers, not_exists, not_not, eval_forallQ]

/-- Prefix existential quantifier block over `Fin m`. -/
def FOLinIneqFormula.existsBlocks : ∀ {d : ℕ} (m : ℕ), FOLinIneqFormula (d + m) → FOLinIneqFormula d
  | _, 0, φ => φ | _, m + 1, φ => existsBlocks m (.existsQ φ)

/-- Prefix universal quantifier block over `Fin m`. -/
def FOLinIneqFormula.forallBlocks : ∀ {d : ℕ} (m : ℕ), FOLinIneqFormula (d + m) → FOLinIneqFormula d
  | _, 0, φ => φ | _, m + 1, φ => forallBlocks m (.forallQ φ)

private lemma fin_append_elim0 {d : ℕ} (x : Fin d → ℝ) : Fin.append x Fin.elim0 = x :=
  funext fun i ↦ Fin.append_left x Fin.elim0 i

private lemma fin_append_snoc {d m : ℕ} (x : Fin d → ℝ) (u : Fin m → ℝ) (y : ℝ) :
    Fin.append x (Fin.snoc (α := fun _ ↦ ℝ) u y) =
      Fin.snoc (α := fun _ ↦ ℝ) (Fin.append x u) y := by
  ext idx; refine Fin.lastCases ?_ (Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_)) idx
  · change Fin.append x (Fin.snoc (α := fun _ ↦ ℝ) u y) (Fin.natAdd d (Fin.last m)) =
      Fin.snoc (α := fun _ ↦ ℝ) (Fin.append x u) y (Fin.last (d + m))
    rw [Fin.append_right, Fin.snoc_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]; exact (Fin.append_left _ _ i).trans (Fin.append_left _ _ i).symm
  · change Fin.append x (Fin.snoc (α := fun _ ↦ ℝ) u y) (Fin.natAdd d k.castSucc) = _
    rw [Fin.append_right, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_right]

@[simp] theorem FOLinIneqFormula.eval_existsBlocks :
    ∀ {d : ℕ} (m : ℕ) (φ : FOLinIneqFormula (d + m)) (x : Fin d → ℝ),
      (FOLinIneqFormula.existsBlocks m φ).Eval x ↔ ∃ u : Fin m → ℝ, φ.Eval (Fin.append x u)
  | _, 0, φ, x => ⟨fun h ↦ ⟨Fin.elim0, by rwa [fin_append_elim0]⟩,
    fun ⟨u, hu⟩ ↦ by rwa [Subsingleton.elim u Fin.elim0, fin_append_elim0] at hu⟩
  | _, m + 1, φ, x => by
      rw [existsBlocks, eval_existsBlocks m (.existsQ φ) x]
      exact ⟨fun ⟨u, y, hy⟩ ↦ ⟨Fin.snoc u y, by rwa [fin_append_snoc]⟩,
        fun ⟨u', hu'⟩ ↦ ⟨Fin.init u', u' (Fin.last m), by
          rw [← fin_append_snoc, Fin.snoc_init_self]; exact hu'⟩⟩

@[simp] theorem FOLinIneqFormula.eval_forallBlocks :
    ∀ {d : ℕ} (m : ℕ) (φ : FOLinIneqFormula (d + m)) (x : Fin d → ℝ),
      (FOLinIneqFormula.forallBlocks m φ).Eval x ↔ ∀ u : Fin m → ℝ, φ.Eval (Fin.append x u)
  | _, 0, φ, x => ⟨fun h u ↦ by rw [Subsingleton.elim u Fin.elim0, fin_append_elim0]; exact h,
    fun h ↦ by have h0 := h Fin.elim0; rwa [fin_append_elim0] at h0⟩
  | _, m + 1, φ, x => by
      rw [forallBlocks, eval_forallBlocks m (.forallQ φ) x]
      exact ⟨fun h u' ↦ by rw [← Fin.snoc_init_self u', fin_append_snoc]; exact h _ _,
        fun h u y ↦ by rw [← fin_append_snoc]; exact h (Fin.snoc u y)⟩

theorem isLocallyDefinableLinIneq_of_exists_fo {d : ℕ} {P : (Fin d → ℝ) → Prop}
    (hP : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ ψ : FOLinIneqFormula d, ∀ x ∈ K, P x ↔ ψ.Eval x) :
    IsLocallyDefinableLinIneq P := fun K hK ↦
  let ⟨ψ, hψ⟩ := hP K hK
  ⟨FOLinIneqFormula.elimQuantifiers ψ,
    fun x hx ↦ (hψ x hx).trans (FOLinIneqFormula.eval_elimQuantifiers ψ x).symm⟩

private def LinIneqFormula.liftRight {d : ℕ} (m : ℕ) (φ : LinIneqFormula m) :
    LinIneqFormula (d + m) :=
  φ.substAffine (fun j idx ↦ if idx = Fin.natAdd d j then 1 else 0) 0

private lemma LinIneqFormula.eval_liftRight {d m : ℕ} (φ : LinIneqFormula m)
    (x : Fin d → ℝ) (u : Fin m → ℝ) :
    (φ.liftRight (d := d) m).Eval (Fin.append x u) ↔ φ.Eval u := by
  rw [liftRight, eval_substAffine]
  suffices h : (fun j ↦ ((0 : Fin m → ℚ) j : ℝ) + ∑ idx : Fin (d + m),
      ((if idx = Fin.natAdd d j then (1 : ℚ) else 0 : ℚ) : ℝ) * Fin.append x u idx) = u by rw [h]
  ext j; simp only [Pi.zero_apply, Rat.cast_zero, zero_add]
  rw [Finset.sum_eq_single (Fin.natAdd d j) (fun _ _ h ↦ by simp [h])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [Fin.append_right]

private lemma isCompact_fin_append_prod {d m : ℕ} {K : Set (Fin d → ℝ)} {C : Set (Fin m → ℝ)}
    (hK : IsCompact K) (hC : IsCompact C) :
    IsCompact ((fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ Fin.append p.1 p.2) '' (K ×ˢ C)) :=
  (hK.prod hC).image <| continuous_pi <| Fin.addCases
    (fun i ↦ by
      simpa [Function.comp_def, Fin.append_left] using (continuous_apply i).comp continuous_fst)
    (fun j ↦ by
      simpa [Function.comp_def, Fin.append_right] using (continuous_apply j).comp continuous_snd)

theorem isLocallyDefinableLinIneq_forall_mem_of_isCompact {d m : ℕ}
    {Q : (Fin (d + m) → ℝ) → Prop} (hQ : IsLocallyDefinableLinIneq Q)
    {B C : Set (Fin m → ℝ)} (hC : IsCompact C) (hBC : B ⊆ C)
    (hB_def : ∃ φB : LinIneqFormula m, ∀ u : Fin m → ℝ, u ∈ B ↔ φB.Eval u) :
    IsLocallyDefinableLinIneq (fun x : Fin d → ℝ ↦ ∀ u ∈ B, Q (Fin.append x u)) :=
  let ⟨φB, hφB⟩ := hB_def
  isLocallyDefinableLinIneq_of_exists_fo fun K hK ↦ by
    obtain ⟨ψ, hψ⟩ := hQ _ (isCompact_fin_append_prod hK hC)
    refine ⟨FOLinIneqFormula.forallBlocks m
      (.imp (.ofLinIneq (φB.liftRight m)) (.ofLinIneq ψ)), fun x hx ↦ ?_⟩
    rw [FOLinIneqFormula.eval_forallBlocks]; refine forall_congr' fun u ↦ ?_
    simp only [FOLinIneqFormula.eval_imp, FOLinIneqFormula.eval_ofLinIneq,
      LinIneqFormula.eval_liftRight, ← hφB u]
    exact imp_congr_right fun huB ↦ hψ (Fin.append x u) ⟨(x, u), ⟨hx, hBC huB⟩, rfl⟩

theorem isLocallyDefinableLinIneq_exists_mem_of_isCompact {d m : ℕ}
    {Q : (Fin (d + m) → ℝ) → Prop} (hQ : IsLocallyDefinableLinIneq Q)
    {B C : Set (Fin m → ℝ)} (hC : IsCompact C) (hBC : B ⊆ C)
    (hB_def : ∃ φB : LinIneqFormula m, ∀ u : Fin m → ℝ, u ∈ B ↔ φB.Eval u) :
    IsLocallyDefinableLinIneq (fun x : Fin d → ℝ ↦ ∃ u ∈ B, Q (Fin.append x u)) :=
  (isLocallyDefinableLinIneq_forall_mem_of_isCompact hQ.not hC hBC hB_def).not.congr fun _ ↦ by simp

private lemma isDefinable_Ico_pi (m : ℕ) :
    ∃ φB : LinIneqFormula m, ∀ u : Fin m → ℝ,
      u ∈ Set.pi Set.univ (fun _ : Fin m ↦ Set.Ico (0 : ℝ) 1) ↔ φB.Eval u := by
  refine ⟨.finsetAnd Finset.univ fun j ↦
    .and (.atom (Pi.single j 1) .ge 0) (.atom (Pi.single j 1) .lt 1), fun u ↦ ?_⟩
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ico,
    LinIneqFormula.eval_finsetAnd, Finset.mem_univ, LinIneqFormula.eval_and,
    LinIneqFormula.eval_atom, LinRelOp.eval_ge, LinRelOp.eval_lt, Rat.cast_zero, Rat.cast_one]
  refine forall_congr' fun j ↦ ?_
  rw [Finset.sum_eq_single j (fun _ _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (by simp)]; simp

theorem isLocallyDefinableLinIneq_forall_mem_Ico_pi {d m : ℕ}
    {Q : (Fin (d + m) → ℝ) → Prop} (hQ : IsLocallyDefinableLinIneq Q) :
    IsLocallyDefinableLinIneq (fun x : Fin d → ℝ ↦
      ∀ u ∈ Set.pi Set.univ (fun _ : Fin m ↦ Set.Ico (0 : ℝ) 1), Q (Fin.append x u)) :=
  isLocallyDefinableLinIneq_forall_mem_of_isCompact hQ
    (isCompact_pi_infinite fun _ : Fin m ↦ (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))
    (fun _ hu j ↦ Set.Ico_subset_Icc_self (hu j trivial)) (isDefinable_Ico_pi m)

theorem isLocallyDefinableLinIneq_exists_mem_Ico_pi {d m : ℕ}
    {Q : (Fin (d + m) → ℝ) → Prop} (hQ : IsLocallyDefinableLinIneq Q) :
    IsLocallyDefinableLinIneq (fun x : Fin d → ℝ ↦
      ∃ u ∈ Set.pi Set.univ (fun _ : Fin m ↦ Set.Ico (0 : ℝ) 1), Q (Fin.append x u)) :=
  (isLocallyDefinableLinIneq_forall_mem_Ico_pi hQ.not).not.congr fun _ ↦ by simp

/-- Explicit example from Remark 7.5 (`ptc_variants.tex:736-738`). -/
theorem remark_7_5_example_real (x : ℝ) :
    (∃ y : ℝ, x + y < 1 ∧ y - x < 1 ∧ y > 0) ↔ (-1 < x ∧ x < 1) := by
  let φ : FOLinIneqFormula 1 :=
    .existsQ (.and (.atom ![1, 1] .lt 1) (.and (.atom ![-1, 1] .lt 1) (.atom ![0, 1] .gt 0)))
  have hqe : (FOLinIneqFormula.elimQuantifiers φ).Eval (fun _ ↦ x) ↔
      (∃ y : ℝ, x + y < 1 ∧ y - x < 1 ∧ y > 0) := by
    rw [FOLinIneqFormula.eval_elimQuantifiers]
    refine exists_congr fun y ↦ ?_
    have hsum : ∀ a : Fin 2 → ℚ, (∑ i : Fin 2, (a i : ℝ) *
        Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 1 ↦ x) y i) = (a 0 : ℝ) * x + (a 1 : ℝ) * y :=
      fun a ↦ by rw [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.sum_univ_one, Fin.snoc_castSucc]; rfl
    simp only [FOLinIneqFormula.eval_and, FOLinIneqFormula.eval_atom, LinRelOp.eval_lt,
      LinRelOp.eval_gt, hsum, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.cast_one,
      Rat.cast_neg, Rat.cast_zero, one_mul, zero_mul, zero_add]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, h3⟩⟩
  refine ⟨fun ⟨y, h1, h2, h3⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hax : |x| < 1 := abs_lt.mpr ⟨h1, h2⟩
  exact hqe.mp (hqe.mpr ⟨(1 - |x|) / 2, by linarith [le_abs_self x],
    by linarith [neg_abs_le x], by linarith⟩)

/-! ### 6. $\mathrm{Hom}_1(\mathbb{Q}^{d+1}, k)$ and Non-Degenerate Rationalization -/

/-- The space $\mathrm{Hom}_1(\mathbb{Q}^{d+1}, k)$ of $\mathbb{Q}$-linear maps
$\Phi : \mathbb{Q}^{d+1} \to k$ with $\Phi(e_0) = 1$. -/
abbrev Hom1 (d : ℕ) (k : Type*) [Field k] [CharZero k] : Type _ :=
  {Φ : (Fin (d + 1) → ℚ) →ₗ[ℚ] k // Φ (Pi.single 0 1) = 1}

/-- Canonical bijection $\mathrm{Hom}_1(\mathbb{Q}^{d+1}, k) \simeq k^d$. -/
def hom1Equiv (d : ℕ) (k : Type*) [Field k] [CharZero k] : Hom1 d k ≃ (Fin d → k) where
  toFun Φ i := Φ.1 (Pi.single i.succ 1)
  invFun v :=
    ⟨{ toFun := fun q ↦ (q 0 : k) + ∑ i : Fin d, (q i.succ : k) * v i
       map_add' := fun p q ↦ by
         simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib]; ring
       map_smul' := fun r q ↦ by
         simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, RingHom.id_apply]
         rw [Rat.smul_def, mul_add, Finset.mul_sum]; congr 1
         exact Finset.sum_congr rfl fun _ _ ↦ by ring },
     by simp⟩
  left_inv Φ := Subtype.ext <| LinearMap.ext fun q ↦ by
    change (q 0 : k) + ∑ i : Fin d, (q i.succ : k) * Φ.1 (Pi.single i.succ 1) = Φ.1 q
    have hdecomp : q = q 0 • Pi.single 0 1 + ∑ i : Fin d, q i.succ • Pi.single i.succ 1 := by
      ext j; refine Fin.cases (by simp) (fun i ↦ ?_) j
      rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i), smul_eq_mul,
        mul_zero, zero_add, Finset.sum_apply, Finset.sum_eq_single i
          (fun _ _ hr ↦ by simp [Fin.succ_inj.ne.mpr hr.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    conv_rhs => rw [hdecomp]
    rw [map_add, map_sum, LinearMap.map_smul, Φ.2, Rat.smul_def, mul_one]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.map_smul, Rat.smul_def]
  right_inv v := by
    ext i
    change ((Pi.single (M := fun _ ↦ ℚ) i.succ (1 : ℚ) 0 : ℚ) : k) +
      ∑ j : Fin d, ((Pi.single (M := fun _ ↦ ℚ) i.succ (1 : ℚ) j.succ : ℚ) : k) * v j = v i
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm, Rat.cast_zero, zero_add,
      Finset.sum_eq_single i (fun _ _ hr ↦ by simp [Fin.succ_inj.ne.mpr hr])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp

@[simp] lemma hom1Equiv_apply {d : ℕ} {k : Type*} [Field k] [CharZero k] (Φ : Hom1 d k)
    (i : Fin d) : hom1Equiv d k Φ i = Φ.1 (Pi.single i.succ 1) := by rfl

@[simp] lemma hom1Equiv_symm_apply {d : ℕ} {k : Type*} [Field k] [CharZero k] (v : Fin d → k)
    (q : Fin (d + 1) → ℚ) :
    ((hom1Equiv d k).symm v).1 q = (q 0 : k) + ∑ i : Fin d, (q i.succ : k) * v i := by rfl

theorem hom1_ratCast_apply {d : ℕ} (ΦQ : Hom1 d ℚ) (q : Fin (d + 1) → ℚ) :
    ((hom1Equiv d ℝ).symm (fun i ↦ (ΦQ.1 (Pi.single i.succ 1) : ℝ))).1 q = (ΦQ.1 q : ℝ) := by
  have h2 := congrArg (fun Ψ : Hom1 d ℚ ↦ (Ψ.1 q : ℝ)) ((hom1Equiv d ℚ).left_inv ΦQ)
  change ((q 0 + ∑ i : Fin d, q i.succ * ΦQ.1 (Pi.single i.succ 1) : ℚ) : ℝ) = _ at h2
  push_cast at h2; simpa [hom1Equiv_symm_apply] using h2

/-- $p$-adic valuation criterion (`ptc_variants.tex:766`) preventing integer affine relations. -/
theorem not_int_linComb_of_padicValRat_lt {p : ℕ} [hp : Fact p.Prime] {a b : ℚ}
    (hb0 : b ≠ 0) (hb_neg : padicValRat p b < 0)
    (hba : a = 0 ∨ padicValRat p b < padicValRat p a) :
    ∀ m n : ℤ, b ≠ m * a + n := by
  intro m n heq
  have h_int : ∀ z : ℤ, 0 ≤ padicValRat p (z : ℚ) := fun z ↦ by
    rcases Int.natAbs_eq z with hz | hz
    · rw [hz, Int.cast_natCast]; exact zero_le_padicValRat_of_nat _
    · rw [hz, Int.cast_neg, Int.cast_natCast, padicValRat.neg]; exact zero_le_padicValRat_of_nat _
  by_cases hn : n = 0
  · subst hn; simp only [Int.cast_zero, add_zero] at heq
    have hm0 : m ≠ 0 := by rintro rfl; simp [hb0] at heq
    have ha0 : a ≠ 0 := by rintro rfl; simp [hb0] at heq
    rw [heq, padicValRat.mul (Int.cast_ne_zero.mpr hm0) ha0] at hba
    linarith [hba.resolve_left ha0, h_int m]
  · by_cases hma : (m : ℚ) * a = 0
    · rw [hma, zero_add] at heq; rw [heq] at hb_neg; linarith [h_int n]
    · have hmul : padicValRat p b < padicValRat p ((m : ℚ) * a) := by
        rw [padicValRat.mul (left_ne_zero_of_mul hma) (right_ne_zero_of_mul hma)]
        linarith [hba.resolve_left (right_ne_zero_of_mul hma), h_int m]
      have hmin := padicValRat.min_le_padicValRat_add (p := p) (q := (m : ℚ) * a) (r := (n : ℚ))
        (by rwa [← heq])
      rw [← heq] at hmin; exact absurd (lt_min hmul (hb_neg.trans_le (h_int n))) (not_lt.mpr hmin)

private lemma exists_two_by_two_minor_ne_zero {d : ℕ} (α β : Fin (d + 1) → ℚ)
    (hind : LinearIndependent ℚ ![α, β, Pi.single 0 1]) :
    ∃ i₁ i₂ : Fin d, α i₁.succ * β i₂.succ - α i₂.succ * β i₁.succ ≠ 0 := by
  let α' : Fin d → ℚ := fun i ↦ α i.succ; let β' : Fin d → ℚ := fun i ↦ β i.succ
  have hind' : ∀ c₀ c₁ : ℚ, c₀ • α' + c₁ • β' = 0 → c₀ = 0 ∧ c₁ = 0 := fun c₀ c₁ hc ↦ by
    have hw0 : c₀ • α + c₁ • β + (-(c₀ * α 0 + c₁ * β 0)) • Pi.single 0 1 = 0 := by
      ext j; refine Fin.cases (by simp) (fun i ↦ ?_) j
      have hi := congrFun hc i; simp [α', β'] at hi; simp [hi]
    have hf : ∑ k : Fin 3,
        (![c₀, c₁, -(c₀ * α 0 + c₁ * β 0)] k) • (![α, β, Pi.single 0 1] k) = 0 := by
      rw [Fin.sum_univ_three]; simpa [add_assoc] using hw0
    exact ⟨Fintype.linearIndependent_iff.mp hind _ hf 0,
      Fintype.linearIndependent_iff.mp hind _ hf 1⟩
  by_contra h; push Not at h
  by_cases hα : α' = 0
  · exact one_ne_zero (hind' 1 0 (by simp [hα])).1
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hα
    have hdep : β' i₀ • α' + (-α' i₀) • β' = 0 := by
      ext i; have hdet := sub_eq_zero.mp (h i₀ i); simp only [Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply, α', β'] at hdet ⊢; linarith
    exact hi₀ (neg_eq_zero.mp (hind' (β' i₀) (-α' i₀) hdep).2)

private lemma exists_distinct_primes_gt (J B : ℕ) :
    ∃ p : Fin J → ℕ, (∀ j : Fin J, Nat.Prime (p j)) ∧ (∀ j : Fin J, B < p j) ∧
      Pairwise (fun j₁ j₂ ↦ Nat.Coprime (p j₁) (p j₂)) := by
  let seq : ℕ → ℕ := Nat.rec (Nat.find (Nat.exists_infinite_primes (B + 2)))
    (fun _ prev ↦ Nat.find (Nat.exists_infinite_primes (prev + 1)))
  have hstep : ∀ k, seq k < seq (k + 1) ∧ Nat.Prime (seq (k + 1)) := fun k ↦
    let hs := Nat.find_spec (Nat.exists_infinite_primes (seq k + 1))
    ⟨by have hle : seq k + 1 ≤ seq (k + 1) := hs.1; omega, hs.2⟩
  have h0 := Nat.find_spec (Nat.exists_infinite_primes (B + 2))
  have hp : ∀ n, Nat.Prime (seq n) := fun n ↦ match n with | 0 => h0.2 | k + 1 => (hstep k).2
  have hgt : ∀ n, B < seq n := fun n ↦ by
    induction n with
    | zero => have hle : B + 2 ≤ seq 0 := h0.1; omega
    | succ k ih => exact ih.trans (hstep k).1
  have hmono : StrictMono seq := strictMono_nat_of_lt_succ fun k ↦ (hstep k).1
  refine ⟨fun j ↦ seq j.1, fun j ↦ hp j.1, fun j ↦ hgt j.1, fun j₁ j₂ hne ↦ ?_⟩
  exact (hp j₁.1).coprime_iff_not_dvd.mpr fun hd ↦ hmono.injective.ne (Fin.val_injective.ne hne)
    (((hp j₂.1).eq_one_or_self_of_dvd _ hd).resolve_left (hp j₁.1).ne_one)

private lemma zmod_mul_inv_cancel {p : ℕ} (hp : p.Prime) {x : ZMod p} (hx : x ≠ 0) :
    x * x⁻¹ = 1 := by
  rw [ZMod.mul_inv_eq_gcd, (hp.coprime_iff_not_dvd.mpr fun hd ↦ hx ?_).symm, Nat.cast_one]
  have h0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hd (@ZMod.val_lt p ⟨hp.ne_zero⟩ x)
  rw [← @ZMod.natCast_zmod_val p ⟨hp.ne_zero⟩ x, h0, Nat.cast_zero]

private lemma exists_zmod_minor_sol {p d : ℕ} (hp : p.Prime) (A B : Fin (d + 1) → ℤ)
    (i₁ i₂ : Fin d) (hΔ : A i₁.succ * B i₂.succ - A i₂.succ * B i₁.succ ≠ 0)
    (hΔ_lt : (A i₁.succ * B i₂.succ - A i₂.succ * B i₁.succ).natAbs < p) :
    ∃ r : Fin d → ZMod p,
      (∑ i : Fin d, (A i.succ : ZMod p) * r i = 0) ∧
      (∑ i : Fin d, (B i.succ : ZMod p) * r i = 1) := by
  let Δ : ℤ := A i₁.succ * B i₂.succ - A i₂.succ * B i₁.succ
  have hi_ne : i₁ ≠ i₂ := fun heq ↦ hΔ (by simp [heq])
  have hΔ_ndvd : ¬ ((p : ℤ) ∣ Δ) := fun hd ↦
    Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hΔ) hΔ_lt (Int.ofNat_dvd_left.mp hd)
  let det : ZMod p := (Δ : ZMod p)
  have hdet : det ≠ 0 := fun h0 ↦ hΔ_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd Δ p).mp h0)
  let a₁ : ZMod p := (A i₁.succ : ZMod p); let a₂ : ZMod p := (A i₂.succ : ZMod p)
  let b₁ : ZMod p := (B i₁.succ : ZMod p); let b₂ : ZMod p := (B i₂.succ : ZMod p)
  let r : Fin d → ZMod p := fun i ↦ if i = i₁ then -a₂ * det⁻¹ else if i = i₂ then a₁ * det⁻¹ else 0
  have hpair : ∀ c : Fin d → ZMod p,
      ∑ i : Fin d, c i * r i = c i₁ * (-a₂ * det⁻¹) + c i₂ * (a₁ * det⁻¹) := fun c ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ ({i₁, i₂} : Finset (Fin d)))
      (fun i _ hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                       simp [r, hi.1, hi.2]),
      Finset.sum_pair hi_ne]; simp [r, hi_ne.symm]
  refine ⟨r, by rw [hpair]; change a₁ * (-a₂ * det⁻¹) + a₂ * (a₁ * det⁻¹) = 0; ring, ?_⟩
  rw [hpair]
  calc b₁ * (-a₂ * det⁻¹) + b₂ * (a₁ * det⁻¹) = (a₁ * b₂ - a₂ * b₁) * det⁻¹ := by ring
    _ = det * det⁻¹ := by simp [det, Δ, a₁, a₂, b₁, b₂]
    _ = 1 := zmod_mul_inv_cancel hp hdet

/-- Proposition 7.6: non-degenerate rationalization in
$\mathrm{Hom}_1(\mathbb{Q}^{d+1}, \mathbb{R})$ avoiding integer-affine dependencies. Following the
$p$-adic neighborhood strategy in `ptc_variants.tex:755-776`, we select distinct primes $p_j$
coprime to a common denominator $M$ and nonzero $2 \times 2$ minors of $(\alpha_j, \beta_j)$ and
realize $\Phi^{\mathbb{Q}}$ via a CRT congruence coset of denominator $P(1 + NP)$. -/
theorem exists_rat_hom1_nondeg (d J : ℕ)
    (α β : Fin J → (Fin (d + 1) → ℚ))
    (hind : ∀ j : Fin J, LinearIndependent ℚ ![α j, β j, Pi.single 0 1])
    {P : Hom1 d ℝ → Prop}
    (hP : IsLocallyDefinableLinIneq (fun x : Fin d → ℝ ↦ P ((hom1Equiv d ℝ).symm x)))
    (hΦ : ∃ Φ : Hom1 d ℝ, Function.Injective Φ.1 ∧ P Φ) :
    ∃ ΦQ : Hom1 d ℚ,
      P ((hom1Equiv d ℝ).symm (fun i ↦ (ΦQ.1 (Pi.single i.succ 1) : ℝ))) ∧
      ∀ j : Fin J, ∀ m n : ℤ, ΦQ.1 (β j) ≠ m * ΦQ.1 (α j) + n := by
  obtain ⟨Φ, hΦ_inj, hΦ_P⟩ := hΦ; let xR : Fin d → ℝ := hom1Equiv d ℝ Φ
  have hxR_indep : ∀ (c₀ : ℚ) (c : Fin d → ℚ),
      (c₀ : ℝ) + ∑ i : Fin d, (c i : ℝ) * xR i = 0 → c₀ = 0 ∧ ∀ i : Fin d, c i = 0 := by
    intro c₀ c hsum; let q : Fin (d + 1) → ℚ := Fin.cons c₀ c
    have hΦq : Φ.1 q = 0 := by
      have h1 : ((hom1Equiv d ℝ).symm xR).1 q = 0 := by simpa [hom1Equiv_symm_apply, q] using hsum
      simpa [xR, Equiv.symm_apply_apply] using h1
    have hq0 := hΦ_inj (hΦq.trans (map_zero Φ.1).symm)
    exact ⟨by simpa [q] using congrFun hq0 0, fun i ↦ by simpa [q] using congrFun hq0 i.succ⟩
  obtain ⟨S, hS⟩ := hP (Metric.closedBall xR 1) (isCompact_closedBall xR 1)
  have hSxR : S.Eval xR :=
    (hS xR (Metric.mem_closedBall_self zero_le_one)).mp (by simpa [xR] using hΦ_P)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := exists_pos_forall_ball_eval_iff S xR hxR_indep
  let ε : ℝ := min δ₁ 1; have hε : 0 < ε := lt_min hδ₁ zero_lt_one
  have hball_P : ∀ x ∈ Metric.ball xR ε, P ((hom1Equiv d ℝ).symm x) := fun x hx ↦
    (hS x (Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_right _ _) hx))).mpr
      ((hball₁ x (Metric.ball_subset_ball (min_le_left _ _) hx)).mpr hSxR)
  let dens : Finset ℕ := Finset.univ.biUnion fun j : Fin J ↦
    Finset.univ.biUnion fun k : Fin (d + 1) ↦ {(α j k).den, (β j k).den}
  let M : ℕ := ∏ q ∈ dens, q
  have hM_pos : 0 < M := Finset.prod_pos fun q hq ↦ by
    simp only [dens, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and] at hq
    rcases hq with ⟨_, _, rfl | rfl⟩ <;> exact Rat.den_pos _
  have hM_dvd : ∀ (γ : Fin J → Fin (d + 1) → ℚ) (hsub : ∀ j k, (γ j k).den ∈ dens) j k,
      (M : ℚ) * γ j k = ((↑(M / (γ j k).den) * (γ j k).num : ℤ) : ℚ) := fun γ hsub j k ↦ by
    have h1 : (M : ℚ) = ((M / (γ j k).den : ℕ) : ℚ) * ((γ j k).den : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (hsub j k))).symm
    rw [h1, mul_assoc, mul_comm ((γ j k).den : ℚ) (γ j k), Rat.mul_den_eq_num]; push_cast; rfl
  let A : Fin J → Fin (d + 1) → ℤ := fun j k ↦ ↑(M / (α j k).den) * (α j k).num
  let B : Fin J → Fin (d + 1) → ℤ := fun j k ↦ ↑(M / (β j k).den) * (β j k).num
  have hA_eq : ∀ j k, (M : ℚ) * α j k = (A j k : ℚ) :=
    hM_dvd α fun j k ↦ by simp only [dens]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_insert_self _ _⟩⟩
  have hB_eq : ∀ j k, (M : ℚ) * β j k = (B j k : ℚ) :=
    hM_dvd β fun j k ↦ by simp only [dens]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, by simp⟩⟩
  have hminor : ∀ j : Fin J, ∃ i₁ i₂ : Fin d,
      A j i₁.succ * B j i₂.succ - A j i₂.succ * B j i₁.succ ≠ 0 := fun j ↦ by
    obtain ⟨i₁, i₂, hne⟩ := exists_two_by_two_minor_ne_zero (α j) (β j) (hind j)
    refine ⟨i₁, i₂, fun heq ↦ hne ?_⟩
    have h1 : (M : ℚ) ^ 2 * (α j i₁.succ * β j i₂.succ - α j i₂.succ * β j i₁.succ) = 0 := by
      calc (M : ℚ) ^ 2 * (α j i₁.succ * β j i₂.succ - α j i₂.succ * β j i₁.succ)
          = (A j i₁.succ * B j i₂.succ - A j i₂.succ * B j i₁.succ : ℤ) := by
              push_cast; rw [← hA_eq, ← hB_eq, ← hA_eq, ← hB_eq]; ring
        _ = 0 := by exact_mod_cast heq
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hM_pos.ne'))
  choose i₁ i₂ hΔ using hminor
  let Δ : Fin J → ℤ := fun j ↦ A j (i₁ j).succ * B j (i₂ j).succ - A j (i₂ j).succ * B j (i₁ j).succ
  obtain ⟨pj, hpj_prime, hpj_gt, hpj_cop⟩ :=
    exists_distinct_primes_gt J (M + ∑ j : Fin J, (Δ j).natAbs)
  choose rj hrj_A hrj_B using fun j : Fin J ↦
    exists_zmod_minor_sol (hpj_prime j) (A j) (B j) (i₁ j) (i₂ j) (hΔ j)
      (((Finset.single_le_sum (fun x _ ↦ Nat.zero_le (Δ x).natAbs) (Finset.mem_univ j)).trans
        (Nat.le_add_left _ _)).trans_lt (hpj_gt j))
  let Pprod : ℕ := ∏ j : Fin J, pj j
  have hP_pos : 0 < Pprod := Finset.prod_pos fun j _ ↦ (hpj_prime j).pos
  let _ : NeZero Pprod := ⟨hP_pos.ne'⟩
  let crtEquiv := ZMod.prodEquivPi pj hpj_cop
  let R₀ : Fin d → ZMod Pprod := fun i ↦ crtEquiv.symm (fun j ↦ rj j i)
  let r₀ : Fin d → ℤ := fun i ↦ ((R₀ i).val : ℤ)
  have hr₀_mod : ∀ (j : Fin J) (i : Fin d), (r₀ i : ZMod (pj j)) = rj j i := fun j i ↦ by
    have h1 := congrFun (crtEquiv.apply_symm_apply (fun j ↦ rj j i)) j
    rw [ZMod.prodEquivPi_apply] at h1
    rwa [← map_intCast (ZMod.castHom (Finset.dvd_prod_of_mem pj (Finset.mem_univ j))
      (ZMod (pj j))) (r₀ i), show (r₀ i : ZMod Pprod) = R₀ i by simp [r₀]]
  let C : ℝ := 1 + ∑ i : Fin d, |(r₀ i : ℝ)|
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε); let D : ℕ := 1 + N * Pprod
  have hD_pos : 0 < D := by omega
  let k : Fin d → ℤ := fun i ↦ ⌊(D : ℝ) * xR i⌋
  let z : Fin d → ℤ := fun i ↦ r₀ i + (Pprod : ℤ) * k i
  let v : Fin d → ℚ := fun i ↦ (z i : ℚ) / ((Pprod : ℚ) * (D : ℚ))
  let ΦQ : Hom1 d ℚ := (hom1Equiv d ℚ).symm v
  refine ⟨ΦQ, ?_, ?_⟩
  · refine hball_P _ ((dist_pi_lt_iff hε).mpr fun i ↦ ?_); rw [Real.dist_eq]
    have hΦi : (ΦQ.1 (Pi.single i.succ 1) : ℝ) = (v i : ℝ) := by
      change ((hom1Equiv d ℚ ΦQ i : ℚ) : ℝ) = (v i : ℝ); rw [Equiv.apply_symm_apply]
    have hPR : (0 : ℝ) < Pprod := Nat.cast_pos.mpr hP_pos
    have hDR : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
    have hC_pos : 0 < C := by
      have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (r₀ j : ℝ))
      dsimp [C]; linarith
    have hN_pos : (0 : ℝ) < N := lt_trans (div_pos hC_pos hε) hN
    have hD_gt : (N : ℝ) < D := by
      have : N + 1 ≤ D := by have := Nat.mul_le_mul_left N hP_pos; omega
      exact_mod_cast (by omega : N < D)
    have hdecomp : (v i : ℝ) - xR i =
        (r₀ i : ℝ) / ((Pprod : ℝ) * D) + ((k i : ℝ) - D * xR i) / D := by
      simp only [v, z]; push_cast; field_simp [hPR.ne', hDR.ne']; ring
    have hr₀_le : |(r₀ i : ℝ)| + 1 ≤ C := by
      have hs := Finset.single_le_sum (fun j _ ↦ abs_nonneg (r₀ j : ℝ)) (Finset.mem_univ i)
      dsimp [C]; linarith
    have hk_abs : |(k i : ℝ) - D * xR i| ≤ 1 := abs_le.mpr
      ⟨by linarith [Int.lt_floor_add_one ((D : ℝ) * xR i)],
       by linarith [Int.floor_le ((D : ℝ) * xR i)]⟩
    have ht1 : |(r₀ i : ℝ) / ((Pprod : ℝ) * D)| ≤ |(r₀ i : ℝ)| / D := by
      rw [abs_div, abs_of_pos (mul_pos hPR hDR)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hDR
        (le_mul_of_one_le_left hDR.le (by exact_mod_cast hP_pos))
    have ht2 : |((k i : ℝ) - D * xR i) / D| ≤ 1 / D := by
      rw [abs_div, abs_of_pos hDR]; exact div_le_div_of_nonneg_right hk_abs hDR.le
    rw [hΦi]
    calc |(v i : ℝ) - xR i|
        ≤ |(r₀ i : ℝ) / ((Pprod : ℝ) * D)| + |((k i : ℝ) - D * xR i) / D| :=
            hdecomp ▸ abs_add_le _ _
      _ ≤ (|(r₀ i : ℝ)| + 1) / D := by linarith [add_div |(r₀ i : ℝ)| 1 (D : ℝ)]
      _ ≤ C / D := div_le_div_of_nonneg_right hr₀_le hDR.le
      _ < C / N := div_lt_div_of_pos_left hC_pos hN_pos hD_gt
      _ < ε := by rw [div_lt_iff₀ hN_pos, mul_comm]; exact (div_lt_iff₀ hε).mp hN
  · intro j m n heq
    let Qj : ℕ := ∏ j' ∈ Finset.univ.erase j, pj j'
    have hP_split : Pprod = pj j * Qj :=
      (Finset.mul_prod_erase Finset.univ pj (Finset.mem_univ j)).symm
    have hPD_ne : (Pprod : ℚ) * D ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hP_pos.ne') (Nat.cast_ne_zero.mpr hD_pos.ne')
    have hmul_eq : ∀ (γ : Fin (d + 1) → ℚ) (G : Fin (d + 1) → ℤ),
        (∀ k, (M : ℚ) * γ k = (G k : ℚ)) → (M : ℚ) * Pprod * D * ΦQ.1 γ =
          ((G 0 * (Pprod : ℤ) * D + ∑ i : Fin d, G i.succ * z i : ℤ) : ℚ) := fun γ G hG ↦ by
      simp only [ΦQ, hom1Equiv_symm_apply, v, Rat.cast_id, mul_add, Finset.mul_sum]
      push_cast; rw [show (M : ℚ) * Pprod * D * γ 0 = (G 0 : ℚ) * Pprod * D by
        linear_combination (Pprod : ℚ) * D * hG 0]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hPD_ne]; linear_combination (z i : ℚ) * hG i.succ
    let Iα : ℤ := A j 0 * Pprod * D + ∑ i : Fin d, A j i.succ * z i
    let Iβ : ℤ := B j 0 * Pprod * D + ∑ i : Fin d, B j i.succ * z i
    have hP_zmod : (Pprod : ZMod (pj j)) = 0 :=
      (ZMod.natCast_eq_zero_iff Pprod (pj j)).mpr (Finset.dvd_prod_of_mem pj (Finset.mem_univ j))
    have hz_zmod : ∀ i : Fin d, (z i : ZMod (pj j)) = rj j i := fun i ↦ by
      simp [z, hP_zmod, hr₀_mod j i]
    have hIα_zmod : (Iα : ZMod (pj j)) = 0 := by simpa [Iα, hP_zmod, hz_zmod] using hrj_A j
    have hIβ_zmod : (Iβ : ZMod (pj j)) = 1 := by simpa [Iβ, hP_zmod, hz_zmod] using hrj_B j
    obtain ⟨Kα, hKα⟩ : (pj j : ℤ) ∣ Iα := (ZMod.intCast_zmod_eq_zero_iff_dvd Iα (pj j)).mp hIα_zmod
    have hP_cast : (Pprod : ℚ) = pj j * Qj := by exact_mod_cast hP_split
    have hMQD_α : (M : ℚ) * Qj * D * ΦQ.1 (α j) = (Kα : ℚ) := by
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (hpj_prime j).ne_zero : (pj j : ℚ) ≠ 0)
      calc (pj j : ℚ) * ((M : ℚ) * Qj * D * ΦQ.1 (α j))
          = (M : ℚ) * Pprod * D * ΦQ.1 (α j) := by rw [hP_cast]; ring
        _ = (Iα : ℚ) := hmul_eq (α j) (A j) (hA_eq j)
        _ = (pj j : ℚ) * Kα := by exact_mod_cast hKα
    have hIβ_eq : Iβ = (pj j : ℤ) * (m * Kα + n * M * Qj * D) := by
      apply Int.cast_injective (α := ℚ)
      rw [← hmul_eq (β j) (B j) (hB_eq j), heq, hP_cast]; push_cast
      linear_combination (pj j : ℚ) * m * hMQD_α
    exact (hpj_prime j).not_dvd_one ((ZMod.natCast_eq_zero_iff 1 (pj j)).mp <| by
      simpa [hIβ_eq] using hIβ_zmod.symm)

end Papers.arxiv_2505_06757
