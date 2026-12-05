module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sean Molesky, Pengning Chao, Alessio Amaolo, and Alejandro W. Rodriguez,
"Inferring Structure via Duality for Photonic Inverse Design", arXiv:2504.14083 (staged source),
https://arxiv.org/abs/2504.14083. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosDef

/-!
# Definitions for Scattering-Constrained Hermitian QCQPs and Lagrange/Sion Duality

Formalization of the foundational definitions and basic analytical/convexity properties from
Section `\S Definitions and Background` of `arXiv:2504.14083` (*Inferring Structure via Duality
for Photonic Inverse Design*).

## Main declarations

- `Matrix.hermSymm`, `Matrix.hermSymm_def`, `Matrix.hermSymm_apply`, `Matrix.isHermitian_hermSymm`,
  `Matrix.hermSymm_add`, `Matrix.hermSymm_sub`, `Matrix.hermSymm_smul`,
  `Matrix.re_star_dotProduct_hermSymm_mulVec`: Hermitian symmetrization $M^{\mathsf{s}} = M +
  M^\dagger$ and its quadratic form identity.
- `Optimization.ComplexQuad`, `Optimization.ComplexQuad.eval`,
  `Optimization.ComplexQuad.IsLinear`, `Optimization.ComplexQuad.IsPosSemidef`,
  `Optimization.ComplexQuad.IsPosDef`, `Optimization.ComplexQuad.feasibleSet`,
  `Optimization.ComplexQuad.eval_combo`, `Optimization.ComplexQuad.concaveOn_eval_of_posSemidef`,
  `Optimization.ComplexQuad.convex_feasibleSet_of_posSemidef`,
  `Optimization.ComplexQuad.isCompact_feasibleSet_of_posDef`,
  `Optimization.ComplexQuad.posDef_of_isCompact_feasibleSet`,
  `Optimization.ComplexQuad.ofScattering`, `Optimization.ComplexQuad.IsScatteringConstraint`:
  real-valued Hermitian quadratic functions on `EuclideanSpace ℂ n` and scattering constraints.
- `Optimization.CompactQCQP`, `Optimization.CompactQCQP.IsScatteringProgram`,
  `Optimization.CompactQCQP.feasibleSet`, `Optimization.CompactQCQP.convexHullFeasible`,
  `Optimization.CompactQCQP.compositeQuad`, `Optimization.CompactQCQP.kappaQuad`,
  `Optimization.CompactQCQP.kappaSet`, `Optimization.CompactQCQP.posDef_kappaMatrix`,
  `Optimization.CompactQCQP.lagrangian`, `Optimization.CompactQCQP.dualCone`,
  `Optimization.CompactQCQP.strictDualCone`, `Optimization.CompactQCQP.recessionCone`,
  `Optimization.CompactQCQP.dualFun`, `Optimization.CompactQCQP.dualVal`,
  `Optimization.CompactQCQP.sionFun`, `Optimization.CompactQCQP.sionVal`,
  `Optimization.CompactQCQP.sionSet`, `Optimization.CompactQCQP.primalVal`,
  `Optimization.CompactQCQP.IsStronglyDual`, `Optimization.CompactQCQP.dualFun_attained`,
  `Optimization.CompactQCQP.convexOn_dualFun`,
  `Optimization.CompactQCQP.lowerSemicontinuousOn_dualFun`,
  `Optimization.CompactQCQP.quasiconcaveOn_sionFun_ereal`,
  `Optimization.CompactQCQP.upperSemicontinuousOn_sionFun_ereal`,
  `Optimization.CompactQCQP.primalVal_le_dualVal`,
  `Optimization.CompactQCQP.sionVal_le_dualVal`: feasible compactly-regularized Hermitian QCQPs,
  their Lagrangian, multiplier cones, dual and Sion functions, and weak duality.

## Source correspondence

- `arXiv:2504.14083` (`verlan.tex`):
  - Section `\S QCQPs in Photonic Device Design` (eqs. `\label{sctCnt}`) and
    Section `\S Definitions and Background`: `Matrix.hermSymm`, `Optimization.ComplexQuad`,
    `Optimization.ComplexQuad.ofScattering`, `Optimization.ComplexQuad.IsScatteringConstraint`,
    `Optimization.CompactQCQP`, `Optimization.CompactQCQP.IsScatteringProgram`.
  - Eqs. `\label{SCQP}`, `\label{SionFunc}`:
    `Optimization.CompactQCQP.feasibleSet`, `Optimization.CompactQCQP.compositeQuad`,
    `Optimization.CompactQCQP.lagrangian`, `Optimization.CompactQCQP.dualCone`,
    `Optimization.CompactQCQP.strictDualCone`, `Optimization.CompactQCQP.recessionCone`,
    `Optimization.CompactQCQP.dualFun`, `Optimization.CompactQCQP.dualVal`,
    `Optimization.CompactQCQP.sionFun`, `Optimization.CompactQCQP.sionVal`,
    `Optimization.CompactQCQP.sionSet`, `Optimization.CompactQCQP.primalVal`,
    `Optimization.CompactQCQP.IsStronglyDual`.

## Formalization Notes

- Statement discrepancy in `verlan.tex` line 269 (and similarly lines 279, 353, 411, 445): the
  dual multiplier cone $\Psi_{\mathtt{P}}$ is written as
  $\{\bm{\phi} \in \mathbb{H}^J \mid \bmm{A}_{\bm{\phi}} \succeq \bmm{A}_o\}$. With the paper's
  sign convention $f(x) = 2\Re[\bm{s}^\dagger \bm{x}] - \bm{x}^\dagger \bmm{A} \bm{x} + c$ and
  $\mathcal{L}(\bm{\phi}, \bm{x}) = 2\Re[\bm{s}_{\bm{\psi}}^\dagger \bm{x}] - \bm{x}^\dagger
  \bmm{A}_{\bm{\psi}} \bm{x} + c_o + c_{\bm{\phi}}$ where
  $\bmm{A}_{\bm{\psi}} = \bmm{A}_o + \bmm{A}_{\bm{\phi}}$, concavity of
  $\mathcal{L}(\bm{\phi}, \cdot)$ requires $\bmm{A}_o + \bmm{A}_{\bm{\phi}} \succeq \bmm{0}$
  (equivalently $\bmm{A}_{\bm{\phi}} \succeq -\bmm{A}_o$), as used in the paper's minimax proof.
  Accordingly, `Optimization.CompactQCQP.dualCone` and `Optimization.CompactQCQP.strictDualCone`
  require `P.obj.A + (P.compositeQuad φ).A` to be positive semidefinite / positive definite.
- Notation discrepancy in `verlan.tex` eq. `\label{Lform}` (line 241): the constant term is
  written $c_{\bm{\phi}} = \sum_{j \in J} \phi_j c_j$, omitting the objective constant $c_o$;
  `Optimization.CompactQCQP.lagrangian` includes `P.obj.c` so that
  `P.lagrangian φ x = (P.obj + P.compositeQuad φ).eval x` holds for general quadratic objectives.
-/

@[expose] public section

namespace Papers.arxiv_2504_14083

open Filter Set Topology
open scoped ComplexOrder _root_.Matrix

noncomputable section

namespace Matrix

/-! ### Hermitian symmetrization -/

section HermSymm

variable {n : Type*}

/-- Hermitian symmetrization $M^{\mathsf{s}} = M + M^\dagger$ of a complex square matrix. -/
def hermSymm (M : Matrix n n ℂ) : Matrix n n ℂ := M + Mᴴ

/-- Definitional unfolding of `Matrix.hermSymm`. -/
lemma hermSymm_def (M : Matrix n n ℂ) : hermSymm M = M + Mᴴ := rfl

@[simp, grind =]
lemma hermSymm_apply (M : Matrix n n ℂ) (i j : n) :
    hermSymm M i j = M i j + star (M j i) := rfl

/-- The Hermitian symmetrization of any complex square matrix is Hermitian. -/
@[simp]
theorem isHermitian_hermSymm (M : Matrix n n ℂ) : (hermSymm M).IsHermitian :=
  Matrix.isHermitian_add_transpose_self M

@[simp]
lemma hermSymm_zero : hermSymm (0 : Matrix n n ℂ) = 0 := by
  simp [hermSymm_def]

@[simp]
lemma hermSymm_add (M N : Matrix n n ℂ) : hermSymm (M + N) = hermSymm M + hermSymm N := by
  ext i j; simp; ring

@[simp]
lemma hermSymm_sub (M N : Matrix n n ℂ) : hermSymm (M - N) = hermSymm M - hermSymm N := by
  ext i j; simp; ring

@[simp]
lemma hermSymm_neg (M : Matrix n n ℂ) : hermSymm (-M) = -hermSymm M := by
  ext i j; simp; ring

@[simp]
lemma hermSymm_smul (r : ℝ) (M : Matrix n n ℂ) : hermSymm (r • M) = r • hermSymm M := by
  ext i j
  simp [Complex.real_smul]

/-- Quadratic form identity for `Matrix.hermSymm`:
$\Re[\bm{x}^\dagger M^{\mathsf{s}} \bm{x}] = 2 \Re[\bm{x}^\dagger M \bm{x}]$. -/
theorem re_star_dotProduct_hermSymm_mulVec [Fintype n] (M : Matrix n n ℂ) (x : n → ℂ) :
    (star x ⬝ᵥ hermSymm M *ᵥ x).re = 2 * (star x ⬝ᵥ M *ᵥ x).re := by
  have hconj : star x ⬝ᵥ Mᴴ *ᵥ x = star (star x ⬝ᵥ M *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
      star_sum, star_mul', star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hermSymm_def, Matrix.add_mulVec, dotProduct_add, hconj, Complex.add_re,
    Complex.star_def, Complex.conj_re, two_mul]

end HermSymm

end Matrix

namespace Optimization

/-! ### Complex Hermitian quadratic functions -/

/-- A real-valued Hermitian quadratic function on `EuclideanSpace ℂ n` of the form
$f(\bm{x}) = 2\Re[\bm{s}^\dagger \bm{x}] - \bm{x}^\dagger \bm{A} \bm{x} + c$, with
$\bm{A}$ Hermitian. -/
@[ext]
structure ComplexQuad (n : Type*) [Fintype n] where
  /-- Linear coefficient vector $\bm{s} \in \mathbb{C}^n$. -/
  s : EuclideanSpace ℂ n
  /-- Hermitian quadratic-form matrix $\bm{A} \in \mathbb{C}^{n \times n}$. -/
  A : Matrix n n ℂ
  /-- Proof that $\bm{A}$ is Hermitian ($\bm{A}^\dagger = \bm{A}$). -/
  isHermitian : A.IsHermitian
  /-- Constant offset $c \in \mathbb{R}$. -/
  c : ℝ

namespace ComplexQuad

section Algebra

variable {n : Type*} [Fintype n]

/-- Evaluates `q : ComplexQuad n` at `x : EuclideanSpace ℂ n`:
$q(\bm{x}) = 2\Re[\bm{s}^\dagger \bm{x}] - \bm{x}^\dagger \bm{A} \bm{x} + c$. -/
def eval (q : ComplexQuad n) (x : EuclideanSpace ℂ n) : ℝ :=
  2 * (star q.s.ofLp ⬝ᵥ x.ofLp).re - (star x.ofLp ⬝ᵥ q.A *ᵥ x.ofLp).re + q.c

/-- Definitional unfolding of `ComplexQuad.eval`. -/
lemma eval_def (q : ComplexQuad n) (x : EuclideanSpace ℂ n) :
    q.eval x = 2 * (star q.s.ofLp ⬝ᵥ x.ofLp).re - (star x.ofLp ⬝ᵥ q.A *ᵥ x.ofLp).re + q.c :=
  rfl

@[grind =]
lemma eval_apply (q : ComplexQuad n) (x : EuclideanSpace ℂ n) :
    q.eval x = 2 * (star q.s.ofLp ⬝ᵥ x.ofLp).re - (star x.ofLp ⬝ᵥ q.A *ᵥ x.ofLp).re + q.c :=
  rfl

/-- Zero quadratic function. -/
instance instZero : Zero (ComplexQuad n) :=
  ⟨⟨0, 0, Matrix.isHermitian_zero, 0⟩⟩

/-- Pointwise addition of Hermitian quadratic functions. -/
instance instAdd : Add (ComplexQuad n) :=
  ⟨fun p q ↦ ⟨p.s + q.s, p.A + q.A, p.isHermitian.add q.isHermitian, p.c + q.c⟩⟩

/-- Pointwise negation of Hermitian quadratic functions. -/
instance instNeg : Neg (ComplexQuad n) :=
  ⟨fun q ↦ ⟨-q.s, -q.A, q.isHermitian.neg, -q.c⟩⟩

/-- Pointwise subtraction of Hermitian quadratic functions. -/
instance instSub : Sub (ComplexQuad n) :=
  ⟨fun p q ↦ ⟨p.s - q.s, p.A - q.A, p.isHermitian.sub q.isHermitian, p.c - q.c⟩⟩

/-- Real scalar multiplication on Hermitian quadratic functions. -/
instance instSMulReal : SMul ℝ (ComplexQuad n) :=
  ⟨fun r q ↦
    ⟨r • q.s, r • q.A, by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, q.isHermitian.eq],
      r * q.c⟩⟩

@[simp, grind =] lemma s_zero : (0 : ComplexQuad n).s = 0 := rfl
@[simp, grind =] lemma A_zero : (0 : ComplexQuad n).A = 0 := rfl
@[simp, grind =] lemma c_zero : (0 : ComplexQuad n).c = 0 := rfl

@[simp, grind =] lemma s_add (p q : ComplexQuad n) : (p + q).s = p.s + q.s := rfl
@[simp, grind =] lemma A_add (p q : ComplexQuad n) : (p + q).A = p.A + q.A := rfl
@[simp, grind =] lemma c_add (p q : ComplexQuad n) : (p + q).c = p.c + q.c := rfl

@[simp, grind =] lemma s_neg (q : ComplexQuad n) : (-q).s = -q.s := rfl
@[simp, grind =] lemma A_neg (q : ComplexQuad n) : (-q).A = -q.A := rfl
@[simp, grind =] lemma c_neg (q : ComplexQuad n) : (-q).c = -q.c := rfl

@[simp, grind =] lemma s_sub (p q : ComplexQuad n) : (p - q).s = p.s - q.s := rfl
@[simp, grind =] lemma A_sub (p q : ComplexQuad n) : (p - q).A = p.A - q.A := rfl
@[simp, grind =] lemma c_sub (p q : ComplexQuad n) : (p - q).c = p.c - q.c := rfl

@[simp, grind =] lemma s_smul (r : ℝ) (q : ComplexQuad n) : (r • q).s = r • q.s := rfl
@[simp, grind =] lemma A_smul (r : ℝ) (q : ComplexQuad n) : (r • q).A = r • q.A := rfl
@[simp, grind =] lemma c_smul (r : ℝ) (q : ComplexQuad n) : (r • q).c = r * q.c := rfl

/-- Additive commutative group structure on `ComplexQuad n`. -/
instance instAddCommGroup : AddCommGroup (ComplexQuad n) where
  add_assoc p q r := by ext1 <;> simp [add_assoc]
  zero_add p := by ext1 <;> simp
  add_zero p := by ext1 <;> simp
  neg_add_cancel p := by ext1 <;> simp
  add_comm p q := by ext1 <;> simp [add_comm]
  sub_eq_add_neg p q := by ext1 <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Real vector space structure on `ComplexQuad n`. -/
instance instModuleReal : Module ℝ (ComplexQuad n) where
  one_smul q := by ext1 <;> simp
  mul_smul a b q := by ext1 <;> simp [mul_smul, mul_assoc]
  smul_zero a := by ext1 <;> simp
  smul_add a p q := by ext1 <;> simp [smul_add, mul_add]
  add_smul a b q := by ext1 <;> simp [add_smul, add_mul]
  zero_smul q := by ext1 <;> simp

@[simp, grind =]
lemma s_sum {ι : Type*} (t : Finset ι) (f : ι → ComplexQuad n) :
    (∑ i ∈ t, f i).s = ∑ i ∈ t, (f i).s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =]
lemma A_sum {ι : Type*} (t : Finset ι) (f : ι → ComplexQuad n) :
    (∑ i ∈ t, f i).A = ∑ i ∈ t, (f i).A := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =]
lemma c_sum {ι : Type*} (t : Finset ι) (f : ι → ComplexQuad n) :
    (∑ i ∈ t, f i).c = ∑ i ∈ t, (f i).c := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =]
lemma eval_zero (x : EuclideanSpace ℂ n) : (0 : ComplexQuad n).eval x = 0 := by
  simp [eval_def]

@[simp, grind =]
lemma eval_add (p q : ComplexQuad n) (x : EuclideanSpace ℂ n) :
    (p + q).eval x = p.eval x + q.eval x := by
  simp only [eval_def, s_add, A_add, c_add, WithLp.ofLp_add, star_add, add_dotProduct,
    Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  ring

@[simp, grind =]
lemma eval_neg (q : ComplexQuad n) (x : EuclideanSpace ℂ n) : (-q).eval x = -q.eval x := by
  simp only [eval_def, s_neg, A_neg, c_neg, WithLp.ofLp_neg, star_neg, neg_dotProduct,
    Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]
  ring

@[simp, grind =]
lemma eval_sub (p q : ComplexQuad n) (x : EuclideanSpace ℂ n) :
    (p - q).eval x = p.eval x - q.eval x := by
  simp only [eval_def, s_sub, A_sub, c_sub, WithLp.ofLp_sub, star_sub, sub_dotProduct,
    Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  ring

@[simp, grind =]
lemma eval_smul (r : ℝ) (q : ComplexQuad n) (x : EuclideanSpace ℂ n) :
    (r • q).eval x = r * q.eval x := by
  have hs : (star (r • q.s).ofLp ⬝ᵥ x.ofLp).re = r * (star q.s.ofLp ⬝ᵥ x.ofLp).re := by
    have hsm : (r • q.s).ofLp = (r : ℂ) • q.s.ofLp := by
      ext i; simp [Complex.real_smul]
    rw [hsm, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul,
      Complex.re_ofReal_mul]
  have hA : (star x.ofLp ⬝ᵥ (r • q.A) *ᵥ x.ofLp).re =
      r * (star x.ofLp ⬝ᵥ q.A *ᵥ x.ofLp).re := by
    have hsm : (r • q.A) *ᵥ x.ofLp = (r : ℂ) • (q.A *ᵥ x.ofLp) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Complex.real_smul, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [hsm, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  simp only [eval_def, s_smul, A_smul, c_smul, hs, hA]
  ring

@[simp, grind =]
lemma eval_sum {ι : Type*} (t : Finset ι) (f : ι → ComplexQuad n) (x : EuclideanSpace ℂ n) :
    (∑ i ∈ t, f i).eval x = ∑ i ∈ t, (f i).eval x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

end Algebra

section PredicatesAndGeometry

variable {n : Type*} [Fintype n]

/-- A `ComplexQuad n` is linear when its quadratic matrix vanishes ($A = 0$). -/
def IsLinear (q : ComplexQuad n) : Prop := q.A = 0

lemma isLinear_def (q : ComplexQuad n) : q.IsLinear = (q.A = 0) := rfl

@[simp, grind =]
lemma isLinear_iff (q : ComplexQuad n) : q.IsLinear ↔ q.A = 0 := .rfl

/-- A `ComplexQuad n` is positive semidefinite when its quadratic matrix satisfies
$A \succeq 0$. -/
def IsPosSemidef (q : ComplexQuad n) : Prop := q.A.PosSemidef

lemma isPosSemidef_def (q : ComplexQuad n) : q.IsPosSemidef = q.A.PosSemidef := rfl

@[simp, grind =]
lemma isPosSemidef_iff (q : ComplexQuad n) : q.IsPosSemidef ↔ q.A.PosSemidef := .rfl

/-- A `ComplexQuad n` is positive definite (compact) when its quadratic matrix satisfies
$A \succ 0$. -/
def IsPosDef (q : ComplexQuad n) : Prop := q.A.PosDef

lemma isPosDef_def (q : ComplexQuad n) : q.IsPosDef = q.A.PosDef := rfl

@[simp, grind =]
lemma isPosDef_iff (q : ComplexQuad n) : q.IsPosDef ↔ q.A.PosDef := .rfl

/-- Nonnegative domain $\{x \in \mathbb{C}^n \mid q(x) \ge 0\}$ of a quadratic function `q`. -/
def feasibleSet (q : ComplexQuad n) : Set (EuclideanSpace ℂ n) := {x | 0 ≤ q.eval x}

lemma feasibleSet_def (q : ComplexQuad n) : q.feasibleSet = {x | 0 ≤ q.eval x} := rfl

@[simp, grind =]
lemma mem_feasibleSet_iff (q : ComplexQuad n) (x : EuclideanSpace ℂ n) :
    x ∈ q.feasibleSet ↔ 0 ≤ q.eval x := .rfl

/-- `q.eval` is continuous on `EuclideanSpace ℂ n`. -/
theorem continuous_eval (q : ComplexQuad n) : Continuous q.eval := by
  have hofLp : Continuous (WithLp.ofLp : EuclideanSpace ℂ n → n → ℂ) :=
    PiLp.continuous_ofLp 2 (fun _ : n ↦ ℂ)
  have hcoord : ∀ i : n, Continuous (fun x : EuclideanSpace ℂ n ↦ x.ofLp i) :=
    fun i ↦ (continuous_apply i).comp hofLp
  change Continuous fun x : EuclideanSpace ℂ n ↦
    2 * (star q.s.ofLp ⬝ᵥ x.ofLp).re - (star x.ofLp ⬝ᵥ q.A *ᵥ x.ofLp).re + q.c
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

/-- The nonnegative domain `q.feasibleSet` of any `ComplexQuad n` is closed. -/
theorem isClosed_feasibleSet (q : ComplexQuad n) : IsClosed q.feasibleSet :=
  isClosed_le continuous_const q.continuous_eval

private lemma re_dotProduct_mulVec_smul_left (A : Matrix n n ℂ) (t : ℝ) (u v : n → ℂ) :
    (star (t • u) ⬝ᵥ A *ᵥ v).re = t * (star u ⬝ᵥ A *ᵥ v).re := by
  have h : star (t • u) = (t : ℂ) • star u := by
    ext i; simp [Complex.real_smul]
  rw [h, smul_dotProduct, smul_eq_mul, Complex.re_ofReal_mul]

private lemma re_dotProduct_mulVec_smul_right (A : Matrix n n ℂ) (t : ℝ) (u v : n → ℂ) :
    (star u ⬝ᵥ A *ᵥ (t • v)).re = t * (star u ⬝ᵥ A *ᵥ v).re := by
  have h : A *ᵥ (t • v) = (t : ℂ) • (A *ᵥ v) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Complex.real_smul, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Exact affine/convex-combination identity for `ComplexQuad.eval`:
$t q(x) + (1 - t) q(y) = q(t x + (1 - t) y) - t (1 - t) \Re[(x - y)^\dagger A (x - y)]$. -/
theorem eval_combo (q : ComplexQuad n) (x y : EuclideanSpace ℂ n) (t : ℝ) :
    t * q.eval x + (1 - t) * q.eval y =
      q.eval (t • x + (1 - t) • y) -
        t * (1 - t) * (star (x - y).ofLp ⬝ᵥ q.A *ᵥ (x - y).ofLp).re := by
  have hl : (star q.s.ofLp ⬝ᵥ (t • x + (1 - t) • y).ofLp).re =
      t * (star q.s.ofLp ⬝ᵥ x.ofLp).re + (1 - t) * (star q.s.ofLp ⬝ᵥ y.ofLp).re := by
    have hsm1 : (t • x.ofLp) = (t : ℂ) • x.ofLp := by
      ext i; simp [Complex.real_smul]
    have hsm2 : ((1 - t) • y.ofLp) = ((1 - t : ℝ) : ℂ) • y.ofLp := by
      ext i; simp [Complex.real_smul]
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, hsm1, hsm2,
      dotProduct_add, dotProduct_smul, dotProduct_smul, Complex.add_re,
      smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hq1 : (star (t • x + (1 - t) • y).ofLp ⬝ᵥ q.A *ᵥ (t • x + (1 - t) • y).ofLp).re =
      t ^ 2 * (star x.ofLp ⬝ᵥ q.A *ᵥ x.ofLp).re +
        t * (1 - t) * ((star x.ofLp ⬝ᵥ q.A *ᵥ y.ofLp).re +
          (star y.ofLp ⬝ᵥ q.A *ᵥ x.ofLp).re) +
        (1 - t) ^ 2 * (star y.ofLp ⬝ᵥ q.A *ᵥ y.ofLp).re := by
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, star_add, Matrix.mulVec_add,
      add_dotProduct, dotProduct_add, dotProduct_add, Complex.add_re, Complex.add_re,
      Complex.add_re, re_dotProduct_mulVec_smul_left, re_dotProduct_mulVec_smul_right,
      re_dotProduct_mulVec_smul_left, re_dotProduct_mulVec_smul_right,
      re_dotProduct_mulVec_smul_left, re_dotProduct_mulVec_smul_right,
      re_dotProduct_mulVec_smul_left, re_dotProduct_mulVec_smul_right]
    ring
  have hq2 : (star (x - y).ofLp ⬝ᵥ q.A *ᵥ (x - y).ofLp).re =
      (star x.ofLp ⬝ᵥ q.A *ᵥ x.ofLp).re -
        ((star x.ofLp ⬝ᵥ q.A *ᵥ y.ofLp).re + (star y.ofLp ⬝ᵥ q.A *ᵥ x.ofLp).re) +
        (star y.ofLp ⬝ᵥ q.A *ᵥ y.ofLp).re := by
    rw [WithLp.ofLp_sub, star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re]
    ring
  simp only [eval_def]
  rw [hl, hq1, hq2]
  ring

/-- If `q.A` is positive semidefinite, then `q.eval` is concave on `Set.univ`. -/
theorem concaveOn_eval_of_posSemidef {q : ComplexQuad n} (hA : q.A.PosSemidef) :
    ConcaveOn ℝ Set.univ q.eval := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have hnonneg : 0 ≤ a * (1 - a) * (star (x - y).ofLp ⬝ᵥ q.A *ᵥ (x - y).ofLp).re :=
    mul_nonneg (mul_nonneg ha hb) (hA.re_dotProduct_nonneg _)
  have hid := q.eval_combo x y a
  simp only [smul_eq_mul]
  linarith

/-- If `q.A` is positive semidefinite, then `q.feasibleSet` is convex. -/
theorem convex_feasibleSet_of_posSemidef {q : ComplexQuad n} (hA : q.A.PosSemidef) :
    Convex ℝ q.feasibleSet := by
  simpa [feasibleSet_def] using (concaveOn_eval_of_posSemidef hA).convex_ge 0

/-- If `q.A` is positive definite, then `q.feasibleSet` is compact. -/
theorem isCompact_feasibleSet_of_posDef {q : ComplexQuad n} (hA : q.A.PosDef) :
    IsCompact q.feasibleSet := by
  rcases subsingleton_or_nontrivial (EuclideanSpace ℂ n) with hsub | hnontriv
  · exact (Set.toFinite q.feasibleSet).isCompact
  · have hsne : (Metric.sphere (0 : EuclideanSpace ℂ n) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    have hscomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℂ n) 1) := isCompact_sphere 0 1
    let φ : EuclideanSpace ℂ n → ℝ := fun v ↦ (star v.ofLp ⬝ᵥ q.A *ᵥ v.ofLp).re
    have hφ_cont : Continuous φ := by
      have hofLp : Continuous (WithLp.ofLp : EuclideanSpace ℂ n → n → ℂ) :=
        PiLp.continuous_ofLp 2 (fun _ : n ↦ ℂ)
      have hcoord : ∀ i : n, Continuous (fun x : EuclideanSpace ℂ n ↦ x.ofLp i) :=
        fun i ↦ (continuous_apply i).comp hofLp
      simp only [φ, dotProduct, Matrix.mulVec]
      fun_prop
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hscomp.exists_isMinOn hsne hφ_cont.continuousOn
    have hv₀_ne : v₀ ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨v₀, hv₀_mem⟩
    have hv₀_ofLp_ne : v₀.ofLp ≠ 0 := fun h ↦ hv₀_ne (WithLp.ofLp_injective 2 h)
    have hlam_pos : 0 < φ v₀ := by
      simpa [φ] using hA.re_dotProduct_pos hv₀_ofLp_ne
    set lam : ℝ := φ v₀
    have hquad_lb : ∀ x : EuclideanSpace ℂ n, lam * ‖x‖ ^ 2 ≤ φ x := by
      intro x
      by_cases hx : x = 0
      · subst hx; simp [φ]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hu_mem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℂ n) 1 := by
          simp [norm_smul, hx_pos.ne']
        have hmin : lam ≤ φ (‖x‖⁻¹ • x) := hv₀_min hu_mem
        have hscale : φ (‖x‖⁻¹ • x) = (‖x‖⁻¹) ^ 2 * φ x := by
          dsimp only [φ]
          rw [WithLp.ofLp_smul, re_dotProduct_mulVec_smul_left, re_dotProduct_mulVec_smul_right]
          ring
        rw [hscale] at hmin
        have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx_pos
        calc
          lam * ‖x‖ ^ 2 ≤ ((‖x‖⁻¹) ^ 2 * φ x) * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmin hsq_pos.le
          _ = φ x := by
            rw [mul_assoc, mul_comm (φ x), ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hx_pos.ne',
              one_pow, one_mul]
    let R : ℝ := max 1 (max (4 * ‖q.s‖ / lam) (2 * max q.c 0 / lam))
    have hsub : q.feasibleSet ⊆ Metric.closedBall (0 : EuclideanSpace ℂ n) R := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra! hgt
      have ht1 : 1 < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) hgt
      have ht_pos : 0 < ‖x‖ := zero_lt_one.trans ht1
      have ht2 : 4 * ‖q.s‖ / lam < ‖x‖ :=
        lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hgt
      have ht3 : 2 * max q.c 0 / lam < ‖x‖ :=
        lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hgt
      have hcs : (star q.s.ofLp ⬝ᵥ x.ofLp).re ≤ ‖q.s‖ * ‖x‖ := by
        have hin : (star q.s.ofLp ⬝ᵥ x.ofLp) = inner ℂ q.s x := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        rw [hin]
        calc
          (inner ℂ q.s x).re ≤ ‖inner ℂ q.s x‖ := Complex.re_le_norm _
          _ ≤ ‖q.s‖ * ‖x‖ := norm_inner_le_norm q.s x
      have hev : 0 ≤ q.eval x := hx
      have hbound : lam * ‖x‖ ^ 2 ≤ 2 * ‖q.s‖ * ‖x‖ + q.c := by
        have h1 := hquad_lb x
        rw [eval_def] at hev
        change lam * ‖x‖ ^ 2 ≤ φ x at h1
        linarith
      have hstep1 : 2 * ‖q.s‖ * ‖x‖ < (lam / 2) * ‖x‖ ^ 2 := by
        have hmul : 4 * ‖q.s‖ < lam * ‖x‖ :=
          (div_lt_iff₀ hlam_pos).mp ht2 |>.trans_eq (mul_comm _ _)
        nlinarith
      have hstep2 : q.c < (lam / 2) * ‖x‖ ^ 2 := by
        have hsq : ‖x‖ < ‖x‖ ^ 2 := by nlinarith
        have hmul : max q.c 0 < (lam / 2) * ‖x‖ := by
          have h2 := (div_lt_iff₀ hlam_pos).mp ht3
          linarith
        have hle : q.c ≤ max q.c 0 := le_max_left _ _
        nlinarith
      linarith
    exact Metric.isCompact_of_isClosed_isBounded q.isClosed_feasibleSet
      (Metric.isBounded_closedBall.subset hsub)

/-- If `q.feasibleSet` is nonempty and compact, then `q.A` is positive definite. -/
theorem posDef_of_isCompact_feasibleSet {q : ComplexQuad n}
    (hne : q.feasibleSet.Nonempty) (hcomp : IsCompact q.feasibleSet) :
    q.A.PosDef := by
  by_contra hnot
  obtain ⟨x₀, hx₀⟩ := hne
  have hex : ∃ v₀ : n → ℂ, v₀ ≠ 0 ∧ (star v₀ ⬝ᵥ q.A *ᵥ v₀).re ≤ 0 := by
    by_contra! hall
    apply hnot
    refine Matrix.PosDef.of_dotProduct_mulVec_pos q.isHermitian fun v hv ↦ ?_
    rw [RCLike.pos_iff]
    exact ⟨hall v hv, q.isHermitian.im_star_dotProduct_mulVec_self v⟩
  obtain ⟨v₀, hv₀_ne, hv₀_nonpos⟩ := hex
  let v : EuclideanSpace ℂ n := WithLp.toLp 2 v₀
  have hv_ne : v ≠ 0 := fun h ↦ hv₀_ne (congrArg WithLp.ofLp h)
  let L : ℝ :=
    2 * (star q.s.ofLp ⬝ᵥ v.ofLp).re -
      ((star x₀.ofLp ⬝ᵥ q.A *ᵥ v.ofLp).re + (star v.ofLp ⬝ᵥ q.A *ᵥ x₀.ofLp).re)
  let Q : ℝ := (star v.ofLp ⬝ᵥ q.A *ᵥ v.ofLp).re
  have hQ_nonpos : Q ≤ 0 := hv₀_nonpos
  have heval_line : ∀ t : ℝ, q.eval (x₀ + t • v) = q.eval x₀ + t * L - t ^ 2 * Q := by
    intro t
    have hlin : (star q.s.ofLp ⬝ᵥ (x₀ + t • v).ofLp).re =
        (star q.s.ofLp ⬝ᵥ x₀.ofLp).re + t * (star q.s.ofLp ⬝ᵥ v.ofLp).re := by
      have hsm : (t • v.ofLp) = (t : ℂ) • v.ofLp := by
        ext i; simp [Complex.real_smul]
      rw [WithLp.ofLp_add, WithLp.ofLp_smul, hsm, dotProduct_add, dotProduct_smul,
        Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
    have hquad : (star (x₀ + t • v).ofLp ⬝ᵥ q.A *ᵥ (x₀ + t • v).ofLp).re =
        (star x₀.ofLp ⬝ᵥ q.A *ᵥ x₀.ofLp).re +
          t * ((star x₀.ofLp ⬝ᵥ q.A *ᵥ v.ofLp).re + (star v.ofLp ⬝ᵥ q.A *ᵥ x₀.ofLp).re) +
          t ^ 2 * Q := by
      rw [WithLp.ofLp_add, WithLp.ofLp_smul, star_add, Matrix.mulVec_add,
        add_dotProduct, dotProduct_add, dotProduct_add, Complex.add_re, Complex.add_re,
        Complex.add_re, re_dotProduct_mulVec_smul_left, re_dotProduct_mulVec_smul_right,
        re_dotProduct_mulVec_smul_left, re_dotProduct_mulVec_smul_right]
      dsimp only [Q]
      ring
    simp only [eval_def]
    rw [hlin, hquad]
    dsimp only [L]
    ring
  obtain ⟨R, hR⟩ := hcomp.isBounded.exists_norm_le
  have hray : ∃ w : EuclideanSpace ℂ n, w ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → x₀ + t • w ∈ q.feasibleSet := by
    by_cases hL : 0 ≤ L
    · refine ⟨v, hv_ne, fun t ht ↦ ?_⟩
      rw [mem_feasibleSet_iff, heval_line t]
      have hx₀_nonneg : 0 ≤ q.eval x₀ := hx₀
      nlinarith [sq_nonneg t]
    · refine ⟨-v, neg_ne_zero.mpr hv_ne, fun t ht ↦ ?_⟩
      rw [mem_feasibleSet_iff, smul_neg, ← neg_smul, heval_line (-t)]
      have hx₀_nonneg : 0 ≤ q.eval x₀ := hx₀
      have hL_neg : L < 0 := lt_of_not_ge hL
      nlinarith [sq_nonneg t]
  obtain ⟨w, hw_ne, hw_ray⟩ := hray
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let t : ℝ := (|R| + ‖x₀‖ + 1) / ‖w‖
  have ht_nonneg : 0 ≤ t := div_nonneg (by positivity) hw_pos.le
  have hnorm_le : ‖x₀ + t • w‖ ≤ R := hR (x₀ + t • w) (hw_ray t ht_nonneg)
  have hnorm_ge : t * ‖w‖ - ‖x₀‖ ≤ ‖x₀ + t • w‖ := by
    have htri : ‖t • w‖ - ‖-x₀‖ ≤ ‖t • w - (-x₀)‖ := norm_sub_norm_le _ _
    rw [sub_neg_eq_add, add_comm (t • w) x₀, norm_neg, norm_smul,
      Real.norm_of_nonneg ht_nonneg] at htri
    exact htri
  have htw : t * ‖w‖ = |R| + ‖x₀‖ + 1 := div_mul_cancel₀ _ hw_pos.ne'
  linarith [le_abs_self R]

/-- A feasible quadratic constraint `q` has a compact nonnegative domain if and only if
`q.A` is positive definite. -/
theorem isCompact_feasibleSet_iff_posDef {q : ComplexQuad n} (hne : q.feasibleSet.Nonempty) :
    IsCompact q.feasibleSet ↔ q.A.PosDef :=
  ⟨posDef_of_isCompact_feasibleSet hne, isCompact_feasibleSet_of_posDef⟩

end PredicatesAndGeometry

section Scattering

variable {n : Type*} [Fintype n]

/-- Scattering-form quadratic constraint associated to source `s`, witness `Q`, system matrix `U`,
and offset `c`. -/
def ofScattering (s : EuclideanSpace ℂ n) (Q U : Matrix n n ℂ) (c : ℝ) : ComplexQuad n where
  s := WithLp.toLp 2 (Qᴴ *ᵥ s.ofLp)
  A := Matrix.hermSymm (Q * U)
  isHermitian := Matrix.isHermitian_hermSymm (Q * U)
  c := c

lemma ofScattering_def (s : EuclideanSpace ℂ n) (Q U : Matrix n n ℂ) (c : ℝ) :
    ofScattering s Q U c =
      ⟨WithLp.toLp 2 (Qᴴ *ᵥ s.ofLp), Matrix.hermSymm (Q * U), Matrix.isHermitian_hermSymm _, c⟩ :=
  rfl

@[simp, grind =]
lemma s_ofScattering (s : EuclideanSpace ℂ n) (Q U : Matrix n n ℂ) (c : ℝ) :
    (ofScattering s Q U c).s = WithLp.toLp 2 (Qᴴ *ᵥ s.ofLp) := rfl

@[simp, grind =]
lemma A_ofScattering (s : EuclideanSpace ℂ n) (Q U : Matrix n n ℂ) (c : ℝ) :
    (ofScattering s Q U c).A = Matrix.hermSymm (Q * U) := rfl

@[simp, grind =]
lemma c_ofScattering (s : EuclideanSpace ℂ n) (Q U : Matrix n n ℂ) (c : ℝ) :
    (ofScattering s Q U c).c = c := rfl

/-- Evaluation formula for `ComplexQuad.ofScattering`:
$2\Re[\bm{s}^\dagger \bm{Q} \bm{x}] - \Re[\bm{x}^\dagger (\bm{Q} \bm{U})^{\mathsf{s}} \bm{x}]
+ c$. -/
@[simp]
theorem eval_ofScattering (s : EuclideanSpace ℂ n) (Q U : Matrix n n ℂ) (c : ℝ)
    (x : EuclideanSpace ℂ n) :
    (ofScattering s Q U c).eval x =
      2 * (star s.ofLp ⬝ᵥ Q *ᵥ x.ofLp).re -
        (star x.ofLp ⬝ᵥ Matrix.hermSymm (Q * U) *ᵥ x.ofLp).re + c := by
  have hlin : star (Qᴴ *ᵥ s.ofLp) ⬝ᵥ x.ofLp = star s.ofLp ⬝ᵥ Q *ᵥ x.ofLp := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    exact (Matrix.dotProduct_mulVec (star s.ofLp) Q x.ofLp).symm
  simp only [eval_def, s_ofScattering, A_ofScattering, c_ofScattering, WithLp.ofLp_toLp, hlin]

/-- A `ComplexQuad n` is a scattering constraint for `(s, U)` if it is either linear ($A = 0$) or
of the form `ofScattering s Q U q.c` for some witness operator `Q`. -/
def IsScatteringConstraint (s : EuclideanSpace ℂ n) (U : Matrix n n ℂ)
    (q : ComplexQuad n) : Prop :=
  q.IsLinear ∨ ∃ Q : Matrix n n ℂ, q = ofScattering s Q U q.c

lemma isScatteringConstraint_def (s : EuclideanSpace ℂ n) (U : Matrix n n ℂ)
    (q : ComplexQuad n) :
    q.IsScatteringConstraint s U =
      (q.IsLinear ∨ ∃ Q : Matrix n n ℂ, q = ofScattering s Q U q.c) := rfl

@[simp, grind =]
lemma isScatteringConstraint_iff (s : EuclideanSpace ℂ n) (U : Matrix n n ℂ)
    (q : ComplexQuad n) :
    q.IsScatteringConstraint s U ↔
      q.IsLinear ∨ ∃ Q : Matrix n n ℂ, q = ofScattering s Q U q.c := .rfl

end Scattering

end ComplexQuad

/-! ### Feasible compactly-regularized Hermitian QCQPs -/

/-- A feasible compactly-regularized Hermitian quadratically constrained quadratic program
$\max_{\bm{x}} f_o(\bm{x})$ subject to $f_j(\bm{x}) \ge 0$ ($j \in J$), equipped with
nonnegative multipliers $\kappa$ certifying compactness of the composite domain $F_{\bm{\kappa}}$.
-/
@[ext]
structure CompactQCQP (J n : Type*) [Fintype J] [Fintype n] where
  /-- Objective quadratic function $f_o$. -/
  obj : ComplexQuad n
  /-- Family of quadratic constraint functions $\{f_j\}_{j \in J}$. -/
  con : J → ComplexQuad n
  /-- Nonnegative compact-combination multipliers $\kappa \in \mathbb{R}_{\ge 0}^J$. -/
  κ : J → ℝ
  /-- Nonnegativity of $\kappa$. -/
  κ_nonneg : ∀ j, 0 ≤ κ j
  /-- Nonemptiness of the feasible set $\bigcap_{j \in J} \{x \mid f_j(x) \ge 0\}$. -/
  feasible_nonempty : (⋂ j, (con j).feasibleSet).Nonempty
  /-- Compactness of the composite domain $F_{\bm{\kappa}}$. -/
  compact_kappa : IsCompact ((∑ j, κ j • con j).feasibleSet)

namespace CompactQCQP

section CoreDefs

variable {J n : Type*} [Fintype J] [Fintype n] (P : CompactQCQP J n)

/-- Predicate stating that every constraint of `P` is a scattering constraint for `(s, U)`. -/
def IsScatteringProgram (s : EuclideanSpace ℂ n) (U : Matrix n n ℂ) : Prop :=
  ∀ j, (P.con j).IsScatteringConstraint s U

lemma isScatteringProgram_def (s : EuclideanSpace ℂ n) (U : Matrix n n ℂ) :
    P.IsScatteringProgram s U = ∀ j, (P.con j).IsScatteringConstraint s U := rfl

@[simp, grind =]
lemma isScatteringProgram_iff (s : EuclideanSpace ℂ n) (U : Matrix n n ℂ) :
    P.IsScatteringProgram s U ↔ ∀ j, (P.con j).IsScatteringConstraint s U := .rfl

/-- Feasible set $F_{\mathtt{P}} = \{\bm{x} \in \mathbb{C}^n \mid \forall j \in J,\,
f_j(\bm{x}) \ge 0\}$. -/
def feasibleSet : Set (EuclideanSpace ℂ n) :=
  {x | ∀ j, 0 ≤ (P.con j).eval x}

lemma feasibleSet_def : P.feasibleSet = {x | ∀ j, 0 ≤ (P.con j).eval x} := rfl

@[simp, grind =]
lemma mem_feasibleSet_iff (x : EuclideanSpace ℂ n) :
    x ∈ P.feasibleSet ↔ ∀ j, 0 ≤ (P.con j).eval x := .rfl

lemma feasibleSet_eq_iInter : P.feasibleSet = ⋂ j, (P.con j).feasibleSet := by
  ext x; simp

/-- Every `CompactQCQP` has nonempty feasible set. -/
theorem feasibleSet_nonempty : P.feasibleSet.Nonempty := by
  rw [feasibleSet_eq_iInter]; exact P.feasible_nonempty

/-- The feasible set `P.feasibleSet` is closed. -/
theorem isClosed_feasibleSet : IsClosed P.feasibleSet := by
  rw [feasibleSet_eq_iInter]
  exact isClosed_iInter fun j ↦ (P.con j).isClosed_feasibleSet

/-- Convex hull $C_{\mathtt{P}} = \mathrm{conv}(F_{\mathtt{P}})$ of the feasible set. -/
def convexHullFeasible : Set (EuclideanSpace ℂ n) :=
  convexHull ℝ P.feasibleSet

lemma convexHullFeasible_def : P.convexHullFeasible = convexHull ℝ P.feasibleSet := rfl

/-- Every feasible point belongs to the convex hull of the feasible set. -/
theorem feasibleSet_subset_convexHullFeasible : P.feasibleSet ⊆ P.convexHullFeasible :=
  subset_convexHull ℝ P.feasibleSet

/-- The convex hull of the feasible set is nonempty. -/
theorem convexHullFeasible_nonempty : P.convexHullFeasible.Nonempty :=
  P.feasibleSet_nonempty.mono P.feasibleSet_subset_convexHullFeasible

/-- The convex hull of the feasible set is convex. -/
theorem convex_convexHullFeasible : Convex ℝ P.convexHullFeasible :=
  convex_convexHull ℝ P.feasibleSet

/-- Composite constraint $f_{\bm{\phi}} = \sum_{j \in J} \phi_j f_j$ associated to multipliers
$\bm{\phi}$. -/
def compositeQuad (φ : J → ℝ) : ComplexQuad n :=
  ∑ j, φ j • P.con j

lemma compositeQuad_def (φ : J → ℝ) : P.compositeQuad φ = ∑ j, φ j • P.con j := rfl

@[simp, grind =]
lemma compositeQuad_zero : P.compositeQuad 0 = 0 := by
  simp [compositeQuad_def]

@[simp, grind =]
lemma compositeQuad_add (φ₁ φ₂ : J → ℝ) :
    P.compositeQuad (φ₁ + φ₂) = P.compositeQuad φ₁ + P.compositeQuad φ₂ := by
  simp only [compositeQuad_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]

@[simp, grind =]
lemma compositeQuad_sub (φ₁ φ₂ : J → ℝ) :
    P.compositeQuad (φ₁ - φ₂) = P.compositeQuad φ₁ - P.compositeQuad φ₂ := by
  simp only [compositeQuad_def, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

@[simp, grind =]
lemma compositeQuad_neg (φ : J → ℝ) :
    P.compositeQuad (-φ) = -P.compositeQuad φ := by
  simp only [compositeQuad_def, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

@[simp, grind =]
lemma compositeQuad_smul (r : ℝ) (φ : J → ℝ) :
    P.compositeQuad (r • φ) = r • P.compositeQuad φ := by
  simp only [compositeQuad_def, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

@[simp, grind =]
lemma eval_compositeQuad (φ : J → ℝ) (x : EuclideanSpace ℂ n) :
    (P.compositeQuad φ).eval x = ∑ j, φ j * (P.con j).eval x := by
  simp [compositeQuad_def]

lemma s_compositeQuad (φ : J → ℝ) : (P.compositeQuad φ).s = ∑ j, φ j • (P.con j).s := by
  simp [compositeQuad_def]

lemma A_compositeQuad (φ : J → ℝ) : (P.compositeQuad φ).A = ∑ j, φ j • (P.con j).A := by
  simp [compositeQuad_def]

lemma c_compositeQuad (φ : J → ℝ) : (P.compositeQuad φ).c = ∑ j, φ j * (P.con j).c := by
  simp [compositeQuad_def]

/-- Compact composite constraint $f_{\bm{\kappa}} = \sum_{j \in J} \kappa_j f_j$. -/
def kappaQuad : ComplexQuad n := P.compositeQuad P.κ

lemma kappaQuad_def : P.kappaQuad = P.compositeQuad P.κ := rfl

/-- Compact outer bounding domain $F_{\bm{\kappa}} = \{\bm{x} \mid f_{\bm{\kappa}}(\bm{x}) \ge
0\}$. -/
def kappaSet : Set (EuclideanSpace ℂ n) := P.kappaQuad.feasibleSet

lemma kappaSet_def : P.kappaSet = P.kappaQuad.feasibleSet := rfl

@[simp, grind =]
lemma mem_kappaSet_iff (x : EuclideanSpace ℂ n) : x ∈ P.kappaSet ↔ 0 ≤ P.kappaQuad.eval x := .rfl

/-- Every feasible point belongs to the compact domain $F_{\bm{\kappa}}$. -/
theorem feasibleSet_subset_kappaSet : P.feasibleSet ⊆ P.kappaSet := by
  intro x hx
  rw [mem_kappaSet_iff, kappaQuad_def, eval_compositeQuad]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (P.κ_nonneg j) (hx j)

/-- The compact domain $F_{\bm{\kappa}}$ is nonempty. -/
theorem kappaSet_nonempty : P.kappaSet.Nonempty :=
  P.feasibleSet_nonempty.mono P.feasibleSet_subset_kappaSet

/-- The compact domain $F_{\bm{\kappa}}$ is compact. -/
theorem isCompact_kappaSet : IsCompact P.kappaSet := P.compact_kappa

/-- The quadratic matrix of `P.kappaQuad` is positive definite. -/
theorem posDef_kappaMatrix : P.kappaQuad.A.PosDef :=
  ComplexQuad.posDef_of_isCompact_feasibleSet P.kappaSet_nonempty P.isCompact_kappaSet

/-- The quadratic matrix of `P.kappaQuad` is positive semidefinite. -/
theorem posSemidef_kappaMatrix : P.kappaQuad.A.PosSemidef :=
  P.posDef_kappaMatrix.posSemidef

/-- The compact domain $F_{\bm{\kappa}}$ is closed. -/
theorem isClosed_kappaSet : IsClosed P.kappaSet :=
  P.kappaQuad.isClosed_feasibleSet

/-- The compact domain $F_{\bm{\kappa}}$ is convex. -/
theorem convex_kappaSet : Convex ℝ P.kappaSet :=
  ComplexQuad.convex_feasibleSet_of_posSemidef P.posSemidef_kappaMatrix

/-- The convex hull of the feasible set lies inside $F_{\bm{\kappa}}$. -/
theorem convexHullFeasible_subset_kappaSet : P.convexHullFeasible ⊆ P.kappaSet :=
  convexHull_min P.feasibleSet_subset_kappaSet P.convex_kappaSet

/-- The feasible set `P.feasibleSet` is compact. -/
theorem isCompact_feasibleSet : IsCompact P.feasibleSet :=
  P.isCompact_kappaSet.of_isClosed_subset P.isClosed_feasibleSet P.feasibleSet_subset_kappaSet

end CoreDefs

section LagrangianAndCones

variable {J n : Type*} [Fintype J] [Fintype n] (P : CompactQCQP J n)

/-- Lagrangian $\mathcal{L}(\bm{\phi}, \bm{x}) = f_o(\bm{x}) + \sum_{j \in J} \phi_j
f_j(\bm{x})$. -/
def lagrangian (φ : J → ℝ) (x : EuclideanSpace ℂ n) : ℝ :=
  P.obj.eval x + ∑ j, φ j * (P.con j).eval x

lemma lagrangian_def (φ : J → ℝ) (x : EuclideanSpace ℂ n) :
    P.lagrangian φ x = P.obj.eval x + ∑ j, φ j * (P.con j).eval x := rfl

/-- The Lagrangian equals the evaluation of the combined quadratic
`P.obj + P.compositeQuad φ`. -/
theorem lagrangian_eq_eval (φ : J → ℝ) (x : EuclideanSpace ℂ n) :
    P.lagrangian φ x = (P.obj + P.compositeQuad φ).eval x := by
  simp [lagrangian_def]

/-- The Lagrangian is jointly continuous in `(φ, x)`. -/
theorem continuous_lagrangian :
    Continuous (fun p : (J → ℝ) × EuclideanSpace ℂ n ↦ P.lagrangian p.1 p.2) := by
  simp only [lagrangian_def]
  have hobj : Continuous (fun p : (J → ℝ) × EuclideanSpace ℂ n ↦ P.obj.eval p.2) :=
    P.obj.continuous_eval.comp continuous_snd
  have hcon : ∀ j : J, Continuous (fun p : (J → ℝ) × EuclideanSpace ℂ n ↦
      p.1 j * (P.con j).eval p.2) := fun j ↦
    ((continuous_apply j).comp continuous_fst).mul ((P.con j).continuous_eval.comp continuous_snd)
  fun_prop

/-- The Lagrangian is affine in the multiplier vector `φ`. -/
theorem affine_lagrangian (x : EuclideanSpace ℂ n) {φ₁ φ₂ : J → ℝ} {a b : ℝ} (hab : a + b = 1) :
    P.lagrangian (a • φ₁ + b • φ₂) x = a * P.lagrangian φ₁ x + b * P.lagrangian φ₂ x := by
  simp only [lagrangian_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  calc
    P.obj.eval x + (a * ∑ j, φ₁ j * (P.con j).eval x + b * ∑ j, φ₂ j * (P.con j).eval x)
      = (a + b) * P.obj.eval x +
          (a * ∑ j, φ₁ j * (P.con j).eval x + b * ∑ j, φ₂ j * (P.con j).eval x) := by
        rw [hab, one_mul]
    _ = a * (P.obj.eval x + ∑ j, φ₁ j * (P.con j).eval x) +
          b * (P.obj.eval x + ∑ j, φ₂ j * (P.con j).eval x) := by
        ring

/-- For fixed `x`, `φ ↦ P.lagrangian φ x` is convex on any convex set `s`. -/
theorem convexOn_lagrangian_left (x : EuclideanSpace ℂ n) {s : Set (J → ℝ)} (hs : Convex ℝ s) :
    ConvexOn ℝ s (fun φ ↦ P.lagrangian φ x) :=
  ⟨hs, fun _ _ _ _ _ _ _ _ hab ↦ (P.affine_lagrangian x hab).le⟩

/-- For fixed `x`, `φ ↦ P.lagrangian φ x` is concave on any convex set `s`. -/
theorem concaveOn_lagrangian_left (x : EuclideanSpace ℂ n) {s : Set (J → ℝ)} (hs : Convex ℝ s) :
    ConcaveOn ℝ s (fun φ ↦ P.lagrangian φ x) :=
  ⟨hs, fun _ _ _ _ _ _ _ _ hab ↦ (P.affine_lagrangian x hab).ge⟩

/-- Dual multiplier cone
$\Psi_{\mathtt{P}} = \{\bm{\phi} \ge \bm{0} \mid \bm{A}_o + \bm{A}_{\bm{\phi}} \succeq
\bm{0}\}$. -/
def dualCone : Set (J → ℝ) :=
  {φ | (∀ j, 0 ≤ φ j) ∧ (P.obj.A + (P.compositeQuad φ).A).PosSemidef}

lemma dualCone_def :
    P.dualCone = {φ | (∀ j, 0 ≤ φ j) ∧ (P.obj.A + (P.compositeQuad φ).A).PosSemidef} := rfl

@[simp, grind =]
lemma mem_dualCone_iff (φ : J → ℝ) :
    φ ∈ P.dualCone ↔ (∀ j, 0 ≤ φ j) ∧ (P.obj.A + (P.compositeQuad φ).A).PosSemidef := .rfl

/-- Strict dual multiplier cone
$\{\bm{\phi} \ge \bm{0} \mid \bm{A}_o + \bm{A}_{\bm{\phi}} \succ \bm{0}\}$. -/
def strictDualCone : Set (J → ℝ) :=
  {φ | (∀ j, 0 ≤ φ j) ∧ (P.obj.A + (P.compositeQuad φ).A).PosDef}

lemma strictDualCone_def :
    P.strictDualCone = {φ | (∀ j, 0 ≤ φ j) ∧ (P.obj.A + (P.compositeQuad φ).A).PosDef} := rfl

@[simp, grind =]
lemma mem_strictDualCone_iff (φ : J → ℝ) :
    φ ∈ P.strictDualCone ↔ (∀ j, 0 ≤ φ j) ∧ (P.obj.A + (P.compositeQuad φ).A).PosDef := .rfl

/-- Recession multiplier cone
$\Phi_{\mathtt{P}} = \{\bm{\phi} \ge \bm{0} \mid \bm{A}_{\bm{\phi}} \succeq \bm{0}\}$. -/
def recessionCone : Set (J → ℝ) :=
  {φ | (∀ j, 0 ≤ φ j) ∧ (P.compositeQuad φ).A.PosSemidef}

lemma recessionCone_def :
    P.recessionCone = {φ | (∀ j, 0 ≤ φ j) ∧ (P.compositeQuad φ).A.PosSemidef} := rfl

@[simp, grind =]
lemma mem_recessionCone_iff (φ : J → ℝ) :
    φ ∈ P.recessionCone ↔ (∀ j, 0 ≤ φ j) ∧ (P.compositeQuad φ).A.PosSemidef := .rfl

/-- Every strict dual multiplier lies in `P.dualCone`. -/
theorem strictDualCone_subset_dualCone : P.strictDualCone ⊆ P.dualCone :=
  fun _ h ↦ ⟨h.1, h.2.posSemidef⟩

/-- For `φ ∈ P.dualCone`, `x ↦ P.lagrangian φ x` is concave on `Set.univ`. -/
theorem concaveOn_lagrangian {φ : J → ℝ} (hφ : φ ∈ P.dualCone) :
    ConcaveOn ℝ Set.univ (fun x ↦ P.lagrangian φ x) := by
  have heq : (fun x ↦ P.lagrangian φ x) = (P.obj + P.compositeQuad φ).eval :=
    funext (P.lagrangian_eq_eval φ)
  rw [heq]
  exact ComplexQuad.concaveOn_eval_of_posSemidef (by simpa using hφ.2)

private lemma continuous_compositeQuad_A :
    Continuous (fun φ : J → ℝ ↦ (P.compositeQuad φ).A) := by
  simp only [A_compositeQuad]
  fun_prop

/-- The strict dual multiplier cone is nonempty. -/
theorem strictDualCone_nonempty : P.strictDualCone.Nonempty := by
  let f : ℝ → selfAdjoint (Matrix n n ℂ) := fun ε ↦
    ⟨ε • P.obj.A + P.kappaQuad.A,
      Matrix.isHermitian_iff_isSelfAdjoint.mp <|
        (by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
            star_trivial, P.obj.isHermitian.eq, P.kappaQuad.isHermitian.eq])⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_id.smul continuous_const).add continuous_const)
  have hf0 : f 0 ∈ {A : selfAdjoint (Matrix n n ℂ) | (A : Matrix n n ℂ).PosDef} := by
    simpa [f] using P.posDef_kappaMatrix
  have hopen : IsOpen (f ⁻¹' {A : selfAdjoint (Matrix n n ℂ) | (A : Matrix n n ℂ).PosDef}) :=
    Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hf_cont
  have hnhds : f ⁻¹' {A : selfAdjoint (Matrix n n ℂ) | (A : Matrix n n ℂ).PosDef} ∈ 𝓝 (0 : ℝ) :=
    hopen.mem_nhds hf0
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_mem : (f ε : Matrix n n ℂ).PosDef := hball <| by
    simp [ε, abs_of_pos hδ_pos, hδ_pos]
  let t : ℝ := ε⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hε_pos
  refine ⟨t • P.κ, fun j ↦ mul_nonneg ht_pos.le (P.κ_nonneg j), ?_⟩
  have hA_eq : P.obj.A + (P.compositeQuad (t • P.κ)).A = t • (f ε : Matrix n n ℂ) := by
    rw [compositeQuad_smul, ComplexQuad.A_smul, ← kappaQuad_def]
    dsimp only [f, t]
    rw [smul_add, smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul]
  rw [hA_eq]
  exact Matrix.PosDef.smul hε_mem ht_pos

/-- The dual multiplier cone is nonempty. -/
theorem dualCone_nonempty : P.dualCone.Nonempty :=
  P.strictDualCone_nonempty.mono P.strictDualCone_subset_dualCone

private lemma obj_add_A_compositeQuad_combo (φ₁ φ₂ : J → ℝ) {a b : ℝ} (hab : a + b = 1) :
    P.obj.A + (P.compositeQuad (a • φ₁ + b • φ₂)).A =
      a • (P.obj.A + (P.compositeQuad φ₁).A) + b • (P.obj.A + (P.compositeQuad φ₂).A) := by
  rw [compositeQuad_add, compositeQuad_smul, compositeQuad_smul, ComplexQuad.A_add,
    ComplexQuad.A_smul, ComplexQuad.A_smul, smul_add, smul_add]
  calc
    P.obj.A + (a • (P.compositeQuad φ₁).A + b • (P.compositeQuad φ₂).A)
      = (a + b) • P.obj.A + (a • (P.compositeQuad φ₁).A + b • (P.compositeQuad φ₂).A) := by
        rw [hab, one_smul]
    _ = (a • P.obj.A + a • (P.compositeQuad φ₁).A) +
          (b • P.obj.A + b • (P.compositeQuad φ₂).A) := by
        rw [add_smul]; abel

/-- The dual multiplier cone `P.dualCone` is convex. -/
theorem convex_dualCone : Convex ℝ P.dualCone := by
  intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hφ₁.1 j)) (mul_nonneg hb (hφ₂.1 j)), ?_⟩
  rw [P.obj_add_A_compositeQuad_combo φ₁ φ₂ hab]
  exact (hφ₁.2.smul ha).add (hφ₂.2.smul hb)

/-- The strict dual multiplier cone `P.strictDualCone` is convex. -/
theorem convex_strictDualCone : Convex ℝ P.strictDualCone := by
  intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hφ₁.1 j)) (mul_nonneg hb (hφ₂.1 j)), ?_⟩
  rw [P.obj_add_A_compositeQuad_combo φ₁ φ₂ hab]
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hφ₂.2
  · exact (hφ₁.2.smul ha_pos).add_posSemidef (hφ₂.2.posSemidef.smul hb)

/-- The dual multiplier cone `P.dualCone` is closed. -/
theorem isClosed_dualCone : IsClosed P.dualCone := by
  have hset : P.dualCone =
      (⋂ j : J, {φ : J → ℝ | 0 ≤ φ j}) ∩
        ((fun φ : J → ℝ ↦ P.obj.A + (P.compositeQuad φ).A) ⁻¹'
          {M : Matrix n n ℂ | M.PosSemidef}) := by
    ext φ; simp [dualCone_def]
  rw [hset]
  refine (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter ?_
  exact isClosed_setOfPred_posSemidef.preimage (continuous_const.add P.continuous_compositeQuad_A)

/-- The dual multiplier cone is the closure of the strict dual multiplier cone. -/
theorem closure_strictDualCone_eq_dualCone : closure P.strictDualCone = P.dualCone := by
  refine Subset.antisymm (closure_minimal P.strictDualCone_subset_dualCone P.isClosed_dualCone) ?_
  intro φ hφ
  obtain ⟨φ₀, hφ₀⟩ := P.strictDualCone_nonempty
  have htend : Tendsto (fun t : ℝ ↦ (1 - t) • φ + t • φ₀) (𝓝[>] (0 : ℝ)) (𝓝 φ) := by
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) • φ + t • φ₀) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    simpa using (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with t ht_pos ht_Ioo
  refine ⟨fun j ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr ht_Ioo.2.le) (hφ.1 j))
    (mul_nonneg ht_pos.le (hφ₀.1 j)), ?_⟩
  rw [P.obj_add_A_compositeQuad_combo φ φ₀ (sub_add_cancel 1 t)]
  exact Matrix.PosDef.posSemidef_add (hφ.2.smul (sub_nonneg.mpr ht_Ioo.2.le))
    (hφ₀.2.smul ht_pos)

/-- Zero belongs to the recession cone `P.recessionCone`. -/
theorem zero_mem_recessionCone : (0 : J → ℝ) ∈ P.recessionCone := by
  refine ⟨fun _ ↦ le_rfl, ?_⟩
  simp [Matrix.PosSemidef.zero]

/-- The recession cone `P.recessionCone` is convex. -/
theorem convex_recessionCone : Convex ℝ P.recessionCone := by
  intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb _
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hφ₁.1 j)) (mul_nonneg hb (hφ₂.1 j)), ?_⟩
  rw [compositeQuad_add, compositeQuad_smul, compositeQuad_smul, ComplexQuad.A_add,
    ComplexQuad.A_smul, ComplexQuad.A_smul]
  exact (hφ₁.2.smul ha).add (hφ₂.2.smul hb)

/-- The recession cone `P.recessionCone` is closed. -/
theorem isClosed_recessionCone : IsClosed P.recessionCone := by
  have hset : P.recessionCone =
      (⋂ j : J, {φ : J → ℝ | 0 ≤ φ j}) ∩
        ((fun φ : J → ℝ ↦ (P.compositeQuad φ).A) ⁻¹' {M : Matrix n n ℂ | M.PosSemidef}) := by
    ext φ; simp [recessionCone_def]
  rw [hset]
  refine (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter ?_
  exact isClosed_setOfPred_posSemidef.preimage P.continuous_compositeQuad_A

end LagrangianAndCones

section ValuesAndSemicontinuity

variable {J n : Type*} [Fintype J] [Fintype n] (P : CompactQCQP J n)

/-- Dual function
$\mathcal{D}(\bm{\phi}) = \sup_{\bm{x} \in F_{\bm{\kappa}}} \mathcal{L}(\bm{\phi}, \bm{x})$. -/
def dualFun (φ : J → ℝ) : ℝ :=
  sSup ((fun x ↦ P.lagrangian φ x) '' P.kappaSet)

lemma dualFun_def (φ : J → ℝ) :
    P.dualFun φ = sSup ((fun x ↦ P.lagrangian φ x) '' P.kappaSet) := rfl

/-- Value of the dual program
$\mathtt{D}(\mathtt{P}) = \inf_{\bm{\phi} \in \Psi_{\mathtt{P}}} \mathcal{D}(\bm{\phi})$ in
`EReal`. -/
def dualVal : EReal :=
  ⨅ φ ∈ P.dualCone, (P.dualFun φ : EReal)

lemma dualVal_def : P.dualVal = ⨅ φ ∈ P.dualCone, (P.dualFun φ : EReal) := rfl

/-- Sion function
$\mathcal{S}(\bm{x}) = \inf_{\bm{\phi} \in \Psi_{\mathtt{P}}} \mathcal{L}(\bm{\phi}, \bm{x})$
in `EReal`. -/
def sionFun (x : EuclideanSpace ℂ n) : EReal :=
  ⨅ φ ∈ P.dualCone, (P.lagrangian φ x : EReal)

lemma sionFun_def (x : EuclideanSpace ℂ n) :
    P.sionFun x = ⨅ φ ∈ P.dualCone, (P.lagrangian φ x : EReal) := rfl

/-- Value of the Sion program
$\mathtt{S}(\mathtt{P}) = \sup_{\bm{x} \in F_{\bm{\kappa}}} \mathcal{S}(\bm{x})$ in `EReal`. -/
def sionVal : EReal :=
  ⨆ x ∈ P.kappaSet, P.sionFun x

lemma sionVal_def : P.sionVal = ⨆ x ∈ P.kappaSet, P.sionFun x := rfl

/-- Sion set
$S_{\mathtt{P}} = \{\bm{x} \in F_{\bm{\kappa}} \mid \mathcal{S}(\bm{x}) \neq -\infty\}$. -/
def sionSet : Set (EuclideanSpace ℂ n) :=
  {x ∈ P.kappaSet | P.sionFun x ≠ ⊥}

lemma sionSet_def : P.sionSet = {x ∈ P.kappaSet | P.sionFun x ≠ ⊥} := rfl

@[simp, grind =]
lemma mem_sionSet_iff (x : EuclideanSpace ℂ n) :
    x ∈ P.sionSet ↔ x ∈ P.kappaSet ∧ P.sionFun x ≠ ⊥ := .rfl

/-- Primal value $\sup_{\bm{x} \in F_{\mathtt{P}}} f_o(\bm{x})$ in `EReal`. -/
def primalVal : EReal :=
  ⨆ x ∈ P.feasibleSet, (P.obj.eval x : EReal)

lemma primalVal_def : P.primalVal = ⨆ x ∈ P.feasibleSet, (P.obj.eval x : EReal) := rfl

/-- Strong duality predicate $\mathtt{D}(\mathtt{P}) = \mathtt{P}$. -/
def IsStronglyDual : Prop :=
  P.dualVal = P.primalVal

lemma isStronglyDual_def : P.IsStronglyDual = (P.dualVal = P.primalVal) := rfl

@[simp, grind =]
lemma isStronglyDual_iff : P.IsStronglyDual ↔ P.dualVal = P.primalVal := .rfl

private lemma continuous_lagrangian_right (φ : J → ℝ) :
    Continuous (fun x ↦ P.lagrangian φ x) :=
  P.continuous_lagrangian.comp (continuous_const.prodMk continuous_id)

private lemma continuous_lagrangian_left (x : EuclideanSpace ℂ n) :
    Continuous (fun φ ↦ P.lagrangian φ x) :=
  P.continuous_lagrangian.comp (continuous_id.prodMk continuous_const)

private lemma bddAbove_image_lagrangian (φ : J → ℝ) :
    BddAbove ((fun x ↦ P.lagrangian φ x) '' P.kappaSet) :=
  (P.isCompact_kappaSet.image (P.continuous_lagrangian_right φ)).bddAbove

/-- For every multiplier `φ`, the supremum defining `P.dualFun φ` is attained on `P.kappaSet`. -/
theorem dualFun_attained (φ : J → ℝ) :
    ∃ x ∈ P.kappaSet, P.lagrangian φ x = P.dualFun φ := by
  obtain ⟨x, hx, hmax⟩ := P.isCompact_kappaSet.exists_isMaxOn P.kappaSet_nonempty
    (P.continuous_lagrangian_right φ).continuousOn
  refine ⟨x, hx, ?_⟩
  rw [dualFun_def]
  exact le_antisymm
    (le_csSup (P.bddAbove_image_lagrangian φ) ⟨x, hx, rfl⟩)
    (csSup_le (P.kappaSet_nonempty.image _) fun y ⟨z, hz, hy⟩ ↦ hy ▸ hmax hz)

/-- Pointwise upper bound on `P.kappaSet` by `P.dualFun φ`. -/
theorem le_dualFun (φ : J → ℝ) {x : EuclideanSpace ℂ n} (hx : x ∈ P.kappaSet) :
    P.lagrangian φ x ≤ P.dualFun φ :=
  le_csSup (P.bddAbove_image_lagrangian φ) ⟨x, hx, rfl⟩

/-- `EReal` supremum characterization of `P.dualFun φ`. -/
theorem dualFun_coe_eq_iSup_lagrangian (φ : J → ℝ) :
    (P.dualFun φ : EReal) = ⨆ x ∈ P.kappaSet, (P.lagrangian φ x : EReal) := by
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := P.dualFun_attained φ
  refine le_antisymm ?_ ?_
  · rw [← hx₀_eq]
    exact le_iSup₂_of_le x₀ hx₀ le_rfl
  · exact iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (P.le_dualFun φ hx)

/-- The dual function `P.dualFun` is convex on `Set.univ`. -/
theorem convexOn_dualFun_univ : ConvexOn ℝ Set.univ P.dualFun := by
  refine ⟨convex_univ, fun φ₁ _ φ₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨x, hx, hx_eq⟩ := P.dualFun_attained (a • φ₁ + b • φ₂)
  rw [← hx_eq, P.affine_lagrangian x hab]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (P.le_dualFun φ₁ hx) ha)
    (mul_le_mul_of_nonneg_left (P.le_dualFun φ₂ hx) hb)

/-- The dual function `P.dualFun` is convex on `P.dualCone`. -/
theorem convexOn_dualFun : ConvexOn ℝ P.dualCone P.dualFun :=
  P.convexOn_dualFun_univ.subset (Set.subset_univ _) P.convex_dualCone

/-- The dual function `P.dualFun` is lower semicontinuous everywhere. -/
theorem lowerSemicontinuous_dualFun : LowerSemicontinuous P.dualFun := by
  intro φ₀ y hy
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := P.dualFun_attained φ₀
  rw [← hx₀_eq] at hy
  filter_upwards [(P.continuous_lagrangian_left x₀).continuousAt.eventually
    (isOpen_Ioi.mem_nhds hy)] with φ hφ
  exact lt_of_lt_of_le hφ (P.le_dualFun φ hx₀)

/-- The dual function `P.dualFun` is lower semicontinuous on `P.dualCone`. -/
theorem lowerSemicontinuousOn_dualFun : LowerSemicontinuousOn P.dualFun P.dualCone :=
  P.lowerSemicontinuous_dualFun.lowerSemicontinuousOn P.dualCone

/-- The `EReal`-valued Sion function `P.sionFun` is quasiconcave on `Set.univ`. -/
theorem quasiconcaveOn_sionFun_ereal_univ : QuasiconcaveOn ℝ Set.univ P.sionFun := by
  refine Convex.quasiconcaveOn_of_convex_ge convex_univ fun r ↦ ?_
  have hset : {x : EuclideanSpace ℂ n | r ≤ P.sionFun x} =
      ⋂ φ ∈ P.dualCone, {x : EuclideanSpace ℂ n | r ≤ (P.lagrangian φ x : EReal)} := by
    ext x
    simp [sionFun_def, le_iInf_iff]
  rw [hset]
  refine convex_iInter₂ fun φ hφ ↦ ?_
  have hqc : QuasiconcaveOn ℝ Set.univ (fun x ↦ (P.lagrangian φ x : EReal)) :=
    (P.concaveOn_lagrangian hφ).quasiconcaveOn.monotone_comp
      (g := Real.toEReal) EReal.coe_strictMono.monotone
  simpa using hqc r

/-- The `EReal`-valued Sion function `P.sionFun` is quasiconcave on `P.kappaSet`. -/
theorem quasiconcaveOn_sionFun_ereal : QuasiconcaveOn ℝ P.kappaSet P.sionFun :=
  P.convex_kappaSet.quasiconcaveOn_restrict P.quasiconcaveOn_sionFun_ereal_univ
    (Set.subset_univ _)

/-- The `EReal`-valued Sion function `P.sionFun` is upper semicontinuous everywhere. -/
theorem upperSemicontinuous_sionFun_ereal : UpperSemicontinuous P.sionFun := by
  have heq : P.sionFun = fun x ↦ ⨅ φ ∈ P.dualCone, (P.lagrangian φ x : EReal) :=
    funext P.sionFun_def
  rw [heq]
  exact upperSemicontinuous_biInf fun φ _ ↦
    (continuous_coe_real_ereal.comp (P.continuous_lagrangian_right φ)).upperSemicontinuous

/-- The `EReal`-valued Sion function `P.sionFun` is upper semicontinuous on `P.kappaSet`. -/
theorem upperSemicontinuousOn_sionFun_ereal : UpperSemicontinuousOn P.sionFun P.kappaSet :=
  P.upperSemicontinuous_sionFun_ereal.upperSemicontinuousOn P.kappaSet

/-- Weak primal-to-Sion inequality: $\mathtt{P} \le \mathtt{S}(\mathtt{P})$. -/
theorem primalVal_le_sionVal : P.primalVal ≤ P.sionVal := by
  refine iSup₂_le fun x hx ↦ le_iSup₂_of_le x (P.feasibleSet_subset_kappaSet hx) ?_
  refine le_iInf₂ fun φ hφ ↦ EReal.coe_le_coe_iff.mpr ?_
  rw [lagrangian_def]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hφ.1 j) (hx j))

/-- Weak minimax inequality: $\mathtt{S}(\mathtt{P}) \le \mathtt{D}(\mathtt{P})$. -/
theorem sionVal_le_dualVal : P.sionVal ≤ P.dualVal := by
  refine iSup₂_le fun x hx ↦ le_iInf₂ fun φ hφ ↦ ?_
  rw [P.dualFun_coe_eq_iSup_lagrangian]
  exact iInf₂_le_of_le φ hφ (le_iSup₂_of_le x hx le_rfl)

/-- Weak Lagrangian duality: $\mathtt{P} \le \mathtt{D}(\mathtt{P})$. -/
theorem primalVal_le_dualVal : P.primalVal ≤ P.dualVal :=
  P.primalVal_le_sionVal.trans P.sionVal_le_dualVal

end ValuesAndSemicontinuity

end CompactQCQP

end Optimization

end

end Papers.arxiv_2504_14083
