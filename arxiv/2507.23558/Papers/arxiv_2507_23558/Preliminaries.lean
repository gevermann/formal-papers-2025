module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nick Tsipinakis and Panos Parpas,
"Convergence rates of Newton's method for strongly self-concordant minimization",
arXiv:2507.23558 (v1), https://arxiv.org/abs/2507.23558. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.SelfConcordant.Nesterov
public import PaperLib.Optimization.SelfConcordant.Strong

/-!
# Preliminaries: Self-Concordant Newton Sequences and Strongly Self-Concordant Structure

Formalization of Sections 1–2 of Nick Tsipinakis and Panos Parpas, *Convergence rates of Newton's
method for strongly self-concordant minimization* (`arXiv:2507.23558v1`,
`sn-article.tex`, Sections 1–2):

1. **Damped and pure Newton sequences**:
   `Papers.arxiv_2507_23558.IsSelfConcordantDampedNewtonSeq`,
   `Papers.arxiv_2507_23558.selfConcordantDampedNewtonIter`,
   `Papers.arxiv_2507_23558.IsPureNewtonSeq`, and `Papers.arxiv_2507_23558.pureNewtonIter`,
   together with their `_def`, `_iff`, `_zero`, `_succ`, and sequence-membership APIs.
2. **Self-concordant damped decrease and pure quadratic convergence**:
   `Papers.arxiv_2507_23558.selfConcordant_dampedNewtonSeq_decrease` and
   `Papers.arxiv_2507_23558.selfConcordant_dampedNewtonSeq_decrease_fin`
   (`\eqref{ineq: newton first phase self concor}`),
   `Papers.arxiv_2507_23558.selfConcordant_pureNewtonSeq_quadratic` and
   `Papers.arxiv_2507_23558.selfConcordant_pureNewtonSeq_quadratic_fin`
   (`\eqref{ineq: newton quadratic phase self concor with Msc}`), and the quadratic-zone
   contraction theorems `Papers.arxiv_2507_23558.selfConcordant_pureNewtonSeq_contraction` and
   `Papers.arxiv_2507_23558.selfConcordant_pureNewtonSeq_strict_contraction`.
3. **Strongly self-concordant characterizations and Rodomanov–Nesterov Lemma**:
   `EuclideanSpace ℝ (Fin n)` characterizations
   `Papers.arxiv_2507_23558.isStronglySelfConcordant_fin_iff`,
   `Papers.arxiv_2507_23558.stronglySelfConcordant_implies_selfConcordant_half_fin`,
   `Papers.arxiv_2507_23558.stronglyConvex_lipschitzHessian_implies_stronglySelfConcordant_fin`,
   `Papers.arxiv_2507_23558.stronglySelfConcordant_comp_affineEquiv_iff_fin`, and
   `Papers.arxiv_2507_23558.stronglySelfConcordant_posDef_quadratic_fin` (strong
   self-concordance, strict convexity, and unique global minimizer), followed by the bundled
   Rodomanov–Nesterov bounds `Papers.arxiv_2507_23558.rodomanov_stronglySelfConcordant_bounds`
   and `Papers.arxiv_2507_23558.rodomanov_stronglySelfConcordant_bounds_fin`.

## Main declarations

* `Papers.arxiv_2507_23558.IsSelfConcordant`, `Papers.arxiv_2507_23558.nesterovOmega`,
  `Papers.arxiv_2507_23558.hessianLocalNorm`, `Papers.arxiv_2507_23558.hessianDualNorm`,
  `Papers.arxiv_2507_23558.newtonDecrement`, `Papers.arxiv_2507_23558.dampedNewtonDir`,
  `Papers.arxiv_2507_23558.averageHessianMat`,
  `Papers.arxiv_2507_23558.IsStronglySelfConcordant`.
* `Papers.arxiv_2507_23558.IsSelfConcordantDampedNewtonSeq`,
  `Papers.arxiv_2507_23558.selfConcordantDampedNewtonIter`,
  `Papers.arxiv_2507_23558.IsPureNewtonSeq`, `Papers.arxiv_2507_23558.pureNewtonIter`.
* `Papers.arxiv_2507_23558.selfConcordant_dampedNewtonSeq_decrease`,
  `Papers.arxiv_2507_23558.selfConcordant_dampedNewtonSeq_decrease_fin`,
  `Papers.arxiv_2507_23558.selfConcordant_pureNewtonSeq_quadratic`,
  `Papers.arxiv_2507_23558.selfConcordant_pureNewtonSeq_quadratic_fin`,
  `Papers.arxiv_2507_23558.selfConcordant_pureNewtonSeq_contraction`,
  `Papers.arxiv_2507_23558.selfConcordant_pureNewtonSeq_strict_contraction`.
* `Papers.arxiv_2507_23558.isStronglySelfConcordant_fin_iff`,
  `Papers.arxiv_2507_23558.stronglySelfConcordant_implies_selfConcordant_half_fin`,
  `Papers.arxiv_2507_23558.stronglyConvex_lipschitzHessian_implies_stronglySelfConcordant_fin`,
  `Papers.arxiv_2507_23558.stronglySelfConcordant_comp_affineEquiv_iff_fin`,
  `Papers.arxiv_2507_23558.stronglySelfConcordant_posDef_quadratic_fin`.
* `Papers.arxiv_2507_23558.rodomanov_stronglySelfConcordant_bounds`,
  `Papers.arxiv_2507_23558.rodomanov_stronglySelfConcordant_bounds_fin`.

## Source correspondence

Read against `sn-article.tex` (Sections 1–2):

* `\label{def: self concordant func}`,
  `\label{eq: def r_k, d_k}`: recalled as
  `Papers.arxiv_2507_23558.IsSelfConcordant`, `Papers.arxiv_2507_23558.nesterovOmega`,
  `Papers.arxiv_2507_23558.hessianLocalNorm`, `Papers.arxiv_2507_23558.hessianDualNorm`,
  `Papers.arxiv_2507_23558.newtonDecrement`, `Papers.arxiv_2507_23558.dampedNewtonDir`,
  and `Papers.arxiv_2507_23558.averageHessianMat`.
* `\label{thm: newton first phase self concor}`,
  `\label{ineq: newton first phase self concor}`:
  `Papers.arxiv_2507_23558.IsSelfConcordantDampedNewtonSeq`,
  `Papers.arxiv_2507_23558.selfConcordantDampedNewtonIter`,
  `Papers.arxiv_2507_23558.selfConcordant_dampedNewtonSeq_decrease`,
  `Papers.arxiv_2507_23558.selfConcordant_dampedNewtonSeq_decrease_fin`.
* `\label{thm: newton quadratic phase self concor}`,
  `\label{ineq: newton quadratic phase self concor with Msc}`:
  `Papers.arxiv_2507_23558.IsPureNewtonSeq`, `Papers.arxiv_2507_23558.pureNewtonIter`,
  `Papers.arxiv_2507_23558.selfConcordant_pureNewtonSeq_quadratic`,
  `Papers.arxiv_2507_23558.selfConcordant_pureNewtonSeq_quadratic_fin`,
  `Papers.arxiv_2507_23558.selfConcordant_pureNewtonSeq_contraction`,
  `Papers.arxiv_2507_23558.selfConcordant_pureNewtonSeq_strict_contraction`.
* `\label{def: strongly self concordance}`, `\label{ineq: strong self conc}`:
  `Papers.arxiv_2507_23558.IsStronglySelfConcordant`,
  `Papers.arxiv_2507_23558.isStronglySelfConcordant_fin_iff`,
  `Papers.arxiv_2507_23558.stronglySelfConcordant_implies_selfConcordant_half_fin`,
  `Papers.arxiv_2507_23558.stronglyConvex_lipschitzHessian_implies_stronglySelfConcordant_fin`,
  `Papers.arxiv_2507_23558.stronglySelfConcordant_comp_affineEquiv_iff_fin`,
  `Papers.arxiv_2507_23558.stronglySelfConcordant_posDef_quadratic_fin`.
* `\label{lemma: rodomanov self-concordant}` (`\eqref{ineq: hessian comparison x_k x_k+1}`,
  `\eqref{ineq: average hessian for x_k}`, `\eqref{ineq: average hessian for x_k+1}`):
  `Papers.arxiv_2507_23558.rodomanov_stronglySelfConcordant_bounds`,
  `Papers.arxiv_2507_23558.rodomanov_stronglySelfConcordant_bounds_fin`.
-/

public section

namespace Papers.arxiv_2507_23558

open Filter InnerProductSpace Optimization Set
open scoped Matrix MatrixOrder RealInnerProductSpace

/-- Self-concordance predicate. -/
public abbrev IsSelfConcordant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (Msc : ℝ) : Prop :=
  Optimization.IsSelfConcordant f Msc

/-- Nesterov auxiliary function `ω(t) = t - log (1 + t)`. -/
public noncomputable abbrev nesterovOmega (t : ℝ) : ℝ := Conic.nesterovOmega t

/-- Local Hessian norm `‖u‖_x = ⟪∇²f(x) u, u⟫^{1/2}`. -/
public noncomputable abbrev hessianLocalNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x y : EuclideanSpace ℝ ι) : ℝ :=
  Optimization.hessianLocalNorm f x y

/-- Dual local Hessian norm `‖v‖_x^* = ⟪(∇²f(x))⁻¹ v, v⟫^{1/2}`. -/
public noncomputable abbrev hessianDualNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x y : EuclideanSpace ℝ ι) : ℝ :=
  Optimization.hessianDualNorm f x y

/-- Newton decrement `λ(x) = ‖∇f(x)‖_x^*`. -/
public noncomputable abbrev newtonDecrement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Optimization.newtonDecrement f x

/-- Damped Newton step direction `d_k = -(1 + α_k)⁻¹ ∇²f(x_k)⁻¹ ∇f(x_k)`. -/
public noncomputable abbrev dampedNewtonDir {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (α : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Optimization.dampedNewtonDir f α x

/-- Segment-averaged Hessian `G_k = ∫₀¹ ∇²f(x_k + t (x_{k+1} - x_k)) dt`. -/
public noncomputable abbrev averageHessianMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x y : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Optimization.averageHessianMat f x y

/-- Strong self-concordance predicate. -/
public abbrev IsStronglySelfConcordant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (M : ℝ) : Prop :=
  Optimization.IsStronglySelfConcordant f M

/-! ### 1. Self-concordant damped and pure Newton sequences -/

section NewtonSequences

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A sequence `(xₖ)` in `EuclideanSpace ℝ ι` is generated by the self-concordant damped Newton
method with parameter `Msc` if
`x (k + 1) = dampedNewtonStep f (Msc * newtonDecrement f (x k)) (x k)` for every `k : ℕ`. -/
@[expose] def IsSelfConcordantDampedNewtonSeq (f : EuclideanSpace ℝ ι → ℝ) (Msc : ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) : Prop :=
  ∀ k : ℕ, x (k + 1) = dampedNewtonStep f (Msc * newtonDecrement f (x k)) (x k)

theorem isSelfConcordantDampedNewtonSeq_def (f : EuclideanSpace ℝ ι → ℝ) (Msc : ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) :
    IsSelfConcordantDampedNewtonSeq f Msc x =
      (∀ k : ℕ, x (k + 1) = dampedNewtonStep f (Msc * newtonDecrement f (x k)) (x k)) := rfl

@[simp, grind =]
theorem isSelfConcordantDampedNewtonSeq_iff {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} :
    IsSelfConcordantDampedNewtonSeq f Msc x ↔
      ∀ k : ℕ, x (k + 1) = dampedNewtonStep f (Msc * newtonDecrement f (x k)) (x k) :=
  Iff.rfl

/-- Canonical `k`-th iterate of the self-concordant damped Newton method starting from `x₀`. -/
@[expose] noncomputable def selfConcordantDampedNewtonIter (f : EuclideanSpace ℝ ι → ℝ) (Msc : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) : EuclideanSpace ℝ ι :=
  (fun z ↦ dampedNewtonStep f (Msc * newtonDecrement f z) z)^[k] x₀

theorem selfConcordantDampedNewtonIter_def (f : EuclideanSpace ℝ ι → ℝ) (Msc : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    selfConcordantDampedNewtonIter f Msc x₀ k =
      (fun z ↦ dampedNewtonStep f (Msc * newtonDecrement f z) z)^[k] x₀ := rfl

@[simp]
theorem selfConcordantDampedNewtonIter_zero (f : EuclideanSpace ℝ ι → ℝ) (Msc : ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    selfConcordantDampedNewtonIter f Msc x₀ 0 = x₀ := rfl

@[simp]
theorem selfConcordantDampedNewtonIter_succ (f : EuclideanSpace ℝ ι → ℝ) (Msc : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    selfConcordantDampedNewtonIter f Msc x₀ (k + 1) =
      dampedNewtonStep f (Msc * newtonDecrement f (selfConcordantDampedNewtonIter f Msc x₀ k))
        (selfConcordantDampedNewtonIter f Msc x₀ k) :=
  Function.iterate_succ_apply' _ k x₀

/-- The iterate sequence `selfConcordantDampedNewtonIter f Msc x₀` satisfies
`IsSelfConcordantDampedNewtonSeq f Msc`. -/
theorem isSelfConcordantDampedNewtonSeq_selfConcordantDampedNewtonIter
    (f : EuclideanSpace ℝ ι → ℝ) (Msc : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    IsSelfConcordantDampedNewtonSeq f Msc (selfConcordantDampedNewtonIter f Msc x₀) :=
  fun k ↦ selfConcordantDampedNewtonIter_succ f Msc x₀ k

/-- A sequence `(xₖ)` in `EuclideanSpace ℝ ι` is generated by the pure Newton method if
`x (k + 1) = pureNewtonStep f (x k)` for every `k : ℕ`. -/
@[expose] def IsPureNewtonSeq (f : EuclideanSpace ℝ ι → ℝ) (x : ℕ → EuclideanSpace ℝ ι) : Prop :=
  ∀ k : ℕ, x (k + 1) = pureNewtonStep f (x k)

theorem isPureNewtonSeq_def (f : EuclideanSpace ℝ ι → ℝ) (x : ℕ → EuclideanSpace ℝ ι) :
    IsPureNewtonSeq f x = (∀ k : ℕ, x (k + 1) = pureNewtonStep f (x k)) := rfl

@[simp, grind =]
theorem isPureNewtonSeq_iff {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι} :
    IsPureNewtonSeq f x ↔ ∀ k : ℕ, x (k + 1) = pureNewtonStep f (x k) :=
  Iff.rfl

/-- Canonical `k`-th iterate of the pure Newton method starting from `x₀`. -/
@[expose] noncomputable def pureNewtonIter (f : EuclideanSpace ℝ ι → ℝ) (x₀ : EuclideanSpace ℝ ι)
    (k : ℕ) : EuclideanSpace ℝ ι :=
  (pureNewtonStep f)^[k] x₀

theorem pureNewtonIter_def (f : EuclideanSpace ℝ ι → ℝ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    pureNewtonIter f x₀ k = (pureNewtonStep f)^[k] x₀ := rfl

@[simp]
theorem pureNewtonIter_zero (f : EuclideanSpace ℝ ι → ℝ) (x₀ : EuclideanSpace ℝ ι) :
    pureNewtonIter f x₀ 0 = x₀ := rfl

@[simp]
theorem pureNewtonIter_succ (f : EuclideanSpace ℝ ι → ℝ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    pureNewtonIter f x₀ (k + 1) = pureNewtonStep f (pureNewtonIter f x₀ k) :=
  Function.iterate_succ_apply' _ k x₀

/-- The iterate sequence `pureNewtonIter f x₀` satisfies `IsPureNewtonSeq f`. -/
theorem isPureNewtonSeq_pureNewtonIter (f : EuclideanSpace ℝ ι → ℝ) (x₀ : EuclideanSpace ℝ ι) :
    IsPureNewtonSeq f (pureNewtonIter f x₀) :=
  fun k ↦ pureNewtonIter_succ f x₀ k

end NewtonSequences

/-! ### 2. Self-concordant damped decrease and pure quadratic convergence -/

section SelfConcordantRates

section Poly

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Global decrease of the self-concordant damped Newton sequence along a strictly convex
`Msc`-self-concordant objective (`Msc > 0`). -/
theorem selfConcordant_dampedNewtonSeq_decrease {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} (hf : IsSelfConcordant f Msc)
    (hstrict : StrictConvexOn ℝ Set.univ f) (hM : 0 < Msc)
    (hx : IsSelfConcordantDampedNewtonSeq f Msc x) :
    ∀ k : ℕ,
      f (x (k + 1)) ≤
        f (x k) - (1 / Msc ^ 2) * Conic.nesterovOmega (Msc * newtonDecrement f (x k)) := by
  intro k
  rw [hx k]
  exact hf.dampedNewtonStep_le hstrict hM (x k)

/-- Local quadratic convergence of the pure Newton sequence for a strictly convex
`Msc`-self-concordant objective (`Msc > 0`) when `newtonDecrement f (x k) < 1 / Msc`. -/
theorem selfConcordant_pureNewtonSeq_quadratic {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} (hf : IsSelfConcordant f Msc)
    (hstrict : StrictConvexOn ℝ Set.univ f) (hM : 0 < Msc) (hx : IsPureNewtonSeq f x) {k : ℕ}
    (hlam : newtonDecrement f (x k) < 1 / Msc) :
    newtonDecrement f (x (k + 1)) ≤
      Msc * newtonDecrement f (x k) ^ 2 / (1 - Msc * newtonDecrement f (x k)) ^ 2 := by
  rw [hx k]
  exact hf.newtonDecrement_pureNewtonStep_le hstrict hM hlam

/-- Monotonicity (non-expansion) of the Newton decrement along a pure Newton step when
`newtonDecrement f (x k) ≤ (3 - √5) / (2 Msc)`. -/
theorem selfConcordant_pureNewtonSeq_contraction {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} (hf : IsSelfConcordant f Msc)
    (hstrict : StrictConvexOn ℝ Set.univ f) (hM : 0 < Msc) (hx : IsPureNewtonSeq f x) {k : ℕ}
    (hlam : newtonDecrement f (x k) ≤ (3 - Real.sqrt 5) / (2 * Msc)) :
    newtonDecrement f (x (k + 1)) ≤ newtonDecrement f (x k) := by
  rw [hx k]
  exact hf.newtonDecrement_pureNewtonStep_le_self hstrict hM hlam

/-- Strict contraction of a nonzero Newton decrement along a pure Newton step when
`0 < newtonDecrement f (x k) < (3 - √5) / (2 Msc)`. -/
theorem selfConcordant_pureNewtonSeq_strict_contraction {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} (hf : IsSelfConcordant f Msc)
    (hstrict : StrictConvexOn ℝ Set.univ f) (hM : 0 < Msc) (hx : IsPureNewtonSeq f x) {k : ℕ}
    (hlam0 : 0 < newtonDecrement f (x k))
    (hlam : newtonDecrement f (x k) < (3 - Real.sqrt 5) / (2 * Msc)) :
    newtonDecrement f (x (k + 1)) < newtonDecrement f (x k) := by
  rw [hx k]
  exact hf.newtonDecrement_pureNewtonStep_lt_self hstrict hM hlam0 hlam

end Poly

section FinN

/-- Specialization to `EuclideanSpace ℝ (Fin n)` of the global decrease bound for the
self-concordant damped Newton sequence. -/
theorem selfConcordant_dampedNewtonSeq_decrease_fin {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Msc : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} (hf : IsSelfConcordant f Msc)
    (hstrict : StrictConvexOn ℝ Set.univ f) (hM : 0 < Msc)
    (hx : IsSelfConcordantDampedNewtonSeq f Msc x) :
    ∀ k : ℕ,
      f (x (k + 1)) ≤
        f (x k) - (1 / Msc ^ 2) * Conic.nesterovOmega (Msc * newtonDecrement f (x k)) :=
  selfConcordant_dampedNewtonSeq_decrease hf hstrict hM hx

/-- Specialization to `EuclideanSpace ℝ (Fin n)` of the local quadratic convergence bound for the
pure Newton sequence when `newtonDecrement f (x k) < 1 / Msc`. -/
theorem selfConcordant_pureNewtonSeq_quadratic_fin {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Msc : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} (hf : IsSelfConcordant f Msc)
    (hstrict : StrictConvexOn ℝ Set.univ f) (hM : 0 < Msc) (hx : IsPureNewtonSeq f x) {k : ℕ}
    (hlam : newtonDecrement f (x k) < 1 / Msc) :
    newtonDecrement f (x (k + 1)) ≤
      Msc * newtonDecrement f (x k) ^ 2 / (1 - Msc * newtonDecrement f (x k)) ^ 2 :=
  selfConcordant_pureNewtonSeq_quadratic hf hstrict hM hx hlam

end FinN

end SelfConcordantRates

/-! ### 3. Strongly self-concordant structural claims and Rodomanov–Nesterov Lemma -/

section StronglySelfConcordantPreliminaries

/-- Characterization of `IsStronglySelfConcordant f M` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isStronglySelfConcordant_fin_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} :
    IsStronglySelfConcordant f M ↔
      0 < M ∧ ContDiff ℝ 2 f ∧ ConvexOn ℝ Set.univ f ∧
        ∀ x y z w : EuclideanSpace ℝ (Fin n),
          hessianMat f y - hessianMat f x ≤ (M * hessianLocalNorm f z (x - y)) • hessianMat f w :=
  isStronglySelfConcordant_iff

/-- A `C³` `M`-strongly self-concordant function on `EuclideanSpace ℝ (Fin n)` is
`(M / 2)`-self-concordant. -/
theorem stronglySelfConcordant_implies_selfConcordant_half_fin {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hf : IsStronglySelfConcordant f M)
    (hf3 : ContDiff ℝ 3 f) :
    IsSelfConcordant f (M / 2) :=
  hf.isSelfConcordant hf3

/-- On `EuclideanSpace ℝ (Fin n)`, a `C²` function whose Hessian satisfies `μ • 1 ≤ ∇²f(x)`
(`0 < μ`) and whose Hessian quadratic form is `L`-Lipschitz (`0 < L`) is
`(L / μ ^ (3 / 2))`-strongly self-concordant. -/
theorem stronglyConvex_lipschitzHessian_implies_stronglySelfConcordant_fin {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hf : ContDiff ℝ 2 f)
    (hstrong : ∀ x : EuclideanSpace ℝ (Fin n), μ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ hessianMat f x)
    (hlip : ∀ x y u : EuclideanSpace ℝ (Fin n),
      |u.ofLp ⬝ᵥ ((hessianMat f y - hessianMat f x) *ᵥ u.ofLp)| ≤ L * ‖x - y‖ * ‖u‖ ^ 2) :
    IsStronglySelfConcordant f (L / μ ^ ((3 : ℝ) / 2)) :=
  isStronglySelfConcordant_of_stronglyConvex_lipschitzHessian hμ hL hf hstrong hlip

/-- Affine invariance on `EuclideanSpace ℝ (Fin n)`: precomposition with an invertible continuous
affine transformation `x ↦ A x + b` preserves and reflects `IsStronglySelfConcordant`. -/
theorem stronglySelfConcordant_comp_affineEquiv_iff_fin {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) :
    IsStronglySelfConcordant (fun x ↦ f (A x + b)) M ↔ IsStronglySelfConcordant f M :=
  isStronglySelfConcordant_comp_equiv_add_iff A b

private lemma quadratic_val_eq_add_inner_mul_sq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin n))
    (hxStar : Q *ᵥ xStar.ofLp = -b.ofLp) (x : EuclideanSpace ℝ (Fin n)) :
    ((1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) + ⟪b, x⟫_ℝ + c) -
      ((1 / 2 : ℝ) * (xStar.ofLp ⬝ᵥ (Q *ᵥ xStar.ofLp)) + ⟪b, xStar⟫_ℝ + c) =
      (1 / 2 : ℝ) * ((x - xStar).ofLp ⬝ᵥ (Q *ᵥ (x - xStar).ofLp)) := by
  have hsymm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  have hcross : x.ofLp ⬝ᵥ (Q *ᵥ xStar.ofLp) = xStar.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm.eq, dotProduct_comm]
  have hbx : ⟪b, x⟫_ℝ = -(x.ofLp ⬝ᵥ (Q *ᵥ xStar.ofLp)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      ← neg_neg b.ofLp, ← hxStar, neg_dotProduct, dotProduct_comm]
  have hbxStar : ⟪b, xStar⟫_ℝ = -(xStar.ofLp ⬝ᵥ (Q *ᵥ xStar.ofLp)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      ← neg_neg b.ofLp, ← hxStar, neg_dotProduct, dotProduct_comm]
  rw [hbx, hbxStar, WithLp.ofLp_sub, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct,
    sub_dotProduct, hcross]
  ring

/-- Every positive-definite quadratic objective `(1 / 2) xᵀ Q x + ⟪b, x⟫ + c` on
`EuclideanSpace ℝ (Fin n)` is `M`-strongly self-concordant for all `M > 0`, strictly convex on
`Set.univ`, and admits a unique global minimizer. -/
theorem stronglySelfConcordant_posDef_quadratic_fin {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) {M : ℝ} (hM : 0 < M) :
    let q : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) + ⟪b, x⟫_ℝ + c
    IsStronglySelfConcordant q M ∧ StrictConvexOn ℝ Set.univ q ∧
      ∃! xStar : EuclideanSpace ℝ (Fin n), IsMinOn q Set.univ xStar := by
  intro q
  refine ⟨isStronglySelfConcordant_quadratic hQ.posSemidef b c hM,
    strictConvexOn_quadratic_of_posDef hQ b c, ?_⟩
  set xStar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Q⁻¹ *ᵥ (-b.ofLp))
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hxStar_eq : Q *ᵥ xStar.ofLp = -b.ofLp := by
    simp [xStar, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hdet]
  have hxStar_min : IsMinOn q Set.univ xStar := fun x _ ↦ by
    have hdiff := quadratic_val_eq_add_inner_mul_sq hQ b c xStar hxStar_eq x
    have hq_nonneg : 0 ≤ (1 / 2 : ℝ) * ((x - xStar).ofLp ⬝ᵥ (Q *ᵥ (x - xStar).ofLp)) := by
      have hpos : 0 ≤ (x - xStar).ofLp ⬝ᵥ (Q *ᵥ (x - xStar).ofLp) := by
        simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg (x - xStar).ofLp
      linarith
    have hq_sub : 0 ≤ q x - q xStar := hdiff.symm ▸ hq_nonneg
    exact sub_nonneg.mp hq_sub
  refine ⟨xStar, hxStar_min, fun y hy_min ↦ ?_⟩
  exact (strictConvexOn_quadratic_of_posDef hQ b c).eq_of_isMinOn hy_min hxStar_min
    (mem_univ y) (mem_univ xStar)

/-- Bundled Rodomanov–Nesterov Hessian and segment-averaged Hessian Loewner bounds on
`EuclideanSpace ℝ ι`. -/
theorem rodomanov_stronglySelfConcordant_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hf : IsStronglySelfConcordant f M)
    (x y : EuclideanSpace ℝ ι) :
    let r : ℝ := hessianLocalNorm f x (y - x)
    let G : Matrix ι ι ℝ := averageHessianMat f x y
    ((1 / (1 + M * r)) • hessianMat f x ≤ hessianMat f y ∧
      hessianMat f y ≤ (1 + M * r) • hessianMat f x) ∧
    ((1 / (1 + M * r / 2)) • hessianMat f x ≤ G ∧
      G ≤ (1 + M * r / 2) • hessianMat f x) ∧
    ((1 / (1 + M * r / 2)) • hessianMat f y ≤ G ∧
      G ≤ (1 + M * r / 2) • hessianMat f y) :=
  ⟨⟨hf.hessianMat_lower x y, hf.hessianMat_upper x y⟩,
    ⟨hf.averageHessianMat_lower_left x y, hf.averageHessianMat_upper_left x y⟩,
    ⟨hf.averageHessianMat_lower_right x y, hf.averageHessianMat_upper_right x y⟩⟩

/-- Bundled Rodomanov–Nesterov Hessian and segment-averaged Hessian Loewner bounds on
`EuclideanSpace ℝ (Fin n)`. -/
theorem rodomanov_stronglySelfConcordant_bounds_fin {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hf : IsStronglySelfConcordant f M)
    (x y : EuclideanSpace ℝ (Fin n)) :
    let r : ℝ := hessianLocalNorm f x (y - x)
    let G : Matrix (Fin n) (Fin n) ℝ := averageHessianMat f x y
    ((1 / (1 + M * r)) • hessianMat f x ≤ hessianMat f y ∧
      hessianMat f y ≤ (1 + M * r) • hessianMat f x) ∧
    ((1 / (1 + M * r / 2)) • hessianMat f x ≤ G ∧
      G ≤ (1 + M * r / 2) • hessianMat f x) ∧
    ((1 / (1 + M * r / 2)) • hessianMat f y ≤ G ∧
      G ≤ (1 + M * r / 2) • hessianMat f y) :=
  rodomanov_stronglySelfConcordant_bounds hf x y

end StronglySelfConcordantPreliminaries

end Papers.arxiv_2507_23558
