module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinxiang Wang, "Existence, uniqueness, and
   approximability of solutions to the classical Melan equation in suspension bridges",
   arXiv:2512.24915, https://arxiv.org/abs/2512.24915. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Sobolev Spaces, Navier Operators, and Second-Order Green's Functions on `[0, L]`

This module develops the one-dimensional Sobolev spaces, Navier boundary value domains, linear
and nonlocal differential operators, supremum norm on `[0, L]`, and second-order Green's functions
underlying the classical Melan suspension bridge equation, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_24915.MemW21Icc`, `Papers.arxiv_2512_24915.MemW41Icc`: one-dimensional
  interval Sobolev regularity predicates on `[0, L]` and their canonical two-way equivalences with
  `TauCeti.Wkp` (`memW21Icc_existsUnique_wkp_two`, `wkp_two_exists_memW21Icc`,
  `memW41Icc_existsUnique_wkp_four`, `wkp_four_exists_memW41Icc`).
* `Papers.arxiv_2512_24915.IsNavierBC`, `Papers.arxiv_2512_24915.InDomainD0`,
  `Papers.arxiv_2512_24915.InDomainDK`: Navier boundary conditions and operator domains on
  `[0, L]`.
* `Papers.arxiv_2512_24915.opK0`, `Papers.arxiv_2512_24915.opKM`,
  `Papers.arxiv_2512_24915.opK`, `Papers.arxiv_2512_24915.opG`: second- and fourth-order
  differential and integro-differential operators and the factorization `K = K₀ ∘ K_M`.
* `Papers.arxiv_2512_24915.supNormIcc`: supremum norm on `[0, L]` and equivalence with uniform
  convergence on `[0, L]`.
* `Papers.arxiv_2512_24915.green0`, `Papers.arxiv_2512_24915.greenM`,
  `Papers.arxiv_2512_24915.green0Op`, `Papers.arxiv_2512_24915.greenMOp`: second-order
  Dirichlet Green's functions, sharp pointwise bounds, row integrals, and `L¹[0, L]` boundary
  value problem inversions.

## Source correspondence

* `arXiv:2512.24915v1`, Section 1, equations `(1.1)`–`(1.5)`: Navier boundary conditions
  `IsNavierBC` and differential operators.
* `arXiv:2512.24915v1`, Section 2, equations `(2.1)`–`(2.5)` and operator factorization
  `K y = K₀ (K_M y)`: `InDomainDK`, `InDomainD0`, `opK0`, `opKM`, `opK`, `green0`, `greenM`,
  `green0Op`, `greenMOp`.
* `arXiv:2512.24915v1`, Section 3, equations `(3.1)`, `(3.10)`–`(3.11)`, and
  `y(x) = -∫₀^L G₀(x, s) y''(s) ds`: `opG`, `integral_greenM_right`, `eq_green0Op_opK0`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_24915

/-! ### Section 1: Iterated derivatives on `[0, L]` and 1D Sobolev spaces -/

section DerivativesAndSobolev

/-- On `(0, L)`, `iteratedDerivWithin k w (Icc 0 L)` agrees with `iteratedDeriv k w`. -/
theorem iteratedDerivWithin_eq_iteratedDeriv_of_mem_Ioo (k : ℕ) (w : ℝ → ℝ) {L x : ℝ}
    (hx : x ∈ Ioo 0 L) :
    iteratedDerivWithin k w (Icc 0 L) x = iteratedDeriv k w x := by
  induction k generalizing w x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ]
    have hloc : iteratedDerivWithin m w (Icc 0 L) =ᶠ[𝓝 x] iteratedDeriv m w := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
      exact ih w hz
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), hloc.deriv_eq]

/-- For globally `C^k` `w` and `0 < L`, `iteratedDerivWithin k w (Icc 0 L)` agrees with
`iteratedDeriv k w` on `[0, L]`. -/
theorem iteratedDerivWithin_eq_iteratedDeriv_of_contDiff {k : ℕ} {L : ℝ} (hL : 0 < L)
    {w : ℝ → ℝ} (hw : ContDiff ℝ k w) {x : ℝ} (hx : x ∈ Icc 0 L) :
    iteratedDerivWithin k w (Icc 0 L) x = iteratedDeriv k w x :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL) hw.contDiffAt hx

/-- Addition linearity of `iteratedDerivWithin` on `[0, L]` for `C^k` functions. -/
theorem iteratedDerivWithin_add_Icc {k : ℕ} {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Icc 0 L)) (hg : ContDiffOn ℝ k g (Icc 0 L)) {x : ℝ}
    (hx : x ∈ Icc 0 L) :
    iteratedDerivWithin k (fun t ↦ f t + g t) (Icc 0 L) x =
      iteratedDerivWithin k f (Icc 0 L) x + iteratedDerivWithin k g (Icc 0 L) x :=
  iteratedDerivWithin_fun_add hx (uniqueDiffOn_Icc hL) (hf x hx) (hg x hx)

/-- Subtraction linearity of `iteratedDerivWithin` on `[0, L]` for `C^k` functions. -/
theorem iteratedDerivWithin_sub_Icc {k : ℕ} {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Icc 0 L)) (hg : ContDiffOn ℝ k g (Icc 0 L)) {x : ℝ}
    (hx : x ∈ Icc 0 L) :
    iteratedDerivWithin k (fun t ↦ f t - g t) (Icc 0 L) x =
      iteratedDerivWithin k f (Icc 0 L) x - iteratedDerivWithin k g (Icc 0 L) x :=
  iteratedDerivWithin_sub hx (uniqueDiffOn_Icc hL) (hf x hx) (hg x hx)

/-- Negation linearity of `iteratedDerivWithin` on `[0, L]`. -/
theorem iteratedDerivWithin_neg_Icc (k : ℕ) (L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDerivWithin k (fun t ↦ -f t) (Icc 0 L) x = -iteratedDerivWithin k f (Icc 0 L) x :=
  iteratedDerivWithin_fun_neg f

/-- Scalar multiplication linearity of `iteratedDerivWithin` on `[0, L]`. -/
theorem iteratedDerivWithin_const_mul_Icc (k : ℕ) (L c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDerivWithin k (fun t ↦ c * f t) (Icc 0 L) x =
      c * iteratedDerivWithin k f (Icc 0 L) x :=
  iteratedDerivWithin_const_mul_field c f

/-- Addition linearity of `iteratedDerivWithin` at interior points `(0, L)`. -/
theorem iteratedDerivWithin_add_Ioo {k : ℕ} {L : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Ioo 0 L)) (hg : ContDiffOn ℝ k g (Ioo 0 L)) {x : ℝ}
    (hx : x ∈ Ioo 0 L) :
    iteratedDerivWithin k (fun t ↦ f t + g t) (Icc 0 L) x =
      iteratedDerivWithin k f (Icc 0 L) x + iteratedDerivWithin k g (Icc 0 L) x := by
  rw [iteratedDerivWithin_eq_iteratedDeriv_of_mem_Ioo k _ hx,
    iteratedDerivWithin_eq_iteratedDeriv_of_mem_Ioo k f hx,
    iteratedDerivWithin_eq_iteratedDeriv_of_mem_Ioo k g hx]
  exact iteratedDeriv_fun_add ((hf x hx).contDiffAt (Ioo_mem_nhds hx.1 hx.2))
    ((hg x hx).contDiffAt (Ioo_mem_nhds hx.1 hx.2))

/-- Subtraction linearity of `iteratedDerivWithin` at interior points `(0, L)`. -/
theorem iteratedDerivWithin_sub_Ioo {k : ℕ} {L : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Ioo 0 L)) (hg : ContDiffOn ℝ k g (Ioo 0 L)) {x : ℝ}
    (hx : x ∈ Ioo 0 L) :
    iteratedDerivWithin k (fun t ↦ f t - g t) (Icc 0 L) x =
      iteratedDerivWithin k f (Icc 0 L) x - iteratedDerivWithin k g (Icc 0 L) x := by
  rw [iteratedDerivWithin_eq_iteratedDeriv_of_mem_Ioo k _ hx,
    iteratedDerivWithin_eq_iteratedDeriv_of_mem_Ioo k f hx,
    iteratedDerivWithin_eq_iteratedDeriv_of_mem_Ioo k g hx]
  exact iteratedDeriv_fun_sub ((hf x hx).contDiffAt (Ioo_mem_nhds hx.1 hx.2))
    ((hg x hx).contDiffAt (Ioo_mem_nhds hx.1 hx.2))

/-- Membership in the classical representative space `W^{2,1}[0, L]`. -/
def MemW21Icc (L : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 y (Icc 0 L) ∧ AbsolutelyContinuousOnInterval (derivWithin y (Icc 0 L)) 0 L

/-- Definitional unfolding of `MemW21Icc`. -/
theorem memW21Icc_def (L : ℝ) (y : ℝ → ℝ) :
    MemW21Icc L y = (ContDiffOn ℝ 1 y (Icc 0 L) ∧
      AbsolutelyContinuousOnInterval (derivWithin y (Icc 0 L)) 0 L) := by rfl

/-- Logical characterization of `MemW21Icc`. -/
@[simp, grind =]
theorem memW21Icc_iff {L : ℝ} {y : ℝ → ℝ} :
    MemW21Icc L y ↔ ContDiffOn ℝ 1 y (Icc 0 L) ∧
      AbsolutelyContinuousOnInterval (derivWithin y (Icc 0 L)) 0 L := by rfl

/-- Membership in the classical representative space `W^{4,1}[0, L]`. -/
def MemW41Icc (L : ℝ) (w : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 3 w (Icc 0 L) ∧
    AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 w (Icc 0 L)) 0 L

/-- Definitional unfolding of `MemW41Icc`. -/
theorem memW41Icc_def (L : ℝ) (w : ℝ → ℝ) :
    MemW41Icc L w = (ContDiffOn ℝ 3 w (Icc 0 L) ∧
      AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 w (Icc 0 L)) 0 L) := by rfl

/-- Logical characterization of `MemW41Icc`. -/
@[simp, grind =]
theorem memW41Icc_iff {L : ℝ} {w : ℝ → ℝ} :
    MemW41Icc L w ↔ ContDiffOn ℝ 3 w (Icc 0 L) ∧
      AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 w (Icc 0 L)) 0 L := by rfl

/-- The zero function belongs to `MemW21Icc L`. -/
theorem MemW21Icc.zero (L : ℝ) : MemW21Icc L 0 := by
  refine ⟨contDiffOn_const, ?_⟩
  have h0 : derivWithin (0 : ℝ → ℝ) (Icc 0 L) = 0 := funext fun _ ↦ by simp [Pi.zero_def]
  rw [h0]
  exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval

/-- Closure of `MemW21Icc L` under `EqOn` on `[0, L]` (`0 ≤ L`). -/
theorem MemW21Icc.congr {L : ℝ} (hL : 0 ≤ L) {f g : ℝ → ℝ} (hf : MemW21Icc L f)
    (hfg : EqOn f g (Icc 0 L)) : MemW21Icc L g := by
  refine ⟨hf.1.congr hfg.symm, hf.2.congr ?_⟩
  rw [uIcc_of_le hL]
  exact fun _ hx ↦ hfg.eventuallyEq_nhdsWithin.derivWithin_eq (hfg hx)

/-- Closure of `MemW21Icc L` under negation. -/
theorem MemW21Icc.neg {L : ℝ} {y : ℝ → ℝ} (hy : MemW21Icc L y) :
    MemW21Icc L (fun x ↦ -y x) := by
  refine ⟨hy.1.neg, ?_⟩
  rw [show derivWithin (fun x ↦ -y x) (Icc 0 L) = -derivWithin y (Icc 0 L) from
    funext fun _ ↦ derivWithin.neg]
  exact hy.2.neg

/-- Closure of `MemW21Icc L` under scalar multiplication. -/
theorem MemW21Icc.const_mul {L : ℝ} (c : ℝ) {y : ℝ → ℝ} (hy : MemW21Icc L y) :
    MemW21Icc L (fun x ↦ c * y x) := by
  refine ⟨contDiffOn_const.mul hy.1, ?_⟩
  have hmul : derivWithin (fun x ↦ c * y x) (Icc 0 L) = fun x ↦ c * derivWithin y (Icc 0 L) x := by
    ext x; rw [← iteratedDerivWithin_one, ← iteratedDerivWithin_one]
    exact iteratedDerivWithin_const_mul_field c y
  rw [hmul]
  exact hy.2.const_mul c

/-- Closure of `MemW21Icc L` under addition (`0 < L`). -/
theorem MemW21Icc.add {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ} (hf : MemW21Icc L f)
    (hg : MemW21Icc L g) : MemW21Icc L (fun x ↦ f x + g x) := by
  refine ⟨hf.1.add hg.1, (hf.2.add hg.2).congr ?_⟩
  rw [uIcc_of_le hL.le]
  intro x hx
  simp only [Pi.add_apply, ← iteratedDerivWithin_one]
  exact (iteratedDerivWithin_add_Icc hL hf.1 hg.1 hx).symm

/-- Closure of `MemW21Icc L` under subtraction (`0 < L`). -/
theorem MemW21Icc.sub {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ} (hf : MemW21Icc L f)
    (hg : MemW21Icc L g) : MemW21Icc L (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hL hg.neg

/-- Every `C²` function on `[0, L]` (`0 ≤ L`) belongs to `MemW21Icc L`. -/
theorem MemW21Icc.of_contDiffOn {L : ℝ} (hL : 0 ≤ L) {y : ℝ → ℝ} (hy : ContDiffOn ℝ 2 y (Icc 0 L)) :
    MemW21Icc L y := by
  refine ⟨hy.of_le (by norm_num), ?_⟩
  rcases hL.eq_or_lt with rfl | hLpos
  · exact AbsolutelyContinuousOnInterval.refl _ 0
  · refine ContDiffOn.absolutelyContinuousOnInterval ?_
    rw [uIcc_of_le hLpos.le, ← iteratedDerivWithin_one]
    exact ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 1)
      (uniqueDiffOn_Icc hLpos)).mp hy).2

/-- The zero function belongs to `MemW41Icc L`. -/
theorem MemW41Icc.zero (L : ℝ) : MemW41Icc L 0 := by
  refine ⟨contDiffOn_const, ?_⟩
  rw [show iteratedDerivWithin 3 (0 : ℝ → ℝ) (Icc 0 L) = 0 from funext fun _ ↦ by simp]
  exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval

/-- Closure of `MemW41Icc L` under `EqOn` on `[0, L]` (`0 ≤ L`). -/
theorem MemW41Icc.congr {L : ℝ} (hL : 0 ≤ L) {f g : ℝ → ℝ} (hf : MemW41Icc L f)
    (hfg : EqOn f g (Icc 0 L)) : MemW41Icc L g := by
  refine ⟨hf.1.congr hfg.symm, hf.2.congr ?_⟩
  rw [uIcc_of_le hL]
  exact iteratedDerivWithin_congr hfg

/-- Closure of `MemW41Icc L` under negation. -/
theorem MemW41Icc.neg {L : ℝ} {w : ℝ → ℝ} (hw : MemW41Icc L w) :
    MemW41Icc L (fun x ↦ -w x) := by
  refine ⟨hw.1.neg, ?_⟩
  rw [show iteratedDerivWithin 3 (fun x ↦ -w x) (Icc 0 L) = -iteratedDerivWithin 3 w (Icc 0 L) from
    funext fun _ ↦ iteratedDerivWithin_fun_neg w]
  exact hw.2.neg

/-- Closure of `MemW41Icc L` under scalar multiplication. -/
theorem MemW41Icc.const_mul {L : ℝ} (c : ℝ) {w : ℝ → ℝ} (hw : MemW41Icc L w) :
    MemW41Icc L (fun x ↦ c * w x) := by
  refine ⟨contDiffOn_const.mul hw.1, ?_⟩
  rw [show iteratedDerivWithin 3 (fun x ↦ c * w x) (Icc 0 L) =
      fun x ↦ c * iteratedDerivWithin 3 w (Icc 0 L) x from
    funext fun _ ↦ iteratedDerivWithin_const_mul_field c w]
  exact hw.2.const_mul c

/-- Closure of `MemW41Icc L` under addition (`0 < L`). -/
theorem MemW41Icc.add {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ} (hf : MemW41Icc L f)
    (hg : MemW41Icc L g) : MemW41Icc L (fun x ↦ f x + g x) := by
  refine ⟨hf.1.add hg.1, (hf.2.add hg.2).congr ?_⟩
  rw [uIcc_of_le hL.le]
  exact fun _ hx ↦ (iteratedDerivWithin_add_Icc hL hf.1 hg.1 hx).symm

/-- Closure of `MemW41Icc L` under subtraction (`0 < L`). -/
theorem MemW41Icc.sub {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ} (hf : MemW41Icc L f)
    (hg : MemW41Icc L g) : MemW41Icc L (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hL hg.neg

/-- Every `C⁴` function on `[0, L]` (`0 ≤ L`) belongs to `MemW41Icc L`. -/
theorem MemW41Icc.of_contDiffOn {L : ℝ} (hL : 0 ≤ L) {w : ℝ → ℝ} (hw : ContDiffOn ℝ 4 w (Icc 0 L)) :
    MemW41Icc L w := by
  refine ⟨hw.of_le (by norm_num), ?_⟩
  rcases hL.eq_or_lt with rfl | hLpos
  · exact AbsolutelyContinuousOnInterval.refl _ 0
  · refine ContDiffOn.absolutelyContinuousOnInterval ?_
    rw [uIcc_of_le hLpos.le]
    exact ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 3)
      (uniqueDiffOn_Icc hLpos)).mp hw).2

/-- Every `MemW41Icc L` function is `C²` on `[0, L]`. -/
theorem MemW41Icc.contDiffOn_two {L : ℝ} {w : ℝ → ℝ} (hw : MemW41Icc L w) :
    ContDiffOn ℝ 2 w (Icc 0 L) :=
  hw.1.of_le (by norm_num)

/-- Every `MemW41Icc L` function (`0 ≤ L`) belongs to `MemW21Icc L`. -/
theorem MemW41Icc.memW21Icc {L : ℝ} (hL : 0 ≤ L) {w : ℝ → ℝ} (hw : MemW41Icc L w) :
    MemW21Icc L w :=
  MemW21Icc.of_contDiffOn hL hw.contDiffOn_two

/-- If `w ∈ MemW41Icc L` (`0 < L`), `iteratedDerivWithin 2 w (Icc 0 L) ∈ MemW21Icc L`. -/
theorem MemW41Icc.memW21Icc_deriv2 {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ} (hw : MemW41Icc L w) :
    MemW21Icc L (iteratedDerivWithin 2 w (Icc 0 L)) := by
  refine ⟨((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 2)
    (uniqueDiffOn_Icc hL)).mp hw.1).2, ?_⟩
  rw [← iteratedDerivWithin_succ (n := 2)]
  exact hw.2

/-- For `y ∈ MemW21Icc L` (`0 ≤ L`), `iteratedDerivWithin 2 y (Icc 0 L)` is integrable on
`[0, L]`. -/
theorem MemW21Icc.integrableOn_deriv2 {L : ℝ} (hL : 0 ≤ L) {y : ℝ → ℝ} (hy : MemW21Icc L y) :
    IntegrableOn (iteratedDerivWithin 2 y (Icc 0 L)) (Icc 0 L) := by
  rcases hL.eq_or_lt with rfl | hLpos
  · simp [Icc_self]
  · have hderiv_int : IntegrableOn (deriv (derivWithin y (Icc 0 L))) (Icc 0 L) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hLpos.le).mp hy.2.intervalIntegrable_deriv
    rw [integrableOn_Icc_iff_integrableOn_Ioo] at hderiv_int ⊢
    refine hderiv_int.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    rw [iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one,
      derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]

/-- For `w ∈ MemW41Icc L` (`0 ≤ L`), `iteratedDerivWithin 4 w (Icc 0 L)` is integrable on
`[0, L]`. -/
theorem MemW41Icc.integrableOn_deriv4 {L : ℝ} (hL : 0 ≤ L) {w : ℝ → ℝ} (hw : MemW41Icc L w) :
    IntegrableOn (iteratedDerivWithin 4 w (Icc 0 L)) (Icc 0 L) := by
  rcases hL.eq_or_lt with rfl | hLpos
  · simp [Icc_self]
  · have hderiv_int : IntegrableOn (deriv (iteratedDerivWithin 3 w (Icc 0 L))) (Icc 0 L) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hLpos.le).mp hw.2.intervalIntegrable_deriv
    rw [integrableOn_Icc_iff_integrableOn_Ioo] at hderiv_int ⊢
    refine hderiv_int.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    rw [iteratedDerivWithin_succ (n := 3), derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]

/-- Fundamental theorem of calculus for the second derivative of `y ∈ MemW21Icc L` (`0 ≤ L`). -/
theorem MemW21Icc.integral_deriv2_eq_sub {L : ℝ} (hL : 0 ≤ L) {y : ℝ → ℝ} (hy : MemW21Icc L y)
    {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    ∫ x in a..b, iteratedDerivWithin 2 y (Icc 0 L) x =
      derivWithin y (Icc 0 L) b - derivWithin y (Icc 0 L) a := by
  have hsub : uIcc a b ⊆ uIcc 0 L := by rw [uIcc_of_le hL]; exact uIcc_subset_Icc ha hb
  rw [← (hy.2.mono hsub).integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [volume.ae_ne 0, volume.ae_ne L] with x hx0 hxL hmem
  have hxIcc : x ∈ Icc 0 L := (uIcc_of_le hL ▸ hsub) (uIoc_subset_uIcc hmem)
  have hxIoo : x ∈ Ioo 0 L := ⟨lt_of_le_of_ne hxIcc.1 hx0.symm, lt_of_le_of_ne hxIcc.2 hxL⟩
  rw [iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one,
    derivWithin_of_mem_nhds (Icc_mem_nhds hxIoo.1 hxIoo.2)]

/-- Fundamental theorem of calculus for the fourth derivative of `w ∈ MemW41Icc L` (`0 ≤ L`). -/
theorem MemW41Icc.integral_deriv4_eq_sub {L : ℝ} (hL : 0 ≤ L) {w : ℝ → ℝ} (hw : MemW41Icc L w)
    {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    ∫ x in a..b, iteratedDerivWithin 4 w (Icc 0 L) x =
      iteratedDerivWithin 3 w (Icc 0 L) b - iteratedDerivWithin 3 w (Icc 0 L) a := by
  have hsub : uIcc a b ⊆ uIcc 0 L := by rw [uIcc_of_le hL]; exact uIcc_subset_Icc ha hb
  rw [← (hw.2.mono hsub).integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [volume.ae_ne 0, volume.ae_ne L] with z hz0 hzL hzmem
  have hzIcc : z ∈ Icc 0 L := (uIcc_of_le hL ▸ hsub) (uIoc_subset_uIcc hzmem)
  have hzIoo : z ∈ Ioo 0 L := ⟨lt_of_le_of_ne hzIcc.1 hz0.symm, lt_of_le_of_ne hzIcc.2 hzL⟩
  rw [iteratedDerivWithin_succ (n := 3), derivWithin_of_mem_nhds (Icc_mem_nhds hzIoo.1 hzIoo.2)]

private lemma contDiffOn_one_and_derivWithin_eq_of_hasDerivAt_Ioo {L : ℝ} (hL : 0 < L)
    {f f' : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L)) (hf' : ContinuousOn f' (Icc 0 L))
    (hderiv : ∀ x ∈ Ioo 0 L, HasDerivAt f (f' x) x) :
    ContDiffOn ℝ 1 f (Icc 0 L) ∧ EqOn (derivWithin f (Icc 0 L)) f' (Icc 0 L) := by
  let g : ℝ → ℝ := fun x ↦ f' (projIcc 0 L hL.le x)
  have hg_cont : Continuous g :=
    hf'.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun x ↦ (projIcc 0 L hL.le x).2
  let F : ℝ → ℝ := fun x ↦ f 0 + ∫ s in (0 : ℝ)..x, g s
  have hF_deriv : ∀ x, HasDerivAt F (g x) x := fun x ↦ by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 x)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hg_cont.continuousAt
    simpa [F] using h1.const_add (f 0)
  have hF_c1 : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hF_deriv x).differentiableAt, (funext fun x ↦ (hF_deriv x).deriv) ▸ hg_cont⟩
  have hEq : EqOn F f (Icc 0 L) := fun x hx ↦ by
    have hsub : Icc 0 x ⊆ Icc 0 L := Icc_subset_Icc_right hx.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (hf.mono hsub)
      (fun t ht ↦ hderiv t ⟨ht.1, ht.2.trans_le hx.2⟩)
      ((hf'.mono hsub).intervalIntegrable_of_Icc hx.1)
    have hcongr : ∫ s in (0 : ℝ)..x, g s = ∫ s in (0 : ℝ)..x, f' s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hx.1] at hs
        simp only [g, projIcc_of_mem hL.le (hsub hs)]
    dsimp only [F]; linarith [hftc, hcongr]
  refine ⟨hF_c1.contDiffOn.congr hEq.symm, fun x hx ↦ ?_⟩
  rw [hEq.symm.eventuallyEq_nhdsWithin.derivWithin_eq (hEq hx).symm,
    ((hF_deriv x).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hL x hx)]
  simp only [g, projIcc_of_mem hL.le hx]

private lemma hasWeakLineDerivOn_of_contDiffOn_one_Icc {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 L)) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 L, isOpen_Ioo⟩ f (derivWithin f (Icc 0 L)) 1 := by
  have hcont_d : ContinuousOn (derivWithin f (Icc 0 L)) (Icc 0 L) := by
    rw [← iteratedDerivWithin_one]
    exact hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)
  refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    ((hf.continuousOn.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
    ((hcont_d.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo) fun x hx ↦ ?_
  have hdiff : DifferentiableAt ℝ f x :=
    ((hf x (Ioo_subset_Icc_self hx)).contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt
      one_ne_zero
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    hdiff.hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)

private lemma hasWeakLineDerivOn_and_memLp_of_ac {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : AbsolutelyContinuousOnInterval g 0 L) :
    MemLp g 1 (volume.restrict (Ioo 0 L)) ∧
      MemLp (derivWithin g (Icc 0 L)) 1 (volume.restrict (Ioo 0 L)) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 L, isOpen_Ioo⟩ g (derivWithin g (Icc 0 L)) 1 := by
  have hg_mem : MemLp g 1 (volume.restrict (Ioo 0 L)) :=
    hg.continuousOn.memLp_restrict_of_subset_isCompact isCompact_uIcc measurableSet_Ioo
      (Ioo_subset_Icc_self.trans Icc_subset_uIcc) 1
  have hderiv_eq : EqOn (deriv g) (derivWithin g (Icc 0 L)) (Ioo 0 L) := fun x hx ↦
    (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm
  have hd_int : IntegrableOn (deriv g) (Ioo 0 L) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mp hg.intervalIntegrable_deriv
  exact ⟨hg_mem, memLp_one_iff_integrable.mpr (hd_int.congr_fun hderiv_eq measurableSet_Ioo),
    hg.hasWeakLineDerivOn.congr_ae_deriv
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hderiv_eq))⟩

/-- **Canonical forward equivalence `MemW21Icc L → W^{2,1}(0, L)`.** -/
theorem memW21Icc_existsUnique_wkp_two {L : ℝ} (hL : 0 < L) {y : ℝ → ℝ} (hy : MemW21Icc L y) :
    ∃! u : TauCeti.Wkp volume ⟨Ioo 0 L, isOpen_Ioo⟩ 1 2,
      TauCeti.Wkp.value 2 u =ᵐ[volume.restrict (Ioo 0 L)] y := by
  have hy_mem : MemLp y 1 (volume.restrict (Ioo 0 L)) :=
    hy.1.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 1
  obtain ⟨hy'_mem, hy''_mem, hd₂⟩ := hasWeakLineDerivOn_and_memLp_of_ac hL hy.2
  obtain ⟨u, hu, -, -⟩ := TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn hy_mem hy'_mem hy''_mem
    (hasWeakLineDerivOn_of_contDiffOn_one_Icc hL hy.1) hd₂
  exact ⟨u, hu, fun _ hv ↦ TauCeti.Wkp.ext 2 (Lp.ext (hv.trans hu.symm))⟩

/-- **Canonical reverse equivalence `W^{2,1}(0, L) → MemW21Icc L`.** -/
theorem wkp_two_exists_memW21Icc {L : ℝ} (hL : 0 < L)
    (u : TauCeti.Wkp volume ⟨Ioo 0 L, isOpen_Ioo⟩ 1 2) :
    ∃ y : ℝ → ℝ, MemW21Icc L y ∧ TauCeti.Wkp.value 2 u =ᵐ[volume.restrict (Ioo 0 L)] y := by
  let y : ℝ → ℝ := fun t ↦
    TauCeti.W1p.intervalRepresentativeL hL (TauCeti.Wkp.lowerOrder 1 u) (projIcc 0 L hL.le t)
  let g : ℝ → ℝ := fun t ↦
    TauCeti.Wkp.derivIntervalRepresentativeL hL u (projIcc 0 L hL.le t)
  have hy_cont : ContinuousOn y (Icc 0 L) :=
    ((TauCeti.W1p.intervalRepresentativeL hL
      (TauCeti.Wkp.lowerOrder 1 u)).continuous.comp continuous_projIcc).continuousOn
  have hg_cont : ContinuousOn g (Icc 0 L) :=
    ((TauCeti.Wkp.derivIntervalRepresentativeL hL u).continuous.comp
      continuous_projIcc).continuousOn
  obtain ⟨hy_c1, hdEq⟩ := contDiffOn_one_and_derivWithin_eq_of_hasDerivAt_Ioo hL hy_cont hg_cont
    fun x hx ↦ by
      simpa only [g, projIcc_of_mem hL.le (Ioo_subset_Icc_self hx)] using
        TauCeti.Wkp.hasDerivAt_intervalRepresentativeL hL u hx
  have hg_ac : AbsolutelyContinuousOnInterval g 0 L := by
    have hg_eq : g = fun t ↦ TauCeti.W1p.intervalRepresentativeL hL (TauCeti.Wkp.derivW1pL 0 L 1 u)
        (projIcc 0 L hL.le t) := funext fun t ↦ by
      dsimp only [g]; rw [TauCeti.Wkp.derivIntervalRepresentativeL_def hL u]
    rw [hg_eq]
    exact TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hL
      (TauCeti.Wkp.derivW1pL 0 L 1 u)
  have hy_ac : AbsolutelyContinuousOnInterval (derivWithin y (Icc 0 L)) 0 L := by
    refine hg_ac.congr ?_; rw [uIcc_of_le hL.le]; exact hdEq.symm
  have hae : TauCeti.Wkp.value 2 u =ᵐ[volume.restrict (Ioo 0 L)] y := by
    rw [← TauCeti.Wkp.value_lowerOrder_one u]
    exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL (TauCeti.Wkp.lowerOrder 1 u)
  exact ⟨y, ⟨hy_c1, hy_ac⟩, hae⟩

/-- **Canonical forward equivalence `MemW41Icc L → W^{4,1}(0, L)`.** -/
theorem memW41Icc_existsUnique_wkp_four {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ} (hw : MemW41Icc L w) :
    ∃! u : TauCeti.Wkp volume ⟨Ioo 0 L, isOpen_Ioo⟩ 1 4,
      TauCeti.Wkp.value 4 u =ᵐ[volume.restrict (Ioo 0 L)] w := by
  obtain ⟨d2, hd2_ae, -⟩ := memW21Icc_existsUnique_wkp_two hL (hw.memW21Icc_deriv2 hL)
  have hw1_c2 : ContDiffOn ℝ 2 (derivWithin w (Icc 0 L)) (Icc 0 L) := by
    have h1 := (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 2)
      (uniqueDiffOn_Icc hL)).mp hw.1
    have h2 := (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 1)
      (uniqueDiffOn_Icc hL)).mp h1.1
    refine (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 1)
      (uniqueDiffOn_Icc hL)).mpr ⟨?_, ?_⟩
    · rw [← iteratedDerivWithin_one]; exact h2.2
    · rw [← iteratedDerivWithin_succ' (n := 1)]; exact h1.2
  have hw1_mem : MemLp (derivWithin w (Icc 0 L)) 1 (volume.restrict (Ioo 0 L)) :=
    hw1_c2.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 1
  have hd_w1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 L, isOpen_Ioo⟩ (derivWithin w (Icc 0 L))
      (iteratedDerivWithin 2 w (Icc 0 L)) 1 := by
    have h := hasWeakLineDerivOn_of_contDiffOn_one_Icc hL (hw1_c2.of_le (by norm_num))
    rwa [← iteratedDerivWithin_one, ← iteratedDerivWithin_succ, iteratedDerivWithin_one] at h
  obtain ⟨d1, hd1_ae⟩ := TauCeti.Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn
    (mu := volume) (Omega := ⟨Ioo 0 L, isOpen_Ioo⟩) 2 hw1_mem (fun c ↦ c • d2) fun c ↦ by
      rw [TauCeti.Wkp.value_smul]
      have hc := hd_w1.smul_direction c
      rw [smul_eq_mul, mul_one] at hc
      exact (hc.congr_ae_deriv (hd2_ae.const_smul c).symm).congr_ae_deriv
        (Lp.coeFn_smul c (TauCeti.Wkp.value 2 d2)).symm
  have hw_mem : MemLp w 1 (volume.restrict (Ioo 0 L)) :=
    hw.1.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 1
  have hd_w0 := hasWeakLineDerivOn_of_contDiffOn_one_Icc hL (hw.1.of_le (by norm_num))
  obtain ⟨u, hu_ae⟩ := TauCeti.Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn
    (mu := volume) (Omega := ⟨Ioo 0 L, isOpen_Ioo⟩) 3 hw_mem (fun c ↦ c • d1) fun c ↦ by
      rw [TauCeti.Wkp.value_smul]
      have hc := hd_w0.smul_direction c
      rw [smul_eq_mul, mul_one] at hc
      exact (hc.congr_ae_deriv (hd1_ae.const_smul c).symm).congr_ae_deriv
        (Lp.coeFn_smul c (TauCeti.Wkp.value 3 d1)).symm
  exact ⟨u, hu_ae, fun _ hv ↦ TauCeti.Wkp.ext 4 (Lp.ext (hv.trans hu_ae.symm))⟩

/-- **Canonical reverse equivalence `W^{4,1}(0, L) → MemW41Icc L`.** -/
theorem wkp_four_exists_memW41Icc {L : ℝ} (hL : 0 < L)
    (u : TauCeti.Wkp volume ⟨Ioo 0 L, isOpen_Ioo⟩ 1 4) :
    ∃ w : ℝ → ℝ, MemW41Icc L w ∧ TauCeti.Wkp.value 4 u =ᵐ[volume.restrict (Ioo 0 L)] w := by
  obtain ⟨d1, hd1⟩ := TauCeti.Wkp.exists_hasWeakLineDerivOn_value 3 u 1
  obtain ⟨d2, hd2⟩ := TauCeti.Wkp.exists_hasWeakLineDerivOn_value 2 d1 1
  obtain ⟨g2, hg2_w21, hg2_ae⟩ := wkp_two_exists_memW21Icc hL d2
  have hg2_cont : ContinuousOn g2 (Icc 0 L) := hg2_w21.1.continuousOn
  obtain ⟨c1, hc1⟩ := (hd2.congr_ae_deriv hg2_ae).exists_ae_eq_add_intervalIntegral_left
    (hg2_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  let g1 : ℝ → ℝ := fun x ↦ c1 + ∫ s in (0 : ℝ)..x, g2 (projIcc 0 L hL.le s)
  have hg1_ae : TauCeti.Wkp.value 3 d1 =ᵐ[volume.restrict (Ioo 0 L)] g1 := by
    filter_upwards [hc1, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hxI.1.le] at hs
    simp only [projIcc_of_mem hL.le ⟨hs.1, hs.2.trans hxI.2.le⟩]
  have hg2p_cont : Continuous (fun s ↦ g2 (projIcc 0 L hL.le s)) :=
    hg2_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (projIcc 0 L hL.le s).2
  have hg1_deriv : ∀ x, HasDerivAt g1 (g2 (projIcc 0 L hL.le x)) x := fun x ↦ by
    simpa [g1] using (intervalIntegral.integral_hasDerivAt_right (hg2p_cont.intervalIntegrable 0 x)
      (hg2p_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hg2p_cont.continuousAt).const_add c1
  have hg1_c1_glob : ContDiff ℝ 1 g1 := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hg1_deriv x).differentiableAt, (funext fun x ↦ (hg1_deriv x).deriv) ▸ hg2p_cont⟩
  have hg1_dw : EqOn (derivWithin g1 (Icc 0 L)) g2 (Icc 0 L) := fun x hx ↦ by
    rw [iteratedDerivWithin_one.symm,
      iteratedDerivWithin_eq_iteratedDeriv_of_contDiff hL hg1_c1_glob hx, iteratedDeriv_one,
      (hg1_deriv x).deriv, projIcc_of_mem hL.le hx]
  obtain ⟨c0, hc0⟩ := (hd1.congr_ae_deriv hg1_ae).exists_ae_eq_add_intervalIntegral_left
    (hg1_c1_glob.contDiffOn.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  let w : ℝ → ℝ := fun x ↦ c0 + ∫ s in (0 : ℝ)..x, g1 s
  have hw_deriv : ∀ x, HasDerivAt w (g1 x) x := fun x ↦ by
    simpa [w] using (intervalIntegral.integral_hasDerivAt_right
      (hg1_c1_glob.continuous.intervalIntegrable 0 x)
      (hg1_c1_glob.continuous.stronglyMeasurableAtFilter volume (𝓝 x))
      hg1_c1_glob.continuous.continuousAt).const_add c0
  have hw_c1_glob : ContDiff ℝ 1 w := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hw_deriv x).differentiableAt,
      (funext fun x ↦ (hw_deriv x).deriv) ▸ hg1_c1_glob.continuous⟩
  have hw_dw1 : EqOn (derivWithin w (Icc 0 L)) g1 (Icc 0 L) := fun x hx ↦ by
    rw [iteratedDerivWithin_one.symm,
      iteratedDerivWithin_eq_iteratedDeriv_of_contDiff hL hw_c1_glob hx, iteratedDeriv_one,
      (hw_deriv x).deriv]
  have hw_dw2 : EqOn (iteratedDerivWithin 2 w (Icc 0 L)) g2 (Icc 0 L) := fun x hx ↦ by
    rw [iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one,
      hw_dw1.eventuallyEq_nhdsWithin.derivWithin_eq (hw_dw1 hx), hg1_dw hx]
  have hw_dw3 : EqOn (iteratedDerivWithin 3 w (Icc 0 L)) (derivWithin g2 (Icc 0 L)) (Icc 0 L) :=
    fun x hx ↦ by
      rw [iteratedDerivWithin_succ (n := 2)]
      exact hw_dw2.eventuallyEq_nhdsWithin.derivWithin_eq (hw_dw2 hx)
  have hw_c2 : ContDiffOn ℝ 2 w (Icc 0 L) := by
    refine (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 1)
      (uniqueDiffOn_Icc hL)).mpr ⟨hw_c1_glob.contDiffOn, ?_⟩
    rw [iteratedDerivWithin_one]
    exact hg1_c1_glob.contDiffOn.congr hw_dw1
  have hw_c3 : ContDiffOn ℝ 3 w (Icc 0 L) :=
    (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 2)
      (uniqueDiffOn_Icc hL)).mpr ⟨hw_c2, hg2_w21.1.congr hw_dw2⟩
  have hw_ac3 : AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 w (Icc 0 L)) 0 L := by
    refine hg2_w21.2.congr ?_; rw [uIcc_of_le hL.le]; exact hw_dw3.symm
  exact ⟨w, ⟨hw_c3, hw_ac3⟩, hc0⟩

end DerivativesAndSobolev

/-! ### Section 2: Navier boundary conditions, operator domains, and differential operators -/

section NavierOperators

/-- Navier boundary conditions on `[0, L]`: `w(0) = w(L) = w''(0) = w''(L) = 0`. -/
def IsNavierBC (L : ℝ) (w : ℝ → ℝ) : Prop :=
  w 0 = 0 ∧ w L = 0 ∧
    iteratedDerivWithin 2 w (Icc 0 L) 0 = 0 ∧ iteratedDerivWithin 2 w (Icc 0 L) L = 0

/-- Definitional unfolding of `IsNavierBC`. -/
theorem isNavierBC_def (L : ℝ) (w : ℝ → ℝ) :
    IsNavierBC L w = (w 0 = 0 ∧ w L = 0 ∧
      iteratedDerivWithin 2 w (Icc 0 L) 0 = 0 ∧ iteratedDerivWithin 2 w (Icc 0 L) L = 0) := by rfl

/-- Logical characterization of `IsNavierBC`. -/
@[simp, grind =]
theorem isNavierBC_iff {L : ℝ} {w : ℝ → ℝ} :
    IsNavierBC L w ↔ w 0 = 0 ∧ w L = 0 ∧
      iteratedDerivWithin 2 w (Icc 0 L) 0 = 0 ∧ iteratedDerivWithin 2 w (Icc 0 L) L = 0 := by rfl

/-- Domain `D(K₀) = D(K_M) = {y ∈ W^{2,1}[0, L] : y(0) = y(L) = 0}`. -/
def InDomainD0 (L : ℝ) (y : ℝ → ℝ) : Prop :=
  MemW21Icc L y ∧ y 0 = 0 ∧ y L = 0

/-- Definitional unfolding of `InDomainD0`. -/
theorem inDomainD0_def (L : ℝ) (y : ℝ → ℝ) :
    InDomainD0 L y = (MemW21Icc L y ∧ y 0 = 0 ∧ y L = 0) := by rfl

/-- Logical characterization of `InDomainD0`. -/
@[simp, grind =]
theorem inDomainD0_iff {L : ℝ} {y : ℝ → ℝ} :
    InDomainD0 L y ↔ MemW21Icc L y ∧ y 0 = 0 ∧ y L = 0 := by rfl

/-- Domain `D(K) = D(G) = {w ∈ W^{4,1}[0, L] : w(0) = w(L) = w''(0) = w''(L) = 0}`. -/
def InDomainDK (L : ℝ) (w : ℝ → ℝ) : Prop :=
  MemW41Icc L w ∧ IsNavierBC L w

/-- Definitional unfolding of `InDomainDK`. -/
theorem inDomainDK_def (L : ℝ) (w : ℝ → ℝ) :
    InDomainDK L w = (MemW41Icc L w ∧ IsNavierBC L w) := by rfl

/-- Logical characterization of `InDomainDK`. -/
@[simp, grind =]
theorem inDomainDK_iff {L : ℝ} {w : ℝ → ℝ} :
    InDomainDK L w ↔ MemW41Icc L w ∧ IsNavierBC L w := by rfl

/-- The zero function satisfies `IsNavierBC L`. -/
theorem IsNavierBC.zero (L : ℝ) : IsNavierBC L 0 := by simp

/-- Closure of `IsNavierBC L` under `EqOn` on `[0, L]` (`0 ≤ L`). -/
theorem IsNavierBC.congr {L : ℝ} (hL : 0 ≤ L) {f g : ℝ → ℝ} (hf : IsNavierBC L f)
    (hfg : EqOn f g (Icc 0 L)) : IsNavierBC L g := by
  have hd := iteratedDerivWithin_congr (n := 2) hfg
  exact ⟨(hfg (left_mem_Icc.mpr hL)).symm.trans hf.1,
    (hfg (right_mem_Icc.mpr hL)).symm.trans hf.2.1,
    (hd (left_mem_Icc.mpr hL)).symm.trans hf.2.2.1,
    (hd (right_mem_Icc.mpr hL)).symm.trans hf.2.2.2⟩

/-- Closure of `IsNavierBC L` under negation. -/
theorem IsNavierBC.neg {L : ℝ} {w : ℝ → ℝ} (hw : IsNavierBC L w) :
    IsNavierBC L (fun x ↦ -w x) :=
  ⟨by simp [hw.1], by simp [hw.2.1],
    by rw [iteratedDerivWithin_neg_Icc, hw.2.2.1, neg_zero],
    by rw [iteratedDerivWithin_neg_Icc, hw.2.2.2, neg_zero]⟩

/-- Closure of `IsNavierBC L` under scalar multiplication. -/
theorem IsNavierBC.const_mul {L : ℝ} (c : ℝ) {w : ℝ → ℝ} (hw : IsNavierBC L w) :
    IsNavierBC L (fun x ↦ c * w x) :=
  ⟨by simp [hw.1], by simp [hw.2.1],
    by rw [iteratedDerivWithin_const_mul_Icc, hw.2.2.1, mul_zero],
    by rw [iteratedDerivWithin_const_mul_Icc, hw.2.2.2, mul_zero]⟩

/-- Closure of `IsNavierBC L` under addition for `C²` functions (`0 < L`). -/
theorem IsNavierBC.add {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf2 : ContDiffOn ℝ 2 f (Icc 0 L)) (hg2 : ContDiffOn ℝ 2 g (Icc 0 L))
    (hf : IsNavierBC L f) (hg : IsNavierBC L g) :
    IsNavierBC L (fun x ↦ f x + g x) :=
  ⟨by simp [hf.1, hg.1], by simp [hf.2.1, hg.2.1],
    by rw [iteratedDerivWithin_add_Icc hL hf2 hg2 (left_mem_Icc.mpr hL.le), hf.2.2.1, hg.2.2.1,
         add_zero],
    by rw [iteratedDerivWithin_add_Icc hL hf2 hg2 (right_mem_Icc.mpr hL.le), hf.2.2.2, hg.2.2.2,
         add_zero]⟩

/-- Closure of `IsNavierBC L` under subtraction for `C²` functions (`0 < L`). -/
theorem IsNavierBC.sub {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf2 : ContDiffOn ℝ 2 f (Icc 0 L)) (hg2 : ContDiffOn ℝ 2 g (Icc 0 L))
    (hf : IsNavierBC L f) (hg : IsNavierBC L g) :
    IsNavierBC L (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hL hf2 hg2.neg hg.neg

/-- The zero function belongs to `InDomainD0 L`. -/
theorem InDomainD0.zero (L : ℝ) : InDomainD0 L 0 := ⟨MemW21Icc.zero L, rfl, rfl⟩

/-- Closure of `InDomainD0 L` under `EqOn` on `[0, L]` (`0 ≤ L`). -/
theorem InDomainD0.congr {L : ℝ} (hL : 0 ≤ L) {f g : ℝ → ℝ} (hf : InDomainD0 L f)
    (hfg : EqOn f g (Icc 0 L)) : InDomainD0 L g :=
  ⟨hf.1.congr hL hfg, (hfg (left_mem_Icc.mpr hL)).symm.trans hf.2.1,
    (hfg (right_mem_Icc.mpr hL)).symm.trans hf.2.2⟩

/-- Closure of `InDomainD0 L` under negation. -/
theorem InDomainD0.neg {L : ℝ} {y : ℝ → ℝ} (hy : InDomainD0 L y) :
    InDomainD0 L (fun x ↦ -y x) := ⟨hy.1.neg, by simp [hy.2.1], by simp [hy.2.2]⟩

/-- Closure of `InDomainD0 L` under scalar multiplication. -/
theorem InDomainD0.const_mul {L : ℝ} (c : ℝ) {y : ℝ → ℝ} (hy : InDomainD0 L y) :
    InDomainD0 L (fun x ↦ c * y x) := ⟨hy.1.const_mul c, by simp [hy.2.1], by simp [hy.2.2]⟩

/-- Closure of `InDomainD0 L` under addition (`0 < L`). -/
theorem InDomainD0.add {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ} (hf : InDomainD0 L f)
    (hg : InDomainD0 L g) : InDomainD0 L (fun x ↦ f x + g x) :=
  ⟨hf.1.add hL hg.1, by simp [hf.2.1, hg.2.1], by simp [hf.2.2, hg.2.2]⟩

/-- Closure of `InDomainD0 L` under subtraction (`0 < L`). -/
theorem InDomainD0.sub {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ} (hf : InDomainD0 L f)
    (hg : InDomainD0 L g) : InDomainD0 L (fun x ↦ f x - g x) :=
  ⟨hf.1.sub hL hg.1, by simp [hf.2.1, hg.2.1], by simp [hf.2.2, hg.2.2]⟩

/-- The zero function belongs to `InDomainDK L`. -/
theorem InDomainDK.zero (L : ℝ) : InDomainDK L 0 := ⟨MemW41Icc.zero L, IsNavierBC.zero L⟩

/-- Closure of `InDomainDK L` under `EqOn` on `[0, L]` (`0 ≤ L`). -/
theorem InDomainDK.congr {L : ℝ} (hL : 0 ≤ L) {f g : ℝ → ℝ} (hf : InDomainDK L f)
    (hfg : EqOn f g (Icc 0 L)) : InDomainDK L g := ⟨hf.1.congr hL hfg, hf.2.congr hL hfg⟩

/-- Closure of `InDomainDK L` under negation. -/
theorem InDomainDK.neg {L : ℝ} {w : ℝ → ℝ} (hw : InDomainDK L w) :
    InDomainDK L (fun x ↦ -w x) := ⟨hw.1.neg, hw.2.neg⟩

/-- Closure of `InDomainDK L` under scalar multiplication. -/
theorem InDomainDK.const_mul {L : ℝ} (c : ℝ) {w : ℝ → ℝ} (hw : InDomainDK L w) :
    InDomainDK L (fun x ↦ c * w x) := ⟨hw.1.const_mul c, hw.2.const_mul c⟩

/-- Closure of `InDomainDK L` under addition (`0 < L`). -/
theorem InDomainDK.add {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ} (hf : InDomainDK L f)
    (hg : InDomainDK L g) : InDomainDK L (fun x ↦ f x + g x) :=
  ⟨hf.1.add hL hg.1, hf.2.add hL hf.1.contDiffOn_two hg.1.contDiffOn_two hg.2⟩

/-- Closure of `InDomainDK L` under subtraction (`0 < L`). -/
theorem InDomainDK.sub {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ} (hf : InDomainDK L f)
    (hg : InDomainDK L g) : InDomainDK L (fun x ↦ f x - g x) :=
  ⟨hf.1.sub hL hg.1, hf.2.sub hL hf.1.contDiffOn_two hg.1.contDiffOn_two hg.2⟩

/-- Every `w ∈ InDomainDK L` (`0 ≤ L`) belongs to `InDomainD0 L`. -/
theorem InDomainDK.inDomainD0 {L : ℝ} (hL : 0 ≤ L) {w : ℝ → ℝ} (hw : InDomainDK L w) :
    InDomainD0 L w := ⟨hw.1.memW21Icc hL, hw.2.1, hw.2.2.1⟩

/-- For `w ∈ InDomainDK L` (`0 < L`), `iteratedDerivWithin 2 w (Icc 0 L) ∈ InDomainD0 L`. -/
theorem InDomainDK.inDomainD0_deriv2 {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ} (hw : InDomainDK L w) :
    InDomainD0 L (iteratedDerivWithin 2 w (Icc 0 L)) :=
  ⟨hw.1.memW21Icc_deriv2 hL, hw.2.2.2.1, hw.2.2.2.2⟩

/-- The second-order Dirichlet differential operator `K₀ y = -y''` on `[0, L]`. -/
def opK0 (L : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ := -iteratedDerivWithin 2 y (Icc 0 L) x

/-- Definitional unfolding of `opK0`. -/
theorem opK0_def (L : ℝ) (y : ℝ → ℝ) :
    opK0 L y = fun x ↦ -iteratedDerivWithin 2 y (Icc 0 L) x := by rfl

/-- Pointwise evaluation of `opK0`. -/
@[simp, grind =]
theorem opK0_apply (L : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    opK0 L y x = -iteratedDerivWithin 2 y (Icc 0 L) x := by rfl

/-- The shifted second-order Dirichlet differential operator `K_M y = -y'' + M y` on `[0, L]`. -/
def opKM (M L : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ := -iteratedDerivWithin 2 y (Icc 0 L) x + M * y x

/-- Definitional unfolding of `opKM`. -/
theorem opKM_def (M L : ℝ) (y : ℝ → ℝ) :
    opKM M L y = fun x ↦ -iteratedDerivWithin 2 y (Icc 0 L) x + M * y x := by rfl

/-- Pointwise evaluation of `opKM`. -/
@[simp, grind =]
theorem opKM_apply (M L : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    opKM M L y x = -iteratedDerivWithin 2 y (Icc 0 L) x + M * y x := by rfl

/-- The fourth-order beam-tension differential operator `K y = y'''' - M y''` on `[0, L]`. -/
def opK (M L : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDerivWithin 4 y (Icc 0 L) x - M * iteratedDerivWithin 2 y (Icc 0 L) x

/-- Definitional unfolding of `opK`. -/
theorem opK_def (M L : ℝ) (y : ℝ → ℝ) :
    opK M L y =
      fun x ↦ iteratedDerivWithin 4 y (Icc 0 L) x - M * iteratedDerivWithin 2 y (Icc 0 L) x := by
  rfl

/-- Pointwise evaluation of `opK`. -/
@[simp, grind =]
theorem opK_apply (M L : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    opK M L y x =
      iteratedDerivWithin 4 y (Icc 0 L) x - M * iteratedDerivWithin 2 y (Icc 0 L) x := by rfl

/-- The fourth-order nonlocal integro-differential operator
`(G w)(x) = w''''(x) - M w''(x) + N ∫₀^L w(t) dt` on `[0, L]`. -/
def opG (M N L : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDerivWithin 4 w (Icc 0 L) x - M * iteratedDerivWithin 2 w (Icc 0 L) x +
    N * ∫ t in 0..L, w t

/-- Definitional unfolding of `opG`. -/
theorem opG_def (M N L : ℝ) (w : ℝ → ℝ) :
    opG M N L w = fun x ↦
      iteratedDerivWithin 4 w (Icc 0 L) x - M * iteratedDerivWithin 2 w (Icc 0 L) x +
        N * ∫ t in 0..L, w t := by rfl

/-- Pointwise evaluation of `opG`. -/
@[simp, grind =]
theorem opG_apply (M N L : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    opG M N L w x =
      iteratedDerivWithin 4 w (Icc 0 L) x - M * iteratedDerivWithin 2 w (Icc 0 L) x +
        N * ∫ t in 0..L, w t := by rfl

/-- Relation `opG M N L w x = opK M L w x + N * ∫ t in 0..L, w t`. -/
theorem opG_eq_opK_add (M N L : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    opG M N L w x = opK M L w x + N * ∫ t in 0..L, w t := by rfl

/-- If `y ∈ MemW41Icc L` (`0 < L`), then `opKM M L y ∈ MemW21Icc L`. -/
theorem MemW41Icc.memW21Icc_opKM {M L : ℝ} (hL : 0 < L) {y : ℝ → ℝ} (hy : MemW41Icc L y) :
    MemW21Icc L (opKM M L y) :=
  (hy.memW21Icc_deriv2 hL).neg.add hL ((hy.memW21Icc hL.le).const_mul M)

/-- If `y ∈ InDomainDK L` (`0 < L`), then `opKM M L y ∈ InDomainD0 L`. -/
theorem InDomainDK.inDomainD0_opKM {M L : ℝ} (hL : 0 < L) {y : ℝ → ℝ} (hy : InDomainDK L y) :
    InDomainD0 L (opKM M L y) :=
  (hy.inDomainD0_deriv2 hL).neg.add hL ((hy.inDomainD0 hL.le).const_mul M)

/-- Pointwise factorization `K y = K₀ (K_M y)` at interior points where `y'''` is differentiable. -/
theorem opK_eq_opK0_opKM_of_differentiableAt {M L : ℝ} {y : ℝ → ℝ} (hy : MemW41Icc L y) {x : ℝ}
    (hx : x ∈ Ioo 0 L) (hdiff : DifferentiableAt ℝ (iteratedDerivWithin 3 y (Icc 0 L)) x) :
    opK M L y x = opK0 L (opKM M L y) x := by
  have hL : 0 < L := hx.1.trans hx.2
  have hd1_eq : derivWithin (opKM M L y) (Icc 0 L) =ᶠ[𝓝 x]
      fun z ↦ -iteratedDerivWithin 3 y (Icc 0 L) z + M * derivWithin y (Icc 0 L) z := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    rw [← iteratedDerivWithin_one, opKM_def]
    have hadd := iteratedDerivWithin_add_Icc (k := 1)
      (f := fun t ↦ -iteratedDerivWithin 2 y (Icc 0 L) t) (g := fun t ↦ M * y t) hL
      (hy.memW21Icc_deriv2 hL).1.neg ((contDiffOn_const (c := M)).mul (hy.1.of_le (by norm_num)))
      (Ioo_subset_Icc_self hz)
    rw [hadd, iteratedDerivWithin_neg_Icc, iteratedDerivWithin_const_mul_Icc,
      iteratedDerivWithin_one, ← iteratedDerivWithin_succ (n := 2), iteratedDerivWithin_one]
  have hy1_c1 : ContDiffOn ℝ 1 (derivWithin y (Icc 0 L)) (Icc 0 L) := by
    rw [← iteratedDerivWithin_one]
    exact ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 1)
      (uniqueDiffOn_Icc hL)).mp hy.contDiffOn_two).2
  have hy1_diff : DifferentiableAt ℝ (derivWithin y (Icc 0 L)) x :=
    ((hy1_c1 x (Ioo_subset_Icc_self hx)).contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt
      one_ne_zero
  have hy1_deriv : deriv (derivWithin y (Icc 0 L)) x = iteratedDerivWithin 2 y (Icc 0 L) x := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), ← iteratedDerivWithin_one,
      ← iteratedDerivWithin_succ' (n := 1)]
  have hy3_deriv : deriv (iteratedDerivWithin 3 y (Icc 0 L)) x =
      iteratedDerivWithin 4 y (Icc 0 L) x := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), ← iteratedDerivWithin_succ (n := 3)]
  have hcomb_deriv : deriv (fun z ↦ -iteratedDerivWithin 3 y (Icc 0 L) z +
      M * derivWithin y (Icc 0 L) z) x =
      -iteratedDerivWithin 4 y (Icc 0 L) x + M * iteratedDerivWithin 2 y (Icc 0 L) x := by
    have hd : HasDerivAt (fun z ↦ -iteratedDerivWithin 3 y (Icc 0 L) z +
        M * derivWithin y (Icc 0 L) z)
        (-deriv (iteratedDerivWithin 3 y (Icc 0 L)) x + M * deriv (derivWithin y (Icc 0 L)) x) x :=
      hdiff.hasDerivAt.neg.add (hy1_diff.hasDerivAt.const_mul M)
    simpa only [hy3_deriv, hy1_deriv] using hd.deriv
  rw [opK0_apply, iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one,
    derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), hd1_eq.deriv_eq, hcomb_deriv, opK_apply]
  ring

/-- Almost-everywhere factorization `K₀ (K_M y) = K y` on `(0, L)` for `y ∈ MemW41Icc L`. -/
theorem opK0_opKM_ae_eq_opK {M L : ℝ} (hL : 0 < L) {y : ℝ → ℝ} (hy : MemW41Icc L y) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 L), opK0 L (opKM M L y) x = opK M L y x := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hy.2.ae_differentiableAt] with x hx_diff hx
  exact (opK_eq_opK0_opKM_of_differentiableAt hy hx
    (hx_diff (uIcc_of_le hL.le ▸ Ioo_subset_Icc_self hx))).symm

/-- Pointwise factorization `K y = K₀ (K_M y)` on `(0, L)` for `C⁴` functions on `[0, L]`. -/
theorem opK_eq_opK0_opKM_of_contDiffOn {M L : ℝ} (hL : 0 < L) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 4 y (Icc 0 L)) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    opK M L y x = opK0 L (opKM M L y) x := by
  have hy3_c1 : ContDiffOn ℝ 1 (iteratedDerivWithin 3 y (Icc 0 L)) (Icc 0 L) :=
    ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 3)
      (uniqueDiffOn_Icc hL)).mp hy).2
  exact opK_eq_opK0_opKM_of_differentiableAt (MemW41Icc.of_contDiffOn hL.le hy) hx
    (((hy3_c1 x (Ioo_subset_Icc_self hx)).contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt
      one_ne_zero)

end NavierOperators

/-! ### Section 3: Supremum norm on `[0, L]` and uniform convergence -/

section SupNorm

/-- The supremum norm `‖u‖_{∞,[0,L]} = sup_{x ∈ [0, L]} |u(x)|` on `[0, L]`. -/
def supNormIcc (L : ℝ) (u : ℝ → ℝ) : ℝ := sSup ((fun x ↦ |u x|) '' Icc 0 L)

/-- Definitional unfolding of `supNormIcc`. -/
theorem supNormIcc_def (L : ℝ) (u : ℝ → ℝ) :
    supNormIcc L u = sSup ((fun x ↦ |u x|) '' Icc 0 L) := by rfl

private lemma bddAbove_abs_image_Icc {L : ℝ} {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 L)) :
    BddAbove ((fun x ↦ |u x|) '' Icc 0 L) := (isCompact_Icc.image_of_continuousOn hu.abs).bddAbove

private lemma nonempty_abs_image_Icc {L : ℝ} (hL : 0 ≤ L) (u : ℝ → ℝ) :
    ((fun x ↦ |u x|) '' Icc 0 L).Nonempty := (nonempty_Icc.mpr hL).image _

/-- Pointwise bound `|u x| ≤ supNormIcc L u` for `x ∈ [0, L]` (`u` continuous on `[0, L]`). -/
theorem abs_le_supNormIcc {L : ℝ} {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 L)) {x : ℝ}
    (hx : x ∈ Icc 0 L) : |u x| ≤ supNormIcc L u :=
  le_csSup (bddAbove_abs_image_Icc hu) ⟨x, hx, rfl⟩

/-- Nonnegativity of `supNormIcc L u` for `0 ≤ L` and `u` continuous on `[0, L]`. -/
theorem supNormIcc_nonneg {L : ℝ} (hL : 0 ≤ L) {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 L)) :
    0 ≤ supNormIcc L u :=
  (abs_nonneg (u 0)).trans (abs_le_supNormIcc hu (left_mem_Icc.mpr hL))

/-- Universal characterization `supNormIcc L u ≤ C ↔ ∀ x ∈ Icc 0 L, |u x| ≤ C`. -/
theorem supNormIcc_le_iff {L C : ℝ} (hL : 0 ≤ L) {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 L)) :
    supNormIcc L u ≤ C ↔ ∀ x ∈ Icc 0 L, |u x| ≤ C := by
  rw [supNormIcc_def, csSup_le_iff (bddAbove_abs_image_Icc hu) (nonempty_abs_image_Icc hL u)]
  exact ⟨fun h x hx ↦ h |u x| ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, hy⟩ ↦ hy ▸ h x hx⟩

/-- `supNormIcc` of the zero function is `0` (`0 ≤ L`). -/
@[simp]
theorem supNormIcc_zero {L : ℝ} (hL : 0 ≤ L) : supNormIcc L 0 = 0 := by
  have h0 : ContinuousOn (0 : ℝ → ℝ) (Icc 0 L) := continuousOn_const
  exact le_antisymm ((supNormIcc_le_iff hL h0).mpr fun _ _ ↦ by simp) (supNormIcc_nonneg hL h0)

/-- Congruence of `supNormIcc L` under `EqOn` on `[0, L]`. -/
theorem supNormIcc_congr {L : ℝ} {u v : ℝ → ℝ} (h : EqOn u v (Icc 0 L)) :
    supNormIcc L u = supNormIcc L v :=
  congrArg sSup (image_congr fun _ hx ↦ congrArg abs (h hx))

/-- Symmetry of `supNormIcc` in differences: `supNormIcc L (u - v) = supNormIcc L (v - u)`. -/
theorem supNormIcc_sub_comm (L : ℝ) (u v : ℝ → ℝ) :
    supNormIcc L (fun x ↦ u x - v x) = supNormIcc L (fun x ↦ v x - u x) := by
  rw [supNormIcc_def, supNormIcc_def]; congr 1; ext y; simp only [mem_image, abs_sub_comm]

/-- Triangle inequality for `supNormIcc` (`0 ≤ L`, `u, v` continuous on `[0, L]`). -/
theorem supNormIcc_add_le {L : ℝ} (hL : 0 ≤ L) {u v : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 L))
    (hv : ContinuousOn v (Icc 0 L)) :
    supNormIcc L (fun x ↦ u x + v x) ≤ supNormIcc L u + supNormIcc L v := by
  have hadd : ContinuousOn (fun x ↦ u x + v x) (Icc 0 L) := hu.add hv
  exact (supNormIcc_le_iff hL hadd).mpr fun x hx ↦ (abs_add_le (u x) (v x)).trans
    (add_le_add (abs_le_supNormIcc hu hx) (abs_le_supNormIcc hv hx))

/-- Positive homogeneity of `supNormIcc` (`0 ≤ L`, `u` continuous on `[0, L]`). -/
theorem supNormIcc_const_mul {L : ℝ} (hL : 0 ≤ L) (c : ℝ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 L)) :
    supNormIcc L (fun x ↦ c * u x) = |c| * supNormIcc L u := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_mul, abs_zero]; exact supNormIcc_zero hL
  · have hmul : ContinuousOn (fun x ↦ c * u x) (Icc 0 L) := continuousOn_const.mul hu
    refine le_antisymm ((supNormIcc_le_iff hL hmul).mpr fun x hx ↦ ?_) ?_
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le_supNormIcc hu hx) (abs_nonneg c)
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hpos, supNormIcc_le_iff hL hu]
      intro x hx; rw [le_div_iff₀' hpos, ← abs_mul]; exact abs_le_supNormIcc hmul hx

/-- Vanishing of `supNormIcc L u` implies `u = 0` on `[0, L]`. -/
theorem eqOn_zero_of_supNormIcc_eq_zero {L : ℝ} {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 L))
    (h0 : supNormIcc L u = 0) : EqOn u 0 (Icc 0 L) :=
  fun _ hx ↦ abs_nonpos_iff.mp (h0 ▸ abs_le_supNormIcc hu hx)

/-- **Uniform convergence on `[0, L]` vs `supNormIcc` convergence.** -/
theorem tendstoUniformlyOn_iff_tendsto_supNormIcc_sub {L : ℝ} (hL : 0 ≤ L) {F : ℕ → ℝ → ℝ}
    {f : ℝ → ℝ} (hF : ∀ n, ContinuousOn (F n) (Icc 0 L)) (hf : ContinuousOn f (Icc 0 L)) :
    TendstoUniformlyOn F f atTop (Icc 0 L) ↔
      Tendsto (fun n ↦ supNormIcc L (fun x ↦ F n x - f x)) atTop (𝓝 0) := by
  rw [Metric.tendstoUniformlyOn_iff, Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    filter_upwards [h (ε / 2) (half_pos hε)] with n hn
    have hdiff : ContinuousOn (fun x ↦ F n x - f x) (Icc 0 L) := (hF n).sub hf
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (supNormIcc_nonneg hL hdiff)]
    refine lt_of_le_of_lt ((supNormIcc_le_iff hL hdiff).mpr fun x hx ↦ ?_) (half_lt_self hε)
    have hnx := hn x hx; rw [Real.dist_eq, abs_sub_comm] at hnx; exact hnx.le
  · intro h ε hε
    filter_upwards [h ε hε] with n hn x hx
    have hdiff : ContinuousOn (fun t ↦ F n t - f t) (Icc 0 L) := (hF n).sub hf
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (supNormIcc_nonneg hL hdiff)] at hn
    rw [Real.dist_eq, abs_sub_comm]; exact (abs_le_supNormIcc hdiff hx).trans_lt hn

end SupNorm

/-! ### Section 4: Second-order Green's functions `green0` & `greenM` and exact BVP inversions -/

section GreenFunctions

/-- Second-order Dirichlet Green's function `G₀(t, s)` of `K₀ y = -y''` on `[0, L]`. -/
def green0 (L t s : ℝ) : ℝ :=
  if s ≤ t then s * (L - t) / L else t * (L - s) / L

/-- Definitional unfolding of `green0`. -/
theorem green0_def (L t s : ℝ) :
    green0 L t s = if s ≤ t then s * (L - t) / L else t * (L - s) / L := by rfl

/-- Second-order Dirichlet Green's function `G_M(t, s)` of `K_M y = -y'' + M y` on `[0, L]`. -/
def greenM (M L t s : ℝ) : ℝ :=
  if t ≤ s then
    Real.sinh (√M * t) * Real.sinh (√M * (L - s)) / (√M * Real.sinh (√M * L))
  else
    Real.sinh (√M * s) * Real.sinh (√M * (L - t)) / (√M * Real.sinh (√M * L))

/-- Definitional unfolding of `greenM`. -/
theorem greenM_def (M L t s : ℝ) :
    greenM M L t s =
      if t ≤ s then
        Real.sinh (√M * t) * Real.sinh (√M * (L - s)) / (√M * Real.sinh (√M * L))
      else
        Real.sinh (√M * s) * Real.sinh (√M * (L - t)) / (√M * Real.sinh (√M * L)) := by rfl

/-- Symmetry of `green0`: `G₀(t, s) = G₀(s, t)`. -/
theorem green0_symm (L t s : ℝ) : green0 L t s = green0 L s t := by
  rw [green0_def, green0_def]
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge]
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge,
      ite_eq_left_iff.mpr fun h ↦ absurd hgt.le h]

/-- Symmetry of `greenM`: `G_M(t, s) = G_M(s, t)`. -/
theorem greenM_symm (M L t s : ℝ) : greenM M L t s = greenM M L s t := by
  rw [greenM_def, greenM_def]
  rcases lt_trichotomy t s with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge]
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge,
      ite_eq_left_iff.mpr fun h ↦ absurd hgt.le h]

/-- Reflection symmetry of `green0`: `G₀(L - t, L - s) = G₀(t, s)`. -/
theorem green0_sub (L t s : ℝ) : green0 L (L - t) (L - s) = green0 L t s := by
  rw [green0_def, green0_def]
  split_ifs with h1 h2 h2
  · have : s = t := by linarith
    subst this; ring
  · ring
  · ring
  · exact absurd (by linarith : s ≤ t) h2

/-- Reflection symmetry of `greenM`: `G_M(L - t, L - s) = G_M(t, s)`. -/
theorem greenM_sub (M L t s : ℝ) : greenM M L (L - t) (L - s) = greenM M L t s := by
  rw [greenM_def, greenM_def]
  have ht : L - (L - t) = t := sub_sub_cancel L t
  have hs : L - (L - s) = s := sub_sub_cancel L s
  split_ifs with h1 h2 h2
  · have : t = s := by linarith
    subst this; rw [ht]; ring
  · rw [hs]; ring
  · rw [ht]; ring
  · exact absurd (by linarith : t ≤ s) h2

/-- Joint continuity of `(t, s) ↦ green0 L t s`. -/
theorem continuous_uncurry_green0 (L : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ green0 L p.1 p.2) := by
  simp only [green0_def]
  refine Continuous.if_le
    ((continuous_snd.mul (continuous_const.sub continuous_fst)).div_const L)
    ((continuous_fst.mul (continuous_const.sub continuous_snd)).div_const L)
    continuous_snd continuous_fst fun p hp ↦ ?_
  rw [hp]

/-- Joint continuity of `(t, s) ↦ greenM M L t s`. -/
theorem continuous_uncurry_greenM (M L : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ greenM M L p.1 p.2) := by
  simp only [greenM_def]
  refine Continuous.if_le
    (((Real.continuous_sinh.comp (continuous_const.mul continuous_fst)).mul
      (Real.continuous_sinh.comp (continuous_const.mul
        (continuous_const.sub continuous_snd)))).div_const _)
    (((Real.continuous_sinh.comp (continuous_const.mul continuous_snd)).mul
      (Real.continuous_sinh.comp (continuous_const.mul
        (continuous_const.sub continuous_fst)))).div_const _)
    continuous_fst continuous_snd fun p hp ↦ ?_
  rw [hp]

/-- Vanishing of `green0` at `t = 0` for `s ∈ [0, L]`. -/
theorem green0_zero_left (L : ℝ) {s : ℝ} (hs : s ∈ Icc 0 L) : green0 L 0 s = 0 := by
  rw [green0_def]; split_ifs with h
  · have : s = 0 := le_antisymm h hs.1; simp [this]
  · simp

/-- Vanishing of `green0` at `t = L` for `s ∈ [0, L]`. -/
theorem green0_right_left (L : ℝ) {s : ℝ} (hs : s ∈ Icc 0 L) : green0 L L s = 0 := by
  rw [green0_def]; split_ifs with h
  · simp
  · exact absurd hs.2 h

/-- Vanishing of `greenM` at `t = 0` for `s ∈ [0, L]`. -/
theorem greenM_zero_left (M L : ℝ) {s : ℝ} (hs : s ∈ Icc 0 L) : greenM M L 0 s = 0 := by
  rw [greenM_def]; split_ifs with h
  · simp
  · exact absurd hs.1 h

/-- Vanishing of `greenM` at `t = L` for `s ∈ [0, L]`. -/
theorem greenM_right_left (M L : ℝ) {s : ℝ} (hs : s ∈ Icc 0 L) : greenM M L L s = 0 := by
  rw [greenM_def]; split_ifs with h
  · have : s = L := le_antisymm hs.2 h; simp [this]
  · simp

/-- Strict interior positivity of `green0` on `(0, L) × (0, L)`. -/
theorem green0_pos {L t s : ℝ} (ht : t ∈ Ioo 0 L) (hs : s ∈ Ioo 0 L) :
    0 < green0 L t s := by
  have hL : 0 < L := ht.1.trans ht.2
  rw [green0_def]; split_ifs
  · exact div_pos (mul_pos hs.1 (sub_pos.mpr ht.2)) hL
  · exact div_pos (mul_pos ht.1 (sub_pos.mpr hs.2)) hL

/-- Strict interior positivity of `greenM` on `(0, L) × (0, L)` for `0 < M`. -/
theorem greenM_pos {M L t s : ℝ} (hM : 0 < M) (ht : t ∈ Ioo 0 L) (hs : s ∈ Ioo 0 L) :
    0 < greenM M L t s := by
  have hL : 0 < L := ht.1.trans ht.2
  have hμ : 0 < √M := Real.sqrt_pos.mpr hM
  have hden : 0 < √M * Real.sinh (√M * L) := mul_pos hμ (Real.sinh_pos_iff.mpr (mul_pos hμ hL))
  rw [greenM_def]; split_ifs
  · exact div_pos (mul_pos (Real.sinh_pos_iff.mpr (mul_pos hμ ht.1))
      (Real.sinh_pos_iff.mpr (mul_pos hμ (sub_pos.mpr hs.2)))) hden
  · exact div_pos (mul_pos (Real.sinh_pos_iff.mpr (mul_pos hμ hs.1))
      (Real.sinh_pos_iff.mpr (mul_pos hμ (sub_pos.mpr ht.2)))) hden

/-- Nonnegativity of `green0` on `[0, L] × [0, L]` (`0 < L`). -/
theorem green0_nonneg {L t s : ℝ} (hL : 0 < L) (ht : t ∈ Icc 0 L) (hs : s ∈ Icc 0 L) :
    0 ≤ green0 L t s := by
  rw [green0_def]; split_ifs
  · exact div_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr ht.2)) hL.le
  · exact div_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr hs.2)) hL.le

/-- Diagonal upper bound `G₀(t, s) ≤ G₀(t, t)` for `t ∈ [0, L]` and `s : ℝ` (`0 < L`). -/
theorem green0_le_diag {L t : ℝ} (hL : 0 < L) (ht : t ∈ Icc 0 L) (s : ℝ) :
    green0 L t s ≤ green0 L t t := by
  have hdiag : green0 L t t = t * (L - t) / L := by rw [green0_def]; simp
  rw [hdiag, green0_def]; split_ifs with hst
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hst (sub_nonneg.mpr ht.2)) hL.le
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) ht.1) hL.le

/-- Midpoint upper bound `G₀(t, t) ≤ G₀(L / 2, L / 2)` for `0 < L`. -/
theorem green0_diag_le_mid {L : ℝ} (hL : 0 < L) (t : ℝ) :
    green0 L t t ≤ green0 L (L / 2) (L / 2) := by
  simp only [green0_def, le_rfl, ↓reduceIte]
  refine div_le_div_of_nonneg_right ?_ hL.le
  nlinarith [sq_nonneg (t - L / 2)]

/-- Exact midpoint value `G₀(L / 2, L / 2) = L / 4` (`0 < L`). -/
theorem green0_mid {L : ℝ} (hL : 0 < L) : green0 L (L / 2) (L / 2) = L / 4 := by
  simp only [green0_def, le_rfl, ↓reduceIte]; field_simp [hL.ne']; ring

/-- Lower product bound `0 ≤ (√M / sinh(√M L)) G_M(t, t) G_M(s, s) ≤ G_M(t, s)` (`0 < L, 0 < M`). -/
theorem greenM_lower_prod {M L t s : ℝ} (hL : 0 < L) (hM : 0 < M) (ht : t ∈ Icc 0 L)
    (hs : s ∈ Icc 0 L) :
    0 ≤ √M / Real.sinh (√M * L) * greenM M L t t * greenM M L s s ∧
      √M / Real.sinh (√M * L) * greenM M L t t * greenM M L s s ≤ greenM M L t s := by
  set μ := √M
  have hμ : 0 < μ := Real.sqrt_pos.mpr hM
  have hshL : 0 < Real.sinh (μ * L) := Real.sinh_pos_iff.mpr (mul_pos hμ hL)
  have hdiag : ∀ r : ℝ, greenM M L r r =
      Real.sinh (μ * r) * Real.sinh (μ * (L - r)) / (μ * Real.sinh (μ * L)) :=
    fun _ ↦ by simp only [greenM_def, le_rfl, ↓reduceIte, μ]
  have hsht : 0 ≤ Real.sinh (μ * t) := Real.sinh_nonneg_iff.mpr (mul_nonneg hμ.le ht.1)
  have hshLt : 0 ≤ Real.sinh (μ * (L - t)) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg hμ.le (sub_nonneg.mpr ht.2))
  have hshs : 0 ≤ Real.sinh (μ * s) := Real.sinh_nonneg_iff.mpr (mul_nonneg hμ.le hs.1)
  have hshLs : 0 ≤ Real.sinh (μ * (L - s)) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg hμ.le (sub_nonneg.mpr hs.2))
  have hdt_nn : 0 ≤ greenM M L t t := by rw [hdiag]; positivity
  have hds_nn : 0 ≤ greenM M L s s := by rw [hdiag]; positivity
  refine ⟨by positivity, ?_⟩
  rw [hdiag t, hdiag s, greenM_def]
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hshL_ne : Real.sinh (μ * L) ≠ 0 := hshL.ne'
  split_ifs with hts
  · have h1 : Real.sinh (μ * (L - t)) ≤ Real.sinh (μ * L) :=
      Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hμ.le)
    have h2 : Real.sinh (μ * s) ≤ Real.sinh (μ * L) :=
      Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hs.2 hμ.le)
    have hmul : (Real.sinh (μ * t) * Real.sinh (μ * (L - s))) *
        (Real.sinh (μ * (L - t)) * Real.sinh (μ * s)) ≤
        (Real.sinh (μ * t) * Real.sinh (μ * (L - s))) * (Real.sinh (μ * L) ^ 2) :=
      mul_le_mul_of_nonneg_left (sq (Real.sinh (μ * L)) ▸ mul_le_mul h1 h2 hshs hshL.le)
        (mul_nonneg hsht hshLs)
    calc
      μ / Real.sinh (μ * L) *
          (Real.sinh (μ * t) * Real.sinh (μ * (L - t)) / (μ * Real.sinh (μ * L))) *
          (Real.sinh (μ * s) * Real.sinh (μ * (L - s)) / (μ * Real.sinh (μ * L)))
        = (Real.sinh (μ * t) * Real.sinh (μ * (L - s))) *
            (Real.sinh (μ * (L - t)) * Real.sinh (μ * s)) / (μ * Real.sinh (μ * L) ^ 3) := by
          field_simp
      _ ≤ (Real.sinh (μ * t) * Real.sinh (μ * (L - s))) * (Real.sinh (μ * L) ^ 2) /
            (μ * Real.sinh (μ * L) ^ 3) := div_le_div_of_nonneg_right hmul (by positivity)
      _ = Real.sinh (μ * t) * Real.sinh (μ * (L - s)) / (μ * Real.sinh (μ * L)) := by field_simp
  · have h1 : Real.sinh (μ * t) ≤ Real.sinh (μ * L) :=
      Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left ht.2 hμ.le)
    have h2 : Real.sinh (μ * (L - s)) ≤ Real.sinh (μ * L) :=
      Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hμ.le)
    have hmul : (Real.sinh (μ * s) * Real.sinh (μ * (L - t))) *
        (Real.sinh (μ * t) * Real.sinh (μ * (L - s))) ≤
        (Real.sinh (μ * s) * Real.sinh (μ * (L - t))) * (Real.sinh (μ * L) ^ 2) :=
      mul_le_mul_of_nonneg_left (sq (Real.sinh (μ * L)) ▸ mul_le_mul h1 h2 hshLs hshL.le)
        (mul_nonneg hshs hshLt)
    calc
      μ / Real.sinh (μ * L) *
          (Real.sinh (μ * t) * Real.sinh (μ * (L - t)) / (μ * Real.sinh (μ * L))) *
          (Real.sinh (μ * s) * Real.sinh (μ * (L - s)) / (μ * Real.sinh (μ * L)))
        = (Real.sinh (μ * s) * Real.sinh (μ * (L - t))) *
            (Real.sinh (μ * t) * Real.sinh (μ * (L - s))) / (μ * Real.sinh (μ * L) ^ 3) := by
          field_simp
      _ ≤ (Real.sinh (μ * s) * Real.sinh (μ * (L - t))) * (Real.sinh (μ * L) ^ 2) /
            (μ * Real.sinh (μ * L) ^ 3) := div_le_div_of_nonneg_right hmul (by positivity)
      _ = Real.sinh (μ * s) * Real.sinh (μ * (L - t)) / (μ * Real.sinh (μ * L)) := by field_simp

/-- Nonnegativity of `greenM` on `[0, L] × [0, L]` (`0 < L`, `0 < M`). -/
theorem greenM_nonneg {M L t s : ℝ} (hL : 0 < L) (hM : 0 < M) (ht : t ∈ Icc 0 L)
    (hs : s ∈ Icc 0 L) : 0 ≤ greenM M L t s :=
  (greenM_lower_prod hL hM ht hs).1.trans (greenM_lower_prod hL hM ht hs).2

/-- Diagonal upper bound `G_M(t, s) ≤ G_M(t, t)` for `t ∈ [0, L]` and `s : ℝ` (`0 < L`, `0 < M`). -/
theorem greenM_le_diag {M L t : ℝ} (hL : 0 < L) (hM : 0 < M) (ht : t ∈ Icc 0 L)
    (s : ℝ) : greenM M L t s ≤ greenM M L t t := by
  set μ := √M
  have hμ : 0 < μ := Real.sqrt_pos.mpr hM
  have hden : 0 ≤ μ * Real.sinh (μ * L) :=
    mul_nonneg hμ.le (Real.sinh_nonneg_iff.mpr (mul_nonneg hμ.le hL.le))
  have hdiag : greenM M L t t = Real.sinh (μ * t) * Real.sinh (μ * (L - t)) /
      (μ * Real.sinh (μ * L)) := by simp only [greenM_def, le_rfl, ↓reduceIte, μ]
  rw [hdiag, greenM_def]; split_ifs with hts
  · refine div_le_div_of_nonneg_right ?_ hden
    exact mul_le_mul_of_nonneg_left
      (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left (by linarith) hμ.le))
      (Real.sinh_nonneg_iff.mpr (mul_nonneg hμ.le ht.1))
  · refine div_le_div_of_nonneg_right ?_ hden
    exact mul_le_mul_of_nonneg_right
      (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left (by linarith) hμ.le))
      (Real.sinh_nonneg_iff.mpr (mul_nonneg hμ.le (sub_nonneg.mpr ht.2)))

/-- Midpoint upper bound `G_M(t, t) ≤ G_M(L / 2, L / 2)` (`0 < L`, `0 < M`). -/
theorem greenM_diag_le_mid {M L : ℝ} (hL : 0 < L) (hM : 0 < M) (t : ℝ) :
    greenM M L t t ≤ greenM M L (L / 2) (L / 2) := by
  set μ := √M
  have hμ : 0 < μ := Real.sqrt_pos.mpr hM
  have hden : 0 ≤ μ * Real.sinh (μ * L) :=
    mul_nonneg hμ.le (Real.sinh_nonneg_iff.mpr (mul_nonneg hμ.le hL.le))
  simp only [greenM_def, le_rfl, ↓reduceIte]
  refine div_le_div_of_nonneg_right ?_ hden
  have hid : ∀ u v : ℝ, 2 * (Real.sinh u * Real.sinh v) = Real.cosh (u + v) - Real.cosh (u - v) :=
    fun u v ↦ by
      rw [Real.cosh_add, sub_eq_add_neg u v, Real.cosh_add, Real.cosh_neg, Real.sinh_neg]; ring
  have h1 := hid (μ * t) (μ * (L - t))
  have h2 := hid (μ * (L / 2)) (μ * (L - L / 2))
  rw [show μ * t + μ * (L - t) = μ * L by ring] at h1
  rw [show μ * (L / 2) + μ * (L - L / 2) = μ * L by ring,
    show μ * (L / 2) - μ * (L - L / 2) = 0 by ring, Real.cosh_zero] at h2
  linarith [Real.one_le_cosh (μ * t - μ * (L - t))]

/-- Exact midpoint value `G_M(L / 2, L / 2) = tanh(√M L / 2) / (2 √M)` (`0 < L`, `0 < M`). -/
theorem greenM_mid {M L : ℝ} (hL : 0 < L) (hM : 0 < M) :
    greenM M L (L / 2) (L / 2) = Real.tanh (√M * L / 2) / (2 * √M) := by
  have hμ : 0 < √M := Real.sqrt_pos.mpr hM
  set a := √M * L / 2
  have ha : 0 < a := by positivity
  have hsh : Real.sinh a ≠ 0 := (Real.sinh_pos_iff.mpr ha).ne'
  have hch : Real.cosh a ≠ 0 := (Real.cosh_pos a).ne'
  have harg1 : √M * (L / 2) = a := by simp only [a]; ring
  have harg2 : √M * (L - L / 2) = a := by simp only [a]; ring
  have hargL : √M * L = 2 * a := by simp only [a]; ring
  simp only [greenM_def, le_rfl, ↓reduceIte]
  rw [harg1, harg2, hargL, Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]
  field_simp [hμ.ne', hsh, hch]

/-- Exact row integral `∫₀^L G₀(x, s) ds = x (L - x) / 2` for `x ∈ [0, L]` (`0 < L`). -/
theorem integral_green0_right {L x : ℝ} (hL : 0 < L) (hx : x ∈ Icc 0 L) :
    ∫ s in 0..L, green0 L x s = x * (L - x) / 2 := by
  have hcont : Continuous (green0 L x) :=
    (continuous_uncurry_green0 L).comp (Continuous.prodMk_right x)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 x) (hcont.intervalIntegrable (μ := volume) x L)]
  have h1 : ∫ s in (0 : ℝ)..x, green0 L x s = (L - x) / L * (x ^ 2 / 2) := by
    have heq : EqOn (green0 L x) (fun s ↦ (L - x) / L * s) (uIcc 0 x) := fun s hs ↦ by
      rw [uIcc_of_le hx.1] at hs
      rw [green0_def]; split_ifs with h
      · ring
      · exact absurd hs.2 h
    have hprim : ∀ s : ℝ, HasDerivAt (fun t ↦ t ^ 2 / 2) s s := fun s ↦ by
      simpa using ((hasDerivAt_id s).pow 2).div_const 2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s)
      (continuous_id.intervalIntegrable (μ := volume) 0 x)
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul, hftc]
    ring
  have h2 : ∫ s in x..L, green0 L x s = x / L * ((L - x) ^ 2 / 2) := by
    have heq : EqOn (green0 L x) (fun s ↦ x / L * (L - s)) (uIcc x L) := fun s hs ↦ by
      rw [uIcc_of_le hx.2] at hs
      rw [green0_def]; split_ifs with h
      · have : s = x := le_antisymm h hs.1; subst this; ring
      · ring
    have hprim : ∀ s : ℝ, HasDerivAt (fun t ↦ -(L - t) ^ 2 / 2) (L - s) s := fun s ↦ by
      have hd : HasDerivAt (fun t ↦ -(L - t) ^ 2 / 2)
          (-(2 * (L - s) ^ 1 * (-1)) / 2) s :=
        ((((hasDerivAt_id s).const_sub L).pow 2).neg).div_const 2
      exact hd.congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s)
      ((continuous_const.sub continuous_id).intervalIntegrable (μ := volume) x L)
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul, hftc]
    ring
  rw [h1, h2]; field_simp [hL.ne']; ring

/-- Exact row integral
`∫₀^L G_M(x, s) ds = (sinh(√M L) - sinh(√M (L - x)) - sinh(√M x)) / (M sinh(√M L))`. -/
theorem integral_greenM_right {M L x : ℝ} (hL : 0 < L) (hM : 0 < M) (hx : x ∈ Icc 0 L) :
    ∫ s in 0..L, greenM M L x s =
      (Real.sinh (√M * L) - Real.sinh (√M * (L - x)) - Real.sinh (√M * x)) /
        (M * Real.sinh (√M * L)) := by
  set μ := √M
  have hμ : 0 < μ := Real.sqrt_pos.mpr hM
  have hμ_sq : μ ^ 2 = M := Real.sq_sqrt hM.le
  have hshL : 0 < Real.sinh (μ * L) := Real.sinh_pos_iff.mpr (mul_pos hμ hL)
  have hcont : Continuous (greenM M L x) :=
    (continuous_uncurry_greenM M L).comp (Continuous.prodMk_right x)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 x) (hcont.intervalIntegrable (μ := volume) x L)]
  have h1 : ∫ s in (0 : ℝ)..x, greenM M L x s =
      Real.sinh (μ * (L - x)) / (μ * Real.sinh (μ * L)) * ((Real.cosh (μ * x) - 1) / μ) := by
    have heq : EqOn (greenM M L x)
        (fun s ↦ Real.sinh (μ * (L - x)) / (μ * Real.sinh (μ * L)) * Real.sinh (μ * s))
        (uIcc 0 x) := fun s hs ↦ by
      rw [uIcc_of_le hx.1] at hs
      rw [greenM_symm, greenM_def]; split_ifs with h
      · ring
      · exact absurd hs.2 h
    have hprim : ∀ s : ℝ, HasDerivAt (fun t ↦ Real.cosh (μ * t) / μ) (Real.sinh (μ * s)) s :=
      fun s ↦ by
        have hd : HasDerivAt (fun t ↦ Real.cosh (μ * t) / μ)
            (Real.sinh (μ * s) * (μ * 1) / μ) s :=
          (((hasDerivAt_id s).const_mul μ).cosh).div_const μ
        exact hd.congr_deriv (by field_simp [hμ.ne'])
    have hc1 : Continuous (fun s : ℝ ↦ Real.sinh (μ * s)) :=
      Real.continuous_sinh.comp (continuous_const.mul continuous_id)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s)
      (hc1.intervalIntegrable (μ := volume) 0 x)
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul, hftc]
    simp only [mul_zero, Real.cosh_zero, sub_div]
  have h2 : ∫ s in x..L, greenM M L x s =
      Real.sinh (μ * x) / (μ * Real.sinh (μ * L)) * ((Real.cosh (μ * (L - x)) - 1) / μ) := by
    have heq : EqOn (greenM M L x)
        (fun s ↦ Real.sinh (μ * x) / (μ * Real.sinh (μ * L)) * Real.sinh (μ * (L - s)))
        (uIcc x L) := fun s hs ↦ by
      rw [uIcc_of_le hx.2] at hs
      rw [greenM_def]; split_ifs with h
      · ring
      · exact absurd hs.1 h
    have hprim : ∀ s : ℝ, HasDerivAt (fun t ↦ -Real.cosh (μ * (L - t)) / μ)
        (Real.sinh (μ * (L - s))) s := fun s ↦ by
      have hd : HasDerivAt (fun t ↦ -Real.cosh (μ * (L - t)) / μ)
          (-(Real.sinh (μ * (L - s)) * (μ * -1)) / μ) s :=
        (((((hasDerivAt_id s).const_sub L).const_mul μ).cosh).neg).div_const μ
      exact hd.congr_deriv (by field_simp [hμ.ne'])
    have hc2 : Continuous (fun s : ℝ ↦ Real.sinh (μ * (L - s))) :=
      Real.continuous_sinh.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s)
      (hc2.intervalIntegrable (μ := volume) x L)
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul, hftc]
    simp only [sub_self, mul_zero, Real.cosh_zero]; ring
  have hadd_sinh : Real.sinh (μ * (L - x)) * Real.cosh (μ * x) +
      Real.sinh (μ * x) * Real.cosh (μ * (L - x)) = Real.sinh (μ * L) := by
    have h := (Real.sinh_add (μ * (L - x)) (μ * x)).symm
    rw [show μ * (L - x) + μ * x = μ * L by ring] at h; linarith
  rw [h1, h2, ← hμ_sq]
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hshL_ne : Real.sinh (μ * L) ≠ 0 := hshL.ne'
  field_simp
  linarith [hadd_sinh]

/-- Integral operator `(G₀ f)(t) = ∫₀^L G₀(t, s) f(s) ds` associated with `K₀ y = -y''`. -/
def green0Op (L : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in 0..L, green0 L t s * f s

/-- Definitional unfolding of `green0Op`. -/
theorem green0Op_def (L : ℝ) (f : ℝ → ℝ) :
    green0Op L f = fun t ↦ ∫ s in 0..L, green0 L t s * f s := by rfl

/-- Pointwise evaluation of `green0Op`. -/
@[simp, grind =]
theorem green0Op_apply (L : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    green0Op L f t = ∫ s in 0..L, green0 L t s * f s := by rfl

/-- Integral operator `(G_M f)(t) = ∫₀^L G_M(t, s) f(s) ds` associated with `K_M y = -y'' + M y`. -/
def greenMOp (M L : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in 0..L, greenM M L t s * f s

/-- Definitional unfolding of `greenMOp`. -/
theorem greenMOp_def (M L : ℝ) (f : ℝ → ℝ) :
    greenMOp M L f = fun t ↦ ∫ s in 0..L, greenM M L t s * f s := by rfl

/-- Pointwise evaluation of `greenMOp`. -/
@[simp, grind =]
theorem greenMOp_apply (M L : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    greenMOp M L f t = ∫ s in 0..L, greenM M L t s * f s := by rfl

/-- Identity `y(t) = ∫₀^L G₀(t, s) K₀ y(s) ds` for every `y ∈ InDomainD0 L` (`0 < L`). -/
theorem eq_green0Op_opK0 {L : ℝ} (hL : 0 < L) {y : ℝ → ℝ} (hy : InDomainD0 L y)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    y t = green0Op L (opK0 L y) t := by
  have hL_ne : L ≠ 0 := hL.ne'
  have hy2_int : IntegrableOn (iteratedDerivWithin 2 y (Icc 0 L)) (Icc 0 L) :=
    hy.1.integrableOn_deriv2 hL.le
  have hy1_cont : ContinuousOn (derivWithin y (Icc 0 L)) (Icc 0 L) := by
    rw [← iteratedDerivWithin_one]
    exact hy.1.1.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)
  have hftc_y : ∀ a b : ℝ, a ∈ Icc 0 L → b ∈ Icc 0 L →
      ∫ s in a..b, derivWithin y (Icc 0 L) s = y b - y a := by
    intro a b ha hb
    have hy_diff : ∀ s ∈ Ioo (min a b) (max a b),
        HasDerivAt y (derivWithin y (Icc 0 L) s) s := fun s hs ↦ by
      have hsIoo : s ∈ Ioo 0 L :=
        Ioo_subset_Ioo (le_min ha.1 hb.1) (max_le ha.2 hb.2) hs
      have hdiff : DifferentiableAt ℝ y s :=
        ((hy.1.1 s (Ioo_subset_Icc_self hsIoo)).contDiffAt
          (Icc_mem_nhds hsIoo.1 hsIoo.2)).differentiableAt one_ne_zero
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hsIoo.1 hsIoo.2)]
      exact hdiff.hasDerivAt
    have hy1_ii : IntervalIntegrable (derivWithin y (Icc 0 L)) volume a b :=
      (hy1_cont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab] at hy_diff
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        (hy.1.1.continuousOn.mono (Icc_subset_Icc ha.1 hb.2)) hy_diff hy1_ii
    · rw [min_eq_right hba, max_eq_left hba] at hy_diff
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hba
        (hy.1.1.continuousOn.mono (Icc_subset_Icc hb.1 ha.2)) hy_diff hy1_ii.symm, neg_sub]
  have hby_parts : ∀ a b : ℝ, a ∈ Icc 0 L → b ∈ Icc 0 L →
      (∀ c d : ℝ, ∫ s in a..b, (c * s + d) * iteratedDerivWithin 2 y (Icc 0 L) s =
        (c * b + d) * derivWithin y (Icc 0 L) b - (c * a + d) * derivWithin y (Icc 0 L) a -
          c * (y b - y a)) := by
    intro a b ha hb c d
    have hsub : uIcc a b ⊆ Icc 0 L := uIcc_subset_Icc ha hb
    have hsub' : uIcc a b ⊆ uIcc 0 L := by rw [uIcc_of_le hL.le]; exact hsub
    have hu_ac : AbsolutelyContinuousOnInterval (fun s ↦ c * s + d) a b :=
      ((contDiffOn_const (c := c).mul contDiffOn_id).add
        (contDiffOn_const (c := d))).absolutelyContinuousOnInterval
    have hv_ac : AbsolutelyContinuousOnInterval (derivWithin y (Icc 0 L)) a b := hy.1.2.mono hsub'
    have hibp := hu_ac.integral_mul_deriv_eq_deriv_mul hv_ac
    have hlhs : ∫ s in a..b, (c * s + d) * deriv (derivWithin y (Icc 0 L)) s =
        ∫ s in a..b, (c * s + d) * iteratedDerivWithin 2 y (Icc 0 L) s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [volume.ae_ne 0, volume.ae_ne L] with s hs0 hsL hmem
      have hsIcc : s ∈ Icc 0 L := hsub (uIoc_subset_uIcc hmem)
      have hsIoo : s ∈ Ioo 0 L := ⟨lt_of_le_of_ne hsIcc.1 hs0.symm, lt_of_le_of_ne hsIcc.2 hsL⟩
      rw [iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one,
        derivWithin_of_mem_nhds (Icc_mem_nhds hsIoo.1 hsIoo.2)]
    have hrhs : ∫ s in a..b, deriv (fun t ↦ c * t + d) s * derivWithin y (Icc 0 L) s =
        c * (y b - y a) := by
      have hconst : EqOn (fun s ↦ deriv (fun t ↦ c * t + d) s * derivWithin y (Icc 0 L) s)
          (fun s ↦ c * derivWithin y (Icc 0 L) s) (uIcc a b) := fun s _ ↦ by
        have hd : HasDerivAt (fun t ↦ c * t + d) c s := by
          simpa using ((hasDerivAt_id s).const_mul c).add_const d
        dsimp only
        rw [hd.deriv]
      rw [intervalIntegral.integral_congr hconst, intervalIntegral.integral_const_mul,
        hftc_y a b ha hb]
    rw [← hlhs, hibp, hrhs]
  have h1 : ∫ s in (0 : ℝ)..t, green0 L t s * opK0 L y s =
      -((L - t) / L * (t * derivWithin y (Icc 0 L) t - y t)) := by
    have heq : EqOn (fun s ↦ green0 L t s * opK0 L y s)
        (fun s ↦ -(((L - t) / L * s + 0) * iteratedDerivWithin 2 y (Icc 0 L) s))
        (uIcc 0 t) := fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      dsimp only
      rw [green0_def]; split_ifs with h
      · rw [opK0_apply]; ring
      · exact absurd hs.2 h
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_neg,
      hby_parts 0 t (left_mem_Icc.mpr hL.le) ht ((L - t) / L) 0, hy.2.1]
    ring
  have h2 : ∫ s in t..L, green0 L t s * opK0 L y s =
      -(t / L * ((L - t) * (-derivWithin y (Icc 0 L) t) - y t)) := by
    have heq : EqOn (fun s ↦ green0 L t s * opK0 L y s)
        (fun s ↦ -(((-t / L) * s + t) * iteratedDerivWithin 2 y (Icc 0 L) s))
        (uIcc t L) := fun s hs ↦ by
      rw [uIcc_of_le ht.2] at hs
      dsimp only
      rw [green0_def]; split_ifs with h
      · have : s = t := le_antisymm h hs.1; subst this
        rw [opK0_apply]; field_simp [hL_ne]; ring
      · rw [opK0_apply]; field_simp [hL_ne]; ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_neg,
      hby_parts t L ht (right_mem_Icc.mpr hL.le) (-t / L) t, hy.2.2]
    field_simp [hL_ne]; ring
  have hint_prod : IntervalIntegrable (fun s ↦ green0 L t s * opK0 L y s) volume 0 L := by
    have hcont : ContinuousOn (fun s ↦ green0 L t s) (Icc 0 L) :=
      ((continuous_uncurry_green0 L).comp (Continuous.prodMk_right t)).continuousOn
    have hop_int : IntegrableOn (opK0 L y) (Icc 0 L) := by
      have hneg : IntegrableOn (fun x ↦ -iteratedDerivWithin 2 y (Icc 0 L) x) (Icc 0 L) :=
        hy2_int.neg
      exact hneg
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
      (hop_int.continuousOn_mul hcont isCompact_Icc)
  rw [green0Op_apply, ← intervalIntegral.integral_add_adjacent_intervals
    (hint_prod.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht)))
    (hint_prod.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc ht))), h1, h2]
  field_simp [hL_ne]; ring

end GreenFunctions

end Papers.arxiv_2512_24915

end
