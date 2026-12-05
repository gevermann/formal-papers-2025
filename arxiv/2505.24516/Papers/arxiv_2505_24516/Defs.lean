/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. de Carvalho-Neto, Cícero L.
   Frota, Pedro G. P. Torelli, "A General Version of Carathéodory's Existence and Uniqueness
   Theorem", arXiv:2505.24516 (v1), https://arxiv.org/abs/2505.24516v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HilferFractional.HilferDerivative
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Core Definitions for Fractional Carathéodory Systems

Defines Carathéodory and $L^p$-Carathéodory functions, growth condition $(C_p^*)$ and Lipschitz
condition $(C_2)$, the weak Caputo fractional derivative, solutions of classical and multi-order
Caputo fractional Cauchy problems, the Nemytskii operator, the Volterra integral operator, and the
iterated weighted Riemann–Liouville operator from `arXiv:2505.24516v1`.

## Main declarations

- `Papers.arxiv_2505_24516.IsCaratheodory`: Carathéodory regularity on $[0, T]$.
- `Papers.arxiv_2505_24516.SatisfiesGrowthLp`, `Papers.arxiv_2505_24516.SatisfiesLipschitzLp`,
  `Papers.arxiv_2505_24516.IsLpCaratheodory`: growth $(C_p^*)$, Lipschitz $(C_2)$ (and $L^q$
  generalization), and $L^p$-Carathéodory conditions.
- `Papers.arxiv_2505_24516.HasWeakCaputoDeriv`, `Papers.arxiv_2505_24516.weakCaputoDeriv`:
  weak Caputo fractional derivative of order $\alpha \in (0, 1]$ on $(0, T)$.
- `Papers.arxiv_2505_24516.IsClassicalCaratheodorySolution`,
  `Papers.arxiv_2505_24516.IsFractionalCauchySolution`: solution predicates for the classical ODE
  and multi-order Caputo fractional Cauchy problems.
- `Papers.arxiv_2505_24516.nemytskii`, `Papers.arxiv_2505_24516.volterraOperator`,
  `Papers.arxiv_2505_24516.iteratedWeightedRL`: Nemytskii, Volterra integral, and iterated
  weighted Riemann–Liouville operators.

## Source correspondence

- `Fract_Carath10.tex` (`arXiv:2505.24516v1`):
  - Section 1 Definition (L113–123): `IsCaratheodory`.
  - Section 1 Conditions $(C_1)$, $(C_2)$ and Theorem `\ref{classiccaratheodory}` (L137–158):
    `SatisfiesGrowthLp`, `SatisfiesLipschitzLp`, `IsClassicalCaratheodorySolution`.
  - Section 2 Definition (L246–251): `MeasureTheory.riemannLiouvilleIntegral`.
  - Section 2 Definition (L253–259): `HasWeakCaputoDeriv`, `weakCaputoDeriv`.
  - Section 3 Condition $(C_p^*)$, Definition `\ref{lpcarathdef}` (L277–288), and Remark
    `\ref{202505061925}` (L290–291): `SatisfiesGrowthLp`, `IsLpCaratheodory`,
    `isLpCaratheodory_one_iff`.
  - Section 3 Proposition `\ref{teonemytskii2}` (L295–303): `nemytskii`.
  - Section 3 Definition (L307–317): `IsFractionalCauchySolution`.
  - Section 3 Lemma `\ref{lemaint}` (L369–375): `iteratedWeightedRL`.
  - Section 3 Theorem `\ref{202504011725}` proof (L473–497): `volterraOperator`.

## Formalization Notes

None in the definitions themselves (Section 1 Definition (L119) minor typo $\Omega$ in Carathéodory
condition (ii) corresponds to the domain $X = \mathbb{R}^n$). See `README.md#formalization-notes`
for Theorem
`\ref{202504011725}`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2505_24516

/-! ### Carathéodory and $L^p$-Carathéodory Conditions -/

section Caratheodory

/-- A function `f : X → ℝ → Y` is a **Carathéodory function** on `[0, T]` if `x ↦ f x t` is
continuous for almost every `t ∈ [0, T]` and `t ↦ f x t` is Lebesgue measurable on `[0, T]` for
every `x : X`. -/
def IsCaratheodory {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y]
    (T : ℝ) (f : X → ℝ → Y) : Prop :=
  (∀ᵐ t ∂volume.restrict (Ioo 0 T), Continuous (fun x ↦ f x t)) ∧
    (∀ x : X, AEStronglyMeasurable (fun t ↦ f x t) (volume.restrict (Ioo 0 T)))

/-- Definitional unfolding of `IsCaratheodory`. -/
theorem isCaratheodory_def {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y]
    (T : ℝ) (f : X → ℝ → Y) :
    IsCaratheodory T f =
      ((∀ᵐ t ∂volume.restrict (Ioo 0 T), Continuous (fun x ↦ f x t)) ∧
        (∀ x : X, AEStronglyMeasurable (fun t ↦ f x t) (volume.restrict (Ioo 0 T)))) := by
  rfl

/-- Unfolding equivalence for `IsCaratheodory`. -/
@[simp, grind =]
theorem isCaratheodory_iff {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y]
    (T : ℝ) (f : X → ℝ → Y) :
    IsCaratheodory T f ↔
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), Continuous (fun x ↦ f x t)) ∧
        (∀ x : X, AEStronglyMeasurable (fun t ↦ f x t) (volume.restrict (Ioo 0 T))) :=
  Iff.rfl

/-- `IsCaratheodory` expressed with `volume.restrict (Icc 0 T)`. -/
theorem isCaratheodory_iff_Icc {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y]
    (T : ℝ) (f : X → ℝ → Y) :
    IsCaratheodory T f ↔
      (∀ᵐ t ∂volume.restrict (Icc 0 T), Continuous (fun x ↦ f x t)) ∧
        (∀ x : X, AEStronglyMeasurable (fun t ↦ f x t) (volume.restrict (Icc 0 T))) := by
  simp only [isCaratheodory_iff, Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- Growth condition $(C_p^*)$ (or $(C_1)$ when `p = 1`): there exist `γ ∈ L^p(0, T)` and `C > 0`
such that `‖f x t‖ ≤ C * ‖x‖ + γ t` for every `x` and a.e. `t ∈ (0, T)`. -/
def SatisfiesGrowthLp {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (p : ℝ≥0∞) (T : ℝ) (f : X → ℝ → Y) : Prop :=
  ∃ γ : ℝ → ℝ, MemLp γ p (volume.restrict (Ioo 0 T)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x : X, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f x t‖ ≤ C * ‖x‖ + γ t

/-- Definitional unfolding of `SatisfiesGrowthLp`. -/
theorem satisfiesGrowthLp_def {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (p : ℝ≥0∞) (T : ℝ) (f : X → ℝ → Y) :
    SatisfiesGrowthLp p T f =
      (∃ γ : ℝ → ℝ, MemLp γ p (volume.restrict (Ioo 0 T)) ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ x : X, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f x t‖ ≤ C * ‖x‖ + γ t) := by
  rfl

/-- Unfolding equivalence for `SatisfiesGrowthLp`. -/
@[simp, grind =]
theorem satisfiesGrowthLp_iff {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (p : ℝ≥0∞) (T : ℝ) (f : X → ℝ → Y) :
    SatisfiesGrowthLp p T f ↔
      ∃ γ : ℝ → ℝ, MemLp γ p (volume.restrict (Ioo 0 T)) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ x : X, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f x t‖ ≤ C * ‖x‖ + γ t :=
  Iff.rfl

/-- `L^q`-Lipschitz condition (condition $(C_2)$ when `q = 1`): there exists `l ∈ L^q(0, T)` such
that `‖f x t - f y t‖ ≤ l t * ‖x - y‖` for all `x, y` and a.e. `t ∈ (0, T)`. -/
def SatisfiesLipschitzLp {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (q : ℝ≥0∞) (T : ℝ) (f : X → ℝ → Y) : Prop :=
  ∃ l : ℝ → ℝ, MemLp l q (volume.restrict (Ioo 0 T)) ∧
    ∀ x y : X, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f x t - f y t‖ ≤ l t * ‖x - y‖

/-- Definitional unfolding of `SatisfiesLipschitzLp`. -/
theorem satisfiesLipschitzLp_def {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (q : ℝ≥0∞) (T : ℝ) (f : X → ℝ → Y) :
    SatisfiesLipschitzLp q T f =
      (∃ l : ℝ → ℝ, MemLp l q (volume.restrict (Ioo 0 T)) ∧
        ∀ x y : X, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f x t - f y t‖ ≤ l t * ‖x - y‖) := by
  rfl

/-- Unfolding equivalence for `SatisfiesLipschitzLp`. -/
@[simp, grind =]
theorem satisfiesLipschitzLp_iff {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (q : ℝ≥0∞) (T : ℝ) (f : X → ℝ → Y) :
    SatisfiesLipschitzLp q T f ↔
      ∃ l : ℝ → ℝ, MemLp l q (volume.restrict (Ioo 0 T)) ∧
        ∀ x y : X, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f x t - f y t‖ ≤ l t * ‖x - y‖ :=
  Iff.rfl

/-- An **$L^p$-Carathéodory function** on `[0, T]` is a Carathéodory function satisfying $(C_p^*)$
and $(C_2)$ (i.e. `SatisfiesGrowthLp p T f` and `SatisfiesLipschitzLp 1 T f`). -/
def IsLpCaratheodory {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (p : ℝ≥0∞) (T : ℝ) (f : X → ℝ → Y) : Prop :=
  IsCaratheodory T f ∧ SatisfiesGrowthLp p T f ∧ SatisfiesLipschitzLp 1 T f

/-- Definitional unfolding of `IsLpCaratheodory`. -/
theorem isLpCaratheodory_def {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (p : ℝ≥0∞) (T : ℝ) (f : X → ℝ → Y) :
    IsLpCaratheodory p T f =
      (IsCaratheodory T f ∧ SatisfiesGrowthLp p T f ∧ SatisfiesLipschitzLp 1 T f) := by
  rfl

/-- Unfolding equivalence for `IsLpCaratheodory`. -/
@[simp, grind =]
theorem isLpCaratheodory_iff {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (p : ℝ≥0∞) (T : ℝ) (f : X → ℝ → Y) :
    IsLpCaratheodory p T f ↔
      IsCaratheodory T f ∧ SatisfiesGrowthLp p T f ∧ SatisfiesLipschitzLp 1 T f :=
  Iff.rfl

/-- `L^1`-Carathéodory coincides with Carathéodory satisfying $(C_1)$ and $(C_2)$ (using
`IntegrableOn` for the $L^1$ conditions). -/
theorem isLpCaratheodory_one_iff {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (T : ℝ) (f : X → ℝ → Y) :
    IsLpCaratheodory 1 T f ↔
      IsCaratheodory T f ∧
        (∃ γ : ℝ → ℝ, IntegrableOn γ (Ioo 0 T) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ x : X, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f x t‖ ≤ C * ‖x‖ + γ t) ∧
        (∃ l : ℝ → ℝ, IntegrableOn l (Ioo 0 T) ∧
          ∀ x y : X, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f x t - f y t‖ ≤ l t * ‖x - y‖) := by
  simp only [isLpCaratheodory_iff, satisfiesGrowthLp_iff, satisfiesLipschitzLp_iff,
    memLp_one_iff_integrable, IntegrableOn]

end Caratheodory

/-! ### Weak Caputo Derivative and Cauchy Problem Solutions -/

section CaputoAndSolutions

/-- Weak Caputo fractional derivative relation on `(0, T)`: `g` is an integrable weak derivative
of `t ↦ I_{0^+}^{1 - α}[f - f 0](t)` on `(0, T)` (using `unitalRiemannLiouvilleIntegral` so that
at `α = 1` it reduces to the weak derivative of `t ↦ f t - f 0`). -/
def HasWeakCaputoDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α T : ℝ) (f g : ℝ → E) : Prop :=
  TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
    (MeasureTheory.unitalRiemannLiouvilleIntegral (1 - α) 0 (fun s ↦ f s - f 0)) g 1 ∧
    IntegrableOn g (Ioo 0 T)

/-- Definitional unfolding of `HasWeakCaputoDeriv`. -/
theorem hasWeakCaputoDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α T : ℝ) (f g : ℝ → E) :
    HasWeakCaputoDeriv α T f g =
      (TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (MeasureTheory.unitalRiemannLiouvilleIntegral (1 - α) 0 (fun s ↦ f s - f 0)) g 1 ∧
        IntegrableOn g (Ioo 0 T)) := by
  rfl

/-- Unfolding equivalence for `HasWeakCaputoDeriv`. -/
@[simp, grind =]
theorem hasWeakCaputoDeriv_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α T : ℝ) (f g : ℝ → E) :
    HasWeakCaputoDeriv α T f g ↔
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (MeasureTheory.unitalRiemannLiouvilleIntegral (1 - α) 0 (fun s ↦ f s - f 0)) g 1 ∧
        IntegrableOn g (Ioo 0 T) :=
  Iff.rfl

/-- The codomain of a weak Caputo derivative is complete. -/
theorem HasWeakCaputoDeriv.completeSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T : ℝ} {f g : ℝ → E} (h : HasWeakCaputoDeriv α T f g) : CompleteSpace E :=
  h.1.completeSpace

/-- Pointwise representative of the weak Caputo fractional derivative of order `α`:
`t ↦ deriv (unitalRiemannLiouvilleIntegral (1 - α) 0 (fun s ↦ f s - f 0)) t`. -/
noncomputable def weakCaputoDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  deriv (MeasureTheory.unitalRiemannLiouvilleIntegral (1 - α) 0 (fun s ↦ f s - f 0)) t

/-- Definitional unfolding of `weakCaputoDeriv`. -/
theorem weakCaputoDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (f : ℝ → E) (t : ℝ) :
    weakCaputoDeriv α f t =
      deriv (MeasureTheory.unitalRiemannLiouvilleIntegral (1 - α) 0 (fun s ↦ f s - f 0)) t := by
  rfl

/-- Two weak Caputo derivatives of the same function agree almost everywhere on `(0, T)`. -/
theorem HasWeakCaputoDeriv.ae_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T : ℝ} {f g₁ g₂ : ℝ → E}
    (h₁ : HasWeakCaputoDeriv α T f g₁) (h₂ : HasWeakCaputoDeriv α T f g₂) :
    g₁ =ᵐ[volume.restrict (Ioo 0 T)] g₂ :=
  h₁.1.ae_eq h₂.1

/-- For `α ∈ (0, 1]` and `f` continuous on `[0, T]`, any weak Caputo derivative `g` equals
`weakCaputoDeriv α f` almost everywhere on `(0, T)`. -/
theorem HasWeakCaputoDeriv.ae_eq_weakCaputoDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α T : ℝ} {f g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (hg : HasWeakCaputoDeriv α T f g) :
    g =ᵐ[volume.restrict (Ioo 0 T)] weakCaputoDeriv α f := by
  let u : ℝ → E :=
    MeasureTheory.unitalRiemannLiouvilleIntegral (1 - α) 0 (fun s ↦ f s - f 0)
  have hu_cont : ContinuousOn u (Ioo 0 T) := by
    rcases eq_or_lt_of_le hα1 with rfl | hlt
    · simp only [u, sub_self, MeasureTheory.unitalRiemannLiouvilleIntegral_zero_order_fun]
      exact (hf.sub continuousOn_const).mono Ioo_subset_Icc_self
    · have hu_eq : u = MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ f s - f 0) := by
        ext x
        exact MeasureTheory.unitalRiemannLiouvilleIntegral_of_pos (sub_pos.mpr hlt) 0 _ x
      rw [hu_eq]
      exact (MeasureTheory.continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hlt) hT
        (hf.sub continuousOn_const)).mono Ioo_subset_Icc_self
  have hderiv := hg.1.ae_hasDerivAt hu_cont EventuallyEq.rfl hT
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hderiv] with t htmem ht
  rw [weakCaputoDeriv_def]
  exact (ht (uIoc_of_le hT ▸ Ioo_subset_Ioc_self htmem)).deriv.symm

/-- Classical Carathéodory solution on `[0, T]` to `u'(t) = f(u(t), t)` a.e., `u(0) = ξ`. -/
def IsClassicalCaratheodorySolution {n : ℕ} (T : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  AbsolutelyContinuousOnInterval φ 0 T ∧ φ 0 = ξ ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt φ (f (φ t) t) t

/-- Definitional unfolding of `IsClassicalCaratheodorySolution`. -/
theorem isClassicalCaratheodorySolution_def {n : ℕ} (T : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsClassicalCaratheodorySolution T f ξ φ =
      (AbsolutelyContinuousOnInterval φ 0 T ∧ φ 0 = ξ ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt φ (f (φ t) t) t) := by
  rfl

/-- Unfolding equivalence for `IsClassicalCaratheodorySolution`. -/
@[simp, grind =]
theorem isClassicalCaratheodorySolution_iff {n : ℕ} (T : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsClassicalCaratheodorySolution T f ξ φ ↔
      AbsolutelyContinuousOnInterval φ 0 T ∧ φ 0 = ξ ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt φ (f (φ t) t) t :=
  Iff.rfl

/-- Solution `φ : [0, T] → ℝ^n` to the multi-order Caputo fractional Cauchy problem with
orders `{α_j}_{j=1}^n ⊂ (0, 1]`, integrability exponent `p`, and initial value `ξ`. -/
def IsFractionalCauchySolution {n : ℕ} (T : ℝ) (α : Fin n → ℝ) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn φ (Icc 0 T) ∧ φ 0 = ξ ∧
    ∃ g : ℝ → EuclideanSpace ℝ (Fin n),
      MemLp g p (volume.restrict (Ioo 0 T)) ∧
      (∀ j : Fin n, HasWeakCaputoDeriv (α j) T (fun t ↦ φ t j) (fun t ↦ g t j)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), g t = f (φ t) t)

/-- Definitional unfolding of `IsFractionalCauchySolution`. -/
theorem isFractionalCauchySolution_def {n : ℕ} (T : ℝ) (α : Fin n → ℝ) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsFractionalCauchySolution T α p f ξ φ =
      (ContinuousOn φ (Icc 0 T) ∧ φ 0 = ξ ∧
        ∃ g : ℝ → EuclideanSpace ℝ (Fin n),
          MemLp g p (volume.restrict (Ioo 0 T)) ∧
          (∀ j : Fin n, HasWeakCaputoDeriv (α j) T (fun t ↦ φ t j) (fun t ↦ g t j)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo 0 T), g t = f (φ t) t)) := by
  rfl

/-- Unfolding equivalence for `IsFractionalCauchySolution`. -/
@[simp, grind =]
theorem isFractionalCauchySolution_iff {n : ℕ} (T : ℝ) (α : Fin n → ℝ) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsFractionalCauchySolution T α p f ξ φ ↔
      ContinuousOn φ (Icc 0 T) ∧ φ 0 = ξ ∧
        ∃ g : ℝ → EuclideanSpace ℝ (Fin n),
          MemLp g p (volume.restrict (Ioo 0 T)) ∧
          (∀ j : Fin n, HasWeakCaputoDeriv (α j) T (fun t ↦ φ t j) (fun t ↦ g t j)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo 0 T), g t = f (φ t) t) :=
  Iff.rfl

end CaputoAndSolutions

/-! ### Nemytskii, Volterra, and Iterated Weighted Riemann–Liouville Operators -/

section Operators

/-- The Nemytskii (superposition) operator `𝒩_f(u)(t) = f(u(t), t)`. -/
def nemytskii {X Y : Type*} (f : X → ℝ → Y) (u : ℝ → X) (t : ℝ) : Y :=
  f (u t) t

/-- Definitional unfolding of `nemytskii`. -/
theorem nemytskii_def {X Y : Type*} (f : X → ℝ → Y) (u : ℝ → X) (t : ℝ) :
    nemytskii f u t = f (u t) t := by
  rfl

/-- Pointwise evaluation of `nemytskii`. -/
@[simp, grind =]
theorem nemytskii_apply {X Y : Type*} (f : X → ℝ → Y) (u : ℝ → X) (t : ℝ) :
    nemytskii f u t = f (u t) t := by
  rfl

/-- The Volterra integral operator `𝒯(φ)` whose `j`-th coordinate is
`ξ j + I_{0^+}^{α j} (t ↦ f (φ t) t j)`. -/
noncomputable def volterraOperator {n : ℕ} (α : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦
    ξ j + MeasureTheory.riemannLiouvilleIntegral (α j) 0 (fun s ↦ f (φ s) s j) t

/-- Definitional unfolding of `volterraOperator`. -/
theorem volterraOperator_def {n : ℕ} (α : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    volterraOperator α f ξ φ t =
      WithLp.toLp 2 fun j ↦
        ξ j + MeasureTheory.riemannLiouvilleIntegral (α j) 0 (fun s ↦ f (φ s) s j) t := by
  rfl

/-- Coordinate evaluation of `volterraOperator`. -/
@[simp, grind =]
theorem volterraOperator_apply {n : ℕ} (α : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) (j : Fin n) :
    volterraOperator α f ξ φ t j =
      ξ j + MeasureTheory.riemannLiouvilleIntegral (α j) 0 (fun s ↦ f (φ s) s j) t := by
  rfl

/-- At `t = 0`, `volterraOperator` evaluates to `ξ`. -/
@[simp]
theorem volterraOperator_zero {n : ℕ} (α : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)) :
    volterraOperator α f ξ φ 0 = ξ := by
  ext j
  simp

/-- Iterated weighted Riemann–Liouville operator `S_k` defined recursively by `S_0 = 1` and
`S_{k+1}(t) = I_{0^+}^ρ (s ↦ g s * S_k s) t`. For `k ≥ 1`, `S_k` is the `k`-fold application
`J^ρ (g · J^ρ (g · ⋯ J^ρ g))`. -/
noncomputable def iteratedWeightedRL (ρ : ℝ) (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | k + 1 => MeasureTheory.riemannLiouvilleIntegral ρ 0 (fun s ↦ g s * iteratedWeightedRL ρ g k s)

/-- Base case `k = 0` of `iteratedWeightedRL`. -/
@[simp, grind =]
theorem iteratedWeightedRL_zero (ρ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    iteratedWeightedRL ρ g 0 t = 1 := by
  rfl

/-- Successor formula for `iteratedWeightedRL`. -/
@[simp, grind =]
theorem iteratedWeightedRL_succ (ρ : ℝ) (g : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    iteratedWeightedRL ρ g (k + 1) t =
      MeasureTheory.riemannLiouvilleIntegral ρ 0
        (fun s ↦ g s * iteratedWeightedRL ρ g k s) t := by
  rfl

/-- At `k = 1`, `iteratedWeightedRL ρ g 1` is `riemannLiouvilleIntegral ρ 0 g`. -/
theorem iteratedWeightedRL_one (ρ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    iteratedWeightedRL ρ g 1 t = MeasureTheory.riemannLiouvilleIntegral ρ 0 g t := by
  simp [iteratedWeightedRL_succ]

/-- For `k ≥ 1` and `t ≤ 0`, `iteratedWeightedRL ρ g k t = 0`. -/
theorem iteratedWeightedRL_of_le (ρ : ℝ) (g : ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ≤ 0) :
    iteratedWeightedRL ρ g k t = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk) with ⟨m, rfl⟩
  rw [iteratedWeightedRL_succ, MeasureTheory.riemannLiouvilleIntegral_of_le ht]

end Operators

end Papers.arxiv_2505_24516
