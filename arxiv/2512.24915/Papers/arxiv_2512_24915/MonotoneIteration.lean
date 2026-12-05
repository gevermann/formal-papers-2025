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

public import Papers.arxiv_2512_24915.MaximumPrinciple

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact

/-!
# Lower and Upper Solutions and Monotone Iterative Sequences for the Melan Equation

This module establishes under standard Lean axioms the lower and upper solution framework,
shifted linearization operator, monotone iteration operator `Φ = G⁻¹ ∘ F`, order-sector invariance,
order-preserving monotonicity, and nested contracting intervals for the normalized nonlinear
nonlocal fourth-order Melan boundary value problem in `arXiv:2512.24915v1`.

## Main declarations

* `Papers.arxiv_2512_24915.IsMelanNormalizedSol`,
  `Papers.arxiv_2512_24915.IsLowerSol`,
  `Papers.arxiv_2512_24915.IsUpperSol`,
  `Papers.arxiv_2512_24915.InOrderSector`: strong `W^{4,1}[0, L]` Navier solutions, lower
  and upper solutions, and the `C²[0, L]` order sector `[α, β]`.
* `Papers.arxiv_2512_24915.melanRhsF`,
  `Papers.arxiv_2512_24915.melanShiftedF`,
  `Papers.arxiv_2512_24915.melanIterOp`,
  `Papers.arxiv_2512_24915.remark_4_1_isLessStiffSol_melanIterOp`,
  `Papers.arxiv_2512_24915.isMelanNormalizedSol_iff_fixedPt_melanIterOp`: shifted
  linearization `F`, monotone iteration operator `Φ = G⁻¹ ∘ F`, and fixed-point equivalence.
* `Papers.arxiv_2512_24915.melanIterOp_mapsTo_inOrderSector`,
  `Papers.arxiv_2512_24915.melanIterOp_monotone_on_inOrderSector`: order-sector invariance and
  order preservation of `Φ` on `[α, β]`.
* `Papers.arxiv_2512_24915.melanIterSeq`,
  `Papers.arxiv_2512_24915.melanLowerSeq`,
  `Papers.arxiv_2512_24915.melanUpperSeq`,
  `Papers.arxiv_2512_24915.melanIterSeq_mem_inOrderSector`,
  `Papers.arxiv_2512_24915.melanIterSeq_step_mono_of_le`,
  `Papers.arxiv_2512_24915.melanLowerUpperSeq_monotone`: iterative sequences and nested
  contracting intervals `[α_n, β_n] ⊆ [α, β]`.

## Source correspondence

* Jinxiang Wang, *Existence, uniqueness, and approximability of solutions to the classical Melan
  equation in suspension bridges*, `arXiv:2512.24915v1`, Section 4: equations `(4.1)`–`(4.17)`,
  Definition 4.1, Remark 4.1, and Remark 4.2.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_24915

/-! ### Section 1: Normalized Melan BVP, Lower/Upper Solutions, and Order Sector -/

section NormalizedBVPAndOrderSector

/-- Strong `W^{4,1}[0, L]` Navier solution predicate for the normalized classical Melan BVP
`(4.1), (1.2)`:
`w''''(x) - (a + b ∫₀^L w(t) dt) w''(x) + c ∫₀^L w(t) dt = p(x)` a.e. on `(0, L)`. -/
def IsMelanNormalizedSol (a b c L : ℝ) (p w : ℝ → ℝ) : Prop :=
  InDomainDK L w ∧ ∀ᵐ x ∂volume.restrict (Ioo 0 L),
    iteratedDerivWithin 4 w (Icc 0 L) x -
        (a + b * ∫ t in 0..L, w t) * iteratedDerivWithin 2 w (Icc 0 L) x +
      c * (∫ t in 0..L, w t) = p x

/-- Definitional unfolding of `IsMelanNormalizedSol`. -/
theorem isMelanNormalizedSol_def (a b c L : ℝ) (p w : ℝ → ℝ) :
    IsMelanNormalizedSol a b c L p w = (InDomainDK L w ∧ ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      iteratedDerivWithin 4 w (Icc 0 L) x -
          (a + b * ∫ t in 0..L, w t) * iteratedDerivWithin 2 w (Icc 0 L) x +
        c * (∫ t in 0..L, w t) = p x) := by
  rfl

/-- Logical characterization of `IsMelanNormalizedSol`. -/
@[simp, grind =]
theorem isMelanNormalizedSol_iff {a b c L : ℝ} {p w : ℝ → ℝ} :
    IsMelanNormalizedSol a b c L p w ↔ InDomainDK L w ∧ ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      iteratedDerivWithin 4 w (Icc 0 L) x -
          (a + b * ∫ t in 0..L, w t) * iteratedDerivWithin 2 w (Icc 0 L) x +
        c * (∫ t in 0..L, w t) = p x := by
  rfl

/-- Congruence of `IsMelanNormalizedSol` under `EqOn` on `[0, L]` (`0 < L`). -/
theorem IsMelanNormalizedSol.congr {a b c L : ℝ} (hL : 0 < L) {p w₁ w₂ : ℝ → ℝ}
    (hw : IsMelanNormalizedSol a b c L p w₁) (heq : EqOn w₁ w₂ (Icc 0 L)) :
    IsMelanNormalizedSol a b c L p w₂ := by
  obtain ⟨hw_dk, hw_ae⟩ := isMelanNormalizedSol_iff.mp hw
  refine isMelanNormalizedSol_iff.mpr ⟨hw_dk.congr hL.le heq, ?_⟩
  have hint : ∫ t in 0..L, w₁ t = ∫ t in 0..L, w₂ t :=
    intervalIntegral.integral_congr (by rw [uIcc_of_le hL.le]; exact heq)
  filter_upwards [hw_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
  have hxIcc : x ∈ Icc 0 L := Ioo_subset_Icc_self hxIoo
  rw [← iteratedDerivWithin_congr heq hxIcc, ← iteratedDerivWithin_congr heq hxIcc, ← hint, hx]

/-- Lower solution `α ∈ D(G) = InDomainDK L` for `(4.1), (1.2)` (Definition 4.1, `(4.2)`–`(4.3)`):
`α''''(x) - (a + b ∫₀^L α(t) dt) α''(x) + c ∫₀^L α(t) dt ≤ p(x)` a.e. on `(0, L)`. -/
def IsLowerSol (a b c L : ℝ) (p α : ℝ → ℝ) : Prop :=
  InDomainDK L α ∧ ∀ᵐ x ∂volume.restrict (Ioo 0 L),
    iteratedDerivWithin 4 α (Icc 0 L) x -
        (a + b * ∫ t in 0..L, α t) * iteratedDerivWithin 2 α (Icc 0 L) x +
      c * (∫ t in 0..L, α t) ≤ p x

/-- Definitional unfolding of `IsLowerSol`. -/
theorem isLowerSol_def (a b c L : ℝ) (p α : ℝ → ℝ) :
    IsLowerSol a b c L p α = (InDomainDK L α ∧ ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      iteratedDerivWithin 4 α (Icc 0 L) x -
          (a + b * ∫ t in 0..L, α t) * iteratedDerivWithin 2 α (Icc 0 L) x +
        c * (∫ t in 0..L, α t) ≤ p x) := by
  rfl

/-- Logical characterization of `IsLowerSol`. -/
@[simp, grind =]
theorem isLowerSol_iff {a b c L : ℝ} {p α : ℝ → ℝ} :
    IsLowerSol a b c L p α ↔ InDomainDK L α ∧ ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      iteratedDerivWithin 4 α (Icc 0 L) x -
          (a + b * ∫ t in 0..L, α t) * iteratedDerivWithin 2 α (Icc 0 L) x +
        c * (∫ t in 0..L, α t) ≤ p x := by
  rfl

/-- Upper solution `β ∈ D(G) = InDomainDK L` for `(4.1), (1.2)` (Definition 4.1):
`p(x) ≤ β''''(x) - (a + b ∫₀^L β(t) dt) β''(x) + c ∫₀^L β(t) dt` a.e. on `(0, L)`. -/
def IsUpperSol (a b c L : ℝ) (p β : ℝ → ℝ) : Prop :=
  InDomainDK L β ∧ ∀ᵐ x ∂volume.restrict (Ioo 0 L),
    p x ≤ iteratedDerivWithin 4 β (Icc 0 L) x -
        (a + b * ∫ t in 0..L, β t) * iteratedDerivWithin 2 β (Icc 0 L) x +
      c * (∫ t in 0..L, β t)

/-- Definitional unfolding of `IsUpperSol`. -/
theorem isUpperSol_def (a b c L : ℝ) (p β : ℝ → ℝ) :
    IsUpperSol a b c L p β = (InDomainDK L β ∧ ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      p x ≤ iteratedDerivWithin 4 β (Icc 0 L) x -
          (a + b * ∫ t in 0..L, β t) * iteratedDerivWithin 2 β (Icc 0 L) x +
        c * (∫ t in 0..L, β t)) := by
  rfl

/-- Logical characterization of `IsUpperSol`. -/
@[simp, grind =]
theorem isUpperSol_iff {a b c L : ℝ} {p β : ℝ → ℝ} :
    IsUpperSol a b c L p β ↔ InDomainDK L β ∧ ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      p x ≤ iteratedDerivWithin 4 β (Icc 0 L) x -
          (a + b * ∫ t in 0..L, β t) * iteratedDerivWithin 2 β (Icc 0 L) x +
        c * (∫ t in 0..L, β t) := by
  rfl

/-- Every normalized Melan solution is a lower solution. -/
theorem IsLowerSol.of_isMelanNormalizedSol {a b c L : ℝ} {p w : ℝ → ℝ}
    (hw : IsMelanNormalizedSol a b c L p w) : IsLowerSol a b c L p w := by
  obtain ⟨hw_dk, hw_ae⟩ := isMelanNormalizedSol_iff.mp hw
  refine isLowerSol_iff.mpr ⟨hw_dk, ?_⟩
  filter_upwards [hw_ae] with x hx
  exact hx.le

/-- Every normalized Melan solution is an upper solution. -/
theorem IsUpperSol.of_isMelanNormalizedSol {a b c L : ℝ} {p w : ℝ → ℝ}
    (hw : IsMelanNormalizedSol a b c L p w) : IsUpperSol a b c L p w := by
  obtain ⟨hw_dk, hw_ae⟩ := isMelanNormalizedSol_iff.mp hw
  refine isUpperSol_iff.mpr ⟨hw_dk, ?_⟩
  filter_upwards [hw_ae] with x hx
  exact hx.ge

/-- Under `p ≥ 0` a.e. on `(0, L)`, the zero function `0` is a lower solution for `(4.1), (1.2)`. -/
theorem isLowerSol_zero {a b c L : ℝ} {p : ℝ → ℝ}
    (hp_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ p x) :
    IsLowerSol a b c L p (fun _ ↦ 0) := by
  refine isLowerSol_iff.mpr ⟨InDomainDK.zero L, ?_⟩
  filter_upwards [hp_nn] with x hx
  simpa using hx

/-- Order sector `[α, β] = {u ∈ C²[0, L] : α ≤ u ≤ β, β'' ≤ u'' ≤ α'' on [0, L]}`. -/
def InOrderSector (L : ℝ) (α β u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Icc 0 L) ∧ ∀ x ∈ Icc 0 L,
    α x ≤ u x ∧ u x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 u (Icc 0 L) x ∧
      iteratedDerivWithin 2 u (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x

/-- Definitional unfolding of `InOrderSector`. -/
theorem inOrderSector_def (L : ℝ) (α β u : ℝ → ℝ) :
    InOrderSector L α β u = (ContDiffOn ℝ 2 u (Icc 0 L) ∧ ∀ x ∈ Icc 0 L,
      α x ≤ u x ∧ u x ≤ β x ∧
        iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 u (Icc 0 L) x ∧
        iteratedDerivWithin 2 u (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x) := by
  rfl

/-- Logical characterization of `InOrderSector`. -/
@[simp, grind =]
theorem inOrderSector_iff {L : ℝ} {α β u : ℝ → ℝ} :
    InOrderSector L α β u ↔ ContDiffOn ℝ 2 u (Icc 0 L) ∧ ∀ x ∈ Icc 0 L,
      α x ≤ u x ∧ u x ≤ β x ∧
        iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 u (Icc 0 L) x ∧
        iteratedDerivWithin 2 u (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x := by
  rfl

/-- Congruence of `InOrderSector L α β` under `EqOn` on `[0, L]`. -/
theorem InOrderSector.congr {L : ℝ} {α β u₁ u₂ : ℝ → ℝ}
    (hu : InOrderSector L α β u₁) (heq : EqOn u₁ u₂ (Icc 0 L)) :
    InOrderSector L α β u₂ := by
  obtain ⟨hu_c2, hu_bd⟩ := inOrderSector_iff.mp hu
  refine inOrderSector_iff.mpr ⟨hu_c2.congr heq.symm, fun x hx ↦ ?_⟩
  have hx' := hu_bd x hx
  rw [← heq hx, ← iteratedDerivWithin_congr heq hx]
  exact hx'

/-- Left endpoint `α ∈ [α, β]` whenever `α ∈ C²[0, L]` and `(α, β)` is ordered on `[0, L]`. -/
theorem inOrderSector_left {L : ℝ} {α β : ℝ → ℝ} (hα : ContDiffOn ℝ 2 α (Icc 0 L))
    (hord : ∀ x ∈ Icc 0 L, α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x) :
    InOrderSector L α β α :=
  inOrderSector_iff.mpr ⟨hα, fun x hx ↦ ⟨le_rfl, (hord x hx).1, (hord x hx).2, le_rfl⟩⟩

/-- Right endpoint `β ∈ [α, β]` whenever `β ∈ C²[0, L]` and `(α, β)` is ordered on `[0, L]`. -/
theorem inOrderSector_right {L : ℝ} {α β : ℝ → ℝ} (hβ : ContDiffOn ℝ 2 β (Icc 0 L))
    (hord : ∀ x ∈ Icc 0 L, α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x) :
    InOrderSector L α β β :=
  inOrderSector_iff.mpr ⟨hβ, fun x hx ↦ ⟨(hord x hx).1, le_rfl, le_rfl, (hord x hx).2⟩⟩

end NormalizedBVPAndOrderSector

/-! ### Section 2: Nonlinear RHS `(4.4)`, Shifted Operator `(4.9)`, and Remark 4.1 -/

section IterationOperator

/-- Nonlinear right-hand side `(4.4)`:
`f(x, ∫₀^L u, u''(x)) = p(x) + a u''(x) + b u''(x) ∫₀^L u - c ∫₀^L u`. -/
def melanRhsF (a b c L : ℝ) (p u : ℝ → ℝ) (x : ℝ) : ℝ :=
  p x + a * iteratedDerivWithin 2 u (Icc 0 L) x +
    b * iteratedDerivWithin 2 u (Icc 0 L) x * (∫ t in 0..L, u t) - c * (∫ t in 0..L, u t)

/-- Definitional unfolding of `melanRhsF`. -/
theorem melanRhsF_def (a b c L : ℝ) (p u : ℝ → ℝ) :
    melanRhsF a b c L p u = fun x ↦
      p x + a * iteratedDerivWithin 2 u (Icc 0 L) x +
        b * iteratedDerivWithin 2 u (Icc 0 L) x * (∫ t in 0..L, u t) - c * (∫ t in 0..L, u t) := by
  rfl

/-- Pointwise evaluation of `melanRhsF`. -/
@[simp, grind =]
theorem melanRhsF_apply (a b c L : ℝ) (p u : ℝ → ℝ) (x : ℝ) :
    melanRhsF a b c L p u x =
      p x + a * iteratedDerivWithin 2 u (Icc 0 L) x +
        b * iteratedDerivWithin 2 u (Icc 0 L) x * (∫ t in 0..L, u t) - c * (∫ t in 0..L, u t) := by
  rfl

/-- Shifted nonlinear operator `(4.9)`:
`F(u)(x) = f(x, ∫₀^L u, u''(x)) - M u''(x) + N ∫₀^L u`. -/
def melanShiftedF (a b c M N L : ℝ) (p u : ℝ → ℝ) (x : ℝ) : ℝ :=
  melanRhsF a b c L p u x - M * iteratedDerivWithin 2 u (Icc 0 L) x + N * (∫ t in 0..L, u t)

/-- Definitional unfolding of `melanShiftedF`. -/
theorem melanShiftedF_def (a b c M N L : ℝ) (p u : ℝ → ℝ) :
    melanShiftedF a b c M N L p u = fun x ↦
      melanRhsF a b c L p u x - M * iteratedDerivWithin 2 u (Icc 0 L) x +
        N * (∫ t in 0..L, u t) := by
  rfl

/-- Pointwise evaluation of `melanShiftedF`. -/
@[simp, grind =]
theorem melanShiftedF_apply (a b c M N L : ℝ) (p u : ℝ → ℝ) (x : ℝ) :
    melanShiftedF a b c M N L p u x =
      melanRhsF a b c L p u x - M * iteratedDerivWithin 2 u (Icc 0 L) x +
        N * (∫ t in 0..L, u t) := by
  rfl

/-- Monotone iteration operator `Φ u = G⁻¹ (F u)` via `lessStiffAnalyticSol`. -/
noncomputable def melanIterOp (a b c M N L : ℝ) (p u : ℝ → ℝ) (x : ℝ) : ℝ :=
  lessStiffAnalyticSol M N L (melanShiftedF a b c M N L p u) x

/-- Definitional unfolding of `melanIterOp`. -/
theorem melanIterOp_def (a b c M N L : ℝ) (p u : ℝ → ℝ) :
    melanIterOp a b c M N L p u =
      lessStiffAnalyticSol M N L (melanShiftedF a b c M N L p u) := by
  rfl

/-- Pointwise evaluation of `melanIterOp`. -/
@[simp, grind =]
theorem melanIterOp_apply (a b c M N L : ℝ) (p u : ℝ → ℝ) (x : ℝ) :
    melanIterOp a b c M N L p u x =
      lessStiffAnalyticSol M N L (melanShiftedF a b c M N L p u) x := by
  rfl

private lemma one_add_mul_melanZeta_pos_of_nonneg {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hN0 : 0 ≤ N) : 0 < 1 + N * melanZeta M L :=
  by linarith [mul_nonneg hN0 (melanZeta_pos hM hL).le]

/-- For `0 < L`, `p ∈ L¹[0, L]`, and `u ∈ C²[0, L]`, `melanShiftedF` is integrable on `[0, L]`. -/
theorem integrableOn_melanShiftedF {a b c M N L : ℝ} (hL : 0 < L) {p u : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) (hu : ContDiffOn ℝ 2 u (Icc 0 L)) :
    IntegrableOn (melanShiftedF a b c M N L p u) (Icc 0 L) := by
  have hd2_cont : ContinuousOn (iteratedDerivWithin 2 u (Icc 0 L)) (Icc 0 L) :=
    hu.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)
  set I : ℝ := ∫ t in 0..L, u t
  have hlin_cont : ContinuousOn
      (fun x ↦ (a + b * I - M) * iteratedDerivWithin 2 u (Icc 0 L) x + (N - c) * I) (Icc 0 L) :=
    (continuousOn_const.mul hd2_cont).add continuousOn_const
  refine (hp.add hlin_cont.integrableOn_Icc).congr_fun (fun x _ ↦ ?_) measurableSet_Icc
  simp only [Pi.add_apply, melanShiftedF_apply, melanRhsF_apply, I]
  ring

/-- For `0 < M`, `0 < L`, `p ∈ L¹[0, L]`, and `u ∈ C²[0, L]`, `Φ u` lies in `InDomainDK L`. -/
theorem melanIterOp_inDomainDK {a b c M N L : ℝ} (hM : 0 < M) (hL : 0 < L) {p u : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) (hu : ContDiffOn ℝ 2 u (Icc 0 L)) :
    InDomainDK L (melanIterOp a b c M N L p u) :=
  lessStiffAnalyticSol_inDomainDK hM hL (integrableOn_melanShiftedF hL hp hu)

/-- **Remark 4.1**: `y = Φ u` solves the linearized nonlocal BVP `G y = F(u)` on `(0, L)` with
Navier boundary conditions (`(4.7)`). -/
theorem remark_4_1_isLessStiffSol_melanIterOp {a b c M N L : ℝ} (hM : 0 < M) (hN0 : 0 ≤ N)
    (hL : 0 < L) {p u : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hu : ContDiffOn ℝ 2 u (Icc 0 L)) :
    IsLessStiffSol M N L (melanShiftedF a b c M N L p u) (melanIterOp a b c M N L p u) :=
  isLessStiffSol_lessStiffAnalyticSol hM hL
    (one_add_mul_melanZeta_pos_of_nonneg hM hL hN0).ne'
    (integrableOn_melanShiftedF hL hp hu)

/-- Congruence of `melanIterOp` under `EqOn` on `[0, L]` (`0 < L`). -/
theorem melanIterOp_congr {a b c M N L : ℝ} (hL : 0 < L) {p u₁ u₂ : ℝ → ℝ}
    (heq : EqOn u₁ u₂ (Icc 0 L)) (x : ℝ) :
    melanIterOp a b c M N L p u₁ x = melanIterOp a b c M N L p u₂ x := by
  have hint : ∫ t in 0..L, u₁ t = ∫ t in 0..L, u₂ t :=
    intervalIntegral.integral_congr (by rw [uIcc_of_le hL.le]; exact heq)
  refine lessStiffAnalyticSol_congr_ae hL ?_ x
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hsIcc : s ∈ Icc 0 L := Ioo_subset_Icc_self hs
  rw [melanShiftedF_apply, melanRhsF_apply, melanShiftedF_apply, melanRhsF_apply,
    iteratedDerivWithin_congr heq hsIcc, hint]

/-- Fixed-point equivalence: `w` is a strong `W^{4,1}[0, L]` solution of `(4.1), (1.2)` if and
only if `w ∈ C²[0, L]` and `Φ w = w` on `[0, L]`. -/
theorem isMelanNormalizedSol_iff_fixedPt_melanIterOp {a b c M N L : ℝ}
    (hM : 0 < M) (hN0 : 0 ≤ N) (hL : 0 < L) {p w : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L)) :
    IsMelanNormalizedSol a b c L p w ↔
      ContDiffOn ℝ 2 w (Icc 0 L) ∧ EqOn (melanIterOp a b c M N L p w) w (Icc 0 L) := by
  have hden : 1 + N * melanZeta M L ≠ 0 :=
    (one_add_mul_melanZeta_pos_of_nonneg hM hL hN0).ne'
  constructor
  · intro hw
    obtain ⟨hw_dk, hw_ae⟩ := isMelanNormalizedSol_iff.mp hw
    have hw_c2 : ContDiffOn ℝ 2 w (Icc 0 L) := (inDomainDK_iff.mp hw_dk).1.contDiffOn_two
    have hw_sol : IsLessStiffSol M N L (melanShiftedF a b c M N L p w) w := by
      refine isLessStiffSol_iff.mpr ⟨hw_dk, ?_⟩
      filter_upwards [hw_ae] with x hx
      rw [opG_apply, melanShiftedF_apply, melanRhsF_apply, ← hx]
      ring
    have heq := eqOn_lessStiffAnalyticSol_of_isLessStiffSol hM hL hden
      (integrableOn_melanShiftedF hL hp hw_c2) hw_sol
    exact ⟨hw_c2, fun x hx ↦ (heq hx).symm⟩
  · rintro ⟨hw_c2, heq⟩
    have hsol := remark_4_1_isLessStiffSol_melanIterOp (a := a) (b := b) (c := c) hM hN0 hL hp hw_c2
    obtain ⟨hw_dk, hw_ae⟩ := isLessStiffSol_iff.mp (hsol.congr hL heq)
    refine isMelanNormalizedSol_iff.mpr ⟨hw_dk, ?_⟩
    filter_upwards [hw_ae] with x hx
    rw [opG_apply, melanShiftedF_apply, melanRhsF_apply] at hx
    linarith [hx]

end IterationOperator

/-! ### Section 3: Order-Sector Invariance `(4.10)` and Monotonicity `(4.14)` -/

section OrderSectorAndMonotonicity

/-- On `[0, L]` (`0 < L`), `sInf (β'' '' [0, L]) ≤ β''(x)` for `β ∈ C²[0, L]`. -/
theorem sInf_deriv2_le {L : ℝ} (hL : 0 < L) {β : ℝ → ℝ} (hβ : ContDiffOn ℝ 2 β (Icc 0 L))
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤
      iteratedDerivWithin 2 β (Icc 0 L) x := by
  have hcont : ContinuousOn (iteratedDerivWithin 2 β (Icc 0 L)) (Icc 0 L) :=
    hβ.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)
  have hbdd : BddBelow (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddBelow
  exact csInf_le hbdd ⟨x, hx, rfl⟩

/-- Almost-everywhere linearity of `opG M N L` on differences between
`lessStiffAnalyticSol M N L f` and any `w ∈ InDomainDK L`. -/
theorem opG_sol_sub_eq_ae {M N L : ℝ} (hM : 0 < M) (hN0 : 0 ≤ N) (hL : 0 < L)
    {f w : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 L)) (hw : InDomainDK L w) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      opG M N L (fun t ↦ lessStiffAnalyticSol M N L f t - w t) x =
        f x - opG M N L w x ∧
      opG M N L (fun t ↦ w t - lessStiffAnalyticSol M N L f t) x =
        opG M N L w x - f x := by
  have hsol := isLessStiffSol_lessStiffAnalyticSol hM hL
    (one_add_mul_melanZeta_pos_of_nonneg hM hL hN0).ne' hf
  obtain ⟨hs_dk, hs_ae⟩ := isLessStiffSol_iff.mp hsol
  have hs_c2 := (inDomainDK_iff.mp hs_dk).1.contDiffOn_two
  have hw_c2 := (inDomainDK_iff.mp hw).1.contDiffOn_two
  have hs_c3 := (memW41Icc_iff.mp (inDomainDK_iff.mp hs_dk).1).1
  have hw_c3 := (memW41Icc_iff.mp (inDomainDK_iff.mp hw).1).1
  have hs_ii : IntervalIntegrable (lessStiffAnalyticSol M N L f) volume 0 L :=
    hs_c2.continuousOn.intervalIntegrable_of_Icc hL.le
  have hw_ii : IntervalIntegrable w volume 0 L :=
    hw_c2.continuousOn.intervalIntegrable_of_Icc hL.le
  have hd3_s : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      DifferentiableAt ℝ (iteratedDerivWithin 3 (lessStiffAnalyticSol M N L f) (Icc 0 L)) x := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(memW41Icc_iff.mp (inDomainDK_iff.mp hs_dk).1).2.ae_differentiableAt]
      with x hx hxIoo
    exact hx (uIcc_of_le hL.le ▸ Ioo_subset_Icc_self hxIoo)
  have hd3_w : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      DifferentiableAt ℝ (iteratedDerivWithin 3 w (Icc 0 L)) x := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(memW41Icc_iff.mp (inDomainDK_iff.mp hw).1).2.ae_differentiableAt]
      with x hx hxIoo
    exact hx (uIcc_of_le hL.le ▸ Ioo_subset_Icc_self hxIoo)
  filter_upwards [hs_ae, hd3_s, hd3_w, ae_restrict_mem measurableSet_Ioo]
    with x hxs hds hdw hxIoo
  have hxIcc : x ∈ Icc 0 L := Ioo_subset_Icc_self hxIoo
  have hnhds : Icc 0 L ∈ 𝓝 x := Icc_mem_nhds hxIoo.1 hxIoo.2
  have hloc1 : iteratedDerivWithin 3 (fun t ↦ lessStiffAnalyticSol M N L f t - w t) (Icc 0 L)
      =ᶠ[𝓝 x] fun t ↦ iteratedDerivWithin 3 (lessStiffAnalyticSol M N L f) (Icc 0 L) t -
        iteratedDerivWithin 3 w (Icc 0 L) t := by
    filter_upwards [hnhds] with t ht; exact iteratedDerivWithin_sub_Icc hL hs_c3 hw_c3 ht
  have hloc2 : iteratedDerivWithin 3 (fun t ↦ w t - lessStiffAnalyticSol M N L f t) (Icc 0 L)
      =ᶠ[𝓝 x] fun t ↦ iteratedDerivWithin 3 w (Icc 0 L) t -
        iteratedDerivWithin 3 (lessStiffAnalyticSol M N L f) (Icc 0 L) t := by
    filter_upwards [hnhds] with t ht; exact iteratedDerivWithin_sub_Icc hL hw_c3 hs_c3 ht
  have hd4_1 : iteratedDerivWithin 4 (fun t ↦ lessStiffAnalyticSol M N L f t - w t) (Icc 0 L) x =
      iteratedDerivWithin 4 (lessStiffAnalyticSol M N L f) (Icc 0 L) x -
        iteratedDerivWithin 4 w (Icc 0 L) x := by
    rw [iteratedDerivWithin_succ (n := 3), derivWithin_of_mem_nhds hnhds, hloc1.deriv_eq,
      (hds.hasDerivAt.fun_sub hdw.hasDerivAt).deriv, ← derivWithin_of_mem_nhds hnhds,
      ← derivWithin_of_mem_nhds hnhds, ← iteratedDerivWithin_succ (n := 3),
      ← iteratedDerivWithin_succ (n := 3)]
  have hd4_2 : iteratedDerivWithin 4 (fun t ↦ w t - lessStiffAnalyticSol M N L f t) (Icc 0 L) x =
      iteratedDerivWithin 4 w (Icc 0 L) x -
        iteratedDerivWithin 4 (lessStiffAnalyticSol M N L f) (Icc 0 L) x := by
    rw [iteratedDerivWithin_succ (n := 3), derivWithin_of_mem_nhds hnhds, hloc2.deriv_eq,
      (hdw.hasDerivAt.fun_sub hds.hasDerivAt).deriv, ← derivWithin_of_mem_nhds hnhds,
      ← derivWithin_of_mem_nhds hnhds, ← iteratedDerivWithin_succ (n := 3),
      ← iteratedDerivWithin_succ (n := 3)]
  have hint1 := intervalIntegral.integral_sub hs_ii hw_ii
  have hint2 := intervalIntegral.integral_sub hw_ii hs_ii
  rw [opG_apply] at hxs
  refine ⟨?_, ?_⟩
  · rw [opG_apply, hd4_1, iteratedDerivWithin_sub_Icc hL hs_c2 hw_c2 hxIcc, hint1, opG_apply]
    linarith [hxs]
  · rw [opG_apply, hd4_2, iteratedDerivWithin_sub_Icc hL hw_c2 hs_c2 hxIcc, hint2, opG_apply]
    linarith [hxs]

/-- Nonnegativity of `melanShiftedF u₁ - melanShiftedF u₂` on `[0, L]` for ordered pairs
`u₂ ≤ u₁`, `u₁'' ≤ u₂''` bounded above by `β` and below in curvature by `β''`. -/
theorem melanShiftedF_diff_nonneg_ae {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    {p β u₁ u₂ : ℝ → ℝ} (hβ_c2 : ContDiffOn ℝ 2 β (Icc 0 L))
    (hu₁ : ContDiffOn ℝ 2 u₁ (Icc 0 L)) (hu₂ : ContDiffOn ℝ 2 u₂ (Icc 0 L))
    (hord₁ : ∀ x ∈ Icc 0 L, u₁ x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 u₁ (Icc 0 L) x)
    (hord₂ : ∀ x ∈ Icc 0 L, u₂ x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 u₂ (Icc 0 L) x)
    (hle : ∀ x ∈ Icc 0 L, u₂ x ≤ u₁ x ∧
      iteratedDerivWithin 2 u₁ (Icc 0 L) x ≤ iteratedDerivWithin 2 u₂ (Icc 0 L) x)
    (hM_bd : a + b * (∫ t in 0..L, β t) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N) :
    ∀ x ∈ Icc 0 L, 0 ≤ melanShiftedF a b c M N L p u₁ x - melanShiftedF a b c M N L p u₂ x := by
  intro x hx
  have hI_u₁_le_β : ∫ t in 0..L, u₁ t ≤ ∫ t in 0..L, β t :=
    intervalIntegral.integral_mono_on hL.le (hu₁.continuousOn.intervalIntegrable_of_Icc hL.le)
      (hβ_c2.continuousOn.intervalIntegrable_of_Icc hL.le) fun t ht ↦ (hord₁ t ht).1
  have hI_diff_nn : 0 ≤ ∫ t in 0..L, (u₁ t - u₂ t) :=
    intervalIntegral.integral_nonneg hL.le fun t ht ↦ sub_nonneg.mpr (hle t ht).1
  have hI_sub : (∫ t in 0..L, u₁ t) - (∫ t in 0..L, u₂ t) = ∫ t in 0..L, (u₁ t - u₂ t) :=
    (intervalIntegral.integral_sub (hu₁.continuousOn.intervalIntegrable_of_Icc hL.le)
      (hu₂.continuousOn.intervalIntegrable_of_Icc hL.le)).symm
  have hd2_diff_nn : 0 ≤ iteratedDerivWithin 2 u₂ (Icc 0 L) x -
      iteratedDerivWithin 2 u₁ (Icc 0 L) x := sub_nonneg.mpr (hle x hx).2
  have hM_term : 0 ≤ (M - (a + b * ∫ t in 0..L, u₁ t)) *
      (iteratedDerivWithin 2 u₂ (Icc 0 L) x - iteratedDerivWithin 2 u₁ (Icc 0 L) x) := by
    have hc1 : 0 ≤ M - (a + b * ∫ t in 0..L, u₁ t) := by
      linarith [mul_le_mul_of_nonneg_left hI_u₁_le_β hb]
    exact mul_nonneg hc1 hd2_diff_nn
  have hN_term : 0 ≤ (N - (c - b * iteratedDerivWithin 2 u₂ (Icc 0 L) x)) *
      (∫ t in 0..L, (u₁ t - u₂ t)) := by
    have hsinf := (sInf_deriv2_le hL hβ_c2 hx).trans (hord₂ x hx).2
    have hc2 : 0 ≤ N - (c - b * iteratedDerivWithin 2 u₂ (Icc 0 L) x) := by
      nlinarith [mul_le_mul_of_nonneg_left hsinf hb]
    exact mul_nonneg hc2 hI_diff_nn
  have hdiff_id : melanShiftedF a b c M N L p u₁ x - melanShiftedF a b c M N L p u₂ x =
      (M - (a + b * ∫ t in 0..L, u₁ t)) *
          (iteratedDerivWithin 2 u₂ (Icc 0 L) x - iteratedDerivWithin 2 u₁ (Icc 0 L) x) +
        (N - (c - b * iteratedDerivWithin 2 u₂ (Icc 0 L) x)) *
          ((∫ t in 0..L, u₁ t) - (∫ t in 0..L, u₂ t)) := by
    rw [melanShiftedF_apply, melanRhsF_apply, melanShiftedF_apply, melanRhsF_apply]; ring
  rw [hdiff_id, hI_sub]
  exact add_nonneg hM_term hN_term

/-- **Order-sector invariance `(4.10)`**: under `(4.6)` and the maximum-principle bound
`0 < N ≤ (4 M / L³) σ(√M L)`, `Φ = melanIterOp` maps `[α, β]` into `[α, β]`. -/
theorem melanIterOp_mapsTo_inOrderSector {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β u : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hu : InOrderSector L α β u) :
    InOrderSector L α β (melanIterOp a b c M N L p u) := by
  obtain ⟨hα_dk, hα_ae⟩ := isLowerSol_iff.mp hα
  obtain ⟨hβ_dk, hβ_ae⟩ := isUpperSol_iff.mp hβ
  obtain ⟨hu_c2, hu_ord⟩ := inOrderSector_iff.mp hu
  have hα_c2 : ContDiffOn ℝ 2 α (Icc 0 L) := (inDomainDK_iff.mp hα_dk).1.contDiffOn_two
  have hβ_c2 : ContDiffOn ℝ 2 β (Icc 0 L) := (inDomainDK_iff.mp hβ_dk).1.contDiffOn_two
  have hφ_dk : InDomainDK L (melanIterOp a b c M N L p u) :=
    melanIterOp_inDomainDK hM hL hp hu_c2
  have hφ_c2 : ContDiffOn ℝ 2 (melanIterOp a b c M N L p u) (Icc 0 L) :=
    (inDomainDK_iff.mp hφ_dk).1.contDiffOn_two
  have hg_dk : InDomainDK L (fun t ↦ melanIterOp a b c M N L p u t - α t) := hφ_dk.sub hL hα_dk
  have hh_dk : InDomainDK L (fun t ↦ β t - melanIterOp a b c M N L p u t) := hβ_dk.sub hL hφ_dk
  have hFu_int := integrableOn_melanShiftedF (a := a) (b := b) (c := c) (M := M) (N := N)
    hL hp hu_c2
  have hg_op_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      0 ≤ opG M N L (fun t ↦ melanIterOp a b c M N L p u t - α t) x := by
    have hdiff_nn := melanShiftedF_diff_nonneg_ae (a := a) (b := b) (c := c) (M := M) (N := N)
      hb hL (p := p) hβ_c2 hu_c2 hα_c2
      (fun x hx ↦ ⟨(hu_ord x hx).2.1, (hu_ord x hx).2.2.1⟩)
      (fun x hx ↦ ⟨(hu_ord x hx).1.trans (hu_ord x hx).2.1,
        (hu_ord x hx).2.2.1.trans (hu_ord x hx).2.2.2⟩)
      (fun x hx ↦ ⟨(hu_ord x hx).1, (hu_ord x hx).2.2.2⟩) hM_bd hN_bd
    filter_upwards [opG_sol_sub_eq_ae hM hN0.le hL hFu_int hα_dk,
      hα_ae, ae_restrict_mem measurableSet_Ioo] with x hxg hxα hxIoo
    have hfa : opG M N L α x ≤ melanShiftedF a b c M N L p α x := by
      rw [opG_apply, melanShiftedF_apply, melanRhsF_apply]
      have hring : (a + b * ∫ t in 0..L, α t) * iteratedDerivWithin 2 α (Icc 0 L) x =
          a * iteratedDerivWithin 2 α (Icc 0 L) x +
            b * iteratedDerivWithin 2 α (Icc 0 L) x * ∫ t in 0..L, α t := by ring
      linarith [hxα, hring]
    rw [melanIterOp_def, hxg.1]
    linarith [hfa, hdiff_nn x (Ioo_subset_Icc_self hxIoo)]
  have hh_op_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      0 ≤ opG M N L (fun t ↦ β t - melanIterOp a b c M N L p u t) x := by
    have hdiff_nn := melanShiftedF_diff_nonneg_ae (a := a) (b := b) (c := c) (M := M) (N := N)
      hb hL (p := p) hβ_c2 hβ_c2 hu_c2
      (fun x hx ↦ ⟨le_rfl, le_rfl⟩)
      (fun x hx ↦ ⟨(hu_ord x hx).2.1, (hu_ord x hx).2.2.1⟩)
      (fun x hx ↦ ⟨(hu_ord x hx).2.1, (hu_ord x hx).2.2.1⟩) hM_bd hN_bd
    filter_upwards [opG_sol_sub_eq_ae hM hN0.le hL hFu_int hβ_dk,
      hβ_ae, ae_restrict_mem measurableSet_Ioo] with x hxh hxβ hxIoo
    have hfb : melanShiftedF a b c M N L p β x ≤ opG M N L β x := by
      rw [opG_apply, melanShiftedF_apply, melanRhsF_apply]
      have hring : (a + b * ∫ t in 0..L, β t) * iteratedDerivWithin 2 β (Icc 0 L) x =
          a * iteratedDerivWithin 2 β (Icc 0 L) x +
            b * iteratedDerivWithin 2 β (Icc 0 L) x * ∫ t in 0..L, β t := by ring
      linarith [hxβ, hring]
    rw [melanIterOp_def, hxh.2]
    linarith [hfb, hdiff_nn x (Ioo_subset_Icc_self hxIoo)]
  refine inOrderSector_iff.mpr ⟨hφ_c2, fun x hx ↦ ?_⟩
  obtain ⟨hg1, hg2⟩ := opG_maximum_principle_nonneg hM hL hN0.le hN_sigma hg_dk hg_op_nn hx
  obtain ⟨hh1, hh2⟩ := opG_maximum_principle_nonneg hM hL hN0.le hN_sigma hh_dk hh_op_nn hx
  rw [iteratedDerivWithin_sub_Icc hL hφ_c2 hα_c2 hx] at hg2
  rw [iteratedDerivWithin_sub_Icc hL hβ_c2 hφ_c2 hx] at hh2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Monotone order preservation `(4.14)` (Remark 4.2)**: on `[α, β]`, if `u₂ ≤ u₁` and
`u₁'' ≤ u₂''` on `[0, L]`, then `Φ u₂ ≤ Φ u₁` and `(Φ u₁)'' ≤ (Φ u₂)''` on `[0, L]`. -/
theorem melanIterOp_monotone_on_inOrderSector {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β u₁ u₂ : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hβ_c2 : ContDiffOn ℝ 2 β (Icc 0 L))
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hu₁ : InOrderSector L α β u₁) (hu₂ : InOrderSector L α β u₂)
    (hle : ∀ x ∈ Icc 0 L, u₂ x ≤ u₁ x ∧
      iteratedDerivWithin 2 u₁ (Icc 0 L) x ≤ iteratedDerivWithin 2 u₂ (Icc 0 L) x) :
    ∀ x ∈ Icc 0 L,
      melanIterOp a b c M N L p u₂ x ≤ melanIterOp a b c M N L p u₁ x ∧
        iteratedDerivWithin 2 (melanIterOp a b c M N L p u₁) (Icc 0 L) x ≤
          iteratedDerivWithin 2 (melanIterOp a b c M N L p u₂) (Icc 0 L) x := by
  obtain ⟨hu₁_c2, hu₁_ord⟩ := inOrderSector_iff.mp hu₁
  obtain ⟨hu₂_c2, hu₂_ord⟩ := inOrderSector_iff.mp hu₂
  have hφ₁_dk := melanIterOp_inDomainDK (a := a) (b := b) (c := c) (N := N) hM hL hp hu₁_c2
  have hφ₂_dk := melanIterOp_inDomainDK (a := a) (b := b) (c := c) (N := N) hM hL hp hu₂_c2
  have hφ₁_c2 : ContDiffOn ℝ 2 (melanIterOp a b c M N L p u₁) (Icc 0 L) :=
    (inDomainDK_iff.mp hφ₁_dk).1.contDiffOn_two
  have hφ₂_c2 : ContDiffOn ℝ 2 (melanIterOp a b c M N L p u₂) (Icc 0 L) :=
    (inDomainDK_iff.mp hφ₂_dk).1.contDiffOn_two
  have hdiff_dk : InDomainDK L
      (fun t ↦ melanIterOp a b c M N L p u₁ t - melanIterOp a b c M N L p u₂ t) :=
    hφ₁_dk.sub hL hφ₂_dk
  have hdiff_nn := melanShiftedF_diff_nonneg_ae (a := a) (b := b) (c := c) (M := M) (N := N)
    hb hL (p := p) hβ_c2 hu₁_c2 hu₂_c2
    (fun x hx ↦ ⟨(hu₁_ord x hx).2.1, (hu₁_ord x hx).2.2.1⟩)
    (fun x hx ↦ ⟨(hu₂_ord x hx).2.1, (hu₂_ord x hx).2.2.1⟩) hle hM_bd hN_bd
  have hsol₂ := remark_4_1_isLessStiffSol_melanIterOp (a := a) (b := b) (c := c)
    hM hN0.le hL hp hu₂_c2
  have hFu₁_int := integrableOn_melanShiftedF (a := a) (b := b) (c := c) (M := M) (N := N)
    hL hp hu₁_c2
  have hG_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      0 ≤ opG M N L
        (fun t ↦ melanIterOp a b c M N L p u₁ t - melanIterOp a b c M N L p u₂ t) x := by
    filter_upwards [opG_sol_sub_eq_ae hM hN0.le hL hFu₁_int hφ₂_dk,
      (isLessStiffSol_iff.mp hsol₂).2, ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxIoo
    rw [melanIterOp_def, hx1.1, hx2]
    exact hdiff_nn x (Ioo_subset_Icc_self hxIoo)
  intro x hx
  obtain ⟨h1, h2⟩ := opG_maximum_principle_nonneg hM hL hN0.le hN_sigma hdiff_dk hG_nn hx
  rw [iteratedDerivWithin_sub_Icc hL hφ₁_c2 hφ₂_c2 hx] at h2
  exact ⟨by linarith, by linarith⟩

end OrderSectorAndMonotonicity

/-! ### Section 4: Iterative Sequences `(4.7)`/`(4.16)`–`(4.17)` and Nested Intervals `(4.8)` -/

section IterativeSequences

/-- General iterative sequence `y_{n+1} = Φ(y_n)` starting from `y_0`. -/
noncomputable def melanIterSeq (a b c M N L : ℝ) (p y₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => y₀
  | n + 1 => melanIterOp a b c M N L p (melanIterSeq a b c M N L p y₀ n)

/-- Initial term `melanIterSeq ... 0 = y₀`. -/
@[simp, grind =]
theorem melanIterSeq_zero (a b c M N L : ℝ) (p y₀ : ℝ → ℝ) :
    melanIterSeq a b c M N L p y₀ 0 = y₀ := by
  rfl

/-- Successor step `melanIterSeq ... (n + 1) = Φ (melanIterSeq ... n)`. -/
@[simp, grind =]
theorem melanIterSeq_succ (a b c M N L : ℝ) (p y₀ : ℝ → ℝ) (n : ℕ) :
    melanIterSeq a b c M N L p y₀ (n + 1) =
      melanIterOp a b c M N L p (melanIterSeq a b c M N L p y₀ n) := by
  rfl

/-- Lower iterative sequence `{α_n}` with `α_0 = α` and `α_{n+1} = Φ(α_n)` (`(4.17)`). -/
noncomputable def melanLowerSeq (a b c M N L : ℝ) (p α : ℝ → ℝ) : ℕ → ℝ → ℝ :=
  melanIterSeq a b c M N L p α

/-- Definitional unfolding of `melanLowerSeq`. -/
theorem melanLowerSeq_def (a b c M N L : ℝ) (p α : ℝ → ℝ) :
    melanLowerSeq a b c M N L p α = melanIterSeq a b c M N L p α := by
  rfl

/-- Initial term `melanLowerSeq ... 0 = α`. -/
@[simp, grind =]
theorem melanLowerSeq_zero (a b c M N L : ℝ) (p α : ℝ → ℝ) :
    melanLowerSeq a b c M N L p α 0 = α := by
  rfl

/-- Successor step `melanLowerSeq ... (n + 1) = Φ (melanLowerSeq ... n)`. -/
@[simp, grind =]
theorem melanLowerSeq_succ (a b c M N L : ℝ) (p α : ℝ → ℝ) (n : ℕ) :
    melanLowerSeq a b c M N L p α (n + 1) =
      melanIterOp a b c M N L p (melanLowerSeq a b c M N L p α n) := by
  rfl

/-- Upper iterative sequence `{β_n}` with `β_0 = β` and `β_{n+1} = Φ(β_n)` (`(4.17)`). -/
noncomputable def melanUpperSeq (a b c M N L : ℝ) (p β : ℝ → ℝ) : ℕ → ℝ → ℝ :=
  melanIterSeq a b c M N L p β

/-- Definitional unfolding of `melanUpperSeq`. -/
theorem melanUpperSeq_def (a b c M N L : ℝ) (p β : ℝ → ℝ) :
    melanUpperSeq a b c M N L p β = melanIterSeq a b c M N L p β := by
  rfl

/-- Initial term `melanUpperSeq ... 0 = β`. -/
@[simp, grind =]
theorem melanUpperSeq_zero (a b c M N L : ℝ) (p β : ℝ → ℝ) :
    melanUpperSeq a b c M N L p β 0 = β := by
  rfl

/-- Successor step `melanUpperSeq ... (n + 1) = Φ (melanUpperSeq ... n)`. -/
@[simp, grind =]
theorem melanUpperSeq_succ (a b c M N L : ℝ) (p β : ℝ → ℝ) (n : ℕ) :
    melanUpperSeq a b c M N L p β (n + 1) =
      melanIterOp a b c M N L p (melanUpperSeq a b c M N L p β n) := by
  rfl

/-- Every iterate `melanIterSeq ... y₀ n` remains in `[α, β]` whenever `y₀ ∈ [α, β]`. -/
theorem melanIterSeq_mem_inOrderSector {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β y₀ : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hy₀ : InOrderSector L α β y₀) (n : ℕ) :
    InOrderSector L α β (melanIterSeq a b c M N L p y₀ n) := by
  induction n with
  | zero => exact hy₀
  | succ k ih =>
    simpa only [melanIterSeq_succ] using
      melanIterOp_mapsTo_inOrderSector hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd ih

/-- Order comparison across all `n` for two iterative sequences initialized at ordered
`y₀, z₀ ∈ [α, β]`. -/
theorem melanIterSeq_step_mono_of_le {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β y₀ z₀ : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hy₀ : InOrderSector L α β y₀) (hz₀ : InOrderSector L α β z₀)
    (hord : ∀ x ∈ Icc 0 L, y₀ x ≤ z₀ x ∧
      iteratedDerivWithin 2 z₀ (Icc 0 L) x ≤ iteratedDerivWithin 2 y₀ (Icc 0 L) x) (n : ℕ) :
    ∀ x ∈ Icc 0 L,
      melanIterSeq a b c M N L p y₀ n x ≤ melanIterSeq a b c M N L p z₀ n x ∧
        iteratedDerivWithin 2 (melanIterSeq a b c M N L p z₀ n) (Icc 0 L) x ≤
          iteratedDerivWithin 2 (melanIterSeq a b c M N L p y₀ n) (Icc 0 L) x := by
  have hβ_c2 : ContDiffOn ℝ 2 β (Icc 0 L) :=
    (inDomainDK_iff.mp (isUpperSol_iff.mp hβ).1).1.contDiffOn_two
  induction n with
  | zero => exact hord
  | succ k ih =>
    have hyk := melanIterSeq_mem_inOrderSector hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hy₀ k
    have hzk := melanIterSeq_mem_inOrderSector hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hz₀ k
    simpa only [melanIterSeq_succ] using
      melanIterOp_monotone_on_inOrderSector hb hL hM hN0 hN_sigma hp hβ_c2 hM_bd hN_bd
        hzk hyk ih

/-- **Monotonicity and nested contracting intervals `(4.8)` (Remark 4.2)**:
for all `m ≤ n` and `x ∈ [0, L]`, `{α_n}` and `{β_n}` stay in `[α, β]`, `{α_n}` increases while
`{α_n''}` decreases, `{β_n}` decreases while `{β_n''}` increases, and `α_n ≤ β_n` with
`β_n'' ≤ α_n''`. -/
theorem melanLowerUpperSeq_monotone {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hord : ∀ x ∈ Icc 0 L, α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x) :
    (∀ n, InOrderSector L α β (melanLowerSeq a b c M N L p α n)) ∧
    (∀ n, InOrderSector L α β (melanUpperSeq a b c M N L p β n)) ∧
    (∀ {m n}, m ≤ n → ∀ x ∈ Icc 0 L,
      melanLowerSeq a b c M N L p α m x ≤ melanLowerSeq a b c M N L p α n x ∧
      iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x ≤
        iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α m) (Icc 0 L) x) ∧
    (∀ {m n}, m ≤ n → ∀ x ∈ Icc 0 L,
      melanUpperSeq a b c M N L p β n x ≤ melanUpperSeq a b c M N L p β m x ∧
      iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β m) (Icc 0 L) x ≤
        iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x) ∧
    (∀ n, ∀ x ∈ Icc 0 L,
      melanLowerSeq a b c M N L p α n x ≤ melanUpperSeq a b c M N L p β n x ∧
      iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x ≤
        iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x) := by
  have hα_c2 : ContDiffOn ℝ 2 α (Icc 0 L) :=
    (inDomainDK_iff.mp (isLowerSol_iff.mp hα).1).1.contDiffOn_two
  have hβ_c2 : ContDiffOn ℝ 2 β (Icc 0 L) :=
    (inDomainDK_iff.mp (isUpperSol_iff.mp hβ).1).1.contDiffOn_two
  have hα_sec : InOrderSector L α β α := inOrderSector_left hα_c2 hord
  have hβ_sec : InOrderSector L α β β := inOrderSector_right hβ_c2 hord
  have hα_mem : ∀ n, InOrderSector L α β (melanLowerSeq a b c M N L p α n) :=
    fun n ↦ melanIterSeq_mem_inOrderSector hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hα_sec n
  have hβ_mem : ∀ n, InOrderSector L α β (melanUpperSeq a b c M N L p β n) :=
    fun n ↦ melanIterSeq_mem_inOrderSector hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hβ_sec n
  have hshift_iter : ∀ (u : ℝ → ℝ) (m : ℕ),
      melanIterSeq a b c M N L p (melanIterSeq a b c M N L p u 1) m =
        melanIterSeq a b c M N L p u (m + 1) := by
    intro u m
    induction m with
    | zero => rfl
    | succ j ih =>
      rw [melanIterSeq_succ, ih, ← melanIterSeq_succ]
  have hα_step : ∀ k, ∀ x ∈ Icc 0 L,
      melanLowerSeq a b c M N L p α k x ≤ melanLowerSeq a b c M N L p α (k + 1) x ∧
      iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α (k + 1)) (Icc 0 L) x ≤
        iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α k) (Icc 0 L) x := fun k x hx ↦ by
    have h1 := (inOrderSector_iff.mp (hα_mem 1)).2
    have h := melanIterSeq_step_mono_of_le hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hα_sec
      (hα_mem 1) (fun z hz ↦ ⟨(h1 z hz).1, (h1 z hz).2.2.2⟩) k x hx
    rw [melanLowerSeq_def] at h ⊢
    rwa [hshift_iter α k] at h
  have hβ_step : ∀ k, ∀ x ∈ Icc 0 L,
      melanUpperSeq a b c M N L p β (k + 1) x ≤ melanUpperSeq a b c M N L p β k x ∧
      iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β k) (Icc 0 L) x ≤
        iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β (k + 1)) (Icc 0 L) x := fun k x hx ↦ by
    have h1 := (inOrderSector_iff.mp (hβ_mem 1)).2
    have h := melanIterSeq_step_mono_of_le hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd (hβ_mem 1)
      hβ_sec (fun z hz ↦ ⟨(h1 z hz).2.1, (h1 z hz).2.2.1⟩) k x hx
    rw [melanUpperSeq_def] at h ⊢
    rwa [hshift_iter β k] at h
  refine ⟨hα_mem, hβ_mem, ?_, ?_, ?_⟩
  · intro m n hmn x hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ j ih =>
      have hs := hα_step (m + j) x hx
      exact ⟨ih.1.trans hs.1, hs.2.trans ih.2⟩
  · intro m n hmn x hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ j ih =>
      have hs := hβ_step (m + j) x hx
      exact ⟨hs.1.trans ih.1, ih.2.trans hs.2⟩
  · intro n x hx
    exact melanIterSeq_step_mono_of_le hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd
      hα_sec hβ_sec hord n x hx

end IterativeSequences

end Papers.arxiv_2512_24915

end
