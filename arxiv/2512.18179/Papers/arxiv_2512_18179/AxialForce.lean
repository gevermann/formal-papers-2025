module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Bakary Junior Siriki, Adama Coulibaly,
   "Boundary Stabilization of a Degenerate Euler-Bernoulli Beam under Axial Force and Time
   Delay", arXiv:2512.18179 (v1), https://arxiv.org/abs/2512.18179. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.DegenerateWeight
public import Papers.arxiv_2512_18179.TransportDelay
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Admissible Axial Force Profiles, Multiplier Bounds, and Affine Benchmarks on `(0, 1)`

Continuous representative and endpoint traces of axial tension profiles `q ∈ W^{1,∞}(0, 1)`,
structural admissibility hypotheses `0 < q₀ ≤ q(x) ≤ q₁` and `|q'(x)| ≤ q₂`, bounded `L²(0, 1)`
multiplication operators by `√q` and `q`, coupled stabilization index
`Υ_{σ, q} = max(K_σ, q₂ / q₀)` and Lyapunov multiplier inequalities, one-dimensional
`W^{1,∞}(0, 1) · H¹(a, 1)` subinterval product regularity with boundary trace formulas, and
explicit affine/constant axial force witnesses for `arXiv:2512.18179v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_18179.qRep`, `Papers.arxiv_2512_18179.qAt0`,
  `Papers.arxiv_2512_18179.qAt1`
* `Papers.arxiv_2512_18179.IsAdmissibleAxialForce`
* `Papers.arxiv_2512_18179.mulSqrtAxialL`, `Papers.arxiv_2512_18179.mulAxialL`
* `Papers.arxiv_2512_18179.upsilonConst`,
  `Papers.arxiv_2512_18179.ae_axial_multiplier_le`,
  `Papers.arxiv_2512_18179.weight_multiplier_le`
* `Papers.arxiv_2512_18179.mulAxialOnSubinterval`,
  `Papers.arxiv_2512_18179.existsUnique_mulAxialOnSubinterval`
* `Papers.arxiv_2512_18179.axialForceAffine`, `Papers.arxiv_2512_18179.axialForceConst`,
  `Papers.arxiv_2512_18179.axialForceLinearWitness`

## Source correspondence

`a2.tex` (`arXiv:2512.18179v1`):
* `eq:5` (lines 132–140): `IsAdmissibleAxialForce` and endpoint/a.e. bounds.
* Section 2.1 functional implications (lines 142–145): `mulSqrtAxialL`, `mulAxialL`,
  `IsAdmissibleAxialForce.ae_mul_abs_gradient_div_le`.
* `eq:49` (line 810) and `eq:82` (lines 1160–1166): `upsilonConst`, `upsilonConst_lt_two_iff`,
  `ae_axial_multiplier_le`, `ae_axial_multiplier_nonpos`, `weight_multiplier_le`,
  `weight_multiplier_nonpos`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2512_18179

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval RealInnerProductSpace Topology

/-! ### 1. Continuous representative and endpoint traces of `q ∈ W^{1,∞}(0, 1)` -/

/-- Canonical continuous representative on `[0, 1]` of an axial force profile
`q ∈ W^{1,∞}(0, 1)`. -/
def qRep (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) : C(Icc (0 : ℝ) 1, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one q
/-- Definitional formula for `qRep`. -/
theorem qRep_def : qRep = fun q ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one q := by rfl
/-- Pointwise evaluation formula for `qRep`. -/
@[grind =] theorem qRep_apply (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤)
    (t : Icc (0 : ℝ) 1) : qRep q t = TauCeti.W1p.intervalRepresentativeL zero_lt_one q t := by rfl
/-- Continuous representative of the zero axial profile vanishes identically on `[0, 1]`. -/
@[simp, grind =] theorem qRep_zero : qRep 0 = 0 := by simp [qRep_def]
/-- Additivity of the continuous representative `qRep`. -/
@[simp, grind =] theorem qRep_add (q₁ q₂ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) :
    qRep (q₁ + q₂) = qRep q₁ + qRep q₂ := by simp [qRep_def]
/-- Negation formula for the continuous representative `qRep`. -/
@[simp, grind =] theorem qRep_neg (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) :
    qRep (-q) = -qRep q := by simp [qRep_def]
/-- Subtraction formula for the continuous representative `qRep`. -/
@[simp, grind =] theorem qRep_sub (q₁ q₂ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) :
    qRep (q₁ - q₂) = qRep q₁ - qRep q₂ := by simp [qRep_def]
/-- Scalar-multiplication formula for the continuous representative `qRep`. -/
@[simp, grind =] theorem qRep_smul (c : ℝ)
    (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) :
    qRep (c • q) = c • qRep q := by simp [qRep_def]
/-- Injectivity of `qRep` on `W^{1,∞}(0, 1)`. -/
theorem qRep_injective :
    Function.Injective (qRep : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤ → _) :=
  TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one
/-- Almost-everywhere agreement of `W1p.value q` with `qRep q` on `(0, 1)`. -/
theorem value_ae_eq_qRep (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) :
    TauCeti.W1p.value q =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ qRep q (projIcc 0 1 zero_le_one x) :=
  TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one q
/-- Characterization of `qRep q = w` by almost-everywhere agreement with `W1p.value q` on `(0, 1)`.
-/
theorem qRep_eq_iff (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤)
    (w : C(Icc (0 : ℝ) 1, ℝ)) :
    qRep q = w ↔ TauCeti.W1p.value q =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ w (projIcc 0 1 zero_le_one x) :=
  TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one q w
/-- Absolute continuity of `x ↦ qRep q (projIcc 0 1 zero_le_one x)` on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_qRep
    (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) :
    AbsolutelyContinuousOnInterval (fun x ↦ qRep q (projIcc 0 1 zero_le_one x)) 0 1 :=
  TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one q
/-- Almost-everywhere classical derivative of `x ↦ qRep q (projIcc 0 1 zero_le_one x)` on `(0, 1]`
equals the weak derivative `TauCeti.W1p.gradient q`. -/
theorem ae_hasDerivAt_qRep (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) :
    ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (fun t ↦ qRep q (projIcc 0 1 zero_le_one t)) (TauCeti.W1p.gradient q x) x :=
  TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one q

/-- Left endpoint trace `q(0)` of `q ∈ W^{1,∞}(0, 1)`. -/
def qAt0 (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) : ℝ :=
  qRep q ⟨0, left_mem_Icc.mpr zero_le_one⟩
/-- Definitional formula for `qAt0`. -/
theorem qAt0_def : qAt0 = fun q ↦ qRep q ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by rfl
/-- Pointwise evaluation formula for `qAt0`. -/
@[grind =] theorem qAt0_apply (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) :
    qAt0 q = qRep q ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by rfl
/-- Left endpoint trace `qAt0` of `0` vanishes. -/
@[simp, grind =] theorem qAt0_zero : qAt0 0 = 0 := by rw [qAt0_apply, qRep_zero]; rfl
/-- Additivity of `qAt0`. -/
@[simp, grind =] theorem qAt0_add (q₁ q₂ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) :
    qAt0 (q₁ + q₂) = qAt0 q₁ + qAt0 q₂ := by rw [qAt0_apply, qRep_add]; rfl
/-- Negation formula for `qAt0`. -/
@[simp, grind =] theorem qAt0_neg (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) :
    qAt0 (-q) = -qAt0 q := by rw [qAt0_apply, qRep_neg]; rfl
/-- Subtraction formula for `qAt0`. -/
@[simp, grind =] theorem qAt0_sub (q₁ q₂ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) :
    qAt0 (q₁ - q₂) = qAt0 q₁ - qAt0 q₂ := by rw [qAt0_apply, qRep_sub]; rfl
/-- Scalar-multiplication formula for `qAt0`. -/
@[simp, grind =] theorem qAt0_smul (c : ℝ)
    (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) :
    qAt0 (c • q) = c * qAt0 q := by rw [qAt0_apply, qRep_smul]; rfl

/-- Right endpoint trace `q(1)` of `q ∈ W^{1,∞}(0, 1)`. -/
def qAt1 (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) : ℝ :=
  qRep q ⟨1, right_mem_Icc.mpr zero_le_one⟩
/-- Definitional formula for `qAt1`. -/
theorem qAt1_def : qAt1 = fun q ↦ qRep q ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by rfl
/-- Pointwise evaluation formula for `qAt1`. -/
@[grind =] theorem qAt1_apply (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) :
    qAt1 q = qRep q ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by rfl
/-- Right endpoint trace `qAt1` of `0` vanishes. -/
@[simp, grind =] theorem qAt1_zero : qAt1 0 = 0 := by rw [qAt1_apply, qRep_zero]; rfl
/-- Additivity of `qAt1`. -/
@[simp, grind =] theorem qAt1_add (q₁ q₂ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) :
    qAt1 (q₁ + q₂) = qAt1 q₁ + qAt1 q₂ := by rw [qAt1_apply, qRep_add]; rfl
/-- Negation formula for `qAt1`. -/
@[simp, grind =] theorem qAt1_neg (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) :
    qAt1 (-q) = -qAt1 q := by rw [qAt1_apply, qRep_neg]; rfl
/-- Subtraction formula for `qAt1`. -/
@[simp, grind =] theorem qAt1_sub (q₁ q₂ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) :
    qAt1 (q₁ - q₂) = qAt1 q₁ - qAt1 q₂ := by rw [qAt1_apply, qRep_sub]; rfl
/-- Scalar-multiplication formula for `qAt1`. -/
@[simp, grind =] theorem qAt1_smul (c : ℝ)
    (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) :
    qAt1 (c • q) = c * qAt1 q := by rw [qAt1_apply, qRep_smul]; rfl
/-- Fundamental theorem of calculus for `q ∈ W^{1,∞}(0, 1)`: `∫_0^1 q'(x) dx = q(1) - q(0)`. -/
theorem integral_gradient_eq_qAt1_sub_qAt0
    (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) :
    ∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient q x = qAt1 q - qAt0 q :=
  TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one q
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ ⟨1, right_mem_Icc.mpr zero_le_one⟩

/-! ### 2. Admissible axial force hypothesis -/

/-- Structural admissibility hypothesis on an axial force distribution `q ∈ W^{1,∞}(0, 1)`:
`0 < q₀ ≤ q(t) ≤ q₁` for all `t ∈ [0, 1]` and `|q'(x)| ≤ q₂` almost everywhere on `(0, 1)`. -/
def IsAdmissibleAxialForce (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤)
    (q₀ q₁ q₂ : ℝ) : Prop :=
  0 < q₀ ∧ (∀ t : Icc (0 : ℝ) 1, q₀ ≤ qRep q t ∧ qRep q t ≤ q₁) ∧
    (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), |TauCeti.W1p.gradient q x| ≤ q₂)
/-- Definitional expansion of `IsAdmissibleAxialForce`. -/
theorem isAdmissibleAxialForce_def :
    IsAdmissibleAxialForce = fun q q₀ q₁ q₂ ↦
      0 < q₀ ∧ (∀ t : Icc (0 : ℝ) 1, q₀ ≤ qRep q t ∧ qRep q t ≤ q₁) ∧
        (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), |TauCeti.W1p.gradient q x| ≤ q₂) := by rfl
/-- Pointwise characterization of `IsAdmissibleAxialForce`. -/
@[simp, grind =] theorem isAdmissibleAxialForce_iff
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ} :
    IsAdmissibleAxialForce q q₀ q₁ q₂ ↔
      0 < q₀ ∧ (∀ t : Icc (0 : ℝ) 1, q₀ ≤ qRep q t ∧ qRep q t ≤ q₁) ∧
        (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), |TauCeti.W1p.gradient q x| ≤ q₂) := by rfl
/-- Under `IsAdmissibleAxialForce`, the lower axial force bound `q₀` is strictly positive. -/
theorem IsAdmissibleAxialForce.q₀_pos
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) : 0 < q₀ := hq.1
/-- Under `IsAdmissibleAxialForce`, `q₀ ≤ qRep q t` for every `t ∈ [0, 1]`. -/
theorem IsAdmissibleAxialForce.q₀_le_qRep
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (t : Icc (0 : ℝ) 1) : q₀ ≤ qRep q t := (hq.2.1 t).1
/-- Under `IsAdmissibleAxialForce`, `qRep q t ≤ q₁` for every `t ∈ [0, 1]`. -/
theorem IsAdmissibleAxialForce.qRep_le_q₁
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (t : Icc (0 : ℝ) 1) : qRep q t ≤ q₁ := (hq.2.1 t).2
/-- Under `IsAdmissibleAxialForce`, `qRep q t > 0` for every `t ∈ [0, 1]`. -/
theorem IsAdmissibleAxialForce.qRep_pos
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (t : Icc (0 : ℝ) 1) : 0 < qRep q t :=
  hq.q₀_pos.trans_le (hq.q₀_le_qRep t)
/-- Under `IsAdmissibleAxialForce`, `0 ≤ qRep q t` for every `t ∈ [0, 1]`. -/
theorem IsAdmissibleAxialForce.qRep_nonneg
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (t : Icc (0 : ℝ) 1) : 0 ≤ qRep q t :=
  (hq.qRep_pos t).le
/-- Under `IsAdmissibleAxialForce`, `|q'(x)| ≤ q₂` almost everywhere on `(0, 1)`. -/
theorem IsAdmissibleAxialForce.ae_abs_gradient_le
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), |TauCeti.W1p.gradient q x| ≤ q₂ := hq.2.2
/-- Under `IsAdmissibleAxialForce`, `q₀ ≤ qAt0 q`. -/
theorem IsAdmissibleAxialForce.q₀_le_qAt0
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) : q₀ ≤ qAt0 q :=
  hq.q₀_le_qRep ⟨0, left_mem_Icc.mpr zero_le_one⟩
/-- Under `IsAdmissibleAxialForce`, `qAt0 q ≤ q₁`. -/
theorem IsAdmissibleAxialForce.qAt0_le_q₁
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) : qAt0 q ≤ q₁ :=
  hq.qRep_le_q₁ ⟨0, left_mem_Icc.mpr zero_le_one⟩
/-- Under `IsAdmissibleAxialForce`, `0 < qAt0 q`. -/
theorem IsAdmissibleAxialForce.qAt0_pos
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) : 0 < qAt0 q := hq.q₀_pos.trans_le hq.q₀_le_qAt0
/-- Under `IsAdmissibleAxialForce`, `q₀ ≤ qAt1 q`. -/
theorem IsAdmissibleAxialForce.q₀_le_qAt1
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) : q₀ ≤ qAt1 q :=
  hq.q₀_le_qRep ⟨1, right_mem_Icc.mpr zero_le_one⟩
/-- Under `IsAdmissibleAxialForce`, `qAt1 q ≤ q₁`. -/
theorem IsAdmissibleAxialForce.qAt1_le_q₁
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) : qAt1 q ≤ q₁ :=
  hq.qRep_le_q₁ ⟨1, right_mem_Icc.mpr zero_le_one⟩
/-- Under `IsAdmissibleAxialForce`, `0 < qAt1 q`. -/
theorem IsAdmissibleAxialForce.qAt1_pos
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) : 0 < qAt1 q := hq.q₀_pos.trans_le hq.q₀_le_qAt1
/-- Under `IsAdmissibleAxialForce`, `q₀ ≤ q₁`. -/
theorem IsAdmissibleAxialForce.q₀_le_q₁
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) : q₀ ≤ q₁ := hq.q₀_le_qAt0.trans hq.qAt0_le_q₁
/-- Under `IsAdmissibleAxialForce`, the upper axial force bound `q₁` is strictly positive. -/
theorem IsAdmissibleAxialForce.q₁_pos
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) : 0 < q₁ := hq.q₀_pos.trans_le hq.q₀_le_q₁
/-- Under `IsAdmissibleAxialForce`, the slope bound `q₂` is nonnegative. -/
theorem IsAdmissibleAxialForce.q₂_nonneg
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) : 0 ≤ q₂ := by
  have hne : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]; norm_num
  obtain ⟨_, hx⟩ := hq.ae_abs_gradient_le.exists
  exact (abs_nonneg _).trans hx
/-- Under `IsAdmissibleAxialForce`, `q₀ ≤ W1p.value q x ∧ W1p.value q x ≤ q₁` almost everywhere
on `(0, 1)`. -/
theorem IsAdmissibleAxialForce.ae_value_bounds
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      q₀ ≤ TauCeti.W1p.value q x ∧ TauCeti.W1p.value q x ≤ q₁ :=
  (value_ae_eq_qRep q).mono fun _ hx ↦ by rw [hx]; exact ⟨hq.q₀_le_qRep _, hq.qRep_le_q₁ _⟩

/-! ### 3. Bounded `L²(0, 1)` multiplication operators and gradient-to-value ratio -/

private lemma memLp_cont_mul_lp (φ : C(Icc (0 : ℝ) 1, ℝ))
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp (fun x ↦ φ (projIcc 0 1 zero_le_one x) * u x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hcont : Continuous (fun x ↦ φ (projIcc 0 1 zero_le_one x)) :=
    φ.continuous.comp continuous_projIcc
  exact MemLp.of_le_mul (c := ‖φ‖) (Lp.memLp u)
    (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (Filter.Eventually.of_forall fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm φ _) (norm_nonneg _))

private def mulContLinearMap (φ : C(Icc (0 : ℝ) 1, ℝ)) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_cont_mul_lp φ u).toLp _
      map_add' := fun u v ↦ by
        apply Lp.ext
        filter_upwards [(memLp_cont_mul_lp φ (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_cont_mul_lp φ u).toLp _) ((memLp_cont_mul_lp φ v).toLp _),
          (memLp_cont_mul_lp φ u).coeFn_toLp, (memLp_cont_mul_lp φ v).coeFn_toLp,
          Lp.coeFn_add u v] with x huv hadd hu hv hux
        rw [huv, hadd, Pi.add_apply, hu, hv, hux, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [(memLp_cont_mul_lp φ (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_cont_mul_lp φ u).toLp _),
          (memLp_cont_mul_lp φ u).coeFn_toLp, Lp.coeFn_smul c u] with x hcu hsmul hu hux
        rw [hcu, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hu, hux, Pi.smul_apply,
          smul_eq_mul]
        ring }
    ‖φ‖
    fun u ↦ Lp.norm_le_mul_norm_of_ae_le_mul <|
      ((memLp_cont_mul_lp φ u).coeFn_toLp).mono fun x hx ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [hx, norm_mul]
        exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm φ _) (norm_nonneg _)

private lemma coeFn_mulContLinearMap (φ : C(Icc (0 : ℝ) 1, ℝ))
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      mulContLinearMap φ u x = φ (projIcc 0 1 zero_le_one x) * u x :=
  (memLp_cont_mul_lp φ u).coeFn_toLp

/-- Continuous linear multiplication operator `u ↦ √q · u` on `L²(0, 1)` associated with an
admissible positive axial force profile `q ∈ W^{1,∞}(0, 1)`. -/
def mulSqrtAxialL (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    (mulContLinearMap
      ⟨fun t ↦ √(qRep q t), Real.continuous_sqrt.comp (qRep q).continuous⟩).toLinearMap
    √q₁
    fun u ↦ Lp.norm_le_mul_norm_of_ae_le_mul <|
      (coeFn_mulContLinearMap
        ⟨fun t ↦ √(qRep q t), Real.continuous_sqrt.comp (qRep q).continuous⟩ u).mono fun x hx ↦ by
          dsimp only [ContinuousLinearMap.coe_coe]
          rw [hx, norm_mul]
          dsimp only [ContinuousMap.coe_mk]
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hq.qRep_le_q₁ _)) (norm_nonneg _)

/-- Almost-everywhere evaluation formula for `mulSqrtAxialL`. -/
theorem coeFn_mulSqrtAxialL (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      mulSqrtAxialL q hq u x = √(qRep q (projIcc 0 1 zero_le_one x)) * u x :=
  coeFn_mulContLinearMap ⟨fun t ↦ √(qRep q t), Real.continuous_sqrt.comp (qRep q).continuous⟩ u

/-- Almost-everywhere evaluation formula for `mulSqrtAxialL` in terms of `TauCeti.W1p.value q`. -/
theorem coeFn_mulSqrtAxialL_value (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤)
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      mulSqrtAxialL q hq u x = √(TauCeti.W1p.value q x) * u x := by
  filter_upwards [coeFn_mulSqrtAxialL q hq u, value_ae_eq_qRep q] with x hx hv
  rw [hx, hv]

private lemma integrable_lp_sq (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    Integrable (fun x ↦ (u x) ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp u).norm.integrable_sq

/-- Squared `L²(0, 1)` norm of `mulSqrtAxialL q hq u` as the `q`-weighted quadratic integral
`∫_{(0, 1)} q(x) u(x)² dx`. -/
theorem norm_mulSqrtAxialL_sq (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤)
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖mulSqrtAxialL q hq u‖ ^ 2 =
      ∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * (u x) ^ 2 := by
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ((coeFn_mulSqrtAxialL q hq u).mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hq.qRep_nonneg _)]

/-- Inner product of `mulSqrtAxialL q hq u` and `mulSqrtAxialL q hq v` in `L²(0, 1)`. -/
theorem inner_mulSqrtAxialL (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤)
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    (u v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ⟪mulSqrtAxialL q hq u, mulSqrtAxialL q hq v⟫ =
      ∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * (u x * v x) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulSqrtAxialL q hq u, coeFn_mulSqrtAxialL q hq v] with x hu hv
  rw [RCLike.inner_apply, conj_trivial, hu, hv,
    show √(qRep q (projIcc 0 1 zero_le_one x)) * v x *
        (√(qRep q (projIcc 0 1 zero_le_one x)) * u x) =
      (√(qRep q (projIcc 0 1 zero_le_one x)) ^ 2) * (u x * v x) by ring,
    Real.sq_sqrt (hq.qRep_nonneg _)]

/-- Coercivity lower bound `q₀ ‖u‖² ≤ ‖mulSqrtAxialL q hq u‖²` on `L²(0, 1)`. -/
theorem mul_norm_sq_le_norm_mulSqrtAxialL_sq
    (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    q₀ * ‖u‖ ^ 2 ≤ ‖mulSqrtAxialL q hq u‖ ^ 2 := by
  have hu_sq : ‖u‖ ^ 2 = ∫ x in Ioo (0 : ℝ) 1, (u x) ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hq_int : Integrable (fun x ↦ qRep q (projIcc 0 1 zero_le_one x) * (u x) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine Integrable.mono' ((integrable_lp_sq u).const_mul q₁)
      (((qRep q).continuous.comp continuous_projIcc).aestronglyMeasurable.mul
        (integrable_lp_sq u).aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hq.qRep_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hq.qRep_le_q₁ _) (sq_nonneg _)
  rw [hu_sq, ← MeasureTheory.integral_const_mul, norm_mulSqrtAxialL_sq]
  exact integral_mono_ae ((integrable_lp_sq u).const_mul q₀) hq_int
    (Filter.Eventually.of_forall fun x ↦
      mul_le_mul_of_nonneg_right (hq.q₀_le_qRep _) (sq_nonneg _))

/-- Norm bound `‖mulSqrtAxialL q hq u‖ ≤ √q₁ ‖u‖` on `L²(0, 1)`. -/
theorem norm_mulSqrtAxialL_le (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤)
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖mulSqrtAxialL q hq u‖ ≤ √q₁ * ‖u‖ :=
  (mulSqrtAxialL q hq).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg q₁) _) u

/-- Upper quadratic bound `‖mulSqrtAxialL q hq u‖² ≤ q₁ ‖u‖²` on `L²(0, 1)`. -/
theorem norm_mulSqrtAxialL_sq_le_mul_norm_sq
    (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖mulSqrtAxialL q hq u‖ ^ 2 ≤ q₁ * ‖u‖ ^ 2 := by
  calc
    ‖mulSqrtAxialL q hq u‖ ^ 2 ≤ (√q₁ * ‖u‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_mulSqrtAxialL_le q hq u) 2
    _ = q₁ * ‖u‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hq.q₁_pos.le]

/-- Continuous linear multiplication operator `u ↦ q · u` on `L²(0, 1)` associated with an axial
force profile `q ∈ W^{1,∞}(0, 1)`. -/
def mulAxialL (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  mulContLinearMap (qRep q)

/-- Almost-everywhere evaluation formula for `mulAxialL`. -/
theorem coeFn_mulAxialL (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      mulAxialL q u x = qRep q (projIcc 0 1 zero_le_one x) * u x :=
  coeFn_mulContLinearMap (qRep q) u

/-- Almost-everywhere evaluation formula for `mulAxialL` in terms of `TauCeti.W1p.value q`. -/
theorem coeFn_mulAxialL_value (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      mulAxialL q u x = TauCeti.W1p.value q x * u x := by
  filter_upwards [coeFn_mulAxialL q u, value_ae_eq_qRep q] with x hx hv
  rw [hx, hv]

/-- Applying `mulSqrtAxialL q hq` twice recovers `mulAxialL q`. -/
@[simp] theorem mulSqrtAxialL_apply_mulSqrtAxialL
    (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    mulSqrtAxialL q hq (mulSqrtAxialL q hq u) = mulAxialL q u := by
  apply Lp.ext
  filter_upwards [coeFn_mulSqrtAxialL q hq (mulSqrtAxialL q hq u),
    coeFn_mulSqrtAxialL q hq u, coeFn_mulAxialL q u] with x h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc, ← sq, Real.sq_sqrt (hq.qRep_nonneg _)]

/-- Upper `L²(0, 1)` norm bound `‖mulAxialL q u‖ ≤ q₁ ‖u‖` under `IsAdmissibleAxialForce`. -/
theorem IsAdmissibleAxialForce.norm_mulAxialL_le
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖mulAxialL q u‖ ≤ q₁ * ‖u‖ :=
  Lp.norm_le_mul_norm_of_ae_le_mul <|
    (coeFn_mulAxialL q u).mono fun x hx ↦ by
      rw [hx, norm_mul, Real.norm_of_nonneg (hq.qRep_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hq.qRep_le_q₁ _) (norm_nonneg _)

/-- Coercivity lower bound `q₀ ‖u‖ ≤ ‖mulAxialL q u‖` under `IsAdmissibleAxialForce`. -/
theorem IsAdmissibleAxialForce.mul_norm_le_norm_mulAxialL
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    q₀ * ‖u‖ ≤ ‖mulAxialL q u‖ := by
  refine (le_inv_mul_iff₀ hq.q₀_pos).mp (Lp.norm_le_mul_norm_of_ae_le_mul ?_)
  refine (coeFn_mulAxialL q u).mono fun x hx ↦ ?_
  rw [hx, norm_mul, Real.norm_of_nonneg (hq.qRep_nonneg _)]
  have hle := mul_le_mul_of_nonneg_right (hq.q₀_le_qRep (projIcc 0 1 zero_le_one x))
    (norm_nonneg (u x))
  calc
    ‖u x‖ = q₀⁻¹ * (q₀ * ‖u x‖) := by rw [inv_mul_cancel_left₀ hq.q₀_pos.ne']
    _ ≤ q₀⁻¹ * (qRep q (projIcc 0 1 zero_le_one x) * ‖u x‖) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hq.q₀_pos.le)

/-- Almost-everywhere weighted slope bound `x |q'(x)| ≤ (q₂ / q₀) q(x)` on `(0, 1)`. -/
theorem IsAdmissibleAxialForce.ae_mul_abs_gradient_le
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      x * |TauCeti.W1p.gradient q x| ≤ (q₂ / q₀) * qRep q (projIcc 0 1 zero_le_one x) := by
  filter_upwards [hq.ae_abs_gradient_le, ae_restrict_mem measurableSet_Ioo] with x hgrad hx
  calc
    x * |TauCeti.W1p.gradient q x| ≤ 1 * |TauCeti.W1p.gradient q x| :=
      mul_le_mul_of_nonneg_right hx.2.le (abs_nonneg _)
    _ ≤ q₂ := by simpa only [one_mul] using hgrad
    _ = (q₂ / q₀) * q₀ := (div_mul_cancel₀ q₂ hq.q₀_pos.ne').symm
    _ ≤ (q₂ / q₀) * qRep q (projIcc 0 1 zero_le_one x) :=
      mul_le_mul_of_nonneg_left (hq.q₀_le_qRep _) (div_nonneg hq.q₂_nonneg hq.q₀_pos.le)

/-- Almost-everywhere stabilization ratio bound `x |q'(x)| / q(x) ≤ q₂ / q₀` on `(0, 1)`. -/
theorem IsAdmissibleAxialForce.ae_mul_abs_gradient_div_le
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      x * |TauCeti.W1p.gradient q x| / qRep q (projIcc 0 1 zero_le_one x) ≤ q₂ / q₀ :=
  hq.ae_mul_abs_gradient_le.mono fun _ hx ↦ (div_le_iff₀ (hq.qRep_pos _)).mpr hx

/-! ### 4. Stabilization constant `Υ_{σ, q}` and Lyapunov multiplier inequalities -/

/-- Coupled degeneracy and axial-force stabilization index `Υ_{σ, q} = max(K_σ, q₂ / q₀)`. -/
def upsilonConst (σ : ℝ → ℝ) (q₀ q₂ : ℝ) : ℝ := max (MeasureTheory.degeneracyConst σ) (q₂ / q₀)
/-- Definitional formula for `upsilonConst`. -/
theorem upsilonConst_def :
    upsilonConst = fun σ q₀ q₂ ↦ max (MeasureTheory.degeneracyConst σ) (q₂ / q₀) := by rfl
/-- Evaluation formula for `upsilonConst`. -/
@[simp, grind =] theorem upsilonConst_apply (σ : ℝ → ℝ) (q₀ q₂ : ℝ) :
    upsilonConst σ q₀ q₂ = max (MeasureTheory.degeneracyConst σ) (q₂ / q₀) := by rfl
/-- The weight degeneracy constant `K_σ` is bounded above by `upsilonConst σ q₀ q₂`. -/
theorem degeneracyConst_le_upsilonConst (σ : ℝ → ℝ) (q₀ q₂ : ℝ) :
    MeasureTheory.degeneracyConst σ ≤ upsilonConst σ q₀ q₂ := le_max_left _ _
/-- The axial force ratio `q₂ / q₀` is bounded above by `upsilonConst σ q₀ q₂`. -/
theorem div_le_upsilonConst (σ : ℝ → ℝ) (q₀ q₂ : ℝ) :
    q₂ / q₀ ≤ upsilonConst σ q₀ q₂ := le_max_right _ _
/-- For any degenerate weight `σ`, `upsilonConst σ q₀ q₂` is strictly positive. -/
theorem upsilonConst_pos {σ : ℝ → ℝ} (hσ : MeasureTheory.IsDegenerateWeight σ) (q₀ q₂ : ℝ) :
    0 < upsilonConst σ q₀ q₂ :=
  hσ.degeneracyConst_pos.trans_le (degeneracyConst_le_upsilonConst σ q₀ q₂)
/-- For any degenerate weight `σ`, `upsilonConst σ q₀ q₂ < 2` holds if and only if `q₂ / q₀ < 2`.
-/
theorem upsilonConst_lt_two_iff {σ : ℝ → ℝ} (hσ : MeasureTheory.IsDegenerateWeight σ)
    {q₀ q₂ : ℝ} : upsilonConst σ q₀ q₂ < 2 ↔ q₂ / q₀ < 2 := by
  rw [upsilonConst_apply, max_lt_iff]
  exact ⟨And.right, fun h ↦ ⟨hσ.degeneracyConst_lt_two, h⟩⟩

/-- Almost-everywhere axial multiplier bound on `(0, 1)`:
`-(1 + Υ / 2) q(x) + x q'(x) ≤ (-1 + Υ / 2) q(x)`. -/
theorem ae_axial_multiplier_le (σ : ℝ → ℝ)
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      -(1 + upsilonConst σ q₀ q₂ / 2) * qRep q (projIcc 0 1 zero_le_one x) +
          x * TauCeti.W1p.gradient q x ≤
        (-1 + upsilonConst σ q₀ q₂ / 2) * qRep q (projIcc 0 1 zero_le_one x) := by
  filter_upwards [hq.ae_mul_abs_gradient_le, ae_restrict_mem measurableSet_Ioo] with x hgrad hx
  have hxq : x * TauCeti.W1p.gradient q x ≤ x * |TauCeti.W1p.gradient q x| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hx.1.le
  have hu : (q₂ / q₀) * qRep q (projIcc 0 1 zero_le_one x) ≤
      upsilonConst σ q₀ q₂ * qRep q (projIcc 0 1 zero_le_one x) :=
    mul_le_mul_of_nonneg_right (div_le_upsilonConst σ q₀ q₂) (hq.qRep_nonneg _)
  linarith

/-- Under `IsDegenerateWeight σ` and `q₂ / q₀ < 2`, `-(1 + Υ / 2) q(x) + x q'(x) ≤ 0` almost
everywhere on `(0, 1)`. -/
theorem ae_axial_multiplier_nonpos {σ : ℝ → ℝ} (hσ : MeasureTheory.IsDegenerateWeight σ)
    {q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (hratio : q₂ / q₀ < 2) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      -(1 + upsilonConst σ q₀ q₂ / 2) * qRep q (projIcc 0 1 zero_le_one x) +
        x * TauCeti.W1p.gradient q x ≤ 0 := by
  have hups : upsilonConst σ q₀ q₂ < 2 := (upsilonConst_lt_two_iff hσ).mpr hratio
  refine (ae_axial_multiplier_le σ hq).mono fun _ hx ↦ hx.trans ?_
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hq.qRep_nonneg _)

/-- Pointwise flexural-weight multiplier bound on `(0, 1)`:
`-(3 + Υ / 2) σ(x) + x σ'(x) ≤ (-1 + Υ / 2) σ(x)`. -/
theorem weight_multiplier_le {σ : ℝ → ℝ} (hσ : MeasureTheory.IsDegenerateWeight σ)
    (q₀ q₂ : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    -(3 + upsilonConst σ q₀ q₂ / 2) * σ x + x * deriv σ x ≤
      (-1 + upsilonConst σ q₀ q₂ / 2) * σ x := by
  have hσx : 0 ≤ σ x := (hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hx)).le
  have hxσ : x * deriv σ x ≤ x * |deriv σ x| := mul_le_mul_of_nonneg_left (le_abs_self _) hx.1.le
  have hdeg : x * |deriv σ x| ≤ MeasureTheory.degeneracyConst σ * σ x := hσ.mul_abs_deriv_le hx
  have hu : MeasureTheory.degeneracyConst σ * σ x ≤ upsilonConst σ q₀ q₂ * σ x :=
    mul_le_mul_of_nonneg_right (degeneracyConst_le_upsilonConst σ q₀ q₂) hσx
  linarith

/-- Under `IsDegenerateWeight σ` and `q₂ / q₀ < 2`, `-(3 + Υ / 2) σ(x) + x σ'(x) ≤ 0` on `(0, 1)`.
-/
theorem weight_multiplier_nonpos {σ : ℝ → ℝ} (hσ : MeasureTheory.IsDegenerateWeight σ)
    {q₀ q₂ : ℝ} (hratio : q₂ / q₀ < 2) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    -(3 + upsilonConst σ q₀ q₂ / 2) * σ x + x * deriv σ x ≤ 0 := by
  have hups : upsilonConst σ q₀ q₂ < 2 := (upsilonConst_lt_two_iff hσ).mpr hratio
  exact (weight_multiplier_le hσ q₀ q₂ hx).trans <|
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hx)).le

/-! ### 5. Subinterval `W^{1,∞}(0, 1) · H¹(a, 1)` product regularity and boundary traces -/

private lemma exists_mulAxialOnSubinterval
    (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (g : TauCeti.W1p volume ⟨Ioo a 1, isOpen_Ioo⟩ 2) :
    ∃ p : TauCeti.W1p volume ⟨Ioo a 1, isOpen_Ioo⟩ 2,
      (∀ t : Icc a 1,
        TauCeti.W1p.intervalRepresentativeL ha1 p t =
          qRep q ⟨t.1, ⟨ha0.trans t.2.1, t.2.2⟩⟩ *
            TauCeti.W1p.intervalRepresentativeL ha1 g t) ∧
      TauCeti.W1p.value p =ᵐ[volume.restrict (Ioo a 1)]
        (fun x ↦ qRep q (projIcc 0 1 zero_le_one x) * TauCeti.W1p.value g x) ∧
      TauCeti.W1p.gradient p =ᵐ[volume.restrict (Ioo a 1)]
        fun x ↦ TauCeti.W1p.gradient q x * TauCeti.W1p.value g x +
          qRep q (projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient g x := by
  let Q : ℝ → ℝ := fun t ↦ qRep q (projIcc 0 1 zero_le_one t)
  let G : ℝ → ℝ := fun t ↦ TauCeti.W1p.intervalRepresentativeL ha1 g (projIcc a 1 ha1.le t)
  let F : ℝ → ℝ := fun t ↦ Q t * G t
  have hsub_uIcc : uIcc a 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le ha1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left ha0
  have hQ_ac : AbsolutelyContinuousOnInterval Q a 1 :=
    (absolutelyContinuousOnInterval_qRep q).mono hsub_uIcc
  have hG_ac : AbsolutelyContinuousOnInterval G a 1 :=
    TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL ha1 g
  have hF_ac : AbsolutelyContinuousOnInterval F a 1 :=
    (hQ_ac.prodMk hG_ac).comp_of_contDiffAt (φ := fun p : ℝ × ℝ ↦ p.1 * p.2)
      (fun _ _ ↦ (contDiff_mul (n := 1)).contDiffAt)
  have hae_deriv : ∀ᵐ x, x ∈ Ioo a 1 →
      HasDerivAt F (TauCeti.W1p.gradient q x * G x + Q x * TauCeti.W1p.gradient g x) x := by
    filter_upwards [ae_hasDerivAt_qRep q,
      TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL ha1 g] with x hQ_d hG_d hx
    have hx01 : x ∈ uIoc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one]; exact ⟨lt_of_le_of_lt ha0 hx.1, hx.2.le⟩
    have hxa1 : x ∈ uIoc a 1 := by rw [uIoc_of_le ha1.le]; exact ⟨hx.1, hx.2.le⟩
    exact (hQ_d hx01).mul (hG_d hxa1)
  have hsub_Ioo : Ioo a 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left ha0
  have hG_memLp : MemLp G 2 (volume.restrict (Ioo a 1)) :=
    (Lp.memLp (TauCeti.W1p.value g)).ae_eq
      (TauCeti.W1p.value_ae_eq_intervalRepresentativeL ha1 g)
  have hgradq_meas : AEStronglyMeasurable (TauCeti.W1p.gradient q) (volume.restrict (Ioo a 1)) :=
    (Lp.aestronglyMeasurable (TauCeti.W1p.gradient q)).mono_set hsub_Ioo
  have hgradq_bdd : ∀ᵐ x ∂volume.restrict (Ioo a 1),
      ‖TauCeti.W1p.gradient q x‖ ≤ ‖TauCeti.W1p.gradient q‖ :=
    ae_restrict_of_ae_restrict_of_subset hsub_Ioo
      (MeasureTheory.Lp.ae_norm_le_norm_top (TauCeti.W1p.gradient q))
  have hterm1 : MemLp (fun x ↦ TauCeti.W1p.gradient q x * G x) 2 (volume.restrict (Ioo a 1)) :=
    MemLp.of_le_mul (c := ‖TauCeti.W1p.gradient q‖) hG_memLp
      (hgradq_meas.mul hG_memLp.aestronglyMeasurable)
      (hgradq_bdd.mono fun x hx ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hQ_cont : Continuous Q := (qRep q).continuous.comp continuous_projIcc
  have hterm2 : MemLp (fun x ↦ Q x * TauCeti.W1p.gradient g x) 2 (volume.restrict (Ioo a 1)) :=
    MemLp.of_le_mul (c := ‖qRep q‖) (Lp.memLp (TauCeti.W1p.gradient g))
      (hQ_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (TauCeti.W1p.gradient g)))
      (Filter.Eventually.of_forall fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm (qRep q) _)
          (norm_nonneg _))
  have hderiv_memLp : MemLp (deriv F) 2 (volume.restrict (Ioo a 1)) := by
    refine (hterm1.add hterm2).ae_eq ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact hae_deriv.mono fun x hx hm ↦ (hx hm).deriv.symm
  obtain ⟨p, hp_val, hp_grad⟩ := hF_ac.exists_w1p_value_gradient_ae_eq hderiv_memLp
  let pCont : C(Icc a 1, ℝ) :=
    ⟨fun t ↦ qRep q ⟨t.1, ⟨ha0.trans t.2.1, t.2.2⟩⟩ *
        TauCeti.W1p.intervalRepresentativeL ha1 g t,
      (((qRep q).continuous.comp
        (Continuous.subtype_mk continuous_subtype_val fun t ↦ ⟨ha0.trans t.2.1, t.2.2⟩)).mul
        (TauCeti.W1p.intervalRepresentativeL ha1 g).continuous)⟩
  have hp_rep : TauCeti.W1p.intervalRepresentativeL ha1 p = pCont := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff ha1 p pCont).2
    filter_upwards [hp_val, ae_restrict_mem measurableSet_Ioo] with x hx hm
    rw [hx]
    dsimp only [F, Q, G, pCont, ContinuousMap.coe_mk]
    rw [projIcc_of_mem zero_le_one ⟨ha0.trans hm.1.le, hm.2.le⟩,
      projIcc_of_mem ha1.le ⟨hm.1.le, hm.2.le⟩]
  have hval_g := TauCeti.W1p.value_ae_eq_intervalRepresentativeL ha1 g
  refine ⟨p, fun t ↦ congrArg (fun h : C(Icc a 1, ℝ) ↦ h t) hp_rep, ?_, ?_⟩
  · filter_upwards [hp_val, hval_g] with x hx hvg
    dsimp only [F, Q, G] at hx ⊢; rw [hx, hvg]
  · refine hp_grad.trans ?_
    have hd_ae : deriv F =ᵐ[volume.restrict (Ioo a 1)]
        fun x ↦ TauCeti.W1p.gradient q x * G x + Q x * TauCeti.W1p.gradient g x := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact hae_deriv.mono fun x hx hm ↦ (hx hm).deriv
    refine hd_ae.trans (hval_g.mono fun x hvg ↦ ?_)
    dsimp only [G, Q] at hvg ⊢; rw [hvg]

/-- Canonical product `q · g ∈ H¹(a, 1)` of an axial force profile `q ∈ W^{1,∞}(0, 1)` and
`g ∈ H¹(a, 1)` on any subinterval `(a, 1)` with `0 ≤ a < 1`. -/
def mulAxialOnSubinterval (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (g : TauCeti.W1p volume ⟨Ioo a 1, isOpen_Ioo⟩ 2) :
    TauCeti.W1p volume ⟨Ioo a 1, isOpen_Ioo⟩ 2 :=
  (exists_mulAxialOnSubinterval q ha0 ha1 g).choose

/-- Pointwise evaluation of the continuous representative of `mulAxialOnSubinterval` on `[a, 1]`.
-/
@[grind =] theorem intervalRepresentativeL_mulAxialOnSubinterval
    (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (g : TauCeti.W1p volume ⟨Ioo a 1, isOpen_Ioo⟩ 2) (t : Icc a 1) :
    TauCeti.W1p.intervalRepresentativeL ha1 (mulAxialOnSubinterval q ha0 ha1 g) t =
      qRep q ⟨t.1, ⟨ha0.trans t.2.1, t.2.2⟩⟩ *
        TauCeti.W1p.intervalRepresentativeL ha1 g t :=
  (exists_mulAxialOnSubinterval q ha0 ha1 g).choose_spec.1 t

/-- Left endpoint trace `wRep0` of `mulAxialOnSubinterval` on `(0, 1)`: `(q · g)(0) = q(0) g(0)`.
-/
@[simp] theorem wRep0_mulAxialOnSubinterval
    (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤)
    (g : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    wRep0 (mulAxialOnSubinterval q le_rfl zero_lt_one g) = qAt0 q * wRep0 g := by
  rw [wRep0_apply, intervalRepresentativeL_mulAxialOnSubinterval, qAt0_apply, wRep0_apply]

/-- Right endpoint trace `wRep1` of `mulAxialOnSubinterval` on `(0, 1)`: `(q · g)(1) = q(1) g(1)`.
-/
@[simp] theorem wRep1_mulAxialOnSubinterval
    (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤)
    (g : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    wRep1 (mulAxialOnSubinterval q le_rfl zero_lt_one g) = qAt1 q * wRep1 g := by
  rw [wRep1_apply, intervalRepresentativeL_mulAxialOnSubinterval, qAt1_apply, wRep1_apply]

/-- Almost-everywhere value formula for `mulAxialOnSubinterval` on `(a, 1)`. -/
theorem value_mulAxialOnSubinterval_ae
    (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (g : TauCeti.W1p volume ⟨Ioo a 1, isOpen_Ioo⟩ 2) :
    TauCeti.W1p.value (mulAxialOnSubinterval q ha0 ha1 g) =ᵐ[volume.restrict (Ioo a 1)]
      fun x ↦ qRep q (projIcc 0 1 zero_le_one x) * TauCeti.W1p.value g x :=
  (exists_mulAxialOnSubinterval q ha0 ha1 g).choose_spec.2.1

/-- Almost-everywhere Leibniz weak-derivative formula for `mulAxialOnSubinterval` on `(a, 1)`:
`(q · g)' = q' g + q g'`. -/
theorem gradient_mulAxialOnSubinterval_ae
    (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (g : TauCeti.W1p volume ⟨Ioo a 1, isOpen_Ioo⟩ 2) :
    TauCeti.W1p.gradient (mulAxialOnSubinterval q ha0 ha1 g) =ᵐ[volume.restrict (Ioo a 1)]
      fun x ↦ TauCeti.W1p.gradient q x * TauCeti.W1p.value g x +
        qRep q (projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient g x :=
  (exists_mulAxialOnSubinterval q ha0 ha1 g).choose_spec.2.2

/-- Existence and uniqueness of the `H¹(a, 1)` product `q · g` characterized by its continuous
representative on `[a, 1]`. -/
theorem existsUnique_mulAxialOnSubinterval
    (q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (g : TauCeti.W1p volume ⟨Ioo a 1, isOpen_Ioo⟩ 2) :
    ∃! p : TauCeti.W1p volume ⟨Ioo a 1, isOpen_Ioo⟩ 2,
      ∀ t : Icc a 1,
        TauCeti.W1p.intervalRepresentativeL ha1 p t =
          qRep q ⟨t.1, ⟨ha0.trans t.2.1, t.2.2⟩⟩ *
            TauCeti.W1p.intervalRepresentativeL ha1 g t := by
  refine ⟨mulAxialOnSubinterval q ha0 ha1 g,
    intervalRepresentativeL_mulAxialOnSubinterval q ha0 ha1 g, fun p hp ↦ ?_⟩
  apply TauCeti.W1p.intervalRepresentativeL_injective ha1
  ext t; rw [hp t, intervalRepresentativeL_mulAxialOnSubinterval]

/-! ### 6. Concrete affine and constant axial force witnesses -/

private lemma exists_axialForceAffine (c₀ c₁ : ℝ) :
    ∃ q : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤,
      (∀ t : Icc (0 : ℝ) 1, qRep q t = c₀ + c₁ * t.1) ∧
      TauCeti.W1p.value q =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun x ↦ c₀ + c₁ * x) ∧
      TauCeti.W1p.gradient q =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ c₁ := by
  let f : ℝ → ℝ := fun x ↦ c₀ + c₁ * x
  have hac : AbsolutelyContinuousOnInterval f 0 1 :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn.absolutelyContinuousOnInterval
  have hderiv : deriv f = fun _ ↦ c₁ := by
    ext x
    exact ((((hasDerivAt_id' x).const_mul c₁).const_add c₀).congr_deriv (mul_one c₁)).deriv
  have hmem : MemLp (deriv f) ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [hderiv]; exact memLp_top_const c₁
  obtain ⟨q, hval, hgrad⟩ := hac.exists_w1p_value_gradient_ae_eq hmem
  let qCont : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ c₀ + c₁ * t.1, continuous_const.add (continuous_const.mul continuous_subtype_val)⟩
  have hrep : qRep q = qCont := by
    rw [qRep_eq_iff]
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with x hx hm
    rw [hx, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hm)]; rfl
  refine ⟨q, fun t ↦ congrArg (fun g : C(Icc (0 : ℝ) 1, ℝ) ↦ g t) hrep, hval, ?_⟩
  simpa only [hderiv] using hgrad

/-- Affine axial force profile `q(x) = c₀ + c₁ x` in `W^{1,∞}(0, 1)`. -/
def axialForceAffine (c₀ c₁ : ℝ) : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤ :=
  (exists_axialForceAffine c₀ c₁).choose
/-- Pointwise evaluation of `qRep (axialForceAffine c₀ c₁)` on `[0, 1]`. -/
@[simp, grind =] theorem qRep_axialForceAffine_apply (c₀ c₁ : ℝ) (t : Icc (0 : ℝ) 1) :
    qRep (axialForceAffine c₀ c₁) t = c₀ + c₁ * t.1 :=
  (exists_axialForceAffine c₀ c₁).choose_spec.1 t
/-- Left endpoint trace of `axialForceAffine c₀ c₁`. -/
@[simp, grind =] theorem qAt0_axialForceAffine (c₀ c₁ : ℝ) :
    qAt0 (axialForceAffine c₀ c₁) = c₀ := by simp [qAt0_apply]
/-- Right endpoint trace of `axialForceAffine c₀ c₁`. -/
@[simp, grind =] theorem qAt1_axialForceAffine (c₀ c₁ : ℝ) :
    qAt1 (axialForceAffine c₀ c₁) = c₀ + c₁ := by simp [qAt1_apply]
/-- Almost-everywhere value formula for `axialForceAffine c₀ c₁` on `(0, 1)`. -/
theorem value_axialForceAffine_ae (c₀ c₁ : ℝ) :
    TauCeti.W1p.value (axialForceAffine c₀ c₁) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ c₀ + c₁ * x :=
  (exists_axialForceAffine c₀ c₁).choose_spec.2.1
/-- Almost-everywhere gradient formula for `axialForceAffine c₀ c₁` on `(0, 1)`. -/
theorem gradient_axialForceAffine_ae (c₀ c₁ : ℝ) :
    TauCeti.W1p.gradient (axialForceAffine c₀ c₁) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun _ ↦ c₁ :=
  (exists_axialForceAffine c₀ c₁).choose_spec.2.2
/-- For `0 < c₀` and `0 ≤ c₁`, `axialForceAffine c₀ c₁` satisfies `IsAdmissibleAxialForce` with
bounds `(c₀, c₀ + c₁, c₁)`. -/
theorem isAdmissibleAxialForce_axialForceAffine {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) :
    IsAdmissibleAxialForce (axialForceAffine c₀ c₁) c₀ (c₀ + c₁) c₁ := by
  refine ⟨hc₀, fun t ↦ ?_, (gradient_axialForceAffine_ae c₀ c₁).mono fun _ hx ↦ ?_⟩
  · rw [qRep_axialForceAffine_apply]; exact ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  · rw [hx, abs_of_nonneg hc₁]

/-- Constant axial force profile `q(x) = c₀` in `W^{1,∞}(0, 1)`. -/
def axialForceConst (c₀ : ℝ) : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤ :=
  axialForceAffine c₀ 0
/-- Definitional formula for `axialForceConst`. -/
theorem axialForceConst_def (c₀ : ℝ) : axialForceConst c₀ = axialForceAffine c₀ 0 := by rfl
/-- Pointwise evaluation of `qRep (axialForceConst c₀)` on `[0, 1]`. -/
@[simp, grind =] theorem qRep_axialForceConst_apply (c₀ : ℝ) (t : Icc (0 : ℝ) 1) :
    qRep (axialForceConst c₀) t = c₀ := by simp [axialForceConst_def]
/-- Left endpoint value `qAt0 (axialForceConst c₀) = c₀`. -/
@[simp, grind =] theorem qAt0_axialForceConst (c₀ : ℝ) : qAt0 (axialForceConst c₀) = c₀ := by
  simp [axialForceConst_def]
/-- Right endpoint value `qAt1 (axialForceConst c₀) = c₀`. -/
@[simp, grind =] theorem qAt1_axialForceConst (c₀ : ℝ) : qAt1 (axialForceConst c₀) = c₀ := by
  simp [axialForceConst_def]
/-- The weak gradient of `axialForceConst c₀` vanishes in `L^∞(0, 1)`. -/
@[simp] theorem gradient_axialForceConst (c₀ : ℝ) :
    TauCeti.W1p.gradient (axialForceConst c₀) = 0 := by
  apply Lp.ext
  exact (gradient_axialForceAffine_ae c₀ 0).trans (Lp.coeFn_zero ℝ ⊤ _).symm
/-- Every positive constant axial force `axialForceConst c₀` (`0 < c₀`) satisfies
`IsAdmissibleAxialForce` with bounds `(c₀, c₀, 0)`. -/
theorem isAdmissibleAxialForce_axialForceConst {c₀ : ℝ} (hc₀ : 0 < c₀) :
    IsAdmissibleAxialForce (axialForceConst c₀) c₀ c₀ 0 := by
  simpa only [axialForceConst_def, add_zero] using
    isAdmissibleAxialForce_axialForceAffine hc₀ le_rfl

/-- Concrete non-constant admissible axial force witness `q(x) = 1 + (1 / 2) x` in `W^{1,∞}(0, 1)`.
-/
def axialForceLinearWitness : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤ :=
  axialForceAffine 1 (1 / 2)
/-- Definitional formula for `axialForceLinearWitness`. -/
theorem axialForceLinearWitness_def : axialForceLinearWitness = axialForceAffine 1 (1 / 2) := by
  rfl
/-- Pointwise evaluation of `qRep axialForceLinearWitness` on `[0, 1]`. -/
@[simp, grind =] theorem qRep_axialForceLinearWitness_apply (t : Icc (0 : ℝ) 1) :
    qRep axialForceLinearWitness t = 1 + 1 / 2 * t.1 := qRep_axialForceAffine_apply 1 (1 / 2) t
/-- Left endpoint value `qAt0 axialForceLinearWitness = 1`. -/
@[simp, grind =] theorem qAt0_axialForceLinearWitness : qAt0 axialForceLinearWitness = 1 := by
  rw [axialForceLinearWitness_def, qAt0_axialForceAffine]
/-- Right endpoint value `qAt1 axialForceLinearWitness = 3 / 2`. -/
@[simp, grind =] theorem qAt1_axialForceLinearWitness : qAt1 axialForceLinearWitness = 3 / 2 := by
  rw [axialForceLinearWitness_def, qAt1_axialForceAffine]; norm_num
/-- Non-constant admissibility witness: `axialForceLinearWitness` satisfies
`IsAdmissibleAxialForce` with `q₀ = 1`, `q₁ = 3 / 2`, and `q₂ = 1 / 2`. -/
theorem isAdmissibleAxialForce_axialForceLinearWitness :
    IsAdmissibleAxialForce axialForceLinearWitness 1 (3 / 2) (1 / 2) := by
  rw [axialForceLinearWitness_def, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num]
  exact isAdmissibleAxialForce_axialForceAffine zero_lt_one (by norm_num)
/-- Joint stabilization-threshold witness: for every degenerate weight `σ`, the non-constant
profile `axialForceLinearWitness` (`q₀ = 1`, `q₂ = 1 / 2`) satisfies `upsilonConst σ 1 (1 / 2) < 2`.
-/
theorem upsilonConst_axialForceLinearWitness_lt_two {σ : ℝ → ℝ}
    (hσ : MeasureTheory.IsDegenerateWeight σ) : upsilonConst σ 1 (1 / 2) < 2 := by
  rw [upsilonConst_lt_two_iff hσ]; norm_num

end Papers.arxiv_2512_18179
end
