module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479 (v2),
   https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04479.CrackRegularity
public import Papers.arxiv_2512_04479.HardyCutoffs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.Wkp.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Smooth Double-Well Brittle Potential and Concrete Broken Equilibrium Witnesses

Explicit $C^2(\mathbb{R})$ piecewise-polynomial brittle stored-energy law (`smoothCrackPotential`,
`smoothCrackInvPotential`) whose inverse potential has constant negative modulus $-4\omega^2$ on
$[0, 1/2]$, together with two closed-form broken-equilibrium witnesses in `BarH2` under standard
Lean axioms:

1. **Right end-crack equilibrium (`rightEndCrackBar`, $\lambda = 5$, $\omega = \pi/8$)**:
   $h(y) = y/4 + \sin(\pi y/4)/\pi$ on $[0, 4]$ and $h \equiv 1$ on $[4, 5]$, giving
   $\mathcal{B}_h = [4, 5]$, $\mathcal{G}_h = [0, 4)$, $\mathcal{C}_h = \{4\}$, nondegenerate
   cracks, and measure equilibrium with $\mu = (\pi/8)^2 \, \mathrm{len}|_{(4, 5]}$.
2. **Floating internal unbroken-component equilibrium (`internalComponentBar`, $\lambda = 6$,
   $\omega = \pi/4$)**: $h \equiv 0$ on $[0, 1]$, $h(y) = (y - 1)/4 - \sin(\pi(y - 1)/2)/(2\pi)$
   on $[1, 5]$, and $h \equiv 1$ on $[5, 6]$, giving $\mathcal{B}_h = [0, 1] \cup [5, 6]$,
   $\mathcal{G}_h = (1, 5)$, $\mathcal{C}_h = \{1, 5\}$, nondegenerate cracks, and measure
   equilibrium with $\mu = (\pi/4)^2 \, \mathrm{len}|_{[0, 1) \cup (5, 6]}$.

## Main declarations

* `Papers.arxiv_2512_04479.smoothCrackInvPotential`,
  `Papers.arxiv_2512_04479.smoothCrackInvStress`,
  `Papers.arxiv_2512_04479.smoothCrackInvModulus`,
  `Papers.arxiv_2512_04479.contDiff_smoothCrackInvPotential`,
  `Papers.arxiv_2512_04479.invStress_smoothCrackInvPotential_eq`,
  `Papers.arxiv_2512_04479.invModulus_smoothCrackInvPotential_eq`,
  `Papers.arxiv_2512_04479.smoothCrackInvPotential_of_le_half`,
  `Papers.arxiv_2512_04479.invStress_smoothCrackInvPotential_of_le_half`,
  `Papers.arxiv_2512_04479.invModulus_smoothCrackInvPotential_of_le_half`,
  `Papers.arxiv_2512_04479.smoothCrackPotential`,
  `Papers.arxiv_2512_04479.isBrittlePotential_smoothCrackPotential`,
  `Papers.arxiv_2512_04479.isSmoothInversePotential_smoothCrackPotential`.
* `Papers.arxiv_2512_04479.rightEndCrackFun`, `Papers.arxiv_2512_04479.rightEndCrackBar`,
  `Papers.arxiv_2512_04479.invDefVal_rightEndCrackBar`,
  `Papers.arxiv_2512_04479.invDefStrain_rightEndCrackBar`,
  `Papers.arxiv_2512_04479.invDefCurv_rightEndCrackBar_ae`,
  `Papers.arxiv_2512_04479.rightEndCrackBar_mem_admissibleSet`,
  `Papers.arxiv_2512_04479.brokenSet_rightEndCrackBar`,
  `Papers.arxiv_2512_04479.goodSet_rightEndCrackBar`,
  `Papers.arxiv_2512_04479.crackFaces_rightEndCrackBar`,
  `Papers.arxiv_2512_04479.hasNondegenerateCracks_rightEndCrackBar`,
  `Papers.arxiv_2512_04479.isMeasureEquilibrium_rightEndCrackBar`,
  `Papers.arxiv_2512_04479.isEquilibrium_rightEndCrackBar`.
* `Papers.arxiv_2512_04479.internalComponentFun`,
  `Papers.arxiv_2512_04479.internalComponentBar`,
  `Papers.arxiv_2512_04479.invDefVal_internalComponentBar`,
  `Papers.arxiv_2512_04479.invDefStrain_internalComponentBar`,
  `Papers.arxiv_2512_04479.invDefCurv_internalComponentBar_ae`,
  `Papers.arxiv_2512_04479.internalComponentBar_mem_admissibleSet`,
  `Papers.arxiv_2512_04479.brokenSet_internalComponentBar`,
  `Papers.arxiv_2512_04479.goodSet_internalComponentBar`,
  `Papers.arxiv_2512_04479.crackFaces_internalComponentBar`,
  `Papers.arxiv_2512_04479.hasNondegenerateCracks_internalComponentBar`,
  `Papers.arxiv_2512_04479.isMeasureEquilibrium_internalComponentBar`,
  `Papers.arxiv_2512_04479.isEquilibrium_internalComponentBar`.

## Source correspondence

* `1D_Dissipation.tex`:
  * Section 2.1 (`\eqref{hypo}`), Section 2.2 (`\eqref{EL}`, Theorem 2.1 `\label{jprop}`),
    Section 4.3, and Section 5.3 (broken
    equilibrium configurations `1A` and `2B`): non-vacuity witnesses satisfying
    `IsBrittlePotential`, `IsSmoothInversePotential`, `HasNondegenerateCracks`,
    `IsMeasureEquilibrium`, and `IsEquilibrium`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2512_04479

section BrokenWitnesses

/-! ### 1. Piecewise Calculus, Weak Integration by Parts, and Measure Helpers -/

private lemma hasDerivAt_ite_le_at {f₁ f₂ : ℝ → ℝ} {df₁ df₂ c : ℝ}
    (hf₁ : HasDerivAt f₁ df₁ c) (hf₂ : HasDerivAt f₂ df₂ c)
    (hval : f₁ c = f₂ c) (hder : df₁ = df₂) :
    HasDerivAt (fun t ↦ if t ≤ c then f₁ t else f₂ t) df₁ c := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  refine ⟨(hf₁.tendsto_slope.mono_left
    (nhdsWithin_mono c (s := Iio c) fun t ht ↦ by simp [ht.ne])).congr' ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < c)
    simp [slope_def_field, ht.le]
  · rw [hder]
    refine (hf₂.tendsto_slope.mono_left
      (nhdsWithin_mono c (s := Ioi c) fun t ht ↦ by simp [ht.ne'])).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : c < t)
    simp [slope_def_field, not_le.2 ht, hval]

private lemma hasDerivAt_ite_le {f₁ f₂ df₁ df₂ : ℝ → ℝ} (c : ℝ)
    (hf₁ : ∀ x, HasDerivAt f₁ (df₁ x) x) (hf₂ : ∀ x, HasDerivAt f₂ (df₂ x) x)
    (hval : f₁ c = f₂ c) (hder : df₁ c = df₂ c) (x : ℝ) :
    HasDerivAt (fun t ↦ if t ≤ c then f₁ t else f₂ t)
      (if x ≤ c then df₁ x else df₂ x) x := by
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]
    exact (hf₁ x).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt)
      fun t (ht : t < c) ↦ ite_eq_left ht.le)
  · rw [ite_eq_left le_rfl]
    exact hasDerivAt_ite_le_at (hf₁ x) (hf₂ x) hval hder
  · rw [ite_eq_right hgt.not_ge]
    exact (hf₂ x).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt)
      fun t (ht : c < t) ↦ ite_eq_right ht.not_ge)

private lemma hasDerivAt_ite_le_three {f₁ f₂ f₃ df₁ df₂ df₃ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf₁ : ∀ x, HasDerivAt f₁ (df₁ x) x) (hf₂ : ∀ x, HasDerivAt f₂ (df₂ x) x)
    (hf₃ : ∀ x, HasDerivAt f₃ (df₃ x) x) (hval_a : f₁ a = f₂ a) (hder_a : df₁ a = df₂ a)
    (hval_b : f₂ b = f₃ b) (hder_b : df₂ b = df₃ b) (x : ℝ) :
    HasDerivAt (fun t ↦ if t ≤ a then f₁ t else if t ≤ b then f₂ t else f₃ t)
      (if x ≤ a then df₁ x else if x ≤ b then df₂ x else df₃ x) x := by
  have hg : ∀ t, HasDerivAt (fun s ↦ if s ≤ b then f₂ s else f₃ s)
      (if t ≤ b then df₂ t else df₃ t) t :=
    hasDerivAt_ite_le b hf₂ hf₃ hval_b hder_b
  exact hasDerivAt_ite_le a hf₁ hg
    (by rw [ite_eq_left hab, hval_a]) (by rw [ite_eq_left hab, hder_a]) x

private lemma continuous_ite_le_three {f₁ f₂ f₃ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃)
    (ha : f₁ a = f₂ a) (hb : f₂ b = f₃ b) :
    Continuous (fun t ↦ if t ≤ a then f₁ t else if t ≤ b then f₂ t else f₃ t) :=
  hf₁.if_le (hf₂.if_le hf₃ continuous_id continuous_const fun t ht ↦ ht ▸ hb)
    continuous_id continuous_const fun t ht ↦ by rw [ht, ite_eq_left hab, ha]

private lemma contDiff_two_of_hasDerivAt {f f' f'' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf'' : Continuous f'') :
    ContDiff ℝ 2 f ∧ deriv f = f' ∧ iteratedDeriv 2 f = f'' := by
  have hc1 : ContDiff ℝ 1 f' :=
    contDiff_one_iff_deriv.2 ⟨fun x ↦ (hf' x).differentiableAt,
      (funext fun x ↦ (hf' x).deriv) ▸ hf''⟩
  have hder : deriv f = f' := funext fun x ↦ (hf x).deriv
  have hc2 : ContDiff ℝ 2 f := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun x ↦ (hf x).differentiableAt, by simp, hder ▸ hc1⟩
  have hid2 : iteratedDeriv 2 f = f'' := funext fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hder, (hf' x).deriv]
  exact ⟨hc2, hder, hid2⟩

private lemma hasWeakLineDerivOn_invDefStrain {lam : ℝ} (hlam : 0 < lam) (v : BarH2 lam) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩
      (invDefStrain hlam v) (invDefCurv v) 1 := by
  have h0 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩
      (TauCeti.W1p.value (TauCeti.Wkp.derivW1pL 0 lam 2 v))
      (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 lam 2 v)) 1 := by
    simpa using (TauCeti.W1p.hasWeakFDerivOn
      (TauCeti.Wkp.derivW1pL 0 lam 2 v)).hasWeakLineDerivOn (1 : ℝ)
  exact (h0.congr_ae (by
    rw [TauCeti.Wkp.value_derivW1pL]
    exact gradient_lowerOrder_ae_eq_invDefStrain hlam v)).congr_ae_deriv
    (by rw [funext (invDefCurv_def v)]; exact TauCeti.Wkp.gradient_derivW1pL_ae v)

private lemma ibp_barH2_interval {lam : ℝ} (hlam : 0 < lam) (v : BarH2 lam) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ lam) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    (∫ y in a..b, deriv φ y * invDefStrain hlam v y) + (∫ y in a..b, φ y * invDefCurv v y) =
      φ b * invDefStrain hlam v b - φ a * invDefStrain hlam v a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hsub : Ioo a b ⊆ Ioo 0 lam := fun y hy ↦ ⟨ha.trans_lt hy.1, hy.2.trans_le hb⟩
  have hibp := ((hasWeakLineDerivOn_invDefStrain hlam v).mono
    (show (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo 0 lam, isOpen_Ioo⟩ from
      hsub)).integral_deriv_smul_eq_sub
    (((memLp_invDefCurv v).integrable one_le_two).mono_measure (Measure.restrict_mono hsub le_rfl))
    (continuous_invDefStrain hlam v).continuousOn EventuallyEq.rfl hlt.le hφ
  simp only [smul_eq_mul] at hibp; linarith

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) : (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 h, Measure.ae_ne volume b] with x hx hb hI
  rw [uIoc_of_le hab] at hI; exact hx ⟨hI.1, lt_of_le_of_ne hI.2 hb⟩

private lemma intervalIntegrable_continuous_mul_invDefCurv {lam : ℝ} (ψ : BarH2 lam)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ lam) {K : ℝ → ℝ} (hK : Continuous K) :
    IntervalIntegrable (fun y ↦ K y * invDefCurv ψ y) volume a b := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hK.continuousOn
  have hsub : Ioo a b ⊆ Ioo 0 lam := fun y hy ↦ ⟨ha.trans_lt hy.1, hy.2.trans_le hb⟩
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 ?_
  refine (((memLp_invDefCurv ψ).integrable one_le_two).mono_measure
    (Measure.restrict_mono hsub le_rfl)).bdd_mul (c := C) hK.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  exact hC y (Ioo_subset_Icc_self hy)

private lemma isFiniteMeasure_ofReal_smul_restrict {lam c : ℝ} {S B : Set ℝ}
    (hS_sub_B : S ⊆ B) (hB_sub : B ⊆ Icc 0 lam) :
    IsFiniteMeasure (ENNReal.ofReal c • volume.restrict S) := by
  have hvol : volume S < ⊤ :=
    (measure_mono (hS_sub_B.trans hB_sub)).trans_lt isCompact_Icc.measure_lt_top
  exact ⟨by simpa [Measure.restrict_apply_univ] using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol⟩

private lemma support_smul_restrict_subset {c : ℝ} {S B : Set ℝ}
    (hS_sub_B : S ⊆ B) (hB_closed : IsClosed B) :
    (ENNReal.ofReal c • volume.restrict S).support ⊆ B := by
  refine compl_subset_compl.1 (Measure.subset_compl_support_of_isOpen hB_closed.isOpen_compl ?_)
  have hemp : Bᶜ ∩ S = ∅ := by ext x; simp only [mem_inter_iff, mem_compl_iff,
    mem_empty_iff_false, iff_false, not_and]; exact fun hn hs ↦ hn (hS_sub_B hs)
  simp [Measure.restrict_apply hB_closed.isOpen_compl.measurableSet, hemp]

/-! ### 2. Smooth Piecewise-Polynomial Double-Well Brittle Potential -/

/-- Smooth `C²(ℝ)` piecewise-polynomial inverse potential matching `2 ω^2 H (1 - H)` on
`(-∞, 1/2]`, a quartic bridge on `[1/2, 1]`, and `10 ω^2 H (1 - H)^2` on `[1, ∞)`. -/
def smoothCrackInvPotential (ω H : ℝ) : ℝ :=
  if H ≤ 1 / 2 then 2 * ω ^ 2 * H * (1 - H)
  else if H ≤ 1 then ω ^ 2 * (10 * (1 - H) ^ 2 - 24 * (1 - H) ^ 3 + 16 * (1 - H) ^ 4)
  else 10 * ω ^ 2 * H * (1 - H) ^ 2

theorem smoothCrackInvPotential_def (ω H : ℝ) :
    smoothCrackInvPotential ω H =
      if H ≤ 1 / 2 then 2 * ω ^ 2 * H * (1 - H)
      else if H ≤ 1 then ω ^ 2 * (10 * (1 - H) ^ 2 - 24 * (1 - H) ^ 3 + 16 * (1 - H) ^ 4)
      else 10 * ω ^ 2 * H * (1 - H) ^ 2 := by rfl

/-- Explicit first derivative `S*(H)` of `smoothCrackInvPotential ω`. -/
def smoothCrackInvStress (ω H : ℝ) : ℝ :=
  if H ≤ 1 / 2 then 2 * ω ^ 2 * (1 - 2 * H)
  else if H ≤ 1 then ω ^ 2 * (-20 * (1 - H) + 72 * (1 - H) ^ 2 - 64 * (1 - H) ^ 3)
  else 10 * ω ^ 2 * (1 - H) * (1 - 3 * H)

theorem smoothCrackInvStress_def (ω H : ℝ) :
    smoothCrackInvStress ω H =
      if H ≤ 1 / 2 then 2 * ω ^ 2 * (1 - 2 * H)
      else if H ≤ 1 then ω ^ 2 * (-20 * (1 - H) + 72 * (1 - H) ^ 2 - 64 * (1 - H) ^ 3)
      else 10 * ω ^ 2 * (1 - H) * (1 - 3 * H) := by rfl

/-- Explicit second derivative `M*(H)` of `smoothCrackInvPotential ω`. -/
def smoothCrackInvModulus (ω H : ℝ) : ℝ :=
  if H ≤ 1 / 2 then -(4 * ω ^ 2)
  else if H ≤ 1 then ω ^ 2 * (20 - 144 * (1 - H) + 192 * (1 - H) ^ 2)
  else 10 * ω ^ 2 * (6 * H - 4)

theorem smoothCrackInvModulus_def (ω H : ℝ) :
    smoothCrackInvModulus ω H =
      if H ≤ 1 / 2 then -(4 * ω ^ 2)
      else if H ≤ 1 then ω ^ 2 * (20 - 144 * (1 - H) + 192 * (1 - H) ^ 2)
      else 10 * ω ^ 2 * (6 * H - 4) := by rfl

private lemma smoothCrackInv_pieces (ω : ℝ) :
    ContDiff ℝ 2 (smoothCrackInvPotential ω) ∧
      deriv (smoothCrackInvPotential ω) = smoothCrackInvStress ω ∧
      iteratedDeriv 2 (smoothCrackInvPotential ω) = smoothCrackInvModulus ω := by
  let f₁ : ℝ → ℝ := fun H ↦ 2 * ω ^ 2 * H * (1 - H)
  let f₂ : ℝ → ℝ := fun H ↦ ω ^ 2 * (10 * (1 - H) ^ 2 - 24 * (1 - H) ^ 3 + 16 * (1 - H) ^ 4)
  let f₃ : ℝ → ℝ := fun H ↦ 10 * ω ^ 2 * H * (1 - H) ^ 2
  let df₁ : ℝ → ℝ := fun H ↦ 2 * ω ^ 2 * (1 - 2 * H)
  let df₂ : ℝ → ℝ := fun H ↦ ω ^ 2 * (-20 * (1 - H) + 72 * (1 - H) ^ 2 - 64 * (1 - H) ^ 3)
  let df₃ : ℝ → ℝ := fun H ↦ 10 * ω ^ 2 * (1 - H) * (1 - 3 * H)
  let ddf₁ : ℝ → ℝ := fun _ ↦ -(4 * ω ^ 2)
  let ddf₂ : ℝ → ℝ := fun H ↦ ω ^ 2 * (20 - 144 * (1 - H) + 192 * (1 - H) ^ 2)
  let ddf₃ : ℝ → ℝ := fun H ↦ 10 * ω ^ 2 * (6 * H - 4)
  have h1m : ∀ H : ℝ, HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) H := fun H ↦ by
    simpa using (hasDerivAt_id H).const_sub 1
  have hf₁ : ∀ H, HasDerivAt f₁ (df₁ H) H := fun H ↦ by
    have hd := ((hasDerivAt_id H).const_mul (2 * ω ^ 2)).mul (h1m H)
    refine hd.congr_deriv ?_
    dsimp [df₁]; ring
  have hf₂ : ∀ H, HasDerivAt f₂ (df₂ H) H := fun H ↦ by
    have h2 := ((hasDerivAt_pow 2 (1 - H)).comp H (h1m H)).const_mul 10
    have h3 := ((hasDerivAt_pow 3 (1 - H)).comp H (h1m H)).const_mul 24
    have h4 := ((hasDerivAt_pow 4 (1 - H)).comp H (h1m H)).const_mul 16
    refine (((h2.sub h3).add h4).const_mul (ω ^ 2)).congr_deriv ?_
    dsimp [df₂]; ring
  have hf₃ : ∀ H, HasDerivAt f₃ (df₃ H) H := fun H ↦ by
    have hd := ((hasDerivAt_id H).const_mul (10 * ω ^ 2)).mul
      ((hasDerivAt_pow 2 (1 - H)).comp H (h1m H))
    refine hd.congr_deriv ?_
    dsimp [df₃]; ring
  have hdf₁ : ∀ H, HasDerivAt df₁ (ddf₁ H) H := fun H ↦ by
    have hd := ((hasDerivAt_const H 1).sub ((hasDerivAt_id H).const_mul 2)).const_mul (2 * ω ^ 2)
    refine hd.congr_deriv ?_
    dsimp [ddf₁]; ring
  have hdf₂ : ∀ H, HasDerivAt df₂ (ddf₂ H) H := fun H ↦ by
    have h1 := (h1m H).const_mul (-20)
    have h2 := ((hasDerivAt_pow 2 (1 - H)).comp H (h1m H)).const_mul 72
    have h3 := ((hasDerivAt_pow 3 (1 - H)).comp H (h1m H)).const_mul 64
    refine (((h1.add h2).sub h3).const_mul (ω ^ 2)).congr_deriv ?_
    dsimp [ddf₂]; ring
  have hdf₃ : ∀ H, HasDerivAt df₃ (ddf₃ H) H := fun H ↦ by
    have hd := ((h1m H).const_mul (10 * ω ^ 2)).mul
      ((hasDerivAt_const H 1).sub ((hasDerivAt_id H).const_mul 3))
    refine hd.congr_deriv ?_
    dsimp [ddf₃]; ring
  have hW : ∀ H, HasDerivAt (smoothCrackInvPotential ω) (smoothCrackInvStress ω H) H :=
    hasDerivAt_ite_le_three (by norm_num) hf₁ hf₂ hf₃
      (by ring) (by ring) (by ring) (by ring)
  have hS : ∀ H, HasDerivAt (smoothCrackInvStress ω) (smoothCrackInvModulus ω H) H :=
    hasDerivAt_ite_le_three (by norm_num) hdf₁ hdf₂ hdf₃
      (by ring) (by ring) (by ring) (by ring)
  have hM_cont : Continuous (smoothCrackInvModulus ω) :=
    continuous_ite_le_three (by norm_num) continuous_const (by fun_prop) (by fun_prop)
      (by ring) (by ring)
  exact contDiff_two_of_hasDerivAt hW hS hM_cont

theorem contDiff_smoothCrackInvPotential (ω : ℝ) :
    ContDiff ℝ 2 (smoothCrackInvPotential ω) :=
  (smoothCrackInv_pieces ω).1

theorem invStress_smoothCrackInvPotential_eq (ω H : ℝ) :
    invStress (smoothCrackInvPotential ω) H = smoothCrackInvStress ω H := by
  rw [invStress_def, (smoothCrackInv_pieces ω).2.1]

theorem invModulus_smoothCrackInvPotential_eq (ω H : ℝ) :
    invModulus (smoothCrackInvPotential ω) H = smoothCrackInvModulus ω H := by
  rw [invModulus_def, (smoothCrackInv_pieces ω).2.2]

theorem smoothCrackInvPotential_of_le_half (ω : ℝ) {H : ℝ} (hH : H ≤ 1 / 2) :
    smoothCrackInvPotential ω H = 2 * ω ^ 2 * H * (1 - H) := by
  rw [smoothCrackInvPotential_def, ite_eq_left hH]

theorem invStress_smoothCrackInvPotential_of_le_half (ω : ℝ) {H : ℝ} (hH : H ≤ 1 / 2) :
    invStress (smoothCrackInvPotential ω) H = 2 * ω ^ 2 * (1 - 2 * H) := by
  rw [invStress_smoothCrackInvPotential_eq, smoothCrackInvStress_def, ite_eq_left hH]

theorem invModulus_smoothCrackInvPotential_of_le_half (ω : ℝ) {H : ℝ} (hH : H ≤ 1 / 2) :
    invModulus (smoothCrackInvPotential ω) H = -(4 * ω ^ 2) := by
  rw [invModulus_smoothCrackInvPotential_eq, smoothCrackInvModulus_def, ite_eq_left hH]

/-- Forward brittle potential `W(F) = F * smoothCrackInvPotential ω (1 / F)` on `(0, ∞)`. -/
def smoothCrackPotential (ω F : ℝ) : ℝ := F * smoothCrackInvPotential ω (1 / F)

theorem smoothCrackPotential_def (ω F : ℝ) :
    smoothCrackPotential ω F = F * smoothCrackInvPotential ω (1 / F) := by rfl

private lemma smoothCrackPotential_eq_benchmark_of_Ioc {ω F : ℝ} (hF : F ∈ Ioc 0 1) :
    smoothCrackPotential ω F = 10 * ω ^ 2 * benchmarkPotential F := by
  have h1F : 1 ≤ 1 / F := (one_le_div hF.1).2 hF.2
  rw [smoothCrackPotential_def, smoothCrackInvPotential_def, benchmarkPotential_def]
  rcases eq_or_lt_of_le h1F with h1 | hgt
  · rw [ite_eq_right (by linarith), ite_eq_left h1.symm.le, ← h1]; ring
  · rw [ite_eq_right (by linarith), ite_eq_right hgt.not_ge]
    have hFne : F ≠ 0 := hF.1.ne'
    field_simp [hFne]

private lemma smoothCrackPotential_eq_tail_of_two_le {ω F : ℝ} (hF : 2 ≤ F) :
    smoothCrackPotential ω F = 2 * ω ^ 2 * (1 - 1 / F) := by
  have hpos : 0 < F := by linarith
  have hle : 1 / F ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hF
  rw [smoothCrackPotential_def, smoothCrackInvPotential_of_le_half ω hle]
  have hFne : F ≠ 0 := hpos.ne'
  field_simp [hFne]

/-- `smoothCrackPotential ω` satisfies all brittle-potential hypotheses (`IsBrittlePotential`)
with fracture surface energy `γ = 2 * ω ^ 2` for every `ω > 0`. -/
theorem isBrittlePotential_smoothCrackPotential {ω : ℝ} (hω : 0 < ω) :
    IsBrittlePotential (smoothCrackPotential ω) (2 * ω ^ 2) := by
  obtain ⟨-, -, hbm_top0, -, hbm_anti, -, hbm_1, hbm_pos⟩ :=
    (isBrittlePotential_def benchmarkPotential 1).1 isBrittlePotential_benchmark
  have hcd : ContDiffOn ℝ 2 (smoothCrackPotential ω) (Ioi 0) :=
    (contDiffOn_id.mul ((contDiff_smoothCrackInvPotential ω).comp_contDiffOn
      (contDiffOn_const.div contDiffOn_id fun F (hF : 0 < F) ↦ hF.ne'))).congr
      fun F _ ↦ (smoothCrackPotential_def ω F).symm
  have htop0 : Tendsto (smoothCrackPotential ω) (𝓝[>] 0) atTop := by
    refine (hbm_top0.const_mul_atTop (by positivity : 0 < 10 * ω ^ 2)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with F hF
    exact (smoothCrackPotential_eq_benchmark_of_Ioc (Ioo_subset_Ioc_self hF)).symm
  have htopInf : Tendsto (smoothCrackPotential ω) atTop (𝓝 (2 * ω ^ 2)) := by
    have hlim : Tendsto (fun F : ℝ ↦ 2 * ω ^ 2 * (1 - 1 / F)) atTop (𝓝 (2 * ω ^ 2)) := by
      have h0 := ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).const_mul
        (2 * ω ^ 2)
      simp only [sub_zero, mul_one, ← one_div] at h0
      exact h0
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with F hF
    exact (smoothCrackPotential_eq_tail_of_two_le hF).symm
  have hanti : AntitoneOn (smoothCrackPotential ω) (Ioc 0 1) := by
    intro x hx y hy hxy
    rw [smoothCrackPotential_eq_benchmark_of_Ioc hx, smoothCrackPotential_eq_benchmark_of_Ioc hy]
    exact mul_le_mul_of_nonneg_left (hbm_anti hx hy hxy) (by positivity)
  have hmono : MonotoneOn (smoothCrackPotential ω) (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (hcd.continuousOn.mono fun F (hF : 1 ≤ F) ↦ zero_lt_one.trans_le hF) ?_ ?_
    · rw [interior_Ici]
      exact (hcd.differentiableOn (by norm_num)).mono fun F (hF : 1 < F) ↦ zero_lt_one.trans hF
    · intro F hF
      rw [interior_Ici] at hF
      have hFpos : 0 < F := zero_lt_one.trans hF
      have hd_inv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(F ^ 2)⁻¹) F := by
        simpa only [one_div] using hasDerivAt_inv hFpos.ne'
      have hd_Ws : HasDerivAt (smoothCrackInvPotential ω)
          (smoothCrackInvStress ω (1 / F)) (1 / F) := by
        rw [← invStress_smoothCrackInvPotential_eq]
        exact hasDerivAt_W_star_invStress (contDiff_smoothCrackInvPotential ω) (1 / F)
      have hd_W : HasDerivAt (smoothCrackPotential ω)
          (1 * smoothCrackInvPotential ω (1 / F) +
            F * (smoothCrackInvStress ω (1 / F) * -(F ^ 2)⁻¹)) F :=
        ((hasDerivAt_id F).mul (hd_Ws.comp F hd_inv)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by simp [smoothCrackPotential_def])
      have heq : deriv (smoothCrackPotential ω) F =
          smoothCrackInvPotential ω (1 / F) - (1 / F) * smoothCrackInvStress ω (1 / F) := by
        rw [hd_W.deriv]
        have hFne : F ≠ 0 := hFpos.ne'
        field_simp [hFne]; ring
      rw [heq]
      set H : ℝ := 1 / F
      have hHpos : 0 < H := one_div_pos.2 hFpos
      have hHlt : H < 1 := (div_lt_one hFpos).2 hF
      by_cases hH : H ≤ 1 / 2
      · rw [smoothCrackInvPotential_of_le_half ω hH, smoothCrackInvStress_def, ite_eq_left hH]
        have hsq : 2 * ω ^ 2 * H * (1 - H) - H * (2 * ω ^ 2 * (1 - 2 * H)) =
            2 * ω ^ 2 * H ^ 2 := by ring
        rw [hsq]; positivity
      · push Not at hH
        rw [smoothCrackInvPotential_def, smoothCrackInvStress_def,
          ite_eq_right hH.not_ge, ite_eq_left hHlt.le,
          ite_eq_right hH.not_ge, ite_eq_left hHlt.le]
        set u : ℝ := 1 - H
        have hu_pos : 0 < u := by dsimp [u]; linarith
        have hu_half : u < 1 / 2 := by dsimp [u]; linarith
        have hW_nn : 0 ≤ ω ^ 2 * (10 * u ^ 2 - 24 * u ^ 3 + 16 * u ^ 4) := by
          have hid : 10 * u ^ 2 - 24 * u ^ 3 + 16 * u ^ 4 = u ^ 2 * (1 + (3 - 4 * u) ^ 2) := by
            ring
          rw [hid]; positivity
        have hS_np : ω ^ 2 * (-20 * u + 72 * u ^ 2 - 64 * u ^ 3) ≤ 0 := by
          have hid : -20 * u + 72 * u ^ 2 - 64 * u ^ 3 =
              -(4 * u * (1 - 2 * u) * (5 - 8 * u)) := by ring
          rw [hid]
          have h12 : 0 < 1 - 2 * u := by linarith
          have h58 : 0 < 5 - 8 * u := by linarith
          nlinarith [sq_nonneg ω, mul_pos (mul_pos (by positivity : 0 < 4 * u) h12) h58]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hHpos.le hS_np]
  have hW1 : smoothCrackPotential ω 1 = 0 := by
    rw [smoothCrackPotential_eq_benchmark_of_Ioc (right_mem_Ioc.2 zero_lt_one), hbm_1, mul_zero]
  rw [isBrittlePotential_def]
  refine ⟨by positivity, hcd, htop0, htopInf, hanti, hmono, hW1, fun F hF hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [smoothCrackPotential_eq_benchmark_of_Ioc ⟨hF, hlt.le⟩]
    exact mul_pos (by positivity) (hbm_pos F hF hne)
  · by_cases h2 : 2 ≤ F
    · rw [smoothCrackPotential_eq_tail_of_two_le h2]
      have h1F : 1 / F ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
      nlinarith [sq_pos_of_pos hω]
    · push Not at h2
      have hHpos : 0 < 1 / F := one_div_pos.2 hF
      have hH_gt : 1 / 2 < 1 / F := (one_div_lt_one_div (by norm_num : (0 : ℝ) < 2) hF).2 h2
      have hH_lt : 1 / F < 1 := (div_lt_one hF).2 hgt
      rw [smoothCrackPotential_def, smoothCrackInvPotential_def,
        ite_eq_right hH_gt.not_ge, ite_eq_left hH_lt.le]
      set u : ℝ := 1 - 1 / F
      have hu_pos : 0 < u := by dsimp [u]; linarith
      have hid : 10 * u ^ 2 - 24 * u ^ 3 + 16 * u ^ 4 = u ^ 2 * (1 + (3 - 4 * u) ^ 2) := by ring
      rw [hid]
      have hpos1 : 0 < 1 + (3 - 4 * u) ^ 2 := by positivity
      have hpos2 : 0 < ω ^ 2 * (u ^ 2 * (1 + (3 - 4 * u) ^ 2)) :=
        mul_pos (sq_pos_of_pos hω) (mul_pos (sq_pos_of_pos hu_pos) hpos1)
      exact mul_pos hF hpos2

theorem isSmoothInversePotential_smoothCrackPotential (ω : ℝ) :
    IsSmoothInversePotential (smoothCrackPotential ω) (smoothCrackInvPotential ω) :=
  (isSmoothInversePotential_def _ _).2 ⟨contDiff_smoothCrackInvPotential ω,
    by rw [smoothCrackInvPotential_of_le_half ω (by norm_num)]; ring,
    fun H hH ↦ by rw [smoothCrackPotential_def, one_div_one_div]; field_simp [hH.ne']⟩

/-! ### 3. Concrete Right End-Crack Equilibrium Witness (`lam = 5`, `ω = pi / 8`) -/

/-- Classical `C²(ℝ)` inverse-deformation profile for the right end-crack equilibrium witness at
`lam = 5`: `y / 4 + sin(pi * y / 4) / pi` on `[0, 4]` and constant `1` on `[4, 5]`. -/
def rightEndCrackFun (y : ℝ) : ℝ :=
  if y ≤ 4 then y / 4 + Real.sin (Real.pi * y / 4) / Real.pi else 1

theorem rightEndCrackFun_def (y : ℝ) :
    rightEndCrackFun y =
      if y ≤ 4 then y / 4 + Real.sin (Real.pi * y / 4) / Real.pi else 1 := by rfl

private lemma rightEndCrackFun_pieces :
    ContDiff ℝ 2 rightEndCrackFun ∧
      (∀ y : ℝ, deriv rightEndCrackFun y =
        if y ≤ 4 then (1 / 4) * (1 + Real.cos (Real.pi * y / 4)) else 0) ∧
      (∀ y : ℝ, iteratedDeriv 2 rightEndCrackFun y =
        if y ≤ 4 then -(Real.pi / 16) * Real.sin (Real.pi * y / 4) else 0) := by
  let f₁ : ℝ → ℝ := fun y ↦ y / 4 + Real.sin (Real.pi * y / 4) / Real.pi
  let df₁ : ℝ → ℝ := fun y ↦ (1 / 4) * (1 + Real.cos (Real.pi * y / 4))
  let ddf₁ : ℝ → ℝ := fun y ↦ -(Real.pi / 16) * Real.sin (Real.pi * y / 4)
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hlin : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ Real.pi * t / 4) (Real.pi / 4) y := fun y ↦
    (((hasDerivAt_id y).const_mul Real.pi).div_const 4).congr_deriv (by ring)
  have hf₁ : ∀ y, HasDerivAt f₁ (df₁ y) y := fun y ↦ by
    have h1 := ((hasDerivAt_id y).div_const 4).add
      (((Real.hasDerivAt_sin (Real.pi * y / 4)).comp y (hlin y)).div_const Real.pi)
    refine h1.congr_deriv ?_
    dsimp [df₁]; field_simp [hpi]
  have hdf₁ : ∀ y, HasDerivAt df₁ (ddf₁ y) y := fun y ↦ by
    have h1 := ((hasDerivAt_const y 1).add
      ((Real.hasDerivAt_cos (Real.pi * y / 4)).comp y (hlin y))).const_mul (1 / 4)
    refine h1.congr_deriv ?_
    dsimp [ddf₁]; ring
  have hval4 : f₁ 4 = 1 := by
    dsimp [f₁]
    rw [show Real.pi * 4 / 4 = Real.pi by ring, Real.sin_pi, zero_div, add_zero]
    norm_num
  have hder4 : df₁ 4 = 0 := by
    dsimp [df₁]; rw [show Real.pi * 4 / 4 = Real.pi by ring, Real.cos_pi]; ring
  have hddf4 : ddf₁ 4 = 0 := by
    dsimp [ddf₁]; rw [show Real.pi * 4 / 4 = Real.pi by ring, Real.sin_pi, mul_zero]
  have hf : ∀ y, HasDerivAt rightEndCrackFun
      (if y ≤ 4 then df₁ y else 0) y :=
    hasDerivAt_ite_le 4 hf₁ (fun y ↦ hasDerivAt_const y 1) hval4 hder4
  have hdf : ∀ y, HasDerivAt (fun t ↦ if t ≤ 4 then df₁ t else 0)
      (if y ≤ 4 then ddf₁ y else 0) y :=
    hasDerivAt_ite_le 4 hdf₁ (fun y ↦ hasDerivAt_const y 0) hder4 hddf4
  have hddf_cont : Continuous (fun y : ℝ ↦ if y ≤ 4 then ddf₁ y else 0) :=
    (by dsimp [ddf₁]; fun_prop : Continuous ddf₁).if_le continuous_const continuous_id
      continuous_const fun y hy ↦ hy ▸ hddf4
  obtain ⟨hc2, hd1, hd2⟩ := contDiff_two_of_hasDerivAt hf hdf hddf_cont
  exact ⟨hc2, congrFun hd1, congrFun hd2⟩

private lemma exists_rightEndCrackBar :
    ∃ h : BarH2 5,
      (∀ y ∈ Icc 0 5, invDefVal (show (0 : ℝ) < 5 by norm_num) h y = rightEndCrackFun y) ∧
      (∀ y ∈ Icc 0 5, invDefStrain (show (0 : ℝ) < 5 by norm_num) h y =
        if y ≤ 4 then (1 / 4) * (1 + Real.cos (Real.pi * y / 4)) else 0) ∧
      invDefCurv h =ᵐ[volume.restrict (Ioo 0 5)]
        fun y ↦ if y ≤ 4 then -(Real.pi / 16) * Real.sin (Real.pi * y / 4) else 0 := by
  have h5 : (0 : ℝ) < 5 := by norm_num
  obtain ⟨hc2, hd1, hd2⟩ := rightEndCrackFun_pieces
  obtain ⟨h, hval, hstr, hcurv⟩ := exists_barH2_of_contDiffOn_Icc h5 hc2.contDiffOn
  refine ⟨h, hval, fun y hy ↦ (hstr y hy).trans ?_,
    hcurv.trans (Eventually.of_forall fun y ↦ hd2 y)⟩
  exact ((hc2.differentiable (by norm_num) y).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc h5 y hy)).trans (hd1 y)

/-- Concrete end-crack equilibrium witness at `lam = 5` with crack on `[4, 5]`. -/
def rightEndCrackBar : BarH2 5 := exists_rightEndCrackBar.choose

theorem invDefVal_rightEndCrackBar {y : ℝ} (hy : y ∈ Icc 0 5) :
    invDefVal (show (0 : ℝ) < 5 by norm_num) rightEndCrackBar y = rightEndCrackFun y :=
  exists_rightEndCrackBar.choose_spec.1 y hy

theorem invDefStrain_rightEndCrackBar {y : ℝ} (hy : y ∈ Icc 0 5) :
    invDefStrain (show (0 : ℝ) < 5 by norm_num) rightEndCrackBar y =
      if y ≤ 4 then (1 / 4) * (1 + Real.cos (Real.pi * y / 4)) else 0 :=
  exists_rightEndCrackBar.choose_spec.2.1 y hy

theorem invDefCurv_rightEndCrackBar_ae :
    invDefCurv rightEndCrackBar =ᵐ[volume.restrict (Ioo 0 5)]
      fun y ↦ if y ≤ 4 then -(Real.pi / 16) * Real.sin (Real.pi * y / 4) else 0 :=
  exists_rightEndCrackBar.choose_spec.2.2

private lemma rightEndCrack_strain_bounds {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 4) :
    0 ≤ (1 / 4) * (1 + Real.cos (Real.pi * y / 4)) ∧
      (1 / 4) * (1 + Real.cos (Real.pi * y / 4)) ≤ 1 / 2 ∧
      (y < 4 → 0 < (1 / 4) * (1 + Real.cos (Real.pi * y / 4))) := by
  have hcos_eq : (1 / 4) * (1 + Real.cos (Real.pi * y / 4)) =
      (1 / 2) * Real.cos (Real.pi * y / 8) ^ 2 := by
    have h2 := Real.cos_two_mul (Real.pi * y / 8)
    rw [show 2 * (Real.pi * y / 8) = Real.pi * y / 4 by ring] at h2
    linarith
  refine ⟨by rw [hcos_eq]; positivity,
    by linarith [Real.cos_le_one (Real.pi * y / 4)], fun hlt ↦ ?_⟩
  rw [hcos_eq]
  have hpos_cos : 0 < Real.cos (Real.pi * y / 8) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos, hy.1], by nlinarith [Real.pi_pos]⟩
  positivity

private lemma invDefStrain_rightEndCrackBar_le_half {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 5) :
    invDefStrain (show (0 : ℝ) < 5 by norm_num) rightEndCrackBar y ≤ 1 / 2 := by
  rw [invDefStrain_rightEndCrackBar hy]
  by_cases h4 : y ≤ 4
  · rw [ite_eq_left h4]; exact (rightEndCrack_strain_bounds ⟨hy.1, h4⟩).2.1
  · rw [ite_eq_right h4]; norm_num

theorem rightEndCrackBar_mem_admissibleSet :
    rightEndCrackBar ∈ admissibleSet (show (0 : ℝ) < 5 by norm_num) := by
  rw [mem_admissibleSet_iff]
  refine ⟨?_, ?_, fun y hy ↦ ?_⟩
  · rw [invDefVal_rightEndCrackBar (left_mem_Icc.2 (by norm_num)), rightEndCrackFun_def,
      ite_eq_left (by norm_num)]
    norm_num [Real.sin_zero]
  · rw [invDefVal_rightEndCrackBar (right_mem_Icc.2 (by norm_num)), rightEndCrackFun_def,
      ite_eq_right (by norm_num)]
  · rw [invDefStrain_rightEndCrackBar hy]
    by_cases h4 : y ≤ 4
    · rw [ite_eq_left h4]; exact (rightEndCrack_strain_bounds ⟨hy.1, h4⟩).1
    · rw [ite_eq_right h4]

theorem brokenSet_rightEndCrackBar :
    brokenSet (by norm_num) rightEndCrackBar = Icc 4 5 := by
  ext y; simp only [mem_brokenSet_iff, mem_Icc]
  constructor
  · rintro ⟨hy, hstr⟩
    rw [invDefStrain_rightEndCrackBar hy] at hstr
    refine ⟨?_, hy.2⟩
    by_contra hlt; push Not at hlt
    rw [ite_eq_left hlt.le] at hstr
    exact (rightEndCrack_strain_bounds ⟨hy.1, hlt.le⟩).2.2 hlt |>.ne' hstr
  · rintro ⟨h4y, hy5⟩
    have hy : y ∈ Icc (0 : ℝ) 5 := ⟨by linarith, hy5⟩
    refine ⟨hy, ?_⟩
    rw [invDefStrain_rightEndCrackBar hy]
    rcases eq_or_lt_of_le h4y with rfl | hlt
    · rw [ite_eq_left le_rfl, show Real.pi * 4 / 4 = Real.pi by ring, Real.cos_pi]; ring
    · rw [ite_eq_right hlt.not_ge]

theorem goodSet_rightEndCrackBar :
    goodSet (by norm_num) rightEndCrackBar = Ico 0 4 := by
  rw [goodSet_def, brokenSet_rightEndCrackBar]
  ext y; simp only [Set.mem_sdiff, mem_Icc, mem_Ico]
  exact ⟨fun ⟨⟨h0, h5⟩, hnot⟩ ↦ ⟨h0, lt_of_not_ge fun h4 ↦ hnot ⟨h4, h5⟩⟩,
    fun ⟨h0, h4⟩ ↦ ⟨⟨h0, by linarith⟩, fun ⟨h4', _⟩ ↦ by linarith⟩⟩

theorem crackFaces_rightEndCrackBar :
    crackFaces (by norm_num) rightEndCrackBar = {4} := by
  rw [crackFaces_eq_brokenSet_inter_closure_goodSet, brokenSet_rightEndCrackBar,
    goodSet_rightEndCrackBar, closure_Ico (by norm_num : (0 : ℝ) ≠ 4)]
  ext y; simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
  exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h2⟩⟩ ↦ le_antisymm h2 h1, by rintro rfl; norm_num⟩

theorem hasNondegenerateCracks_rightEndCrackBar :
    HasNondegenerateCracks (by norm_num) rightEndCrackBar := by
  rw [hasNondegenerateCracks_def]
  intro y_c hy_c
  rw [crackFaces_rightEndCrackBar, mem_singleton_iff] at hy_c
  subst hy_c
  refine ⟨1, zero_lt_one, fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩, Or.inl ⟨?_, ?_⟩⟩
  · rw [brokenSet_rightEndCrackBar]; intro z hz; exact ⟨hz.1, by linarith [hz.2]⟩
  · rw [goodSet_rightEndCrackBar]; intro z hz; exact ⟨by linarith [hz.1], hz.2⟩

theorem isMeasureEquilibrium_rightEndCrackBar :
    IsMeasureEquilibrium 1 (smoothCrackInvPotential (Real.pi / 8)) (by norm_num)
      rightEndCrackBar (ENNReal.ofReal ((Real.pi / 8) ^ 2) • volume.restrict (Ioc 4 5)) := by
  have h5 : (0 : ℝ) < 5 := by norm_num
  let ω := Real.pi / 8
  let μ : Measure ℝ := ENNReal.ofReal (ω ^ 2) • volume.restrict (Ioc 4 5)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_ofReal_smul_restrict
    (B := Icc 4 5) Ioc_subset_Icc_self fun _ hz ↦ ⟨by linarith [hz.1], hz.2⟩
  have hreg : μ.Regular := Measure.Regular.smul (by simp)
  have hsupp : μ.support ⊆ brokenSet h5 rightEndCrackBar := by
    rw [brokenSet_rightEndCrackBar]
    exact support_smul_restrict_subset Ioc_subset_Icc_self isClosed_Icc
  rw [isMeasureEquilibrium_def]
  refine ⟨rightEndCrackBar_mem_admissibleSet, hfin, hreg, hsupp, fun ψ hψ ↦ ?_⟩
  obtain ⟨hψ0, hψ5⟩ := (mem_testSubmodule_iff h5 ψ).1 hψ
  have hRHS : ∫ y in brokenSet h5 rightEndCrackBar, invDefStrain h5 ψ y ∂μ =
      -(ω ^ 2 * invDefVal h5 ψ 4) := by
    rw [brokenSet_rightEndCrackBar]
    dsimp [μ]
    rw [Measure.restrict_smul, Measure.restrict_restrict isClosed_Icc.measurableSet,
      inter_eq_right.2 Ioc_subset_Icc_self, MeasureTheory.integral_smul_measure,
      ENNReal.toReal_ofReal (sq_nonneg ω), smul_eq_mul,
      ← intervalIntegral.integral_of_le (by norm_num : (4 : ℝ) ≤ 5),
      integral_invDefStrain_eq_sub h5 ψ (by norm_num) (right_mem_Icc.2 h5.le), hψ5, zero_sub]
    ring
  let F : ℝ → ℝ := fun y ↦ 1 ^ 2 * invDefCurv rightEndCrackBar y * invDefCurv ψ y +
    invStress (smoothCrackInvPotential ω) (invDefStrain h5 rightEndCrackBar y) *
      invDefStrain h5 ψ y
  have hF_int : IntervalIntegrable F volume 0 5 := by
    have h1 : IntervalIntegrable (fun y ↦ 1 ^ 2 * invDefCurv rightEndCrackBar y * invDefCurv ψ y)
        volume 0 5 :=
      ((intervalIntegrable_invDefCurv_mul h5 rightEndCrackBar ψ).const_mul (1 ^ 2)).congr
        fun _ _ ↦ by ring
    have h2 : IntervalIntegrable (fun y ↦ invStress (smoothCrackInvPotential ω)
        (invDefStrain h5 rightEndCrackBar y) * invDefStrain h5 ψ y) volume 0 5 :=
      (((continuous_invStress (contDiff_smoothCrackInvPotential ω)).comp
        (continuous_invDefStrain h5 rightEndCrackBar)).mul
        (continuous_invDefStrain h5 ψ)).intervalIntegrable 0 5
    exact h1.add h2
  have hsplit : ∫ y in (0 : ℝ)..5, F y =
      (∫ y in (0 : ℝ)..4, F y) + ∫ y in (4 : ℝ)..5, F y :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hF_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ⟨by norm_num, by norm_num⟩))
      (hF_int.mono_set (uIcc_subset_uIcc ⟨by norm_num, by norm_num⟩ right_mem_uIcc))).symm
  let K₂ : ℝ → ℝ := fun y ↦ -(Real.pi / 16) * Real.sin (Real.pi * y / 4)
  have hK₂_c1 : ContDiff ℝ 1 K₂ := by dsimp [K₂]; fun_prop
  have hK₂_d : ∀ y, deriv K₂ y = -(ω ^ 2) * Real.cos (Real.pi * y / 4) := fun y ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 4) (Real.pi / 4) y :=
      (((hasDerivAt_id y).const_mul Real.pi).div_const 4).congr_deriv (by ring)
    have hd : HasDerivAt K₂ (-(ω ^ 2) * Real.cos (Real.pi * y / 4)) y :=
      (((Real.hasDerivAt_sin (Real.pi * y / 4)).comp y hlin).const_mul
        (-(Real.pi / 16))).congr_deriv (by dsimp [ω]; ring)
    exact hd.deriv
  have hibp := ibp_barH2_interval h5 ψ le_rfl (by norm_num : (0 : ℝ) ≤ 4) (by norm_num) hK₂_c1
  have hK₂_0 : K₂ 0 = 0 := by dsimp [K₂]; simp [Real.sin_zero]
  have hK₂_4 : K₂ 4 = 0 := by
    dsimp [K₂]; rw [show Real.pi * 4 / 4 = Real.pi by ring, Real.sin_pi, mul_zero]
  rw [hK₂_0, hK₂_4, zero_mul, zero_mul, sub_self] at hibp
  have h04 : ∫ y in (0 : ℝ)..4, F y = ω ^ 2 * invDefVal h5 ψ 4 := by
    have hc1 : ∫ y in (0 : ℝ)..4, F y =
        (∫ y in (0 : ℝ)..4, K₂ y * invDefCurv ψ y) +
        ∫ y in (0 : ℝ)..4,
          invStress (smoothCrackInvPotential ω) (invDefStrain h5 rightEndCrackBar y) *
            invDefStrain h5 ψ y := by
      have hi1 : IntervalIntegrable (fun y ↦ K₂ y * invDefCurv ψ y) volume 0 4 :=
        intervalIntegrable_continuous_mul_invDefCurv ψ le_rfl (by norm_num) (by norm_num)
          hK₂_c1.continuous
      have hi2 : IntervalIntegrable (fun y ↦ invStress (smoothCrackInvPotential ω)
          (invDefStrain h5 rightEndCrackBar y) * invDefStrain h5 ψ y) volume 0 4 :=
        (((continuous_invStress (contDiff_smoothCrackInvPotential ω)).comp
          (continuous_invDefStrain h5 rightEndCrackBar)).mul
          (continuous_invDefStrain h5 ψ)).intervalIntegrable 0 4
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral_congr_Ioo (by norm_num) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (show Ioo (0 : ℝ) 4 ⊆ Ioo 0 5 from fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩)
          invDefCurv_rightEndCrackBar_ae,
        ae_restrict_mem measurableSet_Ioo] with y hcy hy
      dsimp [F, K₂]; rw [hcy, ite_eq_left hy.2.le]; ring
    have hc2 : ∫ y in (0 : ℝ)..4,
          invStress (smoothCrackInvPotential ω) (invDefStrain h5 rightEndCrackBar y) *
            invDefStrain h5 ψ y =
        ∫ y in (0 : ℝ)..4, ω ^ 2 * (1 - Real.cos (Real.pi * y / 4)) * invDefStrain h5 ψ y := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at hy
      have hy5 : y ∈ Icc (0 : ℝ) 5 := ⟨hy.1, by linarith [hy.2]⟩
      rw [invStress_smoothCrackInvPotential_of_le_half ω
          (invDefStrain_rightEndCrackBar_le_half hy5),
        invDefStrain_rightEndCrackBar hy5, ite_eq_left hy.2]
      ring
    have hsum : (∫ y in (0 : ℝ)..4,
          ω ^ 2 * (1 - Real.cos (Real.pi * y / 4)) * invDefStrain h5 ψ y) -
        (∫ y in (0 : ℝ)..4, deriv K₂ y * invDefStrain h5 ψ y) =
        ∫ y in (0 : ℝ)..4, ω ^ 2 * invDefStrain h5 ψ y := by
      have hi1 : IntervalIntegrable (fun y ↦ deriv K₂ y * invDefStrain h5 ψ y) volume 0 4 :=
        ((hK₂_c1.continuous_deriv le_rfl).mul (continuous_invDefStrain h5 ψ)).intervalIntegrable 0 4
      have hi2 : IntervalIntegrable
          (fun y ↦ ω ^ 2 * (1 - Real.cos (Real.pi * y / 4)) * invDefStrain h5 ψ y) volume 0 4 :=
        (((continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp
          ((continuous_const.mul continuous_id).div_const 4)))).mul
          (continuous_invDefStrain h5 ψ))).intervalIntegrable 0 4
      rw [← intervalIntegral.integral_sub hi2 hi1]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [hK₂_d y]; ring
    have hint : ∫ y in (0 : ℝ)..4, ω ^ 2 * invDefStrain h5 ψ y = ω ^ 2 * invDefVal h5 ψ 4 := by
      rw [intervalIntegral.integral_const_mul,
        integral_invDefStrain_eq_sub h5 ψ (left_mem_Icc.2 h5.le) (by norm_num), hψ0, sub_zero]
    linarith
  have h45 : ∫ y in (4 : ℝ)..5, F y = -(2 * ω ^ 2 * invDefVal h5 ψ 4) := by
    have hc : ∫ y in (4 : ℝ)..5, F y = ∫ y in (4 : ℝ)..5, 2 * ω ^ 2 * invDefStrain h5 ψ y := by
      refine intervalIntegral_congr_Ioo (by norm_num) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (show Ioo (4 : ℝ) 5 ⊆ Ioo 0 5 from fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩)
          invDefCurv_rightEndCrackBar_ae,
        ae_restrict_mem measurableSet_Ioo] with y hcy hy
      have hy5 : y ∈ Icc (0 : ℝ) 5 := ⟨by linarith [hy.1], hy.2.le⟩
      have hstr0 : invDefStrain h5 rightEndCrackBar y = 0 := by
        rw [invDefStrain_rightEndCrackBar hy5, ite_eq_right hy.1.not_ge]
      dsimp [F]
      rw [hcy, ite_eq_right hy.1.not_ge, hstr0,
        invStress_smoothCrackInvPotential_of_le_half ω (by norm_num)]
      ring
    rw [hc, intervalIntegral.integral_const_mul,
      integral_invDefStrain_eq_sub h5 ψ (by norm_num) (right_mem_Icc.2 h5.le), hψ5, zero_sub]
    ring
  rw [firstVariation_def]
  change ∫ y in (0 : ℝ)..5, F y = _
  linarith

theorem isEquilibrium_rightEndCrackBar :
    IsEquilibrium 1 (smoothCrackInvPotential (Real.pi / 8)) (by norm_num) rightEndCrackBar :=
  isMeasureEquilibrium_rightEndCrackBar.isEquilibrium

/-! ### 4. Concrete Floating-Component Equilibrium Witness (`lam = 6`, `ω = pi / 4`) -/

/-- Classical `C²(ℝ)` inverse-deformation profile for the floating-component equilibrium witness
at `lam = 6`: constant `0` on `[0, 1]`, `(y - 1) / 4 - sin(pi * (y - 1) / 2) / (2 * pi)` on
`[1, 5]`, and constant `1` on `[5, 6]`. -/
def internalComponentFun (y : ℝ) : ℝ :=
  if y ≤ 1 then 0
  else if y ≤ 5 then (y - 1) / 4 - Real.sin (Real.pi * (y - 1) / 2) / (2 * Real.pi)
  else 1

theorem internalComponentFun_def (y : ℝ) :
    internalComponentFun y =
      if y ≤ 1 then 0
      else if y ≤ 5 then (y - 1) / 4 - Real.sin (Real.pi * (y - 1) / 2) / (2 * Real.pi)
      else 1 := by rfl

private lemma internalComponentFun_pieces :
    ContDiff ℝ 2 internalComponentFun ∧
      (∀ y : ℝ, deriv internalComponentFun y =
        if y ≤ 1 then 0
        else if y ≤ 5 then (1 / 4) * (1 - Real.cos (Real.pi * (y - 1) / 2)) else 0) ∧
      (∀ y : ℝ, iteratedDeriv 2 internalComponentFun y =
        if y ≤ 1 then 0
        else if y ≤ 5 then (Real.pi / 8) * Real.sin (Real.pi * (y - 1) / 2) else 0) := by
  let f₂ : ℝ → ℝ := fun y ↦ (y - 1) / 4 - Real.sin (Real.pi * (y - 1) / 2) / (2 * Real.pi)
  let df₂ : ℝ → ℝ := fun y ↦ (1 / 4) * (1 - Real.cos (Real.pi * (y - 1) / 2))
  let ddf₂ : ℝ → ℝ := fun y ↦ (Real.pi / 8) * Real.sin (Real.pi * (y - 1) / 2)
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hlin : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ Real.pi * (t - 1) / 2) (Real.pi / 2) y := fun y ↦
    (((((hasDerivAt_id y).sub_const 1).const_mul Real.pi).div_const 2)).congr_deriv (by ring)
  have hf₂ : ∀ y, HasDerivAt f₂ (df₂ y) y := fun y ↦ by
    have h1 := (((hasDerivAt_id y).sub_const 1).div_const 4).sub
      (((Real.hasDerivAt_sin (Real.pi * (y - 1) / 2)).comp y (hlin y)).div_const (2 * Real.pi))
    refine h1.congr_deriv ?_
    dsimp [df₂]; field_simp [hpi]; ring
  have hdf₂ : ∀ y, HasDerivAt df₂ (ddf₂ y) y := fun y ↦ by
    have h1 := ((hasDerivAt_const y 1).sub
      ((Real.hasDerivAt_cos (Real.pi * (y - 1) / 2)).comp y (hlin y))).const_mul (1 / 4)
    refine h1.congr_deriv ?_
    dsimp [ddf₂]; ring
  have hv1 : f₂ 1 = 0 := by dsimp [f₂]; simp [Real.sin_zero]
  have hd1 : df₂ 1 = 0 := by dsimp [df₂]; simp [Real.cos_zero]
  have hdd1 : ddf₂ 1 = 0 := by dsimp [ddf₂]; simp [Real.sin_zero]
  have hv5 : f₂ 5 = 1 := by
    dsimp [f₂]
    rw [show Real.pi * (5 - 1) / 2 = 2 * Real.pi by ring, Real.sin_two_pi, zero_div, sub_zero]
    norm_num
  have hd5 : df₂ 5 = 0 := by
    dsimp [df₂]
    rw [show Real.pi * (5 - 1) / 2 = 2 * Real.pi by ring, Real.cos_two_pi]; ring
  have hdd5 : ddf₂ 5 = 0 := by
    dsimp [ddf₂]
    rw [show Real.pi * (5 - 1) / 2 = 2 * Real.pi by ring, Real.sin_two_pi, mul_zero]
  have hf : ∀ y, HasDerivAt internalComponentFun
      (if y ≤ 1 then 0 else if y ≤ 5 then df₂ y else 0) y :=
    hasDerivAt_ite_le_three (by norm_num) (fun y ↦ hasDerivAt_const y 0) hf₂
      (fun y ↦ hasDerivAt_const y 1) hv1.symm hd1.symm hv5 hd5
  have hdf : ∀ y, HasDerivAt
      (fun t ↦ if t ≤ 1 then 0 else if t ≤ 5 then df₂ t else 0)
      (if y ≤ 1 then 0 else if y ≤ 5 then ddf₂ y else 0) y :=
    hasDerivAt_ite_le_three (by norm_num) (fun y ↦ hasDerivAt_const y 0) hdf₂
      (fun y ↦ hasDerivAt_const y 0) hd1.symm hdd1.symm hd5 hdd5
  have hddf_cont : Continuous (fun y : ℝ ↦
      if y ≤ 1 then 0 else if y ≤ 5 then ddf₂ y else 0) :=
    continuous_ite_le_three (by norm_num) continuous_const
      (by dsimp [ddf₂]; fun_prop) continuous_const hdd1.symm hdd5
  obtain ⟨hc2, hd1', hd2'⟩ := contDiff_two_of_hasDerivAt hf hdf hddf_cont
  exact ⟨hc2, congrFun hd1', congrFun hd2'⟩

private lemma exists_internalComponentBar :
    ∃ h : BarH2 6,
      (∀ y ∈ Icc 0 6,
        invDefVal (show (0 : ℝ) < 6 by norm_num) h y = internalComponentFun y) ∧
      (∀ y ∈ Icc 0 6, invDefStrain (show (0 : ℝ) < 6 by norm_num) h y =
        if y ≤ 1 then 0
        else if y ≤ 5 then (1 / 4) * (1 - Real.cos (Real.pi * (y - 1) / 2)) else 0) ∧
      invDefCurv h =ᵐ[volume.restrict (Ioo 0 6)]
        fun y ↦ if y ≤ 1 then 0
          else if y ≤ 5 then (Real.pi / 8) * Real.sin (Real.pi * (y - 1) / 2) else 0 := by
  have h6 : (0 : ℝ) < 6 := by norm_num
  obtain ⟨hc2, hd1, hd2⟩ := internalComponentFun_pieces
  obtain ⟨h, hval, hstr, hcurv⟩ := exists_barH2_of_contDiffOn_Icc h6 hc2.contDiffOn
  refine ⟨h, hval, fun y hy ↦ (hstr y hy).trans ?_,
    hcurv.trans (Eventually.of_forall fun y ↦ hd2 y)⟩
  exact ((hc2.differentiable (by norm_num) y).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc h6 y hy)).trans (hd1 y)

/-- Concrete floating-component equilibrium witness at `lam = 6` with cracks `[0, 1]` and
`[5, 6]`. -/
def internalComponentBar : BarH2 6 := exists_internalComponentBar.choose

theorem invDefVal_internalComponentBar {y : ℝ} (hy : y ∈ Icc 0 6) :
    invDefVal (show (0 : ℝ) < 6 by norm_num) internalComponentBar y =
      internalComponentFun y :=
  exists_internalComponentBar.choose_spec.1 y hy

theorem invDefStrain_internalComponentBar {y : ℝ} (hy : y ∈ Icc 0 6) :
    invDefStrain (show (0 : ℝ) < 6 by norm_num) internalComponentBar y =
      if y ≤ 1 then 0
      else if y ≤ 5 then (1 / 4) * (1 - Real.cos (Real.pi * (y - 1) / 2)) else 0 :=
  exists_internalComponentBar.choose_spec.2.1 y hy

theorem invDefCurv_internalComponentBar_ae :
    invDefCurv internalComponentBar =ᵐ[volume.restrict (Ioo 0 6)]
      fun y ↦ if y ≤ 1 then 0
        else if y ≤ 5 then (Real.pi / 8) * Real.sin (Real.pi * (y - 1) / 2) else 0 :=
  exists_internalComponentBar.choose_spec.2.2

private lemma internalComponent_strain_bounds {y : ℝ} (_hy : y ∈ Icc (1 : ℝ) 5) :
    0 ≤ (1 / 4) * (1 - Real.cos (Real.pi * (y - 1) / 2)) ∧
      (1 / 4) * (1 - Real.cos (Real.pi * (y - 1) / 2)) ≤ 1 / 2 ∧
      (1 < y → y < 5 → 0 < (1 / 4) * (1 - Real.cos (Real.pi * (y - 1) / 2))) := by
  have hcos_eq : (1 / 4) * (1 - Real.cos (Real.pi * (y - 1) / 2)) =
      (1 / 2) * Real.sin (Real.pi * (y - 1) / 4) ^ 2 := by
    have h2 := Real.cos_two_mul' (Real.pi * (y - 1) / 4)
    have h1 := Real.sin_sq_add_cos_sq (Real.pi * (y - 1) / 4)
    rw [show 2 * (Real.pi * (y - 1) / 4) = Real.pi * (y - 1) / 2 by ring] at h2
    linarith
  refine ⟨by rw [hcos_eq]; positivity,
    by linarith [Real.neg_one_le_cos (Real.pi * (y - 1) / 2)], fun hy1 hy5 ↦ ?_⟩
  rw [hcos_eq]
  have hpos_sin : 0 < Real.sin (Real.pi * (y - 1) / 4) := Real.sin_pos_of_pos_of_lt_pi
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  positivity

private lemma invDefStrain_internalComponentBar_le_half {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 6) :
    invDefStrain (show (0 : ℝ) < 6 by norm_num) internalComponentBar y ≤ 1 / 2 := by
  rw [invDefStrain_internalComponentBar hy]
  split_ifs with h1 h5
  · norm_num
  · exact (internalComponent_strain_bounds ⟨not_le.1 h1 |>.le, h5⟩).2.1
  · norm_num

theorem internalComponentBar_mem_admissibleSet :
    internalComponentBar ∈ admissibleSet (show (0 : ℝ) < 6 by norm_num) := by
  rw [mem_admissibleSet_iff]
  refine ⟨?_, ?_, fun y hy ↦ ?_⟩
  · rw [invDefVal_internalComponentBar (left_mem_Icc.2 (by norm_num)),
      internalComponentFun_def, ite_eq_left (by norm_num)]
  · rw [invDefVal_internalComponentBar (right_mem_Icc.2 (by norm_num)),
      internalComponentFun_def, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  · rw [invDefStrain_internalComponentBar hy]
    split_ifs with h1 h5
    · exact le_rfl
    · exact (internalComponent_strain_bounds ⟨not_le.1 h1 |>.le, h5⟩).1
    · exact le_rfl

theorem brokenSet_internalComponentBar :
    brokenSet (by norm_num) internalComponentBar = Icc 0 1 ∪ Icc 5 6 := by
  ext y; simp only [mem_brokenSet_iff, mem_union, mem_Icc]
  constructor
  · rintro ⟨hy, hstr⟩
    rw [invDefStrain_internalComponentBar hy] at hstr
    by_cases h1 : y ≤ 1
    · exact Or.inl ⟨hy.1, h1⟩
    · by_cases h5 : y ≤ 5
      · rw [ite_eq_right h1, ite_eq_left h5] at hstr
        rcases eq_or_lt_of_le h5 with rfl | hy5
        · exact Or.inr ⟨le_rfl, by norm_num⟩
        · exact False.elim ((internalComponent_strain_bounds
            ⟨not_le.1 h1 |>.le, h5⟩).2.2 (not_le.1 h1) hy5 |>.ne' hstr)
      · exact Or.inr ⟨not_le.1 h5 |>.le, hy.2⟩
  · rintro (⟨h0, h1⟩ | ⟨h5, h6⟩)
    · have hy : y ∈ Icc (0 : ℝ) 6 := ⟨h0, by linarith⟩
      refine ⟨hy, ?_⟩
      rw [invDefStrain_internalComponentBar hy, ite_eq_left h1]
    · have hy : y ∈ Icc (0 : ℝ) 6 := ⟨by linarith, h6⟩
      refine ⟨hy, ?_⟩
      rw [invDefStrain_internalComponentBar hy, ite_eq_right (by linarith : ¬ y ≤ 1)]
      rcases eq_or_lt_of_le h5 with rfl | hgt
      · rw [ite_eq_left le_rfl, show Real.pi * (5 - 1) / 2 = 2 * Real.pi by ring,
          Real.cos_two_pi]; ring
      · rw [ite_eq_right hgt.not_ge]

theorem goodSet_internalComponentBar :
    goodSet (by norm_num) internalComponentBar = Ioo 1 5 := by
  rw [goodSet_def, brokenSet_internalComponentBar]
  ext y; simp only [Set.mem_sdiff, mem_union, mem_Icc, mem_Ioo]
  exact ⟨fun ⟨⟨h0, h6⟩, hnot⟩ ↦ ⟨lt_of_not_ge fun h1 ↦ hnot (Or.inl ⟨h0, h1⟩),
      lt_of_not_ge fun h5 ↦ hnot (Or.inr ⟨h5, h6⟩)⟩,
    fun ⟨h1, h5⟩ ↦ ⟨⟨by linarith, by linarith⟩, by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith⟩⟩

theorem crackFaces_internalComponentBar :
    crackFaces (by norm_num) internalComponentBar = {1, 5} := by
  rw [crackFaces_eq_brokenSet_inter_closure_goodSet, brokenSet_internalComponentBar,
    goodSet_internalComponentBar, closure_Ioo (by norm_num : (1 : ℝ) ≠ 5)]
  ext y; simp only [mem_inter_iff, mem_union, mem_Icc, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, h1⟩ | ⟨h5, _⟩, ⟨h1', h5'⟩⟩
    · exact Or.inl (le_antisymm h1 h1')
    · exact Or.inr (le_antisymm h5' h5)
  · rintro (rfl | rfl)
    · exact ⟨Or.inl ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩
    · exact ⟨Or.inr ⟨le_rfl, by norm_num⟩, ⟨by norm_num, le_rfl⟩⟩

theorem hasNondegenerateCracks_internalComponentBar :
    HasNondegenerateCracks (by norm_num) internalComponentBar := by
  rw [hasNondegenerateCracks_def]
  intro y_c hy_c
  rw [crackFaces_internalComponentBar, mem_insert_iff, mem_singleton_iff] at hy_c
  rcases hy_c with rfl | rfl
  · refine ⟨1, zero_lt_one, fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩, Or.inr ⟨?_, ?_⟩⟩
    · rw [brokenSet_internalComponentBar]; intro z hz; exact Or.inl ⟨by linarith [hz.1], hz.2⟩
    · rw [goodSet_internalComponentBar]; intro z hz; exact ⟨hz.1, by linarith [hz.2]⟩
  · refine ⟨1, zero_lt_one, fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩, Or.inl ⟨?_, ?_⟩⟩
    · rw [brokenSet_internalComponentBar]; intro z hz; exact Or.inr ⟨hz.1, by linarith [hz.2]⟩
    · rw [goodSet_internalComponentBar]; intro z hz; exact ⟨by linarith [hz.1], hz.2⟩

theorem isMeasureEquilibrium_internalComponentBar :
    IsMeasureEquilibrium 1 (smoothCrackInvPotential (Real.pi / 4)) (by norm_num)
      internalComponentBar
      (ENNReal.ofReal ((Real.pi / 4) ^ 2) • volume.restrict (Ico 0 1 ∪ Ioc 5 6)) := by
  have h6 : (0 : ℝ) < 6 := by norm_num
  let ω := Real.pi / 4
  let S : Set ℝ := Ico 0 1 ∪ Ioc 5 6
  let μ : Measure ℝ := ENNReal.ofReal (ω ^ 2) • volume.restrict S
  have hS_sub : S ⊆ Icc 0 1 ∪ Icc 5 6 :=
    union_subset_union Ico_subset_Icc_self Ioc_subset_Icc_self
  have hB_sub : Icc (0 : ℝ) 1 ∪ Icc 5 6 ⊆ Icc 0 6 :=
    union_subset (Icc_subset_Icc_right (by norm_num)) (Icc_subset_Icc_left (by norm_num))
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_ofReal_smul_restrict hS_sub hB_sub
  have hreg : μ.Regular := Measure.Regular.smul (by simp)
  have hB_closed : IsClosed (Icc (0 : ℝ) 1 ∪ Icc 5 6) := isClosed_Icc.union isClosed_Icc
  have hsupp : μ.support ⊆ brokenSet h6 internalComponentBar := by
    rw [brokenSet_internalComponentBar]
    exact support_smul_restrict_subset hS_sub hB_closed
  rw [isMeasureEquilibrium_def]
  refine ⟨internalComponentBar_mem_admissibleSet, hfin, hreg, hsupp, fun ψ hψ ↦ ?_⟩
  obtain ⟨hψ0, hψ6⟩ := (mem_testSubmodule_iff h6 ψ).1 hψ
  have hRHS : ∫ y in brokenSet h6 internalComponentBar, invDefStrain h6 ψ y ∂μ =
      ω ^ 2 * (invDefVal h6 ψ 1 - invDefVal h6 ψ 5) := by
    rw [brokenSet_internalComponentBar]
    dsimp [μ]
    rw [Measure.restrict_smul, Measure.restrict_restrict hB_closed.measurableSet,
      inter_eq_right.2 hS_sub, MeasureTheory.integral_smul_measure,
      ENNReal.toReal_ofReal (sq_nonneg ω), smul_eq_mul]
    have hdisj : Disjoint (Ico (0 : ℝ) 1) (Ioc 5 6) :=
      disjoint_left.2 fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
    have hi1 : IntegrableOn (invDefStrain h6 ψ) (Ico 0 1) volume :=
      (continuous_invDefStrain h6 ψ).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
    have hi2 : IntegrableOn (invDefStrain h6 ψ) (Ioc 5 6) volume :=
      (continuous_invDefStrain h6 ψ).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    dsimp [S]
    change ω ^ 2 * ∫ y in Ico 0 1 ∪ Ioc 5 6, invDefStrain h6 ψ y = _
    rw [setIntegral_union hdisj measurableSet_Ioc hi1 hi2,
      setIntegral_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by norm_num : (5 : ℝ) ≤ 6),
      integral_invDefStrain_eq_sub h6 ψ (left_mem_Icc.2 h6.le) (by norm_num),
      integral_invDefStrain_eq_sub h6 ψ (by norm_num) (right_mem_Icc.2 h6.le), hψ0, hψ6]
    ring
  let F : ℝ → ℝ := fun y ↦ 1 ^ 2 * invDefCurv internalComponentBar y * invDefCurv ψ y +
    invStress (smoothCrackInvPotential ω) (invDefStrain h6 internalComponentBar y) *
      invDefStrain h6 ψ y
  have hF_int : IntervalIntegrable F volume 0 6 := by
    have h1 : IntervalIntegrable
        (fun y ↦ 1 ^ 2 * invDefCurv internalComponentBar y * invDefCurv ψ y) volume 0 6 :=
      ((intervalIntegrable_invDefCurv_mul h6 internalComponentBar ψ).const_mul (1 ^ 2)).congr
        fun _ _ ↦ by ring
    have h2 : IntervalIntegrable (fun y ↦ invStress (smoothCrackInvPotential ω)
        (invDefStrain h6 internalComponentBar y) * invDefStrain h6 ψ y) volume 0 6 :=
      (((continuous_invStress (contDiff_smoothCrackInvPotential ω)).comp
        (continuous_invDefStrain h6 internalComponentBar)).mul
        (continuous_invDefStrain h6 ψ)).intervalIntegrable 0 6
    exact h1.add h2
  have hsp1 : ∫ y in (0 : ℝ)..6, F y =
      (∫ y in (0 : ℝ)..1, F y) + ∫ y in (1 : ℝ)..6, F y :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hF_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ⟨by norm_num, by norm_num⟩))
      (hF_int.mono_set (uIcc_subset_uIcc ⟨by norm_num, by norm_num⟩ right_mem_uIcc))).symm
  have hF_16 : IntervalIntegrable F volume 1 6 :=
    hF_int.mono_set (uIcc_subset_uIcc ⟨by norm_num, by norm_num⟩ right_mem_uIcc)
  have hsp2 : ∫ y in (1 : ℝ)..6, F y =
      (∫ y in (1 : ℝ)..5, F y) + ∫ y in (5 : ℝ)..6, F y :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hF_16.mono_set (uIcc_subset_uIcc left_mem_uIcc ⟨by norm_num, by norm_num⟩))
      (hF_16.mono_set (uIcc_subset_uIcc ⟨by norm_num, by norm_num⟩ right_mem_uIcc))).symm
  have h01 : ∫ y in (0 : ℝ)..1, F y = 2 * ω ^ 2 * invDefVal h6 ψ 1 := by
    have hc : ∫ y in (0 : ℝ)..1, F y = ∫ y in (0 : ℝ)..1, 2 * ω ^ 2 * invDefStrain h6 ψ y := by
      refine intervalIntegral_congr_Ioo (by norm_num) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (show Ioo (0 : ℝ) 1 ⊆ Ioo 0 6 from fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩)
          invDefCurv_internalComponentBar_ae,
        ae_restrict_mem measurableSet_Ioo] with y hcy hy
      have hy6 : y ∈ Icc (0 : ℝ) 6 := ⟨hy.1.le, by linarith [hy.2]⟩
      have hstr0 : invDefStrain h6 internalComponentBar y = 0 := by
        rw [invDefStrain_internalComponentBar hy6, ite_eq_left hy.2.le]
      dsimp [F]
      rw [hcy, ite_eq_left hy.2.le, hstr0,
        invStress_smoothCrackInvPotential_of_le_half ω (by norm_num)]
      ring
    rw [hc, intervalIntegral.integral_const_mul,
      integral_invDefStrain_eq_sub h6 ψ (left_mem_Icc.2 h6.le) (by norm_num), hψ0, sub_zero]
  have h56 : ∫ y in (5 : ℝ)..6, F y = -(2 * ω ^ 2 * invDefVal h6 ψ 5) := by
    have hc : ∫ y in (5 : ℝ)..6, F y = ∫ y in (5 : ℝ)..6, 2 * ω ^ 2 * invDefStrain h6 ψ y := by
      refine intervalIntegral_congr_Ioo (by norm_num) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (show Ioo (5 : ℝ) 6 ⊆ Ioo 0 6 from fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩)
          invDefCurv_internalComponentBar_ae,
        ae_restrict_mem measurableSet_Ioo] with y hcy hy
      have hy6 : y ∈ Icc (0 : ℝ) 6 := ⟨by linarith [hy.1], hy.2.le⟩
      have hstr0 : invDefStrain h6 internalComponentBar y = 0 := by
        rw [invDefStrain_internalComponentBar hy6, ite_eq_right (by linarith [hy.1]),
          ite_eq_right hy.1.not_ge]
      dsimp [F]
      rw [hcy, ite_eq_right (by linarith [hy.1]), ite_eq_right hy.1.not_ge, hstr0,
        invStress_smoothCrackInvPotential_of_le_half ω (by norm_num)]
      ring
    rw [hc, intervalIntegral.integral_const_mul,
      integral_invDefStrain_eq_sub h6 ψ (by norm_num) (right_mem_Icc.2 h6.le), hψ6, zero_sub]
    ring
  let K₂ : ℝ → ℝ := fun y ↦ (Real.pi / 8) * Real.sin (Real.pi * (y - 1) / 2)
  have hK₂_c1 : ContDiff ℝ 1 K₂ := by dsimp [K₂]; fun_prop
  have hK₂_d : ∀ y, deriv K₂ y = ω ^ 2 * Real.cos (Real.pi * (y - 1) / 2) := fun y ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * (t - 1) / 2) (Real.pi / 2) y :=
      (((((hasDerivAt_id y).sub_const 1).const_mul Real.pi).div_const 2)).congr_deriv (by ring)
    have hd : HasDerivAt K₂ (ω ^ 2 * Real.cos (Real.pi * (y - 1) / 2)) y :=
      (((Real.hasDerivAt_sin (Real.pi * (y - 1) / 2)).comp y hlin).const_mul
        (Real.pi / 8)).congr_deriv (by dsimp [ω]; ring)
    exact hd.deriv
  have hibp := ibp_barH2_interval h6 ψ (by norm_num) (by norm_num : (1 : ℝ) ≤ 5) (by norm_num)
    hK₂_c1
  have hK₂_1 : K₂ 1 = 0 := by dsimp [K₂]; simp [Real.sin_zero]
  have hK₂_5 : K₂ 5 = 0 := by
    dsimp [K₂]; rw [show Real.pi * (5 - 1) / 2 = 2 * Real.pi by ring, Real.sin_two_pi, mul_zero]
  rw [hK₂_1, hK₂_5, zero_mul, zero_mul, sub_self] at hibp
  have h15 : ∫ y in (1 : ℝ)..5, F y = ω ^ 2 * (invDefVal h6 ψ 5 - invDefVal h6 ψ 1) := by
    have hc1 : ∫ y in (1 : ℝ)..5, F y =
        (∫ y in (1 : ℝ)..5, K₂ y * invDefCurv ψ y) +
        ∫ y in (1 : ℝ)..5,
          invStress (smoothCrackInvPotential ω) (invDefStrain h6 internalComponentBar y) *
            invDefStrain h6 ψ y := by
      have hi1 : IntervalIntegrable (fun y ↦ K₂ y * invDefCurv ψ y) volume 1 5 :=
        intervalIntegrable_continuous_mul_invDefCurv ψ (by norm_num) (by norm_num) (by norm_num)
          hK₂_c1.continuous
      have hi2 : IntervalIntegrable (fun y ↦ invStress (smoothCrackInvPotential ω)
          (invDefStrain h6 internalComponentBar y) * invDefStrain h6 ψ y) volume 1 5 :=
        (((continuous_invStress (contDiff_smoothCrackInvPotential ω)).comp
          (continuous_invDefStrain h6 internalComponentBar)).mul
          (continuous_invDefStrain h6 ψ)).intervalIntegrable 1 5
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral_congr_Ioo (by norm_num) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (show Ioo (1 : ℝ) 5 ⊆ Ioo 0 6 from fun y hy ↦
            ⟨by linarith [hy.1], by linarith [hy.2]⟩)
          invDefCurv_internalComponentBar_ae,
        ae_restrict_mem measurableSet_Ioo] with y hcy hy
      dsimp [F, K₂]
      rw [hcy, ite_eq_right hy.1.not_ge, ite_eq_left hy.2.le]; ring
    have hc2 : ∫ y in (1 : ℝ)..5,
          invStress (smoothCrackInvPotential ω) (invDefStrain h6 internalComponentBar y) *
            invDefStrain h6 ψ y =
        ∫ y in (1 : ℝ)..5,
          ω ^ 2 * (1 + Real.cos (Real.pi * (y - 1) / 2)) * invDefStrain h6 ψ y := by
      refine intervalIntegral_congr_Ioo (by norm_num) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hy6 : y ∈ Icc (0 : ℝ) 6 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [invStress_smoothCrackInvPotential_of_le_half ω
          (invDefStrain_internalComponentBar_le_half hy6),
        invDefStrain_internalComponentBar hy6, ite_eq_right hy.1.not_ge, ite_eq_left hy.2.le]
      ring
    have hsum : (∫ y in (1 : ℝ)..5,
          ω ^ 2 * (1 + Real.cos (Real.pi * (y - 1) / 2)) * invDefStrain h6 ψ y) -
        (∫ y in (1 : ℝ)..5, deriv K₂ y * invDefStrain h6 ψ y) =
        ∫ y in (1 : ℝ)..5, ω ^ 2 * invDefStrain h6 ψ y := by
      have hi1 : IntervalIntegrable (fun y ↦ deriv K₂ y * invDefStrain h6 ψ y) volume 1 5 :=
        ((hK₂_c1.continuous_deriv le_rfl).mul (continuous_invDefStrain h6 ψ)).intervalIntegrable 1 5
      have hi2 : IntervalIntegrable
          (fun y ↦ ω ^ 2 * (1 + Real.cos (Real.pi * (y - 1) / 2)) * invDefStrain h6 ψ y)
          volume 1 5 :=
        (((continuous_const.mul (continuous_const.add (Real.continuous_cos.comp
          ((continuous_const.mul (continuous_id.sub continuous_const)).div_const 2)))).mul
          (continuous_invDefStrain h6 ψ))).intervalIntegrable 1 5
      rw [← intervalIntegral.integral_sub hi2 hi1]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [hK₂_d y]; ring
    have hint : ∫ y in (1 : ℝ)..5, ω ^ 2 * invDefStrain h6 ψ y =
        ω ^ 2 * (invDefVal h6 ψ 5 - invDefVal h6 ψ 1) := by
      rw [intervalIntegral.integral_const_mul,
        integral_invDefStrain_eq_sub h6 ψ (by norm_num) (by norm_num)]
    linarith
  rw [firstVariation_def]
  change ∫ y in (0 : ℝ)..6, F y = _
  linarith

theorem isEquilibrium_internalComponentBar :
    IsEquilibrium 1 (smoothCrackInvPotential (Real.pi / 4)) (by norm_num) internalComponentBar :=
  isMeasureEquilibrium_internalComponentBar.isEquilibrium

end BrokenWitnesses

end Papers.arxiv_2512_04479

end
