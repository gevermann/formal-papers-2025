module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, Andreas G.
   Tolias, "A note on the Muckenhoupt class $A_1(\mathbb{R})$", arXiv:2507.10788,
   https://arxiv.org/abs/2507.10788. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Average

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.Average

/-!
# Muckenhoupt $A_1$ Weights on Real Intervals: Definitions and Equivalences

This module formalizes the interval Hardy–Littlewood maximal operator, the essential-infimum
Muckenhoupt $A_1(J, c)$ condition, and its equivalence with the maximal-function characterization
on open intervals $J \subseteq \mathbb{R}$, connecting directly to canonical `TauCeti` and
`PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2507_10788.intervalMaximalFunction`,
  `Papers.arxiv_2507_10788.unitMaximalFunction`: Hardy–Littlewood maximal function over open
  subintervals of an interval $J \subseteq \mathbb{R}$ and of $(0, 1)$.
* `Papers.arxiv_2507_10788.intervalMaximalFunction_Ioo_eq_uncenteredMaximalFunction`:
  identification of `intervalMaximalFunction (Ioo α β)` with
  `TauCeti.uncenteredMaximalFunction (volume.restrict (Ioo α β))` on `(α, β)`.
* `Papers.arxiv_2507_10788.IsEssInfA1On`, `Papers.arxiv_2507_10788.essInfA1Const`:
  essential-infimum $A_1(J, c)$ predicate and characteristic constant $[\varphi]_{A_1}^J$.
* `Papers.arxiv_2507_10788.isEssInfA1On_iff_isMuckenhouptOneWith`,
  `Papers.arxiv_2507_10788.essInfA1Const_eq_muckenhouptOneConst`,
  `Papers.arxiv_2507_10788.isEssInfA1On_iff_ae_intervalMaximalFunction_le`: equivalence between
  the essential-infimum and maximal-function formulations of $A_1$.
* `Papers.arxiv_2507_10788.isEssInfA1On_iff_ordConnected`: equivalence of `IsEssInfA1On` over
  open subintervals with the same bound over all non-degenerate order-connected subintervals.
* `Papers.arxiv_2507_10788.isEssInfA1On_essInfA1Const`: attainment of the $A_1$-characteristic
  $[\varphi]_{A_1}^J$ as a minimum constant.
* `Papers.arxiv_2507_10788.isMuckenhouptOneWith_affineRescale`: affine rescaling invariance of
  the $A_1((0, 1), c)$ condition onto subintervals $(a, b) \subseteq (0, 1)$.

## Source correspondence

* `weights.tex` (`arXiv:2507.10788v1`): Section 1, Equations (1.1), (1.2), and (1.3).
-/

namespace Papers.arxiv_2507_10788

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

public section

/-! ### 1. Interval Hardy–Littlewood Maximal Function -/

section MaximalFunction

/-- The Hardy–Littlewood maximal function $\mathcal{M}_J\varphi(x)$ defined as the supremum of
averages $\frac{1}{|I|} \int_I |\varphi|$ over open subintervals $I \subseteq J$ containing $x$. -/
@[expose] noncomputable def intervalMaximalFunction (J : Set ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (b : ℝ) (_ : a < b) (_ : Ioo a b ⊆ J) (_ : x ∈ Ioo a b),
    ⨍⁻ y in Ioo a b, ‖φ y‖ₑ

/-- Definitional unfolding of `intervalMaximalFunction`. -/
theorem intervalMaximalFunction_def (J : Set ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    intervalMaximalFunction J φ x =
      ⨆ (a : ℝ) (b : ℝ) (_ : a < b) (_ : Ioo a b ⊆ J) (_ : x ∈ Ioo a b),
        ⨍⁻ y in Ioo a b, ‖φ y‖ₑ := rfl

/-- The Hardy–Littlewood maximal function $\mathcal{M}\varphi$ on $(0, 1)$. -/
noncomputable abbrev unitMaximalFunction (φ : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  intervalMaximalFunction (Ioo (0 : ℝ) 1) φ x

/-- Characterization of `t < intervalMaximalFunction J φ x`. -/
theorem lt_intervalMaximalFunction_iff {J : Set ℝ} {φ : ℝ → ℝ} {x : ℝ} {t : ℝ≥0∞} :
    t < intervalMaximalFunction J φ x ↔
      ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ J ∧ x ∈ Ioo a b ∧ t < ⨍⁻ y in Ioo a b, ‖φ y‖ₑ := by
  simp only [intervalMaximalFunction_def, lt_iSup_iff, exists_prop]

/-- Every open subinterval $I = (a, b) \subseteq J$ containing $x$ satisfies
$\frac{1}{|I|} \int_I |\varphi| \le \mathcal{M}_J \varphi(x)$. -/
theorem setLAverage_Ioo_le_intervalMaximalFunction {J : Set ℝ} {φ : ℝ → ℝ} {a b x : ℝ}
    (hab : a < b) (hsub : Ioo a b ⊆ J) (hx : x ∈ Ioo a b) :
    ⨍⁻ y in Ioo a b, ‖φ y‖ₑ ≤ intervalMaximalFunction J φ x :=
  le_iSup₂_of_le a b (le_iSup₂_of_le hab hsub (le_iSup (fun _ : x ∈ Ioo a b ↦
    ⨍⁻ y in Ioo a b, ‖φ y‖ₑ) hx))

/-- On an open interval $J = (\alpha, \beta)$, `intervalMaximalFunction J φ x` agrees pointwise
on $J$ with `TauCeti.uncenteredMaximalFunction (volume.restrict J) φ x`. -/
theorem intervalMaximalFunction_Ioo_eq_uncenteredMaximalFunction {α β : ℝ}
    (φ : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo α β) :
    intervalMaximalFunction (Ioo α β) φ x =
      TauCeti.uncenteredMaximalFunction (volume.restrict (Ioo α β)) φ x := by
  refine le_antisymm ?_ ?_
  · simp only [intervalMaximalFunction_def, iSup_le_iff]
    intro a b hab hsub hxab
    let y : ℝ := (a + b) / 2
    let r : ℝ := (b - a) / 2
    have hball : Metric.ball y r = Ioo a b := by
      rw [Real.ball_eq_Ioo]
      congr 1 <;> ring
    have hxball : x ∈ Metric.ball y r := hball ▸ hxab
    have hrest : (volume.restrict (Ioo α β)).restrict (Metric.ball y r) =
        volume.restrict (Ioo a b) := by
      rw [hball, Measure.restrict_restrict_of_subset hsub]
    calc ⨍⁻ z in Ioo a b, ‖φ z‖ₑ
        = ⨍⁻ z in Metric.ball y r, ‖φ z‖ₑ ∂(volume.restrict (Ioo α β)) := by
          simp only [laverage, hrest]
      _ ≤ TauCeti.uncenteredMaximalFunction (volume.restrict (Ioo α β)) φ x :=
          TauCeti.setLAverage_le_uncenteredMaximalFunction _ φ hxball
  · refine TauCeti.uncenteredMaximalFunction_le fun y r hxr ↦ ?_
    rw [Real.ball_eq_Ioo] at hxr
    let a' : ℝ := max α (y - r)
    let b' : ℝ := min β (y + r)
    have hxa' : a' < x := max_lt hx.1 hxr.1
    have hxb' : x < b' := lt_min hx.2 hxr.2
    have ha'b' : a' < b' := hxa'.trans hxb'
    have hsub : Ioo a' b' ⊆ Ioo α β := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
    have hinter : Ioo α β ∩ Metric.ball y r = Ioo a' b' := by
      rw [Real.ball_eq_Ioo]
      exact Ioo_inter_Ioo
    have hrest : (volume.restrict (Ioo α β)).restrict (Metric.ball y r) =
        volume.restrict (Ioo a' b') := by
      rw [Measure.restrict_restrict measurableSet_ball, inter_comm, hinter]
    calc ⨍⁻ z in Metric.ball y r, ‖φ z‖ₑ ∂(volume.restrict (Ioo α β))
        = ⨍⁻ z in Ioo a' b', ‖φ z‖ₑ := by simp only [laverage, hrest]
      _ ≤ intervalMaximalFunction (Ioo α β) φ x :=
          setLAverage_Ioo_le_intervalMaximalFunction ha'b' hsub ⟨hxa', hxb'⟩

end MaximalFunction

/-! ### 2. Essential-Infimum $A_1(J, c)$ Condition and Equivalence -/

section EssInfEquivalence

/-- The essential-infimum Muckenhoupt $A_1(J, c)$ condition: for every non-degenerate open
subinterval $(a, b) \subseteq J$, the average of $\varphi$ on $(a, b)$ is bounded by
$c \cdot \mathrm{ess\,inf}_{x \in (a, b)} \varphi(x)$. -/
@[expose] def IsEssInfA1On (J : Set ℝ) (c : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a < b → Ioo a b ⊆ J →
    (⨍ x in Ioo a b, φ x) ≤ c * essInf φ (volume.restrict (Ioo a b))

/-- Definitional unfolding of `IsEssInfA1On`. -/
theorem isEssInfA1On_def (J : Set ℝ) (c : ℝ) (φ : ℝ → ℝ) :
    IsEssInfA1On J c φ =
      (∀ a b : ℝ, a < b → Ioo a b ⊆ J →
        (⨍ x in Ioo a b, φ x) ≤ c * essInf φ (volume.restrict (Ioo a b))) := rfl

/-- The $A_1$-characteristic $[\varphi]_{A_1}^J$ defined as the infimum of constants $K \ge 0$
for which `IsEssInfA1On J K φ` holds. -/
@[expose] noncomputable def essInfA1Const (J : Set ℝ) (φ : ℝ → ℝ) : ℝ≥0∞ :=
  sInf {K : ℝ≥0∞ | ∃ c : ℝ≥0, (c : ℝ≥0∞) = K ∧ IsEssInfA1On J c φ}

/-- Definitional unfolding of `essInfA1Const`. -/
theorem essInfA1Const_def (J : Set ℝ) (φ : ℝ → ℝ) :
    essInfA1Const J φ = sInf {K : ℝ≥0∞ | ∃ c : ℝ≥0, (c : ℝ≥0∞) = K ∧ IsEssInfA1On J c φ} := rfl

private lemma setLAverage_enorm_eq_ofReal_setAverage {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hφ_nonneg : ∀ x ∈ Ioo a b, 0 ≤ φ x) (hφ_int : IntegrableOn φ (Ioo a b)) :
    (⨍⁻ x in Ioo a b, ‖φ x‖ₑ) = ENNReal.ofReal (⨍ x in Ioo a b, φ x) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hvol_univ : (volume.restrict (Ioo a b)) univ = ENNReal.ofReal (b - a) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
  have hreal_univ : volume.real (Ioo a b) = b - a := by
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hba_pos.le]
  have hae : ∀ᵐ x ∂volume.restrict (Ioo a b), ‖φ x‖ₑ = ENNReal.ofReal (φ x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hφ_nonneg x hx)]
  have hlint : (∫⁻ x in Ioo a b, ‖φ x‖ₑ) = ENNReal.ofReal (∫ x in Ioo a b, φ x) := by
    rw [lintegral_congr_ae hae, ofReal_integral_eq_lintegral_ofReal hφ_int]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hφ_nonneg x hx
  rw [laverage_eq, setAverage_eq, hvol_univ, hreal_univ, smul_eq_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr hba_pos.le), ENNReal.ofReal_inv_of_pos hba_pos,
    hlint, div_eq_mul_inv, mul_comm]

private lemma uncenteredMaximalFunction_ofReal_eq {α β : ℝ} {φ : ℝ → ℝ}
    (hφ_nonneg : ∀ x ∈ Ioo α β, 0 ≤ φ x) (x : ℝ) :
    TauCeti.uncenteredMaximalFunction (volume.restrict (Ioo α β))
        (fun y ↦ ENNReal.ofReal (φ y)) x =
      TauCeti.uncenteredMaximalFunction (volume.restrict (Ioo α β)) φ x := by
  simp only [TauCeti.uncenteredMaximalFunction_def]
  refine iSup_congr fun y ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ laverage_congr ?_
  have hae : ∀ᵐ z ∂volume.restrict (Ioo α β),
      ‖ENNReal.ofReal (φ z)‖ₑ = ‖φ z‖ₑ := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun z hz ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hφ_nonneg z hz)]; rfl
  exact ae_restrict_of_ae hae

private lemma ae_nonneg_isBounded_cobounded {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hφ_nonneg : ∀ x ∈ Ioo a b, 0 ≤ φ x) (hφ_int : IntegrableOn φ (Ioo a b)) :
    IsBoundedUnder (· ≥ ·) (ae (volume.restrict (Ioo a b))) φ ∧
      IsCoboundedUnder (· ≥ ·) (ae (volume.restrict (Ioo a b))) φ := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hbdd : IsBoundedUnder (· ≥ ·) (ae (volume.restrict (Ioo a b))) φ :=
    ⟨0, by
      rw [eventually_map, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun x hx ↦ hφ_nonneg x hx⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) (ae (volume.restrict (Ioo a b))) φ := by
    refine ⟨(⨍ x in Ioo a b, φ x) + 1, fun m hm ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hae : ∀ᵐ x ∂volume.restrict (Ioo a b), (⨍ y in Ioo a b, φ y) + 1 ≤ φ x := by
      filter_upwards [hm] with x hx
      exact le_trans hlt.le hx
    have hint_le : (∫ x in Ioo a b, ((⨍ y in Ioo a b, φ y) + 1)) ≤ ∫ x in Ioo a b, φ x :=
      integral_mono_ae (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hφ_int hae
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hba_pos.le,
      smul_eq_mul] at hint_le
    have havg_mul : (b - a) * (⨍ y in Ioo a b, φ y) = ∫ y in Ioo a b, φ y := by
      rw [setAverage_eq, smul_eq_mul, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal hba_pos.le, mul_inv_cancel_left₀ hba_pos.ne']
    nlinarith
  exact ⟨hbdd, hcobdd⟩

/-- Equivalence between the essential-infimum $A_1(J, C)$ condition and the uncentered maximal
function bound `IsMuckenhouptOneWith` on an open interval $J = (\alpha, \beta)$. -/
theorem isEssInfA1On_iff_isMuckenhouptOneWith {α β : ℝ} {C : ℝ≥0}
    {φ : ℝ → ℝ} (hφ_nonneg : ∀ x ∈ Ioo α β, 0 ≤ φ x) (hφ_int : IntegrableOn φ (Ioo α β)) :
    IsEssInfA1On (Ioo α β) (C : ℝ) φ ↔
      MeasureTheory.IsMuckenhouptOneWith C (volume.restrict (Ioo α β))
        (fun x ↦ ENNReal.ofReal (φ x)) := by
  constructor
  · intro hA1
    rw [MeasureTheory.isMuckenhouptOneWith_iff]
    let Q := {p : ℚ × ℚ // (p.1 : ℝ) < (p.2 : ℝ) ∧ Ioo (p.1 : ℝ) (p.2 : ℝ) ⊆ Ioo α β}
    have hnull : ∀ p : Q, ∀ᵐ x ∂volume.restrict (Ioo α β),
        x ∈ Ioo (p.1.1 : ℝ) (p.1.2 : ℝ) →
          (⨍⁻ y in Ioo (p.1.1 : ℝ) (p.1.2 : ℝ), ‖φ y‖ₑ) ≤
            (C : ℝ≥0∞) * ENNReal.ofReal (φ x) := by
      intro p
      obtain ⟨hp_lt, hp_sub⟩ := p.2
      have havg := hA1 (p.1.1 : ℝ) (p.1.2 : ℝ) hp_lt hp_sub
      have hnonneg_p : ∀ x ∈ Ioo (p.1.1 : ℝ) (p.1.2 : ℝ), 0 ≤ φ x :=
        fun x hx ↦ hφ_nonneg x (hp_sub hx)
      have hint_p : IntegrableOn φ (Ioo (p.1.1 : ℝ) (p.1.2 : ℝ)) := hφ_int.mono_set hp_sub
      obtain ⟨hbdd_p, _⟩ := ae_nonneg_isBounded_cobounded hp_lt hnonneg_p hint_p
      have hae_ess : ∀ᵐ x ∂volume.restrict (Ioo (p.1.1 : ℝ) (p.1.2 : ℝ)),
          essInf φ (volume.restrict (Ioo (p.1.1 : ℝ) (p.1.2 : ℝ))) ≤ φ x := ae_essInf_le
      rw [ae_restrict_iff' measurableSet_Ioo] at hae_ess
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hae_ess] with x hx_ess _ hxp
      have h1 : (⨍ x in Ioo (p.1.1 : ℝ) (p.1.2 : ℝ), φ x) ≤ (C : ℝ) * φ x :=
        havg.trans (mul_le_mul_of_nonneg_left (hx_ess hxp) C.coe_nonneg)
      rw [setLAverage_enorm_eq_ofReal_setAverage hp_lt hnonneg_p hint_p]
      calc ENNReal.ofReal (⨍ x in Ioo (p.1.1 : ℝ) (p.1.2 : ℝ), φ x)
          ≤ ENNReal.ofReal ((C : ℝ) * φ x) := ENNReal.ofReal_le_ofReal h1
        _ = (C : ℝ≥0∞) * ENNReal.ofReal (φ x) := ENNReal.ofReal_coe_nnreal ▸
            ENNReal.ofReal_mul C.coe_nonneg
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_all_iff.mpr hnull] with x hxI hall
    rw [uncenteredMaximalFunction_ofReal_eq hφ_nonneg x,
      ← intervalMaximalFunction_Ioo_eq_uncenteredMaximalFunction φ hxI,
      intervalMaximalFunction_def]
    simp only [iSup_le_iff]
    intro a b hab hsub hxab
    -- Approximate `(a, b)` from inside by rational intervals `(q₁ n, q₂ n)` containing `x`.
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hq₁_ex :
        ∀ n : ℕ, ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < min x (a + (b - a) / (2 * (n + 1 : ℝ))) :=
      fun n ↦ exists_rat_btwn (lt_min hxab.1
        (by linarith [div_pos hba_pos (show (0 : ℝ) < 2 * (n + 1) by positivity)]))
    have hq₂_ex :
        ∀ n : ℕ, ∃ q : ℚ, max x (b - (b - a) / (2 * (n + 1 : ℝ))) < (q : ℝ) ∧ (q : ℝ) < b :=
      fun n ↦ exists_rat_btwn (max_lt hxab.2
        (by linarith [div_pos hba_pos (show (0 : ℝ) < 2 * (n + 1) by positivity)]))
    let q₁ : ℕ → ℚ := fun n ↦ Classical.choose (hq₁_ex n)
    let q₂ : ℕ → ℚ := fun n ↦ Classical.choose (hq₂_ex n)
    have hq₁_spec :
        ∀ n : ℕ, a < (q₁ n : ℝ) ∧ (q₁ n : ℝ) < min x (a + (b - a) / (2 * (n + 1 : ℝ))) :=
      fun n ↦ Classical.choose_spec (hq₁_ex n)
    have hq₂_spec :
        ∀ n : ℕ, max x (b - (b - a) / (2 * (n + 1 : ℝ))) < (q₂ n : ℝ) ∧ (q₂ n : ℝ) < b :=
      fun n ↦ Classical.choose_spec (hq₂_ex n)
    have hq_sub_ab : ∀ n : ℕ, Ioo (q₁ n : ℝ) (q₂ n : ℝ) ⊆ Ioo a b :=
      fun n ↦ Ioo_subset_Ioo (hq₁_spec n).1.le (hq₂_spec n).2.le
    have hxq : ∀ n : ℕ, x ∈ Ioo (q₁ n : ℝ) (q₂ n : ℝ) :=
      fun n ↦ ⟨lt_of_lt_of_le (hq₁_spec n).2 (min_le_left _ _),
        lt_of_le_of_lt (le_max_left _ _) (hq₂_spec n).1⟩
    have hq₁_tend : Tendsto (fun n : ℕ ↦ (q₁ n : ℝ)) atTop (𝓝 a) := by
      have h_upper : Tendsto (fun n : ℕ ↦ a + (b - a) / (2 * (n + 1 : ℝ))) atTop (𝓝 a) := by
        have h0 : Tendsto (fun n : ℕ ↦ (b - a) / (2 * (n + 1 : ℝ))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num)
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa using tendsto_const_nhds.add h0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
        (fun n ↦ (hq₁_spec n).1.le)
        (fun n ↦ (hq₁_spec n).2.le.trans (min_le_right _ _))
    have hq₂_tend : Tendsto (fun n : ℕ ↦ (q₂ n : ℝ)) atTop (𝓝 b) := by
      have h_lower : Tendsto (fun n : ℕ ↦ b - (b - a) / (2 * (n + 1 : ℝ))) atTop (𝓝 b) := by
        have h0 : Tendsto (fun n : ℕ ↦ (b - a) / (2 * (n + 1 : ℝ))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num)
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa using tendsto_const_nhds.sub h0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le h_lower tendsto_const_nhds
        (fun n ↦ (le_max_right _ _).trans (hq₂_spec n).1.le)
        (fun n ↦ (hq₂_spec n).2.le)
    have hint_ab : IntegrableOn φ (Ioo a b) := hφ_int.mono_set hsub
    have htend_int : Tendsto (fun n : ℕ ↦ ∫ y in Ioo (q₁ n : ℝ) (q₂ n : ℝ), φ y)
        atTop (𝓝 (∫ y in Ioo a b, φ y)) := by
      simp_rw [← integral_indicator measurableSet_Ioo]
      refine tendsto_integral_of_dominated_convergence (fun y ↦ |(Ioo a b).indicator φ y|)
        (fun n ↦ ((hint_ab.mono_set (hq_sub_ab n)).integrable_indicator
          measurableSet_Ioo).aestronglyMeasurable)
        (hint_ab.integrable_indicator measurableSet_Ioo).norm
        (fun n ↦ Eventually.of_forall fun y ↦ ?_)
        (Eventually.of_forall fun y ↦ ?_)
      · rw [Real.norm_eq_abs]
        by_cases hy : y ∈ Ioo (q₁ n : ℝ) (q₂ n : ℝ)
        · simp [hy, hq_sub_ab n hy]
        · simp [hy]
      · by_cases hy : y ∈ Ioo a b
        · have hev : ∀ᶠ n : ℕ in atTop, y ∈ Ioo (q₁ n : ℝ) (q₂ n : ℝ) :=
            ((hq₁_tend.eventually (Iio_mem_nhds hy.1)).and
              (hq₂_tend.eventually (Ioi_mem_nhds hy.2))).mono fun n hn ↦ ⟨hn.1, hn.2⟩
          refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
          simp [hy, hn]
        · refine tendsto_const_nhds.congr fun n ↦ ?_
          have hny : y ∉ Ioo (q₁ n : ℝ) (q₂ n : ℝ) := fun h ↦ hy (hq_sub_ab n h)
          simp [hy, hny]
    have htend_avg : Tendsto (fun n : ℕ ↦ ⨍ y in Ioo (q₁ n : ℝ) (q₂ n : ℝ), φ y)
        atTop (𝓝 (⨍ y in Ioo a b, φ y)) := by
      have hlen_tend : Tendsto (fun n : ℕ ↦ ((q₂ n : ℝ) - (q₁ n : ℝ))⁻¹) atTop (𝓝 ((b - a)⁻¹)) :=
        (hq₂_tend.sub hq₁_tend).inv₀ hba_pos.ne'
      have hconv : (fun n : ℕ ↦ ⨍ y in Ioo (q₁ n : ℝ) (q₂ n : ℝ), φ y) =
          fun n : ℕ ↦ ((q₂ n : ℝ) - (q₁ n : ℝ))⁻¹ * ∫ y in Ioo (q₁ n : ℝ) (q₂ n : ℝ), φ y := by
        ext n
        have hlen_pos : 0 < (q₂ n : ℝ) - (q₁ n : ℝ) := sub_pos.mpr ((hxq n).1.trans (hxq n).2)
        rw [setAverage_eq, smul_eq_mul]
        congr 1
        simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hlen_pos.le]
      rw [hconv]
      have hlim_eq : ⨍ y in Ioo a b, φ y = (b - a)⁻¹ * ∫ y in Ioo a b, φ y := by
        rw [setAverage_eq, smul_eq_mul]
        congr 1
        simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hba_pos.le]
      rw [hlim_eq]
      exact hlen_tend.mul htend_int
    have htend_enn : Tendsto (fun n : ℕ ↦ ⨍⁻ y in Ioo (q₁ n : ℝ) (q₂ n : ℝ), ‖φ y‖ₑ)
        atTop (𝓝 (⨍⁻ y in Ioo a b, ‖φ y‖ₑ)) := by
      have hseq : ∀ n : ℕ, (⨍⁻ y in Ioo (q₁ n : ℝ) (q₂ n : ℝ), ‖φ y‖ₑ) =
          ENNReal.ofReal (⨍ y in Ioo (q₁ n : ℝ) (q₂ n : ℝ), φ y) := fun n ↦
        setLAverage_enorm_eq_ofReal_setAverage ((hxq n).1.trans (hxq n).2)
          (fun y hy ↦ hφ_nonneg y (hsub (hq_sub_ab n hy))) (hint_ab.mono_set (hq_sub_ab n))
      simp_rw [hseq]
      rw [setLAverage_enorm_eq_ofReal_setAverage hab (fun y hy ↦ hφ_nonneg y (hsub hy)) hint_ab]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_avg
    exact le_of_tendsto' htend_enn fun n ↦
      hall ⟨(q₁ n, q₂ n), (hxq n).1.trans (hxq n).2, (hq_sub_ab n).trans hsub⟩ (hxq n)
  · intro hM1 a b hab hsub
    rw [MeasureTheory.isMuckenhouptOneWith_iff] at hM1
    have hvol_ne0 : volume (Ioo a b) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_eq_zero.not.mpr (not_le.mpr (sub_pos.mpr hab))
    have hae_sub : ∀ᵐ x ∂volume.restrict (Ioo a b),
        (⨍ y in Ioo a b, φ y) ≤ (C : ℝ) * φ x := by
      have hM1_sub := ae_restrict_of_ae_restrict_of_subset hsub hM1
      filter_upwards [hM1_sub, ae_restrict_mem measurableSet_Ioo] with x hx hxab
      have hxI : x ∈ Ioo α β := hsub hxab
      have hle1 : (⨍⁻ y in Ioo a b, ‖φ y‖ₑ) ≤
          TauCeti.uncenteredMaximalFunction (volume.restrict (Ioo α β))
            (fun y ↦ ENNReal.ofReal (φ y)) x := by
        rw [uncenteredMaximalFunction_ofReal_eq hφ_nonneg x,
          ← intervalMaximalFunction_Ioo_eq_uncenteredMaximalFunction φ hxI]
        exact setLAverage_Ioo_le_intervalMaximalFunction hab hsub hxab
      have hle2 : ENNReal.ofReal (⨍ y in Ioo a b, φ y) ≤ ENNReal.ofReal ((C : ℝ) * φ x) := by
        rw [← setLAverage_enorm_eq_ofReal_setAverage hab (fun y hy ↦ hφ_nonneg y (hsub hy))
          (hφ_int.mono_set hsub), ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        exact hle1.trans hx
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg (hφ_nonneg x hxI))).mp hle2
    by_cases hC0 : C = 0
    · subst hC0
      have hae0 : ∀ᵐ x ∂volume.restrict (Ioo a b), (⨍ y in Ioo a b, φ y) ≤ 0 := by
        filter_upwards [hae_sub] with x hx; simpa using hx
      have hne : NeZero (volume.restrict (Ioo a b)) :=
        ⟨fun h ↦ hvol_ne0 (by simpa [h] using Measure.restrict_apply_self volume (Ioo a b))⟩
      obtain ⟨x, hx⟩ := hae0.exists
      simpa using hx
    · have hC_pos : 0 < (C : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC0)
      have hae_div : ∀ᵐ x ∂volume.restrict (Ioo a b), (⨍ y in Ioo a b, φ y) / (C : ℝ) ≤ φ x := by
        filter_upwards [hae_sub] with x hx
        exact (div_le_iff₀' hC_pos).mpr hx
      obtain ⟨_, hcobdd⟩ := ae_nonneg_isBounded_cobounded hab
        (fun y hy ↦ hφ_nonneg y (hsub hy)) (hφ_int.mono_set hsub)
      have hle_ess := le_essInf_of_ae_le _ hae_div
      exact (div_le_iff₀' hC_pos).mp hle_ess

/-- Equality of the essential-infimum $A_1$-constant `essInfA1Const` and
`MeasureTheory.muckenhouptOneConst` on an open interval $J = (\alpha, \beta)$. -/
theorem essInfA1Const_eq_muckenhouptOneConst {α β : ℝ} {φ : ℝ → ℝ}
    (hφ_nonneg : ∀ x ∈ Ioo α β, 0 ≤ φ x) (hφ_int : IntegrableOn φ (Ioo α β)) :
    essInfA1Const (Ioo α β) φ =
      MeasureTheory.muckenhouptOneConst (volume.restrict (Ioo α β))
        (fun x ↦ ENNReal.ofReal (φ x)) := by
  rw [essInfA1Const_def, MeasureTheory.muckenhouptOneConst_def]
  refine le_antisymm ?_ ?_
  · refine le_sInf fun K hK ↦ ?_
    rcases eq_top_or_lt_top K with rfl | hK_lt
    · exact le_top
    · lift K to ℝ≥0 using hK_lt.ne
      refine sInf_le ⟨K, rfl, ?_⟩
      exact (isEssInfA1On_iff_isMuckenhouptOneWith hφ_nonneg hφ_int).mpr hK
  · refine le_sInf fun K ⟨c, hcK, hcA1⟩ ↦ ?_
    rw [← hcK]
    exact sInf_le ((isEssInfA1On_iff_isMuckenhouptOneWith hφ_nonneg hφ_int).mp hcA1)

/-- Equivalence between the essential-infimum $A_1(J, c)$ condition and the a.e. pointwise
maximal-function inequality $\mathcal{M}_J \varphi(x) \le c \cdot \varphi(x)$ on an open interval
$J = (\alpha, \beta)$. -/
theorem isEssInfA1On_iff_ae_intervalMaximalFunction_le {α β c : ℝ} (hc : 0 ≤ c) {φ : ℝ → ℝ}
    (hφ_nonneg : ∀ x ∈ Ioo α β, 0 ≤ φ x) (hφ_int : IntegrableOn φ (Ioo α β)) :
    IsEssInfA1On (Ioo α β) c φ ↔
      ∀ᵐ x ∂volume.restrict (Ioo α β),
        intervalMaximalFunction (Ioo α β) φ x ≤ ENNReal.ofReal c * ENNReal.ofReal (φ x) := by
  let C : ℝ≥0 := ⟨c, hc⟩
  have hC_real : (C : ℝ) = c := rfl
  rw [← hC_real, isEssInfA1On_iff_isMuckenhouptOneWith hφ_nonneg hφ_int,
    MeasureTheory.isMuckenhouptOneWith_iff]
  constructor <;> intro h <;>
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h] with x hx hle
  · rw [intervalMaximalFunction_Ioo_eq_uncenteredMaximalFunction φ hx,
      ← uncenteredMaximalFunction_ofReal_eq hφ_nonneg x, ENNReal.ofReal_coe_nnreal]
    exact hle
  · rw [uncenteredMaximalFunction_ofReal_eq hφ_nonneg x,
      ← intervalMaximalFunction_Ioo_eq_uncenteredMaximalFunction φ hx,
      ← ENNReal.ofReal_coe_nnreal]
    exact hle

/-- Equivalence between `IsEssInfA1On` over open subintervals of $J = (\alpha, \beta)$ and the
essential-infimum $A_1$ bound over all non-degenerate order-connected subintervals
$I \subseteq J$ (open, half-open, or closed). -/
theorem isEssInfA1On_iff_ordConnected {α β c : ℝ} {φ : ℝ → ℝ} :
    IsEssInfA1On (Ioo α β) c φ ↔
      ∀ I : Set ℝ, I.OrdConnected → I.Nontrivial → I ⊆ Ioo α β →
        (⨍ x in I, φ x) ≤ c * essInf φ (volume.restrict I) := by
  constructor
  · intro h I hI_ord hI_nt hI_sub
    have hI_bddBelow : BddBelow I := ⟨α, fun x hx ↦ (hI_sub hx).1.le⟩
    have hI_bddAbove : BddAbove I := ⟨β, fun x hx ↦ (hI_sub hx).2.le⟩
    let a : ℝ := sInf I
    let b : ℝ := sSup I
    have hab : a < b := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hI_nt
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact (csInf_le hI_bddBelow hx).trans_lt (hlt.trans_le (le_csSup hI_bddAbove hy))
      · exact (csInf_le hI_bddBelow hy).trans_lt (hgt.trans_le (le_csSup hI_bddAbove hx))
    have hI_sub_Icc : I ⊆ Icc a b :=
      fun x hx ↦ ⟨csInf_le hI_bddBelow hx, le_csSup hI_bddAbove hx⟩
    have hIoo_sub_I : Ioo a b ⊆ I := by
      intro x hx
      obtain ⟨u, hu, hux⟩ := exists_lt_of_csInf_lt hI_nt.nonempty hx.1
      obtain ⟨v, hv, hxv⟩ := exists_lt_of_lt_csSup hI_nt.nonempty hx.2
      exact hI_ord.out hu hv ⟨hux.le, hxv.le⟩
    have hsymm_sub : symmDiff I (Ioo a b) ⊆ ({a, b} : Set ℝ) := by
      intro x hx
      rcases hx with ⟨hxI, hxnot⟩ | ⟨hxIoo, hxnot⟩
      · have hxIcc := hI_sub_Icc hxI
        by_contra hne
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
        exact hxnot ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hne.1), lt_of_le_of_ne hxIcc.2 hne.2⟩
      · exact absurd (hIoo_sub_I hxIoo) hxnot
    have hpair_null : volume ({a, b} : Set ℝ) = 0 := by
      rw [← singleton_union]
      exact measure_union_null (measure_singleton a) (measure_singleton b)
    have hae_eq : (I : Set ℝ) =ᵐ[volume] Ioo a b :=
      measure_symmDiff_eq_zero_iff.mp (measure_mono_null hsymm_sub hpair_null)
    have hrest : volume.restrict I = volume.restrict (Ioo a b) :=
      Measure.restrict_congr_set hae_eq
    rw [hrest]
    exact h a b hab (hIoo_sub_I.trans hI_sub)
  · intro h a b hab hsub
    have hnt : (Ioo a b).Nontrivial :=
      ⟨(2 * a + b) / 3, ⟨by linarith, by linarith⟩,
        (a + 2 * b) / 3, ⟨by linarith, by linarith⟩, by linarith⟩
    exact h (Ioo a b) ordConnected_Ioo hnt hsub

/-- Attainment of the $A_1$-characteristic: if $\varphi > 0$ on $(\alpha, \beta)$ is integrable
and $[\varphi]_{A_1}^{(\alpha, \beta)} < \infty$, then $\varphi$ satisfies the essential-infimum
$A_1$ condition with constant $[\varphi]_{A_1}^{(\alpha, \beta)}$. -/
theorem isEssInfA1On_essInfA1Const {α β : ℝ} {φ : ℝ → ℝ}
    (hφ_pos : ∀ x ∈ Ioo α β, 0 < φ x) (hφ_int : IntegrableOn φ (Ioo α β))
    (hfin : essInfA1Const (Ioo α β) φ < ⊤) :
    IsEssInfA1On (Ioo α β) (essInfA1Const (Ioo α β) φ).toReal φ := by
  have hφ_nonneg : ∀ x ∈ Ioo α β, 0 ≤ φ x := fun x hx ↦ (hφ_pos x hx).le
  have heq := essInfA1Const_eq_muckenhouptOneConst hφ_nonneg hφ_int
  have hw : ∀ᵐ x ∂volume.restrict (Ioo α β),
      0 < ENNReal.ofReal (φ x) ∧ ENNReal.ofReal (φ x) < ∞ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact ⟨ENNReal.ofReal_pos.mpr (hφ_pos x hx), ENNReal.ofReal_lt_top⟩
  have hae := MeasureTheory.ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul hw
  rw [← heq] at hae
  let K : ℝ≥0 := (essInfA1Const (Ioo α β) φ).toNNReal
  have hK_enn : (K : ℝ≥0∞) = essInfA1Const (Ioo α β) φ := ENNReal.coe_toNNReal hfin.ne
  have hK_real : (K : ℝ) = (essInfA1Const (Ioo α β) φ).toReal := rfl
  rw [← hK_enn] at hae
  rw [← hK_real]
  exact (isEssInfA1On_iff_isMuckenhouptOneWith hφ_nonneg hφ_int).mpr
    (MeasureTheory.isMuckenhouptOneWith_iff.mpr hae)

private lemma image_affine_Ioo {m c s t : ℝ} (hm : 0 < m) :
    (fun u : ℝ ↦ m * u + c) '' Ioo s t = Ioo (m * s + c) (m * t + c) := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  · intro hx
    refine ⟨(x - c) / m, ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ hm]; linarith [hx.1]
    · rw [div_lt_iff₀ hm]; linarith [hx.2]
    · field_simp; ring

private lemma hasDerivWithinAt_affine {m c : ℝ} (u : ℝ) (s : Set ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ m * u + c) m s u := by
  have hd : HasDerivAt (fun u : ℝ ↦ m * u + c) m u := by
    simpa using ((hasDerivAt_id u).const_mul m).add_const c
  exact hd.hasDerivWithinAt

/-- Affine rescaling invariance: if $\varphi$ satisfies the $A_1((0, 1), C)$ condition, then for
any subinterval $(a, b) \subseteq (0, 1)$ ($0 \le a < b \le 1$), the rescaled weight
$u \mapsto \varphi(a + (b - a) u)$ also satisfies the $A_1((0, 1), C)$ condition. -/
theorem isMuckenhouptOneWith_affineRescale {C : ℝ≥0} {φ : ℝ → ℝ}
    (hφ_nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ φ x) (hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1))
    (hA1 : MeasureTheory.IsMuckenhouptOneWith C (volume.restrict (Ioo (0 : ℝ) 1))
      (fun x ↦ ENNReal.ofReal (φ x)))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    MeasureTheory.IsMuckenhouptOneWith C (volume.restrict (Ioo (0 : ℝ) 1))
      (fun u ↦ ENNReal.ofReal (φ (a + (b - a) * u))) := by
  let ψ : ℝ → ℝ := fun u ↦ φ (a + (b - a) * u)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hmap : ∀ u ∈ Ioo (0 : ℝ) 1, a + (b - a) * u ∈ Ioo (0 : ℝ) 1 := by
    intro u hu
    refine ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hψ_nonneg : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ ψ u := fun u hu ↦ hφ_nonneg _ (hmap u hu)
  have hψ_int : IntegrableOn ψ (Ioo (0 : ℝ) 1) := by
    have hcomp : IntegrableOn (fun u ↦ φ ((b - a) * u + a)) (Ioo (0 : ℝ) 1) := by
      have himg : (fun u : ℝ ↦ (b - a) * u + a) '' Ioo (0 : ℝ) 1 = Ioo a b := by
        rw [image_affine_Ioo hba_pos]; congr 1 <;> ring
      have h1 : IntegrableOn φ ((fun u : ℝ ↦ (b - a) * u + a) '' Ioo (0 : ℝ) 1) := by
        rw [himg]; exact hφ_int.mono_set (Ioo_subset_Ioo ha hb)
      have h2 : IntegrableOn (fun u : ℝ ↦ |(b - a)| • φ ((b - a) * u + a)) (Ioo (0 : ℝ) 1) :=
        (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
          (fun u _ ↦ hasDerivWithinAt_affine u (Ioo (0 : ℝ) 1))
          (fun _ _ _ _ h ↦ mul_left_cancel₀ hba_pos.ne' (add_right_cancel h)) φ).mp h1
      have h3 : IntegrableOn (fun u : ℝ ↦ (b - a)⁻¹ * (|(b - a)| * φ ((b - a) * u + a)))
          (Ioo (0 : ℝ) 1) := by
        have h2' : IntegrableOn (fun u : ℝ ↦ |(b - a)| * φ ((b - a) * u + a)) (Ioo (0 : ℝ) 1) := by
          simpa only [smul_eq_mul] using h2
        exact h2'.const_mul (b - a)⁻¹
      refine h3.congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
      dsimp only
      rw [abs_of_pos hba_pos, inv_mul_cancel_left₀ hba_pos.ne']
    refine hcomp.congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
    dsimp [ψ]; ring_nf
  have hEss : IsEssInfA1On (Ioo (0 : ℝ) 1) (C : ℝ) φ :=
    (isEssInfA1On_iff_isMuckenhouptOneWith hφ_nonneg hφ_int).mpr hA1
  rw [← isEssInfA1On_iff_isMuckenhouptOneWith hψ_nonneg hψ_int]
  intro s t hst hst_sub
  let a' : ℝ := a + (b - a) * s
  let b' : ℝ := a + (b - a) * t
  have ha'b' : a' < b' := by dsimp [a', b']; nlinarith
  have hsub' : Ioo a' b' ⊆ Ioo (0 : ℝ) 1 := by
    have hst_cl : Icc s t ⊆ Icc (0 : ℝ) 1 := by
      rw [← closure_Ioo hst.ne, ← closure_Ioo zero_ne_one]
      exact closure_mono hst_sub
    have hs_mem : a' ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [(hst_cl (left_mem_Icc.mpr hst.le)).1],
       by nlinarith [(hst_cl (left_mem_Icc.mpr hst.le)).2]⟩
    have ht_mem : b' ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [(hst_cl (right_mem_Icc.mpr hst.le)).1],
       by nlinarith [(hst_cl (right_mem_Icc.mpr hst.le)).2]⟩
    exact Ioo_subset_Ioo hs_mem.1 ht_mem.2
  have havg_eq : (⨍ u in Ioo s t, ψ u) = ⨍ x in Ioo a' b', φ x := by
    have hts_pos : 0 < t - s := sub_pos.mpr hst
    have hb'a'_pos : 0 < b' - a' := sub_pos.mpr ha'b'
    have hch : (∫ u in Ioo s t, ψ u) = (b - a)⁻¹ * ∫ x in Ioo a' b', φ x := by
      have h1 : (∫ x in (fun u ↦ (b - a) * u + a) '' Ioo s t, φ x) =
          ∫ u in Ioo s t, |(b - a)| • φ ((b - a) * u + a) :=
        integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
          (fun u _ ↦ hasDerivWithinAt_affine u (Ioo s t))
          (fun _ _ _ _ h ↦ mul_left_cancel₀ hba_pos.ne' (add_right_cancel h)) φ
      have himg : (fun u ↦ (b - a) * u + a) '' Ioo s t = Ioo a' b' := by
        rw [image_affine_Ioo hba_pos]; congr 1 <;> dsimp [a', b'] <;> ring
      rw [himg, abs_of_pos hba_pos] at h1
      simp_rw [smul_eq_mul] at h1
      rw [integral_const_mul] at h1
      have h2 : (∫ u in Ioo s t, ψ u) = ∫ u in Ioo s t, φ ((b - a) * u + a) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
        dsimp [ψ]; ring_nf
      rw [h2, h1, inv_mul_cancel_left₀ hba_pos.ne']
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hch]
    have hvol_st : volume.real (Ioo s t) = t - s := by
      rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hts_pos.le]
    have hvol_ab : volume.real (Ioo a' b') = b' - a' := by
      rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hb'a'_pos.le]
    rw [hvol_st, hvol_ab]
    have hb'a'_eq : b' - a' = (b - a) * (t - s) := by dsimp [a', b']; ring
    rw [hb'a'_eq, mul_inv]
    ring
  have hess_eq : essInf φ (volume.restrict (Ioo a' b')) = essInf ψ (volume.restrict (Ioo s t)) := by
    let f : ℝ → ℝ := fun u ↦ (b - a) * u + a
    have hf_inj : Function.Injective f := fun u₁ u₂ h ↦
      mul_left_cancel₀ hba_pos.ne' (add_right_cancel h)
    have himg : f '' Ioo s t = Ioo a' b' := by
      rw [image_affine_Ioo hba_pos]; congr 1 <;> dsimp [a', b'] <;> ring
    have hψ_eq_f : ∀ u : ℝ, ψ u = φ (f u) := fun u ↦ by dsimp [ψ, f]; ring_nf
    obtain ⟨hφ_bdd, hφ_cobdd⟩ := ae_nonneg_isBounded_cobounded ha'b'
      (fun x hx ↦ hφ_nonneg x (hsub' hx)) (hφ_int.mono_set hsub')
    obtain ⟨hψ_bdd, hψ_cobdd⟩ := ae_nonneg_isBounded_cobounded hst
      (fun u hu ↦ hψ_nonneg u (hst_sub hu)) (hψ_int.mono_set hst_sub)
    refine le_antisymm ?_ ?_
    · refine le_essInf_of_ae_le _ ?_
      have hae : ∀ᵐ x ∂volume.restrict (Ioo a' b'),
          essInf φ (volume.restrict (Ioo a' b')) ≤ φ x := ae_essInf_le
      change ∀ᵐ u ∂volume.restrict (Ioo s t),
        essInf φ (volume.restrict (Ioo a' b')) ≤ ψ u
      rw [ae_restrict_iff' measurableSet_Ioo] at hae
      rw [ae_restrict_iff' measurableSet_Ioo]
      let N₁ : Set ℝ := {x ∈ Ioo a' b' | ¬ (essInf φ (volume.restrict (Ioo a' b')) ≤ φ x)}
      have hN₁_null : volume N₁ = 0 := by
        rw [ae_iff] at hae
        convert hae using 2; ext x; simp [N₁, not_imp, and_assoc]
      let M₁ : Set ℝ := toMeasurable volume N₁ ∩ Ioo a' b'
      have hM₁_meas : MeasurableSet M₁ :=
        (measurableSet_toMeasurable volume N₁).inter measurableSet_Ioo
      have hM₁_null : volume M₁ = 0 :=
        measure_mono_null inter_subset_left ((measure_toMeasurable N₁).trans hN₁_null)
      let P₁ : Set ℝ := {u ∈ Ioo s t | f u ∈ M₁}
      have hP₁_meas : MeasurableSet P₁ :=
        measurableSet_Ioo.inter (hM₁_meas.preimage (by fun_prop))
      have hfP₁_sub : f '' P₁ ⊆ M₁ := by
        rintro _ ⟨u, hu, rfl⟩; exact hu.2
      have hP₁_null : volume P₁ = 0 := by
        have hint_img : (∫ x in f '' P₁, (1 : ℝ)) = ∫ u in P₁, |(b - a)| • (1 : ℝ) :=
          integral_image_eq_integral_abs_deriv_smul hP₁_meas
            (fun u _ ↦ hasDerivWithinAt_affine u P₁) hf_inj.injOn (fun _ ↦ (1 : ℝ))
        rw [setIntegral_measure_zero _ (measure_mono_null hfP₁_sub hM₁_null),
          setIntegral_const] at hint_img
        simp only [smul_eq_mul, mul_one, abs_of_pos hba_pos] at hint_img
        have hvol0 : volume.real P₁ = 0 :=
          (mul_eq_zero.mp hint_img.symm).resolve_right hba_pos.ne'
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hvol0
        rcases hvol0 with h0 | htop
        · exact h0
        · exfalso
          have hmon : volume P₁ ≤ volume (Ioo s t) := measure_mono (fun _ h ↦ h.1)
          rw [htop] at hmon
          exact not_top_lt (hmon.trans_lt measure_Ioo_lt_top)
      rw [ae_iff]
      refine measure_mono_null (fun u hu ↦ ?_) hP₁_null
      simp only [mem_ofPred_eq, not_imp] at hu
      rw [hψ_eq_f] at hu
      have hfu : f u ∈ Ioo a' b' := himg ▸ mem_image_of_mem f hu.1
      exact ⟨hu.1, ⟨subset_toMeasurable volume N₁ ⟨hfu, hu.2⟩, hfu⟩⟩
    · refine le_essInf_of_ae_le _ ?_
      have hae : ∀ᵐ u ∂volume.restrict (Ioo s t),
          essInf ψ (volume.restrict (Ioo s t)) ≤ ψ u := ae_essInf_le
      change ∀ᵐ x ∂volume.restrict (Ioo a' b'),
        essInf ψ (volume.restrict (Ioo s t)) ≤ φ x
      rw [ae_restrict_iff' measurableSet_Ioo] at hae
      rw [ae_restrict_iff' measurableSet_Ioo]
      let N : Set ℝ := {u ∈ Ioo s t | ¬ (essInf ψ (volume.restrict (Ioo s t)) ≤ ψ u)}
      have hN_null : volume N = 0 := by
        rw [ae_iff] at hae
        convert hae using 2; ext u; simp [N, not_imp, and_assoc]
      let M : Set ℝ := toMeasurable volume N ∩ Ioo s t
      have hM_meas : MeasurableSet M :=
        (measurableSet_toMeasurable volume N).inter measurableSet_Ioo
      have hM_sub : M ⊆ Ioo s t := inter_subset_right
      have hM_null : volume M = 0 :=
        measure_mono_null inter_subset_left ((measure_toMeasurable N).trans hN_null)
      have hfM_null : volume (f '' M) = 0 := by
        have hint_img : (∫ x in f '' M, (1 : ℝ)) = ∫ u in M, |(b - a)| • (1 : ℝ) :=
          integral_image_eq_integral_abs_deriv_smul hM_meas
            (fun u _ ↦ hasDerivWithinAt_affine u M) hf_inj.injOn (fun _ ↦ (1 : ℝ))
        rw [setIntegral_const, smul_eq_mul, mul_one, setIntegral_measure_zero _ hM_null] at hint_img
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hint_img
        rcases hint_img with h0 | htop
        · exact h0
        · exfalso
          have hsub_ab : f '' M ⊆ Ioo a' b' := himg ▸ image_mono hM_sub
          have hmon : volume (f '' M) ≤ volume (Ioo a' b') := measure_mono hsub_ab
          rw [htop] at hmon
          exact not_top_lt (hmon.trans_lt measure_Ioo_lt_top)
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hfM_null
      simp only [mem_ofPred_eq, not_imp] at hx
      rw [← himg] at hx
      obtain ⟨⟨u, hu_st, rfl⟩, hnot⟩ := hx
      rw [← hψ_eq_f] at hnot
      exact ⟨u, ⟨subset_toMeasurable volume N ⟨hu_st, hnot⟩, hu_st⟩, rfl⟩
  rw [havg_eq, ← hess_eq]
  exact hEss a' b' ha'b' hsub'

end EssInfEquivalence

end

end Papers.arxiv_2507_10788
