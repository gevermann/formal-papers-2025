module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Polling on a circle with non-uniform batch arrivals", arXiv:2503.04448v1,
   https://arxiv.org/abs/2503.04448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04448.ExhaustivePicard
public import Papers.arxiv_2503_04448.NumericalConvergence
public import Papers.arxiv_2503_04448.Witnesses

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2503_04448.CircleCalculus

/-!
# Numerical Discretization Error Bounds

Slice oscillation suprema `supDiffFirst` and `supDiffSecond`, repaired analytical continuity
estimates for `picardLimit`, and repaired left-Riemann discretization error bounds between
`picardLimit` and `discPicardIter` for Tim Engels, Ivo Adan, Onno Boxma, and Jacques Resing,
*Polling on a circle with non-uniform batch arrivals* (`arXiv:2503.04448`, Appendix C.1).
Boundary counterexamples to the unguarded statements live in
`Papers.«arxiv-2503.04448».NumericalErrorCounterexamples`. All results are proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.04448».supDiffFirst`, `supDiffSecond`: slice difference suprema on
  $[0, 1]^2$.
* `Papers.«arxiv-2503.04448».PollingCircle.picardLimit_le_bound`,
  `abs_picardLimit_sub_first_le`, `abs_picardLimit_sub_second_le`: pointwise upper bound and
  arc-guarded first- and second-coordinate difference bounds for `picardLimit`.
* `Papers.«arxiv-2503.04448».gridOscFirst`, `gridOscSecond`,
  `PollingCircle.riemannErrorEps`: grid-cell oscillation suprema and repaired Riemann
  discretization error constant.
* `Papers.«arxiv-2503.04448».PollingCircle.abs_picardLimit_sub_discPicardLimit_le`,
  `abs_picardLimit_sub_discPicardIter_le`: discretization error bounds for the discrete fixed
  point and stopping iterate.

## Source correspondence

* Appendix C.1 (`main.tex`, `lemma:gproperties`, lines 2261–2373):
  bounds \eqref{eq:app_boundg}–\eqref{eq:app_bounddiffyg} on $g^*$.
* Appendix C.1 (`main.tex`, `prop:error`, lines 2377–2450): numerical discretization error bound
  between $g^*$ and $g_n$.

## Formalization notes

* Repaired forms of `lemma:gproperties` (`main.tex`, lines 2268–2287) and `prop:error`
  (`main.tex`, lines 2378–2389) are stated and proved here; genuine-carrier counterexamples to
  the unguarded printed statements are established in
  `Papers.«arxiv-2503.04448».NumericalErrorCounterexamples`.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_04448

section SliceSuprema

/-- Supremum $\sup_{v \in [0, 1]} |b(x, v) - b(u, v)|$ of the first-coordinate slice difference
across $v \in [0, 1]$. -/
def supDiffFirst (b : ℝ → ℝ → ℝ) (x u : ℝ) : ℝ :=
  sSup ((fun v ↦ |b x v - b u v|) '' Set.Icc (0 : ℝ) 1)

/-- Definitional formula for `supDiffFirst`. -/
theorem supDiffFirst_def (b : ℝ → ℝ → ℝ) (x u : ℝ) :
    supDiffFirst b x u = sSup ((fun v ↦ |b x v - b u v|) '' Set.Icc (0 : ℝ) 1) := (rfl)

/-- Supremum $\sup_{v \in [0, 1]} |b(v, y) - b(v, u)|$ of the second-coordinate slice difference
across $v \in [0, 1]$. -/
def supDiffSecond (b : ℝ → ℝ → ℝ) (y u : ℝ) : ℝ :=
  sSup ((fun v ↦ |b v y - b v u|) '' Set.Icc (0 : ℝ) 1)

/-- Definitional formula for `supDiffSecond`. -/
theorem supDiffSecond_def (b : ℝ → ℝ → ℝ) (y u : ℝ) :
    supDiffSecond b y u = sSup ((fun v ↦ |b v y - b v u|) '' Set.Icc (0 : ℝ) 1) := (rfl)

/-- Nonnegativity of `supDiffFirst`. -/
theorem supDiffFirst_nonneg (b : ℝ → ℝ → ℝ) (x u : ℝ) : 0 ≤ supDiffFirst b x u :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)

/-- Symmetry of `supDiffFirst` in `x` and `u`. -/
theorem supDiffFirst_comm (b : ℝ → ℝ → ℝ) (x u : ℝ) :
    supDiffFirst b x u = supDiffFirst b u x := by
  simp only [supDiffFirst_def, abs_sub_comm]

/-- Vanishing of `supDiffFirst` on the diagonal `u = x`. -/
@[simp]
theorem supDiffFirst_self (b : ℝ → ℝ → ℝ) (x : ℝ) : supDiffFirst b x x = 0 :=
  le_antisymm
    (csSup_le ⟨0, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩ (by rintro _ ⟨_, _, rfl⟩; simp))
    (supDiffFirst_nonneg b x x)

/-- Pointwise bound `|b x v - b u v| ≤ supDiffFirst b x u` for `BddMeasIcc2 b` and
`x, u, v ∈ [0, 1]`. -/
theorem abs_sub_le_supDiffFirst {b : ℝ → ℝ → ℝ} (hb : BddMeasIcc2 b)
    {x u v : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |b x v - b u v| ≤ supDiffFirst b x u := by
  refine le_csSup ⟨2 * supNormIcc2 b, ?_⟩ ⟨v, hv, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  linarith [abs_sub_le (b x w) 0 (b u w), show |b x w - 0| = |b x w| by simp,
    show |0 - b u w| = |b u w| by simp,
    abs_le_supNormIcc2 hb hx hw, abs_le_supNormIcc2 hb hu hw]

/-- Upper bound `supDiffFirst b x u ≤ 2 * supNormIcc2 b` on `[0, 1]`. -/
theorem supDiffFirst_le_two_mul_supNormIcc2 {b : ℝ → ℝ → ℝ} (hb : BddMeasIcc2 b)
    {x u : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    supDiffFirst b x u ≤ 2 * supNormIcc2 b :=
  csSup_le ⟨|b x 0 - b u 0|, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ (by
    rintro _ ⟨v, hv, rfl⟩
    linarith [abs_sub_le (b x v) 0 (b u v), show |b x v - 0| = |b x v| by simp,
      show |0 - b u v| = |b u v| by simp,
      abs_le_supNormIcc2 hb hx hv, abs_le_supNormIcc2 hb hu hv])

/-- Nonnegativity of `supDiffSecond`. -/
theorem supDiffSecond_nonneg (b : ℝ → ℝ → ℝ) (y u : ℝ) : 0 ≤ supDiffSecond b y u :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)

/-- Symmetry of `supDiffSecond` in `y` and `u`. -/
theorem supDiffSecond_comm (b : ℝ → ℝ → ℝ) (y u : ℝ) :
    supDiffSecond b y u = supDiffSecond b u y := by
  simp only [supDiffSecond_def, abs_sub_comm]

/-- Vanishing of `supDiffSecond` on the diagonal `u = y`. -/
@[simp]
theorem supDiffSecond_self (b : ℝ → ℝ → ℝ) (y : ℝ) : supDiffSecond b y y = 0 :=
  le_antisymm
    (csSup_le ⟨0, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩ (by rintro _ ⟨_, _, rfl⟩; simp))
    (supDiffSecond_nonneg b y y)

/-- Pointwise bound `|b v y - b v u| ≤ supDiffSecond b y u` for `BddMeasIcc2 b` and
`y, u, v ∈ [0, 1]`. -/
theorem abs_sub_le_supDiffSecond {b : ℝ → ℝ → ℝ} (hb : BddMeasIcc2 b)
    {y u v : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |b v y - b v u| ≤ supDiffSecond b y u := by
  refine le_csSup ⟨2 * supNormIcc2 b, ?_⟩ ⟨v, hv, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  linarith [abs_sub_le (b w y) 0 (b w u), show |b w y - 0| = |b w y| by simp,
    show |0 - b w u| = |b w u| by simp,
    abs_le_supNormIcc2 hb hw hy, abs_le_supNormIcc2 hb hw hu]

/-- Upper bound `supDiffSecond b y u ≤ 2 * supNormIcc2 b` on `[0, 1]`. -/
theorem supDiffSecond_le_two_mul_supNormIcc2 {b : ℝ → ℝ → ℝ} (hb : BddMeasIcc2 b)
    {y u : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    supDiffSecond b y u ≤ 2 * supNormIcc2 b :=
  csSup_le ⟨|b 0 y - b 0 u|, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ (by
    rintro _ ⟨v, hv, rfl⟩
    linarith [abs_sub_le (b v y) 0 (b v u), show |b v y - 0| = |b v y| by simp,
      show |0 - b v u| = |b v u| by simp,
      abs_le_supNormIcc2 hb hv hy, abs_le_supNormIcc2 hb hv hu])

end SliceSuprema

namespace PollingCircle

section GProperties

private lemma intervalIntegrable_of_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) :
    IntervalIntegrable g volume a b :=
  hg.mono_set (Set.uIcc_subset_uIcc (by simpa using ha) (by simpa using hb))

private lemma abs_circleIntegral_le_circleIntegral_abs {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (f : ℝ → ℝ) :
    |circleIntegral a b f| ≤ circleIntegral a b (fun u ↦ |f u|) := by
  have hstep {c d : ℝ} (hcd : c ≤ d) : |∫ x in c..d, f x| ≤ ∫ x in c..d, |f x| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := f) (μ := volume) hcd
  rw [circleIntegral_def, circleIntegral_def]; split_ifs with hab
  · exact hstep hab
  · exact (abs_add_le _ _).trans (add_le_add (hstep ha.2) (hstep hb.1))

private lemma circleIntegral_affine_pi_le (pc : PollingCircle) {a b K D : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    circleIntegral a b (fun v ↦ K * pc.pi v + D) ≤ K + D := by
  rw [circleIntegral_add ha hb (pc.pi_intervalIntegrable.const_mul K) intervalIntegrable_const,
    circleIntegral_smul]
  have hpi_le : circleIntegral a b pc.pi ≤ 1 :=
    (circleIntegral_le_integral_zero_one ha hb pc.pi_intervalIntegrable pc.hpi_nonneg).trans_eq
      pc.hpi_int
  have hconst_le : circleIntegral a b (fun _ ↦ D) ≤ D :=
    (circleIntegral_le_integral_zero_one ha hb intervalIntegrable_const fun _ _ ↦ hD).trans_eq
      (by simp)
  nlinarith

private lemma abs_integral_picardLimit_pair_le (pc : PollingCircle) {b : ℝ → ℝ → ℝ}
    (hb : BddMeasIcc2 b) {x z s t : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hst : s ≤ t) :
    |∫ v in s..t, (pc.picardLimit b x v + pc.picardLimit b z v)| ≤
      2 * supNormIcc2 b *
        ∫ v in s..t, (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi v) := by
  have hg := pc.bddMeasIcc2_picardLimit hb
  have hintL : IntervalIntegrable
      (fun v ↦ |pc.picardLimit b x v + pc.picardLimit b z v|) volume s t :=
    intervalIntegrable_of_mem_Icc hs ht
      (((hg.intervalIntegrable_right hx).add (hg.intervalIntegrable_right hz)).norm)
  have hintW : IntervalIntegrable
      (fun v ↦ 1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi v) volume s t :=
    intervalIntegrable_of_mem_Icc hs ht
      (intervalIntegrable_const.add (pc.pi_intervalIntegrable.const_mul _))
  have hnorm : |∫ v in s..t, (pc.picardLimit b x v + pc.picardLimit b z v)| ≤
      ∫ v in s..t, |pc.picardLimit b x v + pc.picardLimit b z v| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := fun v ↦ pc.picardLimit b x v + pc.picardLimit b z v) (μ := volume) hst
  refine hnorm.trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hst hintL (hintW.const_mul _) fun v hv ↦ ?_
  have hv01 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.trans hv.1, hv.2.trans ht.2⟩
  have h1 := pc.abs_picardLimit_le hb hx hv01
  have h2 := pc.abs_picardLimit_le hb hz hv01
  linarith [abs_add_le (pc.picardLimit b x v) (pc.picardLimit b z v),
    show 2 * (supNormIcc2 b +
        2 * pc.rho * (1 + pc.rho) * pc.pi v / (1 - pc.rho) * supNormIcc2 b) =
      2 * supNormIcc2 b * (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi v) by ring]

/-- Pointwise upper bound on the analytical fixed point `picardLimit b` on `[0, 1]^2`. -/
theorem picardLimit_le_bound (pc : PollingCircle) {b : ℝ → ℝ → ℝ} (hb : BddMeasIcc2 b)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.picardLimit b x y ≤
      supNormIcc2 b + 2 * pc.rho * (1 + pc.rho) * pc.pi y / (1 - pc.rho) * supNormIcc2 b :=
  (le_abs_self _).trans (pc.abs_picardLimit_le hb hx hy)

/-- First-coordinate difference bound for `picardLimit b` when `x ≤ u` and `y ∉ [x, u)`. -/
theorem abs_picardLimit_sub_first_le (pc : PollingCircle) {b : ℝ → ℝ → ℝ} (hb : BddMeasIcc2 b)
    {x u y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hxu : x ≤ u) (hy_out : y ∉ Set.Ico x u) :
    |pc.picardLimit b x y - pc.picardLimit b u y| ≤
      (2 * pc.rho * supNormIcc2 b * pc.pi y / (1 - pc.rho)) *
        (∫ v in x..u, (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi v)) +
      supDiffFirst b x u * (1 + 2 * pc.rho * pc.pi y / (1 - pc.rho)) := by
  let g := pc.picardLimit b
  have hg : BddMeasIcc2 g := pc.bddMeasIcc2_picardLimit hb
  have hsol := (pc.isPicardSolution_iff b g).mp (pc.isPicardSolution_picardLimit hb)
  let I_xu := ∫ v in x..u, (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi v)
  have hI_nn : 0 ≤ I_xu := intervalIntegral.integral_nonneg hxu fun v hv ↦ by
    have hv01 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans hv.1, hv.2.trans hu.2⟩
    exact add_nonneg zero_le_one (mul_nonneg
      (div_nonneg (by positivity [pc.rho_pos]) pc.one_sub_rho_pos.le) (pc.hpi_nonneg v hv01))
  let A := 2 * supNormIcc2 b * I_xu
  have hA_nn : 0 ≤ A := mul_nonneg (mul_nonneg zero_le_two (supNormIcc2_nonneg b)) hI_nn
  let D := supDiffFirst b x u
  have hD_nn : 0 ≤ D := supDiffFirst_nonneg b x u
  let M := 2 * supNormIcc2 g
  have hM_nn : 0 ≤ M := mul_nonneg zero_le_two (supNormIcc2_nonneg g)
  let c := pc.rho / (1 - pc.rho)
  have hc_nn : 0 ≤ c := div_nonneg pc.rho_pos.le pc.one_sub_rho_pos.le
  have hc_fix : pc.rho * (1 + c) = c := by
    dsimp only [c]; have hne := pc.one_sub_rho_pos.ne'; field_simp [hne]; ring
  let C := c * A
  have hC_nn : 0 ≤ C := mul_nonneg hc_nn hA_nn
  have hC_fix : pc.rho * (A + C) = C := by
    change pc.rho * (A + c * A) = c * A
    calc pc.rho * (A + c * A) = pc.rho * (1 + c) * A := by ring
      _ = c * A := by rw [hc_fix]
  have hint_diff : IntervalIntegrable (fun v ↦ |g x v - g u v|) volume 0 1 :=
    ((hg.intervalIntegrable_right hx).sub (hg.intervalIntegrable_right hu)).norm
  have hone_step : ∀ z ∈ Set.Icc (0 : ℝ) 1, z ∉ Set.Ico x u →
      |g x z - g u z| ≤ pc.rho * pc.pi z * A +
        pc.rho * pc.pi z * circleIntegral u z (fun v ↦ |g x v - g u v|) + D := by
    intro z hz hz_out
    have hdist : circleDist x u + circleDist u z = circleDist x z := by
      rw [circleDist_add_eq_iff]
      by_cases huz : u ≤ z
      · exact Or.inl ⟨hxu.trans huz, hxu, huz⟩
      · have hzx : z < x := by
          by_contra hxz; exact hz_out ⟨not_lt.mp hxz, lt_of_not_ge huz⟩
        exact Or.inr ⟨hzx, Or.inl hxu⟩
    have hgx := (hg.intervalIntegrable_right hx).add (hg.intervalIntegrable_right hz)
    have hgu := (hg.intervalIntegrable_right hu).add (hg.intervalIntegrable_right hz)
    have hsplit := circleIntegral_split_of_mem hx hu hz hdist hgx
    rw [circleIntegral_of_le hxu] at hsplit
    have hci_sub : circleIntegral x z (fun v ↦ g x v + g z v) -
        circleIntegral u z (fun v ↦ g u v + g z v) =
        (∫ v in x..u, (g x v + g z v)) + circleIntegral u z (fun v ↦ g x v - g u v) := by
      have hsub := circleIntegral_sub hu hz hgx hgu
      have hcongr : circleIntegral u z (fun v ↦ (g x v + g z v) - (g u v + g z v)) =
          circleIntegral u z (fun v ↦ g x v - g u v) :=
        circleIntegral_congr_Icc hu hz fun _ _ ↦ by ring
      linarith
    have heq : g x z - g u z =
        pc.rho * pc.pi z * ((∫ v in x..u, (g x v + g z v)) +
          circleIntegral u z (fun v ↦ g x v - g u v)) + (b x z - b u z) := by
      rw [hsol x hx z hz, hsol u hu z hz, picardStep_def, picardStep_def,
        picardKernel_def, picardKernel_def]
      linarith [congrArg (pc.rho * pc.pi z * ·) hci_sub]
    have hcoef_nn : 0 ≤ pc.rho * pc.pi z := mul_nonneg pc.rho_pos.le (pc.hpi_nonneg z hz)
    have h1 := pc.abs_integral_picardLimit_pair_le hb hx hz hx hu hxu
    have h2 := abs_circleIntegral_le_circleIntegral_abs hu hz (fun v ↦ g x v - g u v)
    have h3 := abs_sub_le_supDiffFirst hb hx hu hz
    rw [heq]
    have habs1 := abs_add_le
      (pc.rho * pc.pi z * ((∫ v in x..u, (g x v + g z v)) +
        circleIntegral u z (fun v ↦ g x v - g u v))) (b x z - b u z)
    rw [abs_mul, abs_of_nonneg hcoef_nn] at habs1
    have habs2 := mul_le_mul_of_nonneg_left
      (abs_add_le (∫ v in x..u, (g x v + g z v))
        (circleIntegral u z (fun v ↦ g x v - g u v))) hcoef_nn
    nlinarith
  have harc_mono : ∀ {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (_ : z ∉ Set.Ico x u)
      {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 1),
      (∀ v ∈ Set.Icc (0 : ℝ) 1, v ∉ Set.Ico x u → |g x v - g u v| ≤ w v) →
      circleIntegral u z (fun v ↦ |g x v - g u v|) ≤ circleIntegral u z w := by
    intro z hz hz_out w hw hle
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rw [circleIntegral_def, circleIntegral_def]
    split_ifs with huz
    · exact intervalIntegral.integral_mono_on huz
        (intervalIntegrable_of_mem_Icc hu hz hint_diff) (intervalIntegrable_of_mem_Icc hu hz hw)
        fun v hv ↦ hle v ⟨hu.1.trans hv.1, hv.2.trans hz.2⟩ fun h ↦ absurd h.2 (not_lt.mpr hv.1)
    · have hzx : z < x := by
        by_contra hxz; exact hz_out ⟨not_lt.mp hxz, lt_of_not_ge huz⟩
      exact add_le_add
        (intervalIntegral.integral_mono_on hu.2
          (intervalIntegrable_of_mem_Icc hu h1 hint_diff) (intervalIntegrable_of_mem_Icc hu h1 hw)
          fun v hv ↦ hle v ⟨hu.1.trans hv.1, hv.2⟩ fun h ↦ absurd h.2 (not_lt.mpr hv.1))
        (intervalIntegral.integral_mono_on hz.1
          (intervalIntegrable_of_mem_Icc h0 hz hint_diff) (intervalIntegrable_of_mem_Icc h0 hz hw)
          fun v hv ↦ hle v ⟨hv.1, hv.2.trans hz.2⟩
            fun h ↦ absurd (hv.2.trans_lt hzx) (not_lt.mpr h.1))
  have hind : ∀ (k : ℕ) (z : ℝ), z ∈ Set.Icc (0 : ℝ) 1 → z ∉ Set.Ico x u →
      |g x z - g u z| ≤
        (pc.rho ^ (k + 1) * M + C + D * c) * pc.pi z + D := by
    intro k; induction k with
    | zero =>
      intro z hz hz_out
      have hci_M : circleIntegral u z (fun v ↦ |g x v - g u v|) ≤ M := by
        refine (harc_mono hz hz_out intervalIntegrable_const fun v hv _ ↦ ?_).trans
          ((circleIntegral_le_integral_zero_one hu hz intervalIntegrable_const
            fun _ _ ↦ hM_nn).trans_eq (by simp))
        linarith [abs_sub_le (g x v) 0 (g u v), show |g x v - 0| = |g x v| by simp,
          show |0 - g u v| = |g u v| by simp,
          abs_le_supNormIcc2 hg hx hv, abs_le_supNormIcc2 hg hu hv]
      have hrho_le_c : pc.rho ≤ c := by
        dsimp only [c]
        rw [le_div_iff₀ pc.one_sub_rho_pos]
        nlinarith [sq_nonneg pc.rho]
      have hstep := hone_step z hz hz_out
      have hpiz : 0 ≤ pc.pi z := pc.hpi_nonneg z hz
      have hcoef_nn : 0 ≤ pc.rho * pc.pi z := mul_nonneg pc.rho_pos.le hpiz
      have hA_le_C : pc.rho * A ≤ C := mul_le_mul_of_nonneg_right hrho_le_c hA_nn
      have hACz : pc.rho * pc.pi z * A ≤ C * pc.pi z := by
        have := mul_le_mul_of_nonneg_right hA_le_C hpiz; linarith
      have hMz : pc.rho * pc.pi z * circleIntegral u z (fun v ↦ |g x v - g u v|) ≤
          pc.rho * M * pc.pi z := by
        have := mul_le_mul_of_nonneg_left hci_M hcoef_nn; linarith
      rw [pow_one]
      linarith [mul_nonneg (mul_nonneg hD_nn hc_nn) hpiz,
        show (pc.rho * M + C + D * c) * pc.pi z + D =
          pc.rho * M * pc.pi z + C * pc.pi z + D * c * pc.pi z + D by ring]
    | succ k ih =>
      intro z hz hz_out
      let K := pc.rho ^ (k + 1) * M + C + D * c
      have hK_nn : 0 ≤ K := add_nonneg
        (add_nonneg (mul_nonneg (pow_nonneg pc.rho_pos.le _) hM_nn) hC_nn)
        (mul_nonneg hD_nn hc_nn)
      have hci : circleIntegral u z (fun v ↦ |g x v - g u v|) ≤ K + D :=
        (harc_mono hz hz_out ((pc.pi_intervalIntegrable.const_mul K).add intervalIntegrable_const)
          fun v hv hv_out ↦ ih v hv hv_out).trans (pc.circleIntegral_affine_pi_le hu hz hK_nn hD_nn)
      have hstep := hone_step z hz hz_out
      have hcoef_nn : 0 ≤ pc.rho * pc.pi z := mul_nonneg pc.rho_pos.le (pc.hpi_nonneg z hz)
      calc |g x z - g u z|
          ≤ pc.rho * pc.pi z * A + pc.rho * pc.pi z * (K + D) + D := by nlinarith
        _ = (pc.rho ^ (k + 2) * M + pc.rho * (A + C) + D * (pc.rho * (1 + c))) * pc.pi z + D := by
            dsimp only [K]; rw [pow_succ]; ring
        _ = (pc.rho ^ (k + 2) * M + C + D * c) * pc.pi z + D := by rw [hC_fix, hc_fix]
  have htend : Tendsto
      (fun k : ℕ ↦ (pc.rho ^ (k + 1) * M + C + D * c) * pc.pi y + D)
      atTop (𝓝 ((0 + C + D * c) * pc.pi y + D)) := by
    have hp : Tendsto (fun k : ℕ ↦ pc.rho ^ (k + 1) * M) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        ((tendsto_add_atTop_iff_nat 1).mpr
          (tendsto_pow_atTop_nhds_zero_of_lt_one pc.rho_pos.le pc.rho_lt_one)).mul_const M
    exact (((hp.add tendsto_const_nhds).add tendsto_const_nhds).mul_const (pc.pi y)).add
      tendsto_const_nhds
  have hlim := ge_of_tendsto' htend fun k ↦ hind k y hy hy_out
  have hextra : 0 ≤ D * (c * pc.pi y) :=
    mul_nonneg hD_nn (mul_nonneg hc_nn (pc.hpi_nonneg y hy))
  refine hlim.trans ?_
  dsimp only [C, A, c, D, I_xu] at hextra ⊢
  linarith [show (0 + pc.rho / (1 - pc.rho) * (2 * supNormIcc2 b * I_xu) +
        supDiffFirst b x u * (pc.rho / (1 - pc.rho))) * pc.pi y + supDiffFirst b x u +
        supDiffFirst b x u * (pc.rho / (1 - pc.rho) * pc.pi y) =
      (2 * pc.rho * supNormIcc2 b * pc.pi y / (1 - pc.rho)) * I_xu +
        supDiffFirst b x u * (1 + 2 * pc.rho * pc.pi y / (1 - pc.rho)) by ring]

/-- Second-coordinate difference bound for `picardLimit b` when `y ≤ u` and `x ∉ (y, u]`. -/
theorem abs_picardLimit_sub_second_le (pc : PollingCircle) {b : ℝ → ℝ → ℝ} (hb : BddMeasIcc2 b)
    {x y u : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hyu : y ≤ u) (hx_out : x ∉ Set.Ioc y u) :
    |pc.picardLimit b x y - pc.picardLimit b x u| ≤
      (2 * pc.rho * (2 - pc.rho) * supNormIcc2 b * pc.pi y / (1 - pc.rho)) *
        (∫ ω in y..u, (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi ω)) +
      pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi y * supDiffFirst b u y +
      2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * supNormIcc2 b * |pc.pi y - pc.pi u| +
      |b x y - b x u| := by
  let g := pc.picardLimit b
  have hg : BddMeasIcc2 g := pc.bddMeasIcc2_picardLimit hb
  have hsol := (pc.isPicardSolution_iff b g).mp (pc.isPicardSolution_picardLimit hb)
  let I_yu := ∫ ω in y..u, (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi ω)
  have hI_nn : 0 ≤ I_yu := intervalIntegral.integral_nonneg hyu fun ω hω ↦ by
    have hω01 : ω ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.trans hω.1, hω.2.trans hu.2⟩
    exact add_nonneg zero_le_one (mul_nonneg
      (div_nonneg (by positivity [pc.rho_pos]) pc.one_sub_rho_pos.le) (pc.hpi_nonneg ω hω01))
  have hdist : circleDist x y + circleDist y u = circleDist x u := by
    rw [circleDist_add_eq_iff]
    by_cases hxy : x ≤ y
    · exact Or.inl ⟨hxy.trans hyu, hxy, hyu⟩
    · have hux : u < x := by
        by_contra hxu; exact hx_out ⟨lt_of_not_ge hxy, not_lt.mp hxu⟩
      exact Or.inr ⟨hux, Or.inr hyu⟩
  have hgy := (hg.intervalIntegrable_right hx).add (hg.intervalIntegrable_right hy)
  have hgu := (hg.intervalIntegrable_right hx).add (hg.intervalIntegrable_right hu)
  have hsplit := circleIntegral_split_of_mem hx hy hu hdist hgu
  rw [circleIntegral_of_le hyu] at hsplit
  have hci_diff : circleIntegral x y (fun v ↦ g x v + g y v) -
      circleIntegral x u (fun v ↦ g x v + g u v) =
      circleIntegral x y (fun v ↦ g y v - g u v) - ∫ ω in y..u, (g x ω + g u ω) := by
    have hsub := circleIntegral_sub hx hy hgy hgu
    have hcongr : circleIntegral x y (fun v ↦ (g x v + g y v) - (g x v + g u v)) =
        circleIntegral x y (fun v ↦ g y v - g u v) :=
      circleIntegral_congr_Icc hx hy fun _ _ ↦ by ring
    linarith
  have heq : g x y - g x u =
      pc.rho * pc.pi y * (circleIntegral x y (fun v ↦ g y v - g u v) -
        ∫ ω in y..u, (g x ω + g u ω)) +
      pc.rho * (pc.pi y - pc.pi u) * circleIntegral x u (fun v ↦ g x v + g u v) +
      (b x y - b x u) := by
    rw [hsol x hx y hy, hsol x hx u hu, picardStep_def, picardStep_def,
      picardKernel_def, picardKernel_def]
    linarith [congrArg (pc.rho * pc.pi y * ·) hci_diff]
  have hpartA : |∫ ω in y..u, (g x ω + g u ω)| ≤ 2 * supNormIcc2 b * I_yu :=
    pc.abs_integral_picardLimit_pair_le hb hx hu hy hu hyu
  let K₁ := 2 * pc.rho * supNormIcc2 b * I_yu / (1 - pc.rho) +
    supDiffFirst b u y * (2 * pc.rho / (1 - pc.rho))
  let D₁ := supDiffFirst b u y
  have hD₁_nn : 0 ≤ D₁ := supDiffFirst_nonneg b u y
  have hK₁_nn : 0 ≤ K₁ := add_nonneg
    (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two pc.rho_pos.le)
      (supNormIcc2_nonneg b)) hI_nn) pc.one_sub_rho_pos.le)
    (mul_nonneg hD₁_nn (div_nonneg (mul_nonneg zero_le_two pc.rho_pos.le) pc.one_sub_rho_pos.le))
  have hpartB : |circleIntegral x y (fun v ↦ g y v - g u v)| ≤ K₁ + D₁ := by
    let F : ℝ → ℝ := fun v ↦ if v = y then 0 else |g y v - g u v|
    have hae_F : (fun v ↦ |g y v - g u v|) =ᵐ[volume] F :=
      Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton y)) fun v hvy ↦ by
        rw [Set.mem_singleton_iff] at hvy
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h hvy).symm
    have hint_F : IntervalIntegrable F volume 0 1 :=
      (((hg.intervalIntegrable_right hy).sub (hg.intervalIntegrable_right hu)).norm).congr_ae
        (ae_mono Measure.restrict_le_self hae_F)
    have hci_eq : circleIntegral x y (fun v ↦ |g y v - g u v|) = circleIntegral x y F :=
      circleIntegral_congr_ae_Icc hx hy (ae_mono Measure.restrict_le_self hae_F)
    let W : ℝ → ℝ := fun v ↦ K₁ * pc.pi v + D₁
    have hint_W : IntervalIntegrable W volume 0 1 :=
      (pc.pi_intervalIntegrable.const_mul K₁).add intervalIntegrable_const
    have hpt : ∀ v ∈ Set.Icc (0 : ℝ) 1, (v ≠ y → v ∉ Set.Ico y u) → F v ≤ W v := by
      intro v hv hv_out
      dsimp only [F, W]
      split_ifs with hvy
      · exact add_nonneg (mul_nonneg hK₁_nn (pc.hpi_nonneg v hv)) hD₁_nn
      · have hfirst := pc.abs_picardLimit_sub_first_le hb hy hu hv hyu (hv_out hvy)
        rw [supDiffFirst_comm b y u] at hfirst
        exact hfirst.trans_eq (by dsimp only [K₁, D₁, I_yu]; ring)
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hF_le_W : circleIntegral x y F ≤ circleIntegral x y W := by
      rw [circleIntegral_def, circleIntegral_def]
      split_ifs with hxy
      · exact intervalIntegral.integral_mono_on hxy
          (intervalIntegrable_of_mem_Icc hx hy hint_F) (intervalIntegrable_of_mem_Icc hx hy hint_W)
          fun v hv ↦ hpt v ⟨hx.1.trans hv.1, hv.2.trans hy.2⟩
            fun hvy hmem ↦ absurd (lt_of_le_of_ne hv.2 hvy) (not_lt.mpr hmem.1)
      · have hux : u < x := by
          by_contra hxu; exact hx_out ⟨lt_of_not_ge hxy, not_lt.mp hxu⟩
        exact add_le_add
          (intervalIntegral.integral_mono_on hx.2
            (intervalIntegrable_of_mem_Icc hx h1 hint_F)
            (intervalIntegrable_of_mem_Icc hx h1 hint_W)
            fun v hv ↦ hpt v ⟨hx.1.trans hv.1, hv.2⟩
              fun _ hmem ↦ absurd (hux.trans_le hv.1) (not_lt.mpr hmem.2.le))
          (intervalIntegral.integral_mono_on hy.1
            (intervalIntegrable_of_mem_Icc h0 hy hint_F)
            (intervalIntegrable_of_mem_Icc h0 hy hint_W)
            fun v hv ↦ hpt v ⟨hv.1, hv.2.trans hy.2⟩
              fun hvy hmem ↦ absurd (lt_of_le_of_ne hv.2 hvy) (not_lt.mpr hmem.1))
    exact (abs_circleIntegral_le_circleIntegral_abs hx hy _).trans
      (hci_eq.trans_le (hF_le_W.trans (pc.circleIntegral_affine_pi_le hx hy hK₁_nn hD₁_nn)))
  have hpartC : |circleIntegral x u (fun v ↦ g x v + g u v)| ≤
      2 * (1 + pc.rho) / (1 - pc.rho) * supNormIcc2 b := by
    have hint_abs := ((hg.abs.intervalIntegrable_right hx).add
      (hg.abs.intervalIntegrable_right hu))
    calc |circleIntegral x u (fun v ↦ g x v + g u v)|
        ≤ circleIntegral x u (fun v ↦ |g x v + g u v|) :=
          abs_circleIntegral_le_circleIntegral_abs hx hu _
      _ ≤ circleIntegral x u (fun v ↦ |g x v| + |g u v|) :=
          circleIntegral_mono hx hu (hgu.norm) hint_abs fun v _ ↦ abs_add_le _ _
      _ ≤ ∫ v in (0 : ℝ)..1, (|g x v| + |g u v|) :=
          circleIntegral_le_integral_zero_one hx hu hint_abs
            fun v _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
      _ = (∫ v in (0 : ℝ)..1, |g x v|) + (∫ v in (0 : ℝ)..1, |g u v|) :=
          intervalIntegral.integral_add
            (hg.abs.intervalIntegrable_right hx) (hg.abs.intervalIntegrable_right hu)
      _ ≤ 2 * (1 + pc.rho) / (1 - pc.rho) * supNormIcc2 b := by
          linarith [pc.integral_abs_picardLimit_le hb hx, pc.integral_abs_picardLimit_le hb hu,
            show 2 * (1 + pc.rho) / (1 - pc.rho) * supNormIcc2 b =
              (1 + pc.rho) / (1 - pc.rho) * supNormIcc2 b +
                (1 + pc.rho) / (1 - pc.rho) * supNormIcc2 b by ring]
  have hcoef_y : 0 ≤ pc.rho * pc.pi y := mul_nonneg pc.rho_pos.le (pc.hpi_nonneg y hy)
  have hcoef_pi : 0 ≤ pc.rho * |pc.pi y - pc.pi u| := mul_nonneg pc.rho_pos.le (abs_nonneg _)
  have habs_main : |g x y - g x u| ≤
      pc.rho * pc.pi y * ((K₁ + D₁) + 2 * supNormIcc2 b * I_yu) +
      pc.rho * |pc.pi y - pc.pi u| * (2 * (1 + pc.rho) / (1 - pc.rho) * supNormIcc2 b) +
      |b x y - b x u| := by
    rw [heq]
    have h1 := abs_add_le
      (pc.rho * pc.pi y * (circleIntegral x y (fun v ↦ g y v - g u v) -
          ∫ ω in y..u, (g x ω + g u ω)) +
        pc.rho * (pc.pi y - pc.pi u) * circleIntegral x u (fun v ↦ g x v + g u v))
      (b x y - b x u)
    have h2 := abs_add_le
      (pc.rho * pc.pi y * (circleIntegral x y (fun v ↦ g y v - g u v) -
          ∫ ω in y..u, (g x ω + g u ω)))
      (pc.rho * (pc.pi y - pc.pi u) * circleIntegral x u (fun v ↦ g x v + g u v))
    have h3 : |pc.rho * pc.pi y * (circleIntegral x y (fun v ↦ g y v - g u v) -
        ∫ ω in y..u, (g x ω + g u ω))| ≤
        pc.rho * pc.pi y * ((K₁ + D₁) + 2 * supNormIcc2 b * I_yu) := by
      rw [abs_mul, abs_of_nonneg hcoef_y]
      exact mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (add_le_add hpartB hpartA)) hcoef_y
    have h4 : |pc.rho * (pc.pi y - pc.pi u) * circleIntegral x u (fun v ↦ g x v + g u v)| ≤
        pc.rho * |pc.pi y - pc.pi u| * (2 * (1 + pc.rho) / (1 - pc.rho) * supNormIcc2 b) := by
      rw [abs_mul, abs_mul, abs_of_pos pc.rho_pos]
      exact mul_le_mul_of_nonneg_left hpartC hcoef_pi
    linarith
  refine habs_main.trans ?_
  have hne := pc.one_sub_rho_pos.ne'
  have hid1 : pc.rho * pc.pi y * (2 * pc.rho * supNormIcc2 b * I_yu / (1 - pc.rho) +
        2 * supNormIcc2 b * I_yu) =
      (2 * pc.rho * supNormIcc2 b * pc.pi y / (1 - pc.rho)) * I_yu := by
    field_simp [hne]; ring
  have hid2 : pc.rho * pc.pi y *
        (supDiffFirst b u y * (2 * pc.rho / (1 - pc.rho)) + supDiffFirst b u y) =
      pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi y * supDiffFirst b u y := by
    field_simp [hne]; ring
  have hle1 : (2 * pc.rho * supNormIcc2 b * pc.pi y / (1 - pc.rho)) * I_yu ≤
      (2 * pc.rho * (2 - pc.rho) * supNormIcc2 b * pc.pi y / (1 - pc.rho)) * I_yu := by
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ pc.one_sub_rho_pos.le) hI_nn
    have hnn : 0 ≤ 2 * pc.rho * supNormIcc2 b * pc.pi y :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two pc.rho_pos.le) (supNormIcc2_nonneg b))
        (pc.hpi_nonneg y hy)
    nlinarith [pc.rho_lt_one]
  dsimp only [K₁, D₁] at habs_main ⊢
  linarith [show pc.rho * pc.pi y *
        ((2 * pc.rho * supNormIcc2 b * I_yu / (1 - pc.rho) +
          supDiffFirst b u y * (2 * pc.rho / (1 - pc.rho)) + supDiffFirst b u y) +
          2 * supNormIcc2 b * I_yu) =
      pc.rho * pc.pi y * (2 * pc.rho * supNormIcc2 b * I_yu / (1 - pc.rho) +
        2 * supNormIcc2 b * I_yu) +
      pc.rho * pc.pi y *
        (supDiffFirst b u y * (2 * pc.rho / (1 - pc.rho)) + supDiffFirst b u y) by ring,
    show pc.rho * |pc.pi y - pc.pi u| * (2 * (1 + pc.rho) / (1 - pc.rho) * supNormIcc2 b) =
      2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * supNormIcc2 b * |pc.pi y - pc.pi u| by ring]

end GProperties

end PollingCircle

section DiscretizationError

/-- Maximal left-Riemann first-coordinate oscillation of `b` across the `N`-grid cells on
`[0, 1]`. -/
def gridOscFirst (N : ℕ) (b : ℝ → ℝ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ m < N, ∃ u ∈ Set.Icc ((m : ℝ) / (N : ℝ)) (((m : ℝ) + 1) / (N : ℝ)),
    ∃ v ∈ Set.Icc (0 : ℝ) 1, r = |b ((m : ℝ) / (N : ℝ)) v - b u v|}

/-- Definitional formula for `gridOscFirst`. -/
theorem gridOscFirst_def (N : ℕ) (b : ℝ → ℝ → ℝ) :
    gridOscFirst N b =
      sSup {r : ℝ | ∃ m < N, ∃ u ∈ Set.Icc ((m : ℝ) / (N : ℝ)) (((m : ℝ) + 1) / (N : ℝ)),
        ∃ v ∈ Set.Icc (0 : ℝ) 1, r = |b ((m : ℝ) / (N : ℝ)) v - b u v|} := (rfl)

/-- Maximal left-Riemann second-coordinate oscillation of `b` across the `N`-grid cells on
`[0, 1]`. -/
def gridOscSecond (N : ℕ) (b : ℝ → ℝ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ m < N, ∃ u ∈ Set.Icc ((m : ℝ) / (N : ℝ)) (((m : ℝ) + 1) / (N : ℝ)),
    ∃ v ∈ Set.Icc (0 : ℝ) 1, r = |b v ((m : ℝ) / (N : ℝ)) - b v u|}

/-- Definitional formula for `gridOscSecond`. -/
theorem gridOscSecond_def (N : ℕ) (b : ℝ → ℝ → ℝ) :
    gridOscSecond N b =
      sSup {r : ℝ | ∃ m < N, ∃ u ∈ Set.Icc ((m : ℝ) / (N : ℝ)) (((m : ℝ) + 1) / (N : ℝ)),
        ∃ v ∈ Set.Icc (0 : ℝ) 1, r = |b v ((m : ℝ) / (N : ℝ)) - b v u|} := (rfl)

/-- Nonnegativity of `gridOscFirst`. -/
theorem gridOscFirst_nonneg (N : ℕ) (b : ℝ → ℝ → ℝ) : 0 ≤ gridOscFirst N b :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, _, _, rfl⟩; exact abs_nonneg _)

/-- Nonnegativity of `gridOscSecond`. -/
theorem gridOscSecond_nonneg (N : ℕ) (b : ℝ → ℝ → ℝ) : 0 ≤ gridOscSecond N b :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, _, _, rfl⟩; exact abs_nonneg _)

private lemma gridPt_mem_Icc {N m : ℕ} (hm : m ≤ N) :
    ((m : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl := Nat.eq_zero_of_le_zero hm; simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    exact ⟨div_nonneg (Nat.cast_nonneg m) hNpos.le, (div_le_one hNpos).mpr (Nat.cast_le.mpr hm)⟩

private lemma gridCellRight_mem_Icc {N m : ℕ} (hm : m < N) :
    (((m : ℝ) + 1) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  have heq : ((m : ℝ) + 1) / (N : ℝ) = ((m + 1 : ℕ) : ℝ) / (N : ℝ) := by push_cast; rfl
  rw [heq]; exact gridPt_mem_Icc hm

private lemma bddAbove_gridOscFirst {b : ℝ → ℝ → ℝ} (hb : BddMeasIcc2 b) (N : ℕ) :
    BddAbove {r : ℝ | ∃ m < N, ∃ u ∈ Set.Icc ((m : ℝ) / (N : ℝ)) (((m : ℝ) + 1) / (N : ℝ)),
      ∃ v ∈ Set.Icc (0 : ℝ) 1, r = |b ((m : ℝ) / (N : ℝ)) v - b u v|} := by
  refine ⟨2 * supNormIcc2 b, ?_⟩
  rintro _ ⟨m, hm, u, hu, v, hv, rfl⟩
  have hm01 := gridPt_mem_Icc hm.le
  have hm1 := gridCellRight_mem_Icc hm
  have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hm01.1.trans hu.1, hu.2.trans hm1.2⟩
  linarith [abs_sub_le (b ((m : ℝ) / (N : ℝ)) v) 0 (b u v),
    show |b ((m : ℝ) / (N : ℝ)) v - 0| = |b ((m : ℝ) / (N : ℝ)) v| by simp,
    show |0 - b u v| = |b u v| by simp,
    abs_le_supNormIcc2 hb hm01 hv, abs_le_supNormIcc2 hb hu01 hv]

private lemma bddAbove_gridOscSecond {b : ℝ → ℝ → ℝ} (hb : BddMeasIcc2 b) (N : ℕ) :
    BddAbove {r : ℝ | ∃ m < N, ∃ u ∈ Set.Icc ((m : ℝ) / (N : ℝ)) (((m : ℝ) + 1) / (N : ℝ)),
      ∃ v ∈ Set.Icc (0 : ℝ) 1, r = |b v ((m : ℝ) / (N : ℝ)) - b v u|} := by
  refine ⟨2 * supNormIcc2 b, ?_⟩
  rintro _ ⟨m, hm, u, hu, v, hv, rfl⟩
  have hm01 := gridPt_mem_Icc hm.le
  have hm1 := gridCellRight_mem_Icc hm
  have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hm01.1.trans hu.1, hu.2.trans hm1.2⟩
  linarith [abs_sub_le (b v ((m : ℝ) / (N : ℝ))) 0 (b v u),
    show |b v ((m : ℝ) / (N : ℝ)) - 0| = |b v ((m : ℝ) / (N : ℝ))| by simp,
    show |0 - b v u| = |b v u| by simp,
    abs_le_supNormIcc2 hb hv hm01, abs_le_supNormIcc2 hb hv hu01]

private lemma supDiffFirst_le_gridOscFirst {b : ℝ → ℝ → ℝ} (hb : BddMeasIcc2 b)
    {N m : ℕ} (hm : m < N) {u : ℝ}
    (hu : u ∈ Set.Icc ((m : ℝ) / (N : ℝ)) (((m : ℝ) + 1) / (N : ℝ))) :
    supDiffFirst b u ((m : ℝ) / (N : ℝ)) ≤ gridOscFirst N b := by
  rw [supDiffFirst_comm]
  refine csSup_le ⟨|b ((m : ℝ) / (N : ℝ)) 0 - b u 0|, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact le_csSup (bddAbove_gridOscFirst hb N) ⟨m, hm, u, hu, v, hv, rfl⟩

private lemma abs_sub_le_gridOscSecond {b : ℝ → ℝ → ℝ} (hb : BddMeasIcc2 b)
    {N m : ℕ} (hm : m < N) {u v : ℝ}
    (hu : u ∈ Set.Icc ((m : ℝ) / (N : ℝ)) (((m : ℝ) + 1) / (N : ℝ)))
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |b v ((m : ℝ) / (N : ℝ)) - b v u| ≤ gridOscSecond N b :=
  le_csSup (bddAbove_gridOscSecond hb N) ⟨m, hm, u, hu, v, hv, rfl⟩

end DiscretizationError

namespace PollingCircle

section DiscretizationBounds

/-- Repaired left-Riemann discretization error constant between `picardLimit` and
`discPicardLimit` on the `N`-point circular grid. -/
def riemannErrorEps (pc : PollingCircle) (N : ℕ) (b : ℝ → ℝ → ℝ) : ℝ :=
  (4 * pc.rho ^ 2 * (2 - pc.rho) * supNormIcc2 b / (1 - pc.rho)) *
    ((1 / (N : ℝ)) * ∑ m ∈ Finset.range N, pc.pi ((m : ℝ) / (N : ℝ)) *
      ∫ ω in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)),
        (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi ω)) +
  (2 * pc.rho ^ 2 * (1 + pc.rho) / (1 - pc.rho)) * gridOscFirst N b * pc.piRiemannSum N +
  (4 * pc.rho ^ 2 * (1 + pc.rho) / (1 - pc.rho)) * supNormIcc2 b *
    (∑ m ∈ Finset.range N,
      ∫ u in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)),
        |pc.pi ((m : ℝ) / (N : ℝ)) - pc.pi u|) +
  2 * pc.rho * gridOscSecond N b

/-- Definitional formula for `PollingCircle.riemannErrorEps`. -/
theorem riemannErrorEps_def (pc : PollingCircle) (N : ℕ) (b : ℝ → ℝ → ℝ) :
    pc.riemannErrorEps N b =
      (4 * pc.rho ^ 2 * (2 - pc.rho) * supNormIcc2 b / (1 - pc.rho)) *
        ((1 / (N : ℝ)) * ∑ m ∈ Finset.range N, pc.pi ((m : ℝ) / (N : ℝ)) *
          ∫ ω in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)),
            (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi ω)) +
      (2 * pc.rho ^ 2 * (1 + pc.rho) / (1 - pc.rho)) * gridOscFirst N b * pc.piRiemannSum N +
      (4 * pc.rho ^ 2 * (1 + pc.rho) / (1 - pc.rho)) * supNormIcc2 b *
        (∑ m ∈ Finset.range N,
          ∫ u in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)),
            |pc.pi ((m : ℝ) / (N : ℝ)) - pc.pi u|) +
      2 * pc.rho * gridOscSecond N b := (rfl)

/-- Nonnegativity of `PollingCircle.riemannErrorEps`. -/
theorem riemannErrorEps_nonneg (pc : PollingCircle) (N : ℕ) (b : ℝ → ℝ → ℝ) :
    0 ≤ pc.riemannErrorEps N b := by
  rw [riemannErrorEps_def]
  have h2rho : 0 ≤ 2 - pc.rho := by linarith [pc.rho_lt_one]
  have ht1 : 0 ≤ (4 * pc.rho ^ 2 * (2 - pc.rho) * supNormIcc2 b / (1 - pc.rho)) *
      ((1 / (N : ℝ)) * ∑ m ∈ Finset.range N, pc.pi ((m : ℝ) / (N : ℝ)) *
        ∫ ω in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)),
          (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi ω)) := by
    refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (sq_nonneg pc.rho)) h2rho) (supNormIcc2_nonneg b)) pc.one_sub_rho_pos.le)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun m hm ↦ ?_))
    have hmN := Finset.mem_range.mp hm
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le m) hmN)
    have hle : (m : ℝ) / (N : ℝ) ≤ ((m : ℝ) + 1) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hNpos.le
    refine mul_nonneg (pc.hpi_nonneg _ (gridPt_mem_Icc hmN.le))
      (intervalIntegral.integral_nonneg hle fun ω hω ↦ ?_)
    have hω01 : ω ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(gridPt_mem_Icc hmN.le).1.trans hω.1, hω.2.trans (gridCellRight_mem_Icc hmN).2⟩
    exact add_nonneg zero_le_one (mul_nonneg
      (div_nonneg (by positivity [pc.rho_pos]) pc.one_sub_rho_pos.le) (pc.hpi_nonneg ω hω01))
  have ht2 : 0 ≤ (2 * pc.rho ^ 2 * (1 + pc.rho) / (1 - pc.rho)) * gridOscFirst N b *
      pc.piRiemannSum N :=
    mul_nonneg (mul_nonneg (div_nonneg (by positivity [pc.rho_pos]) pc.one_sub_rho_pos.le)
      (gridOscFirst_nonneg N b)) (pc.piRiemannSum_nonneg N)
  have ht3 : 0 ≤ (4 * pc.rho ^ 2 * (1 + pc.rho) / (1 - pc.rho)) * supNormIcc2 b *
      (∑ m ∈ Finset.range N,
        ∫ u in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)),
          |pc.pi ((m : ℝ) / (N : ℝ)) - pc.pi u|) := by
    refine mul_nonneg (mul_nonneg (div_nonneg (by positivity [pc.rho_pos]) pc.one_sub_rho_pos.le)
      (supNormIcc2_nonneg b)) (Finset.sum_nonneg fun m hm ↦ ?_)
    have hmN := Finset.mem_range.mp hm
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le m) hmN)
    exact intervalIntegral.integral_nonneg
      (div_le_div_of_nonneg_right (by linarith) hNpos.le) fun _ _ ↦ abs_nonneg _
  have ht4 : 0 ≤ 2 * pc.rho * gridOscSecond N b :=
    mul_nonneg (by positivity [pc.rho_pos]) (gridOscSecond_nonneg N b)
  linarith

private lemma integral_Ico_grid {N a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    ∫ u in ((a : ℝ) / (N : ℝ))..((b : ℝ) / (N : ℝ)), f u =
      ∑ m ∈ Finset.Ico a b, ∫ u in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)), f u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hdN : a + d < N := by omega
    rw [show a + (d + 1) = (a + d) + 1 by omega,
      Finset.sum_Ico_succ_top (Nat.le_add_right a d), ← ih hdN.le]
    have h1 := intervalIntegrable_of_mem_Icc (gridPt_mem_Icc (N := N) (m := a) (by omega))
      (gridPt_mem_Icc (N := N) hdN.le) hf
    have h2 := intervalIntegrable_of_mem_Icc (gridPt_mem_Icc (N := N) hdN.le)
      (gridCellRight_mem_Icc hdN) hf
    have hcast : (((a + d) + 1 : ℕ) : ℝ) / (N : ℝ) = (((a + d : ℕ) : ℝ) + 1) / (N : ℝ) := by
      push_cast; ring
    rw [hcast, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]

private lemma circleIntegral_eq_sum_gridArc {N i j : ℕ} (hi : i < N) (hj : j < N) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    circleIntegral ((i : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ)) f =
      ∑ m ∈ gridArc N i j, ∫ u in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)), f u := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le i) hi)
  by_cases hij : i ≤ j
  · have hle : (i : ℝ) / (N : ℝ) ≤ (j : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hNpos.le
    rw [circleIntegral_of_le hle, gridArc_of_le hij, integral_Ico_grid hij hj.le hf]
  · have hji : j < i := lt_of_not_ge hij
    have hlt : (j : ℝ) / (N : ℝ) < (i : ℝ) / (N : ℝ) :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hji) hNpos
    rw [circleIntegral_of_lt hlt, sum_gridArc_of_lt hji,
      ← integral_Ico_grid hi.le le_rfl hf, ← integral_Ico_grid (Nat.zero_le j) hj.le hf]
    simp [div_self hNpos.ne']

private lemma integral_gridCell_const {N : ℕ} (hN : 0 < N) (m : ℕ) (c : ℝ) :
    ∫ _ in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)), c = (1 / (N : ℝ)) * c := by
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hNne]; ring

private lemma abs_cell_picard_error_le (pc : PollingCircle) {b : ℝ → ℝ → ℝ} (hb : BddMeasIcc2 b)
    {N k m : ℕ} (hk : k < N) (hm : m < N) :
    |∫ u in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)),
        (pc.picardLimit b ((k : ℝ) / (N : ℝ)) u - pc.discPicardLimit N b k m)| ≤
      (2 * pc.rho * (2 - pc.rho) * supNormIcc2 b / (1 - pc.rho)) *
        ((1 / (N : ℝ)) * (pc.pi ((m : ℝ) / (N : ℝ)) *
          ∫ ω in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)),
            (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi ω))) +
      (pc.rho * (1 + pc.rho) / (1 - pc.rho)) * gridOscFirst N b *
        ((1 / (N : ℝ)) * pc.pi ((m : ℝ) / (N : ℝ))) +
      (2 * pc.rho * (1 + pc.rho) / (1 - pc.rho)) * supNormIcc2 b *
        (∫ u in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)),
          |pc.pi ((m : ℝ) / (N : ℝ)) - pc.pi u|) +
      (1 / (N : ℝ)) * gridOscSecond N b +
      (1 / (N : ℝ)) *
        |pc.picardLimit b ((k : ℝ) / (N : ℝ)) ((m : ℝ) / (N : ℝ)) -
          pc.discPicardLimit N b k m| := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le k) hk
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let xk := (k : ℝ) / (N : ℝ)
  let am := (m : ℝ) / (N : ℝ)
  let bm := ((m : ℝ) + 1) / (N : ℝ)
  have hxk := gridPt_mem_Icc hk.le
  have ham := gridPt_mem_Icc hm.le
  have hbm := gridCellRight_mem_Icc hm
  have habm : am ≤ bm := div_le_div_of_nonneg_right (by linarith) hNpos.le
  have hg := pc.bddMeasIcc2_picardLimit hb
  let W : ℝ → ℝ := fun ω ↦ 1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi ω
  have hintW : IntervalIntegrable W volume 0 1 :=
    intervalIntegrable_const.add (pc.pi_intervalIntegrable.const_mul _)
  let Im := ∫ ω in am..bm, W ω
  let e_km := |pc.picardLimit b xk am - pc.discPicardLimit N b k m|
  let C_const := (2 * pc.rho * (2 - pc.rho) * supNormIcc2 b * pc.pi am / (1 - pc.rho)) * Im +
    pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi am * gridOscFirst N b +
    gridOscSecond N b + e_km
  let c₃ := 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * supNormIcc2 b
  have hint_pi_diff : IntervalIntegrable (fun u ↦ |pc.pi am - pc.pi u|) volume am bm :=
    intervalIntegrable_of_mem_Icc ham hbm
      ((intervalIntegrable_const.sub pc.pi_intervalIntegrable).norm)
  have hintL : IntervalIntegrable
      (fun u ↦ |pc.picardLimit b xk u - pc.discPicardLimit N b k m|) volume am bm :=
    intervalIntegrable_of_mem_Icc ham hbm
      (((hg.intervalIntegrable_right hxk).sub intervalIntegrable_const).norm)
  have hintR : IntervalIntegrable (fun u ↦ C_const + c₃ * |pc.pi am - pc.pi u|) volume am bm :=
    intervalIntegrable_const.add (hint_pi_diff.const_mul c₃)
  have hae : (fun u ↦ |pc.picardLimit b xk u - pc.discPicardLimit N b k m|)
      ≤ᵐ[volume.restrict (Set.Icc am bm)] (fun u ↦ C_const + c₃ * |pc.pi am - pc.pi u|) := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    refine (Ioo_ae_eq_Icc (a := am) (b := bm)).mp (Filter.Eventually.of_forall fun u hu hmem ↦ ?_)
    have hu_oo : u ∈ Set.Ioo am bm := hu.mpr hmem
    have hu_cc : u ∈ Set.Icc am bm := ⟨hu_oo.1.le, hu_oo.2.le⟩
    have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨ham.1.trans hu_cc.1, hu_cc.2.trans hbm.2⟩
    have hxk_out : xk ∉ Set.Ioc am u := by
      rintro ⟨h1, h2⟩
      have hmk_real : (m : ℝ) < (k : ℝ) := (div_lt_div_iff_of_pos_right hNpos).mp h1
      have hmk : m + 1 ≤ k := Nat.cast_lt.mp hmk_real
      have hbm_le : bm ≤ xk := div_le_div_of_nonneg_right (by exact_mod_cast hmk) hNpos.le
      linarith [hu_oo.2]
    have hsec := pc.abs_picardLimit_sub_second_le hb hxk ham hu01 hu_cc.1 hxk_out
    have hI_le : ∫ ω in am..u, W ω ≤ Im := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_mem_Icc ham hu01 hintW)
        (intervalIntegrable_of_mem_Icc hu01 hbm hintW)
      have hrem : 0 ≤ ∫ ω in u..bm, W ω := intervalIntegral.integral_nonneg hu_cc.2 fun ω hω ↦ by
        have hω01 : ω ∈ Set.Icc (0 : ℝ) 1 := ⟨hu01.1.trans hω.1, hω.2.trans hbm.2⟩
        exact add_nonneg zero_le_one (mul_nonneg
          (div_nonneg (by positivity [pc.rho_pos]) pc.one_sub_rho_pos.le) (pc.hpi_nonneg ω hω01))
      dsimp only [Im]; linarith
    have hcoef1_nn : 0 ≤ 2 * pc.rho * (2 - pc.rho) * supNormIcc2 b * pc.pi am / (1 - pc.rho) :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two pc.rho_pos.le)
        (by linarith [pc.rho_lt_one])) (supNormIcc2_nonneg b)) (pc.hpi_nonneg am ham))
        pc.one_sub_rho_pos.le
    have hcoef2_nn : 0 ≤ pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi am :=
      mul_nonneg (div_nonneg (by positivity [pc.rho_pos]) pc.one_sub_rho_pos.le)
        (pc.hpi_nonneg am ham)
    have ht1 := mul_le_mul_of_nonneg_left hI_le hcoef1_nn
    have ht2 := mul_le_mul_of_nonneg_left (supDiffFirst_le_gridOscFirst hb hm hu_cc) hcoef2_nn
    have ht4 := abs_sub_le_gridOscSecond hb hm hu_cc hxk
    have htri : |pc.picardLimit b xk u - pc.discPicardLimit N b k m| ≤
        |pc.picardLimit b xk am - pc.picardLimit b xk u| + e_km := by
      dsimp only [e_km]
      linarith [abs_sub_le (pc.picardLimit b xk u) (pc.picardLimit b xk am)
        (pc.discPicardLimit N b k m),
        abs_sub_comm (pc.picardLimit b xk u) (pc.picardLimit b xk am)]
    dsimp only [C_const, c₃, W] at hsec ht1 ⊢
    linarith
  have hnorm : |∫ u in am..bm, (pc.picardLimit b xk u - pc.discPicardLimit N b k m)| ≤
      ∫ u in am..bm, |pc.picardLimit b xk u - pc.discPicardLimit N b k m| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := fun u ↦ pc.picardLimit b xk u - pc.discPicardLimit N b k m) (μ := volume) habm
  calc |∫ u in am..bm, (pc.picardLimit b xk u - pc.discPicardLimit N b k m)|
      ≤ ∫ u in am..bm, (C_const + c₃ * |pc.pi am - pc.pi u|) :=
        hnorm.trans (intervalIntegral.integral_mono_ae_restrict habm hintL hintR hae)
    _ = (1 / (N : ℝ)) * C_const + c₃ * ∫ u in am..bm, |pc.pi am - pc.pi u| := by
        rw [intervalIntegral.integral_add intervalIntegrable_const (hint_pi_diff.const_mul c₃),
          integral_gridCell_const hN m C_const, intervalIntegral.integral_const_mul]
    _ = _ := by dsimp only [C_const, c₃, Im, W, e_km, xk, am, bm]; ring

/-- Discretization error bound between the analytical fixed point `picardLimit` and the discrete
left-Riemann fixed point `discPicardLimit` on the `N × N` circular grid. -/
theorem abs_picardLimit_sub_discPicardLimit_le (pc : PollingCircle) {b : ℝ → ℝ → ℝ}
    (hb : BddMeasIcc2 b) {N : ℕ} (hreg : pc.piRiemannSum N < 1 / pc.rho)
    {i j : ℕ} (hi : i < N) (hj : j < N) :
    |pc.picardLimit b ((i : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ)) -
        pc.discPicardLimit N b i j| ≤
      2 * pc.rho * pc.pi ((j : ℝ) / (N : ℝ)) * pc.riemannErrorEps N b * pc.piRiemannSum N /
        (1 - pc.rho * pc.piRiemannSum N) +
      pc.pi ((j : ℝ) / (N : ℝ)) * pc.riemannErrorEps N b := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le i) hi
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let g := pc.picardLimit b
  have hg := pc.bddMeasIcc2_picardLimit hb
  have hsol_c := (pc.isPicardSolution_iff b g).mp (pc.isPicardSolution_picardLimit hb)
  have hsol_d := (pc.isDiscPicardSolution_iff N b (pc.discPicardLimit N b)).mp
    (pc.isDiscPicardSolution_discPicardLimit hreg b)
  let e : ℕ → ℕ → ℝ := fun u v ↦
    |g ((u : ℝ) / (N : ℝ)) ((v : ℝ) / (N : ℝ)) - pc.discPicardLimit N b u v|
  let ε := pc.riemannErrorEps N b
  have hε_nn : 0 ≤ ε := pc.riemannErrorEps_nonneg N b
  have hone : ∀ u < N, ∀ v < N,
      e u v ≤ pc.pi ((v : ℝ) / (N : ℝ)) * ε + pc.discPicardKernel N e u v := by
    intro u hu v hv
    let xu := (u : ℝ) / (N : ℝ)
    let xv := (v : ℝ) / (N : ℝ)
    have hxu := gridPt_mem_Icc hu.le
    have hxv := gridPt_mem_Icc hv.le
    have hint_uv := (hg.intervalIntegrable_right hxu).add (hg.intervalIntegrable_right hxv)
    have hdisc : (pc.rho / (N : ℝ)) * pc.pi xv *
          ∑ m ∈ gridArc N u v, (pc.discPicardLimit N b u m + pc.discPicardLimit N b v m) =
        pc.rho * pc.pi xv * ∑ m ∈ gridArc N u v,
          (1 / (N : ℝ)) * (pc.discPicardLimit N b u m + pc.discPicardLimit N b v m) := by
      rw [← Finset.mul_sum]; ring
    have heq_diff : g xu xv - pc.discPicardLimit N b u v =
        pc.rho * pc.pi xv * ∑ m ∈ gridArc N u v,
          ((∫ w in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)),
              (g xu w - pc.discPicardLimit N b u m)) +
            (∫ w in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)),
              (g xv w - pc.discPicardLimit N b v m))) := by
      rw [hsol_c xu hxu xv hxv, hsol_d u hu v hv, picardStep_def, discPicardStep_def,
        add_sub_add_right_eq_sub, picardKernel_def, discPicardKernel_def,
        circleIntegral_eq_sum_gridArc hu hv hint_uv, hdisc, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmN := Finset.mem_range.mp (gridArc_subset_range hv.le hm)
      have hgu_m := intervalIntegrable_of_mem_Icc (gridPt_mem_Icc hmN.le)
        (gridCellRight_mem_Icc hmN) (hg.intervalIntegrable_right hxu)
      have hgv_m := intervalIntegrable_of_mem_Icc (gridPt_mem_Icc hmN.le)
        (gridCellRight_mem_Icc hmN) (hg.intervalIntegrable_right hxv)
      rw [← integral_gridCell_const hN m
          (pc.discPicardLimit N b u m + pc.discPicardLimit N b v m),
        intervalIntegral.integral_add hgu_m hgv_m,
        intervalIntegral.integral_sub hgu_m intervalIntegrable_const,
        intervalIntegral.integral_sub hgv_m intervalIntegrable_const,
        integral_gridCell_const hN m (pc.discPicardLimit N b u m),
        integral_gridCell_const hN m (pc.discPicardLimit N b v m),
        integral_gridCell_const hN m
          (pc.discPicardLimit N b u m + pc.discPicardLimit N b v m)]
      ring
    let cellE : ℕ → ℝ := fun m ↦
      (2 * pc.rho * (2 - pc.rho) * supNormIcc2 b / (1 - pc.rho)) *
        ((1 / (N : ℝ)) * (pc.pi ((m : ℝ) / (N : ℝ)) *
          ∫ ω in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)),
            (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi ω))) +
      (pc.rho * (1 + pc.rho) / (1 - pc.rho)) * gridOscFirst N b *
        ((1 / (N : ℝ)) * pc.pi ((m : ℝ) / (N : ℝ))) +
      (2 * pc.rho * (1 + pc.rho) / (1 - pc.rho)) * supNormIcc2 b *
        (∫ w in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)),
          |pc.pi ((m : ℝ) / (N : ℝ)) - pc.pi w|) +
      (1 / (N : ℝ)) * gridOscSecond N b
    have hcell_nn : ∀ m ∈ Finset.range N, 0 ≤ cellE m := fun m hm ↦ by
      have hmN := Finset.mem_range.mp hm
      have hle : (m : ℝ) / (N : ℝ) ≤ ((m : ℝ) + 1) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hNpos.le
      have h1 : 0 ≤ ∫ ω in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)),
          (1 + 2 * pc.rho * (1 + pc.rho) / (1 - pc.rho) * pc.pi ω) :=
        intervalIntegral.integral_nonneg hle fun ω hω ↦
          add_nonneg zero_le_one (mul_nonneg
            (div_nonneg (by positivity [pc.rho_pos]) pc.one_sub_rho_pos.le)
            (pc.hpi_nonneg ω ⟨(gridPt_mem_Icc hmN.le).1.trans hω.1,
              hω.2.trans (gridCellRight_mem_Icc hmN).2⟩))
      have h3 : 0 ≤ ∫ w in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)),
          |pc.pi ((m : ℝ) / (N : ℝ)) - pc.pi w| :=
        intervalIntegral.integral_nonneg hle fun _ _ ↦ abs_nonneg _
      have h2rho : 0 ≤ 2 - pc.rho := by linarith [pc.rho_lt_one]
      dsimp only [cellE]
      exact add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two pc.rho_pos.le)
          h2rho) (supNormIcc2_nonneg b)) pc.one_sub_rho_pos.le)
          (mul_nonneg (by positivity) (mul_nonneg (pc.hpi_nonneg _ (gridPt_mem_Icc hmN.le)) h1)))
        (mul_nonneg (mul_nonneg (div_nonneg (by positivity [pc.rho_pos]) pc.one_sub_rho_pos.le)
          (gridOscFirst_nonneg N b))
          (mul_nonneg (by positivity) (pc.hpi_nonneg _ (gridPt_mem_Icc hmN.le)))))
        (mul_nonneg (mul_nonneg (div_nonneg (by positivity [pc.rho_pos]) pc.one_sub_rho_pos.le)
          (supNormIcc2_nonneg b)) h3))
        (mul_nonneg (by positivity) (gridOscSecond_nonneg N b))
    have hsum_arc : |∑ m ∈ gridArc N u v,
          ((∫ w in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)),
              (g xu w - pc.discPicardLimit N b u m)) +
            (∫ w in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)),
              (g xv w - pc.discPicardLimit N b v m)))| ≤
        2 * (∑ m ∈ Finset.range N, cellE m) +
          (1 / (N : ℝ)) * ∑ m ∈ gridArc N u v, (e u m + e v m) := by
      have hstep : |∑ m ∈ gridArc N u v,
            ((∫ w in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)),
                (g xu w - pc.discPicardLimit N b u m)) +
              (∫ w in ((m : ℝ) / (N : ℝ))..(((m : ℝ) + 1) / (N : ℝ)),
                (g xv w - pc.discPicardLimit N b v m)))| ≤
          ∑ m ∈ gridArc N u v, (2 * cellE m + (1 / (N : ℝ)) * (e u m + e v m)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
        have hmN := Finset.mem_range.mp (gridArc_subset_range hv.le hm)
        have h_um := pc.abs_cell_picard_error_le hb hu hmN
        have h_vm := pc.abs_cell_picard_error_le hb hv hmN
        exact (abs_add_le _ _).trans ((add_le_add h_um h_vm).trans_eq (by
          dsimp only [cellE, e, g, xu, xv]; ring))
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (gridArc_subset_range (i := u) hv.le)
        fun m hm _ ↦ hcell_nn m hm
      exact hstep.trans (by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith)
    have hcell_eq : 2 * pc.rho * (∑ m ∈ Finset.range N, cellE m) = ε := by
      dsimp only [cellE, ε]
      rw [riemannErrorEps_def, piRiemannSum_def]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      field_simp [hNpos.ne']; ring
    have hcoef : 0 ≤ pc.rho * pc.pi xv := mul_nonneg pc.rho_pos.le (pc.hpi_nonneg xv hxv)
    dsimp only [e]
    rw [heq_diff, abs_mul, abs_of_nonneg hcoef, discPicardKernel_def]
    calc pc.rho * pc.pi xv * |∑ m ∈ gridArc N u v, _|
        ≤ pc.rho * pc.pi xv * (2 * (∑ m ∈ Finset.range N, cellE m) +
            (1 / (N : ℝ)) * ∑ m ∈ gridArc N u v, (e u m + e v m)) :=
          mul_le_mul_of_nonneg_left hsum_arc hcoef
      _ = pc.pi xv * (2 * pc.rho * ∑ m ∈ Finset.range N, cellE m) +
            (pc.rho / (N : ℝ)) * pc.pi xv * ∑ m ∈ gridArc N u v, (e u m + e v m) := by ring
      _ = pc.pi xv * ε +
            (pc.rho / (N : ℝ)) * pc.pi xv * ∑ m ∈ gridArc N u v, (e u m + e v m) := by
          rw [hcell_eq]
  let a : ℕ → ℝ := fun m ↦ pc.pi ((m : ℝ) / (N : ℝ))
  let r := pc.rho * pc.piRiemannSum N
  have hr_nn : 0 ≤ r := mul_nonneg pc.rho_pos.le (pc.piRiemannSum_nonneg N)
  have hr_lt : r < 1 := (lt_div_iff₀' pc.rho_pos).mp hreg
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
  let K := pc.discPicardKernel N
  let p₀ : ℕ → ℕ → ℝ := fun _ v ↦ a v * ε
  have hK_mono : ∀ {f₁ f₂ : ℕ → ℕ → ℝ},
      (∀ u < N, ∀ v < N, f₁ u v ≤ f₂ u v) →
      ∀ n, ∀ u < N, ∀ v < N, (K^[n] f₁) u v ≤ (K^[n] f₂) u v := by
    intro f₁ f₂ hle n
    induction n with
    | zero => exact hle
    | succ n ih =>
      intro u hu v hv
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      dsimp only [K]; rw [discPicardKernel_def, discPicardKernel_def]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦ ?_)
        (mul_nonneg (div_nonneg pc.rho_pos.le hNpos.le) (pc.hpi_nonneg _ (gridPt_mem_Icc hv.le)))
      have hmN := Finset.mem_range.mp (gridArc_subset_range hv.le hm)
      exact add_le_add (ih u hu m hmN) (ih v hv m hmN)
  have hK_add : ∀ (f₁ f₂ : ℕ → ℕ → ℝ) (n : ℕ),
      K^[n] (fun u v ↦ f₁ u v + f₂ u v) = fun u v ↦ (K^[n] f₁) u v + (K^[n] f₂) u v := by
    intro f₁ f₂ n
    induction n with
    | zero => rfl
    | succ n ih =>
      ext u v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih]
      dsimp only [K]; simp only [discPicardKernel_def, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hiter_e : ∀ n, ∀ u < N, ∀ v < N,
      e u v ≤ (∑ l ∈ Finset.range (n + 1), (K^[l] p₀) u v) + (K^[n + 1] e) u v := by
    intro n; induction n with
    | zero => intro u hu v hv; simpa [p₀, a, K] using hone u hu v hv
    | succ n ih =>
      intro u hu v hv
      have hstep := hK_mono hone (n + 1) u hu v hv
      have hsucc : (K^[n + 1] (K e)) u v = (K^[n + 2] e) u v := by
        rw [← Function.iterate_succ_apply K (n + 1) e]
      rw [hK_add] at hstep
      dsimp only at hstep
      rw [hsucc] at hstep
      rw [Finset.sum_range_succ]
      linarith [ih u hu v hv]
  have hp₀_arc : ∀ k, ∀ u < N, ∀ v < N,
      (K^[k + 1] p₀) u v ≤
        2 * ε * a v * r ^ k * ((pc.rho / (N : ℝ)) * ∑ m ∈ gridArc N u v, a m) := by
    intro k; induction k with
    | zero =>
      intro u _ v _
      rw [Nat.zero_add, Function.iterate_one, pow_zero, mul_one]
      dsimp only [K, p₀]; rw [discPicardKernel_def]
      refine le_of_eq ?_
      have : ∑ m ∈ gridArc N u v, (a m * ε + a m * ε) =
          (2 * ε) * ∑ m ∈ gridArc N u v, a m := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [this]; ring
    | succ k ih =>
      intro u hu v hv
      rw [Function.iterate_succ_apply']
      dsimp only [K]; rw [discPicardKernel_def]
      let Ck := 2 * ε * r ^ k * (pc.rho / (N : ℝ))
      have hCk_nn : 0 ≤ Ck := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hε_nn)
        (pow_nonneg hr_nn k)) (div_nonneg pc.rho_pos.le hNpos.le)
      have hsum : ∑ m ∈ gridArc N u v, ((K^[k + 1] p₀) u m + (K^[k + 1] p₀) v m) ≤
          Ck * ((∑ m ∈ gridArc N u v, a m * ∑ l ∈ gridArc N u m, a l) +
            (∑ m ∈ gridArc N u v, a m * ∑ l ∈ gridArc N v m, a l)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hmN := Finset.mem_range.mp (gridArc_subset_range hv.le hm)
        have h1 := ih u hu m hmN
        have h2 := ih v hv m hmN
        linarith [show 2 * ε * a m * r ^ k * ((pc.rho / (N : ℝ)) * ∑ l ∈ gridArc N u m, a l) =
            Ck * (a m * ∑ l ∈ gridArc N u m, a l) by dsimp only [Ck]; ring,
          show 2 * ε * a m * r ^ k * ((pc.rho / (N : ℝ)) * ∑ l ∈ gridArc N v m, a l) =
            Ck * (a m * ∑ l ∈ gridArc N v m, a l) by dsimp only [Ck]; ring]
      have hdbl := mul_le_mul_of_nonneg_left (sum_gridArc_double_le hu hv a) hCk_nn
      have hcoef : 0 ≤ (pc.rho / (N : ℝ)) * a v :=
        mul_nonneg (div_nonneg pc.rho_pos.le hNpos.le) (pc.hpi_nonneg _ (gridPt_mem_Icc hv.le))
      calc (pc.rho / (N : ℝ)) * a v * ∑ m ∈ gridArc N u v, _
          ≤ (pc.rho / (N : ℝ)) * a v *
              (Ck * ((∑ m ∈ Finset.range N, a m) * (∑ l ∈ gridArc N u v, a l))) :=
            mul_le_mul_of_nonneg_left (hsum.trans hdbl) hcoef
        _ = 2 * ε * a v * r ^ (k + 1) * ((pc.rho / (N : ℝ)) * ∑ l ∈ gridArc N u v, a l) := by
            dsimp only [Ck, r, a]; rw [piRiemannSum_def, pow_succ]; ring
  have hp₀_le : ∀ k, (K^[k + 1] p₀) i j ≤ 2 * a j * ε * r ^ (k + 1) := fun k ↦ by
    have harc_le : (pc.rho / (N : ℝ)) * ∑ m ∈ gridArc N i j, a m ≤ r := by
      have := mul_le_mul_of_nonneg_left (pc.sum_gridArc_pi_le_piRiemannSum hj.le (i := i))
        pc.rho_pos.le
      exact (le_of_eq (by dsimp only [a]; ring)).trans this
    have hnn : 0 ≤ 2 * ε * a j * r ^ k := mul_nonneg
      (mul_nonneg (mul_nonneg zero_le_two hε_nn) (pc.hpi_nonneg _ (gridPt_mem_Icc hj.le)))
      (pow_nonneg hr_nn k)
    calc (K^[k + 1] p₀) i j
        ≤ (2 * ε * a j * r ^ k) * r :=
          (hp₀_arc k i hi j hj).trans (mul_le_mul_of_nonneg_left harc_le hnn)
      _ = 2 * a j * ε * r ^ (k + 1) := by rw [pow_succ]; ring
  let B_lim := 2 * a j * ε * r / (1 - r) + a j * ε
  have hfin : ∀ n : ℕ, e i j ≤ B_lim + 4 * pc.rho * a j * gridSupNorm N e * r ^ n := fun n ↦ by
    have h1 := hiter_e n i hi j hj
    rw [Finset.sum_range_succ'] at h1
    have hsum_r : ∑ k ∈ Finset.range n, r ^ (k + 1) ≤ r / (1 - r) := by
      have hfactor : ∑ k ∈ Finset.range n, r ^ (k + 1) = r * ∑ k ∈ Finset.range n, r ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
      rw [hfactor, le_div_iff₀ h1r]
      have hgeom : (∑ k ∈ Finset.range n, r ^ k) * (1 - r) ≤ 1 := by
        rw [geom_sum_mul_neg]; linarith [pow_nonneg hr_nn n]
      nlinarith [mul_le_mul_of_nonneg_left hgeom hr_nn]
    have hsum_p₀ : ∑ k ∈ Finset.range n, (K^[k + 1] p₀) i j ≤ 2 * a j * ε * r / (1 - r) := by
      calc ∑ k ∈ Finset.range n, (K^[k + 1] p₀) i j
          ≤ ∑ k ∈ Finset.range n, (2 * a j * ε) * r ^ (k + 1) :=
            Finset.sum_le_sum fun k _ ↦ (hp₀_le k).trans_eq (by ring)
        _ = (2 * a j * ε) * ∑ k ∈ Finset.range n, r ^ (k + 1) := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * a j * ε) * (r / (1 - r)) :=
            mul_le_mul_of_nonneg_left hsum_r
              (mul_nonneg (mul_nonneg zero_le_two (pc.hpi_nonneg _ (gridPt_mem_Icc hj.le))) hε_nn)
        _ = 2 * a j * ε * r / (1 - r) := by ring
    have hrem_abs := pc.abs_discPicardKernel_iter_le (by omega : 1 ≤ n + 1) e hi hj
    rw [Nat.add_sub_cancel] at hrem_abs
    have hrem : (K^[n + 1] e) i j ≤ 4 * pc.rho * a j * gridSupNorm N e * r ^ n :=
      ((le_abs_self _).trans hrem_abs).trans_eq (by dsimp only [a, r]; ring)
    have hp0_0 : (K^[0] p₀) i j = a j * ε := rfl
    dsimp only [B_lim]; linarith
  have htend : Tendsto (fun n : ℕ ↦ B_lim + 4 * pc.rho * a j * gridSupNorm N e * r ^ n)
      atTop (𝓝 (B_lim + 0)) :=
    tendsto_const_nhds.add (by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).const_mul
          (4 * pc.rho * a j * gridSupNorm N e))
  exact (ge_of_tendsto' htend hfin).trans_eq (by dsimp only [B_lim, a, r, ε]; ring)

/-- Combined stopping and left-Riemann discretization error bound between `picardLimit` and an
iterate `discPicardIter N b g₀ n` satisfying `gridSupNorm N (g_n - g_{n-1}) ≤ δ` on the `N × N`
circular grid. -/
theorem abs_picardLimit_sub_discPicardIter_le (pc : PollingCircle) {b : ℝ → ℝ → ℝ}
    (hb : BddMeasIcc2 b) {N n : ℕ} (hreg : pc.piRiemannSum N < 1 / pc.rho)
    {δ : ℝ} (hδ : 0 ≤ δ) (hn : 1 ≤ n) {g₀ : ℕ → ℕ → ℝ}
    (hstop : gridSupNorm N
      (fun u v ↦ pc.discPicardIter N b g₀ n u v - pc.discPicardIter N b g₀ (n - 1) u v) ≤ δ)
    {i j : ℕ} (hi : i < N) (hj : j < N) :
    |pc.picardLimit b ((i : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ)) -
        pc.discPicardIter N b g₀ n i j| ≤
      4 * pc.rho * pc.pi ((j : ℝ) / (N : ℝ)) * δ / (1 - pc.rho * pc.piRiemannSum N) +
      2 * pc.rho * pc.pi ((j : ℝ) / (N : ℝ)) * pc.riemannErrorEps N b * pc.piRiemannSum N /
        (1 - pc.rho * pc.piRiemannSum N) +
      pc.pi ((j : ℝ) / (N : ℝ)) * pc.riemannErrorEps N b := by
  have h1 := pc.abs_picardLimit_sub_discPicardLimit_le hb hreg hi hj
  have h2 := pc.abs_discPicardLimit_sub_discPicardIter_le hreg hδ hn hstop hi hj
  linarith [abs_sub_le (pc.picardLimit b ((i : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ)))
    (pc.discPicardLimit N b i j) (pc.discPicardIter N b g₀ n i j)]

end DiscretizationBounds

end PollingCircle

end Papers.arxiv_2503_04448
