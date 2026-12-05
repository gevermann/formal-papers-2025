module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed,
   "Improved and Refined Bohr-Type Inequalities for Slice Regular Functions over Octonions",
   arXiv:2507.01981v1, https://arxiv.org/abs/2507.01981v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01981.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generalized and Refined Unit-Ball Bohr Inequalities for Octonionic Slice Regular Functions

Formalization of the unit-ball generalized and refined Bohr-type inequalities and their sharpness
for left slice regular functions $f : \mathbb{B} \to \overline{\mathbb{B}}$ over the real division
octonions $\mathbb{O} = \mathrm{CayleyDickson}(\mathbb{H})$.

## Main declarations

- `Papers.arxiv_2507_01981.bohrAuxM`, `Papers.arxiv_2507_01981.bohrAuxC`,
  `Papers.arxiv_2507_01981.theorem_1_1_bohr_rpow`,
  `Papers.arxiv_2507_01981.bohrFunctionalA_sliceBallMobius`,
  `Papers.arxiv_2507_01981.theorem_1_1_sharp`,
  `Papers.arxiv_2507_01981.theorem_1_1_sharp_exists`,
  `Papers.arxiv_2507_01981.remark_1_1_recovers_theoremB`:
  the generalized Bohr inequality $\mathcal{A}_f(x) \le 1$ on $\|x\| \le R_m = m / (2 + m)$ for
  $m \in (0, 2]$, proved via monotonicity of $\mathcal{M}(t) = (1 - t^m)/(2 - t^2 - t^m)$, with
  sharpness via the slice Möbius family and recovery of the classical radius $1 / 3$ at $m = 1$.
- `Papers.arxiv_2507_01981.bohrEqB`, `Papers.arxiv_2507_01981.existsUnique_bohrRootB`,
  `Papers.arxiv_2507_01981.bohrRadiusB`, `Papers.arxiv_2507_01981.bohrRadiusB_one_one_two`,
  `Papers.arxiv_2507_01981.theorem_1_2_bohr_remainder`,
  `Papers.arxiv_2507_01981.theorem_1_2_special_case`:
  the refined Bohr inequality with remainder term $\mathcal{B}_f(x) \le 1$ on
  $\|x\| \le R_{m, \lambda, q}$, including the explicit root $R_{1, 1, 2} = 2 - \sqrt{3}$.
- `Papers.arxiv_2507_01981.bohrPsiC`,
  `Papers.arxiv_2507_01981.theorem_1_3_bohr_refined`,
  `Papers.arxiv_2507_01981.theorem_1_3_sharp`,
  `Papers.arxiv_2507_01981.theorem_1_3_sharp_exists`:
  the refined quadratic-tail Bohr inequality $\mathcal{C}_f(x) \le 1$ on $\|x\| \le R_m$ for
  $m \in (0, 1]$, proved by three successive derivatives of the majorant polynomial $\Psi$, with
  sharpness of $R_m$.

## Source correspondence

Corresponds to `P1-Octonion-Slice_-Aha-Aha-24-06-2025.tex`
(`arXiv:2507.01981v1`), Sections 1 and 3: Theorems 1.1, 1.2, 1.3, and Remark 1.1.

## Formalization Notes

None in this module; all proofs hold under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2507_01981

open Filter Metric Set Topology
open TauCeti (DivisionOctonionReal)
open TauCeti.DivisionOctonionReal

/-! ### 1. Generalized Bohr inequality with exponent $m \in (0, 2]$ -/

section GeneralizedBohr

/-- Auxiliary function $\mathcal{M}_m(t) := \frac{1 - t^m}{2 - t^2 - t^m}$ used to minimize the
radius bound over $t = \|a_0\| \in [0, 1)$. -/
noncomputable def bohrAuxM (m t : ℝ) : ℝ :=
  (1 - t ^ m) / (2 - t ^ 2 - t ^ m)

/-- Definitional unfolding of `bohrAuxM`. -/
theorem bohrAuxM_def (m t : ℝ) : bohrAuxM m t = (1 - t ^ m) / (2 - t ^ 2 - t ^ m) :=
  rfl

/-- Auxiliary numerator factor $C_m(t) := -m - (2 - m) t^2 + 2 t^{2 - m}$ in $\mathcal{M}_m'(t)$.
-/
noncomputable def bohrAuxC (m t : ℝ) : ℝ :=
  -m - (2 - m) * t ^ 2 + 2 * t ^ (2 - m)

/-- Definitional unfolding of `bohrAuxC`. -/
theorem bohrAuxC_def (m t : ℝ) : bohrAuxC m t = -m - (2 - m) * t ^ 2 + 2 * t ^ (2 - m) :=
  rfl

/-- Left-hand difference-quotient limit $\lim_{t \to 1^-} \frac{1 - t^m}{1 - t} = m$. -/
theorem tendsto_one_sub_rpow_div_one_sub (m : ℝ) :
    Tendsto (fun t : ℝ ↦ (1 - t ^ m) / (1 - t)) (𝓝[<] (1 : ℝ)) (𝓝 m) := by
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ m) m 1 := by
    simpa using (Real.hasDerivAt_rpow_const (p := m) (x := (1 : ℝ)) (Or.inl one_ne_zero))
  have hlt : Tendsto (slope (fun t : ℝ ↦ t ^ m) 1) (𝓝[<] (1 : ℝ)) (𝓝 m) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono 1 fun _ ht ↦ ne_of_lt ht)
  refine hlt.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  have hne : t - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt ht)
  rw [slope_def_field, Real.one_rpow]
  field_simp [hne, (show 1 - t ≠ 0 by linarith [Set.mem_Iio.mp ht])]
  ring

/-- Derivative of $C_m(t)$ on $(0, \infty)$: $C_m'(t) = 2 (2 - m) t^{1 - m} (1 - t^m)$. -/
theorem hasDerivAt_bohrAuxC {m t : ℝ} (ht : 0 < t) :
    HasDerivAt (bohrAuxC m) (2 * (2 - m) * t ^ (1 - m) * (1 - t ^ m)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -m - (2 - m) * s ^ 2) (0 - (2 - m) * (2 * t ^ 1)) t :=
    (hasDerivAt_const t (-m)).fun_sub ((hasDerivAt_pow 2 t).const_mul (2 - m))
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ (2 - m)) (2 * ((2 - m) * t ^ (2 - m - 1))) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul 2
  have hadd : HasDerivAt (bohrAuxC m)
      (0 - (2 - m) * (2 * t ^ 1) + 2 * ((2 - m) * t ^ (2 - m - 1))) t := h1.fun_add h2
  convert hadd using 1
  have hpow : t ^ (1 - m) * t ^ m = t := by rw [← Real.rpow_add ht]; norm_num
  rw [show 2 - m - 1 = 1 - m by ring, _root_.pow_one]
  linear_combination -2 * (2 - m) * hpow

/-- Nonpositivity $C_m(t) \le 0$ for $m \in (0, 2]$ and $t \in [0, 1]$. -/
theorem bohrAuxC_nonpos {m t : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bohrAuxC m t ≤ 0 := by
  have hcont : ContinuousOn (bohrAuxC m) (Set.Icc 0 1) :=
    ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).add
      (continuous_const.mul (Real.continuous_rpow_const (by linarith [hm.2])))).continuousOn
  have hmono : MonotoneOn (bohrAuxC m) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hs' : s ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hs
      exact (hasDerivAt_bohrAuxC hs'.1).differentiableAt.differentiableWithinAt
    · have hs' : s ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hs
      rw [(hasDerivAt_bohrAuxC hs'.1).deriv]
      have hpow_le : s ^ m ≤ 1 := Real.rpow_le_one hs'.1.le hs'.2.le hm.1.le
      have hpos : 0 ≤ s ^ (1 - m) := Real.rpow_nonneg hs'.1.le _
      have h2m : 0 ≤ 2 - m := by linarith [hm.2]
      have h1s : 0 ≤ 1 - s ^ m := by linarith
      positivity
  have h1 : bohrAuxC m 1 = 0 := by
    rw [bohrAuxC_def]
    simp only [one_pow, Real.one_rpow, mul_one]
    ring
  calc bohrAuxC m t ≤ bohrAuxC m 1 := hmono ht ⟨by norm_num, le_rfl⟩ ht.2
    _ = 0 := h1

/-- Positivity of the denominator $2 - t^2 - t^m$ of $\mathcal{M}_m(t)$ on $[0, 1)$. -/
private lemma bohrAuxM_denom_pos {m t : ℝ} (hm : 0 < m) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    0 < 2 - t ^ 2 - t ^ m := by
  have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have htm : t ^ m < 1 := Real.rpow_lt_one ht.1 ht.2 hm
  linarith

/-- Derivative of $\mathcal{M}_m(t)$ on $(0, 1)$:
$\mathcal{M}_m'(t) = \frac{t^{m - 1} C_m(t)}{(2 - t^2 - t^m)^2}$. -/
theorem hasDerivAt_bohrAuxM {m t : ℝ} (hm : 0 < m) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (bohrAuxM m) (t ^ (m - 1) * bohrAuxC m t / (2 - t ^ 2 - t ^ m) ^ 2) t := by
  have hden : 2 - t ^ 2 - t ^ m ≠ 0 := (bohrAuxM_denom_pos hm ⟨ht.1.le, ht.2⟩).ne'
  have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ m) (m * t ^ (m - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
  have hnum := (hasDerivAt_const t (1 : ℝ)).fun_sub hrpow
  have hdenom := ((hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).fun_sub hrpow
  have hdiv : HasDerivAt (bohrAuxM m)
      (((0 - m * t ^ (m - 1)) * (2 - t ^ 2 - t ^ m) -
        (1 - t ^ m) * (0 - ↑(2 : ℕ) * t ^ (2 - 1) - m * t ^ (m - 1))) /
        (2 - t ^ 2 - t ^ m) ^ 2) t := hnum.fun_div hdenom hden
  convert hdiv using 1
  congr 1
  rw [bohrAuxC_def]
  have hp1 : t ^ (m - 1) * t ^ (2 - m) = t := by rw [← Real.rpow_add ht.1]; norm_num
  have hp2 : t ^ (m - 1) * t ^ 2 = t ^ m * t := by
    rw [← Real.rpow_two t, ← Real.rpow_add ht.1, ← Real.rpow_add_one ht.1.ne']; congr 1; ring
  norm_num
  linear_combination 2 * hp1 - 2 * hp2

/-- Antitonicity of $\mathcal{M}_m$ on $[0, 1)$ for $m \in (0, 2]$. -/
theorem antitoneOn_bohrAuxM {m : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) 2) :
    AntitoneOn (bohrAuxM m) (Set.Ico (0 : ℝ) 1) := by
  have hpow : Continuous fun s : ℝ ↦ s ^ m := Real.continuous_rpow_const hm.1.le
  have hcont : ContinuousOn (bohrAuxM m) (Set.Ico 0 1) :=
    ContinuousOn.div (continuous_const.sub hpow).continuousOn
      ((continuous_const.sub (continuous_pow 2)).sub hpow).continuousOn
      fun _ hs ↦ (bohrAuxM_denom_pos hm.1 hs).ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) hcont
    (fun s hs ↦ (hasDerivAt_bohrAuxM hm.1
      (by simpa [interior_Ico] using hs : s ∈ Set.Ioo 0 1)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ ?_)
  have hs' : s ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ico] using hs
  rw [(hasDerivAt_bohrAuxM hm.1 hs').deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hs'.1.le _)
      (bohrAuxC_nonpos hm ⟨hs'.1.le, hs'.2.le⟩)) (sq_nonneg _)

/-- Left-hand limit $\lim_{t \to 1^-} \mathcal{M}_m(t) = R_m = \frac{m}{2 + m}$ for $m > 0$. -/
theorem tendsto_bohrAuxM {m : ℝ} (hm : 0 < m) :
    Tendsto (bohrAuxM m) (𝓝[<] (1 : ℝ)) (𝓝 (bohrRadiusM m)) := by
  have hq := tendsto_one_sub_rpow_div_one_sub m
  have h1 : Tendsto (fun t : ℝ ↦ 1 + t) (𝓝[<] (1 : ℝ)) (𝓝 (2 : ℝ)) := by
    have hc : Continuous fun t : ℝ ↦ (1 : ℝ) + t := by fun_prop
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
      (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  rw [bohrRadiusM_def]
  refine (hq.div (h1.add hq) (by linarith)).congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  have h1t : 1 - t ≠ 0 := by linarith [Set.mem_Iio.mp ht]
  dsimp only [Pi.div_apply, Pi.add_apply]
  rw [bohrAuxM_def]
  field_simp [h1t]
  ring

/-- Lower bound $R_m \le \mathcal{M}_m(t)$ for $m \in (0, 2]$ and $t \in [0, 1)$. -/
theorem bohrRadiusM_le_bohrAuxM {m t : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) 2)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    bohrRadiusM m ≤ bohrAuxM m t := by
  have hmem : Set.Ioo t 1 ∈ 𝓝[<] (1 : ℝ) :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds ht.2)) self_mem_nhdsWithin
  refine le_of_tendsto (tendsto_bohrAuxM hm.1) (Filter.mem_of_superset hmem fun s hs ↦ ?_)
  exact antitoneOn_bohrAuxM hm ht ⟨le_trans ht.1 hs.1.le, hs.2⟩ hs.1.le

/-- Generalized Bohr inequality on the octonionic unit ball: for $m \in (0, 2]$ and any left
slice regular self-map $f$ of $\mathbb{B}$ ($\|f(x)\| \le 1$ on $\mathbb{B}$),
$\mathcal{A}_f(x) \le 1$ whenever $\|x\| \le R_m = \frac{m}{2 + m}$. -/
theorem theorem_1_1_bohr_rpow {m : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) 2)
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f unitBall)
    (hbound : ∀ x ∈ unitBall, ‖f x‖ ≤ 1)
    {x : DivisionOctonionReal} (hx : ‖x‖ ≤ bohrRadiusM m) :
    bohrFunctionalA m f x ≤ 1 := by
  have hx1 : ‖x‖ < 1 := hx.trans_lt (bohrRadiusM_lt_one hm.1)
  have hx_ball : x ∈ unitBall := mem_unitBall_iff.mpr hx1
  set t : ℝ := ‖sliceMaclaurinCoeff f 0‖
  have ht0 : 0 ≤ t := norm_nonneg _
  have ht1 : t ≤ 1 := by simpa [t] using hbound 0 (mem_unitBall_iff.mpr (by simp))
  have htail := tsum_norm_pow_mul_tail_le_of_coeff_le hf
    (fun _ hk ↦ norm_sliceMaclaurinCoeff_le hf hbound hk) hx_ball
  rw [bohrFunctionalA_def]
  rcases eq_or_lt_of_le ht1 with hteq | htlt
  · have h1 : t ^ m = 1 := by rw [hteq, Real.one_rpow]
    have h2 : 1 - t ^ 2 = 0 := by rw [hteq]; ring
    rw [h2, zero_mul] at htail
    linarith
  · have hM : ‖x‖ ≤ bohrAuxM m t := hx.trans (bohrRadiusM_le_bohrAuxM hm ⟨ht0, htlt⟩)
    rw [bohrAuxM_def] at hM
    have hmul : ‖x‖ * (2 - t ^ 2 - t ^ m) ≤ 1 - t ^ m :=
      (le_div_iff₀ (bohrAuxM_denom_pos hm.1 ⟨ht0, htlt⟩)).mp hM
    have hdiv : (1 - t ^ 2) * (‖x‖ / (1 - ‖x‖)) ≤ 1 - t ^ m := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith
    linarith

/-- Exact formula for $\mathcal{A}_{f_{a, u}}(x)$ on the octonionic slice Möbius extremal family:
for $a \in (0, 1)$, $\|u\| = 1$, and $x \in \mathbb{B}$,
$\mathcal{A}_{f_{a, u}}(x) = a^m + \frac{(1 - a^2)\|x\|}{1 - a \|x\|}$. -/
theorem bohrFunctionalA_sliceBallMobius {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {u : DivisionOctonionReal} (hu : ‖u‖ = 1)
    {x : DivisionOctonionReal} (hx : x ∈ unitBall) (m : ℝ) :
    bohrFunctionalA m (sliceBallMobius a u) x =
      a ^ m + (1 - a ^ 2) * ‖x‖ / (1 - a * ‖x‖) := by
  have ha_oo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have hx1 : ‖x‖ < 1 := mem_unitBall_iff.mp hx
  have har0 : 0 ≤ a * ‖x‖ := mul_nonneg ha.1.le (norm_nonneg x)
  have har1 : a * ‖x‖ < 1 := by nlinarith [ha.1, ha.2, norm_nonneg x]
  rw [bohrFunctionalA_def]
  have ha0 : ‖sliceMaclaurinCoeff (sliceBallMobius a u) 0‖ = a := by
    rw [sliceMaclaurinCoeff_sliceBallMobius ha_oo u 0]
    simp only [↓reduceIte, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos ha.1]
  have hterm : (fun k : ℕ ↦ ‖pow x (k + 1) * sliceMaclaurinCoeff (sliceBallMobius a u) (k + 1)‖) =
      fun k : ℕ ↦ ((1 - a ^ 2) * ‖x‖) * (a * ‖x‖) ^ k := by
    ext k
    rw [sliceMaclaurinCoeff_sliceBallMobius ha_oo u (k + 1)]
    have hnn1 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
    have hnn2 : 0 ≤ a ^ k := pow_nonneg ha.1.le k
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, norm_mul, norm_pow, norm_neg,
      norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg hnn1, abs_of_nonneg hnn2, mul_pow]
    rw [_root_.pow_succ']
    ring
  rw [ha0, hterm, tsum_mul_left, tsum_geometric_of_lt_one har0 har1, div_eq_mul_inv]

/-- Sharpness of $R_m = \frac{m}{2 + m}$ for $\mathcal{A}_f$ witnessed explicitly by the slice
Möbius family `sliceBallMobius a u`. -/
theorem theorem_1_1_sharp {m : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) 2)
    {r : ℝ} (hr : r ∈ Set.Ioo (bohrRadiusM m) 1)
    {x u : DivisionOctonionReal} (hx : ‖x‖ = r) (hu : ‖u‖ = 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, 1 < bohrFunctionalA m (sliceBallMobius a u) x := by
  have hx_ball : x ∈ unitBall := mem_unitBall_iff.mpr (by rw [hx]; exact hr.2)
  set G : ℝ → ℝ := fun a ↦ (1 + a) * r / (1 - a * r) - (1 - a ^ m) / (1 - a)
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hG_lim : Tendsto G (𝓝[<] (1 : ℝ)) (𝓝 (2 * r / (1 - r) - m)) := by
    have hnum : Tendsto (fun a : ℝ ↦ (1 + a) * r) (𝓝[<] (1 : ℝ)) (𝓝 (2 * r)) := by
      have hc : Continuous fun a : ℝ ↦ (1 + a) * r := by fun_prop
      simpa [show (1 + 1 : ℝ) * r = 2 * r by ring] using
        (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun a : ℝ ↦ 1 - a * r) (𝓝[<] (1 : ℝ)) (𝓝 (1 - r)) := by
      have hc : Continuous fun a : ℝ ↦ 1 - a * r := by fun_prop
      simpa [one_mul] using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact (hnum.div hden h1r.ne').sub (tendsto_one_sub_rpow_div_one_sub m)
  have hpos : 0 < 2 * r / (1 - r) - m := by
    rw [sub_pos, lt_div_iff₀ h1r]
    have hrm := hr.1
    rw [bohrRadiusM_def, div_lt_iff₀ (by linarith [hm.1])] at hrm
    linarith
  have hev_Ioo : ∀ᶠ a in 𝓝[<] (1 : ℝ), a ∈ Set.Ioo (0 : ℝ) 1 :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin
  obtain ⟨a, ha_oo, hGa⟩ := (hev_Ioo.and (hG_lim.eventually (Ioi_mem_nhds hpos))).exists
  refine ⟨a, ha_oo, ?_⟩
  rw [bohrFunctionalA_sliceBallMobius ha_oo hu hx_ball m, hx]
  have h1a : 1 - a ≠ 0 := (sub_pos.mpr ha_oo.2).ne'
  have h1ar : 1 - a * r ≠ 0 := by
    have hr0 : 0 < r := (bohrRadiusM_pos hm.1).trans hr.1
    nlinarith [ha_oo.1, ha_oo.2, hr.2]
  have hid : a ^ m + (1 - a ^ 2) * r / (1 - a * r) = 1 + (1 - a) * G a := by
    dsimp [G]; field_simp [h1a, h1ar]; ring
  rw [hid]
  nlinarith [ha_oo.2]

/-- Existential form of sharpness for $\mathcal{A}_f$: for any $r \in (R_m, 1)$ and $\|x\| = r$,
there exists a bounded left slice regular function $f$ on $\mathbb{B}$ with
$\mathcal{A}_f(x) > 1$. -/
theorem theorem_1_1_sharp_exists {m : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) 2)
    {r : ℝ} (hr : r ∈ Set.Ioo (bohrRadiusM m) 1)
    {x : DivisionOctonionReal} (hx : ‖x‖ = r) :
    ∃ f : DivisionOctonionReal → DivisionOctonionReal,
      IsLeftSliceRegularOn f unitBall ∧ (∀ y ∈ unitBall, ‖f y‖ ≤ 1) ∧
        1 < bohrFunctionalA m f x := by
  obtain ⟨a, ha, hgt⟩ := theorem_1_1_sharp hm hr hx norm_one
  have ha_oo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  exact ⟨sliceBallMobius a 1, isLeftSliceRegularOn_sliceBallMobius ha_oo 1,
    fun y hy ↦ (norm_sliceBallMobius_lt_one ha_oo norm_one hy).le, hgt⟩

/-- Specialization at $m = 1$: the generalized Bohr inequality recovers the classical octonionic
Bohr inequality $\sum_{k=0}^\infty \|x^k a_k\| \le 1$ on $\|x\| \le 1 / 3$. -/
theorem remark_1_1_recovers_theoremB
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f unitBall)
    (hbound : ∀ x ∈ unitBall, ‖f x‖ ≤ 1)
    {x : DivisionOctonionReal} (hx : ‖x‖ ≤ 1 / 3) :
    (∑' k : ℕ, ‖pow x k * sliceMaclaurinCoeff f k‖) ≤ 1 := by
  have hx_ball : x ∈ unitBall := mem_unitBall_iff.mpr (by linarith)
  rw [← bohrFunctionalA_one_eq_tsum hf hx_ball]
  exact theorem_1_1_bohr_rpow ⟨by norm_num, by norm_num⟩ hf hbound
    (by simpa [bohrRadiusM_one] using hx)

end GeneralizedBohr

/-! ### 2. Refined Bohr inequality with remainder term $\lambda \|f(x) - a_0\|^q$ -/

section RemainderBohr

/-- Characteristic equation $-\frac{m}{2} + \frac{r}{1 - r} + \lambda \left(\frac{r}{1 - r}
\right)^q = 0$ determining the refined remainder Bohr radius $R_{m, \lambda, q}$. -/
noncomputable def bohrEqB (m lam q r : ℝ) : ℝ :=
  -(m / 2) + r / (1 - r) + lam * (r / (1 - r)) ^ q

/-- Definitional unfolding of `bohrEqB`. -/
theorem bohrEqB_def (m lam q r : ℝ) :
    bohrEqB m lam q r = -(m / 2) + r / (1 - r) + lam * (r / (1 - r)) ^ q :=
  rfl

/-- Strict monotonicity of `bohrEqB m lam q` on $[0, 1)$ for $\lambda \ge 0$ and $q \ge 1$. -/
theorem strictMonoOn_bohrEqB {m lam q : ℝ} (hlam : 0 ≤ lam) (hq : 1 ≤ q) :
    StrictMonoOn (bohrEqB m lam q) (Set.Ico (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have h1r₁ : 0 < 1 - r₁ := sub_pos.mpr hr₁.2
  have h1r₂ : 0 < 1 - r₂ := sub_pos.mpr hr₂.2
  have hdiv_lt : r₁ / (1 - r₁) < r₂ / (1 - r₂) := by
    rw [div_lt_div_iff₀ h1r₁ h1r₂]; nlinarith
  have hmul_le : lam * (r₁ / (1 - r₁)) ^ q ≤ lam * (r₂ / (1 - r₂)) ^ q :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg hr₁.1 h1r₁.le) hdiv_lt.le (by linarith)) hlam
  rw [bohrEqB_def, bohrEqB_def]
  linarith

/-- Existence and uniqueness of the root $R_{m, \lambda, q} \in (0, 1)$ of
$-\frac{m}{2} + \frac{r}{1 - r} + \lambda \left(\frac{r}{1 - r}\right)^q = 0$. -/
theorem existsUnique_bohrRootB {m lam q : ℝ}
    (hm : m ∈ Set.Ioc (0 : ℝ) 2) (hlam : 0 ≤ lam) (hq : 1 ≤ q) :
    ∃! r ∈ Set.Ioo (0 : ℝ) 1, bohrEqB m lam q r = 0 := by
  set r₁ : ℝ := m / (m + 1)
  have hm1_pos : 0 < m + 1 := by linarith [hm.1]
  have hr₁_pos : 0 < r₁ := div_pos hm.1 hm1_pos
  have hr₁_lt : r₁ < 1 := (div_lt_one hm1_pos).mpr (by linarith)
  have h0_neg : bohrEqB m lam q 0 < 0 := by
    rw [bohrEqB_def, zero_div, Real.zero_rpow (by linarith : q ≠ 0)]; linarith [hm.1]
  have h1_pos : 0 < bohrEqB m lam q r₁ := by
    have hdiv : r₁ / (1 - r₁) = m := by dsimp [r₁]; field_simp [hm1_pos.ne']; ring
    rw [bohrEqB_def, hdiv]
    have hnn : 0 ≤ lam * m ^ q := mul_nonneg hlam (Real.rpow_nonneg hm.1.le q)
    linarith [hm.1]
  have hcont : ContinuousOn (bohrEqB m lam q) (Set.Icc 0 r₁) := by
    have hrat : ContinuousOn (fun r : ℝ ↦ r / (1 - r)) (Set.Icc 0 r₁) :=
      continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun _ hr ↦ by
        linarith [hr.2, hr₁_lt]
    exact (continuousOn_const.add hrat).add
      (continuousOn_const.mul ((Real.continuous_rpow_const (by linarith)).comp_continuousOn hrat))
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hr₁_pos.le hcont ⟨h0_neg.le, h1_pos.le⟩
  have hr_pos : 0 < r := lt_of_le_of_ne hr_mem.1 fun h ↦ by rw [← h] at hr_eq; linarith
  have hr_lt : r < 1 := lt_of_le_of_lt hr_mem.2 hr₁_lt
  refine ⟨r, ⟨⟨hr_pos, hr_lt⟩, hr_eq⟩, ?_⟩
  rintro r' ⟨hr'_oo, hr'_eq⟩
  exact (strictMonoOn_bohrEqB hlam hq).injOn
    ⟨hr'_oo.1.le, hr'_oo.2⟩ ⟨hr_pos.le, hr_lt⟩ (hr'_eq.trans hr_eq.symm)

/-- The refined remainder Bohr radius $R_{m, \lambda, q}$, defined as the unique root in $(0, 1)$
of `bohrEqB m lam q r = 0`. -/
noncomputable def bohrRadiusB (m lam q : ℝ) : ℝ :=
  Classical.epsilon fun r : ℝ ↦ r ∈ Set.Ioo (0 : ℝ) 1 ∧ bohrEqB m lam q r = 0

/-- Membership $R_{m, \lambda, q} \in (0, 1)$ for $m \in (0, 2]$, $\lambda \ge 0$, and $q \ge 1$. -/
theorem bohrRadiusB_mem_Ioo {m lam q : ℝ}
    (hm : m ∈ Set.Ioc (0 : ℝ) 2) (hlam : 0 ≤ lam) (hq : 1 ≤ q) :
    bohrRadiusB m lam q ∈ Set.Ioo (0 : ℝ) 1 :=
  (Classical.epsilon_spec (existsUnique_bohrRootB hm hlam hq).exists).1

/-- Root identity `bohrEqB m lam q (bohrRadiusB m lam q) = 0`. -/
theorem bohrEqB_bohrRadiusB {m lam q : ℝ}
    (hm : m ∈ Set.Ioc (0 : ℝ) 2) (hlam : 0 ≤ lam) (hq : 1 ≤ q) :
    bohrEqB m lam q (bohrRadiusB m lam q) = 0 :=
  (Classical.epsilon_spec (existsUnique_bohrRootB hm hlam hq).exists).2

/-- Uniqueness characterization of `bohrRadiusB`: any root in $(0, 1)$ of `bohrEqB m lam q` equals
`bohrRadiusB m lam q`. -/
theorem bohrRadiusB_eq_of_eq_zero {m lam q r : ℝ}
    (hm : m ∈ Set.Ioc (0 : ℝ) 2) (hlam : 0 ≤ lam) (hq : 1 ≤ q)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hzero : bohrEqB m lam q r = 0) :
    bohrRadiusB m lam q = r := by
  obtain ⟨_, _, huniq⟩ := existsUnique_bohrRootB hm hlam hq
  exact (huniq _ ⟨bohrRadiusB_mem_Ioo hm hlam hq, bohrEqB_bohrRadiusB hm hlam hq⟩).trans
    (huniq r ⟨hr, hzero⟩).symm

/-- Nonpositivity of `bohrEqB m lam q r` for $0 \le r \le R_{m, \lambda, q}$. -/
theorem bohrEqB_nonpos_of_le_bohrRadiusB {m lam q r : ℝ}
    (hm : m ∈ Set.Ioc (0 : ℝ) 2) (hlam : 0 ≤ lam) (hq : 1 ≤ q)
    (hr0 : 0 ≤ r) (hr : r ≤ bohrRadiusB m lam q) :
    bohrEqB m lam q r ≤ 0 := by
  have hmem := bohrRadiusB_mem_Ioo hm hlam hq
  calc bohrEqB m lam q r
      ≤ bohrEqB m lam q (bohrRadiusB m lam q) :=
        (strictMonoOn_bohrEqB hlam hq).monotoneOn
          ⟨hr0, hr.trans_lt hmem.2⟩ ⟨hmem.1.le, hmem.2⟩ hr
    _ = 0 := bohrEqB_bohrRadiusB hm hlam hq

/-- Explicit evaluation $R_{1, 1, 2} = 2 - \sqrt{3}$. -/
theorem bohrRadiusB_one_one_two : bohrRadiusB 1 1 2 = 2 - Real.sqrt 3 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hgt1 : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine bohrRadiusB_eq_of_eq_zero ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by linarith, by linarith⟩ ?_
  rw [bohrEqB_def, Real.rpow_two]
  have hden : 1 - (2 - Real.sqrt 3) ≠ 0 := by linarith
  field_simp [hden]
  nlinarith [hsq3]

/-- Refined Bohr inequality with remainder term on the octonionic unit ball: for $m \in (0, 2]$,
$\lambda \ge 0$, $q \ge 1$, and any bounded left slice regular function $f$ on $\mathbb{B}$,
$\mathcal{B}_f(x) = \mathcal{A}_f(x) + \lambda \|f(x) - a_0\|^q \le 1$ whenever
$\|x\| \le R_{m, \lambda, q}$. -/
theorem theorem_1_2_bohr_remainder {m lam q : ℝ}
    (hm : m ∈ Set.Ioc (0 : ℝ) 2) (hlam : 0 ≤ lam) (hq : 1 ≤ q)
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f unitBall)
    (hbound : ∀ x ∈ unitBall, ‖f x‖ ≤ 1)
    {x : DivisionOctonionReal} (hx : ‖x‖ ≤ bohrRadiusB m lam q) :
    bohrFunctionalB m lam q f x ≤ 1 := by
  have hx1 : ‖x‖ < 1 := hx.trans_lt (bohrRadiusB_mem_Ioo hm hlam hq).2
  have hx_ball : x ∈ unitBall := mem_unitBall_iff.mpr hx1
  set r : ℝ := ‖x‖
  set t : ℝ := ‖sliceMaclaurinCoeff f 0‖
  have hr0 : 0 ≤ r := norm_nonneg x
  have ht0 : 0 ≤ t := norm_nonneg _
  have ht1 : t ≤ 1 := by simpa [t] using hbound 0 (mem_unitBall_iff.mpr (by simp))
  have h1t2_nn : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hdiv_nn : 0 ≤ r / (1 - r) := div_nonneg hr0 (by linarith)
  have htail := tsum_norm_pow_mul_tail_le_of_coeff_le hf
    (fun _ hk ↦ norm_sliceMaclaurinCoeff_le hf hbound hk) hx_ball
  have hrem_q : ‖f x - sliceMaclaurinCoeff f 0‖ ^ q ≤ (1 - t ^ 2) ^ q * (r / (1 - r)) ^ q := by
    rw [← Real.mul_rpow h1t2_nn hdiv_nn]
    exact Real.rpow_le_rpow (norm_nonneg _)
      ((norm_sub_zero_le_tsum_tail hf hx_ball).trans htail) (by linarith)
  have hu_q : (1 - t ^ 2) ^ q ≤ 1 - t ^ 2 := by
    rcases eq_or_lt_of_le h1t2_nn with hu0 | hu_pos
    · rw [← hu0, Real.zero_rpow (by linarith : q ≠ 0)]
    · exact (Real.rpow_le_rpow_of_exponent_ge hu_pos (by nlinarith) hq).trans_eq (Real.rpow_one _)
  have htm : t ^ m ≤ 1 - (m / 2) * (1 - t ^ 2) :=
    rpow_le_one_sub_half_mul_sq_of_mem_Ioc hm ⟨ht0, ht1⟩
  have hlam_q : lam * ‖f x - sliceMaclaurinCoeff f 0‖ ^ q ≤
      lam * ((1 - t ^ 2) * (r / (1 - r)) ^ q) :=
    mul_le_mul_of_nonneg_left
      (hrem_q.trans (mul_le_mul_of_nonneg_right hu_q (Real.rpow_nonneg hdiv_nn q))) hlam
  have hprod : (1 - t ^ 2) * bohrEqB m lam q r ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h1t2_nn (bohrEqB_nonpos_of_le_bohrRadiusB hm hlam hq hr0 hx)
  rw [bohrFunctionalB_def, bohrFunctionalA_def]
  rw [bohrEqB_def] at hprod
  linarith

/-- Special case $(m, \lambda, q) = (1, 1, 2)$: for any bounded left slice regular function $f$ on
$\mathbb{B}$ and $\|x\| \le 2 - \sqrt{3}$,
$\sum_{k=0}^\infty \|x^k a_k\| + \|f(x) - f(0)\|^2 \le 1$. -/
theorem theorem_1_2_special_case
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f unitBall)
    (hbound : ∀ x ∈ unitBall, ‖f x‖ ≤ 1)
    {x : DivisionOctonionReal} (hx : ‖x‖ ≤ 2 - Real.sqrt 3) :
    (∑' k : ℕ, ‖pow x k * sliceMaclaurinCoeff f k‖) + ‖f x - f 0‖ ^ 2 ≤ 1 := by
  have hxB : ‖x‖ ≤ bohrRadiusB 1 1 2 := by rwa [bohrRadiusB_one_one_two]
  have hx_ball : x ∈ unitBall :=
    mem_unitBall_iff.mpr (hxB.trans_lt
      (bohrRadiusB_mem_Ioo ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)).2)
  have h := theorem_1_2_bohr_remainder ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    hf hbound hxB
  rwa [bohrFunctionalB_eq_sub_zero, bohrFunctionalA_one_eq_tsum hf hx_ball, one_mul,
    Real.rpow_two] at h

end RemainderBohr

/-! ### 3. Refined quadratic-tail Bohr inequality for $m \in (0, 1]$ -/

section RefinedQuadraticBohr

/-- Majorant polynomial $\Psi(t)$ controlling the quadratic-tail Bohr functional $\mathcal{C}_f(x)$
as a function of $t = \|a_0\| \in [0, 1]$. -/
noncomputable def bohrPsiC (m r t : ℝ) : ℝ :=
  1 + m * (t - 1) + (r / (1 - r)) * (1 - t ^ 2) +
    (r ^ 2 / (1 - r ^ 2)) * (1 - t) * (1 - t ^ 2) +
    (r ^ 3 / ((1 - r) * (1 - r ^ 2))) * (1 - t ^ 2) ^ 2

/-- Definitional unfolding of `bohrPsiC`. -/
theorem bohrPsiC_def (m r t : ℝ) :
    bohrPsiC m r t =
      1 + m * (t - 1) + (r / (1 - r)) * (1 - t ^ 2) +
        (r ^ 2 / (1 - r ^ 2)) * (1 - t) * (1 - t ^ 2) +
        (r ^ 3 / ((1 - r) * (1 - r ^ 2))) * (1 - t ^ 2) ^ 2 :=
  rfl

/-- First derivative polynomial $\Psi'(t)$ of `bohrPsiC m r`. -/
noncomputable def bohrPsiC' (m r t : ℝ) : ℝ :=
  m - 2 * (r / (1 - r)) * t + (r ^ 2 / (1 - r ^ 2)) * (3 * t ^ 2 - 2 * t - 1) +
    4 * (r ^ 3 / ((1 - r) * (1 - r ^ 2))) * (t ^ 3 - t)

/-- Definitional unfolding of `bohrPsiC'`. -/
theorem bohrPsiC'_def (m r t : ℝ) :
    bohrPsiC' m r t =
      m - 2 * (r / (1 - r)) * t + (r ^ 2 / (1 - r ^ 2)) * (3 * t ^ 2 - 2 * t - 1) +
        4 * (r ^ 3 / ((1 - r) * (1 - r ^ 2))) * (t ^ 3 - t) :=
  rfl

/-- Second derivative polynomial $\Psi''(t)$ of `bohrPsiC m r`. -/
noncomputable def bohrPsiC'' (r t : ℝ) : ℝ :=
  -2 * (r / (1 - r)) + 2 * (r ^ 2 / (1 - r ^ 2)) * (3 * t - 1) +
    4 * (r ^ 3 / ((1 - r) * (1 - r ^ 2))) * (3 * t ^ 2 - 1)

/-- Definitional unfolding of `bohrPsiC''`. -/
theorem bohrPsiC''_def (r t : ℝ) :
    bohrPsiC'' r t =
      -2 * (r / (1 - r)) + 2 * (r ^ 2 / (1 - r ^ 2)) * (3 * t - 1) +
        4 * (r ^ 3 / ((1 - r) * (1 - r ^ 2))) * (3 * t ^ 2 - 1) :=
  rfl

/-- First derivative relation `HasDerivAt (bohrPsiC m r) (bohrPsiC' m r t) t`. -/
theorem hasDerivAt_bohrPsiC (m r t : ℝ) :
    HasDerivAt (bohrPsiC m r) (bohrPsiC' m r t) t := by
  have hb := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)
  have h1 := (hasDerivAt_const t (1 : ℝ)).fun_add
    (((hasDerivAt_id t).fun_sub (hasDerivAt_const t (1 : ℝ))).const_mul m)
  have h2 := hb.const_mul (r / (1 - r))
  have h3 := (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).const_mul
    (r ^ 2 / (1 - r ^ 2))).fun_mul hb
  have h4 := (hb.pow 2).const_mul (r ^ 3 / ((1 - r) * (1 - r ^ 2)))
  have hall : HasDerivAt (bohrPsiC m r) _ t := ((h1.fun_add h2).fun_add h3).fun_add h4
  convert hall using 1
  rw [bohrPsiC'_def]
  norm_num
  ring

/-- Second derivative relation `HasDerivAt (bohrPsiC' m r) (bohrPsiC'' r t) t`. -/
theorem hasDerivAt_bohrPsiC' (m r t : ℝ) :
    HasDerivAt (bohrPsiC' m r) (bohrPsiC'' r t) t := by
  have h1 := (hasDerivAt_const t m).fun_sub ((hasDerivAt_id t).const_mul (2 * (r / (1 - r))))
  have h2 := ((((hasDerivAt_pow 2 t).const_mul 3).fun_sub
    ((hasDerivAt_id t).const_mul 2)).fun_sub (hasDerivAt_const t (1 : ℝ))).const_mul
    (r ^ 2 / (1 - r ^ 2))
  have h3 := ((hasDerivAt_pow 3 t).fun_sub (hasDerivAt_id t)).const_mul
    (4 * (r ^ 3 / ((1 - r) * (1 - r ^ 2))))
  have hall : HasDerivAt (bohrPsiC' m r) _ t := (h1.fun_add h2).fun_add h3
  convert hall using 1
  rw [bohrPsiC''_def]
  norm_num
  ring

/-- Third derivative relation
$\Psi'''(t) = 6 \frac{r^2}{1 - r^2} + 24 t \frac{r^3}{(1 - r)(1 - r^2)}$. -/
theorem hasDerivAt_bohrPsiC'' (r t : ℝ) :
    HasDerivAt (bohrPsiC'' r)
      (6 * (r ^ 2 / (1 - r ^ 2)) + 24 * t * (r ^ 3 / ((1 - r) * (1 - r ^ 2)))) t := by
  have h1 := hasDerivAt_const t (-2 * (r / (1 - r)))
  have h2 := (((hasDerivAt_id t).const_mul 3).fun_sub (hasDerivAt_const t (1 : ℝ))).const_mul
    (2 * (r ^ 2 / (1 - r ^ 2)))
  have h3 := (((hasDerivAt_pow 2 t).const_mul 3).fun_sub (hasDerivAt_const t (1 : ℝ))).const_mul
    (4 * (r ^ 3 / ((1 - r) * (1 - r ^ 2))))
  have hall : HasDerivAt (bohrPsiC'' r) _ t := (h1.fun_add h2).fun_add h3
  convert hall using 1
  norm_num
  ring

/-- Closed form of the endpoint second derivative:
$\Psi''(1) = \frac{2 r (1 + r) (3 r - 1)}{(1 - r) (1 - r^2)}$. -/
theorem bohrPsiC''_one {r : ℝ} (hr : r < 1) (hr0 : 0 ≤ r) :
    bohrPsiC'' r 1 = 2 * r * (1 + r) * (3 * r - 1) / ((1 - r) * (1 - r ^ 2)) := by
  rw [bohrPsiC''_def]
  field_simp [(by linarith : 1 - r ≠ 0), (by nlinarith : 1 - r ^ 2 ≠ 0)]
  ring

/-- Upper bound $\Psi(t) \le 1$ on $t \in [0, 1]$ for $m \in (0, 1]$ and $0 \le r \le R_m$. -/
theorem bohrPsiC_le_one {m r t : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) 1)
    (hr0 : 0 ≤ r) (hr : r ≤ bohrRadiusM m) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bohrPsiC m r t ≤ 1 := by
  have hr13 : r ≤ 1 / 3 := hr.trans (bohrRadiusM_le_one_third hm.1 hm.2)
  have hr1 : r < 1 := by linarith
  have h1r : 0 < 1 - r := by linarith
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hK₂ : 0 ≤ r ^ 2 / (1 - r ^ 2) := div_nonneg (sq_nonneg r) h1r2.le
  have hK₃ : 0 ≤ r ^ 3 / ((1 - r) * (1 - r ^ 2)) :=
    div_nonneg (pow_nonneg hr0 3) (mul_nonneg h1r.le h1r2.le)
  have hmono2 : MonotoneOn (bohrPsiC'' r) (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s _ ↦ (hasDerivAt_bohrPsiC'' r s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hasDerivAt_bohrPsiC'' r s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hs' : s ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hs
        rw [(hasDerivAt_bohrPsiC'' r s).deriv]
        nlinarith [hs'.1])
  have hpsi2_nonpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, bohrPsiC'' r s ≤ 0 := fun s hs ↦ by
    have hle := hmono2 hs ⟨by norm_num, le_rfl⟩ hs.2
    rw [bohrPsiC''_one hr1 hr0] at hle
    exact hle.trans (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (mul_nonneg h1r.le h1r2.le))
  have hanti1 : AntitoneOn (bohrPsiC' m r) (Set.Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s _ ↦ (hasDerivAt_bohrPsiC' m r s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hasDerivAt_bohrPsiC' m r s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hs' : s ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hs
        rw [(hasDerivAt_bohrPsiC' m r s).deriv]
        exact hpsi2_nonpos s ⟨hs'.1.le, hs'.2.le⟩)
  have hpsi1_one : 0 ≤ bohrPsiC' m r 1 := by
    have hid : bohrPsiC' m r 1 = (m - (2 + m) * r) / (1 - r) := by
      rw [bohrPsiC'_def]; field_simp [h1r.ne']; ring
    rw [hid]
    have hrm := hr
    rw [bohrRadiusM_def, le_div_iff₀ (by linarith [hm.1])] at hrm
    exact div_nonneg (by linarith) h1r.le
  have hmono0 : MonotoneOn (bohrPsiC m r) (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s _ ↦ (hasDerivAt_bohrPsiC m r s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hasDerivAt_bohrPsiC m r s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hs' : s ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hs
        rw [(hasDerivAt_bohrPsiC m r s).deriv]
        exact hpsi1_one.trans (hanti1 ⟨hs'.1.le, hs'.2.le⟩ ⟨by norm_num, le_rfl⟩ hs'.2.le))
  calc bohrPsiC m r t ≤ bohrPsiC m r 1 := hmono0 ht ⟨by norm_num, le_rfl⟩ ht.2
    _ = 1 := by rw [bohrPsiC_def]; ring

/-- Refined quadratic-tail Bohr inequality on the octonionic unit ball: for $m \in (0, 1]$ and
any bounded left slice regular function $f$ on $\mathbb{B}$,
$\mathcal{C}_f(x) \le 1$ whenever $\|x\| \le R_m = \frac{m}{2 + m}$. -/
theorem theorem_1_3_bohr_refined {m : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) 1)
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f unitBall)
    (hbound : ∀ x ∈ unitBall, ‖f x‖ ≤ 1)
    {x : DivisionOctonionReal} (hx : ‖x‖ ≤ bohrRadiusM m) :
    bohrFunctionalC m f x ≤ 1 := by
  have hx1 : ‖x‖ < 1 := hx.trans_lt (bohrRadiusM_lt_one hm.1)
  have hx_ball : x ∈ unitBall := mem_unitBall_iff.mpr hx1
  set r : ℝ := ‖x‖
  set t : ℝ := ‖sliceMaclaurinCoeff f 0‖
  have hr0 : 0 ≤ r := norm_nonneg x
  have ht0 : 0 ≤ t := norm_nonneg _
  have ht1 : t ≤ 1 := by simpa [t] using hbound 0 (mem_unitBall_iff.mpr (by simp))
  have htail1 := tsum_norm_pow_mul_tail_le_of_coeff_le hf
    (fun _ hk ↦ norm_sliceMaclaurinCoeff_le hf hbound hk) hx_ball
  have htail2 := tsum_norm_pow_mul_sq_tail_le_of_coeff_le hf
    (fun _ hk ↦ norm_sliceMaclaurinCoeff_le hf hbound hk) hx_ball
  have htm : t ^ m ≤ 1 - m * (1 - t) := rpow_le_one_sub_mul_of_mem_Ioc hm ⟨ht0, ht1⟩
  have hwt_nn : 0 ≤ 1 / (1 + t) + r / (1 - r) :=
    add_nonneg (div_nonneg zero_le_one (by linarith)) (div_nonneg hr0 (by linarith))
  have hquad := mul_le_mul_of_nonneg_left htail2 hwt_nn
  have hpsi_eq : 1 - m * (1 - t) + (1 - t ^ 2) * (r / (1 - r)) +
      (1 / (1 + t) + r / (1 - r)) * ((1 - t ^ 2) ^ 2 * (r ^ 2 / (1 - r ^ 2))) =
      bohrPsiC m r t := by
    rw [bohrPsiC_def]
    field_simp [(by linarith : 1 + t ≠ 0), (by linarith : 1 - r ≠ 0),
      (by nlinarith : 1 - r ^ 2 ≠ 0)]
    ring
  have hle_psi : bohrFunctionalC m f x ≤ bohrPsiC m r t := by
    rw [bohrFunctionalC_def, bohrFunctionalA_def, ← hpsi_eq]
    linarith
  exact hle_psi.trans (bohrPsiC_le_one hm hr0 hx ⟨ht0, ht1⟩)

/-- Monotonicity comparison $\mathcal{A}_f(x) \le \mathcal{C}_f(x)$ for $x \in \mathbb{B}$. -/
theorem bohrFunctionalA_le_bohrFunctionalC (m : ℝ)
    (f : DivisionOctonionReal → DivisionOctonionReal)
    {x : DivisionOctonionReal} (hx : x ∈ unitBall) :
    bohrFunctionalA m f x ≤ bohrFunctionalC m f x := by
  have hx1 : ‖x‖ < 1 := mem_unitBall_iff.mp hx
  have hwt : 0 ≤ 1 / (1 + ‖sliceMaclaurinCoeff f 0‖) + ‖x‖ / (1 - ‖x‖) :=
    add_nonneg (div_nonneg zero_le_one (by linarith [norm_nonneg (sliceMaclaurinCoeff f 0)]))
      (div_nonneg (norm_nonneg x) (by linarith))
  have hsum : 0 ≤ ∑' k : ℕ, ‖pow x (k + 1) * sliceMaclaurinCoeff f (k + 1)‖ ^ 2 :=
    tsum_nonneg fun _ ↦ sq_nonneg _
  rw [bohrFunctionalC_def]
  linarith [mul_nonneg hwt hsum]

/-- Sharpness of $R_m = \frac{m}{2 + m}$ for $\mathcal{C}_f$ witnessed explicitly by the slice
Möbius family `sliceBallMobius a u`. -/
theorem theorem_1_3_sharp {m : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (bohrRadiusM m) 1)
    {x u : DivisionOctonionReal} (hx : ‖x‖ = r) (hu : ‖u‖ = 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, 1 < bohrFunctionalC m (sliceBallMobius a u) x := by
  have hx_ball : x ∈ unitBall := mem_unitBall_iff.mpr (by rw [hx]; exact hr.2)
  obtain ⟨a, ha, hgt⟩ := theorem_1_1_sharp ⟨hm.1, by linarith [hm.2]⟩ hr hx hu
  exact ⟨a, ha, hgt.trans_le (bohrFunctionalA_le_bohrFunctionalC m _ hx_ball)⟩

/-- Existential form of sharpness for $\mathcal{C}_f$: for any $r \in (R_m, 1)$ and $\|x\| = r$,
there exists a bounded left slice regular function $f$ on $\mathbb{B}$ with
$\mathcal{C}_f(x) > 1$. -/
theorem theorem_1_3_sharp_exists {m : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (bohrRadiusM m) 1)
    {x : DivisionOctonionReal} (hx : ‖x‖ = r) :
    ∃ f : DivisionOctonionReal → DivisionOctonionReal,
      IsLeftSliceRegularOn f unitBall ∧ (∀ y ∈ unitBall, ‖f y‖ ≤ 1) ∧
        1 < bohrFunctionalC m f x := by
  obtain ⟨a, ha, hgt⟩ := theorem_1_3_sharp hm hr hx norm_one
  have ha_oo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  exact ⟨sliceBallMobius a 1, isLeftSliceRegularOn_sliceBallMobius ha_oo 1,
    fun y hy ↦ (norm_sliceBallMobius_lt_one ha_oo norm_one hy).le, hgt⟩

end RefinedQuadraticBohr

end Papers.arxiv_2507_01981
