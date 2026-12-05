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
public import Papers.arxiv_2507_01981.UnitBallBohr

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Improved Unit-Ball Bohr Inequality with Planar-Area Polynomial over Octonions

Formalization of the improved unit-ball Bohr inequality incorporating the octonionic planar-area
analogue $S_x^* = \sum_{k=1}^\infty k \|x^k a_k\|^2$ and a nonnegative polynomial
$Q_N(w) = \sum_{i=1}^N d_i w^i$, together with sharpness of the radius $R_m = m / (2 + m)$ and an
intended-domain non-vacuity witness on a genuinely octonionic, non-constant slice regular function.

## Main declarations

- `Papers.arxiv_2507_01981.areaPhi`, `Papers.arxiv_2507_01981.areaW`:
  the auxiliary majorant $\Phi(t, r)$ and reduced function $\mathcal{W}(t)$ controlling
  $\mathcal{D}_f(x) - 1$ at $r = R_m$.
- `Papers.arxiv_2507_01981.areaPhi_mono_right`,
  `Papers.arxiv_2507_01981.areaPhi_at_bohrRadiusM`,
  `Papers.arxiv_2507_01981.hasDerivAt_areaW`,
  `Papers.arxiv_2507_01981.deriv_areaW_nonneg`,
  `Papers.arxiv_2507_01981.areaW_nonpos`:
  monotonicity, factorization at $R_m$, derivative formula, and sign analysis of $\mathcal{W}$.
- `Papers.arxiv_2507_01981.theorem_1_4_area_bohr`:
  for $m \in (0, 1]$, nonnegative coefficients $d_i \ge 0$ satisfying $L(d_1, \dots, d_N) \le m$,
  and any bounded left slice regular function $f : \mathbb{B} \to \overline{\mathbb{B}}$,
  $\mathcal{D}_f(x) = \mathcal{A}_f(x) + Q_N(S_x^*) \le 1$ on $\|x\| \le R_m$.
- `Papers.arxiv_2507_01981.areaWeightedSum_sliceBallMobius`,
  `Papers.arxiv_2507_01981.bohrFunctionalD_sliceBallMobius`,
  `Papers.arxiv_2507_01981.theorem_1_4_sharp`,
  `Papers.arxiv_2507_01981.theorem_1_4_sharp_exists`,
  `Papers.arxiv_2507_01981.theorem_1_4_radius_optimal`:
  exact planar-area evaluation on the slice Möbius family and sharpness of $R_m$.
- `Papers.arxiv_2507_01981.nonvacuity_unitBall_octonionic`:
  joint intended-domain non-vacuity verification for all unit-ball theorems on a genuinely
  octonionic (non-quaternionic), non-constant slice regular self-map of $\mathbb{B}$.

## Source correspondence

Corresponds to `P1-Octonion-Slice_-Aha-Aha-24-06-2025.tex`
(`arXiv:2507.01981v1`), Section 1 and Section 3:
- Theorem 1.4.

## Formalization Notes

None in this module; all proofs hold under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2507_01981

open Filter Metric Set Topology
open TauCeti (DivisionOctonionReal)
open TauCeti.DivisionOctonionReal

/-! ### 1. Auxiliary majorant $\Phi(t, r)$ and derivative analysis of $\mathcal{W}(t)$ -/

section AreaMajorant

/-- Auxiliary majorant function
$\Phi(t, r) := \frac{(1 - t^2) r}{1 - r} +
\sum_{k=1}^N d_k \left(\frac{(1 - t^2) r}{1 - r^2}\right)^{2k} - m(1 - t)$
bounding $\mathcal{D}_f(x) - 1$ for $\|a_0\| = t$ and $\|x\| = r$. -/
noncomputable def areaPhi (m : ℝ) (N : ℕ) (d : Fin N → ℝ) (t r : ℝ) : ℝ :=
  (1 - t ^ 2) * r / (1 - r) +
    (∑ i : Fin N, d i * ((1 - t ^ 2) * r / (1 - r ^ 2)) ^ (2 * (i.1 + 1))) -
    m * (1 - t)

/-- Definitional unfolding of `areaPhi`. -/
theorem areaPhi_def (m : ℝ) (N : ℕ) (d : Fin N → ℝ) (t r : ℝ) :
    areaPhi m N d t r =
      (1 - t ^ 2) * r / (1 - r) +
        (∑ i : Fin N, d i * ((1 - t ^ 2) * r / (1 - r ^ 2)) ^ (2 * (i.1 + 1))) -
        m * (1 - t) :=
  rfl

/-- Reduced function
$\mathcal{W}(t) := m + 2 \sum_{k=1}^N d_k (1 - t^2)^{2k - 1} M_m^{2k} - \frac{2m}{1 + t}$
satisfying $\Phi(t, R_m) = \frac{1 - t^2}{2} \mathcal{W}(t)$. -/
noncomputable def areaW (m : ℝ) (N : ℕ) (d : Fin N → ℝ) (t : ℝ) : ℝ :=
  m +
    2 * (∑ i : Fin N, d i * (1 - t ^ 2) ^ (2 * (i.1 + 1) - 1) *
      areaScaleM m ^ (2 * (i.1 + 1))) -
    2 * m / (1 + t)

/-- Definitional unfolding of `areaW`. -/
theorem areaW_def (m : ℝ) (N : ℕ) (d : Fin N → ℝ) (t : ℝ) :
    areaW m N d t =
      m +
        2 * (∑ i : Fin N, d i * (1 - t ^ 2) ^ (2 * (i.1 + 1) - 1) *
          areaScaleM m ^ (2 * (i.1 + 1))) -
        2 * m / (1 + t) :=
  rfl

/-- Monotonicity of $\Phi(t, r)$ in $r \in [0, 1)$ for $t \in [0, 1]$ and $d_i \ge 0$. -/
theorem areaPhi_mono_right {m : ℝ} {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ico (0 : ℝ) 1) (hr₂ : r₂ ∈ Set.Ico (0 : ℝ) 1)
    (hr : r₁ ≤ r₂) :
    areaPhi m N d t r₁ ≤ areaPhi m N d t r₂ := by
  have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h1r₁ : 0 < 1 - r₁ := sub_pos.mpr hr₁.2
  have h1r₂ : 0 < 1 - r₂ := sub_pos.mpr hr₂.2
  have h1r₁sq : 0 < 1 - r₁ ^ 2 := by nlinarith [hr₁.1, hr₁.2]
  have h1r₂sq : 0 < 1 - r₂ ^ 2 := by nlinarith [hr₂.1, hr₂.2]
  have hlin : (1 - t ^ 2) * r₁ / (1 - r₁) ≤ (1 - t ^ 2) * r₂ / (1 - r₂) := by
    rw [div_le_div_iff₀ h1r₁ h1r₂]
    have hbase : r₁ * (1 - r₂) ≤ r₂ * (1 - r₁) := by nlinarith
    nlinarith
  have hratio : (1 - t ^ 2) * r₁ / (1 - r₁ ^ 2) ≤ (1 - t ^ 2) * r₂ / (1 - r₂ ^ 2) := by
    rw [div_le_div_iff₀ h1r₁sq h1r₂sq]
    have hdiff : r₂ * (1 - r₁ ^ 2) - r₁ * (1 - r₂ ^ 2) = (r₂ - r₁) * (1 + r₁ * r₂) := by ring
    have hbase : r₁ * (1 - r₂ ^ 2) ≤ r₂ * (1 - r₁ ^ 2) := by
      have hnn : 0 ≤ (r₂ - r₁) * (1 + r₁ * r₂) :=
        mul_nonneg (sub_nonneg.mpr hr) (by nlinarith [hr₁.1, hr₂.1])
      linarith
    nlinarith
  have hratio_nn : 0 ≤ (1 - t ^ 2) * r₁ / (1 - r₁ ^ 2) :=
    div_nonneg (mul_nonneg h1t2 hr₁.1) h1r₁sq.le
  have hsum : (∑ i : Fin N, d i * ((1 - t ^ 2) * r₁ / (1 - r₁ ^ 2)) ^ (2 * (i.1 + 1))) ≤
      ∑ i : Fin N, d i * ((1 - t ^ 2) * r₂ / (1 - r₂ ^ 2)) ^ (2 * (i.1 + 1)) :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio_nn hratio _) (hd i)
  rw [areaPhi_def, areaPhi_def]
  linarith

/-- Factorization identity at $r = R_m$:
$\Phi(t, R_m) = \frac{1 - t^2}{2} \mathcal{W}(t)$ for $m > 0$ and $1 + t \ne 0$. -/
theorem areaPhi_at_bohrRadiusM {m : ℝ} (hm : 0 < m) (N : ℕ) (d : Fin N → ℝ)
    {t : ℝ} (ht : 1 + t ≠ 0) :
    areaPhi m N d t (bohrRadiusM m) = (1 - t ^ 2) / 2 * areaW m N d t := by
  rw [areaPhi_def, areaW_def]
  have h1 : (1 - t ^ 2) * bohrRadiusM m / (1 - bohrRadiusM m) = (1 - t ^ 2) / 2 * m := by
    rw [mul_div_assoc, bohrRadiusM_div_one_sub hm]
    ring
  have h2 : (∑ i : Fin N, d i * ((1 - t ^ 2) * bohrRadiusM m / (1 - bohrRadiusM m ^ 2)) ^
        (2 * (i.1 + 1))) =
      (1 - t ^ 2) / 2 * (2 * ∑ i : Fin N, d i * (1 - t ^ 2) ^ (2 * (i.1 + 1) - 1) *
        areaScaleM m ^ (2 * (i.1 + 1))) := by
    rw [← mul_assoc, show (1 - t ^ 2) / 2 * 2 = 1 - t ^ 2 by ring, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_div_assoc, bohrRadiusM_div_one_sub_sq hm, mul_pow]
    have hexp : 2 * (i.1 + 1) = (2 * (i.1 + 1) - 1) + 1 := by omega
    have hpow : (1 - t ^ 2) ^ (2 * (i.1 + 1)) =
        (1 - t ^ 2) ^ (2 * (i.1 + 1) - 1) * (1 - t ^ 2) := by
      rw [← _root_.pow_succ, ← hexp]
    rw [hpow]
    ring
  have h3 : m * (1 - t) = (1 - t ^ 2) / 2 * (2 * m / (1 + t)) := by
    field_simp [ht]
    ring
  rw [h1, h2, h3]
  ring

/-- Exact derivative identity for $\mathcal{W}(t)$:
$\mathcal{W}'(t) = \frac{2}{(1 + t)^2} \bigl(m - \sum_{k=1}^N 2(2k - 1) t (1 + t)^2
(1 - t^2)^{2k - 2} d_k M_m^{2k}\bigr)$ whenever $1 + t \ne 0$. -/
theorem hasDerivAt_areaW (m : ℝ) (N : ℕ) (d : Fin N → ℝ) {t : ℝ} (ht : 1 + t ≠ 0) :
    HasDerivAt (areaW m N d)
      ((2 / (1 + t) ^ 2) *
        (m - ∑ i : Fin N,
          (2 * (2 * (i.1 + 1) - 1) : ℝ) *
            (t * (1 + t) ^ 2 * (1 - t ^ 2) ^ (2 * (i.1 + 1) - 2)) *
            d i * areaScaleM m ^ (2 * (i.1 + 1)))) t := by
  have hbase : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-(2 * t)) t := by
    convert (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t) using 1
    norm_num
  have hterm : ∀ i : Fin N,
      HasDerivAt (fun s : ℝ ↦ d i * (1 - s ^ 2) ^ (2 * (i.1 + 1) - 1) *
          areaScaleM m ^ (2 * (i.1 + 1)))
        (-(2 * (2 * (i.1 + 1) - 1) : ℝ) * t * (1 - t ^ 2) ^ (2 * (i.1 + 1) - 2) *
          d i * areaScaleM m ^ (2 * (i.1 + 1))) t := by
    intro i
    have hpow := hbase.pow (2 * (i.1 + 1) - 1)
    have hmul := (hpow.const_mul (d i)).mul_const (areaScaleM m ^ (2 * (i.1 + 1)))
    convert hmul using 1
    have hsub : 2 * (i.1 + 1) - 1 - 1 = 2 * (i.1 + 1) - 2 := by omega
    rw [hsub]
    have hcast : ((2 * (i.1 + 1) - 1 : ℕ) : ℝ) = (2 * (i.1 + 1) - 1 : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * (i.1 + 1))]
      push_cast
      ring
    rw [hcast]
    ring
  have hsum : HasDerivAt
      (fun s : ℝ ↦ 2 * ∑ i : Fin N, d i * (1 - s ^ 2) ^ (2 * (i.1 + 1) - 1) *
        areaScaleM m ^ (2 * (i.1 + 1)))
      (2 * ∑ i : Fin N, -(2 * (2 * (i.1 + 1) - 1) : ℝ) * t *
        (1 - t ^ 2) ^ (2 * (i.1 + 1) - 2) * d i * areaScaleM m ^ (2 * (i.1 + 1))) t := by
    have hfin := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun i _ ↦ hterm i
    exact hfin.const_mul 2
  have hrat : HasDerivAt (fun s : ℝ ↦ 2 * m / (1 + s)) (-(2 * m / (1 + t) ^ 2)) t := by
    have h1s : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    convert (hasDerivAt_const t (2 * m)).fun_div h1s ht using 1
    ring
  have hall : HasDerivAt (areaW m N d) _ t := ((hasDerivAt_const t m).fun_add hsum).fun_sub hrat
  convert hall using 1
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  have hsum_eq :
      (∑ i : Fin N, 2 / (1 + t) ^ 2 * ((2 * (2 * (i.1 + 1) - 1) : ℝ) *
          (t * (1 + t) ^ 2 * (1 - t ^ 2) ^ (2 * (i.1 + 1) - 2)) *
          d i * areaScaleM m ^ (2 * (i.1 + 1)))) =
      -(∑ i : Fin N, 2 * (-(2 * (2 * (i.1 + 1) - 1) : ℝ) * t *
          (1 - t ^ 2) ^ (2 * (i.1 + 1) - 2) * d i * areaScaleM m ^ (2 * (i.1 + 1)))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [ht]
  rw [hsum_eq]
  ring

/-- Nonnegativity of $\mathcal{W}'(t)$ on $t \in [0, 1]$ under the coefficient bound
$L(d_1, \dots, d_N) \le m$. -/
theorem deriv_areaW_nonneg {m : ℝ} (hm : 0 < m) {N : ℕ} {d : Fin N → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hL : areaCoeffBound m N d ≤ m)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (2 / (1 + t) ^ 2) *
      (m - ∑ i : Fin N,
        (2 * (2 * (i.1 + 1) - 1) : ℝ) *
          (t * (1 + t) ^ 2 * (1 - t ^ 2) ^ (2 * (i.1 + 1) - 2)) *
          d i * areaScaleM m ^ (2 * (i.1 + 1))) := by
  have hM : 0 ≤ areaScaleM m := (areaScaleM_pos hm).le
  have hsum_le :
      (∑ i : Fin N,
        (2 * (2 * (i.1 + 1) - 1) : ℝ) *
          (t * (1 + t) ^ 2 * (1 - t ^ 2) ^ (2 * (i.1 + 1) - 2)) *
          d i * areaScaleM m ^ (2 * (i.1 + 1))) ≤ areaCoeffBound m N d := by
    rw [areaCoeffBound_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpeak : t * (1 + t) ^ 2 * (1 - t ^ 2) ^ (2 * (i.1 + 1) - 2) ≤
        areaPeakConst (i.1 + 1) :=
      le_areaPeakConst (i.1 + 1) ht
    have hcoeff_nn : 0 ≤ (2 * (2 * (i.1 + 1) - 1) : ℝ) := by
      have hi : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
      linarith
    have htail_nn : 0 ≤ d i * areaScaleM m ^ (2 * (i.1 + 1)) :=
      mul_nonneg (hd i) (pow_nonneg hM _)
    calc (2 * (2 * (i.1 + 1) - 1) : ℝ) *
            (t * (1 + t) ^ 2 * (1 - t ^ 2) ^ (2 * (i.1 + 1) - 2)) *
            d i * areaScaleM m ^ (2 * (i.1 + 1))
        = (2 * (2 * (i.1 + 1) - 1) : ℝ) *
            (t * (1 + t) ^ 2 * (1 - t ^ 2) ^ (2 * (i.1 + 1) - 2)) *
            (d i * areaScaleM m ^ (2 * (i.1 + 1))) := by ring
      _ ≤ (2 * (2 * (i.1 + 1) - 1) : ℝ) * areaPeakConst (i.1 + 1) *
            (d i * areaScaleM m ^ (2 * (i.1 + 1))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpeak hcoeff_nn) htail_nn
      _ = (2 * (2 * (i.1 + 1) - 1) : ℝ) * areaPeakConst (i.1 + 1) * d i *
            areaScaleM m ^ (2 * (i.1 + 1)) := by ring
  have hfac : 0 ≤ 2 / (1 + t) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
  exact mul_nonneg hfac (by linarith)

/-- Nonpositivity $\mathcal{W}(t) \le \mathcal{W}(1) = 0$ on $t \in [0, 1]$ under
$L(d_1, \dots, d_N) \le m$. -/
theorem areaW_nonpos {m : ℝ} (hm : 0 < m) {N : ℕ} {d : Fin N → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hL : areaCoeffBound m N d ≤ m)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    areaW m N d t ≤ 0 := by
  have hmono : MonotoneOn (areaW m N d) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s hs ↦ (hasDerivAt_areaW m N d (by linarith [hs.1])).continuousAt.continuousWithinAt)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hs' : s ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hs
      exact (hasDerivAt_areaW m N d (by linarith [hs'.1])).differentiableAt.differentiableWithinAt
    · have hs' : s ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hs
      rw [(hasDerivAt_areaW m N d (by linarith [hs'.1])).deriv]
      exact deriv_areaW_nonneg hm hd hL ⟨hs'.1.le, hs'.2.le⟩
  have h1 : areaW m N d 1 = 0 := by
    rw [areaW_def]
    have hzero : (∑ i : Fin N, d i * (1 - (1 : ℝ) ^ 2) ^ (2 * (i.1 + 1) - 1) *
        areaScaleM m ^ (2 * (i.1 + 1))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : 2 * (i.1 + 1) - 1 ≠ 0 := by omega
      simp [hne]
    rw [hzero]
    ring
  calc areaW m N d t ≤ areaW m N d 1 := hmono ht ⟨by norm_num, le_rfl⟩ ht.2
    _ = 0 := h1

end AreaMajorant

/-! ### 2. Improved area Bohr inequality and sharpness -/

section AreaBohrTheorem

/-- Improved Bohr inequality with planar-area polynomial on the octonionic unit ball: for
$m \in (0, 1]$, nonnegative polynomial coefficients $d_1, \dots, d_N \ge 0$ satisfying
$L(d_1, \dots, d_N) \le m$, and any bounded left slice regular function $f$ on $\mathbb{B}$,
$\mathcal{D}_f(x) = \mathcal{A}_f(x) + Q_N(S_x^*) \le 1$ whenever
$\|x\| \le R_m = \frac{m}{2 + m}$. -/
theorem theorem_1_4_area_bohr {m : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) 1)
    {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i) (hL : areaCoeffBound m N d ≤ m)
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f unitBall)
    (hbound : ∀ x ∈ unitBall, ‖f x‖ ≤ 1)
    {x : DivisionOctonionReal} (hx : ‖x‖ ≤ bohrRadiusM m) :
    bohrFunctionalD m N d f x ≤ 1 := by
  have hRm_lt : bohrRadiusM m < 1 := bohrRadiusM_lt_one hm.1
  have hRm_pos : 0 < bohrRadiusM m := bohrRadiusM_pos hm.1
  have hx1 : ‖x‖ < 1 := hx.trans_lt hRm_lt
  have hx_ball : x ∈ unitBall := mem_unitBall_iff.mpr hx1
  set r : ℝ := ‖x‖
  set t : ℝ := ‖sliceMaclaurinCoeff f 0‖
  have hr0 : 0 ≤ r := norm_nonneg x
  have ht0 : 0 ≤ t := norm_nonneg _
  have ht1 : t ≤ 1 := by simpa [t] using hbound 0 (mem_unitBall_iff.mpr (by simp))
  have htail := tsum_norm_pow_mul_tail_le_of_coeff_le hf
    (fun _ hk ↦ norm_sliceMaclaurinCoeff_le hf hbound hk) hx_ball
  have htm : t ^ m ≤ 1 - m * (1 - t) :=
    rpow_le_one_sub_mul_of_mem_Ioc hm ⟨ht0, ht1⟩
  have harea := areaWeightedSum_le_ball hf hbound hx_ball
  have hpoly : areaPoly N d (areaWeightedSum f x) ≤
      ∑ i : Fin N, d i * ((1 - t ^ 2) * r / (1 - r ^ 2)) ^ (2 * (i.1 + 1)) := by
    have hmono := areaPoly_mono hd (areaWeightedSum_nonneg f x) harea
    rw [areaPoly_def] at hmono
    refine hmono.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    congr 1
    rw [_root_.pow_mul]
    congr 1
    rw [div_pow, mul_pow]
    ring
  have hle_phi : bohrFunctionalD m N d f x ≤ 1 + areaPhi m N d t r := by
    rw [bohrFunctionalD_def, bohrFunctionalA_def, areaPhi_def]
    have hmul_div : (1 - t ^ 2) * (r / (1 - r)) = (1 - t ^ 2) * r / (1 - r) :=
      (mul_div_assoc _ _ _).symm
    linarith
  have hphi_le : areaPhi m N d t r ≤ areaPhi m N d t (bohrRadiusM m) :=
    areaPhi_mono_right hd ⟨ht0, ht1⟩ ⟨hr0, hx1⟩ ⟨hRm_pos.le, hRm_lt⟩ hx
  have hphi_Rm : areaPhi m N d t (bohrRadiusM m) ≤ 0 := by
    rw [areaPhi_at_bohrRadiusM hm.1 N d (by linarith)]
    exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (areaW_nonpos hm.1 hd hL ⟨ht0, ht1⟩)
  linarith

/-- Exact closed form of the octonionic planar-area sum $S_x^*$ on the slice Möbius family:
for $a \in (0, 1)$, $\|u\| = 1$, and $x \in \mathbb{B}$,
$S_x^*(f_{a, u}) = \frac{(1 - a^2)^2 \|x\|^2}{(1 - a^2 \|x\|^2)^2}$. -/
theorem areaWeightedSum_sliceBallMobius {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {u : DivisionOctonionReal} (hu : ‖u‖ = 1)
    {x : DivisionOctonionReal} (hx : x ∈ unitBall) :
    areaWeightedSum (sliceBallMobius a u) x =
      (1 - a ^ 2) ^ 2 * ‖x‖ ^ 2 / (1 - a ^ 2 * ‖x‖ ^ 2) ^ 2 := by
  have ha_oo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have hx1 : ‖x‖ < 1 := mem_unitBall_iff.mp hx
  have hu0 : 0 ≤ a ^ 2 * ‖x‖ ^ 2 := mul_nonneg (sq_nonneg a) (sq_nonneg ‖x‖)
  have hu1 : a ^ 2 * ‖x‖ ^ 2 < 1 := by
    have ha2 : a ^ 2 < 1 := by nlinarith [ha.1, ha.2]
    have hx2 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    nlinarith [sq_nonneg a, sq_nonneg ‖x‖]
  rw [areaWeightedSum_def]
  have hterm :
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
        ‖pow x (k + 1) * sliceMaclaurinCoeff (sliceBallMobius a u) (k + 1)‖ ^ 2) =
      fun k : ℕ ↦ ((1 - a ^ 2) ^ 2 / a ^ 2) *
        (((k + 1 : ℕ) : ℝ) * (a ^ 2 * ‖x‖ ^ 2) ^ (k + 1)) := by
    ext k
    rw [sliceMaclaurinCoeff_sliceBallMobius ha_oo u (k + 1)]
    have hnn1 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
    have hnn2 : 0 ≤ a ^ k := pow_nonneg ha.1.le k
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, norm_mul, norm_pow, norm_neg,
      norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg hnn1, abs_of_nonneg hnn2]
    rw [mul_pow, mul_pow, mul_pow, ← _root_.pow_mul, ← _root_.pow_mul, ← _root_.pow_mul,
      ← _root_.pow_mul, mul_comm (k + 1) 2, mul_comm k 2]
    have hpow_a : a ^ (2 * (k + 1)) = a ^ 2 * a ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, _root_.pow_add]
    rw [hpow_a]
    field_simp [ha.1.ne']
  rw [hterm, tsum_mul_left, tsum_succ_mul_geom_succ_eq hu0 hu1]
  have hden : 1 - a ^ 2 * ‖x‖ ^ 2 ≠ 0 := (sub_pos.mpr hu1).ne'
  field_simp [ha.1.ne', hden]

/-- Exact closed form of $\mathcal{D}_{f_{a, u}}(x)$ on the octonionic slice Möbius extremal
family for $a \in (0, 1)$, $\|u\| = 1$, and $x \in \mathbb{B}$. -/
theorem bohrFunctionalD_sliceBallMobius {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {u : DivisionOctonionReal} (hu : ‖u‖ = 1)
    {x : DivisionOctonionReal} (hx : x ∈ unitBall)
    (m : ℝ) (N : ℕ) (d : Fin N → ℝ) :
    bohrFunctionalD m N d (sliceBallMobius a u) x =
      a ^ m + (1 - a ^ 2) * ‖x‖ / (1 - a * ‖x‖) +
        areaPoly N d ((1 - a ^ 2) ^ 2 * ‖x‖ ^ 2 / (1 - a ^ 2 * ‖x‖ ^ 2) ^ 2) := by
  rw [bohrFunctionalD_def, bohrFunctionalA_sliceBallMobius ha hu hx m,
    areaWeightedSum_sliceBallMobius ha hu hx]

/-- Monotonicity comparison $\mathcal{A}_f(x) \le \mathcal{D}_f(x)$ whenever $d_i \ge 0$. -/
theorem bohrFunctionalA_le_bohrFunctionalD (m : ℝ) {N : ℕ} {d : Fin N → ℝ}
    (hd : ∀ i, 0 ≤ d i) (f : DivisionOctonionReal → DivisionOctonionReal)
    (x : DivisionOctonionReal) :
    bohrFunctionalA m f x ≤ bohrFunctionalD m N d f x := by
  rw [bohrFunctionalD_def]
  linarith [areaPoly_nonneg hd (areaWeightedSum_nonneg f x)]

/-- Sharpness of $R_m = \frac{m}{2 + m}$ for $\mathcal{D}_f$ witnessed explicitly by the slice
Möbius family `sliceBallMobius a u`. -/
theorem theorem_1_4_sharp {m : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) 1)
    {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i)
    {r : ℝ} (hr : r ∈ Set.Ioo (bohrRadiusM m) 1)
    {x u : DivisionOctonionReal} (hx : ‖x‖ = r) (hu : ‖u‖ = 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, 1 < bohrFunctionalD m N d (sliceBallMobius a u) x := by
  obtain ⟨a, ha, hgt⟩ := theorem_1_1_sharp ⟨hm.1, by linarith [hm.2]⟩ hr hx hu
  exact ⟨a, ha, hgt.trans_le (bohrFunctionalA_le_bohrFunctionalD m hd _ x)⟩

/-- Existential form of sharpness for $\mathcal{D}_f$: for any $r \in (R_m, 1)$ and $\|x\| = r$,
there exists a bounded left slice regular function $f$ on $\mathbb{B}$ with
$\mathcal{D}_f(x) > 1$. -/
theorem theorem_1_4_sharp_exists {m : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) 1)
    {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i)
    {r : ℝ} (hr : r ∈ Set.Ioo (bohrRadiusM m) 1)
    {x : DivisionOctonionReal} (hx : ‖x‖ = r) :
    ∃ f : DivisionOctonionReal → DivisionOctonionReal,
      IsLeftSliceRegularOn f unitBall ∧ (∀ y ∈ unitBall, ‖f y‖ ≤ 1) ∧
        1 < bohrFunctionalD m N d f x := by
  obtain ⟨a, ha, hgt⟩ := theorem_1_4_sharp hm hd hr hx norm_one
  have ha_oo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  exact ⟨sliceBallMobius a 1, isLeftSliceRegularOn_sliceBallMobius ha_oo 1,
    fun y hy ↦ (norm_sliceBallMobius_lt_one ha_oo norm_one hy).le, hgt⟩

/-- Combined optimality statement: for every $m \in (0, 1]$ and every nonnegative coefficient
tuple satisfying $L(d_1, \dots, d_N) \le m$, $R_m$ is the exact sharp Bohr radius for
$\mathcal{D}_f$ on bounded left slice regular functions on $\mathbb{B}$. -/
theorem theorem_1_4_radius_optimal {m : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) 1)
    {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i) (hL : areaCoeffBound m N d ≤ m) :
    (∀ f : DivisionOctonionReal → DivisionOctonionReal,
      IsLeftSliceRegularOn f unitBall → (∀ y ∈ unitBall, ‖f y‖ ≤ 1) →
        ∀ x : DivisionOctonionReal, ‖x‖ ≤ bohrRadiusM m → bohrFunctionalD m N d f x ≤ 1) ∧
    (∀ r ∈ Set.Ioo (bohrRadiusM m) 1, ∀ x : DivisionOctonionReal, ‖x‖ = r →
      ∃ f : DivisionOctonionReal → DivisionOctonionReal,
        IsLeftSliceRegularOn f unitBall ∧ (∀ y ∈ unitBall, ‖f y‖ ≤ 1) ∧
          1 < bohrFunctionalD m N d f x) :=
  ⟨fun _ hf hbound _ hx ↦ theorem_1_4_area_bohr hm hd hL hf hbound hx,
   fun _ hr _ hx ↦ theorem_1_4_sharp_exists hm hd hr hx⟩

end AreaBohrTheorem

/-! ### 3. Intended-domain non-vacuity witness -/

section NonVacuity

/-- Intended-domain non-vacuity check on the genuinely octonionic (non-quaternionic), non-constant
slice regular self-map $f = f_{1/2, e_2}$ (`sliceBallMobius (1 / 2) (splittingFrame 2)`) and the
genuinely octonionic point $x = \frac{1}{4} e_2$: all hypotheses and conclusions of the unit-ball
Bohr inequalities for $\mathcal{A}_f$, $\mathcal{B}_f$, $\mathcal{C}_f$, and $\mathcal{D}_f$
(with sharp linear area coefficient $d_1 = 8 / 9$) hold simultaneously. -/
theorem nonvacuity_unitBall_octonionic :
    let f : DivisionOctonionReal → DivisionOctonionReal :=
      sliceBallMobius (1 / 2) (splittingFrame 2)
    let x : DivisionOctonionReal := (1 / 4 : ℝ) • splittingFrame 2
    let d : Fin 1 → ℝ := ![8 / 9]
    IsLeftSliceRegularOn f unitBall ∧
      (∀ y ∈ unitBall, ‖f y‖ ≤ 1) ∧
      (f 0).snd ≠ 0 ∧
      (∃ y ∈ unitBall, f y ≠ f 0) ∧
      x.snd ≠ 0 ∧
      (∀ i : Fin 1, 0 ≤ d i) ∧
      areaCoeffBound 1 1 d ≤ 1 ∧
      ‖x‖ ≤ bohrRadiusM 1 ∧
      ‖x‖ ≤ bohrRadiusB 1 1 2 ∧
      bohrFunctionalA 1 f x ≤ 1 ∧
      bohrFunctionalB 1 1 2 f x ≤ 1 ∧
      bohrFunctionalC 1 f x ≤ 1 ∧
      bohrFunctionalD 1 1 d f x ≤ 1 := by
  intro f x d
  have ha_oo : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hu : ‖splittingFrame 2‖ = 1 := norm_splittingFrame 2
  have hf : IsLeftSliceRegularOn f unitBall :=
    isLeftSliceRegularOn_sliceBallMobius ha_oo (splittingFrame 2)
  have hbound : ∀ y ∈ unitBall, ‖f y‖ ≤ 1 := fun y hy ↦
    (norm_sliceBallMobius_lt_one ha_oo hu hy).le
  have hf0_snd : (f 0).snd ≠ 0 := by
    dsimp only [f]
    rw [sliceBallMobius_zero, splittingFrame_two]
    intro h
    have hre := congrArg (fun q ↦ q.re) h
    norm_num at hre
  have hnonconst : ∃ y ∈ unitBall, f y ≠ f 0 := by
    by_contra hconst
    push Not at hconst
    have hhas : ∀ y ∈ unitBall,
        HasSum (fun k : ℕ ↦ pow y k * (if k = 0 then f 0 else 0)) (f y) := by
      intro y hy
      rw [hconst y hy]
      have h0 : HasSum (fun k : ℕ ↦ if k = 0 then f 0 else (0 : DivisionOctonionReal)) (f 0) :=
        hasSum_ite_eq 0 (f 0)
      refine h0.congr_fun fun k ↦ ?_
      rcases k with _ | k
      · simp
      · simp
    have hc1 : sliceMaclaurinCoeff f 1 = 0 := by
      simpa using sliceMaclaurinCoeff_eq_of_hasSum hhas 1
    have hnorm1 : ‖sliceMaclaurinCoeff f 1‖ = 3 / 4 := by
      dsimp only [f]
      rw [sliceMaclaurinCoeff_sliceBallMobius ha_oo (splittingFrame 2) 1]
      simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, _root_.pow_zero, mul_one, norm_neg,
        norm_smul, hu, Real.norm_eq_abs]
      norm_num
    rw [hc1, norm_zero] at hnorm1
    norm_num at hnorm1
  have hx_snd : x.snd ≠ 0 := by
    dsimp only [x]
    rw [splittingFrame_two]
    intro h
    have hre := congrArg (fun q ↦ q.re) h
    norm_num at hre
  have hx_norm : ‖x‖ = 1 / 4 := by
    dsimp only [x]
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
    norm_num
  have hd : ∀ i : Fin 1, 0 ≤ d i := by
    intro i
    fin_cases i
    dsimp [d]
    norm_num
  have hL : areaCoeffBound 1 1 d ≤ 1 := by
    rw [areaCoeffBound_def]
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, areaPeakConst_one, areaScaleM_def]
    dsimp [d]
    norm_num
  have hxM : ‖x‖ ≤ bohrRadiusM 1 := by
    rw [hx_norm, bohrRadiusM_one]
    norm_num
  have hxB : ‖x‖ ≤ bohrRadiusB 1 1 2 := by
    rw [hx_norm, bohrRadiusB_one_one_two]
    have hsqrt : Real.sqrt 3 < 7 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  exact ⟨hf, hbound, hf0_snd, hnonconst, hx_snd, hd, hL, hxM, hxB,
    theorem_1_1_bohr_rpow ⟨by norm_num, by norm_num⟩ hf hbound hxM,
    theorem_1_2_bohr_remainder ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
      hf hbound hxB,
    theorem_1_3_bohr_refined ⟨by norm_num, by norm_num⟩ hf hbound hxM,
    theorem_1_4_area_bohr ⟨by norm_num, by norm_num⟩ hd hL hf hbound hxM⟩

end NonVacuity

end Papers.arxiv_2507_01981
