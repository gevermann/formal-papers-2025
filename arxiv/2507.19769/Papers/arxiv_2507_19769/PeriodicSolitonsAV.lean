module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Solitons of
   the Symmetric $ϕ^4$-$ϕ^2 |ϕ|$-$ϕ^2$ Triple Well Model", arXiv:2507.19769 (v1),
   https://arxiv.org/abs/2507.19769v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Reciprocal
public import Papers.arxiv_2507_19769.ComplexJacobi
public import Papers.arxiv_2507_19769.PeriodicSolitons
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition

/-!
# Superposed Periodic Kink–Antikink Soliton (Solution AV) at $\mu = 2/9$

Formalizes Solution AV (Appendix Eqs. `(A17)`–`(A23a)`, lines 900–943) of Khare and Saxena
(`arXiv:2507.19769v1`) under standard Lean axioms, including the corrected amplitude relation
consistent with Eqs. `(A17)` and `(A20)`, non-existence of a real shift $\Delta \in \mathbb{R}$
satisfying line 938, the complex shift $\Delta(m, s) = s(K(\sqrt{m}) + i v_0(m))$, complex
superposition identities Eqs. `(A19)`–`(A22)`, and a formal counterexample to the printed relation
Eq. `(A18)` (line 912).

## Main declarations

* `Papers.arxiv_2507_19769.periodicJacobiSn_sub_jacobiSn`,
  `Papers.arxiv_2507_19769.periodicSqrt_mul_jacobiSn`: real Jacobi elliptic addition and
  reciprocal modulus identities Eqs. `(A19)` and `(A23a)`.
* `Papers.arxiv_2507_19769.periodicSolAVPos`, `Papers.arxiv_2507_19769.periodicSolAVNeg`:
  Solution AV (Eqs. `(A17)`–`(A22)`), positivity/negativity, ODE verification, and periodicity.
* `Papers.arxiv_2507_19769.periodicAV_not_exists_real_delta`: non-existence of a real shift
  $\Delta \in \mathbb{R}$ solving $\mathrm{sn}(\sqrt{m}\,\Delta, 1/\sqrt{m}) = \pm m^{1/4}$.
* `Papers.arxiv_2507_19769.periodicDeltaAV`,
  `Papers.arxiv_2507_19769.complexJacobiSnExt_periodicDeltaAV`,
  `Papers.arxiv_2507_19769.periodicComplexJacobiSn_sub_jacobiSn`,
  `Papers.arxiv_2507_19769.periodicSolAVPos_eq_sub_complexJacobiSn`,
  `Papers.arxiv_2507_19769.periodicSolAVNeg_eq_sub_complexJacobiSn`: complex shift
  $\Delta = s(K(\sqrt{m}) + i v_0)$ and superposed kink–antikink representations.
* `Papers.arxiv_2507_19769.periodicSolAV_eqA18_counterexample`: counterexample refuting the
  printed relation $\beta^2 A^2 = 9\sqrt{m}/(1-\sqrt{m})^2$ in Eq. `(A18)` (line 912).

## Source correspondence

* `asphi8.tex`: Appendix Solution AV, Eqs. `(A17)`–`(A23a)` (lines 900–943).

## Formalization Notes

* In Solution AV, Eq. `(A18)` (line 912) prints $\beta^2 A^2 = 9\sqrt{m}/(1-\sqrt{m})^2$, which
  does not solve Eq. `(8)` (`periodicSolAV_eqA18_counterexample`); the true value consistent with
  Eqs. `(A17)` and `(A20)` is $A = 2\sqrt{2}/(3 m^{1/4}(1-\sqrt{m})\sqrt{1+m+6\sqrt{m}})$, giving
  $\beta^2 A^2 = 8/(81\sqrt{m}(1-\sqrt{m})^2(1+m+6\sqrt{m})^2)$.
* On line 938, the defining condition $\mathrm{sn}(\sqrt{m}\,\Delta, 1/\sqrt{m}) = \pm m^{1/4}$
  for Solution AV admits no real solution $\Delta \in \mathbb{R}$ when $0 < m < 1$
  (`periodicAV_not_exists_real_delta`), and requires the complex shift
  $\Delta = \pm (K(\sqrt{m}) + i v_0) \in \mathbb{C} \setminus \mathbb{R}$ (`periodicDeltaAV`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_19769

open TauCeti.Real

private theorem jacobiCn_mul_dn_div_cubicODE {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ (g' g'' : ℝ → ℝ),
      (∀ u, HasDerivAt
        (fun t ↦ jacobiCn r t * jacobiDn r t / (1 + (r / (1 - r)) * jacobiCn r t ^ 2)) (g' u) u) ∧
      (∀ u, HasDerivAt g' (g'' u) u) ∧
      (∀ u, g'' u = -(1 + r ^ 2 + 6 * r) *
          (jacobiCn r u * jacobiDn r u / (1 + (r / (1 - r)) * jacobiCn r u ^ 2)) +
        (8 * r / (1 - r) ^ 2) *
          (jacobiCn r u * jacobiDn r u / (1 + (r / (1 - r)) * jacobiCn r u ^ 2)) ^ 3) := by
  have hk : r ^ 2 < 1 := by nlinarith
  have h1r : 1 - r ≠ 0 := by linarith
  let B := r / (1 - r)
  have hB : 0 ≤ B := div_nonneg hr0.le (by linarith)
  refine ⟨fun u ↦ (1 - r) ^ 3 * jacobiSn r u * (r * jacobiCn r u ^ 2 - (1 + r)) /
      (1 - r + r * jacobiCn r u ^ 2) ^ 2,
    fun u ↦ ((1 - r) ^ 3 * ((jacobiCn r u * jacobiDn r u) * (r * jacobiCn r u ^ 2 - (1 + r)) +
        jacobiSn r u * (r * (2 * jacobiCn r u * (-jacobiSn r u * jacobiDn r u)))) *
        (1 - r + r * jacobiCn r u ^ 2) ^ 2 -
      ((1 - r) ^ 3 * jacobiSn r u * (r * jacobiCn r u ^ 2 - (1 + r))) *
        (2 * (1 - r + r * jacobiCn r u ^ 2) *
          (r * (2 * jacobiCn r u * (-jacobiSn r u * jacobiDn r u))))) /
      (1 - r + r * jacobiCn r u ^ 2) ^ 4,
    fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · have hden1 : 1 + B * jacobiCn r u ^ 2 ≠ 0 := by positivity
    have hden2 : 1 - r + r * jacobiCn r u ^ 2 ≠ 0 := by nlinarith [sq_nonneg (jacobiCn r u)]
    have hnum := (hasDerivAt_jacobiCn hk u).fun_mul (hasDerivAt_jacobiDn hk u)
    have hden := (((hasDerivAt_jacobiCn hk u).fun_pow 2).const_mul B).const_add 1
    convert hnum.fun_div hden hden1 using 1
    have hcn2 : jacobiCn r u ^ 2 = 1 - jacobiSn r u ^ 2 := by
      linear_combination jacobiSn_sq_add_jacobiCn_sq r u
    have hdn2 : jacobiDn r u ^ 2 = 1 - r ^ 2 * jacobiSn r u ^ 2 := by
      linear_combination jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u
    dsimp [B]
    field_simp [h1r, hden1, hden2]
    rw [hcn2, hdn2]
    ring
  · have hden2 : 1 - r + r * jacobiCn r u ^ 2 ≠ 0 := by nlinarith [sq_nonneg (jacobiCn r u)]
    have hnum : HasDerivAt (fun t ↦ (1 - r) ^ 3 * jacobiSn r t * (r * jacobiCn r t ^ 2 - (1 + r)))
        ((1 - r) ^ 3 * ((jacobiCn r u * jacobiDn r u) * (r * jacobiCn r u ^ 2 - (1 + r)) +
          jacobiSn r u * (r * (2 * jacobiCn r u * (-jacobiSn r u * jacobiDn r u))))) u := by
      have ha := (hasDerivAt_jacobiSn hk u).const_mul ((1 - r) ^ 3)
      have hb := (((hasDerivAt_jacobiCn hk u).fun_pow 2).const_mul r).sub_const (1 + r)
      convert ha.fun_mul hb using 1
      ring
    have hden : HasDerivAt (fun t ↦ (1 - r + r * jacobiCn r t ^ 2) ^ 2)
        (2 * (1 - r + r * jacobiCn r u ^ 2) ^ (2 - 1) *
          (r * (2 * jacobiCn r u * (-jacobiSn r u * jacobiDn r u)))) u := by
      have hi := (((hasDerivAt_jacobiCn hk u).fun_pow 2).const_mul r).const_add (1 - r)
      convert hi.fun_pow 2 using 1
      ring
    convert hnum.fun_div hden (pow_ne_zero 2 hden2) using 1
    ring
  · have hden1 : 1 + B * jacobiCn r u ^ 2 ≠ 0 := by positivity
    have hden2 : 1 - r + r * jacobiCn r u ^ 2 ≠ 0 := by nlinarith [sq_nonneg (jacobiCn r u)]
    have hsn2 : jacobiSn r u ^ 2 = 1 - jacobiCn r u ^ 2 := by
      linear_combination jacobiSn_sq_add_jacobiCn_sq r u
    have hdn2 : jacobiDn r u ^ 2 = 1 - r ^ 2 + r ^ 2 * jacobiCn r u ^ 2 := by
      linear_combination jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u - r ^ 2 * hsn2
    dsimp [B]
    field_simp [h1r, hden1, hden2]
    rw [hsn2, hdn2]
    ring

/-- Jacobi elliptic difference identity Eq. `(A19)` for $0 < m < 1$:
$\mathrm{sn}(y+\Delta, m) - \mathrm{sn}(y-\Delta, m) =
\frac{2\mathrm{cn}(y,m)\mathrm{dn}(y,m)\mathrm{sn}(\Delta,m)}
{\mathrm{dn}^2(\Delta,m)[1 + B\mathrm{cn}^2(y,m)]}$
with $B = m\mathrm{sn}^2(\Delta,m)/\mathrm{dn}^2(\Delta,m)$. -/
theorem periodicJacobiSn_sub_jacobiSn {m y Δ : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    let B := m * jacobiSn √m Δ ^ 2 / jacobiDn √m Δ ^ 2
    jacobiSn √m (y + Δ) - jacobiSn √m (y - Δ) =
      (2 * jacobiCn √m y * jacobiDn √m y * jacobiSn √m Δ) /
        (jacobiDn √m Δ ^ 2 * (1 + B * jacobiCn √m y ^ 2)) := by
  intro B
  have hk2 : √m ^ 2 = m := Real.sq_sqrt hm0.le
  have hk : √m ^ 2 < 1 := by linarith
  have hdn : jacobiDn √m Δ ≠ 0 := (jacobiDn_pos hk Δ).ne'
  have hden1 : 1 - √m ^ 2 * jacobiSn √m y ^ 2 * jacobiSn √m Δ ^ 2 ≠ 0 :=
    (one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk y Δ).ne'
  have hsc := jacobiSn_sq_add_jacobiCn_sq √m y
  have hsd := jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le Δ
  have hden3 : jacobiDn √m Δ ^ 2 * (1 + B * jacobiCn √m y ^ 2) ≠ 0 := by
    have hB : 0 ≤ B := div_nonneg (by positivity) (sq_nonneg _)
    positivity
  simp only [sub_eq_add_neg, jacobiSn_add hk, jacobiSn_neg, jacobiCn_neg, jacobiDn_neg, neg_sq]
  dsimp [B]
  rw [hk2] at hden1 hsd ⊢
  have hden1' : 1 + -(jacobiSn √m y ^ 2 * jacobiSn √m Δ ^ 2 * m) ≠ 0 := by
    convert hden1 using 1
    ring
  field_simp [hdn, hden1', hden3]
  linear_combination
    2 * m * jacobiCn √m y * jacobiDn √m y * jacobiSn √m Δ ^ 3 * hsc +
    2 * jacobiCn √m y * jacobiDn √m y * jacobiSn √m Δ * hsd

/-- Jacobi reciprocal modulus identity Eq. `(A23a)` for $0 < m < 1$:
$\sqrt{m}\mathrm{sn}(y, m) = \mathrm{sn}(\sqrt{m}\,y, 1/m)$. -/
theorem periodicSqrt_mul_jacobiSn {m y : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    √m * jacobiSn √m y = jacobiSnExt (1 / √m) (√m * y) := by
  have hkpos : 0 < √m := Real.sqrt_pos.mpr hm0
  have hk2 : √m ^ 2 = m := Real.sq_sqrt hm0.le
  have hinv_sq : 1 < (1 / √m) ^ 2 := by
    rw [one_div, inv_pow, hk2]
    exact (one_lt_inv₀ hm0).mpr hm1
  rw [jacobiSnExt_of_one_lt_sq hinv_sq (√m * y)]
  have h1 : (1 / √m)⁻¹ = √m := by rw [one_div, inv_inv]
  have h2 : (1 / √m) * (√m * y) = y := by field_simp [hkpos.ne']
  rw [h1, h2]

/-- Wavenumber $\beta = \frac{1}{3\sqrt{1+m+6\sqrt{m}}}$ of Solution AV (Eq. `(A18)`). -/
@[expose] def periodicBetaAV (m : ℝ) : ℝ :=
  1 / (3 * √(1 + m + 6 * √m))

theorem periodicBetaAV_def (m : ℝ) :
    periodicBetaAV m = 1 / (3 * √(1 + m + 6 * √m)) := rfl

/-- Amplitude parameter $A = \frac{2\sqrt{2}}{3 m^{1/4}(1-\sqrt{m})\sqrt{1+m+6\sqrt{m}}}$ of
Solution AV (Eqs. `(A17)` and `(A20)`). -/
@[expose] def periodicAmpAV (m : ℝ) : ℝ :=
  (2 * √2) / (3 * √(√m) * (1 - √m) * √(1 + m + 6 * √m))

theorem periodicAmpAV_def (m : ℝ) :
    periodicAmpAV m = (2 * √2) / (3 * √(√m) * (1 - √m) * √(1 + m + 6 * √m)) := rfl

/-- Shape parameter $B = \frac{\sqrt{m}}{1-\sqrt{m}}$ of Solution AV (Eq. `(A18)`). -/
@[expose] def periodicParamBAV (m : ℝ) : ℝ :=
  √m / (1 - √m)

theorem periodicParamBAV_def (m : ℝ) :
    periodicParamBAV m = √m / (1 - √m) := rfl

/-- Positive branch of Solution AV (Eqs. `(A17)` and `(A21)`), with sign parameter
$s \in \{1, -1\}$. -/
@[expose] def periodicSolAVPos (m s x : ℝ) : ℝ :=
  1 / 3 - s * periodicAmpAV m * √m *
    jacobiCn √m (periodicBetaAV m * x) * jacobiDn √m (periodicBetaAV m * x) /
      (1 + periodicParamBAV m * jacobiCn √m (periodicBetaAV m * x) ^ 2)

theorem periodicSolAVPos_def (m s x : ℝ) :
    periodicSolAVPos m s x = 1 / 3 - s * periodicAmpAV m * √m *
      jacobiCn √m (periodicBetaAV m * x) * jacobiDn √m (periodicBetaAV m * x) /
        (1 + periodicParamBAV m * jacobiCn √m (periodicBetaAV m * x) ^ 2) := rfl

/-- Negative branch of Solution AV (Eq. `(A22)`), with sign parameter $s \in \{1, -1\}$. -/
@[expose] def periodicSolAVNeg (m s x : ℝ) : ℝ :=
  -periodicSolAVPos m s x

theorem periodicSolAVNeg_def (m s x : ℝ) :
    periodicSolAVNeg m s x = -periodicSolAVPos m s x := rfl

/-- Strict positivity $\phi > 0$ of `periodicSolAVPos` for $0 < m < 1$ and $s \in \{1, -1\}$. -/
theorem periodicSolAVPos_pos {m s x : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) : 0 < periodicSolAVPos m s x := by
  set r := √m
  have hr0 : 0 < r := Real.sqrt_pos.mpr hm0
  have hr1 : r < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hm1)
  have hr2 : r ^ 2 = m := Real.sq_sqrt hm0.le
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1r : 1 - r ≠ 0 := by linarith
  have hsqr : √r ^ 2 = r := Real.sq_sqrt hr0.le
  have hsqQ : √(1 + m + 6 * r) ^ 2 = 1 + r ^ 2 + 6 * r := by
    rw [Real.sq_sqrt (by positivity), hr2]
  have hsc := jacobiSn_sq_add_jacobiCn_sq r (periodicBetaAV m * x)
  have hsd := jacobiDn_sq_add_sq_mul_jacobiSn_sq (k := r) (by linarith) (periodicBetaAV m * x)
  set C := jacobiCn r (periodicBetaAV m * x)
  set D := jacobiDn r (periodicBetaAV m * x)
  have hden : 1 + periodicParamBAV m * C ^ 2 ≠ 0 := by
    have hB : 0 ≤ periodicParamBAV m := div_nonneg hr0.le (by linarith)
    positivity
  have hCD : C ^ 2 * D ^ 2 ≤ (1 - r) ^ 2 * (1 + periodicParamBAV m * C ^ 2) ^ 2 := by
    rw [periodicParamBAV_def]
    change C ^ 2 * D ^ 2 ≤ (1 - r) ^ 2 * (1 + (r / (1 - r)) * C ^ 2) ^ 2
    field_simp [h1r]
    have hD2 : D ^ 2 = 1 - r ^ 2 + r ^ 2 * C ^ 2 := by linear_combination hsd - r ^ 2 * hsc
    rw [hD2]
    nlinarith [sq_nonneg (1 - r), sq_nonneg (jacobiSn r (periodicBetaAV m * x))]
  have hq2 : (s * periodicAmpAV m * r * C * D / (1 + periodicParamBAV m * C ^ 2)) ^ 2 <
      (1 / 3) ^ 2 := by
    rw [div_pow, div_lt_iff₀ (sq_pos_of_ne_zero hden)]
    have hamp2 : (s * periodicAmpAV m * r) ^ 2 =
        8 * r / (9 * (1 - r) ^ 2 * (1 + r ^ 2 + 6 * r)) := by
      rw [periodicAmpAV_def]
      change (s * ((2 * √2) / (3 * √r * (1 - r) * √(1 + m + 6 * r))) * r) ^ 2 = _
      have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      rw [mul_pow, mul_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        hs2, hsqr, hsqQ, hsq2]
      field_simp [hr0.ne', h1r, (by positivity : 1 + r ^ 2 + 6 * r ≠ 0)]
      ring
    have hamp_nonneg : 0 ≤ (s * periodicAmpAV m * r) ^ 2 := sq_nonneg _
    have hbound : (s * periodicAmpAV m * r) ^ 2 * (1 - r) ^ 2 < (1 / 3) ^ 2 := by
      rw [hamp2]
      have hposQ : 0 < 1 + r ^ 2 + 6 * r := by positivity
      field_simp [h1r]
      nlinarith [sq_nonneg (1 - r)]
    calc (s * periodicAmpAV m * r * C * D) ^ 2
        = (s * periodicAmpAV m * r) ^ 2 * (C ^ 2 * D ^ 2) := by ring
      _ ≤ (s * periodicAmpAV m * r) ^ 2 * ((1 - r) ^ 2 * (1 + periodicParamBAV m * C ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hCD hamp_nonneg
      _ = ((s * periodicAmpAV m * r) ^ 2 * (1 - r) ^ 2) * (1 + periodicParamBAV m * C ^ 2) ^ 2 := by
          ring
      _ < (1 / 3) ^ 2 * (1 + periodicParamBAV m * C ^ 2) ^ 2 :=
          mul_lt_mul_of_pos_right hbound (sq_pos_of_ne_zero hden)
  rw [periodicSolAVPos_def]
  nlinarith

/-- Strict negativity $\phi < 0$ of `periodicSolAVNeg` for $0 < m < 1$ and $s \in \{1, -1\}$. -/
theorem periodicSolAVNeg_neg {m s x : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) : periodicSolAVNeg m s x < 0 := by
  rw [periodicSolAVNeg_def]
  linarith [periodicSolAVPos_pos (x := x) hm0 hm1 hs]

/-- `periodicSolAVPos` solves Eq. `(8)` at $\mu = 2/9$ for $0 < m < 1$ and $s \in \{1, -1\}$. -/
theorem isPeriodicSmoothFieldEqSolution_periodicSolAVPos {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    IsPeriodicSmoothFieldEqSolution (2 / 9) (periodicSolAVPos m s) := by
  set r := √m
  have hr0 : 0 < r := Real.sqrt_pos.mpr hm0
  have hr1 : r < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hm1)
  have hr2 : r ^ 2 = m := Real.sq_sqrt hm0.le
  obtain ⟨g', g'', hg1, hg2, hode⟩ := jacobiCn_mul_dn_div_cubicODE hr0 hr1
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1r : 1 - r ≠ 0 := by linarith
  have hsqr : √r ^ 2 = r := Real.sq_sqrt hr0.le
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsqQ : √(1 + m + 6 * r) ^ 2 = 1 + r ^ 2 + 6 * r := by
    rw [Real.sq_sqrt (by positivity), hr2]
  have hposQ : 1 + r ^ 2 + 6 * r ≠ 0 := by positivity
  have hβ2 : 9 * periodicBetaAV m ^ 2 * (1 + r ^ 2 + 6 * r) = 1 := by
    rw [periodicBetaAV_def]
    change 9 * (1 / (3 * √(1 + m + 6 * r))) ^ 2 * (1 + r ^ 2 + 6 * r) = 1
    rw [div_pow, mul_pow, hsqQ]
    field_simp
    ring
  have hβ3 : periodicBetaAV m ^ 2 * (8 * r / (1 - r) ^ 2) =
      (-s * periodicAmpAV m * r) ^ 2 := by
    rw [periodicBetaAV_def, periodicAmpAV_def]
    change (1 / (3 * √(1 + m + 6 * r))) ^ 2 * (8 * r / (1 - r) ^ 2) =
      (-s * ((2 * √2) / (3 * √r * (1 - r) * √(1 + m + 6 * r))) * r) ^ 2
    rw [div_pow, mul_pow, mul_pow, mul_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      neg_sq, hs2, hsqr, hsqQ, hsq2]
    field_simp [hr0.ne', h1r, hposQ]
    ring
  have hsol := isPeriodicSmoothFieldEqSolution_affine_of_cubicODE hg1 hg2 hode hβ2 hβ3
  convert hsol using 2 with x
  rw [periodicSolAVPos_def, periodicParamBAV_def]
  ring

/-- `periodicSolAVPos` solves Eq. `(7)` at $\mu = 2/9$. -/
theorem isPeriodicFieldEqSolution_periodicSolAVPos {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    IsPeriodicFieldEqSolution (2 / 9) (periodicSolAVPos m s) :=
  (isPeriodicSmoothFieldEqSolution_periodicSolAVPos hm0 hm1 hs).isPeriodicFieldEqSolution_of_nonneg
    fun _ ↦ (periodicSolAVPos_pos hm0 hm1 hs).le

/-- `periodicSolAVNeg` solves Eq. `(7)` at $\mu = 2/9$. -/
theorem isPeriodicFieldEqSolution_periodicSolAVNeg {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    IsPeriodicFieldEqSolution (2 / 9) (periodicSolAVNeg m s) :=
  (isPeriodicFieldEqSolution_periodicSolAVPos hm0 hm1 hs).neg

/-- Half-period reflection symmetry of `periodicSolAVPos` about $\phi = 1/3$ at shift
$2K(\sqrt{m})/\beta$. -/
theorem periodicSolAVPos_add_half_period {m s x : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    periodicSolAVPos m s (x + 2 * legendreK √m / periodicBetaAV m) =
      2 / 3 - periodicSolAVPos m s x := by
  have hk2 : √m ^ 2 < 1 := by rwa [Real.sq_sqrt hm0.le]
  have hβ : periodicBetaAV m ≠ 0 := by rw [periodicBetaAV_def]; positivity
  simp only [periodicSolAVPos_def]
  have harg : periodicBetaAV m * (x + 2 * legendreK √m / periodicBetaAV m) =
      periodicBetaAV m * x + 2 * legendreK √m := by field_simp [hβ]
  rw [harg, jacobiCn_antiperiodic hk2, jacobiDn_periodic hk2]
  ring

/-- `periodicSolAVPos` is periodic with period $4K(\sqrt{m})/\beta$. -/
theorem periodic_periodicSolAVPos {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    Function.Periodic (periodicSolAVPos m s) (4 * legendreK √m / periodicBetaAV m) := by
  intro x
  have hsplit : x + 4 * legendreK √m / periodicBetaAV m =
      (x + 2 * legendreK √m / periodicBetaAV m) + 2 * legendreK √m / periodicBetaAV m := by ring
  rw [hsplit, periodicSolAVPos_add_half_period hm0 hm1, periodicSolAVPos_add_half_period hm0 hm1]
  ring

/-- `periodicSolAVNeg` is periodic with period $4K(\sqrt{m})/\beta$. -/
theorem periodic_periodicSolAVNeg {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    Function.Periodic (periodicSolAVNeg m s) (4 * legendreK √m / periodicBetaAV m) := by
  intro x
  simp only [periodicSolAVNeg_def, periodic_periodicSolAVPos hm0 hm1 x]

/-- For $0 < m < 1$ and $s \in \{1, -1\}$, no real shift $\Delta \in \mathbb{R}$ satisfies
line 938's condition $\mathrm{sn}(\sqrt{m}\,\Delta, 1/m) = s\,m^{1/4}$: by Eq. `(A23a)`,
$|\mathrm{sn}(\sqrt{m}\,\Delta, 1/\sqrt{m})| = \sqrt{m}|\mathrm{sn}(\Delta, \sqrt{m})| \le
\sqrt{m} < m^{1/4}$. Hence the shift $\Delta$ in Eqs. `(A20)`–`(A22)` must be complex. -/
theorem periodicAV_not_exists_real_delta {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    ¬ ∃ Δ : ℝ, jacobiSnExt (1 / √m) (√m * Δ) = s * m ^ ((1 : ℝ) / 4) := by
  rintro ⟨Δ, hΔ⟩
  have hr0 : 0 < √m := Real.sqrt_pos.mpr hm0
  have hr1 : √m < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hm1)
  have hr2 : √m ^ 2 = m := Real.sq_sqrt hm0.le
  have hsqr : √(√m) ^ 2 = √m := Real.sq_sqrt hr0.le
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hm4 : m ^ ((1 : ℝ) / 4) = √(√m) := by
    have h1 : √m = m ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow m
    rw [Real.sqrt_eq_rpow, h1, ← Real.rpow_mul hm0.le]; norm_num
  have hrec := periodicSqrt_mul_jacobiSn (y := Δ) hm0 hm1
  rw [hΔ, hm4] at hrec
  have hsq : (√m * jacobiSn √m Δ) ^ 2 = (s * √(√m)) ^ 2 := congrArg (· ^ 2) hrec
  rw [mul_pow, hr2, mul_pow, hs2, hsqr, one_mul] at hsq
  have hsn2 : jacobiSn √m Δ ^ 2 ≤ 1 := by
    nlinarith [jacobiSn_sq_add_jacobiCn_sq √m Δ, sq_nonneg (jacobiCn √m Δ)]
  have hm_lt_r : m < √m := by nlinarith
  nlinarith

/-- Imaginary half-shift $v_0(m) = F(\arcsin(1/\sqrt{1+\sqrt{m}}), \sqrt{1-m}) > 0$
for the complex shift $\Delta$ of Solution AV ($0 < m < 1$). -/
@[expose] def periodicImagShiftAV (m : ℝ) : ℝ :=
  legendreF (Real.arcsin (1 / √(1 + √m))) (√(1 - m))

theorem periodicImagShiftAV_def (m : ℝ) :
    periodicImagShiftAV m = legendreF (Real.arcsin (1 / √(1 + √m))) (√(1 - m)) := rfl

/-- Complex shift $\Delta(m, s) = s\,(K(\sqrt{m}) + i v_0(m)) \in \mathbb{C} \setminus
\mathbb{R}$ solving $\mathrm{sn}(\sqrt{m}\,\Delta, 1/\sqrt{m}) = s\,m^{1/4}$ (line 938). -/
@[expose] def periodicDeltaAV (m s : ℝ) : ℂ :=
  (s : ℂ) * ((legendreK √m : ℂ) + Complex.I * (periodicImagShiftAV m : ℂ))

theorem periodicDeltaAV_def (m s : ℝ) :
    periodicDeltaAV m s =
      (s : ℂ) * ((legendreK √m : ℂ) + Complex.I * (periodicImagShiftAV m : ℂ)) := rfl

/-- Positivity of the imaginary shift $v_0(m) > 0$ for $0 < m < 1$. -/
theorem periodicImagShiftAV_pos {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    0 < periodicImagShiftAV m := by
  have hk' : √(1 - m) ^ 2 < 1 := by rw [Real.sq_sqrt (by linarith)]; linarith
  have harg : 0 < 1 / √(1 + √m) := by
    have : 0 < √(1 + √m) := Real.sqrt_pos.mpr (by positivity)
    positivity
  rw [periodicImagShiftAV_def]
  exact legendreF_pos hk' (Real.arcsin_pos.mpr harg)

/-- The shift $\Delta(m, s)$ is strictly non-real for $0 < m < 1$ and $s \in \{1, -1\}$. -/
theorem periodicDeltaAV_not_real {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) : (periodicDeltaAV m s).im ≠ 0 := by
  have hv := (periodicImagShiftAV_pos hm0 hm1).ne'
  rcases hs with rfl | rfl <;> simpa [periodicDeltaAV_def] using hv

private lemma jacobi_periodicImagShiftAV {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    jacobiSn (√(1 - m)) (periodicImagShiftAV m) = 1 / √(1 + √m) ∧
      jacobiCn (√(1 - m)) (periodicImagShiftAV m) = √(√m) / √(1 + √m) ∧
      jacobiDn (√(1 - m)) (periodicImagShiftAV m) = √(√m) := by
  set r := √m
  have hr0 : 0 < r := Real.sqrt_pos.mpr hm0
  have hr2 : r ^ 2 = m := Real.sq_sqrt hm0.le
  set k' := √(1 - m)
  have hk'2 : k' ^ 2 = 1 - m := Real.sq_sqrt (by linarith)
  have hk' : k' ^ 2 < 1 := by linarith
  have h1r_pos : 0 < 1 + r := by positivity
  have hsq1r : √(1 + r) ^ 2 = 1 + r := Real.sq_sqrt h1r_pos.le
  have hsq1r_gt : 1 < √(1 + r) := by nlinarith [Real.sqrt_nonneg (1 + r), hsq1r]
  set a : ℝ := 1 / √(1 + r)
  have ha_pos : 0 < a := by positivity
  have ha_lt : a < 1 := (div_lt_one (by positivity)).mpr hsq1r_gt
  have ham : jacobiAm k' (periodicImagShiftAV m) = Real.arcsin a := by
    rw [periodicImagShiftAV_def]; exact jacobiAm_legendreF hk' (Real.arcsin a)
  have hsn : jacobiSn k' (periodicImagShiftAV m) = a := by
    rw [jacobiSn_def, ham, Real.sin_arcsin (by linarith) (by linarith)]
  have hcn : jacobiCn k' (periodicImagShiftAV m) = √r / √(1 + r) := by
    rw [jacobiCn_def, ham, Real.cos_arcsin]
    have hsub : 1 - a ^ 2 = r / (1 + r) := by
      dsimp only [a]; rw [div_pow, one_pow, hsq1r]; field_simp [h1r_pos.ne']; ring
    rw [hsub, Real.sqrt_div hr0.le (1 + r)]
  have hdn : jacobiDn k' (periodicImagShiftAV m) = √r := by
    rw [jacobiDn_def, hsn, hk'2]
    have hsub : 1 - (1 - m) * a ^ 2 = r := by
      dsimp only [a]; rw [div_pow, one_pow, hsq1r, ← hr2]; field_simp [h1r_pos.ne']; ring
    rw [hsub]
  exact ⟨hsn, hcn, hdn⟩

/-- Value $\mathrm{sn}(\Delta, \sqrt{m}) = s / m^{1/4}$ at $\Delta(m, s)$. -/
theorem complexJacobiSn_periodicDeltaAV {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    complexJacobiSn √m (periodicDeltaAV m s) = ((s / √(√m) : ℝ) : ℂ) := by
  have hk : √m ^ 2 < 1 := by rw [Real.sq_sqrt hm0.le]; exact hm1
  have hk'2 : √(1 - m) ^ 2 < 1 := by rw [Real.sq_sqrt (by linarith)]; linarith
  obtain ⟨_, _, hdn1⟩ := jacobi_periodicImagShiftAV hm0 hm1
  set z₀ : ℂ := (legendreK √m : ℂ) + Complex.I * (periodicImagShiftAV m : ℂ)
  have h0 : complexJacobiSn √m z₀ = ((1 / √(√m) : ℝ) : ℂ) := by
    have h := complexJacobiSn_legendreK_add_I hk (periodicImagShiftAV m)
    rw [Real.sq_sqrt hm0.le, jacobiDnExt_of_sq_lt_one hk'2, hdn1] at h
    exact h
  rcases hs with rfl | rfl
  · simp [periodicDeltaAV_def, z₀, h0]
  · have hm_eq : periodicDeltaAV m (-1) = -z₀ := by simp [periodicDeltaAV_def, z₀]
    rw [hm_eq, complexJacobiSn_neg, h0]; push_cast; ring

/-- Complex defining equation line 938: $\mathrm{sn}(\sqrt{m}\,\Delta, 1/\sqrt{m}) = s\,m^{1/4}$
at $\Delta = \Delta(m, s)$. -/
theorem complexJacobiSnExt_periodicDeltaAV {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    complexJacobiSnExt (1 / √m) ((√m : ℂ) * periodicDeltaAV m s) =
      ((s * m ^ ((1 : ℝ) / 4) : ℝ) : ℂ) := by
  have hr0 : 0 < √m := Real.sqrt_pos.mpr hm0
  have hsqr : √(√m) ^ 2 = √m := Real.sq_sqrt hr0.le
  have hsqr_ne : √(√m) ≠ 0 := by positivity
  have hm4 : m ^ ((1 : ℝ) / 4) = √(√m) := by
    have h1 : √m = m ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow m
    rw [Real.sqrt_eq_rpow, h1, ← Real.rpow_mul hm0.le]; norm_num
  rw [← periodicSqrt_mul_complexJacobiSn hm0 hm1, complexJacobiSn_periodicDeltaAV hm0 hm1 hs,
    hm4, ← Complex.ofReal_mul]
  congr 1
  have hq : √m / √(√m) = √(√m) := (div_eq_iff hsqr_ne).mpr (Real.mul_self_sqrt hr0.le).symm
  calc √m * (s / √(√m)) = s * (√m / √(√m)) := by ring
    _ = s * √(√m) := by rw [hq]

/-- Value $\mathrm{dn}(\Delta, \sqrt{m}) = \sqrt{1 - \sqrt{m}}$ at $\Delta(m, s)$. -/
theorem complexJacobiDn_periodicDeltaAV {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    complexJacobiDn √m (periodicDeltaAV m s) = ((√(1 - √m) : ℝ) : ℂ) := by
  have hr0 : 0 < √m := Real.sqrt_pos.mpr hm0
  have hr1 : √m < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hm1)
  have hr2 : √m ^ 2 = m := Real.sq_sqrt hm0.le
  have hk : √m ^ 2 < 1 := by linarith
  have hk'2 : √(1 - m) ^ 2 < 1 := by rw [Real.sq_sqrt (by linarith)]; linarith
  obtain ⟨_, hcn1, hdn1⟩ := jacobi_periodicImagShiftAV hm0 hm1
  set z₀ : ℂ := (legendreK √m : ℂ) + Complex.I * (periodicImagShiftAV m : ℂ)
  have h0 : complexJacobiDn √m z₀ = ((√(1 - √m) : ℝ) : ℂ) := by
    have h := complexJacobiDn_legendreK_add_I hk (periodicImagShiftAV m)
    rw [hr2, jacobiCnExt_of_sq_lt_one hk'2, jacobiDnExt_of_sq_lt_one hk'2, hcn1, hdn1] at h
    rw [h]; congr 1
    have hsplit_m : 1 - m = (1 - √m) * (1 + √m) := by nlinarith [hr2]
    have hsqd : √(1 - m) = √(1 - √m) * √(1 + √m) := by
      rw [hsplit_m, Real.sqrt_mul (by linarith)]
    have hsq1r : √(1 + √m) ≠ 0 := by positivity
    have hsqr : √(√m) ≠ 0 := by positivity
    rw [hsqd]; field_simp [hsq1r, hsqr]
  rcases hs with rfl | rfl
  · simp [periodicDeltaAV_def, z₀, h0]
  · have hm_eq : periodicDeltaAV m (-1) = -z₀ := by simp [periodicDeltaAV_def, z₀]
    rw [hm_eq, complexJacobiDn_neg, h0]

/-- Superposition difference $\mathrm{sn}(y + \Delta, \sqrt{m}) - \mathrm{sn}(y - \Delta,
\sqrt{m})$ at the complex shift $\Delta = \Delta(m, s)$: imaginary parts cancel identically. -/
theorem complexJacobiSn_sub_periodicDeltaAV {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) (y : ℝ) :
    complexJacobiSn √m ((y : ℂ) + periodicDeltaAV m s) -
      complexJacobiSn √m ((y : ℂ) - periodicDeltaAV m s) =
      ((s * (2 * jacobiCn √m y * jacobiDn √m y /
        (√(√m) * (1 - √m) * (1 + periodicParamBAV m * jacobiCn √m y ^ 2))) : ℝ) : ℂ) := by
  have hr0 : 0 < √m := Real.sqrt_pos.mpr hm0
  have hr1 : √m < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hm1)
  have hr2 : √m ^ 2 = m := Real.sq_sqrt hm0.le
  have hk : √m ^ 2 < 1 := by linarith
  have hk'2 : √(1 - m) ^ 2 < 1 := by rw [Real.sq_sqrt (by linarith)]; linarith
  obtain ⟨hsn1, hcn1, hdn1⟩ := jacobi_periodicImagShiftAV hm0 hm1
  set z₀ : ℂ := (legendreK √m : ℂ) + Complex.I * (periodicImagShiftAV m : ℂ)
  have h0 :
      complexJacobiSn √m ((y : ℂ) + z₀) - complexJacobiSn √m ((y : ℂ) - z₀) =
        ((2 * jacobiCn √m y * jacobiDn √m y /
          (√(√m) * (1 - √m) * (1 + periodicParamBAV m * jacobiCn √m y ^ 2)) : ℝ) : ℂ) := by
    have hcn_ne : jacobiCnExt (√(1 - √m ^ 2)) (periodicImagShiftAV m) ≠ 0 := by
      rw [hr2, jacobiCnExt_of_sq_lt_one hk'2, hcn1]
      positivity
    have hgen := complexJacobiSn_add_legendreK_add_I_sub hk y (periodicImagShiftAV m) hcn_ne
    dsimp only at hgen
    rw [hr2, jacobiSnExt_of_sq_lt_one hk'2, jacobiCnExt_of_sq_lt_one hk'2,
      jacobiDnExt_of_sq_lt_one hk'2, hsn1, hcn1, hdn1] at hgen
    rw [hgen]; congr 1
    set cy := jacobiCn √m y; set dy := jacobiDn √m y; set sy := jacobiSn √m y
    have hdy_pos : 0 < dy := jacobiDn_pos hk y
    have hdy2 : dy ^ 2 = 1 - √m ^ 2 * sy ^ 2 := jacobiDn_sq hk.le y
    have hsc : sy ^ 2 + cy ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq √m y
    have hdy2_c : dy ^ 2 = 1 - √m ^ 2 + √m ^ 2 * cy ^ 2 := by
      linear_combination hdy2 - √m ^ 2 * hsc
    have hsqr : √(√m) ^ 2 = √m := Real.sq_sqrt hr0.le
    have hsq1r : √(1 + √m) ^ 2 = 1 + √m := Real.sq_sqrt (by positivity)
    have h1r : 1 - √m ≠ 0 := by linarith
    have h1pr : 1 + √m ≠ 0 := by positivity
    have hsqr_ne : √(√m) ≠ 0 := by positivity
    have hB_nonneg : 0 ≤ periodicParamBAV m := by rw [periodicParamBAV_def]; positivity
    have h1Bc : 1 + periodicParamBAV m * cy ^ 2 ≠ 0 := by positivity
    have hden_alg : ∀ (r cy' dy' : ℝ), dy' ≠ 0 → 1 - r ≠ 0 → 1 + r ≠ 0 →
        dy' ^ 2 = 1 - r ^ 2 + r ^ 2 * cy' ^ 2 →
        r / (1 + r) + r ^ 2 * (cy' ^ 2 / dy' ^ 2) * (1 / (1 + r)) =
          r * (1 - r) * (1 + (r / (1 - r)) * cy' ^ 2) / dy' ^ 2 := by
      intro r cy' dy' hdy' h1r' h1pr' hdy2'
      field_simp [hdy', h1r', h1pr']
      rw [hdy2']; ring
    have hden_eq : (√(√m) / √(1 + √m)) ^ 2 +
          m * (cy / dy) ^ 2 * (1 / √(1 + √m)) ^ 2 =
        √m * (1 - √m) * (1 + periodicParamBAV m * cy ^ 2) / dy ^ 2 := by
      rw [periodicParamBAV_def, div_pow, div_pow, div_pow, one_pow, hsqr, hsq1r]
      calc √m / (1 + √m) + m * (cy ^ 2 / dy ^ 2) * (1 / (1 + √m))
          = √m / (1 + √m) + √m ^ 2 * (cy ^ 2 / dy ^ 2) * (1 / (1 + √m)) := by rw [hr2]
        _ = _ := hden_alg √m cy dy hdy_pos.ne' h1r h1pr hdy2_c
    rw [hden_eq]
    have h_alg : ∀ (cy' dy' q r m1 B' : ℝ), dy' ≠ 0 → q ≠ 0 → m1 ≠ 0 →
        1 + B' * cy' ^ 2 ≠ 0 → q ^ 2 = r →
        2 * (cy' / dy') * q / (r * m1 * (1 + B' * cy' ^ 2) / dy' ^ 2) =
          2 * cy' * dy' / (q * m1 * (1 + B' * cy' ^ 2)) := by
      intro cy' dy' q r m1 B' hdy' hq hm1' hB' hq2
      subst r
      field_simp [hdy', hq, hm1', hB']
    exact h_alg cy dy √(√m) √m (1 - √m) (periodicParamBAV m)
      hdy_pos.ne' hsqr_ne h1r h1Bc hsqr
  rcases hs with rfl | rfl
  · simp [periodicDeltaAV_def, z₀, h0]
  · have hm_eq : periodicDeltaAV m (-1) = -z₀ := by simp [periodicDeltaAV_def, z₀]
    rw [hm_eq, sub_neg_eq_add, ← sub_eq_add_neg,
      ← neg_sub (complexJacobiSn √m ((y : ℂ) + z₀)), h0]
    push_cast; ring

/-- Complex Jacobi difference identity Eq. `(A19)` at $\Delta = \Delta(m, s)$ for $0 < m < 1$,
$s \in \{1, -1\}$, and $y \in \mathbb{R}$. -/
theorem periodicComplexJacobiSn_sub_jacobiSn {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) (y : ℝ) :
    let Δ := periodicDeltaAV m s
    let B : ℂ := (m : ℂ) * complexJacobiSn √m Δ ^ 2 / complexJacobiDn √m Δ ^ 2
    complexJacobiSn √m ((y : ℂ) + Δ) - complexJacobiSn √m ((y : ℂ) - Δ) =
      (2 * complexJacobiCn √m (y : ℂ) * complexJacobiDn √m (y : ℂ) * complexJacobiSn √m Δ) /
        (complexJacobiDn √m Δ ^ 2 * (1 + B * complexJacobiCn √m (y : ℂ) ^ 2)) := by
  intro Δ B
  have hr0 : 0 < √m := Real.sqrt_pos.mpr hm0
  have hr1 : √m < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hm1)
  have hr2 : √m ^ 2 = m := Real.sq_sqrt hm0.le
  have hk : √m ^ 2 < 1 := by linarith
  have h1r : 1 - √m ≠ 0 := by linarith
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hdn_sq : complexJacobiDn √m Δ ^ 2 = ((1 - √m : ℝ) : ℂ) := by
    rw [complexJacobiDn_periodicDeltaAV hm0 hm1 hs, ← Complex.ofReal_pow,
      Real.sq_sqrt (by linarith)]
  have hB_eq : B = (periodicParamBAV m : ℂ) := by
    dsimp only [B, Δ]
    rw [complexJacobiSn_periodicDeltaAV hm0 hm1 hs, hdn_sq, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, ← Complex.ofReal_div]
    congr 1
    have hsqr : √(√m) ^ 2 = √m := Real.sq_sqrt hr0.le
    rw [div_pow, hs2, one_div, hsqr, periodicParamBAV_def]
    field_simp [hr0.ne', h1r]
    exact hr2.symm
  have hreal :
      s * (2 * jacobiCn √m y * jacobiDn √m y /
        (√(√m) * (1 - √m) * (1 + periodicParamBAV m * jacobiCn √m y ^ 2))) =
        2 * jacobiCn √m y * jacobiDn √m y * (s / √(√m)) /
          ((1 - √m) * (1 + periodicParamBAV m * jacobiCn √m y ^ 2)) := by
    have hsqr_ne : √(√m) ≠ 0 := by positivity
    have hB : 0 ≤ periodicParamBAV m := by rw [periodicParamBAV_def]; positivity
    have hden : 1 + periodicParamBAV m * jacobiCn √m y ^ 2 ≠ 0 := by positivity
    field_simp [hsqr_ne, h1r, hden]
  rw [complexJacobiSn_sub_periodicDeltaAV hm0 hm1 hs y, complexJacobiCn_ofReal hk,
    complexJacobiDn_ofReal hk, complexJacobiSn_periodicDeltaAV hm0 hm1 hs, hdn_sq, hB_eq]
  simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_ofNat] using congrArg Complex.ofReal hreal

/-- Superposed periodic kink–antikink representation Eqs. `(A20)`–`(A21)` of `periodicSolAVPos`
for all $0 < m < 1$, $s \in \{1, -1\}$, and $x \in \mathbb{R}$ via the complex shift
$\Delta(m, s) = s(K(\sqrt{m}) + i v_0(m))$. -/
theorem periodicSolAVPos_eq_sub_complexJacobiSn {m s x : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    (periodicSolAVPos m s x : ℂ) =
      (1 / 3 : ℂ) - ((√(2 * m) / (3 * √(1 + m + 6 * √m)) : ℝ) : ℂ) *
        (complexJacobiSn √m ((periodicBetaAV m * x : ℝ) + periodicDeltaAV m s) -
          complexJacobiSn √m ((periodicBetaAV m * x : ℝ) - periodicDeltaAV m s)) := by
  have hr0 : 0 < √m := Real.sqrt_pos.mpr hm0
  have hr1 : √m < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hm1)
  have hr2 : √m ^ 2 = m := Real.sq_sqrt hm0.le
  have h1r : 1 - √m ≠ 0 := by linarith
  have hsqr_ne : √(√m) ≠ 0 := by positivity
  have hQ_ne : √(1 + m + 6 * √m) ≠ 0 := by positivity
  have hB : 0 ≤ periodicParamBAV m := by rw [periodicParamBAV_def]; positivity
  have hden_ne : 1 + periodicParamBAV m * jacobiCn √m (periodicBetaAV m * x) ^ 2 ≠ 0 := by
    positivity
  have hsqrt2m : √(2 * m) = √2 * √m := by
    rw [← hr2, Real.sqrt_mul zero_le_two, Real.sqrt_sq hr0.le]
  rw [complexJacobiSn_sub_periodicDeltaAV hm0 hm1 hs (periodicBetaAV m * x), ← Complex.ofReal_mul]
  have hreal : periodicSolAVPos m s x = 1 / 3 -
      (√(2 * m) / (3 * √(1 + m + 6 * √m))) *
        (s * (2 * jacobiCn √m (periodicBetaAV m * x) * jacobiDn √m (periodicBetaAV m * x) /
          (√(√m) * (1 - √m) *
            (1 + periodicParamBAV m * jacobiCn √m (periodicBetaAV m * x) ^ 2)))) := by
    rw [periodicSolAVPos_def, periodicAmpAV_def, hsqrt2m]
    field_simp [h1r, hsqr_ne, hQ_ne, hden_ne]
  rw [hreal]; push_cast; ring

/-- Superposed periodic kink–antikink representation Eq. `(A22)` of `periodicSolAVNeg`
for all $0 < m < 1$, $s \in \{1, -1\}$, and $x \in \mathbb{R}$. -/
theorem periodicSolAVNeg_eq_sub_complexJacobiSn {m s x : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    (periodicSolAVNeg m s x : ℂ) =
      -(1 / 3 : ℂ) + ((√(2 * m) / (3 * √(1 + m + 6 * √m)) : ℝ) : ℂ) *
        (complexJacobiSn √m ((periodicBetaAV m * x : ℝ) + periodicDeltaAV m s) -
          complexJacobiSn √m ((periodicBetaAV m * x : ℝ) - periodicDeltaAV m s)) := by
  rw [periodicSolAVNeg_def, Complex.ofReal_neg,
    periodicSolAVPos_eq_sub_complexJacobiSn hm0 hm1 hs]
  ring

/-- Counterexample showing that the paper's printed relation
$\beta^2 A^2 = 9\sqrt{m}/(1-\sqrt{m})^2$ in Eq. `(A18)` (line 912) fails Eq. `(8)`: at $m = 1/4$,
no pair $(A, \beta) \in \mathbb{R}^2$ satisfying Eq. `(A18)` yields a solution of Eq. `(8)`. -/
theorem periodicSolAV_eqA18_counterexample (A β : ℝ)
    (hβ2 : β ^ 2 = 1 / (9 * (1 + (1 / 4 : ℝ) + 6 * √(1 / 4 : ℝ))))
    (hA2 : β ^ 2 * A ^ 2 = 9 * √(1 / 4 : ℝ) / (1 - √(1 / 4 : ℝ)) ^ 2) :
    ¬ IsPeriodicSmoothFieldEqSolution (2 / 9) (fun x ↦
      1 / 3 - A * √(1 / 4 : ℝ) * jacobiCn √(1 / 4 : ℝ) (β * x) *
        jacobiDn √(1 / 4 : ℝ) (β * x) /
          (1 + periodicParamBAV (1 / 4 : ℝ) * jacobiCn √(1 / 4 : ℝ) (β * x) ^ 2)) := by
  intro hsol
  have hsqrt : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hB : periodicParamBAV (1 / 4 : ℝ) = 1 := by
    rw [periodicParamBAV_def, hsqrt]
    norm_num
  have hβ2_val : β ^ 2 = 4 / 153 := by
    rw [hβ2, hsqrt]
    norm_num
  have hA2_val : A ^ 2 = 1377 / 2 := by
    rw [hsqrt, hβ2_val] at hA2
    linarith
  have hk : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  set ϕ : ℝ → ℝ := fun x ↦
    1 / 3 - A * (1 / 2) * jacobiCn (1 / 2) (β * x) * jacobiDn (1 / 2) (β * x) /
      (1 + jacobiCn (1 / 2) (β * x) ^ 2)
  have hϕ_eq : (fun x ↦ 1 / 3 - A * √(1 / 4 : ℝ) * jacobiCn √(1 / 4 : ℝ) (β * x) *
      jacobiDn √(1 / 4 : ℝ) (β * x) /
        (1 + periodicParamBAV (1 / 4 : ℝ) * jacobiCn √(1 / 4 : ℝ) (β * x) ^ 2)) = ϕ := by
    ext x
    simp only [ϕ, hsqrt, hB, one_mul]
  have hsol' : IsPeriodicSmoothFieldEqSolution (2 / 9) ϕ := hϕ_eq ▸ hsol
  let ϕ' : ℝ → ℝ := fun x ↦
    -(A * (1 / 2) * β) *
      (((-jacobiSn (1 / 2) (β * x) * jacobiDn (1 / 2) (β * x)) * jacobiDn (1 / 2) (β * x) +
          jacobiCn (1 / 2) (β * x) *
            (-(1 / 2) ^ 2 * jacobiSn (1 / 2) (β * x) * jacobiCn (1 / 2) (β * x))) *
        (1 + jacobiCn (1 / 2) (β * x) ^ 2) -
        (jacobiCn (1 / 2) (β * x) * jacobiDn (1 / 2) (β * x)) *
          (2 * jacobiCn (1 / 2) (β * x) * (-jacobiSn (1 / 2) (β * x) * jacobiDn (1 / 2) (β * x)))) /
      (1 + jacobiCn (1 / 2) (β * x) ^ 2) ^ 2
  have hderiv1 : deriv ϕ = ϕ' := by
    ext x
    have hden : 1 + jacobiCn (1 / 2) (β * x) ^ 2 ≠ 0 := by positivity
    have hlin : HasDerivAt (fun t : ℝ ↦ β * t) β x := by simpa using (hasDerivAt_id x).const_mul β
    have hc : HasDerivAt (fun t ↦ jacobiCn (1 / 2) (β * t))
        (-jacobiSn (1 / 2) (β * x) * jacobiDn (1 / 2) (β * x) * β) x :=
      (hasDerivAt_jacobiCn hk (β * x)).comp x hlin
    have hd : HasDerivAt (fun t ↦ jacobiDn (1 / 2) (β * t))
        (-(1 / 2) ^ 2 * jacobiSn (1 / 2) (β * x) * jacobiCn (1 / 2) (β * x) * β) x :=
      (hasDerivAt_jacobiDn hk (β * x)).comp x hlin
    have hnum := ((hc.fun_mul hd).const_mul (A * (1 / 2)))
    have hden_d := ((hc.fun_pow 2).const_add 1)
    have hq : HasDerivAt ϕ (ϕ' x) x := by
      convert (hnum.fun_div hden_d hden).const_sub (1 / 3) using 1
      · ext y
        simp only [ϕ]
        ring
      · dsimp [ϕ']
        ring
    rw [hq.deriv]
  have h2 := (hsol' 0).2
  rw [hderiv1] at h2
  have hden0 : 1 + jacobiCn (1 / 2) (β * 0) ^ 2 ≠ 0 := by positivity
  have hlin0 : HasDerivAt (fun t : ℝ ↦ β * t) β 0 := by simpa using (hasDerivAt_id 0).const_mul β
  have hs0 : HasDerivAt (fun t ↦ jacobiSn (1 / 2) (β * t))
      (jacobiCn (1 / 2) (β * 0) * jacobiDn (1 / 2) (β * 0) * β) 0 :=
    (hasDerivAt_jacobiSn hk (β * 0)).comp 0 hlin0
  have hc0 : HasDerivAt (fun t ↦ jacobiCn (1 / 2) (β * t))
      (-jacobiSn (1 / 2) (β * 0) * jacobiDn (1 / 2) (β * 0) * β) 0 :=
    (hasDerivAt_jacobiCn hk (β * 0)).comp 0 hlin0
  have hd0 : HasDerivAt (fun t ↦ jacobiDn (1 / 2) (β * t))
      (-(1 / 2) ^ 2 * jacobiSn (1 / 2) (β * 0) * jacobiCn (1 / 2) (β * 0) * β) 0 :=
    (hasDerivAt_jacobiDn hk (β * 0)).comp 0 hlin0
  have hnum2 : HasDerivAt
      (fun x ↦ -(A * (1 / 2) * β) *
        (((-jacobiSn (1 / 2) (β * x) * jacobiDn (1 / 2) (β * x)) * jacobiDn (1 / 2) (β * x) +
            jacobiCn (1 / 2) (β * x) *
              (-(1 / 2) ^ 2 * jacobiSn (1 / 2) (β * x) * jacobiCn (1 / 2) (β * x))) *
          (1 + jacobiCn (1 / 2) (β * x) ^ 2) -
          (jacobiCn (1 / 2) (β * x) * jacobiDn (1 / 2) (β * x)) *
            (2 * jacobiCn (1 / 2) (β * x) *
              (-jacobiSn (1 / 2) (β * x) * jacobiDn (1 / 2) (β * x)))))
      (A * β ^ 2 / 4) 0 := by
    have hbig := (((((hs0.fun_neg.fun_mul hd0).fun_mul hd0).fun_add
      ((hc0.fun_mul ((hs0.const_mul (-(1 / 2 : ℝ) ^ 2)).fun_mul hc0)))).fun_mul
        ((hc0.fun_pow 2).const_add 1)).fun_sub
      ((hc0.fun_mul hd0).fun_mul ((hc0.const_mul 2).fun_mul (hs0.fun_neg.fun_mul hd0)))).const_mul
        (-(A * (1 / 2) * β))
    convert hbig using 1
    simp only [mul_zero, jacobiSn_zero, jacobiCn_zero, jacobiDn_zero]
    ring
  have hden2 : HasDerivAt (fun x ↦ (1 + jacobiCn (1 / 2) (β * x) ^ 2) ^ 2) 0 0 := by
    convert ((hc0.fun_pow 2).const_add 1).fun_pow 2 using 1
    simp only [mul_zero, jacobiSn_zero, jacobiCn_zero, jacobiDn_zero]
    ring
  have hq2 := hnum2.fun_div hden2 (pow_ne_zero 2 hden0)
  have hval := h2.unique hq2
  simp only [ϕ, periodicSmoothFieldEqRHS_def, mul_zero, jacobiSn_zero, jacobiCn_zero,
    jacobiDn_zero] at hval
  have hA_ne : A ≠ 0 := by
    intro h0
    rw [h0] at hA2_val
    norm_num at hA2_val
  have heq : A * (A ^ 2 / 64 + β ^ 2 / 16 - 1 / 36) = 0 := by linear_combination -hval
  rcases mul_eq_zero.mp heq with hA0 | hpoly
  · exact hA_ne hA0
  · nlinarith

end Papers.arxiv_2507_19769
