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

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Half-Space Bohr-Type Inequalities for Octonionic Slice Regular Functions

Formalization of the refined and area-improved Bohr-type inequalities for left slice regular
functions mapping the open unit ball $\mathbb{B} \subset \mathbb{O}$ into the real half-space
$\Pi = \{x \in \mathbb{O} : \mathrm{Re}(x) \le 1\}$, together with sharpness proofs via the
Carath\'eodory extremal family `TauCeti.DivisionOctonionReal.sliceHalfSpaceExtremal`.

All proofs use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_01981.bohrEqHalfSpace`,
  `Papers.arxiv_2507_01981.existsUnique_bohrRootHalfSpace`,
  `Papers.arxiv_2507_01981.bohrRadiusHalfSpace`,
  `Papers.arxiv_2507_01981.bohrRadiusHalfSpace_one_one_two`,
  `Papers.arxiv_2507_01981.theorem_1_5_halfSpace_bohr_re`,
  `Papers.arxiv_2507_01981.theorem_1_5_halfSpace_bohr`,
  `Papers.arxiv_2507_01981.theorem_1_5_special_case`,
  `Papers.arxiv_2507_01981.remark_1_3_recovers_theoremF`.
- `Papers.arxiv_2507_01981.cubicHalfSpace`,
  `Papers.arxiv_2507_01981.existsUnique_cubicHalfSpace_root`,
  `Papers.arxiv_2507_01981.bohrRadiusE`,
  `Papers.arxiv_2507_01981.halfSpaceQ`,
  `Papers.arxiv_2507_01981.theorem_1_6_halfSpace_refined`,
  `Papers.arxiv_2507_01981.theorem_1_6_sharp`.
- `Papers.arxiv_2507_01981.halfSpaceG`,
  `Papers.arxiv_2507_01981.bohrFunctionalF_majorant_eq_G`,
  `Papers.arxiv_2507_01981.theorem_1_7_halfSpace_area_of_le`,
  `Papers.arxiv_2507_01981.theorem_1_7_halfSpace_area`,
  `Papers.arxiv_2507_01981.theorem_1_7_sharp`,
  `Papers.arxiv_2507_01981.theorem_1_7_sharp_exists`.

## Source correspondence

Corresponds to `P1-Octonion-Slice_-Aha-Aha-24-06-2025.tex`
(`arXiv:2507.01981v1`), Sections 1 and 3:
- Theorem 1.5 and Remark 1.3 (lines 427--445).
- Theorem 1.6 (`\label{Thm-1.7}`, lines 447--451, proof lines 707--734).
- Theorem 1.7 (`\label{Theom-1.7}`, lines 453--457, proof lines 736--772).

## Formalization Notes

See `Papers/arxiv_2507_01981/HalfSpaceCounterexamples.lean` and
`README.md#formalization-notes`: the verbatim statements require $f(0) \in [0, 1) \cdot 1$
(or $[0, 1] \cdot 1$ for Theorem 1.5) to prevent non-real or negative-real constant terms from
making $\|f(0)\| > \mathrm{Re}(f(0))$.
-/

@[expose] public section

namespace Papers.arxiv_2507_01981

open Filter Metric Set Topology
open TauCeti (DivisionOctonionReal)
open TauCeti.DivisionOctonionReal

private lemma norm_eq_re_of_real_nonneg {c : DivisionOctonionReal}
    (hreal : c = c.fst.re • (1 : DivisionOctonionReal)) (hnn : 0 ≤ c.fst.re) :
    ‖c‖ = c.fst.re := by
  conv_lhs => rw [hreal]
  rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg hnn]

private lemma norm_coeff_le_of_halfSpacePi
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f unitBall) (hre : ∀ x ∈ unitBall, f x ∈ halfSpacePi)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖sliceMaclaurinCoeff f k‖ ≤ 2 * (1 - (f 0).fst.re) := by
  have hre' : ∀ y ∈ Metric.ball (0 : DivisionOctonionReal) 1, (f y).fst.re ≤ 1 := fun y hy ↦
    mem_halfSpacePi_iff.mp (hre y hy)
  simpa [sliceMaclaurinCoeff_zero] using norm_sliceMaclaurinCoeff_le_of_re_le hf hre' hk

private lemma norm_pow_mul_sliceMaclaurinCoeff_halfSpaceExtremal {a : ℝ} (ha : a ≤ 1)
    (x : DivisionOctonionReal) (k : ℕ) :
    ‖pow x (k + 1) * sliceMaclaurinCoeff (sliceHalfSpaceExtremal a) (k + 1)‖ =
      2 * (1 - a) * ‖x‖ ^ (k + 1) := by
  rw [sliceMaclaurinCoeff_sliceHalfSpaceExtremal]
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  rw [norm_mul, DivisionOctonionReal.norm_pow, norm_neg, norm_smul, norm_one, mul_one,
    Real.norm_of_nonneg (by linarith), mul_comm]

private lemma bohrFunctionalE_le_majorant
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f unitBall) (hre : ∀ x ∈ unitBall, f x ∈ halfSpacePi)
    (ha₀_real : f 0 = (f 0).fst.re • (1 : DivisionOctonionReal))
    (ha₀_mem : (f 0).fst.re ∈ Set.Ico (0 : ℝ) 1)
    {x : DivisionOctonionReal} (hx : x ∈ unitBall) :
    let a := (f 0).fst.re
    let r := ‖x‖
    bohrFunctionalE f x ≤
      a + 2 * (1 - a) * (r / (1 - r)) +
        (1 / (1 + a) + r / (1 - r)) * (4 * (1 - a) ^ 2 * (r ^ 2 / (1 - r ^ 2))) := by
  dsimp only
  set a : ℝ := (f 0).fst.re
  set r : ℝ := ‖x‖
  have hr1 : r < 1 := mem_unitBall_iff.mp hx
  have hcoeff : ∀ k : ℕ, 1 ≤ k → ‖sliceMaclaurinCoeff f k‖ ≤ 2 * (1 - a) :=
    fun _ hk ↦ norm_coeff_le_of_halfSpacePi hf hre hk
  have htail1 := tsum_norm_pow_mul_tail_le_of_coeff_le hf hcoeff hx
  have htail2 : (∑' k : ℕ, ‖pow x (k + 1) * sliceMaclaurinCoeff f (k + 1)‖ ^ 2) ≤
      4 * (1 - a) ^ 2 * (r ^ 2 / (1 - r ^ 2)) := by
    simpa [show (2 * (1 - a)) ^ 2 = 4 * (1 - a) ^ 2 by ring] using
      tsum_norm_pow_mul_sq_tail_le_of_coeff_le hf hcoeff hx
  have hsum := summable_norm_pow_mul_sliceMaclaurinCoeff hf hx
  have hnorm0 : ‖pow x 0 * sliceMaclaurinCoeff f 0‖ = a := by
    rw [DivisionOctonionReal.pow_zero, one_mul, sliceMaclaurinCoeff_zero,
      norm_eq_re_of_real_nonneg ha₀_real ha₀_mem.1]
  have hpref : 0 ≤ 1 / (1 + a) + r / (1 - r) :=
    add_nonneg (div_nonneg zero_le_one (by linarith [ha₀_mem.1]))
      (div_nonneg (norm_nonneg x) (by linarith))
  rw [bohrFunctionalE_def, hsum.tsum_eq_zero_add, hnorm0, sliceMaclaurinCoeff_zero]
  linarith [mul_le_mul_of_nonneg_left htail2 hpref]

/-! ### 1. Refined half-space Bohr inequality with remainder term -/

section HalfSpaceBohrB

/-- The radial root equation defining the half-space Bohr radius $R^*_{m, \lambda, j}$:
$\varphi_{m, \lambda, j}(r) := -\frac{m}{2} + \frac{r}{1 - r} +
\lambda 2^{j - 1} \left(\frac{r}{1 - r}\right)^j$. -/
noncomputable def bohrEqHalfSpace (m lam j r : ℝ) : ℝ :=
  -(m / 2) + r / (1 - r) + lam * (2 : ℝ) ^ (j - 1) * (r / (1 - r)) ^ j

/-- Definitional unfolding of `bohrEqHalfSpace`. -/
theorem bohrEqHalfSpace_def (m lam j r : ℝ) :
    bohrEqHalfSpace m lam j r =
      -(m / 2) + r / (1 - r) + lam * (2 : ℝ) ^ (j - 1) * (r / (1 - r)) ^ j :=
  rfl

private lemma bohrEqHalfSpace_strictMonoOn {m lam j : ℝ} (hlam : 0 ≤ lam) (hj : 1 ≤ j) :
    StrictMonoOn (bohrEqHalfSpace m lam j) (Set.Ico (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hult : r₁ / (1 - r₁) < r₂ / (1 - r₂) := by
    rw [div_lt_div_iff₀ (by linarith [hr₁.2]) (by linarith [hr₂.2])]; nlinarith
  have hpow := Real.rpow_le_rpow (div_nonneg hr₁.1 (by linarith [hr₁.2]))
    hult.le (by linarith : 0 ≤ j)
  have hterm := mul_le_mul_of_nonneg_left hpow
    (mul_nonneg hlam (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (j - 1)))
  rw [bohrEqHalfSpace_def, bohrEqHalfSpace_def]; linarith

/-- For $m \in (0, 1]$, $\lambda \ge 0$, and $j \ge 1$, the half-space Bohr equation has a unique
root in $(0, 1)$. -/
theorem existsUnique_bohrRootHalfSpace {m lam j : ℝ}
    (hm : m ∈ Set.Ioc (0 : ℝ) 1) (hlam : 0 ≤ lam) (hj : 1 ≤ j) :
    ∃! r ∈ Set.Ioo (0 : ℝ) 1, bohrEqHalfSpace m lam j r = 0 := by
  have h0 : bohrEqHalfSpace m lam j 0 < 0 := by
    rw [bohrEqHalfSpace_def, zero_div, Real.zero_rpow (by linarith)]; linarith [hm.1]
  have hhalf : 0 < bohrEqHalfSpace m lam j (1 / 2) := by
    rw [bohrEqHalfSpace_def, show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, Real.one_rpow]
    have hnn := mul_nonneg hlam (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (j - 1))
    linarith [hm.2]
  have hcont : ContinuousOn (bohrEqHalfSpace m lam j) (Set.Icc (0 : ℝ) (1 / 2)) := by
    have hdiv : ContinuousOn (fun r : ℝ ↦ r / (1 - r)) (Set.Icc (0 : ℝ) (1 / 2)) :=
      continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun r hr ↦ by linarith [hr.2]
    exact (continuousOn_const.add hdiv).add
      (continuousOn_const.mul (hdiv.rpow_const fun _ _ ↦ Or.inr (by linarith)))
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont ⟨h0.le, hhalf.le⟩
  have hr₀_oo : r₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hr₀_mem.1.lt_of_ne' (fun h ↦ by linarith [h ▸ hr₀_eq]), by linarith [hr₀_mem.2]⟩
  refine ⟨r₀, ⟨hr₀_oo, hr₀_eq⟩, fun r ⟨hr_oo, hr_eq⟩ ↦ ?_⟩
  exact (bohrEqHalfSpace_strictMonoOn (m := m) hlam hj).injOn
    ⟨hr_oo.1.le, hr_oo.2⟩ ⟨hr₀_oo.1.le, hr₀_oo.2⟩ (hr_eq.trans hr₀_eq.symm)

/-- The unique root $R^*_{m, \lambda, j} \in (0, 1)$ of `bohrEqHalfSpace m lam j r = 0` for
$m \in (0, 1]$, $\lambda \ge 0$, and $j \ge 1$ (defaulting to $0$ outside the domain). -/
noncomputable def bohrRadiusHalfSpace (m lam j : ℝ) : ℝ :=
  if h : m ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 ≤ lam ∧ 1 ≤ j then
    (existsUnique_bohrRootHalfSpace h.1 h.2.1 h.2.2).choose
  else 0

/-- Membership of `bohrRadiusHalfSpace m lam j` in $(0, 1)$. -/
theorem bohrRadiusHalfSpace_mem_Ioo {m lam j : ℝ}
    (hm : m ∈ Set.Ioc (0 : ℝ) 1) (hlam : 0 ≤ lam) (hj : 1 ≤ j) :
    bohrRadiusHalfSpace m lam j ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [bohrRadiusHalfSpace, hm, hlam, hj, and_self, ↓reduceDIte]
  exact (existsUnique_bohrRootHalfSpace hm hlam hj).choose_spec.1.1

/-- `bohrRadiusHalfSpace m lam j` is a zero of `bohrEqHalfSpace m lam j`. -/
theorem bohrEqHalfSpace_bohrRadiusHalfSpace {m lam j : ℝ}
    (hm : m ∈ Set.Ioc (0 : ℝ) 1) (hlam : 0 ≤ lam) (hj : 1 ≤ j) :
    bohrEqHalfSpace m lam j (bohrRadiusHalfSpace m lam j) = 0 := by
  simp only [bohrRadiusHalfSpace, hm, hlam, hj, and_self, ↓reduceDIte]
  exact (existsUnique_bohrRootHalfSpace hm hlam hj).choose_spec.1.2

/-- Uniqueness characterization of `bohrRadiusHalfSpace m lam j`. -/
theorem bohrRadiusHalfSpace_eq_of_eq_zero {m lam j r : ℝ}
    (hm : m ∈ Set.Ioc (0 : ℝ) 1) (hlam : 0 ≤ lam) (hj : 1 ≤ j)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (heq : bohrEqHalfSpace m lam j r = 0) :
    bohrRadiusHalfSpace m lam j = r := by
  simp only [bohrRadiusHalfSpace, hm, hlam, hj, and_self, ↓reduceDIte]
  exact ((existsUnique_bohrRootHalfSpace hm hlam hj).choose_spec.2 r ⟨hr, heq⟩).symm

/-- Nonpositivity of `bohrEqHalfSpace m lam j` on $[0, R^*_{m, \lambda, j}]$. -/
theorem bohrEqHalfSpace_nonpos_of_le {m lam j r : ℝ}
    (hm : m ∈ Set.Ioc (0 : ℝ) 1) (hlam : 0 ≤ lam) (hj : 1 ≤ j)
    (hr0 : 0 ≤ r) (hr : r ≤ bohrRadiusHalfSpace m lam j) :
    bohrEqHalfSpace m lam j r ≤ 0 := by
  have hR := bohrRadiusHalfSpace_mem_Ioo hm hlam hj
  have hle := (bohrEqHalfSpace_strictMonoOn (m := m) hlam hj).monotoneOn
    ⟨hr0, lt_of_le_of_lt hr hR.2⟩ ⟨hR.1.le, hR.2⟩ hr
  rwa [bohrEqHalfSpace_bohrRadiusHalfSpace hm hlam hj] at hle

/-- Closed-form evaluation $R^*_{1, 1, 2} = \sqrt{5} - 2$. -/
theorem bohrRadiusHalfSpace_one_one_two :
    bohrRadiusHalfSpace 1 1 2 = Real.sqrt 5 - 2 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlt : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine bohrRadiusHalfSpace_eq_of_eq_zero ⟨by norm_num, le_rfl⟩ zero_le_one (by norm_num)
    ⟨by linarith, by linarith⟩ ?_
  rw [bohrEqHalfSpace_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
  field_simp [(show 1 - (Real.sqrt 5 - 2) ≠ 0 by linarith)]
  nlinarith [hsq]

/-- Numerical enclosure $0.2360 < R^*_{1, 1, 2} < 0.2361$. -/
theorem bohrRadiusHalfSpace_one_one_two_bounds :
    (0.2360 : ℝ) < bohrRadiusHalfSpace 1 1 2 ∧ bohrRadiusHalfSpace 1 1 2 < (0.2361 : ℝ) := by
  rw [bohrRadiusHalfSpace_one_one_two]
  have hlo : (2.2360 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 5 < (2.2361 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by linarith, by linarith⟩

/-- At $m = 1$ and $\lambda = 0$, the half-space Bohr radius reduces to $1 / 3$ for every
$j \ge 1$. -/
theorem bohrRadiusHalfSpace_one_zero {j : ℝ} (hj : 1 ≤ j) :
    bohrRadiusHalfSpace 1 0 j = 1 / 3 := by
  refine bohrRadiusHalfSpace_eq_of_eq_zero ⟨by norm_num, le_rfl⟩ le_rfl hj
    ⟨by norm_num, by norm_num⟩ ?_
  rw [bohrEqHalfSpace_def]; norm_num

/-- Real-part formulation of the refined half-space Bohr inequality with remainder term, valid for
any slice regular function $f : \mathbb{B} \to \Pi$ with $\mathrm{Re}(f(0)) \ge 0$ (without
requiring $f(0)$ to be real). -/
theorem theorem_1_5_halfSpace_bohr_re
    {m lam j : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) 1) (hlam : 0 ≤ lam) (hj : 1 ≤ j)
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f unitBall)
    (hre : ∀ x ∈ unitBall, f x ∈ halfSpacePi)
    (ha₀_nn : 0 ≤ (f 0).fst.re)
    {x : DivisionOctonionReal} (hx : ‖x‖ ≤ bohrRadiusHalfSpace m lam j) :
    (f 0).fst.re ^ m +
      (∑' k : ℕ, ‖pow x (k + 1) * sliceMaclaurinCoeff f (k + 1)‖) +
      lam * ‖f x - f 0‖ ^ j ≤ 1 := by
  have hx1 : ‖x‖ < 1 := lt_of_le_of_lt hx (bohrRadiusHalfSpace_mem_Ioo hm hlam hj).2
  have hx_ball : x ∈ unitBall := mem_unitBall_iff.mpr hx1
  set a : ℝ := (f 0).fst.re
  have ha_le : a ≤ 1 := mem_halfSpacePi_iff.mp (hre 0 (mem_unitBall_iff.mpr (by simp)))
  have h1a_nn : 0 ≤ 1 - a := by linarith
  set u : ℝ := ‖x‖ / (1 - ‖x‖)
  have hu_nn : 0 ≤ u := div_nonneg (norm_nonneg x) (by linarith)
  have htail := tsum_norm_pow_mul_tail_le_of_coeff_le hf
    (fun _ hk ↦ norm_coeff_le_of_halfSpacePi hf hre hk) hx_ball
  have hsub : ‖f x - f 0‖ ≤ 2 * (1 - a) * u := by
    have h1 := norm_sub_zero_le_tsum_tail hf hx_ball
    rw [sliceMaclaurinCoeff_zero] at h1
    exact h1.trans htail
  have hrpow_expand : (2 * (1 - a) * u) ^ j ≤ 2 * (1 - a) * (2 : ℝ) ^ (j - 1) * u ^ j := by
    rw [Real.mul_rpow (by linarith) hu_nn, Real.mul_rpow (by norm_num) h1a_nn]
    have h2j : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
      conv_lhs => rw [show j = 1 + (j - 1) by ring]
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    have h1aj : (1 - a) ^ j ≤ 1 - a := by
      rcases eq_or_lt_of_le h1a_nn with hzero | hpos
      · rw [← hzero, Real.zero_rpow (by linarith)]
      · exact (Real.rpow_le_rpow_of_exponent_ge hpos (by linarith) hj).trans_eq (Real.rpow_one _)
    rw [h2j]
    have hfac_nn : 0 ≤ 2 * (2 : ℝ) ^ (j - 1) * u ^ j :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg hu_nn _)
    nlinarith [mul_le_mul_of_nonneg_right h1aj hfac_nn]
  have ham := rpow_le_one_sub_mul_of_mem_Ioc hm ⟨ha₀_nn, ha_le⟩
  have hrem := mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow (norm_nonneg _) hsub (by linarith)).trans hrpow_expand) hlam
  have hprod_np := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * (1 - a) by linarith)
    (bohrEqHalfSpace_nonpos_of_le hm hlam hj (norm_nonneg x) hx)
  have hid : (1 - m * (1 - a)) + 2 * (1 - a) * u +
      lam * (2 * (1 - a) * (2 : ℝ) ^ (j - 1) * u ^ j) =
      1 + 2 * (1 - a) * bohrEqHalfSpace m lam j ‖x‖ := by
    rw [bohrEqHalfSpace_def]; dsimp [u]; ring
  linarith

/-- Refined half-space Bohr inequality with remainder term for slice regular functions
$f : \mathbb{B} \to \Pi$ with real nonnegative constant term $f(0) = \mathrm{Re}(f(0)) \cdot 1$,
$\mathrm{Re}(f(0)) \ge 0$. -/
theorem theorem_1_5_halfSpace_bohr
    {m lam j : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) 1) (hlam : 0 ≤ lam) (hj : 1 ≤ j)
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f unitBall)
    (hre : ∀ x ∈ unitBall, f x ∈ halfSpacePi)
    (ha₀_real : f 0 = (f 0).fst.re • (1 : DivisionOctonionReal))
    (ha₀_nn : 0 ≤ (f 0).fst.re)
    {x : DivisionOctonionReal} (hx : ‖x‖ ≤ bohrRadiusHalfSpace m lam j) :
    bohrFunctionalB m lam j f x ≤ 1 := by
  rw [bohrFunctionalB_eq_sub_zero, bohrFunctionalA_def, sliceMaclaurinCoeff_zero,
    norm_eq_re_of_real_nonneg ha₀_real ha₀_nn]
  exact theorem_1_5_halfSpace_bohr_re hm hlam hj hf hre ha₀_nn hx

/-- Special case $m = 1$, $\lambda = 1$, $j = 2$ of the refined half-space Bohr inequality at the
exact radius $\sqrt{5} - 2$. -/
theorem theorem_1_5_special_case
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f unitBall)
    (hre : ∀ x ∈ unitBall, f x ∈ halfSpacePi)
    (ha₀_real : f 0 = (f 0).fst.re • (1 : DivisionOctonionReal))
    (ha₀_nn : 0 ≤ (f 0).fst.re)
    {x : DivisionOctonionReal} (hx : ‖x‖ ≤ Real.sqrt 5 - 2) :
    (∑' k : ℕ, ‖pow x k * sliceMaclaurinCoeff f k‖) + ‖f x - f 0‖ ^ 2 ≤ 1 := by
  have hx' : ‖x‖ ≤ bohrRadiusHalfSpace 1 1 2 := by rwa [bohrRadiusHalfSpace_one_one_two]
  have hx_ball : x ∈ unitBall := mem_unitBall_iff.mpr <|
    lt_of_le_of_lt hx'
      (bohrRadiusHalfSpace_mem_Ioo ⟨by norm_num, le_rfl⟩ zero_le_one (by norm_num)).2
  have hB := theorem_1_5_halfSpace_bohr ⟨by norm_num, le_rfl⟩ zero_le_one (by norm_num)
    hf hre ha₀_real ha₀_nn hx'
  rwa [bohrFunctionalB_eq_sub_zero, bohrFunctionalA_one_eq_tsum hf hx_ball, one_mul,
    Real.rpow_two] at hB

/-- Setting $m = 1$ and $\lambda = 0$ in the refined half-space Bohr inequality recovers Xu's
classical half-space Bohr inequality on $\|x\| \le 1 / 3$. -/
theorem remark_1_3_recovers_theoremF
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f unitBall)
    (hre : ∀ x ∈ unitBall, f x ∈ halfSpacePi)
    (ha₀_nn : 0 ≤ (f 0).fst.re)
    {x : DivisionOctonionReal} (hx : ‖x‖ ≤ 1 / 3) :
    (∑' k : ℕ, ‖pow x (k + 1) * sliceMaclaurinCoeff f (k + 1)‖) ≤ 1 - (f 0).fst.re := by
  have hx' : ‖x‖ ≤ bohrRadiusHalfSpace 1 0 1 := by rwa [bohrRadiusHalfSpace_one_zero le_rfl]
  have h := theorem_1_5_halfSpace_bohr_re (m := 1) (lam := 0) (j := 1)
    ⟨by norm_num, le_rfl⟩ le_rfl le_rfl hf hre ha₀_nn hx'
  rw [Real.rpow_one, zero_mul, add_zero] at h; linarith

end HalfSpaceBohrB

/-! ### 2. Refined half-space Bohr inequality with quadratic tail term -/

section HalfSpaceBohrE

/-- The cubic polynomial $3r^3 - 5r^2 - 3r + 1$ whose unique root in $(0, 1)$ is the sharp
half-space refined Bohr radius $R_*$. -/
def cubicHalfSpace (r : ℝ) : ℝ :=
  3 * r ^ 3 - 5 * r ^ 2 - 3 * r + 1

/-- Definitional unfolding of `cubicHalfSpace`. -/
theorem cubicHalfSpace_def (r : ℝ) :
    cubicHalfSpace r = 3 * r ^ 3 - 5 * r ^ 2 - 3 * r + 1 :=
  rfl

private lemma cubicHalfSpace_strictAntiOn : StrictAntiOn cubicHalfSpace (Set.Icc (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hdiff : cubicHalfSpace r₁ - cubicHalfSpace r₂ =
      (r₂ - r₁) * (3 * (1 - r₁ ^ 2) + 3 * r₁ * (1 - r₂) + 3 * r₂ * (1 - r₂) +
        2 * (r₁ + r₂)) := by
    rw [cubicHalfSpace_def, cubicHalfSpace_def]; ring
  have hpos : 0 < 3 * (1 - r₁ ^ 2) + 3 * r₁ * (1 - r₂) + 3 * r₂ * (1 - r₂) + 2 * (r₁ + r₂) := by
    nlinarith [hr₁.1, hr₂.1, hr₂.2]
  linarith [mul_pos (sub_pos.mpr hlt) hpos]

/-- The cubic $3r^3 - 5r^2 - 3r + 1$ has a unique root in $(0, 1)$. -/
theorem existsUnique_cubicHalfSpace_root :
    ∃! r ∈ Set.Ioo (0 : ℝ) 1, cubicHalfSpace r = 0 := by
  have hcont : ContinuousOn (fun r ↦ -cubicHalfSpace r) (Set.Icc (0 : ℝ) 1) := by
    simp only [cubicHalfSpace_def]; fun_prop
  obtain ⟨r₀, hr₀_mem, hr₀_neg⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont
    (show (0 : ℝ) ∈ Set.Icc (-cubicHalfSpace 0) (-cubicHalfSpace 1) from
      ⟨by rw [cubicHalfSpace_def]; norm_num, by rw [cubicHalfSpace_def]; norm_num⟩)
  have hr₀_eq : cubicHalfSpace r₀ = 0 := by linarith
  have hr₀_oo : r₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hr₀_mem.1.lt_of_ne' (fun h ↦ by rw [h, cubicHalfSpace_def] at hr₀_eq; norm_num at hr₀_eq),
     hr₀_mem.2.lt_of_ne (fun h ↦ by rw [h, cubicHalfSpace_def] at hr₀_eq; norm_num at hr₀_eq)⟩
  refine ⟨r₀, ⟨hr₀_oo, hr₀_eq⟩, fun r ⟨hr_oo, hr_eq⟩ ↦ ?_⟩
  exact cubicHalfSpace_strictAntiOn.injOn ⟨hr_oo.1.le, hr_oo.2.le⟩ hr₀_mem (hr_eq.trans hr₀_eq.symm)

/-- The sharp half-space refined Bohr radius $R_* \in (0, 1)$, defined as the unique root of
$3r^3 - 5r^2 - 3r + 1 = 0$ in $(0, 1)$. -/
noncomputable def bohrRadiusE : ℝ :=
  existsUnique_cubicHalfSpace_root.choose

/-- Membership $R_* \in (0, 1)$. -/
theorem bohrRadiusE_mem_Ioo : bohrRadiusE ∈ Set.Ioo (0 : ℝ) 1 :=
  existsUnique_cubicHalfSpace_root.choose_spec.1.1

/-- `bohrRadiusE` is a root of `cubicHalfSpace`. -/
theorem cubicHalfSpace_bohrRadiusE : cubicHalfSpace bohrRadiusE = 0 :=
  existsUnique_cubicHalfSpace_root.choose_spec.1.2

/-- Nonnegativity of `cubicHalfSpace` on $[0, R_*]$. -/
theorem cubicHalfSpace_nonneg_of_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ bohrRadiusE) :
    0 ≤ cubicHalfSpace r := by
  have hR := bohrRadiusE_mem_Ioo
  have h := cubicHalfSpace_strictAntiOn.antitoneOn ⟨hr0, hr.trans hR.2.le⟩ ⟨hR.1.le, hR.2.le⟩ hr
  rwa [cubicHalfSpace_bohrRadiusE] at h

/-- Strict negativity of `cubicHalfSpace` on $(R_*, 1]$. -/
theorem cubicHalfSpace_neg_of_gt {r : ℝ} (hr : bohrRadiusE < r) (hr1 : r ≤ 1) :
    cubicHalfSpace r < 0 := by
  have hR := bohrRadiusE_mem_Ioo
  have h := cubicHalfSpace_strictAntiOn ⟨hR.1.le, hR.2.le⟩ ⟨(hR.1.trans hr).le, hr1⟩ hr
  rwa [cubicHalfSpace_bohrRadiusE] at h

/-- Numerical enclosure $0.2468 < R_* < 0.2469$. -/
theorem bohrRadiusE_bounds : (0.2468 : ℝ) < bohrRadiusE ∧ bohrRadiusE < (0.2469 : ℝ) := by
  have hR := bohrRadiusE_mem_Ioo
  have hlo : 0 < cubicHalfSpace 0.2468 := by rw [cubicHalfSpace_def]; norm_num
  have hhi : cubicHalfSpace 0.2469 < 0 := by rw [cubicHalfSpace_def]; norm_num
  refine ⟨by_contra fun hle ↦ ?_, by_contra fun hle ↦ ?_⟩
  · push Not at hle
    have := cubicHalfSpace_strictAntiOn.antitoneOn ⟨hR.1.le, hR.2.le⟩ ⟨by norm_num, by norm_num⟩ hle
    rw [cubicHalfSpace_bohrRadiusE] at this; linarith
  · push Not at hle
    have := cubicHalfSpace_strictAntiOn.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨hR.1.le, hR.2.le⟩ hle
    rw [cubicHalfSpace_bohrRadiusE] at this; linarith

/-- The auxiliary quadratic polynomial
$Q(\alpha, r) := 4 r^3 \alpha^2 - (7 r^3 + 3 r^2 - 3 r + 1) \alpha + 6 r^3 - 2 r^2 - 6 r + 2$
appearing in the refined half-space Bohr majorant. -/
def halfSpaceQ (α r : ℝ) : ℝ :=
  4 * r ^ 3 * α ^ 2 - (7 * r ^ 3 + 3 * r ^ 2 - 3 * r + 1) * α + 6 * r ^ 3 - 2 * r ^ 2 - 6 * r + 2

/-- Definitional unfolding of `halfSpaceQ`. -/
theorem halfSpaceQ_def (α r : ℝ) :
    halfSpaceQ α r =
      4 * r ^ 3 * α ^ 2 - (7 * r ^ 3 + 3 * r ^ 2 - 3 * r + 1) * α +
        6 * r ^ 3 - 2 * r ^ 2 - 6 * r + 2 :=
  rfl

/-- Evaluation at $\alpha = 1$: $Q(1, r) = 3 r^3 - 5 r^2 - 3 r + 1$. -/
theorem halfSpaceQ_one (r : ℝ) : halfSpaceQ 1 r = cubicHalfSpace r := by
  rw [halfSpaceQ_def, cubicHalfSpace_def]; ring

/-- First partial derivative $\frac{\partial Q}{\partial \alpha}(\alpha, r)$. -/
theorem hasDerivAt_halfSpaceQ (α r : ℝ) :
    HasDerivAt (fun a ↦ halfSpaceQ a r)
      (8 * r ^ 3 * α - (7 * r ^ 3 + 3 * r ^ 2 - 3 * r + 1)) α := by
  convert (((hasDerivAt_pow 2 α).const_mul (4 * r ^ 3)).sub
    ((hasDerivAt_id α).const_mul (7 * r ^ 3 + 3 * r ^ 2 - 3 * r + 1))).add
    (hasDerivAt_const α (6 * r ^ 3 - 2 * r ^ 2 - 6 * r + 2)) using 1
  · ext a; simp only [Pi.add_apply, Pi.sub_apply, id_eq, halfSpaceQ_def]; ring
  · ring

/-- Second partial derivative $\frac{\partial^2 Q}{\partial \alpha^2}(\alpha, r) = 8 r^3$. -/
theorem hasDerivAt_deriv_halfSpaceQ (α r : ℝ) :
    HasDerivAt (fun a ↦ 8 * r ^ 3 * a - (7 * r ^ 3 + 3 * r ^ 2 - 3 * r + 1)) (8 * r ^ 3) α := by
  convert ((hasDerivAt_id α).const_mul (8 * r ^ 3)).sub
    (hasDerivAt_const α (7 * r ^ 3 + 3 * r ^ 2 - 3 * r + 1)) using 1
  · ext a; simp only [Pi.sub_apply, id_eq]
  · ring

/-- First partial derivative at $\alpha = 1$:
$\frac{\partial Q}{\partial \alpha}(1, r) = -(1 - r)^3$. -/
theorem hasDerivAt_halfSpaceQ_one (r : ℝ) :
    HasDerivAt (fun a ↦ halfSpaceQ a r) (-(1 - r) ^ 3) 1 := by
  convert hasDerivAt_halfSpaceQ 1 r using 1
  ring

/-- Exact factorization of $Q(\alpha, r) - Q(1, r)$. -/
theorem halfSpaceQ_sub_one (α r : ℝ) :
    halfSpaceQ α r - halfSpaceQ 1 r = (1 - α) * ((1 - r) ^ 3 + 4 * r ^ 3 * (1 - α)) := by
  rw [halfSpaceQ_def, halfSpaceQ_def]; ring

/-- Lower bound $Q(\alpha, r) \ge 3r^3 - 5r^2 - 3r + 1$ for $\alpha \in (0, 1]$ and
$r \in [0, 1)$. -/
theorem cubicHalfSpace_le_halfSpaceQ {α r : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    cubicHalfSpace r ≤ halfSpaceQ α r := by
  have hdiff := halfSpaceQ_sub_one α r
  rw [halfSpaceQ_one] at hdiff
  have hnn : 0 ≤ (1 - α) * ((1 - r) ^ 3 + 4 * r ^ 3 * (1 - α)) :=
    mul_nonneg (by linarith [hα.2])
      (add_nonneg (pow_nonneg (by linarith [hr.2]) 3)
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hr.1 3)) (by linarith [hα.2])))
  linarith

/-- Exact algebraic reduction of the refined half-space majorant in terms of `halfSpaceQ`. -/
theorem halfSpaceQ_majorant_eq {α r : ℝ} (hα2 : 2 - α ≠ 0) (hr1 : 1 - r ≠ 0)
    (hr2 : 1 - r ^ 2 ≠ 0) :
    (1 - α) + 2 * α * (r / (1 - r)) +
      (1 / (2 - α) + r / (1 - r)) * (4 * α ^ 2 * (r ^ 2 / (1 - r ^ 2))) =
      1 - α * (halfSpaceQ α r / ((2 - α) * (1 - r) * (1 - r ^ 2))) := by
  rw [halfSpaceQ_def]; field_simp [hα2, hr1, hr2]; ring

/-- Refined half-space Bohr inequality with quadratic tail term: for every left slice regular
function $f : \mathbb{B} \to \Pi$ with real constant term $f(0) = \mathrm{Re}(f(0)) \cdot 1$ and
$\mathrm{Re}(f(0)) \in [0, 1)$, $\mathcal{E}_f(x) \le 1$ whenever $\|x\| \le R_*$. -/
theorem theorem_1_6_halfSpace_refined
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f unitBall)
    (hre : ∀ x ∈ unitBall, f x ∈ halfSpacePi)
    (ha₀_real : f 0 = (f 0).fst.re • (1 : DivisionOctonionReal))
    (ha₀_mem : (f 0).fst.re ∈ Set.Ico (0 : ℝ) 1)
    {x : DivisionOctonionReal} (hx : ‖x‖ ≤ bohrRadiusE) :
    bohrFunctionalE f x ≤ 1 := by
  have hx1 : ‖x‖ < 1 := lt_of_le_of_lt hx bohrRadiusE_mem_Ioo.2
  have hE := bohrFunctionalE_le_majorant hf hre ha₀_real ha₀_mem (mem_unitBall_iff.mpr hx1)
  dsimp only at hE
  set a : ℝ := (f 0).fst.re
  set α : ℝ := 1 - a
  set r : ℝ := ‖x‖
  have hα_mem : α ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [ha₀_mem.2], by linarith [ha₀_mem.1]⟩
  have h2α : 0 < 2 - α := by linarith [hα_mem.2]
  have h1r : 0 < 1 - r := by linarith
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [norm_nonneg x]
  have hrewrite : a + 2 * (1 - a) * (r / (1 - r)) +
      (1 / (1 + a) + r / (1 - r)) * (4 * (1 - a) ^ 2 * (r ^ 2 / (1 - r ^ 2))) =
      1 - α * (halfSpaceQ α r / ((2 - α) * (1 - r) * (1 - r ^ 2))) := by
    rw [show a = 1 - α by dsimp [α]; ring, show 1 - (1 - α) = α by ring,
      show 1 + (1 - α) = 2 - α by ring]
    exact halfSpaceQ_majorant_eq h2α.ne' h1r.ne' h1r2.ne'
  rw [hrewrite] at hE
  have hQ_nn := (cubicHalfSpace_nonneg_of_le (norm_nonneg x) hx).trans
    (cubicHalfSpace_le_halfSpaceQ hα_mem ⟨norm_nonneg x, hx1⟩)
  have hquot_nn := mul_nonneg hα_mem.1.le
    (div_nonneg hQ_nn (mul_nonneg (mul_nonneg h2α.le h1r.le) h1r2.le))
  linarith

/-- Exact evaluation of `bohrFunctionalE` on the Carath\'eodory extremal family
`sliceHalfSpaceExtremal a` for $a \in [0, 1)$ and $x \in \mathbb{B}$. -/
theorem bohrFunctionalE_sliceHalfSpaceExtremal
    {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    {x : DivisionOctonionReal} (hx : x ∈ unitBall) :
    bohrFunctionalE (sliceHalfSpaceExtremal a) x =
      a + 2 * (1 - a) * (‖x‖ / (1 - ‖x‖)) +
        (1 / (1 + a) + ‖x‖ / (1 - ‖x‖)) * (4 * (1 - a) ^ 2 * (‖x‖ ^ 2 / (1 - ‖x‖ ^ 2))) := by
  have hx1 : ‖x‖ < 1 := mem_unitBall_iff.mp hx
  have hsum := summable_norm_pow_mul_sliceMaclaurinCoeff
    (isLeftSliceRegularOn_sliceHalfSpaceExtremal a) hx
  have hterm1 : (fun k : ℕ ↦ ‖pow x (k + 1) * sliceMaclaurinCoeff (sliceHalfSpaceExtremal a)
      (k + 1)‖) = fun k : ℕ ↦ (2 * (1 - a)) * ‖x‖ ^ (k + 1) :=
    funext fun k ↦ norm_pow_mul_sliceMaclaurinCoeff_halfSpaceExtremal ha.2.le x k
  have hterm2 : (fun k : ℕ ↦ ‖pow x (k + 1) * sliceMaclaurinCoeff (sliceHalfSpaceExtremal a)
      (k + 1)‖ ^ 2) = fun k : ℕ ↦ (4 * (1 - a) ^ 2) * ‖x‖ ^ (2 * (k + 1)) := by
    ext k
    rw [norm_pow_mul_sliceMaclaurinCoeff_halfSpaceExtremal ha.2.le x k, mul_pow,
      ← _root_.pow_mul, mul_comm (k + 1) 2]; ring
  have h0_norm : ‖pow x 0 * sliceMaclaurinCoeff (sliceHalfSpaceExtremal a) 0‖ = a := by
    rw [DivisionOctonionReal.pow_zero, one_mul, sliceMaclaurinCoeff_sliceHalfSpaceExtremal]
    simp only [↓reduceIte, norm_smul, norm_one, mul_one, Real.norm_of_nonneg ha.1]
  have h0_re : (sliceMaclaurinCoeff (sliceHalfSpaceExtremal a) 0).fst.re = a := by
    rw [sliceMaclaurinCoeff_sliceHalfSpaceExtremal]
    simp only [↓reduceIte, TauCeti.CayleyDickson.smul_fst, TauCeti.CayleyDickson.one_fst,
      Quaternion.re_smul, Quaternion.re_one, smul_eq_mul, mul_one]
  rw [bohrFunctionalE_def, hsum.tsum_eq_zero_add, h0_norm, h0_re, hterm1, hterm2, tsum_mul_left,
    tsum_mul_left, tsum_geom_succ_eq (norm_nonneg x) hx1, tsum_geom_sq_succ_eq (norm_nonneg x) hx1]

/-- Sharpness of the refined half-space Bohr radius $R_*$: for every $r \in (R_*, 1)$ and every
$x \in \mathbb{O}$ with $\|x\| = r$, the extremal function `sliceHalfSpaceExtremal 0` satisfies
all hypotheses of the refined half-space Bohr inequality and achieves $\mathcal{E}_f(x) > 1$. -/
theorem theorem_1_6_sharp {r : ℝ} (hr : r ∈ Set.Ioo bohrRadiusE 1)
    {x : DivisionOctonionReal} (hx : ‖x‖ = r) :
    IsLeftSliceRegularOn (sliceHalfSpaceExtremal 0) unitBall ∧
    (∀ y ∈ unitBall, sliceHalfSpaceExtremal 0 y ∈ halfSpacePi) ∧
    sliceHalfSpaceExtremal 0 0 =
      (sliceHalfSpaceExtremal 0 0).fst.re • (1 : DivisionOctonionReal) ∧
    (sliceHalfSpaceExtremal 0 0).fst.re ∈ Set.Ico (0 : ℝ) 1 ∧
    1 < bohrFunctionalE (sliceHalfSpaceExtremal 0) x := by
  have hx_ball : x ∈ unitBall := mem_unitBall_iff.mpr (hx.trans_lt hr.2)
  refine ⟨isLeftSliceRegularOn_sliceHalfSpaceExtremal 0,
    fun y hy ↦ (re_sliceHalfSpaceExtremal_lt_one (by norm_num) hy).le,
    by simp [sliceHalfSpaceExtremal_zero], by simp [sliceHalfSpaceExtremal_zero], ?_⟩
  rw [bohrFunctionalE_sliceHalfSpaceExtremal ⟨le_rfl, zero_lt_one⟩ hx_ball, hx]
  have h1r : 0 < 1 - r := by linarith [hr.2]
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [lt_trans bohrRadiusE_mem_Ioo.1 hr.1]
  have hid := halfSpaceQ_majorant_eq (α := 1) (r := r) (by norm_num) h1r.ne' h1r2.ne'
  rw [halfSpaceQ_one] at hid
  have hval : 0 + 2 * (1 - 0) * (r / (1 - r)) +
      (1 / (1 + 0) + r / (1 - r)) * (4 * (1 - 0) ^ 2 * (r ^ 2 / (1 - r ^ 2))) =
      1 - cubicHalfSpace r / ((1 - r) * (1 - r ^ 2)) := by
    norm_num at hid ⊢; linarith
  rw [hval]
  linarith [div_neg_of_neg_of_pos (cubicHalfSpace_neg_of_gt hr.1 hr.2.le) (mul_pos h1r h1r2)]

end HalfSpaceBohrE

/-! ### 3. Area-improved half-space Bohr inequality -/

section HalfSpaceBohrF

/-- The quintic-in-$t$, linear-in-$\beta$ polynomial controlling the area-improved half-space
majorant at the radius $R(a_0) = 1 / (5 - 2 a_0)$. -/
def halfSpaceG (beta t : ℝ) : ℝ :=
  -4 * t ^ 5 + 32 * t ^ 4 - 82 * t ^ 3 + 58 * t ^ 2 + 38 * t - 42 -
    4 * beta * t ^ 4 + 20 * beta * t ^ 3 - 21 * beta * t ^ 2 - 20 * beta * t + 25 * beta

/-- Definitional unfolding of `halfSpaceG`. -/
theorem halfSpaceG_def (beta t : ℝ) :
    halfSpaceG beta t =
      -4 * t ^ 5 + 32 * t ^ 4 - 82 * t ^ 3 + 58 * t ^ 2 + 38 * t - 42 -
        4 * beta * t ^ 4 + 20 * beta * t ^ 3 - 21 * beta * t ^ 2 - 20 * beta * t + 25 * beta :=
  rfl

/-- Evaluation at $t = 1$: $G_\beta(1) = 0$. -/
@[simp]
theorem halfSpaceG_one (beta : ℝ) : halfSpaceG beta 1 = 0 := by
  rw [halfSpaceG_def]; ring

/-- Derivative of `halfSpaceG beta` with respect to $t$. -/
theorem hasDerivAt_halfSpaceG (beta t : ℝ) :
    HasDerivAt (halfSpaceG beta)
      (-20 * t ^ 4 + 128 * t ^ 3 - 246 * t ^ 2 + 116 * t + 38 -
        16 * beta * t ^ 3 + 60 * beta * t ^ 2 - 42 * beta * t - 20 * beta) t := by
  convert ((((((hasDerivAt_pow 5 t).const_mul (-4 : ℝ)).add
    ((hasDerivAt_pow 4 t).const_mul (32 - 4 * beta))).add
    ((hasDerivAt_pow 3 t).const_mul (-82 + 20 * beta))).add
    ((hasDerivAt_pow 2 t).const_mul (58 - 21 * beta))).add
    ((hasDerivAt_id t).const_mul (38 - 20 * beta))).add
    (hasDerivAt_const t (-42 + 25 * beta)) using 1
  · ext s; simp only [Pi.add_apply, id_eq, halfSpaceG_def]; ring
  · ring

/-- Slope at $t = 1$: $G_\beta'(1) = 16 - 18 \beta$. -/
theorem hasDerivAt_halfSpaceG_one (beta : ℝ) :
    HasDerivAt (halfSpaceG beta) (16 - 18 * beta) 1 := by
  convert hasDerivAt_halfSpaceG beta 1 using 1; ring

/-- Exact factorization of $G_{8/9}(t)$ showing nonpositivity on $[0, 1]$ without computer algebra.
-/
theorem halfSpaceG_eight_ninths_factor (t : ℝ) :
    halfSpaceG (8 / 9) t = -(2 / 9) * (1 - t) ^ 2 * (18 * t ^ 3 - 92 * t ^ 2 + 87 * t + 89) := by
  rw [halfSpaceG_def]; ring

/-- Positivity of the derivative lower-bound polynomial
$L(t) = \frac{2}{9}(1 - t)(90 t^3 - 422 t^2 + 445 t + 91)$ on $[0, 1)$. -/
theorem halfSpaceL_pos {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    0 < (2 / 9 : ℝ) * (1 - t) * (90 * t ^ 3 - 422 * t ^ 2 + 445 * t + 91) := by
  have hq : 0 < 90 * t ^ 3 - 422 * t ^ 2 + 445 * t + 91 := by
    rw [show 90 * t ^ 3 - 422 * t ^ 2 + 445 * t + 91 =
      90 * t ^ 3 + 422 * t * (1 - t) + 23 * t + 91 by ring]
    have h1 : 0 ≤ 90 * t ^ 3 := mul_nonneg (by norm_num) (pow_nonneg ht.1 3)
    nlinarith [ht.1, ht.2]
  exact mul_pos (mul_pos (by norm_num) (by linarith [ht.2])) hq

/-- Derivative lower bound $G_\beta'(t) \ge L(t)$ for $\beta \le 8 / 9$ and $t \in [0, 1]$. -/
theorem halfSpaceG_deriv_ge_halfSpaceL {beta t : ℝ}
    (hbeta : beta ≤ 8 / 9) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (2 / 9 : ℝ) * (1 - t) * (90 * t ^ 3 - 422 * t ^ 2 + 445 * t + 91) ≤
      -20 * t ^ 4 + 128 * t ^ 3 - 246 * t ^ 2 + 116 * t + 38 -
        16 * beta * t ^ 3 + 60 * beta * t ^ 2 - 42 * beta * t - 20 * beta := by
  have hdiff : (-20 * t ^ 4 + 128 * t ^ 3 - 246 * t ^ 2 + 116 * t + 38 -
        16 * beta * t ^ 3 + 60 * beta * t ^ 2 - 42 * beta * t - 20 * beta) -
      (2 / 9 : ℝ) * (1 - t) * (90 * t ^ 3 - 422 * t ^ 2 + 445 * t + 91) =
      (8 / 9 - beta) * (16 * t ^ 3 + 42 * t * (1 - t) + 18 * (1 - t ^ 2) + 2) := by ring
  have hfac : 0 ≤ 16 * t ^ 3 + 42 * t * (1 - t) + 18 * (1 - t ^ 2) + 2 := by
    have h1 : 0 ≤ 16 * t ^ 3 := mul_nonneg (by norm_num) (pow_nonneg ht.1 3)
    nlinarith [ht.1, ht.2]
  linarith [mul_nonneg (show 0 ≤ 8 / 9 - beta by linarith) hfac]

/-- Nonpositivity $G_\beta(t) \le 0$ for every $\beta \le 8 / 9$ and $t \in [0, 1]$. -/
theorem halfSpaceG_nonpos_of_le_eight_ninths {beta t : ℝ}
    (hbeta : beta ≤ 8 / 9) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    halfSpaceG beta t ≤ 0 := by
  have hsplit : halfSpaceG beta t =
      halfSpaceG (8 / 9) t - (8 / 9 - beta) * (1 - t ^ 2) * (5 - 2 * t) ^ 2 := by
    rw [halfSpaceG_def, halfSpaceG_def]; ring
  rw [hsplit, halfSpaceG_eight_ninths_factor]
  have hpoly : 0 ≤ 18 * t ^ 3 - 92 * t ^ 2 + 87 * t + 89 := by
    rw [show 18 * t ^ 3 - 92 * t ^ 2 + 87 * t + 89 =
      18 * t ^ 3 + 87 * t * (1 - t) + 5 * (1 - t ^ 2) + 84 by ring]
    have h1 : 0 ≤ 18 * t ^ 3 := mul_nonneg (by norm_num) (pow_nonneg ht.1 3)
    nlinarith [ht.1, ht.2]
  have h1 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 9) (sq_nonneg (1 - t))) hpoly
  have h2 := mul_nonneg (mul_nonneg (show 0 ≤ 8 / 9 - beta by linarith)
    (by nlinarith [ht.1, ht.2] : 0 ≤ 1 - t ^ 2)) (sq_nonneg (5 - 2 * t))
  linarith

/-- Exact algebraic reduction of the area-improved half-space majorant at
$r = R(a_0) = 1 / (5 - 2 a_0)$ in terms of `halfSpaceG`. -/
theorem bohrFunctionalF_majorant_eq_G {beta a₀ : ℝ} (ha₀ : a₀ ∈ Set.Ico (0 : ℝ) 1) :
    let r := halfSpaceRadius a₀
    a₀ + 2 * (1 - a₀) * (r / (1 - r)) +
      (1 / (1 + a₀) + r / (1 - r)) * (4 * (1 - a₀) ^ 2 * (r ^ 2 / (1 - r ^ 2))) +
      beta * (4 * (1 - a₀) ^ 2 * (r ^ 2 / (1 - r ^ 2) ^ 2)) =
      1 + (1 - a₀) / (4 * (2 - a₀) ^ 2 * (3 - a₀) ^ 2 * (1 + a₀)) * halfSpaceG beta a₀ := by
  dsimp only
  set r : ℝ := halfSpaceRadius a₀
  have hr_def : r = 1 / (5 - 2 * a₀) := halfSpaceRadius_def a₀
  have h5 : 5 - 2 * a₀ ≠ 0 := by linarith [ha₀.2]
  have h2 : 2 - a₀ ≠ 0 := by linarith [ha₀.2]
  have h3 : 3 - a₀ ≠ 0 := by linarith [ha₀.2]
  have h1p : 1 + a₀ ≠ 0 := by linarith [ha₀.1]
  have hr1 : r / (1 - r) = 1 / (2 * (2 - a₀)) := by
    rw [show 1 - r = 2 * (2 - a₀) / (5 - 2 * a₀) by rw [hr_def]; field_simp [h5]; ring, hr_def]
    field_simp [h5, h2]
  have h1r2 : 1 - r ^ 2 = 4 * (2 - a₀) * (3 - a₀) / (5 - 2 * a₀) ^ 2 := by
    rw [hr_def]; field_simp [h5]; ring
  have hr2 : r ^ 2 / (1 - r ^ 2) = 1 / (4 * (2 - a₀) * (3 - a₀)) := by
    rw [h1r2, hr_def]; field_simp [h5, h2, h3]
  have hr3 : r ^ 2 / (1 - r ^ 2) ^ 2 = (5 - 2 * a₀) ^ 2 / (16 * (2 - a₀) ^ 2 * (3 - a₀) ^ 2) := by
    rw [h1r2, hr_def]; field_simp [h5, h2, h3]; ring
  rw [hr1, hr2, hr3, halfSpaceG_def]; field_simp [h2, h3, h1p]; ring

/-- Area-improved half-space Bohr inequality for every weight $\beta \in [0, 8 / 9]$ on
$\|x\| \le R(\mathrm{Re}(f(0))) = 1 / (5 - 2 \mathrm{Re}(f(0)))$. -/
theorem theorem_1_7_halfSpace_area_of_le
    {beta : ℝ} (hbeta : beta ∈ Set.Icc (0 : ℝ) (8 / 9))
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f unitBall)
    (hre : ∀ x ∈ unitBall, f x ∈ halfSpacePi)
    (ha₀_real : f 0 = (f 0).fst.re • (1 : DivisionOctonionReal))
    (ha₀_mem : (f 0).fst.re ∈ Set.Ico (0 : ℝ) 1)
    {x : DivisionOctonionReal} (hx : ‖x‖ ≤ halfSpaceRadius (f 0).fst.re) :
    bohrFunctionalF beta f x ≤ 1 := by
  set a : ℝ := (f 0).fst.re
  set ξ : ℝ := halfSpaceRadius a
  set r : ℝ := ‖x‖
  have hξ_pos : 0 < ξ := halfSpaceRadius_pos ha₀_mem.2.le
  have hξ_lt1 : ξ < 1 := lt_of_le_of_lt (halfSpaceRadius_le_one_third ha₀_mem.2.le) (by norm_num)
  have hx_ball : x ∈ unitBall := mem_unitBall_iff.mpr (lt_of_le_of_lt hx hξ_lt1)
  have hE := bohrFunctionalE_le_majorant hf hre ha₀_real ha₀_mem hx_ball
  dsimp only at hE
  have harea : areaWeightedSum f x ≤ 4 * (1 - a) ^ 2 * (r ^ 2 / (1 - r ^ 2) ^ 2) := by
    have h := areaWeightedSum_le_halfSpace hf hre hx_ball
    rw [sliceMaclaurinCoeff_zero, show (2 * (1 - a)) ^ 2 = 4 * (1 - a) ^ 2 by ring] at h; exact h
  have hmono1 : r / (1 - r) ≤ ξ / (1 - ξ) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [norm_nonneg x]
  have hmono2 : r ^ 2 / (1 - r ^ 2) ≤ ξ ^ 2 / (1 - ξ ^ 2) := by
    rw [div_le_div_iff₀ (by nlinarith [norm_nonneg x]) (by nlinarith)]; nlinarith [norm_nonneg x]
  have hmono3 : r ^ 2 / (1 - r ^ 2) ^ 2 ≤ ξ ^ 2 / (1 - ξ ^ 2) ^ 2 := by
    have h1ξ2 : 0 < 1 - ξ ^ 2 := by nlinarith
    have hr2_le : r ^ 2 ≤ ξ ^ 2 := by nlinarith [norm_nonneg x]
    have hden_le : (1 - ξ ^ 2) ^ 2 ≤ (1 - r ^ 2) ^ 2 := by nlinarith
    exact div_le_div₀ (sq_nonneg ξ) hr2_le (sq_pos_of_pos h1ξ2) hden_le
  have hpref_r : 0 ≤ 1 / (1 + a) + r / (1 - r) :=
    add_nonneg (div_nonneg zero_le_one (by linarith [ha₀_mem.1]))
      (div_nonneg (norm_nonneg x) (by linarith))
  have hquad_nn : 0 ≤ 4 * (1 - a) ^ 2 * (r ^ 2 / (1 - r ^ 2)) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (div_nonneg (sq_nonneg r) (by nlinarith [norm_nonneg x]))
  have hquad_mono : (1 / (1 + a) + r / (1 - r)) * (4 * (1 - a) ^ 2 * (r ^ 2 / (1 - r ^ 2))) ≤
      (1 / (1 + a) + ξ / (1 - ξ)) * (4 * (1 - a) ^ 2 * (ξ ^ 2 / (1 - ξ ^ 2))) :=
    (mul_le_mul_of_nonneg_right (by linarith) hquad_nn).trans <|
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmono2 (mul_nonneg (by norm_num) (sq_nonneg _))) (by linarith)
  have hlin_mono := mul_le_mul_of_nonneg_left hmono1 (show 0 ≤ 2 * (1 - a) by linarith [ha₀_mem.2])
  have harea_mono := mul_le_mul_of_nonneg_left
    (harea.trans (mul_le_mul_of_nonneg_left hmono3
      (mul_nonneg (by norm_num) (sq_nonneg _)))) hbeta.1
  have hF_le : bohrFunctionalF beta f x ≤
      a + 2 * (1 - a) * (ξ / (1 - ξ)) +
        (1 / (1 + a) + ξ / (1 - ξ)) * (4 * (1 - a) ^ 2 * (ξ ^ 2 / (1 - ξ ^ 2))) +
        beta * (4 * (1 - a) ^ 2 * (ξ ^ 2 / (1 - ξ ^ 2) ^ 2)) := by
    rw [bohrFunctionalF_def]; linarith
  have hid := bohrFunctionalF_majorant_eq_G (beta := beta) ha₀_mem
  dsimp only at hid
  rw [hid] at hF_le
  have hfac_nn : 0 ≤ (1 - a) / (4 * (2 - a) ^ 2 * (3 - a) ^ 2 * (1 + a)) :=
    div_nonneg (by linarith [ha₀_mem.2])
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
        (by linarith [ha₀_mem.1]))
  linarith [mul_nonpos_of_nonneg_of_nonpos hfac_nn
    (halfSpaceG_nonpos_of_le_eight_ninths hbeta.2 ⟨ha₀_mem.1, ha₀_mem.2.le⟩)]

/-- Area-improved half-space Bohr inequality at the sharp weight $\beta = 8 / 9$: for every left
slice regular $f : \mathbb{B} \to \Pi$ with real constant term $f(0) = \mathrm{Re}(f(0)) \cdot 1$
and $\mathrm{Re}(f(0)) \in [0, 1)$, $\mathcal{F}_{8/9, f}(x) \le 1$ for
$\|x\| \le 1 / (5 - 2 \mathrm{Re}(f(0)))$. -/
theorem theorem_1_7_halfSpace_area
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f unitBall)
    (hre : ∀ x ∈ unitBall, f x ∈ halfSpacePi)
    (ha₀_real : f 0 = (f 0).fst.re • (1 : DivisionOctonionReal))
    (ha₀_mem : (f 0).fst.re ∈ Set.Ico (0 : ℝ) 1)
    {x : DivisionOctonionReal} (hx : ‖x‖ ≤ halfSpaceRadius (f 0).fst.re) :
    bohrFunctionalF (8 / 9) f x ≤ 1 :=
  theorem_1_7_halfSpace_area_of_le ⟨by norm_num, le_rfl⟩ hf hre ha₀_real ha₀_mem hx

/-- Exact evaluation of `areaWeightedSum` on `sliceHalfSpaceExtremal a` for $a \le 1$ and
$x \in \mathbb{B}$. -/
theorem areaWeightedSum_sliceHalfSpaceExtremal
    {a : ℝ} (ha : a ≤ 1) {x : DivisionOctonionReal} (hx : x ∈ unitBall) :
    areaWeightedSum (sliceHalfSpaceExtremal a) x =
      4 * (1 - a) ^ 2 * (‖x‖ ^ 2 / (1 - ‖x‖ ^ 2) ^ 2) := by
  have hterm : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
      ‖pow x (k + 1) * sliceMaclaurinCoeff (sliceHalfSpaceExtremal a) (k + 1)‖ ^ 2) =
      fun k : ℕ ↦ (4 * (1 - a) ^ 2) * (((k + 1 : ℕ) : ℝ) * ‖x‖ ^ (2 * (k + 1))) := by
    ext k
    rw [norm_pow_mul_sliceMaclaurinCoeff_halfSpaceExtremal ha x k, mul_pow,
      ← _root_.pow_mul, mul_comm (k + 1) 2]; ring
  rw [areaWeightedSum_def, hterm, tsum_mul_left,
    tsum_nat_mul_geom_sq_succ_eq (norm_nonneg x) (mem_unitBall_iff.mp hx)]

/-- Exact evaluation of `bohrFunctionalF beta (sliceHalfSpaceExtremal a) x` at
$\|x\| = R(a) = 1 / (5 - 2a)$. -/
theorem bohrFunctionalF_sliceHalfSpaceExtremal
    {beta a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    {x : DivisionOctonionReal} (hx : x ∈ unitBall) (hxr : ‖x‖ = halfSpaceRadius a) :
    bohrFunctionalF beta (sliceHalfSpaceExtremal a) x =
      1 + (1 - a) / (4 * (2 - a) ^ 2 * (3 - a) ^ 2 * (1 + a)) * halfSpaceG beta a := by
  rw [bohrFunctionalF_def, bohrFunctionalE_sliceHalfSpaceExtremal ha hx,
    areaWeightedSum_sliceHalfSpaceExtremal ha.2.le hx, hxr]
  exact bohrFunctionalF_majorant_eq_G ha

/-- Sharpness of the constant $\beta = 8 / 9$: for every $\beta > 8 / 9$, there exist
$a \in (0, 1)$ and $x \in \mathbb{B}$ with $\|x\| = R(a)$ such that
$\mathcal{F}_{\beta, g_a}(x) > 1$. -/
theorem theorem_1_7_sharp {beta : ℝ} (hbeta : (8 / 9 : ℝ) < beta) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ x ∈ unitBall,
      ‖x‖ = halfSpaceRadius a ∧ 1 < bohrFunctionalF beta (sliceHalfSpaceExtremal a) x := by
  set δ : ℝ := min (1 / 2) ((9 * beta - 8) / 100)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_bd : δ ≤ (9 * beta - 8) / 100 := min_le_right _ _
  set a : ℝ := 1 - δ
  have ha_oo : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set r : ℝ := halfSpaceRadius a
  have hr_pos : 0 < r := halfSpaceRadius_pos ha_oo.2.le
  set x : DivisionOctonionReal := r • (1 : DivisionOctonionReal)
  have hx_norm : ‖x‖ = r := by rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg hr_pos.le]
  have hx_ball : x ∈ unitBall := mem_unitBall_iff.mpr <|
    hx_norm.trans_lt (lt_of_le_of_lt (halfSpaceRadius_le_one_third ha_oo.2.le) (by norm_num))
  refine ⟨a, ha_oo, x, hx_ball, hx_norm, ?_⟩
  rw [bohrFunctionalF_sliceHalfSpaceExtremal ⟨ha_oo.1.le, ha_oo.2⟩ hx_ball hx_norm]
  have hG_id : halfSpaceG beta a =
      (1 - a) * ((beta - 8 / 9) * (1 + a) * (5 - 2 * a) ^ 2 -
        (2 / 9) * (1 - a) * (18 * a ^ 3 - 92 * a ^ 2 + 87 * a + 89)) := by
    rw [halfSpaceG_def]; ring
  have hterm1 : 9 * beta - 8 ≤ (beta - 8 / 9) * (1 + a) * (5 - 2 * a) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left
      (by nlinarith [ha_oo.1, ha_oo.2] : (9 : ℝ) ≤ (1 + a) * (5 - 2 * a) ^ 2)
      (show 0 ≤ beta - 8 / 9 by linarith)]
  have hpoly_ub : 18 * a ^ 3 - 92 * a ^ 2 + 87 * a + 89 ≤ 200 := by
    have ha3 : a ^ 3 ≤ 1 := by nlinarith [ha_oo.1, ha_oo.2, sq_nonneg a]
    nlinarith [ha_oo.1, ha_oo.2, sq_nonneg a]
  have hterm2 : (2 / 9 : ℝ) * (1 - a) * (18 * a ^ 3 - 92 * a ^ 2 + 87 * a + 89) ≤
      (4 / 9) * (9 * beta - 8) := by
    have h1 := mul_le_mul_of_nonneg_left hpoly_ub (show 0 ≤ (2 / 9 : ℝ) * δ by positivity)
    rw [show 1 - a = δ by dsimp [a]; ring]; linarith
  have hG_pos : 0 < halfSpaceG beta a := by
    rw [hG_id]
    exact mul_pos (by linarith [ha_oo.2]) (by linarith)
  have hfac_pos : 0 < (1 - a) / (4 * (2 - a) ^ 2 * (3 - a) ^ 2 * (1 + a)) :=
    div_pos (by linarith [ha_oo.2])
      (mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith [ha_oo.2])))
        (sq_pos_of_pos (by linarith [ha_oo.2]))) (by linarith [ha_oo.1]))
  linarith [mul_pos hfac_pos hG_pos]

/-- Existential form of sharpness for $\beta = 8 / 9$: for every $\beta > 8 / 9$, there exist a
left slice regular function $f : \mathbb{B} \to \Pi$ with real constant term
$f(0) = \mathrm{Re}(f(0)) \cdot 1$, $\mathrm{Re}(f(0)) \in [0, 1)$, and a point $x \in \mathbb{O}$
with $\|x\| \le R(\mathrm{Re}(f(0)))$ such that $\mathcal{F}_{\beta, f}(x) > 1$. -/
theorem theorem_1_7_sharp_exists {beta : ℝ} (hbeta : (8 / 9 : ℝ) < beta) :
    ∃ f : DivisionOctonionReal → DivisionOctonionReal,
      IsLeftSliceRegularOn f unitBall ∧
      (∀ y ∈ unitBall, f y ∈ halfSpacePi) ∧
      f 0 = (f 0).fst.re • (1 : DivisionOctonionReal) ∧
      (f 0).fst.re ∈ Set.Ico (0 : ℝ) 1 ∧
      ∃ x : DivisionOctonionReal,
        ‖x‖ ≤ halfSpaceRadius (f 0).fst.re ∧ 1 < bohrFunctionalF beta f x := by
  obtain ⟨a, ha, x, _, hxr, hgt⟩ := theorem_1_7_sharp hbeta
  have h0_re : (sliceHalfSpaceExtremal a 0).fst.re = a := by
    simp [sliceHalfSpaceExtremal_zero, TauCeti.CayleyDickson.smul_fst,
      TauCeti.CayleyDickson.one_fst]
  refine ⟨sliceHalfSpaceExtremal a, isLeftSliceRegularOn_sliceHalfSpaceExtremal a,
    fun _ hy ↦ (re_sliceHalfSpaceExtremal_lt_one ha.2 hy).le, ?_, ?_, x, ?_, hgt⟩
  · rw [h0_re, sliceHalfSpaceExtremal_zero]
  · rw [h0_re]; exact ⟨ha.1.le, ha.2⟩
  · rw [h0_re, hxr]

end HalfSpaceBohrF

end Papers.arxiv_2507_01981
