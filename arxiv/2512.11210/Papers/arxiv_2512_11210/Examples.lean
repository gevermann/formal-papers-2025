module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Anna L. Mazzucato, Helena J. Nussenzveig Lopes, "Pseudomeasure distributions for
   nonseparable, nonlocal mean field games", arXiv:2512.11210 (v1),
   https://arxiv.org/abs/2512.11210v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11210.Assumptions

import all Papers.arxiv_2512_11210.Assumptions
import Mathlib.Data.Fintype.Pi
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Examples of Nonlocal Hamiltonians and Smoothing Payoff Operators

This module formalizes the four Hamiltonian and terminal-payoff examples from Section 3
(`assumptionsSection`) of `arXiv:2512.11210v1` under standard Lean axioms:
Example 1 (`firstExample`, $f_1 = g_1 = f_2 = |v|^2$, $g_2 = 2v$), Example 2 ($f_1 = f_2 = 1$,
$g_1 = |v|^2$, $g_2 = 2v$), Example 3 ($G(m, x) = (\chi_n m)^2 \sin(x_1 + \dots + x_d)$), and
Example 4 ($G(m) = L^\gamma m$ with symbol $(1 + |k|^{1 + d + \gamma})^{-1}$ for $\gamma > 0$).

## Main declarations

* `Papers.arxiv_2512_11210.example1NormSqScale`, `Papers.arxiv_2512_11210.example1TwoSMul`,
  `Papers.arxiv_2512_11210.isPowerLipschitz_normSq`,
  `Papers.arxiv_2512_11210.isPowerLipschitz_example1TwoSMul`,
  `Papers.arxiv_2512_11210.hamiltonianAssumptionAt_example1`,
  `Papers.arxiv_2512_11210.hamiltonianScaleAssumption_example1`,
  `Papers.arxiv_2512_11210.nonlocalHamiltonian1_example1_apply`,
  `Papers.arxiv_2512_11210.nonlocalHamiltonian2_example1_coord_apply`,
  `Papers.arxiv_2512_11210.spaceTimePairing_normSq_eq_integral`
* `Papers.arxiv_2512_11210.isPowerLipschitz_const_one`,
  `Papers.arxiv_2512_11210.hamiltonianAssumptionAt_example2`,
  `Papers.arxiv_2512_11210.hamiltonianScaleAssumption_example2`,
  `Papers.arxiv_2512_11210.nonlocalHamiltonian1_example2_of_unit_mass`,
  `Papers.arxiv_2512_11210.nonlocalHamiltonian2_example2_of_unit_mass`
* `Papers.arxiv_2512_11210.fourierTruncate`, `Papers.arxiv_2512_11210.diagSinC1`,
  `Papers.arxiv_2512_11210.example3Payoff`, `Papers.arxiv_2512_11210.payoffAssumption_example3`
* `Papers.arxiv_2512_11210.besselSmoothingConst`, `Papers.arxiv_2512_11210.besselSmoothing`,
  `Papers.arxiv_2512_11210.norm_besselSmoothing_le`,
  `Papers.arxiv_2512_11210.payoffAssumption_smul_besselSmoothing`,
  `Papers.arxiv_2512_11210.payoffAssumption_besselSmoothing`

## Source correspondence

* Section `assumptionsSection` (`firstExample` and the three subsequent Hamiltonian and payoff
  examples) of `arXiv:2512.11210v1`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped Real ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2512_11210

/-! ### 1. Example 1: Quartic-in-Velocity Nonlocal Hamiltonian (`firstExample`) -/

private lemma summable_spaceTimeFourierCoeff_of_not_nonneg {d : ℕ} {T β : ℝ} (hβ : ¬ 0 ≤ β)
    (u : C(Torus d × Set.Icc (0 : ℝ) T, ℝ)) :
    Summable fun k : Fin d → ℤ ↦ Real.exp (β * freqNorm k) * ‖spaceTimeFourierCoeff u k‖ := by
  have hexp : Summable fun k : Fin d → ℤ ↦ Real.exp (β * freqNorm k) * ‖u‖ :=
    ((summable_exp_neg_mul_freqNorm (d := d) (neg_pos.2 (lt_of_not_ge hβ))).mul_right ‖u‖).congr
      fun _ ↦ by rw [neg_neg]
  exact Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_left (norm_spaceTimeFourierCoeff_le u k) (Real.exp_nonneg _)) hexp

/-- Scale-indexed squared Euclidean norm $v \mapsto |v|^2 = \sum_{i=1}^d v_i^2$ on
$(\mathcal{B}_\beta)^d$, agreeing with `VecSpaceTimeWiener.normSq hβ` for $\beta \ge 0$
(`\label{firstExample}`, `arXiv:2512.11210v1`). -/
def example1NormSqScale {d : ℕ} {T : ℝ} (β : ℝ) (v : VecSpaceTimeWiener d T β) :
    SpaceTimeWiener d T β :=
  if hβ : 0 ≤ β then VecSpaceTimeWiener.normSq hβ v
  else ⟨∑ i : Fin d, (v i).toContinuousMap * (v i).toContinuousMap,
    summable_spaceTimeFourierCoeff_of_not_nonneg hβ _⟩

/-- For $\beta \ge 0$, `example1NormSqScale β` coincides with `VecSpaceTimeWiener.normSq hβ`. -/
theorem example1NormSqScale_eq_normSq {d : ℕ} {T β : ℝ} (hβ : 0 ≤ β) :
    example1NormSqScale (d := d) (T := T) β = VecSpaceTimeWiener.normSq hβ := by
  funext v; simp [example1NormSqScale, hβ]

@[simp] theorem example1NormSqScale_apply {d : ℕ} {T : ℝ} (β : ℝ) (v : VecSpaceTimeWiener d T β)
    (p : Torus d × Set.Icc (0 : ℝ) T) : example1NormSqScale β v p = ∑ i : Fin d, v i p ^ 2 := by
  unfold example1NormSqScale; split_ifs with hβ
  · exact VecSpaceTimeWiener.normSq_apply hβ v p
  · rw [SpaceTimeWiener.mk_apply, ContinuousMap.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ContinuousMap.mul_apply, SpaceTimeWiener.coe_toContinuousMap, sq]

@[simp] theorem castLE_example1NormSqScale {d : ℕ} {T β β' : ℝ} (h : β ≤ β')
    (v : VecSpaceTimeWiener d T β') :
    SpaceTimeWiener.castLE h (example1NormSqScale β' v) =
      example1NormSqScale β (VecSpaceTimeWiener.castLE h v) := by ext p; simp

/-- Scale-indexed velocity doubling map $g_2(v) = 2v$ on $(\mathcal{B}_\beta)^d$
(`\label{firstExample}`, `arXiv:2512.11210v1`). -/
def example1TwoSMul {d : ℕ} {T : ℝ} (β : ℝ) (v : VecSpaceTimeWiener d T β) :
    VecSpaceTimeWiener d T β := (2 : ℝ) • v

theorem example1TwoSMul_def {d : ℕ} {T : ℝ} (β : ℝ) (v : VecSpaceTimeWiener d T β) :
    example1TwoSMul β v = (2 : ℝ) • v := by rfl
@[simp] theorem example1TwoSMul_coord_apply {d : ℕ} {T : ℝ} (β : ℝ) (v : VecSpaceTimeWiener d T β)
    (i : Fin d) (p : Torus d × Set.Icc (0 : ℝ) T) : example1TwoSMul β v i p = 2 * v i p := by
  simp [example1TwoSMul]
@[simp] theorem castLE_example1TwoSMul {d : ℕ} {T β β' : ℝ} (h : β ≤ β')
    (v : VecSpaceTimeWiener d T β') :
    VecSpaceTimeWiener.castLE h (example1TwoSMul β' v) =
      example1TwoSMul β (VecSpaceTimeWiener.castLE h v) :=
  (VecSpaceTimeWiener.castLE h).map_smul 2 v

/-- Power-growth and local Lipschitz bounds for $v \mapsto |v|^2$ ($\beta \ge 0$) with exact
constants $(1, 2, 1, 1)$ (`\label{firstExample}`, `arXiv:2512.11210v1`). -/
theorem isPowerLipschitz_normSq {d : ℕ} {T β : ℝ} (hβ : 0 ≤ β) :
    IsPowerLipschitz (VecSpaceTimeWiener.normSq (d := d) (T := T) hβ) 1 2 1 1 := by
  rw [isPowerLipschitz_iff]
  refine ⟨zero_le_one, by norm_num, zero_le_one, zero_le_one, fun v ↦ ?_, fun v₁ v₂ ↦ ?_⟩
  · rw [one_mul, Real.rpow_two]; exact VecSpaceTimeWiener.norm_normSq_le hβ v
  · rw [one_mul, Real.rpow_one, Real.rpow_one]; exact VecSpaceTimeWiener.norm_normSq_sub_le hβ v₁ v₂

/-- Power-growth and local Lipschitz bounds for `example1NormSqScale β` ($\beta \ge 0$). -/
theorem isPowerLipschitz_example1NormSqScale {d : ℕ} {T β : ℝ} (hβ : 0 ≤ β) :
    IsPowerLipschitz (example1NormSqScale (d := d) (T := T) β) 1 2 1 1 := by
  rw [example1NormSqScale_eq_normSq hβ]; exact isPowerLipschitz_normSq hβ

/-- Power-growth and local Lipschitz bounds for $g_2(v) = 2v$ with exact constants $(2, 1, 1, 0)$
(`\label{firstExample}`, `arXiv:2512.11210v1`). -/
theorem isPowerLipschitz_example1TwoSMul {d : ℕ} {T : ℝ} (β : ℝ) :
    IsPowerLipschitz (example1TwoSMul (d := d) (T := T) β) 2 1 1 0 := by
  rw [isPowerLipschitz_iff]
  refine ⟨by norm_num, zero_le_one, zero_le_one, le_rfl, fun v ↦ ?_, fun v₁ v₂ ↦ ?_⟩
  · rw [example1TwoSMul_def, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_one]
  · rw [example1TwoSMul_def, example1TwoSMul_def, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_zero, Real.rpow_zero]; linarith

/-- Assumption 1 (`HamiltonianAssumptionAt`) for Example 1 (`\label{firstExample}`,
`arXiv:2512.11210v1`) at weight $\beta = \alpha T$ ($T \ge 0$, $\alpha \ge 0$). -/
theorem hamiltonianAssumptionAt_example1 {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α) :
    HamiltonianAssumptionAt
      (VecSpaceTimeWiener.normSq (d := d) (T := T) (mul_nonneg hα hT))
      (VecSpaceTimeWiener.normSq (d := d) (T := T) (mul_nonneg hα hT))
      (VecSpaceTimeWiener.normSq (d := d) (T := T) (mul_nonneg hα hT))
      (example1TwoSMul (d := d) (T := T) (α * T)) 1 2 1 1 1 2 1 1 1 2 1 1 2 1 1 0 :=
  ⟨isPowerLipschitz_normSq (mul_nonneg hα hT), isPowerLipschitz_normSq (mul_nonneg hα hT),
    isPowerLipschitz_normSq (mul_nonneg hα hT), isPowerLipschitz_example1TwoSMul (α * T)⟩

/-- Scale-wide Assumption 1 (`HamiltonianScaleAssumption`) for Example 1 (`\label{firstExample}`,
`arXiv:2512.11210v1`) when $T \ge 0$. -/
theorem hamiltonianScaleAssumption_example1 {d : ℕ} {T : ℝ} (hT : 0 ≤ T) :
    HamiltonianScaleAssumption
      (example1NormSqScale (d := d) (T := T)) (example1NormSqScale (d := d) (T := T))
      (example1NormSqScale (d := d) (T := T)) (example1TwoSMul (d := d) (T := T)) := by
  refine ⟨fun h v ↦ ⟨castLE_example1NormSqScale h v, castLE_example1NormSqScale h v,
    castLE_example1NormSqScale h v, castLE_example1TwoSMul h v⟩, fun α hα ↦ ?_⟩
  have hβ : 0 ≤ α * T := mul_nonneg hα.1 hT
  exact ⟨⟨1, 2, 1, 1, isPowerLipschitz_example1NormSqScale hβ⟩,
    ⟨1, 2, 1, 1, isPowerLipschitz_example1NormSqScale hβ⟩,
    ⟨1, 2, 1, 1, isPowerLipschitz_example1NormSqScale hβ⟩,
    ⟨2, 1, 1, 0, isPowerLipschitz_example1TwoSMul (α * T)⟩⟩

/-- Pointwise evaluation $H_1(v, m) = |v|^2 \int_{\mathbb{T}^d} |v|^2 m\,dx$ in Example 1
(`\label{firstExample}`, `arXiv:2512.11210v1`). -/
theorem nonlocalHamiltonian1_example1_apply {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (v : VecSpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α)
    (p : Torus d × Set.Icc (0 : ℝ) T) :
    nonlocalHamiltonian1 hT hα (VecSpaceTimeWiener.normSq (mul_nonneg hα hT))
        (VecSpaceTimeWiener.normSq (mul_nonneg hα hT)) v m p =
      (∑ i : Fin d, v i p ^ 2) *
        spaceTimePairing hT hα (VecSpaceTimeWiener.normSq (mul_nonneg hα hT) v) m p.2 := by
  rw [nonlocalHamiltonian1_apply, VecSpaceTimeWiener.normSq_apply, mul_comm]

/-- Coordinatewise evaluation $H_2(v, m) = 2v \int_{\mathbb{T}^d} |v|^2 m\,dx$ in Example 1
(`\label{firstExample}`, `arXiv:2512.11210v1`). -/
theorem nonlocalHamiltonian2_example1_coord_apply {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (v : VecSpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α)
    (i : Fin d) (p : Torus d × Set.Icc (0 : ℝ) T) :
    nonlocalHamiltonian2 hT hα (VecSpaceTimeWiener.normSq (mul_nonneg hα hT))
        (example1TwoSMul (α * T)) v m i p =
      2 * v i p *
        spaceTimePairing hT hα (VecSpaceTimeWiener.normSq (mul_nonneg hα hT) v) m p.2 := by
  rw [nonlocalHamiltonian2_coord_apply, example1TwoSMul_coord_apply, mul_comm]

/-- For $\alpha > 0$ and $t > 0$, the spatial pairing $\int_{\mathbb{T}^d} |v|^2 m\,dx$ equals the
Haar integral against the smooth density of $m(\cdot, t)$. -/
theorem spaceTimePairing_normSq_eq_integral {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 < α)
    (v : VecSpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α)
    (t : Set.Icc (0 : ℝ) T) (ht : 0 < (t : ℝ)) :
    spaceTimePairing hT hα.le (VecSpaceTimeWiener.normSq (mul_nonneg hα.le hT) v) m t =
      ∫ x : Torus d, (∑ i : Fin d, v i (x, t) ^ 2) *
        (m.slice t).toContinuousMapOfPos (mul_pos hα ht) x ∂(torusHaar d) := by
  rw [spaceTimePairing_apply, PseudomeasureSpace.dualPairing_toContinuousMapOfPos (mul_pos hα ht)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp)

/-! ### 2. Example 2: Quadratic Velocity Hamiltonian -/

/-- Power-growth and Lipschitz bounds for $v \mapsto 1 \in \mathcal{B}_\beta$ ($T \ge 0$) with
constants $(1, 0, \tilde{c}, 0)$ for any $\tilde{c} \ge 0$ (Section `assumptionsSection` of
`arXiv:2512.11210v1`). -/
theorem isPowerLipschitz_const_one {d : ℕ} {T β cTilde : ℝ} (hT : 0 ≤ T) (hcTilde : 0 ≤ cTilde) :
    IsPowerLipschitz
      (fun _ : VecSpaceTimeWiener d T β ↦ (1 : SpaceTimeWiener d T β)) 1 0 cTilde 0 := by
  rw [isPowerLipschitz_iff]
  refine ⟨zero_le_one, le_rfl, hcTilde, le_rfl, fun v ↦ ?_, fun v₁ v₂ ↦ ?_⟩
  · rw [SpaceTimeWiener.norm_one_eq_of_nonneg hT, Real.rpow_zero, mul_one]
  · rw [sub_self, norm_zero, Real.rpow_zero, Real.rpow_zero]; positivity

/-- Assumption 1 (`HamiltonianAssumptionAt`) for Example 2 ($f_1 = f_2 = 1$, $g_1(v) = |v|^2$,
$g_2(v) = 2v$) for any $\tilde{c} \ge 0$ (Section `assumptionsSection` of `arXiv:2512.11210v1`). -/
theorem hamiltonianAssumptionAt_example2 {d : ℕ} {T α cTilde : ℝ}
    (hT : 0 ≤ T) (hα : 0 ≤ α) (hcTilde : 0 ≤ cTilde) :
    HamiltonianAssumptionAt
      (fun _ : VecSpaceTimeWiener d T (α * T) ↦ (1 : SpaceTimeWiener d T (α * T)))
      (fun _ : VecSpaceTimeWiener d T (α * T) ↦ (1 : SpaceTimeWiener d T (α * T)))
      (VecSpaceTimeWiener.normSq (d := d) (T := T) (mul_nonneg hα hT))
      (example1TwoSMul (d := d) (T := T) (α * T)) 1 0 cTilde 0 1 2 1 1 1 0 cTilde 0 2 1 1 0 :=
  ⟨isPowerLipschitz_const_one hT hcTilde, isPowerLipschitz_normSq (mul_nonneg hα hT),
    isPowerLipschitz_const_one hT hcTilde, isPowerLipschitz_example1TwoSMul (α * T)⟩

/-- Scale-wide Assumption 1 (`HamiltonianScaleAssumption`) for Example 2 when $T \ge 0$. -/
theorem hamiltonianScaleAssumption_example2 {d : ℕ} {T : ℝ} (hT : 0 ≤ T) :
    HamiltonianScaleAssumption
      (fun (β : ℝ) (_ : VecSpaceTimeWiener d T β) ↦ (1 : SpaceTimeWiener d T β))
      (fun (β : ℝ) (_ : VecSpaceTimeWiener d T β) ↦ (1 : SpaceTimeWiener d T β))
      (example1NormSqScale (d := d) (T := T)) (example1TwoSMul (d := d) (T := T)) := by
  have hcast1 : ∀ {β β' : ℝ} (h : β ≤ β'),
      SpaceTimeWiener.castLE h (1 : SpaceTimeWiener d T β') = (1 : SpaceTimeWiener d T β) :=
    fun _ ↦ by ext p; simp
  refine ⟨fun h v ↦ ⟨hcast1 h, hcast1 h, castLE_example1NormSqScale h v,
    castLE_example1TwoSMul h v⟩, fun α hα ↦ ?_⟩
  have hβ : 0 ≤ α * T := mul_nonneg hα.1 hT
  exact ⟨⟨1, 0, 1, 0, isPowerLipschitz_const_one hT zero_le_one⟩,
    ⟨1, 2, 1, 1, isPowerLipschitz_example1NormSqScale hβ⟩,
    ⟨1, 0, 1, 0, isPowerLipschitz_const_one hT zero_le_one⟩,
    ⟨2, 1, 1, 0, isPowerLipschitz_example1TwoSMul (α * T)⟩⟩

/-- Pairing $1 \in \mathcal{B}_{\alpha T}$ against $m \in \mathcal{PM}^\alpha$ extracts
$\mathrm{Re}\,\hat{m}_0(t)$. -/
theorem spaceTimePairing_one_left {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (m : SpaceTimePseudomeasure d T α) (t : Set.Icc (0 : ℝ) T) :
    spaceTimePairing hT hα (1 : SpaceTimeWiener d T (α * T)) m t = (m.coeff 0 t).re := by
  have hC := coe_spaceTimePairing_apply hT hα (1 : SpaceTimeWiener d T (α * T)) m t
  have hmode (k : Fin d → ℤ) :
      spaceTimeFourierCoeff (1 : SpaceTimeWiener d T (α * T)).toContinuousMap k t =
        (Pi.single 0 1 : (Fin d → ℤ) → ℂ) k := by
    rw [spaceTimeFourierCoeff_apply]
    have hfn : (fun x : Torus d ↦ (1 : SpaceTimeWiener d T (α * T)).toContinuousMap (x, t)) =
        ((1 : WienerSpace d 0) : Torus d → ℝ) := by ext x; simp
    rw [hfn, WienerSpace.torusFourierCoeff_one]
  simp_rw [hmode] at hC
  rw [tsum_eq_single (0 : Fin d → ℤ) (fun k hk ↦ by rw [Pi.single_eq_of_ne hk, zero_mul]),
    Pi.single_eq_same, one_mul, neg_zero] at hC
  simpa using congrArg Complex.re hC

/-- When $\hat{m}_0(t) = 1$ for all $t$, Example 2 yields $H_1(v, m) = |v|^2$ (Section
`assumptionsSection` of `arXiv:2512.11210v1`). -/
theorem nonlocalHamiltonian1_example2_of_unit_mass {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (v : VecSpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α)
    (hm : ∀ t : Set.Icc (0 : ℝ) T, m.coeff 0 t = 1) :
    nonlocalHamiltonian1 hT hα (fun _ ↦ (1 : SpaceTimeWiener d T (α * T)))
        (VecSpaceTimeWiener.normSq (mul_nonneg hα hT)) v m =
      VecSpaceTimeWiener.normSq (mul_nonneg hα hT) v := by
  ext p; rw [nonlocalHamiltonian1_apply, spaceTimePairing_one_left hT hα m p.2, hm p.2,
    Complex.one_re, one_mul]

/-- When $\hat{m}_0(t) = 1$ for all $t$, Example 2 yields $H_2(v, m) = 2v$ (Section
`assumptionsSection` of `arXiv:2512.11210v1`). -/
theorem nonlocalHamiltonian2_example2_of_unit_mass {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α)
    (v : VecSpaceTimeWiener d T (α * T)) (m : SpaceTimePseudomeasure d T α)
    (hm : ∀ t : Set.Icc (0 : ℝ) T, m.coeff 0 t = 1) :
    nonlocalHamiltonian2 hT hα (fun _ ↦ (1 : SpaceTimeWiener d T (α * T)))
        (example1TwoSMul (α * T)) v m = example1TwoSMul (α * T) v := by
  ext i p; rw [nonlocalHamiltonian2_coord_apply, spaceTimePairing_one_left hT hα m p.2, hm p.2,
    Complex.one_re, one_mul]

/-! ### 3. Smoothing Fourier Multiplier Infrastructure and Example 3 -/

private lemma summable_norm_of_c1Weight_summable {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {c : (Fin d → ℤ) → ℂ}
    (hw : Summable fun k : Fin d → ℤ ↦ (1 + freqNorm k) * Real.exp (β * freqNorm k) * ‖c k‖) :
    Summable fun k : Fin d → ℤ ↦ ‖c k‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ by
      have h1k : (1 : ℝ) ≤ 1 + freqNorm k := le_add_of_nonneg_right (freqNorm_nonneg k)
      have h1 : (1 : ℝ) ≤ (1 + freqNorm k) * Real.exp (β * freqNorm k) :=
        (Real.one_le_exp (mul_nonneg hβ (freqNorm_nonneg k))).trans <| by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h1k (Real.exp_nonneg _)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (norm_nonneg (c k))) hw
private lemma multiplier_c1Weight_term {d : ℕ} {β : ℝ} {σ : (Fin d → ℤ) → ℝ}
    (hσ0 : ∀ k, 0 ≤ σ k) (m : PseudomeasureSpace d β) (k : Fin d → ℤ) :
    (1 + freqNorm k) * Real.exp (β * freqNorm k) * ‖(σ k : ℂ) * m.coeff k‖ =
      ((1 + freqNorm k) * σ k) * (Real.exp (β * freqNorm k) * ‖m.coeff k‖) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hσ0 k)]; ring
private lemma summable_multiplier_c1Weight {d : ℕ} {β : ℝ} {σ : (Fin d → ℤ) → ℝ}
    (hσ0 : ∀ k, 0 ≤ σ k) (hsum : Summable fun k : Fin d → ℤ ↦ (1 + freqNorm k) * σ k)
    (m : PseudomeasureSpace d β) :
    Summable fun k : Fin d → ℤ ↦
      (1 + freqNorm k) * Real.exp (β * freqNorm k) * ‖(σ k : ℂ) * m.coeff k‖ :=
  Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (mul_nonneg (by linarith [freqNorm_nonneg k]) (Real.exp_nonneg _))
      (norm_nonneg _))
    (fun k ↦ (multiplier_c1Weight_term hσ0 m k).le.trans <|
      mul_le_mul_of_nonneg_left (m.exp_mul_norm_coeff_le_norm k)
        (mul_nonneg (by linarith [freqNorm_nonneg k]) (hσ0 k))) (hsum.mul_right ‖m‖)
private def fourierMultiplierRaw {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) {σ : (Fin d → ℤ) → ℝ}
    (hσ0 : ∀ k, 0 ≤ σ k) (hσ_neg : ∀ k, σ (-k) = σ k)
    (hsum : Summable fun k : Fin d → ℤ ↦ (1 + freqNorm k) * σ k)
    (m : PseudomeasureSpace d β) : WienerC1Space d β where
  toContinuousMap := synthesizeRealContinuous (fun k ↦ (σ k : ℂ) * m.coeff k)
    (summable_norm_of_c1Weight_summable hβ (summable_multiplier_c1Weight hσ0 hsum m))
  summable_fourierCoeff := by
    rw [torusFourierCoeff_synthesizeRealContinuous
      (summable_norm_of_c1Weight_summable hβ (summable_multiplier_c1Weight hσ0 hsum m))
      (fun k ↦ by rw [hσ_neg k, m.conj_coeff k, map_mul, conj_ofReal])]
    exact summable_multiplier_c1Weight hσ0 hsum m
private lemma coeff_fourierMultiplierRaw {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) {σ : (Fin d → ℤ) → ℝ}
    (hσ0 : ∀ k, 0 ≤ σ k) (hσ_neg : ∀ k, σ (-k) = σ k)
    (hsum : Summable fun k : Fin d → ℤ ↦ (1 + freqNorm k) * σ k)
    (m : PseudomeasureSpace d β) (k : Fin d → ℤ) :
    torusFourierCoeff (fourierMultiplierRaw hβ hσ0 hσ_neg hsum m) k = (σ k : ℂ) * m.coeff k :=
  congr_fun (torusFourierCoeff_synthesizeRealContinuous
    (summable_norm_of_c1Weight_summable hβ (summable_multiplier_c1Weight hσ0 hsum m))
    (fun j ↦ by rw [hσ_neg j, m.conj_coeff j, map_mul, conj_ofReal])) k
private lemma norm_fourierMultiplierRaw_le {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) {σ : (Fin d → ℤ) → ℝ}
    (hσ0 : ∀ k, 0 ≤ σ k) (hσ_neg : ∀ k, σ (-k) = σ k)
    (hsum : Summable fun k : Fin d → ℤ ↦ (1 + freqNorm k) * σ k)
    {C : ℝ} (htsum : (∑' k : Fin d → ℤ, (1 + freqNorm k) * σ k) ≤ C)
    (m : PseudomeasureSpace d β) : ‖fourierMultiplierRaw hβ hσ0 hσ_neg hsum m‖ ≤ C * ‖m‖ := by
  rw [WienerC1Space.norm_def]
  refine ((fourierMultiplierRaw hβ hσ0 hσ_neg hsum m).summable_weight_mul_fourierCoeff.tsum_le_tsum
    (fun k ↦ ?_) (hsum.mul_right ‖m‖)).trans
    ((hsum.tsum_mul_right ‖m‖).le.trans (mul_le_mul_of_nonneg_right htsum (norm_nonneg m)))
  rw [coeff_fourierMultiplierRaw, multiplier_c1Weight_term hσ0 m k]
  exact mul_le_mul_of_nonneg_left (m.exp_mul_norm_coeff_le_norm k)
    (mul_nonneg (by linarith [freqNorm_nonneg k]) (hσ0 k))
private def fourierMultiplierC1 {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) {σ : (Fin d → ℤ) → ℝ}
    (hσ0 : ∀ k, 0 ≤ σ k) (hσ_neg : ∀ k, σ (-k) = σ k)
    (hsum : Summable fun k : Fin d → ℤ ↦ (1 + freqNorm k) * σ k)
    (C : ℝ) (htsum : (∑' k : Fin d → ℤ, (1 + freqNorm k) * σ k) ≤ C) :
    PseudomeasureSpace d β →L[ℝ] WienerC1Space d β :=
  LinearMap.mkContinuous
    { toFun := fourierMultiplierRaw hβ hσ0 hσ_neg hsum
      map_add' m₁ m₂ := WienerC1Space.ext_fourierCoeff <| funext fun k ↦ by
        change torusFourierCoeff (fourierMultiplierRaw hβ hσ0 hσ_neg hsum (m₁ + m₂)) k =
          torusFourierCoeff (⇑(fourierMultiplierRaw hβ hσ0 hσ_neg hsum m₁ +
            fourierMultiplierRaw hβ hσ0 hσ_neg hsum m₂)) k
        rw [WienerC1Space.coe_add, torusFourierCoeff_add (WienerC1Space.integrable _)
          (WienerC1Space.integrable _) k, coeff_fourierMultiplierRaw, coeff_fourierMultiplierRaw,
          coeff_fourierMultiplierRaw, PseudomeasureSpace.add_coeff, mul_add]
      map_smul' r m := WienerC1Space.ext_fourierCoeff <| funext fun k ↦ by
        change torusFourierCoeff (fourierMultiplierRaw hβ hσ0 hσ_neg hsum (r • m)) k =
          torusFourierCoeff (⇑(r • fourierMultiplierRaw hβ hσ0 hσ_neg hsum m)) k
        rw [WienerC1Space.coe_smul, torusFourierCoeff_smul, coeff_fourierMultiplierRaw,
          coeff_fourierMultiplierRaw, PseudomeasureSpace.smul_coeff]; ring }
    C (norm_fourierMultiplierRaw_le hβ hσ0 hσ_neg hsum htsum)
private lemma coeff_fourierMultiplierC1 {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) {σ : (Fin d → ℤ) → ℝ}
    (hσ0 : ∀ k, 0 ≤ σ k) (hσ_neg : ∀ k, σ (-k) = σ k)
    (hsum : Summable fun k : Fin d → ℤ ↦ (1 + freqNorm k) * σ k)
    (C : ℝ) (htsum : (∑' k : Fin d → ℤ, (1 + freqNorm k) * σ k) ≤ C)
    (m : PseudomeasureSpace d β) (k : Fin d → ℤ) :
    torusFourierCoeff (fourierMultiplierC1 hβ hσ0 hσ_neg hsum C htsum m) k =
      (σ k : ℂ) * m.coeff k := coeff_fourierMultiplierRaw hβ hσ0 hσ_neg hsum m k
private lemma norm_fourierMultiplierC1_le {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) {σ : (Fin d → ℤ) → ℝ}
    (hσ0 : ∀ k, 0 ≤ σ k) (hσ_neg : ∀ k, σ (-k) = σ k)
    (hsum : Summable fun k : Fin d → ℤ ↦ (1 + freqNorm k) * σ k)
    (C : ℝ) (htsum : (∑' k : Fin d → ℤ, (1 + freqNorm k) * σ k) ≤ C)
    (m : PseudomeasureSpace d β) :
    ‖fourierMultiplierC1 hβ hσ0 hσ_neg hsum C htsum m‖ ≤ C * ‖m‖ :=
  norm_fourierMultiplierRaw_le hβ hσ0 hσ_neg hsum htsum m

private def truncBox (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)
private lemma mem_truncBox_of_freqNorm_le {d n : ℕ} {k : Fin d → ℤ}
    (hk : freqNorm k ≤ (n : ℝ)) : k ∈ truncBox d n := by
  simp only [truncBox, Fintype.mem_piFinset, Finset.mem_Icc]; intro i
  exact abs_le.1 (by exact_mod_cast (abs_coord_le_freqNorm k i).trans hk)
private lemma card_truncBox (d n : ℕ) : (truncBox d n).card = (2 * n + 1) ^ d := by
  rw [truncBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]; congr 1; omega
private def truncSymbol (d n : ℕ) (k : Fin d → ℤ) : ℝ := if freqNorm k ≤ (n : ℝ) then 1 else 0
private lemma truncSymbol_nonneg (d n : ℕ) (k : Fin d → ℤ) : 0 ≤ truncSymbol d n k := by
  dsimp only [truncSymbol]; split_ifs <;> norm_num
private lemma truncSymbol_neg (d n : ℕ) (k : Fin d → ℤ) :
    truncSymbol d n (-k) = truncSymbol d n k := by simp [truncSymbol]
private lemma summable_truncSymbol (d n : ℕ) :
    Summable fun k : Fin d → ℤ ↦ (1 + freqNorm k) * truncSymbol d n k :=
  summable_of_ne_finset_zero (s := truncBox d n) fun k hk ↦ by
    simp [truncSymbol,
      show ¬ freqNorm k ≤ (n : ℝ) from fun hle ↦ hk (mem_truncBox_of_freqNorm_le hle)]
private lemma tsum_truncSymbol_le (d n : ℕ) :
    (∑' k : Fin d → ℤ, (1 + freqNorm k) * truncSymbol d n k) ≤
      ((2 * n + 1 : ℕ) ^ d : ℝ) * (1 + (n : ℝ)) := by
  rw [tsum_eq_sum (s := truncBox d n) fun k hk ↦ by
    simp [truncSymbol,
      show ¬ freqNorm k ≤ (n : ℝ) from fun hle ↦ hk (mem_truncBox_of_freqNorm_le hle)]]
  refine (Finset.sum_le_sum (g := fun _ ↦ 1 + (n : ℝ)) fun k _ ↦ ?_).trans_eq ?_
  · dsimp only [truncSymbol]; split_ifs with hle
    · linarith
    · rw [mul_zero]; positivity
  · rw [Finset.sum_const, card_truncBox, nsmul_eq_mul, Nat.cast_pow]

/-- Sharp Fourier cutoff $\chi_n : PM^\beta(\mathbb{T}^d) \toL[\mathbb{R}] B_{1,\beta}$
($\beta \ge 0$) zeroing out modes with $|k| > n$ (Section `assumptionsSection` of
`arXiv:2512.11210v1`). -/
def fourierTruncate {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    PseudomeasureSpace d β →L[ℝ] WienerC1Space d β :=
  fourierMultiplierC1 hβ (truncSymbol_nonneg d n) (truncSymbol_neg d n) (summable_truncSymbol d n)
    (((2 * n + 1 : ℕ) ^ d : ℝ) * (1 + (n : ℝ))) (tsum_truncSymbol_le d n)

@[simp] theorem torusFourierCoeff_fourierTruncate {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (n : ℕ)
    (m : PseudomeasureSpace d β) (k : Fin d → ℤ) :
    torusFourierCoeff (fourierTruncate hβ n m) k =
      if freqNorm k ≤ (n : ℝ) then m.coeff k else 0 := by
  rw [fourierTruncate, coeff_fourierMultiplierC1]; dsimp only [truncSymbol]; split_ifs <;> simp

/-- Explicit operator norm bound for $\chi_n : PM^\beta \toL[\mathbb{R}] B_{1,\beta}$. -/
theorem norm_fourierTruncate_le {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (n : ℕ)
    (m : PseudomeasureSpace d β) :
    ‖fourierTruncate hβ n m‖ ≤ ((2 * n + 1 : ℕ) ^ d : ℝ) * (1 + (n : ℝ)) * ‖m‖ :=
  norm_fourierMultiplierC1_le hβ (truncSymbol_nonneg d n) (truncSymbol_neg d n)
    (summable_truncSymbol d n) _ (tsum_truncSymbol_le d n) m

private def diagFreq (d : ℕ) : Fin d → ℤ := fun _ ↦ 1
private lemma freqNorm_diagFreq (d : ℕ) : freqNorm (diagFreq d) = Real.sqrt d := by
  have hsq : freqNorm (diagFreq d) ^ 2 = d := by rw [freqNorm_sq]; simp [diagFreq]
  rw [← Real.sqrt_sq (freqNorm_nonneg (diagFreq d)), hsq]
private def diagSinMap (d : ℕ) : C(Torus d, ℝ) where
  toFun x := (torusFourier (diagFreq d) x).im
  continuous_toFun := Complex.continuous_im.comp (torusFourier (diagFreq d)).continuous
private lemma torusFourierCoeff_diagSinMap (d : ℕ) (k : Fin d → ℤ) :
    torusFourierCoeff (diagSinMap d) k =
      (-Complex.I / 2) * (Pi.single (diagFreq d) 1 : (Fin d → ℤ) → ℂ) k +
        (Complex.I / 2) * (Pi.single (-diagFreq d) 1 : (Fin d → ℤ) → ℂ) k := by
  let k₀ := diagFreq d
  let seq : (Fin d → ℤ) → ℂ := fun m ↦
    (-Complex.I / 2) * (Pi.single k₀ 1 : (Fin d → ℤ) → ℂ) m +
      (Complex.I / 2) * (Pi.single (-k₀) 1 : (Fin d → ℤ) → ℂ) m
  have hsum : Summable fun m : Fin d → ℤ ↦ ‖seq m‖ :=
    summable_of_ne_finset_zero (s := {k₀, -k₀}) fun m hm ↦ by
      have hm1 : m ≠ k₀ := fun h ↦ hm (by simp [h])
      have hm2 : m ≠ -k₀ := fun h ↦ hm (by simp [h])
      simp [seq, Pi.single_eq_of_ne hm1, Pi.single_eq_of_ne hm2]
  have hs (j : Fin d → ℤ) (z : ℂ) (x : Torus d) :
      Summable fun m : Fin d → ℤ ↦ z * (Pi.single j 1 : (Fin d → ℤ) → ℂ) m * torusFourier m x :=
    summable_of_ne_finset_zero (s := {j}) fun m hm ↦ by
      simp [Pi.single_eq_of_ne (fun h ↦ hm (Finset.mem_singleton.2 h))]
  have hfn : (fun x : Torus d ↦ (diagSinMap d x : ℂ)) =
      fun x : Torus d ↦ ∑' m : Fin d → ℤ, seq m * torusFourier m x := by
    ext x
    have hsplit : (fun m : Fin d → ℤ ↦ seq m * torusFourier m x) =
        fun m ↦ (-Complex.I / 2) * (Pi.single k₀ 1 : (Fin d → ℤ) → ℂ) m * torusFourier m x +
          (Complex.I / 2) * (Pi.single (-k₀) 1 : (Fin d → ℤ) → ℂ) m * torusFourier m x := by
      ext m; dsimp only [seq]; ring
    rw [hsplit, (hs k₀ (-Complex.I / 2) x).tsum_add (hs (-k₀) (Complex.I / 2) x),
      tsum_eq_single k₀ (fun m hm ↦ by simp [Pi.single_eq_of_ne hm]),
      tsum_eq_single (-k₀) (fun m hm ↦ by simp [Pi.single_eq_of_ne hm]),
      Pi.single_eq_same, Pi.single_eq_same, mul_one, mul_one, torusFourier_neg]
    change ((torusFourier k₀ x).im : ℂ) =
      -Complex.I / 2 * torusFourier k₀ x + Complex.I / 2 * conj (torusFourier k₀ x)
    generalize torusFourier k₀ x = z; apply Complex.ext <;> simp <;> ring
  rw [torusFourierCoeff_eq_torusFourierCoeffC, hfn, torusFourierCoeffC_tsum hsum]

/-- The smooth diagonal sine function $x \mapsto \sin(x_1 + \dots + x_d)$ in
$B_{1,\beta}(\mathbb{T}^d)$ (Section `assumptionsSection` of `arXiv:2512.11210v1`). -/
def diagSinC1 (d : ℕ) (β : ℝ) : WienerC1Space d β where
  toContinuousMap := diagSinMap d
  summable_fourierCoeff :=
    summable_of_ne_finset_zero (s := {diagFreq d, -diagFreq d}) fun k hk ↦ by
      have hk1 : k ≠ diagFreq d := fun h ↦ hk (by simp [h])
      have hk2 : k ≠ -diagFreq d := fun h ↦ hk (by simp [h])
      rw [torusFourierCoeff_diagSinMap, Pi.single_eq_of_ne hk1, Pi.single_eq_of_ne hk2]; simp

@[simp] theorem diagSinC1_coe_apply (d : ℕ) (β : ℝ) (y : Fin d → ℝ) :
    diagSinC1 d β (fun i ↦ (y i : AddCircle (2 * Real.pi))) = Real.sin (∑ i : Fin d, y i) := by
  change (torusFourier (diagFreq d) (fun i ↦ (y i : AddCircle (2 * Real.pi)))).im = _
  rw [torusFourier_coe_apply]
  have hexp : Complex.I * (∑ i : Fin d, ((diagFreq d i : ℤ) : ℂ) * (y i : ℂ)) =
      ((∑ i : Fin d, y i : ℝ) : ℂ) * Complex.I := by simp [diagFreq, mul_comm]
  rw [hexp, Complex.exp_ofReal_mul_I_im]

/-- Norm bound $\|\sin(x_1 + \dots + x_d)\|_{B_{1,\beta}} \le (1 + \sqrt{d}) e^{\beta \sqrt{d}}$. -/
theorem norm_diagSinC1_le (d : ℕ) (β : ℝ) :
    ‖diagSinC1 d β‖ ≤ (1 + Real.sqrt d) * Real.exp (β * Real.sqrt d) := by
  let w : (Fin d → ℤ) → ℝ := fun k ↦ (1 + freqNorm k) * Real.exp (β * freqNorm k)
  have hw0 (k : Fin d → ℤ) : 0 ≤ w k :=
    mul_nonneg (by linarith [freqNorm_nonneg k]) (Real.exp_nonneg _)
  have hs (j : Fin d → ℤ) :
      Summable fun k : Fin d → ℤ ↦ w k * ((1 / 2 : ℝ) * ‖(Pi.single j 1 : (Fin d → ℤ) → ℂ) k‖) :=
    summable_of_ne_finset_zero (s := {j}) fun k hk ↦ by
      simp [Pi.single_eq_of_ne (fun h ↦ hk (Finset.mem_singleton.2 h))]
  rw [WienerC1Space.norm_def]
  refine ((diagSinC1 d β).summable_weight_mul_fourierCoeff.tsum_le_tsum (fun k ↦ ?_)
    ((hs (diagFreq d)).add (hs (-diagFreq d)))).trans_eq ?_
  · change w k * ‖torusFourierCoeff (diagSinMap d) k‖ ≤ _
    rw [torusFourierCoeff_diagSinMap, ← mul_add]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (hw0 k)
    have h1 : ‖(-Complex.I / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h2 : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [norm_mul, norm_mul, h1, h2]
  · rw [(hs (diagFreq d)).tsum_add (hs (-diagFreq d)),
      tsum_eq_single (diagFreq d) (fun k hk ↦ by simp [Pi.single_eq_of_ne hk]),
      tsum_eq_single (-diagFreq d) (fun k hk ↦ by simp [Pi.single_eq_of_ne hk])]
    simp only [Pi.single_eq_same, norm_one, mul_one, w, freqNorm_neg]; rw [freqNorm_diagFreq]; ring

/-- Fourier-truncated payoff $G(m, x) = (\chi_n m)(x)^2 \sin(x_1 + \dots + x_d) \in B_{1,\beta}$
($\beta \ge 0$, Section `assumptionsSection` of `arXiv:2512.11210v1`). -/
def example3Payoff {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (n : ℕ)
    (m : PseudomeasureSpace d β) : WienerC1Space d β :=
  WienerC1Space.mulOfNonneg hβ
    (WienerC1Space.mulOfNonneg hβ (fourierTruncate hβ n m) (fourierTruncate hβ n m)) (diagSinC1 d β)

@[simp] theorem example3Payoff_apply {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (n : ℕ)
    (m : PseudomeasureSpace d β) (x : Torus d) :
    example3Payoff hβ n m x = (fourierTruncate hβ n m x) ^ 2 * diagSinC1 d β x := by
  simp [example3Payoff, sq]

/-- Coordinate-lift evaluation $G(m, y) = (\chi_n m)(y)^2 \sin(y_1 + \dots + y_d)$. -/
theorem example3Payoff_coe_apply {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (n : ℕ)
    (m : PseudomeasureSpace d β) (y : Fin d → ℝ) :
    example3Payoff hβ n m (fun i ↦ (y i : AddCircle (2 * Real.pi))) =
      (fourierTruncate hβ n m (fun i ↦ (y i : AddCircle (2 * Real.pi)))) ^ 2 *
        Real.sin (∑ i : Fin d, y i) := by
  rw [example3Payoff_apply, diagSinC1_coe_apply]

/-- Explicit positive constant $c_G = ((2n + 1)^d (1 + n))^2 (1 + \sqrt{d}) e^{\beta \sqrt{d}}$ for
`example3Payoff`. -/
def example3PayoffConst (d : ℕ) (β : ℝ) (n : ℕ) : ℝ :=
  (((2 * n + 1 : ℕ) ^ d : ℝ) * (1 + (n : ℝ))) ^ 2 * (1 + Real.sqrt d) * Real.exp (β * Real.sqrt d)

/-- Strict positivity of `example3PayoffConst d β n`. -/
theorem example3PayoffConst_pos (d : ℕ) (β : ℝ) (n : ℕ) : 0 < example3PayoffConst d β n := by
  unfold example3PayoffConst; positivity

private lemma isPayoffModulus_id : IsPayoffModulus id :=
  ⟨continuousOn_id, monotoneOn_id, fun _ hr ↦ hr⟩

/-- Assumption 2 (`PayoffAssumption`) for $G(m, x) = (\chi_n m)^2 \sin(x_1 + \dots + x_d)$ with
moduli $\Psi_1 = \Psi_2 = \mathrm{id}$ and positive constant `example3PayoffConst d β n` (Section
`assumptionsSection` of `arXiv:2512.11210v1`). -/
theorem payoffAssumption_example3 {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    PayoffAssumption (example3Payoff (d := d) hβ n) id id
      (example3PayoffConst d β n) (example3PayoffConst d β n) := by
  have : Fact (0 ≤ β) := ⟨hβ⟩
  let CT : ℝ := ((2 * n + 1 : ℕ) ^ d : ℝ) * (1 + (n : ℝ))
  have hCT0 : 0 ≤ CT := by positivity
  have hcG_ge : CT ^ 2 * ‖diagSinC1 d β‖ ≤ example3PayoffConst d β n := by
    dsimp only [example3PayoffConst, CT]
    exact (mul_le_mul_of_nonneg_left (norm_diagSinC1_le d β) (sq_nonneg CT)).trans_eq (by ring)
  have hcG0 : 0 ≤ example3PayoffConst d β n := (example3PayoffConst_pos d β n).le
  rw [payoffAssumption_iff]
  refine ⟨isPayoffModulus_id, isPayoffModulus_id, hcG0, hcG0, fun m ↦ ?_, fun m₁ m₂ ↦ ?_⟩
  · have hT := norm_fourierTruncate_le hβ n m
    calc ‖example3Payoff hβ n m‖
        ≤ (‖fourierTruncate hβ n m‖ * ‖fourierTruncate hβ n m‖) * ‖diagSinC1 d β‖ :=
          (WienerC1Space.norm_mulOfNonneg_le hβ _ _).trans <|
            mul_le_mul_of_nonneg_right (WienerC1Space.norm_mulOfNonneg_le hβ _ _) (norm_nonneg _)
      _ ≤ ((CT * ‖m‖) * (CT * ‖m‖)) * ‖diagSinC1 d β‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hT hT (norm_nonneg _) (mul_nonneg hCT0 (norm_nonneg m))) (norm_nonneg _)
      _ = (CT ^ 2 * ‖diagSinC1 d β‖) * (‖m‖ * ‖m‖) := by ring
      _ ≤ example3PayoffConst d β n * ‖m‖ * id ‖m‖ := by
          dsimp only [id]; nlinarith [mul_nonneg (norm_nonneg m) (norm_nonneg m)]
  · have hsub : example3Payoff hβ n m₁ - example3Payoff hβ n m₂ =
        ((fourierTruncate hβ n (m₁ - m₂)) *
          (fourierTruncate hβ n m₁ + fourierTruncate hβ n m₂)) * diagSinC1 d β := by
      rw [map_sub]; ext x
      simp only [WienerC1Space.sub_apply, example3Payoff_apply, WienerC1Space.mul_apply,
        WienerC1Space.add_apply]; ring
    have hdiff := norm_fourierTruncate_le hβ n (m₁ - m₂)
    have hsum : ‖fourierTruncate hβ n m₁ + fourierTruncate hβ n m₂‖ ≤ CT * (‖m₁‖ + ‖m₂‖) :=
      (norm_add_le _ _).trans <|
        (add_le_add (norm_fourierTruncate_le hβ n m₁) (norm_fourierTruncate_le hβ n m₂)).trans_eq
          (mul_add CT ‖m₁‖ ‖m₂‖).symm
    rw [hsub]
    calc ‖((fourierTruncate hβ n (m₁ - m₂)) *
            (fourierTruncate hβ n m₁ + fourierTruncate hβ n m₂)) * diagSinC1 d β‖
        ≤ (‖fourierTruncate hβ n (m₁ - m₂)‖ *
            ‖fourierTruncate hβ n m₁ + fourierTruncate hβ n m₂‖) * ‖diagSinC1 d β‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ((CT * ‖m₁ - m₂‖) * (CT * (‖m₁‖ + ‖m₂‖))) * ‖diagSinC1 d β‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hdiff hsum (norm_nonneg _) (mul_nonneg hCT0 (norm_nonneg _)))
            (norm_nonneg _)
      _ = (CT ^ 2 * ‖diagSinC1 d β‖) * (‖m₁ - m₂‖ * (‖m₁‖ + ‖m₂‖)) := by ring
      _ ≤ example3PayoffConst d β n * ‖m₁ - m₂‖ * id (‖m₁‖ + ‖m₂‖) := by
          dsimp only [id]; nlinarith [mul_nonneg (norm_nonneg (m₁ - m₂))
            (add_nonneg (norm_nonneg m₁) (norm_nonneg m₂))]

/-! ### 4. Example 4: Bessel-Type Smoothing Payoff $L^\gamma$ -/

/-- Lattice constant $c_\gamma = \sum_{k \in \mathbb{Z}^d} \frac{1 + |k|}{1 + |k|^{1 + d + \gamma}}$
bounding $L^\gamma : PM^\beta \to B_{1,\beta}$ (Section `assumptionsSection` of
`arXiv:2512.11210v1`). -/
def besselSmoothingConst (d : ℕ) (γ : ℝ) : ℝ :=
  ∑' k : Fin d → ℤ, (1 + freqNorm k) / (1 + freqNorm k ^ (1 + (d : ℝ) + γ))

/-- Convergence of $\sum_{k \in \mathbb{Z}^d} \frac{1 + |k|}{1 + |k|^{1 + d + \gamma}}$ for
$\gamma > 0$ (Section `assumptionsSection` of `arXiv:2512.11210v1`). -/
theorem summable_besselSmoothing_series {d : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    Summable fun k : Fin d → ℤ ↦ (1 + freqNorm k) / (1 + freqNorm k ^ (1 + (d : ℝ) + γ)) := by
  have hr : -((d : ℝ) + γ) < -(Fintype.card (Fin d) : ℝ) := by rw [Fintype.card_fin]; linarith
  have hlat := (TauCeti.summable_pi_int_norm_rpow (d := Fin d) (-((d : ℝ) + γ)) hr).mul_left 2
  have hzero : Summable fun k : Fin d → ℤ ↦ if k = 0 then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [show k ≠ 0 from fun h ↦ hk (Finset.mem_singleton.2 h)]
  refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg (by linarith [freqNorm_nonneg k])
      (add_nonneg zero_le_one (Real.rpow_nonneg (freqNorm_nonneg k) _)))
    (fun k ↦ ?_) (hzero.add hlat)
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, freqNorm_zero, Real.zero_rpow (by positivity : 1 + (d : ℝ) + γ ≠ 0)]
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (Real.rpow_nonneg (norm_nonneg (0 : Fin d → ℤ)) (-((d : ℝ) + γ)))]
  · simp only [hk, ↓reduceIte, zero_add]; obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
    have hk_norm_ge : (1 : ℝ) ≤ ‖k‖ :=
      (by rw [Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs hi : (1 : ℝ) ≤ ‖k i‖).trans
        (norm_le_pi_norm k i)
    have hfk_ge : 1 ≤ freqNorm k := hk_norm_ge.trans (norm_le_freqNorm k)
    have hfk_pos : 0 < freqNorm k := zero_lt_one.trans_le hfk_ge
    calc (1 + freqNorm k) / (1 + freqNorm k ^ (1 + (d : ℝ) + γ))
        ≤ (2 * freqNorm k) / freqNorm k ^ (1 + (d : ℝ) + γ) :=
          div_le_div₀ (by linarith) (by linarith) (Real.rpow_pos_of_pos hfk_pos _) (by linarith)
      _ = 2 * (freqNorm k ^ (1 : ℝ) / freqNorm k ^ (1 + (d : ℝ) + γ)) := by
          rw [Real.rpow_one, mul_div_assoc]
      _ = 2 * freqNorm k ^ (-((d : ℝ) + γ)) := by rw [← Real.rpow_sub hfk_pos]; congr 2; ring
      _ ≤ 2 * ‖k‖ ^ (-((d : ℝ) + γ)) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
          (zero_lt_one.trans_le hk_norm_ge) (norm_le_freqNorm k) (by linarith)) (by norm_num)

/-- Strict positivity $c_\gamma > 0$ for every $\gamma > 0$. -/
theorem besselSmoothingConst_pos {d : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    0 < besselSmoothingConst d γ := by
  have h0 : (1 : ℝ) ≤ (1 + freqNorm (0 : Fin d → ℤ)) /
      (1 + freqNorm (0 : Fin d → ℤ) ^ (1 + (d : ℝ) + γ)) := by
    rw [freqNorm_zero, Real.zero_rpow (by positivity)]; norm_num
  have hle := (summable_besselSmoothing_series (d := d) hγ).le_tsum (0 : Fin d → ℤ) fun k _ ↦
    div_nonneg (by linarith [freqNorm_nonneg k])
      (add_nonneg zero_le_one (Real.rpow_nonneg (freqNorm_nonneg k) _))
  exact zero_lt_one.trans_le (h0.trans hle)

private def besselSymbol (d : ℕ) (γ : ℝ) (k : Fin d → ℤ) : ℝ :=
  (1 + freqNorm k ^ (1 + (d : ℝ) + γ))⁻¹
private lemma besselSymbol_nonneg (d : ℕ) (γ : ℝ) (k : Fin d → ℤ) : 0 ≤ besselSymbol d γ k :=
  inv_nonneg.2 (add_nonneg zero_le_one (Real.rpow_nonneg (freqNorm_nonneg k) _))
private lemma besselSymbol_neg (d : ℕ) (γ : ℝ) (k : Fin d → ℤ) :
    besselSymbol d γ (-k) = besselSymbol d γ k := by simp [besselSymbol]
private lemma summable_besselSymbol {d : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    Summable fun k : Fin d → ℤ ↦ (1 + freqNorm k) * besselSymbol d γ k :=
  (summable_besselSmoothing_series (d := d) hγ).congr fun _ ↦ (div_eq_mul_inv _ _).symm
private lemma tsum_besselSymbol_le {d : ℕ} {γ : ℝ} :
    (∑' k : Fin d → ℤ, (1 + freqNorm k) * besselSymbol d γ k) ≤ besselSmoothingConst d γ := by
  rw [besselSmoothingConst]; exact le_of_eq (tsum_congr fun _ ↦ (div_eq_mul_inv _ _).symm)

/-- Bessel-type Fourier multiplier smoothing operator
$L^\gamma : PM^\beta(\mathbb{T}^d) \toL[\mathbb{R}] B_{1,\beta}(\mathbb{T}^d)$ ($\beta \ge 0$,
$\gamma > 0$) with symbol $(1 + |k|^{1 + d + \gamma})^{-1}$ (Section `assumptionsSection` of
`arXiv:2512.11210v1`). -/
def besselSmoothing {d : ℕ} {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    PseudomeasureSpace d β →L[ℝ] WienerC1Space d β :=
  fourierMultiplierC1 hβ (besselSymbol_nonneg d γ) (besselSymbol_neg d γ)
    (summable_besselSymbol hγ) (besselSmoothingConst d γ) tsum_besselSymbol_le

@[simp] theorem torusFourierCoeff_besselSmoothing {d : ℕ} {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (m : PseudomeasureSpace d β) (k : Fin d → ℤ) :
    torusFourierCoeff (besselSmoothing hβ hγ m) k =
      (((1 + freqNorm k ^ (1 + (d : ℝ) + γ))⁻¹ : ℝ) : ℂ) * m.coeff k :=
  coeff_fourierMultiplierC1 hβ (besselSymbol_nonneg d γ) (besselSymbol_neg d γ)
    (summable_besselSymbol hγ) (besselSmoothingConst d γ) tsum_besselSymbol_le m k

/-- Series identity $\|L^\gamma m\|_{B_{1,\beta}} = \sum_{k \in \mathbb{Z}^d}
\frac{1 + |k|}{1 + |k|^{1 + d + \gamma}} e^{\beta |k|} |m_k|$ (Section `assumptionsSection` of
`arXiv:2512.11210v1`). -/
theorem norm_besselSmoothing_eq {d : ℕ} {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (m : PseudomeasureSpace d β) :
    ‖besselSmoothing hβ hγ m‖ =
      ∑' k : Fin d → ℤ, ((1 + freqNorm k) / (1 + freqNorm k ^ (1 + (d : ℝ) + γ))) *
        (Real.exp (β * freqNorm k) * ‖m.coeff k‖) := by
  rw [WienerC1Space.norm_def]; congr 1 with k; rw [torusFourierCoeff_besselSmoothing]
  simpa [besselSymbol, div_eq_mul_inv] using
    multiplier_c1Weight_term (besselSymbol_nonneg d γ) m k

/-- Smoothing operator norm estimate $\|L^\gamma m\|_{B_{1,\beta}} \le c_\gamma \|m\|_{PM^\beta}$
(Section `assumptionsSection` of `arXiv:2512.11210v1`). -/
theorem norm_besselSmoothing_le {d : ℕ} {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (m : PseudomeasureSpace d β) :
    ‖besselSmoothing hβ hγ m‖ ≤ besselSmoothingConst d γ * ‖m‖ :=
  norm_fourierMultiplierC1_le hβ (besselSymbol_nonneg d γ) (besselSymbol_neg d γ)
    (summable_besselSymbol hγ) (besselSmoothingConst d γ) tsum_besselSymbol_le m

private lemma isPayoffModulus_const_one : IsPayoffModulus (fun _ ↦ 1) :=
  ⟨continuousOn_const, monotoneOn_const, fun _ _ ↦ zero_le_one⟩

/-- Assumption 2 (`PayoffAssumption`) for $G(m) = \delta L^\gamma m$ ($\beta \ge 0$, $\gamma > 0$,
$\delta \ge 0$) with constant moduli $\Psi_1 = \Psi_2 \equiv 1$ and constant $\delta c_\gamma$
(Section `assumptionsSection` of `arXiv:2512.11210v1`). -/
theorem payoffAssumption_smul_besselSmoothing {d : ℕ} {β γ δ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 < γ) (hδ : 0 ≤ δ) :
    PayoffAssumption (fun m : PseudomeasureSpace d β ↦ δ • besselSmoothing hβ hγ m)
      (fun _ ↦ 1) (fun _ ↦ 1) (δ * besselSmoothingConst d γ) (δ * besselSmoothingConst d γ) := by
  have hc : 0 ≤ δ * besselSmoothingConst d γ :=
    mul_nonneg hδ (besselSmoothingConst_pos (d := d) hγ).le
  rw [payoffAssumption_iff]
  refine ⟨isPayoffModulus_const_one, isPayoffModulus_const_one, hc, hc, fun m ↦ ?_, fun m₁ m₂ ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hδ, mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_besselSmoothing_le hβ hγ m) hδ
  · rw [← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg hδ, mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_besselSmoothing_le hβ hγ (m₁ - m₂)) hδ

/-- Assumption 2 (`PayoffAssumption`) for $G(m) = L^\gamma m$ ($\beta \ge 0$, $\gamma > 0$) with
constant moduli $\Psi_1 = \Psi_2 \equiv 1$ and constant $c_\gamma$ (Section `assumptionsSection` of
`arXiv:2512.11210v1`). -/
theorem payoffAssumption_besselSmoothing {d : ℕ} {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    PayoffAssumption (besselSmoothing (d := d) hβ hγ)
      (fun _ ↦ 1) (fun _ ↦ 1) (besselSmoothingConst d γ) (besselSmoothingConst d γ) := by
  simpa [one_smul] using payoffAssumption_smul_besselSmoothing (d := d) hβ hγ zero_le_one

end Papers.arxiv_2512_11210
