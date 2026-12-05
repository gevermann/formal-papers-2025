module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunfan Zhao, "On the $L^p$ Norms of Random
   Exponential Sums and the Metric Domination Principle over the Simple Random Walk",
   arXiv:2512.16124, https://arxiv.org/abs/2512.16124. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_16124.RandomWalk
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Harmonic Analysis on the Torus and $L^p$ Energy Interpolation

This module formalizes Section 3 (The Analytic Machineries) of Yunfan Zhao,
*On the $L^p$ Norms of Random Exponential Sums and the Metric Domination Principle over the
Simple Random Walk* (`arXiv:2512.16124`), under standard Lean axioms.

## Main Definitions

* `Torus`: the one-dimensional torus `ℝ ⧸ ℤ = AddCircle (1 : ℝ)`.
* `torusHaar`: the normalized Haar probability measure on `Torus`.
* `randomExpSum` and `randomExpSumOn`: random exponential sums
  `S_A(a, y, ω) = ∑_{j ∈ A} a_j e^{2π i y R_j(ω)}`.
* `unitCoeffBall`: the closed unit polydisc `D = {a ∈ ℂ^A : ∀ j ∈ A, ‖a_j‖ ≤ 1}`.
* `torusLpEnergy`: the torus `L^p` energy `∫_{𝕋} |S_A(a, y, ω)|^p dm(y)`.
* `supTorusLpEnergy`: the supremum torus `L^p` energy `sup_{a ∈ D} ∫_{𝕋} |S_A(a, y, ω)|^p dm(y)`.

## Main Results

* `integral_torusHaar_eq_intervalIntegral`: integration of `1`-periodic functions against
  `torusHaar` reduces to the interval integral over `[0, 1]`.
* `torusLpEnergy_eq_eLpNorm_rpow` and `supTorusLpEnergy_eq_iSup_eLpNorm_rpow`: identification of
  `torusLpEnergy` and `supTorusLpEnergy` with Mathlib's `MeasureTheory.eLpNorm` raised to the `p`-th
  power for `0 < p`.
* `measurable_supTorusLpEnergy`: measurability of `ω ↦ sup_{a ∈ D} ‖S_A(a, ·, ω)‖_{L^p(𝕋)}^p`
  via compactness and separability of `D` (Lemma 3.3).
* `torusL2Energy_le_one`: strict `L^2` energy majorization
  `‖S_A(a, ·, ω)‖_{L^2(𝕋)}^2 ≤ ‖S_A(1, ·, ω)‖_{L^2(𝕋)}^2` for all `a ∈ D` (Lemma 3.4).
* `expected_supTorusLpEnergy_le`: `L^p`-to-`L^2` interpolation bound
  `𝔼[sup_{a ∈ D} ‖S_A(a, ·)‖_{L^p(𝕋)}^p] ≤ |A|^{p - 2} 𝔼[‖S_A(1, ·)‖_{L^2(𝕋)}^2]` for `p ≥ 2`
  (Proposition 3.5).
-/

@[expose] public section

namespace Papers.arxiv_2512_16124

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory AddCircle

/-! ### Torus, Haar Probability Measure, and Periodization -/

/-- The one-dimensional torus `𝕋 = ℝ ⧸ ℤ`. -/
abbrev Torus : Type := AddCircle (1 : ℝ)

/-- The normalized translation-invariant Haar probability measure on `Torus`. -/
noncomputable def torusHaar : Measure Torus :=
  AddCircle.haarAddCircle

theorem torusHaar_def : torusHaar = AddCircle.haarAddCircle :=
  rfl

instance instIsProbabilityMeasureTorusHaar : IsProbabilityMeasure torusHaar := by
  rw [torusHaar_def]
  infer_instance

/-- Integration of the torus lift of a `1`-periodic function against `torusHaar` equals its
interval integral over `[0, 1]`. -/
theorem integral_torusHaar_eq_intervalIntegral (f : ℝ → ℂ) (hf : Function.Periodic f 1) :
    ∫ y : Torus, hf.lift y ∂torusHaar = ∫ x in (0 : ℝ)..1, f x := by
  rw [torusHaar_def, AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0 hf.lift, zero_add]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  exact hf.lift_coe x

/-! ### Random Exponential Sums and the Unit Coefficient Polydisc -/

/-- Random exponential sum `S_A(a, y, ω) = ∑_{j ∈ A} a_j e^{2π i y R_j(ω)}` indexed by `ℕ`. -/
noncomputable def randomExpSum (A : Finset ℕ) (a : ℕ → ℂ) (y : Torus) (ω : WalkSpace) : ℂ :=
  ∑ j ∈ A, a j * fourier (simpleRandomWalk j ω) y

/-- Random exponential sum `S_A(a, y, ω) = ∑_{j ∈ A} a_j e^{2π i y R_j(ω)}` with coefficients
supported on the finite subtype `A`. -/
noncomputable def randomExpSumOn (A : Finset ℕ) (a : A → ℂ) (y : Torus) (ω : WalkSpace) : ℂ :=
  ∑ j : A, a j * fourier (simpleRandomWalk j.1 ω) y

@[simp]
theorem randomExpSum_apply (A : Finset ℕ) (a : ℕ → ℂ) (y : Torus) (ω : WalkSpace) :
    randomExpSum A a y ω = ∑ j ∈ A, a j * fourier (simpleRandomWalk j ω) y :=
  rfl

@[simp]
theorem randomExpSumOn_apply (A : Finset ℕ) (a : A → ℂ) (y : Torus) (ω : WalkSpace) :
    randomExpSumOn A a y ω = ∑ j : A, a j * fourier (simpleRandomWalk j.1 ω) y :=
  rfl

theorem randomExpSumOn_const_one (A : Finset ℕ) (y : Torus) (ω : WalkSpace) :
    randomExpSumOn A (fun _ ↦ 1) y ω = randomExpSum A (fun _ ↦ 1) y ω := by
  simp only [randomExpSumOn_apply, randomExpSum_apply]
  exact Finset.sum_coe_sort A (fun j ↦ (1 : ℂ) * fourier (simpleRandomWalk j ω) y)

theorem randomExpSumOn_restrict (A : Finset ℕ) (a : ℕ → ℂ) (y : Torus) (ω : WalkSpace) :
    randomExpSumOn A (fun j ↦ a j.1) y ω = randomExpSum A a y ω :=
  Finset.sum_coe_sort A (fun j ↦ a j * fourier (simpleRandomWalk j ω) y)

/-- The unit coefficient polydisc `D = {a ∈ ℂ^A : ∀ j ∈ A, |a_j| ≤ 1}`. -/
def unitCoeffBall (A : Finset ℕ) : Set (A → ℂ) :=
  {a : A → ℂ | ∀ j : A, ‖a j‖ ≤ 1}

theorem mem_unitCoeffBall_iff {A : Finset ℕ} {a : A → ℂ} :
    a ∈ unitCoeffBall A ↔ ∀ j : A, ‖a j‖ ≤ 1 :=
  Iff.rfl

theorem zero_mem_unitCoeffBall (A : Finset ℕ) : (0 : A → ℂ) ∈ unitCoeffBall A := by
  intro j
  simp

theorem ones_mem_unitCoeffBall (A : Finset ℕ) : (fun _ : A ↦ (1 : ℂ)) ∈ unitCoeffBall A := by
  intro j
  simp

instance instNonemptyUnitCoeffBall (A : Finset ℕ) : Nonempty (unitCoeffBall A) :=
  ⟨⟨0, zero_mem_unitCoeffBall A⟩⟩

/-- The unit coefficient polydisc `D ⊂ ℂ^A` is compact. -/
theorem isCompact_unitCoeffBall (A : Finset ℕ) : IsCompact (unitCoeffBall A) := by
  have hpi : unitCoeffBall A = Set.pi Set.univ (fun _ : A ↦ Metric.closedBall (0 : ℂ) 1) := by
    ext a
    simp [unitCoeffBall, dist_zero_right]
  rw [hpi]
  exact isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1

/-! ### Torus $L^p$ Energy, Uniform Bounds, and Continuity -/

/-- The torus `L^p` energy `‖S_A(a, ·, ω)‖_{L^p(𝕋)}^p = ∫_{𝕋} |S_A(a, y, ω)|^p dm(y)`. -/
noncomputable def torusLpEnergy (A : Finset ℕ) (p : ℝ) (a : A → ℂ) (ω : WalkSpace) : ℝ :=
  ∫ y : Torus, ‖randomExpSumOn A a y ω‖ ^ p ∂torusHaar

theorem torusLpEnergy_def (A : Finset ℕ) (p : ℝ) (a : A → ℂ) (ω : WalkSpace) :
    torusLpEnergy A p a ω = ∫ y : Torus, ‖randomExpSumOn A a y ω‖ ^ p ∂torusHaar :=
  rfl

/-- The supremum torus `L^p` energy `sup_{a ∈ D} ‖S_A(a, ·, ω)‖_{L^p(𝕋)}^p`. -/
noncomputable def supTorusLpEnergy (A : Finset ℕ) (p : ℝ) (ω : WalkSpace) : ℝ :=
  ⨆ a : unitCoeffBall A, torusLpEnergy A p a.1 ω

theorem supTorusLpEnergy_def (A : Finset ℕ) (p : ℝ) (ω : WalkSpace) :
    supTorusLpEnergy A p ω = ⨆ a : unitCoeffBall A, torusLpEnergy A p a.1 ω :=
  rfl

theorem torusLpEnergy_nonneg (A : Finset ℕ) (p : ℝ) (a : A → ℂ) (ω : WalkSpace) :
    0 ≤ torusLpEnergy A p a ω :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- Pointwise `L^∞` bound `|S_A(a, y, ω)| ≤ |A|` for all `a ∈ D`. -/
theorem norm_randomExpSumOn_le_card (A : Finset ℕ) {a : A → ℂ} (ha : a ∈ unitCoeffBall A)
    (y : Torus) (ω : WalkSpace) :
    ‖randomExpSumOn A a y ω‖ ≤ (A.card : ℝ) := by
  calc
    ‖randomExpSumOn A a y ω‖
      ≤ ∑ j : A, ‖a j * fourier (simpleRandomWalk j.1 ω) y‖ := norm_sum_le _ _
    _ = ∑ j : A, ‖a j‖ * ‖fourier (simpleRandomWalk j.1 ω) y‖ := by
        simp
    _ ≤ ∑ _j : A, (1 : ℝ) * 1 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hfourier : ‖fourier (simpleRandomWalk j.1 ω) y‖ ≤ 1 := by
          have hnorm := ContinuousMap.norm_coe_le_norm (fourier (simpleRandomWalk j.1 ω)) y
          simp [fourier_norm] at hnorm ⊢
        exact mul_le_mul (ha j) hfourier (norm_nonneg _) zero_le_one
    _ = (A.card : ℝ) := by simp

private lemma continuous_sum_univ {ι α : Type*} [Fintype ι] [TopologicalSpace α]
    (f : ι → α → ℂ) (hf : ∀ i : ι, Continuous (f i)) :
    Continuous (fun x : α ↦ ∑ i : ι, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x : α ↦ ∑ i ∈ s, f i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h Finset.univ

private lemma continuous_randomExpSumOn_torus (A : Finset ℕ) (a : A → ℂ) (ω : WalkSpace) :
    Continuous (fun y : Torus ↦ randomExpSumOn A a y ω) :=
  continuous_sum_univ _ fun j ↦ continuous_const.mul (fourier (simpleRandomWalk j.1 ω)).continuous

private lemma continuous_randomExpSumOn_coeff (A : Finset ℕ) (y : Torus) (ω : WalkSpace) :
    Continuous (fun a : A → ℂ ↦ randomExpSumOn A a y ω) :=
  continuous_sum_univ _ fun j ↦ (continuous_apply j).mul continuous_const

private lemma integrable_norm_randomExpSumOn_rpow (A : Finset ℕ) {p : ℝ} (hp : 0 ≤ p)
    (a : A → ℂ) (ω : WalkSpace) :
    Integrable (fun y : Torus ↦ ‖randomExpSumOn A a y ω‖ ^ p) torusHaar := by
  have hcont : Continuous (fun y : Torus ↦ ‖randomExpSumOn A a y ω‖ ^ p) :=
    ((continuous_randomExpSumOn_torus A a ω).norm).rpow_const fun _ ↦ Or.inr hp
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Identification of `torusLpEnergy` with Mathlib's `MeasureTheory.eLpNorm` raised to the `p`-th
power for `0 < p`. -/
theorem torusLpEnergy_eq_eLpNorm_rpow (A : Finset ℕ) {p : ℝ} (hp : 0 < p) (a : A → ℂ)
    (ω : WalkSpace) :
    torusLpEnergy A p a ω =
      (MeasureTheory.eLpNorm (fun y : Torus ↦ randomExpSumOn A a y ω) (ENNReal.ofReal p)
        torusHaar).toReal ^ p := by
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 hp).ne'
    ENNReal.ofReal_ne_top (continuous_randomExpSumOn_torus A a ω).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, torusLpEnergy_def,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- Identification of `supTorusLpEnergy` with the supremum over `unitCoeffBall A` of Mathlib's
`MeasureTheory.eLpNorm` raised to the `p`-th power for `0 < p`. -/
theorem supTorusLpEnergy_eq_iSup_eLpNorm_rpow (A : Finset ℕ) {p : ℝ} (hp : 0 < p)
    (ω : WalkSpace) :
    supTorusLpEnergy A p ω =
      ⨆ a : unitCoeffBall A,
        (MeasureTheory.eLpNorm (fun y : Torus ↦ randomExpSumOn A a.1 y ω) (ENNReal.ofReal p)
          torusHaar).toReal ^ p := by
  rw [supTorusLpEnergy_def]
  refine iSup_congr fun a ↦ ?_
  exact torusLpEnergy_eq_eLpNorm_rpow A hp a.1 ω

/-- Upper bound `‖S_A(a, ·, ω)‖_{L^p(𝕋)}^p ≤ |A|^p` for `a ∈ D` and `p ≥ 0`. -/
theorem torusLpEnergy_le_card_rpow (A : Finset ℕ) {p : ℝ} (hp : 0 ≤ p)
    {a : A → ℂ} (ha : a ∈ unitCoeffBall A) (ω : WalkSpace) :
    torusLpEnergy A p a ω ≤ (A.card : ℝ) ^ p := by
  rw [torusLpEnergy_def]
  calc
    ∫ y : Torus, ‖randomExpSumOn A a y ω‖ ^ p ∂torusHaar
      ≤ ∫ _y : Torus, (A.card : ℝ) ^ p ∂torusHaar := by
        refine integral_mono (integrable_norm_randomExpSumOn_rpow A hp a ω) (integrable_const _) ?_
        intro y
        exact Real.rpow_le_rpow (norm_nonneg _) (norm_randomExpSumOn_le_card A ha y ω) hp
    _ = (A.card : ℝ) ^ p := by simp

private lemma bddAbove_range_torusLpEnergy (A : Finset ℕ) {p : ℝ} (hp : 0 ≤ p) (ω : WalkSpace) :
    BddAbove (Set.range fun a : unitCoeffBall A ↦ torusLpEnergy A p a.1 ω) :=
  ⟨(A.card : ℝ) ^ p, by
    rintro _ ⟨a, rfl⟩
    exact torusLpEnergy_le_card_rpow A hp a.2 ω⟩

/-- Upper bound `sup_{a ∈ D} ‖S_A(a, ·, ω)‖_{L^p(𝕋)}^p ≤ |A|^p` for `p ≥ 0`. -/
theorem supTorusLpEnergy_le_card_rpow (A : Finset ℕ) {p : ℝ} (hp : 0 ≤ p) (ω : WalkSpace) :
    supTorusLpEnergy A p ω ≤ (A.card : ℝ) ^ p :=
  ciSup_le fun a ↦ torusLpEnergy_le_card_rpow A hp a.2 ω

/-- Every `a ∈ D` satisfies `torusLpEnergy A p a ω ≤ supTorusLpEnergy A p ω`. -/
theorem torusLpEnergy_le_sup (A : Finset ℕ) {p : ℝ} (hp : 0 ≤ p)
    {a : A → ℂ} (ha : a ∈ unitCoeffBall A) (ω : WalkSpace) :
    torusLpEnergy A p a ω ≤ supTorusLpEnergy A p ω :=
  le_ciSup (bddAbove_range_torusLpEnergy A hp ω) ⟨a, ha⟩

theorem supTorusLpEnergy_nonneg (A : Finset ℕ) {p : ℝ} (hp : 0 ≤ p) (ω : WalkSpace) :
    0 ≤ supTorusLpEnergy A p ω :=
  le_trans (torusLpEnergy_nonneg A p 0 ω) (torusLpEnergy_le_sup A hp (zero_mem_unitCoeffBall A) ω)

/-- Continuity of `a ↦ ‖S_A(a, ·, ω)‖_{L^p(𝕋)}^p` on `ℂ^A` for `p ≥ 0`. -/
theorem continuous_torusLpEnergy (A : Finset ℕ) {p : ℝ} (hp : 0 ≤ p) (ω : WalkSpace) :
    Continuous (fun a : A → ℂ ↦ torusLpEnergy A p a ω) := by
  refine continuous_iff_seqContinuous.mpr fun u a hu ↦ ?_
  obtain ⟨R, hR⟩ := hu.norm.bddAbove_range
  set R₀ : ℝ := max R 0
  have hR₀_nonneg : 0 ≤ R₀ := le_max_right R 0
  have hu_le : ∀ (n : ℕ) (j : A), ‖u n j‖ ≤ R₀ := by
    intro n j
    exact le_trans (norm_le_pi_norm (u n) j) (le_trans (hR ⟨n, rfl⟩) (le_max_left R 0))
  refine tendsto_integral_of_dominated_convergence
    (fun _ : Torus ↦ ((A.card : ℝ) * R₀) ^ p) ?_ ?_ ?_ ?_
  · intro n
    exact (integrable_norm_randomExpSumOn_rpow A hp (u n) ω).aestronglyMeasurable
  · exact integrable_const (((A.card : ℝ) * R₀) ^ p)
  · intro n
    refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hsum : ‖randomExpSumOn A (u n) y ω‖ ≤ (A.card : ℝ) * R₀ := by
      calc
        ‖randomExpSumOn A (u n) y ω‖
          ≤ ∑ j : A, ‖u n j * fourier (simpleRandomWalk j.1 ω) y‖ := norm_sum_le _ _
        _ = ∑ j : A, ‖u n j‖ * ‖fourier (simpleRandomWalk j.1 ω) y‖ := by simp
        _ ≤ ∑ _j : A, R₀ * 1 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hfourier : ‖fourier (simpleRandomWalk j.1 ω) y‖ ≤ 1 := by
              have hnorm := ContinuousMap.norm_coe_le_norm (fourier (simpleRandomWalk j.1 ω)) y
              simp [fourier_norm] at hnorm ⊢
            exact mul_le_mul (hu_le n j) hfourier (norm_nonneg _) hR₀_nonneg
        _ = (A.card : ℝ) * R₀ := by simp
    exact Real.rpow_le_rpow (norm_nonneg _) hsum hp
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    have heval : Filter.Tendsto (fun n ↦ randomExpSumOn A (u n) y ω) Filter.atTop
        (nhds (randomExpSumOn A a y ω)) :=
      ((continuous_randomExpSumOn_coeff A y ω).tendsto a).comp hu
    exact (heval.norm).rpow_const (Or.inr hp)

/-! ### Measurability of the Supremum (Lemma 3.3) -/

private noncomputable def energyOfFreqs (A : Finset ℕ) (p : ℝ) (a : A → ℂ) (v : A → ℤ) : ℝ :=
  ∫ y : Torus, ‖∑ j : A, a j * fourier (v j) y‖ ^ p ∂torusHaar

/-- For fixed coefficients `a : A → ℂ`, `ω ↦ ‖S_A(a, ·, ω)‖_{L^p(𝕋)}^p` is measurable. -/
theorem measurable_torusLpEnergy (A : Finset ℕ) (p : ℝ) (a : A → ℂ) :
    Measurable (torusLpEnergy A p a) := by
  have hcomp : torusLpEnergy A p a =
      (energyOfFreqs A p a) ∘ (fun (ω : WalkSpace) (j : A) ↦ simpleRandomWalk j.1 ω) :=
    rfl
  rw [hcomp]
  refine (measurable_of_countable (energyOfFreqs A p a)).comp ?_
  exact Measurable.of_eval fun j : A ↦ measurable_simpleRandomWalk j.1

/-- Lemma 3.3 (`lem:Measurability of the Supremum`): for any finite `A ⊂ ℕ` and `p ≥ 0`,
`ω ↦ sup_{a ∈ D} ‖S_A(a, ·, ω)‖_{L^p(𝕋)}^p` is measurable on `WalkSpace`. -/
theorem measurable_supTorusLpEnergy (A : Finset ℕ) {p : ℝ} (hp : 0 ≤ p) :
    Measurable (supTorusLpEnergy A p) := by
  have : CompactSpace (unitCoeffBall A) := isCompact_iff_compactSpace.mp (isCompact_unitCoeffBall A)
  obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense (unitCoeffBall A)
  have : Countable s := hs_cnt.to_subtype
  have : Nonempty s := hs_dense.nonempty.to_subtype
  have hsup_eq : ∀ ω : WalkSpace,
      supTorusLpEnergy A p ω = ⨆ b : s, torusLpEnergy A p b.1.1 ω := by
    intro ω
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun a ↦ ?_
      set M : ℝ := ⨆ b : s, torusLpEnergy A p b.1.1 ω
      have hM_bdd : BddAbove (Set.range fun b : s ↦ torusLpEnergy A p b.1.1 ω) :=
        ⟨(A.card : ℝ) ^ p, by
          rintro _ ⟨b, rfl⟩
          exact torusLpEnergy_le_card_rpow A hp b.1.2 ω⟩
      have hclosed : IsClosed {x : unitCoeffBall A | torusLpEnergy A p x.1 ω ≤ M} :=
        isClosed_le ((continuous_torusLpEnergy A hp ω).comp continuous_subtype_val) continuous_const
      have hsub : s ⊆ {x : unitCoeffBall A | torusLpEnergy A p x.1 ω ≤ M} := by
        intro x hx
        exact le_ciSup hM_bdd ⟨x, hx⟩
      have huniv : {x : unitCoeffBall A | torusLpEnergy A p x.1 ω ≤ M} = Set.univ :=
        Set.eq_univ_of_forall fun x ↦
          (hclosed.closure_subset_iff.mpr hsub) (by rw [hs_dense.closure_eq]; trivial)
      have ha_mem : a ∈ {x : unitCoeffBall A | torusLpEnergy A p x.1 ω ≤ M} := by
        rw [huniv]
        trivial
      exact ha_mem
    · refine ciSup_le fun b ↦ ?_
      exact torusLpEnergy_le_sup A hp b.1.2 ω
  have hfun : supTorusLpEnergy A p = fun ω ↦ ⨆ b : s, torusLpEnergy A p b.1.1 ω :=
    funext hsup_eq
  rw [hfun]
  exact Measurable.iSup fun b ↦ measurable_torusLpEnergy A p b.1.1

/-! ### Character Orthogonality and Strict $L^2$ Energy Majorization (Lemma 3.4) -/

/-- Orthogonality of characters on `Torus`: `∫_{𝕋} e^{2π i n y} dm(y) = 1_{n = 0}`. -/
theorem integral_fourier_torusHaar (n : ℤ) :
    ∫ y : Torus, fourier n y ∂torusHaar = if n = 0 then 1 else 0 := by
  have hcoeff := congr_fun (fourierCoeff_fourier (T := (1 : ℝ)) n) (0 : ℤ)
  rw [fourierCoeff] at hcoeff
  simp only [neg_zero, fourier_zero, smul_eq_mul, one_mul] at hcoeff
  rw [torusHaar_def, hcoeff, Pi.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

private lemma integrable_finset_sum_torus {ι : Type*} (s : Finset ι) (f : ι → Torus → ℂ)
    (hf : ∀ i : ι, Integrable (f i) torusHaar) :
    Integrable (fun y : Torus ↦ ∑ i ∈ s, f i y) torusHaar := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

private lemma integrable_sum_univ {ι : Type*} [Fintype ι] (f : ι → Torus → ℂ)
    (hf : ∀ i : ι, Integrable (f i) torusHaar) :
    Integrable (fun y : Torus ↦ ∑ i : ι, f i y) torusHaar :=
  integrable_finset_sum_torus Finset.univ f hf

private lemma integral_sum_univ {ι : Type*} [Fintype ι] (f : ι → Torus → ℂ)
    (hf : ∀ i : ι, Integrable (f i) torusHaar) :
    ∫ y : Torus, (∑ i : ι, f i y) ∂torusHaar = ∑ i : ι, ∫ y : Torus, f i y ∂torusHaar := by
  classical
  have h : ∀ s : Finset ι,
      ∫ y : Torus, (∑ i ∈ s, f i y) ∂torusHaar = ∑ i ∈ s, ∫ y : Torus, f i y ∂torusHaar := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a) (integrable_finset_sum_torus s f hf), ih]
  exact h Finset.univ

/-- Exact expansion of the torus `L^2` energy into pairwise frequency collisions. -/
theorem torusL2Energy_eq_sum (A : Finset ℕ) (a : A → ℂ) (ω : WalkSpace) :
    (torusLpEnergy A 2 a ω : ℂ) =
      ∑ j : A, ∑ k : A, a j * starRingEnd ℂ (a k) *
        if simpleRandomWalk j.1 ω = simpleRandomWalk k.1 ω then (1 : ℂ) else 0 := by
  rw [torusLpEnergy_def]
  have hofReal :
      ((∫ y : Torus, ‖randomExpSumOn A a y ω‖ ^ (2 : ℝ) ∂torusHaar : ℝ) : ℂ) =
        ∫ y : Torus, ((‖randomExpSumOn A a y ω‖ ^ (2 : ℝ) : ℝ) : ℂ) ∂torusHaar :=
    (Complex.ofRealCLM.integral_comp_comm
      (integrable_norm_randomExpSumOn_rpow A (p := (2 : ℝ)) (by norm_num) a ω)).symm
  rw [hofReal]
  have hpoint :
      (fun y : Torus ↦ ((‖randomExpSumOn A a y ω‖ ^ (2 : ℝ) : ℝ) : ℂ)) =
        fun y : Torus ↦ ∑ j : A, ∑ k : A,
          (a j * starRingEnd ℂ (a k)) *
            fourier (simpleRandomWalk j.1 ω - simpleRandomWalk k.1 ω) y := by
    ext y
    have hsq : ((‖randomExpSumOn A a y ω‖ ^ (2 : ℝ) : ℝ) : ℂ) =
        randomExpSumOn A a y ω * starRingEnd ℂ (randomExpSumOn A a y ω) := by
      rw [Real.rpow_two, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hsq, randomExpSumOn_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, ← fourier_neg, sub_eq_add_neg, fourier_add]
    ring
  rw [hpoint, integral_sum_univ _ fun j ↦ ?_]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_sum_univ _ fun k ↦ ?_]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, integral_fourier_torusHaar]
      simp [sub_eq_zero]
    · have hcont : Continuous
          (fun y : Torus ↦ (a j * starRingEnd ℂ (a k)) *
            fourier (simpleRandomWalk j.1 ω - simpleRandomWalk k.1 ω) y) :=
        continuous_const.mul
          (fourier (simpleRandomWalk j.1 ω - simpleRandomWalk k.1 ω)).continuous
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · refine integrable_sum_univ _ fun k ↦ ?_
    have hcont : Continuous
        (fun y : Torus ↦ (a j * starRingEnd ℂ (a k)) *
          fourier (simpleRandomWalk j.1 ω - simpleRandomWalk k.1 ω) y) :=
      continuous_const.mul
        (fourier (simpleRandomWalk j.1 ω - simpleRandomWalk k.1 ω)).continuous
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Unweighted `L^2` energy as a collision indicator sum over `A × A`. -/
theorem torusL2Energy_const_one (A : Finset ℕ) (ω : WalkSpace) :
    torusLpEnergy A 2 (fun _ ↦ 1) ω =
      ∑ j : A, ∑ k : A, if simpleRandomWalk j.1 ω = simpleRandomWalk k.1 ω then (1 : ℝ) else 0 := by
  have h := congr_arg Complex.re (torusL2Energy_eq_sum A (fun _ ↦ 1) ω)
  simpa using h

/-- Lemma 3.4 (`lem:strict majorization of the energy`): for every `ω ∈ Ω` and `a ∈ D`,
`‖S_A(a, ·, ω)‖_{L^2(𝕋)}^2 ≤ ‖S_A(1, ·, ω)‖_{L^2(𝕋)}^2`. -/
theorem torusL2Energy_le_one (A : Finset ℕ) {a : A → ℂ} (ha : a ∈ unitCoeffBall A)
    (ω : WalkSpace) :
    torusLpEnergy A 2 a ω ≤ torusLpEnergy A 2 (fun _ ↦ 1) ω := by
  have hnonneg := torusLpEnergy_nonneg A 2 a ω
  calc
    torusLpEnergy A 2 a ω
      = ‖(torusLpEnergy A 2 a ω : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
    _ = ‖∑ j : A, ∑ k : A, a j * starRingEnd ℂ (a k) *
          if simpleRandomWalk j.1 ω = simpleRandomWalk k.1 ω then (1 : ℂ) else 0‖ := by
        rw [torusL2Energy_eq_sum]
    _ ≤ ∑ j : A, ‖∑ k : A, a j * starRingEnd ℂ (a k) *
          if simpleRandomWalk j.1 ω = simpleRandomWalk k.1 ω then (1 : ℂ) else 0‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j : A, ∑ k : A, ‖a j * starRingEnd ℂ (a k) *
          if simpleRandomWalk j.1 ω = simpleRandomWalk k.1 ω then (1 : ℂ) else 0‖ :=
        Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _
    _ = ∑ j : A, ∑ k : A, ‖a j‖ * ‖a k‖ *
          if simpleRandomWalk j.1 ω = simpleRandomWalk k.1 ω then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_conj]
        split_ifs <;> simp
    _ ≤ ∑ j : A, ∑ k : A, (1 : ℝ) * 1 *
          if simpleRandomWalk j.1 ω = simpleRandomWalk k.1 ω then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
        have hδ : 0 ≤ if simpleRandomWalk j.1 ω = simpleRandomWalk k.1 ω then (1 : ℝ) else 0 := by
          split_ifs <;> norm_num
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (ha j) (ha k) (norm_nonneg _) zero_le_one) hδ
    _ = torusLpEnergy A 2 (fun _ ↦ 1) ω := by
        rw [torusL2Energy_const_one]
        simp

/-! ### Integrability and $L^p$-to-$L^2$ Interpolation on the Torus (Proposition 3.5) -/

/-- Integrability of `ω ↦ ‖S_A(a, ·, ω)‖_{L^p(𝕋)}^p` on `WalkSpace` for `a ∈ D` and `p ≥ 0`. -/
theorem integrable_torusLpEnergy (A : Finset ℕ) {p : ℝ} (hp : 0 ≤ p)
    {a : A → ℂ} (ha : a ∈ unitCoeffBall A) :
    Integrable (torusLpEnergy A p a) walkMeasure := by
  refine Integrable.of_bound (measurable_torusLpEnergy A p a).aestronglyMeasurable
    ((A.card : ℝ) ^ p) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (torusLpEnergy_nonneg A p a ω)]
  exact torusLpEnergy_le_card_rpow A hp ha ω

/-- Integrability of the unweighted `L^2` energy `ω ↦ ‖S_A(1, ·, ω)‖_{L^2(𝕋)}^2`. -/
theorem integrable_torusL2Energy_one (A : Finset ℕ) :
    Integrable (fun ω ↦ torusLpEnergy A 2 (fun _ ↦ 1) ω) walkMeasure :=
  integrable_torusLpEnergy A (by norm_num) (ones_mem_unitCoeffBall A)

/-- Integrability of the supremum torus `L^p` energy `sup_{a ∈ D} ‖S_A(a, ·, ω)‖_{L^p(𝕋)}^p`. -/
theorem integrable_supTorusLpEnergy (A : Finset ℕ) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (supTorusLpEnergy A p) walkMeasure := by
  refine Integrable.of_bound (measurable_supTorusLpEnergy A hp).aestronglyMeasurable
    ((A.card : ℝ) ^ p) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (supTorusLpEnergy_nonneg A hp ω)]
  exact supTorusLpEnergy_le_card_rpow A hp ω

/-- Pointwise `L^p`-to-`L^2` interpolation for `p ≥ 2` and `a ∈ D`:
`‖S_A(a, ·, ω)‖_{L^p(𝕋)}^p ≤ |A|^{p - 2} ‖S_A(1, ·, ω)‖_{L^2(𝕋)}^2`. -/
theorem torusLpEnergy_le_card_rpow_mul_L2 (A : Finset ℕ) {p : ℝ} (hp : 2 ≤ p)
    {a : A → ℂ} (ha : a ∈ unitCoeffBall A) (ω : WalkSpace) :
    torusLpEnergy A p a ω ≤ (A.card : ℝ) ^ (p - 2) * torusLpEnergy A 2 (fun _ ↦ 1) ω := by
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp
  have hp2 : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hp_pos : p ≠ 0 := by linarith
  have hinterp : torusLpEnergy A p a ω ≤ (A.card : ℝ) ^ (p - 2) * torusLpEnergy A 2 a ω := by
    rw [torusLpEnergy_def, torusLpEnergy_def, ← integral_const_mul]
    refine integral_mono (integrable_norm_randomExpSumOn_rpow A hp0 a ω)
      ((integrable_norm_randomExpSumOn_rpow A (by norm_num) a ω).const_mul _) fun y ↦ ?_
    set r : ℝ := ‖randomExpSumOn A a y ω‖
    have hr_nonneg : 0 ≤ r := norm_nonneg _
    have hr_split : r ^ p = r ^ (p - 2) * r ^ (2 : ℝ) := by
      rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
      · rw [← hr0, Real.zero_rpow hp_pos, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), mul_zero]
      · rw [← Real.rpow_add hr_pos, sub_add_cancel]
    rw [hr_split]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hr_nonneg (norm_randomExpSumOn_le_card A ha y ω) hp2)
      (Real.rpow_nonneg hr_nonneg 2)
  exact le_trans hinterp
    (mul_le_mul_of_nonneg_left (torusL2Energy_le_one A ha ω)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Proposition 3.5 (`prop:Interpolation and Bound on the Torus`): for `p ≥ 2` and any finite
`A ⊂ ℕ`,
`𝔼[sup_{a ∈ D} ‖S_A(a, ·)‖_{L^p(𝕋)}^p] ≤ |A|^{p - 2} 𝔼[‖S_A(1, ·)‖_{L^2(𝕋)}^2]`. -/
theorem expected_supTorusLpEnergy_le (A : Finset ℕ) {p : ℝ} (hp : 2 ≤ p) :
    ∫ ω : WalkSpace, supTorusLpEnergy A p ω ∂walkMeasure ≤
      (A.card : ℝ) ^ (p - 2) * ∫ ω : WalkSpace, torusLpEnergy A 2 (fun _ ↦ 1) ω ∂walkMeasure := by
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp
  calc
    ∫ ω : WalkSpace, supTorusLpEnergy A p ω ∂walkMeasure
      ≤ ∫ ω : WalkSpace, (A.card : ℝ) ^ (p - 2) * torusLpEnergy A 2 (fun _ ↦ 1) ω ∂walkMeasure := by
        refine integral_mono (integrable_supTorusLpEnergy A hp0)
          ((integrable_torusL2Energy_one A).const_mul _) fun ω ↦ ?_
        exact ciSup_le fun a ↦ torusLpEnergy_le_card_rpow_mul_L2 A hp a.2 ω
    _ = (A.card : ℝ) ^ (p - 2) *
          ∫ ω : WalkSpace, torusLpEnergy A 2 (fun _ ↦ 1) ω ∂walkMeasure :=
        integral_const_mul _ _

end Papers.arxiv_2512_16124
