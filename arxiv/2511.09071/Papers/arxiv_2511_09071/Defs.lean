module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mou Cai, Josef Dick, Takashi Goda, "A
   lattice algorithm with multiple shifts for function approximation in Korobov spaces",
   arXiv:2511.09071, https://arxiv.org/abs/2511.09071. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.WeightedRKHS
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.RankOneLattice
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Fourier.Monomial

/-!
# Definitions for Multiple-Shift Rank-1 Lattice Approximation in Korobov Spaces

This module defines the weighted Korobov space specialization, hyperbolic cross index sets,
rank-1 lattice duals and fibers, deterministic and randomized multiple-shift least-squares
approximation algorithms, the figure of merit, the CBC construction, and error functionals
for `arXiv:2511.09071`.

## Main declarations

* `productWeightSq`, `rWeight`, `korobovSqWeight`, `KorobovSpace`: weighted Korobov space
  `UnitAddTorus.WeightedFourierSpace d (korobovSqWeight α γ)` and its evaluation map `evalContCLM`.
* `hypCross`, `targetProd`, `optObjective`, `chosenRadius`, `infRadius`: hyperbolic cross
  `A_{α, γ, M}` and radius optimization quantities.
* `genVecFinset`, `unifGenVecMeasure`, `dualLattice`, `fiber`, `fiberLength`, `maxFiberLength`,
  `fiberResidues`, `residueFiber`: rank-1 lattice dual, fibers, and fiber partition.
* `discreteFourierCoeff`, `shiftedDiscreteFourierCoeff`, `fiberMatrix`, `fiberGram`,
  `shiftDiagMatrix`, `algFiberRHSVec`, `fiberCoeffRand`, `approxAlgRand`, `approxAlgDet`:
  deterministic and randomized multiple-shift lattice approximation algorithms.
* `meritRho`, `korobovP`, `cbcGenVec`, `unifShiftsMeasure`, `GoodShifts`,
  `worstCaseLInfError`, `randCaseL2Error`: figure of merit, CBC generator, conditioning predicate,
  and error measures.

## Source correspondence

* `Lat_Approx2.tex`:
  * Section 2.1: `rWeight`, `KorobovSpace`, `hypCross`, `infRadius`,
    `chosenRadius`.
  * Section 2.2: `dualLattice`, `fiber`, `fiberLength`,
    `maxFiberLength`.
  * Section 3.1–3.3:
    `discreteFourierCoeff`, `shiftedDiscreteFourierCoeff`, `fiberMatrix`, `fiberGram`,
    `shiftDiagMatrix`, `approxAlgRand`, `approxAlgDet`.
  * Section 3.4–3.7: `meritRho`, `korobovP`, `cbcGenVec`, `GoodShifts`.
  * Section 4.1–4.2: `worstCaseLInfError`, `randCaseL2Error`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ENNReal Matrix Matrix.Norms.L2Operator
open Finset MeasureTheory UnitAddTorus

namespace Papers.arxiv_2511_09071

/-! ### 1. Weighted Korobov Space and Product Weights -/

/-- Product weights squared `Γ_u = ∏ j ∈ u, (γ j)^2` matching `QMC.korobovWeight`. -/
def productWeightSq {d : ℕ} (γ : Fin d → ℝ) (u : Finset (Fin d)) : ℝ :=
  ∏ j ∈ u, (γ j) ^ 2

/-- Definitional unfolding of `productWeightSq`. -/
theorem productWeightSq_def {d : ℕ} (γ : Fin d → ℝ) (u : Finset (Fin d)) :
    productWeightSq γ u = ∏ j ∈ u, (γ j) ^ 2 := by rfl

@[simp] theorem productWeightSq_empty {d : ℕ} (γ : Fin d → ℝ) :
    productWeightSq γ ∅ = 1 := by simp [productWeightSq]

/-- Positivity of `productWeightSq` when coordinate weights are positive. -/
theorem productWeightSq_pos {d : ℕ} {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j)
    (u : Finset (Fin d)) : 0 < productWeightSq γ u :=
  Finset.prod_pos fun j _ ↦ sq_pos_of_pos (hγ j)

/-- Frequency weight `r_{α, γ}(k) = ∏_{j ∈ u(k)} |k_j|^α / γ_j` from Section 2.1. -/
def rWeight {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) (k : Fin d → ℤ) : ℝ :=
  ∏ j ∈ QMC.intVecSupport k, |(k j : ℝ)| ^ α / γ j

/-- Definitional unfolding of `rWeight`. -/
theorem rWeight_def {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) (k : Fin d → ℤ) :
    rWeight α γ k = ∏ j ∈ QMC.intVecSupport k, |(k j : ℝ)| ^ α / γ j := by rfl

@[simp] theorem rWeight_zero {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) :
    rWeight α γ (0 : Fin d → ℤ) = 1 := by simp [rWeight]

/-- Positivity of `rWeight` when coordinate weights are positive. -/
theorem rWeight_pos {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j)
    (k : Fin d → ℤ) : 0 < rWeight α γ k := by
  rw [rWeight_def]
  refine Finset.prod_pos fun j hj ↦ div_pos ?_ (hγ j)
  exact Real.rpow_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (QMC.mem_intVecSupport.mp hj))) α

/-- Nonnegativity of `rWeight` when coordinate weights are positive. -/
theorem rWeight_nonneg {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j)
    (k : Fin d → ℤ) : 0 ≤ rWeight α γ k :=
  (rWeight_pos hγ k).le

/-- Lower bound `1 ≤ rWeight α γ k` when `0 ≤ α` and `∀ j, 0 < γ j ∧ γ j ≤ 1`. -/
theorem one_le_rWeight {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hα : 0 ≤ α)
    (hγ : ∀ j, 0 < γ j ∧ γ j ≤ 1) (k : Fin d → ℤ) : 1 ≤ rWeight α γ k := by
  rw [rWeight_def]
  have hterm : ∀ j ∈ QMC.intVecSupport k, 1 ≤ |(k j : ℝ)| ^ α / γ j := fun j hj ↦ by
    have hkj : (1 : ℝ) ≤ |(k j : ℝ)| := by
      exact_mod_cast Int.one_le_abs (QMC.mem_intVecSupport.mp hj)
    have hnum : (1 : ℝ) ≤ |(k j : ℝ)| ^ α := Real.one_le_rpow hkj hα
    exact (one_le_div (hγ j).1).mpr ((hγ j).2.trans hnum)
  suffices h : ∀ s : Finset (Fin d), (∀ j ∈ s, 1 ≤ |(k j : ℝ)| ^ α / γ j) →
      1 ≤ ∏ j ∈ s, |(k j : ℝ)| ^ α / γ j from h _ hterm
  classical
  intro s hs
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact one_le_mul_of_one_le_of_one_le (hs j (Finset.mem_insert_self j s))
      (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))

/-- Monotonicity of `rWeight` under scalar multiplication by `q ≥ 1`. -/
theorem rWeight_le_mul_nat {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hα : 0 ≤ α)
    (hγ : ∀ j, 0 < γ j) {q : ℕ} (hq : 1 ≤ q) (h : Fin d → ℤ) :
    rWeight α γ h ≤ rWeight α γ (fun j ↦ (q : ℤ) * h j) := by
  have hq0 : q ≠ 0 := by omega
  have hsupp : QMC.intVecSupport (fun j ↦ (q : ℤ) * h j) = QMC.intVecSupport h := by
    ext j; simp [QMC.mem_intVecSupport, mul_eq_zero, hq0]
  rw [rWeight_def, rWeight_def, hsupp]
  have hterm : ∀ j : Fin d, 0 ≤ |(h j : ℝ)| ^ α / γ j ∧
      |(h j : ℝ)| ^ α / γ j ≤ |(((q : ℤ) * h j : ℤ) : ℝ)| ^ α / γ j := fun j ↦ by
    refine ⟨div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hγ j).le,
      div_le_div_of_nonneg_right ?_ (hγ j).le⟩
    have hq_real : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hle : |(h j : ℝ)| ≤ |(((q : ℤ) * h j : ℤ) : ℝ)| := by
      push_cast
      rw [abs_mul, Nat.abs_cast]
      exact le_mul_of_one_le_left (abs_nonneg _) hq_real
    exact Real.rpow_le_rpow (abs_nonneg _) hle hα
  classical
  induction (QMC.intVecSupport h) using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact mul_le_mul (hterm j).2 ih
      (Finset.prod_nonneg fun i _ ↦ (hterm i).1)
      ((hterm j).1.trans (hterm j).2)

/-- Squared Korobov weight `r_{α, γ}(k)^2 = QMC.korobovWeight α (productWeightSq γ) k`. -/
def korobovSqWeight {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) (k : Fin d → ℤ) : ℝ :=
  QMC.korobovWeight α (productWeightSq γ) k

/-- Definitional unfolding of `korobovSqWeight`. -/
theorem korobovSqWeight_def {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) (k : Fin d → ℤ) :
    korobovSqWeight α γ k = QMC.korobovWeight α (productWeightSq γ) k := by rfl

@[simp] theorem korobovSqWeight_zero {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) :
    korobovSqWeight α γ (0 : Fin d → ℤ) = 1 := by
  simp [korobovSqWeight, QMC.korobovWeight_zero]

/-- Identity `korobovSqWeight α γ k = (rWeight α γ k)^2`. -/
theorem korobovSqWeight_eq_sq {d : ℕ} (α : ℝ) (γ : Fin d → ℝ)
    (k : Fin d → ℤ) : korobovSqWeight α γ k = (rWeight α γ k) ^ 2 := by
  rw [korobovSqWeight_def, QMC.korobovWeight_def, productWeightSq_def, rWeight_def,
    ← Finset.prod_inv_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [div_pow, ← Real.rpow_natCast (|(k j : ℝ)| ^ α), ← Real.rpow_mul (abs_nonneg _),
    Nat.cast_ofNat, mul_comm α 2, div_eq_inv_mul, mul_comm]

/-- Positivity of `korobovSqWeight`. -/
theorem korobovSqWeight_pos {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j)
    (k : Fin d → ℤ) : 0 < korobovSqWeight α γ k :=
  QMC.korobovWeight_pos (productWeightSq_pos hγ) k

/-- Summability of `(korobovSqWeight α γ k)⁻¹` for `α > 1 / 2` and positive weights `γ`. -/
theorem summable_inv_korobovSqWeight {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hα : 1 / 2 < α)
    (hγ : ∀ j, 0 < γ j) : Summable fun k : Fin d → ℤ ↦ (korobovSqWeight α γ k)⁻¹ :=
  QMC.summable_korobovWeight_inv hα (productWeightSq_pos hγ)

/-- `Fact` witness for positivity of `korobovSqWeight`. -/
theorem fact_korobovSqWeight_pos {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) :
    Fact (∀ k : Fin d → ℤ, 0 < korobovSqWeight α γ k) :=
  ⟨korobovSqWeight_pos hγ⟩

/-- `Fact` witness for inverse summability of `korobovSqWeight`. -/
theorem fact_korobovSqWeight_summable {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hα : 1 / 2 < α)
    (hγ : ∀ j, 0 < γ j) :
    Fact (Summable fun k : Fin d → ℤ ↦ (korobovSqWeight α γ k)⁻¹) :=
  ⟨summable_inv_korobovSqWeight hα hγ⟩

/-- The weighted Korobov Hilbert space `K_{d, α, γ}` realized as `WeightedFourierSpace`. -/
abbrev KorobovSpace (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) :=
  WeightedFourierSpace d (korobovSqWeight α γ)

section KorobovEval

variable {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
  [hr : Fact (∀ k, 0 < korobovSqWeight α γ k)]
  [hr_inv : Fact (Summable fun k ↦ (korobovSqWeight α γ k)⁻¹)]

/-- Pointwise evaluation of `KorobovSpace` is additive. -/
theorem evalFun_add (f g : KorobovSpace d α γ) (x : UnitAddTorus (Fin d)) :
    WeightedFourierSpace.evalFun (f + g) x =
      WeightedFourierSpace.evalFun f x + WeightedFourierSpace.evalFun g x := by
  simp only [WeightedFourierSpace.evalFun_apply, WeightedFourierSpace.coeff_add, add_mul]
  exact (WeightedFourierSpace.summable_coeff_mul_mFourier f x).tsum_add
    (WeightedFourierSpace.summable_coeff_mul_mFourier g x)

omit hr hr_inv in
/-- Pointwise evaluation of `KorobovSpace` is `ℂ`-homogeneous. -/
theorem evalFun_smul (c : ℂ) (f : KorobovSpace d α γ) (x : UnitAddTorus (Fin d)) :
    WeightedFourierSpace.evalFun (c • f) x = c * WeightedFourierSpace.evalFun f x := by
  simp only [WeightedFourierSpace.evalFun_apply, WeightedFourierSpace.coeff_smul, mul_assoc]
  exact tsum_mul_left

/-- Pointwise evaluation bound `‖evalFun f x‖ ≤ √(∑_k r(k)⁻²) * ‖f‖`. -/
theorem norm_evalFun_le (f : KorobovSpace d α γ) (x : UnitAddTorus (Fin d)) :
    ‖WeightedFourierSpace.evalFun f x‖ ≤
      Real.sqrt (∑' k : Fin d → ℤ, (korobovSqWeight α γ k)⁻¹) * ‖f‖ := by
  rw [WeightedFourierSpace.evalFun_apply]
  refine (norm_tsum_le_tsum_norm (by
    simpa only [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one] using
      WeightedFourierSpace.summable_norm_coeff f)).trans ?_
  simpa only [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one] using
    WeightedFourierSpace.tsum_norm_coeff_le f

private def evalContLinear : KorobovSpace d α γ →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ) where
  toFun f := ⟨WeightedFourierSpace.evalFun f, WeightedFourierSpace.continuous_evalFun f⟩
  map_add' f g := by ext x; exact evalFun_add f g x
  map_smul' c f := by ext x; exact evalFun_smul c f x

/-- Continuous function embedding `KorobovSpace d α γ →L[ℂ] C(UnitAddTorus (Fin d), ℂ)`. -/
def evalContCLM : KorobovSpace d α γ →L[ℂ] C(UnitAddTorus (Fin d), ℂ) :=
  evalContLinear.mkContinuous
    (Real.sqrt (∑' k : Fin d → ℤ, (korobovSqWeight α γ k)⁻¹)) fun f ↦
      (ContinuousMap.norm_le (evalContLinear f)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))).mpr fun x ↦ by
        simpa [evalContLinear] using norm_evalFun_le f x

@[simp] theorem evalContCLM_apply (f : KorobovSpace d α γ) (x : UnitAddTorus (Fin d)) :
    evalContCLM f x = WeightedFourierSpace.evalFun f x := by simp [evalContCLM, evalContLinear]

end KorobovEval

/-! ### 2. Hyperbolic Cross and Radius Optimization -/

/-- Weighted hyperbolic cross `A_{α, γ, M} = {k ∈ ℤ^d | r_{α, γ}(k) < M}` (strict inequality). -/
def hypCross (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (M : ℝ) : Finset (Fin d → ℤ) := by
  classical
  exact (QMC.korobovFreqSet α (productWeightSq γ) (max M 0 ^ 2)).filter fun k ↦ rWeight α γ k < M

/-- Definitional characterization of `hypCross`. -/
theorem hypCross_def (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (M : ℝ) :
    hypCross d α γ M = by
      classical
      exact (QMC.korobovFreqSet α (productWeightSq γ) (max M 0 ^ 2)).filter fun k ↦
        rWeight α γ k < M := by rfl

@[simp] theorem mem_hypCross {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hα : 0 < α) (hγ : ∀ j, 0 < γ j)
    {M : ℝ} {k : Fin d → ℤ} : k ∈ hypCross d α γ M ↔ rWeight α γ k < M := by
  classical
  rw [hypCross_def, Finset.mem_filter, QMC.mem_korobovFreqSet hα (productWeightSq_pos hγ)]
  refine ⟨fun h ↦ h.2, fun hk ↦ ⟨?_, hk⟩⟩
  have hrpos : 0 < rWeight α γ k := rWeight_pos hγ k
  have hk_le : rWeight α γ k ≤ max M 0 := hk.le.trans (le_max_left M 0)
  rw [← korobovSqWeight_def, korobovSqWeight_eq_sq α γ k]
  exact pow_le_pow_left₀ hrpos.le hk_le 2

/-- Zero frequency belongs to `hypCross d α γ M` whenever `1 < M`. -/
theorem zero_mem_hypCross {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hα : 0 < α) (hγ : ∀ j, 0 < γ j)
    {M : ℝ} (hM : 1 < M) : (0 : Fin d → ℤ) ∈ hypCross d α γ M := by
  rw [mem_hypCross hα hγ, rWeight_zero]
  exact hM

/-- Hyperbolic cross is empty when `M ≤ 1`, `0 < α`, and `0 < γ_j ≤ 1`. -/
theorem hypCross_eq_empty_of_le_one {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hα : 0 < α)
    (hγ : ∀ j, 0 < γ j ∧ γ j ≤ 1) {M : ℝ} (hM : M ≤ 1) : hypCross d α γ M = ∅ := by
  ext k
  rw [mem_hypCross hα (fun j ↦ (hγ j).1)]
  simp only [Finset.notMem_empty, iff_false, not_lt]
  exact hM.trans (one_le_rWeight hα.le hγ k)

/-- Zeta product `∏ j, (1 + 2 γ_j^λ ζ(α λ))` appearing in Lemma 1 and radius formulas. -/
def targetProd (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (lam : ℝ) : ℝ :=
  ∏ j : Fin d, (1 + 2 * (γ j) ^ lam * QMC.realZeta (α * lam))

/-- Definitional unfolding of `targetProd`. -/
theorem targetProd_def (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (lam : ℝ) :
    targetProd d α γ lam =
      ∏ j : Fin d, (1 + 2 * (γ j) ^ lam * QMC.realZeta (α * lam)) := by rfl

/-- Objective function `(c / targetProd d α γ lam)^(1 / lam)` extended by `0` for `lam ≤ 1/α`. -/
def optObjective (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (c lam : ℝ) : ℝ :=
  if lam ≤ 1 / α then 0 else (c / targetProd d α γ lam) ^ (1 / lam)

/-- Definitional unfolding of `optObjective`. -/
theorem optObjective_def (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (c lam : ℝ) :
    optObjective d α γ c lam =
      if lam ≤ 1 / α then 0 else (c / targetProd d α γ lam) ^ (1 / lam) := by rfl

/-- Optimal radius `M(c) = sup_{1/α < λ ≤ 2} (c / targetProd(λ))^(1/λ)` (`eq:MN`, `cbc_rho`,
`eq:MN2`). -/
def chosenRadius (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (c : ℝ) : ℝ :=
  sSup (optObjective d α γ c '' Set.Ioc (1 / α) 2)

/-- Definitional unfolding of `chosenRadius`. -/
theorem chosenRadius_def (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (c : ℝ) :
    chosenRadius d α γ c = sSup (optObjective d α γ c '' Set.Ioc (1 / α) 2) := by rfl

/-- Infimum radius `M(α, γ, N) = inf { M* > 0 | |A_{α, γ, M*}| > N }` (`eq:def_M`). -/
def infRadius (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) : ℝ :=
  sInf {M : ℝ | 0 < M ∧ N < (hypCross d α γ M).card}

/-- Definitional unfolding of `infRadius`. -/
theorem infRadius_def (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) :
    infRadius d α γ N = sInf {M : ℝ | 0 < M ∧ N < (hypCross d α γ M).card} := by rfl

/-! ### 3. Rank-1 Lattice Generators, Dual Lattice, and Fibers -/

/-- Set `{1, ..., N - 1}^d ⊂ ℤ^d` of valid generating vectors. -/
def genVecFinset (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Ico (1 : ℤ) (N : ℤ)

/-- Definitional unfolding of `genVecFinset`. -/
theorem genVecFinset_def (d N : ℕ) :
    genVecFinset d N = Fintype.piFinset fun _ ↦ Finset.Ico (1 : ℤ) (N : ℤ) := by rfl

@[simp] theorem mem_genVecFinset {d N : ℕ} {g : Fin d → ℤ} :
    g ∈ genVecFinset d N ↔ ∀ j : Fin d, 1 ≤ g j ∧ g j < (N : ℤ) := by
  simp [genVecFinset]

/-- Cardinality of `genVecFinset d N` equals `(N - 1) ^ d` for `1 ≤ N`. -/
theorem card_genVecFinset {d N : ℕ} (hN : 1 ≤ N) :
    (genVecFinset d N).card = (N - 1) ^ d := by
  rw [genVecFinset_def, Fintype.card_piFinset]
  simp only [Int.card_Ico, Finset.prod_const, Finset.card_fin]
  congr 1; omega

/-- Uniform probability measure on `{1, ..., N - 1}^d`. -/
def unifGenVecMeasure (d N : ℕ) : Measure (Fin d → ℤ) :=
  Measure.uniformOfFinset (genVecFinset d N)

/-- Definitional unfolding of `unifGenVecMeasure`. -/
theorem unifGenVecMeasure_def (d N : ℕ) :
    unifGenVecMeasure d N = Measure.uniformOfFinset (genVecFinset d N) := by rfl

/-- `unifGenVecMeasure d N` is a probability measure whenever `2 ≤ N`. -/
theorem isProbabilityMeasure_unifGenVecMeasure {d N : ℕ} (hN : 2 ≤ N) :
    IsProbabilityMeasure (unifGenVecMeasure d N) := by
  refine ⟨?_⟩
  rw [unifGenVecMeasure_def, Measure.uniformOfFinset_apply]
  have hne : 0 < (genVecFinset d N).card := by
    rw [card_genVecFinset (by omega)]
    exact pow_pos (by omega) d
  have hfilt : (genVecFinset d N).filter (fun _ ↦ True) = genVecFinset d N := by
    ext g; simp
  simp only [Set.mem_univ, hfilt, ENNReal.div_self (Nat.cast_ne_zero.mpr hne.ne')
    (ENNReal.natCast_ne_top _)]

/-- Dual lattice `L_N^⊥(g) = {k ∈ ℤ^d | k · g ≡ 0 (mod N)}`. -/
def dualLattice (d N : ℕ) (g : Fin d → ℤ) : Set (Fin d → ℤ) :=
  {k : Fin d → ℤ | (N : ℤ) ∣ QMC.intDot k g}

@[simp] theorem mem_dualLattice {d N : ℕ} {g k : Fin d → ℤ} :
    k ∈ dualLattice d N g ↔ (N : ℤ) ∣ QMC.intDot k g := Iff.rfl

/-- Fiber `Γ_{α, γ, N}(ℓ; g) = {k ∈ A_{α, γ, M} | k · g ≡ ℓ · g (mod N)}`. -/
def fiber (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ) (M : ℝ)
    (l : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (hypCross d α γ M).filter fun k ↦ (N : ℤ) ∣ QMC.intDot (k - l) g

/-- Definitional unfolding of `fiber`. -/
theorem fiber_def (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ) (M : ℝ)
    (l : Fin d → ℤ) :
    fiber d α γ N g M l =
      (hypCross d α γ M).filter fun k ↦ (N : ℤ) ∣ QMC.intDot (k - l) g := by rfl

@[simp] theorem mem_fiber {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} {N : ℕ} {g : Fin d → ℤ}
    {M : ℝ} {l k : Fin d → ℤ} :
    k ∈ fiber d α γ N g M l ↔ k ∈ hypCross d α γ M ∧ (N : ℤ) ∣ QMC.intDot (k - l) g := by
  simp [fiber]

/-- Fiber length `R_{α, γ, N}(ℓ; g) = |Γ_{α, γ, N}(ℓ; g)|`. -/
def fiberLength (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ) (M : ℝ)
    (l : Fin d → ℤ) : ℕ :=
  (fiber d α γ N g M l).card

/-- Definitional unfolding of `fiberLength`. -/
theorem fiberLength_def (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ) (M : ℝ)
    (l : Fin d → ℤ) : fiberLength d α γ N g M l = (fiber d α γ N g M l).card := by rfl

/-- Maximal fiber length `R_{α, γ, N}(g) = max_{ℓ ∈ A_{α, γ, M}} R_{α, γ, N}(ℓ; g)`. -/
def maxFiberLength (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ) (M : ℝ) : ℕ :=
  (hypCross d α γ M).sup fun l ↦ fiberLength d α γ N g M l

/-- Definitional unfolding of `maxFiberLength`. -/
theorem maxFiberLength_def (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ) (M : ℝ) :
    maxFiberLength d α γ N g M =
      (hypCross d α γ M).sup fun l ↦ fiberLength d α γ N g M l := by rfl

/-- Distinct residues modulo `N` realized on `hypCross d α γ M`, indexing the partition. -/
def fiberResidues (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ) (M : ℝ) :
    Finset (ZMod N) :=
  (hypCross d α γ M).image fun k ↦ (QMC.intDot k g : ZMod N)

/-- Definitional unfolding of `fiberResidues`. -/
theorem fiberResidues_def (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ) (M : ℝ) :
    fiberResidues d α γ N g M =
      (hypCross d α γ M).image fun k ↦ (QMC.intDot k g : ZMod N) := by rfl

/-- The fiber corresponding to residue class `r : ZMod N`. -/
def residueFiber (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ) (M : ℝ)
    (r : ZMod N) : Finset (Fin d → ℤ) :=
  (hypCross d α γ M).filter fun k ↦ (QMC.intDot k g : ZMod N) = r

/-- Definitional unfolding of `residueFiber`. -/
theorem residueFiber_def (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ) (M : ℝ)
    (r : ZMod N) :
    residueFiber d α γ N g M r =
      (hypCross d α γ M).filter fun k ↦ (QMC.intDot k g : ZMod N) = r := by rfl

@[simp] theorem mem_residueFiber {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} {N : ℕ} {g : Fin d → ℤ}
    {M : ℝ} {r : ZMod N} {k : Fin d → ℤ} :
    k ∈ residueFiber d α γ N g M r ↔
      k ∈ hypCross d α γ M ∧ (QMC.intDot k g : ZMod N) = r := by
  simp [residueFiber]

/-- `residueFiber` coincides with `fiber` along any representative `l` with residue `r`. -/
theorem residueFiber_eq_fiber {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} {N : ℕ} {g : Fin d → ℤ}
    {M : ℝ} {l : Fin d → ℤ} :
    residueFiber d α γ N g M (QMC.intDot l g : ZMod N) = fiber d α γ N g M l := by
  ext k
  simp only [mem_residueFiber, mem_fiber, ZMod.intCast_eq_intCast_iff_dvd_sub,
    QMC.intDot_sub_left]
  rw [dvd_sub_comm]

/-- Every residue fiber has cardinality bounded by `maxFiberLength`. -/
theorem card_residueFiber_le_maxFiberLength {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} {N : ℕ}
    {g : Fin d → ℤ} {M : ℝ} (r : ZMod N) :
    (residueFiber d α γ N g M r).card ≤ maxFiberLength d α γ N g M := by
  by_cases hne : (residueFiber d α γ N g M r).Nonempty
  · rcases hne with ⟨l, hl⟩
    rw [mem_residueFiber] at hl
    rw [← hl.2, residueFiber_eq_fiber]
    exact Finset.le_sup (f := fun x ↦ fiberLength d α γ N g M x) hl.1
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- `maxFiberLength` bounds `fiberLength` for every `l ∈ ℤ^d`. -/
theorem fiberLength_le_maxFiberLength {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} {N : ℕ}
    {g : Fin d → ℤ} {M : ℝ} (l : Fin d → ℤ) :
    fiberLength d α γ N g M l ≤ maxFiberLength d α γ N g M := by
  rw [fiberLength_def, ← residueFiber_eq_fiber]
  exact card_residueFiber_le_maxFiberLength (QMC.intDot l g : ZMod N)

/-- `0 < maxFiberLength` whenever `hypCross` is nonempty. -/
theorem maxFiberLength_pos_of_nonempty {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} {N : ℕ}
    {g : Fin d → ℤ} {M : ℝ} (hne : (hypCross d α γ M).Nonempty) :
    0 < maxFiberLength d α γ N g M := by
  rcases hne with ⟨l, hl⟩
  have h1 : 1 ≤ fiberLength d α γ N g M l := Finset.card_pos.mpr ⟨l, mem_fiber.mpr ⟨hl, by simp⟩⟩
  exact le_trans h1 (fiberLength_le_maxFiberLength l)

/-! ### 4. Multiple-Shift Lattice Approximation Algorithms -/

/-- Canonical enumeration `Fin Γ.card ≃ Γ` of a finite frequency fiber `Γ`. -/
def fiberEnum {d : ℕ} (Γ : Finset (Fin d → ℤ)) : Fin Γ.card ≃ Γ :=
  (Γ.equivFin).symm

/-- Definitional unfolding of `fiberEnum`. -/
theorem fiberEnum_def {d : ℕ} (Γ : Finset (Fin d → ℤ)) :
    fiberEnum Γ = (Γ.equivFin).symm := by rfl

/-- Discrete lattice Fourier sum `F_N(f, ℓ, y)` (first convention in Section 3.1 / Remark 2). -/
def discreteFourierCoeff {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (N : ℕ) (g : Fin d → ℤ)
    (f : KorobovSpace d α γ) (l : Fin d → ℤ) (y : UnitAddTorus (Fin d)) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ n : Fin N,
    WeightedFourierSpace.evalFun f (QMC.rankOneLatticePoint N g n + y) *
      UnitAddTorus.mFourier (-l) (QMC.rankOneLatticePoint N g n)

/-- Definitional unfolding of `discreteFourierCoeff`. -/
theorem discreteFourierCoeff_def {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (N : ℕ) (g : Fin d → ℤ)
    (f : KorobovSpace d α γ) (l : Fin d → ℤ) (y : UnitAddTorus (Fin d)) :
    discreteFourierCoeff N g f l y =
      ((N : ℂ)⁻¹) * ∑ n : Fin N,
        WeightedFourierSpace.evalFun f (QMC.rankOneLatticePoint N g n + y) *
          UnitAddTorus.mFourier (-l) (QMC.rankOneLatticePoint N g n) := by rfl

/-- Shifted-discretization discrete Fourier coefficient `F̃_N(f, ℓ, y)` (second convention). -/
def shiftedDiscreteFourierCoeff {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (N : ℕ) (g : Fin d → ℤ)
    (f : KorobovSpace d α γ) (l : Fin d → ℤ) (y : UnitAddTorus (Fin d)) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ n : Fin N,
    WeightedFourierSpace.evalFun f (QMC.rankOneLatticePoint N g n + y) *
      UnitAddTorus.mFourier (-l) (QMC.rankOneLatticePoint N g n + y)

/-- Definitional unfolding of `shiftedDiscreteFourierCoeff`. -/
theorem shiftedDiscreteFourierCoeff_def {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (N : ℕ) (g : Fin d → ℤ)
    (f : KorobovSpace d α γ) (l : Fin d → ℤ) (y : UnitAddTorus (Fin d)) :
    shiftedDiscreteFourierCoeff N g f l y =
      ((N : ℂ)⁻¹) * ∑ n : Fin N,
        WeightedFourierSpace.evalFun f (QMC.rankOneLatticePoint N g n + y) *
          UnitAddTorus.mFourier (-l) (QMC.rankOneLatticePoint N g n + y) := by rfl

/-- Phase matrix `B(Γ, {y_m^{(s)}}) ∈ ℂ^{(v S) × v}` for a fiber `Γ` of size `v ≤ R`. -/
def fiberMatrix {d : ℕ} (Γ : Finset (Fin d → ℤ)) {R S : ℕ} (hR : Γ.card ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) : Matrix (Fin Γ.card × Fin S) (Fin Γ.card) ℂ :=
  Matrix.of fun ms i ↦ UnitAddTorus.mFourier (fiberEnum Γ i).1 (y (Fin.castLE hR ms.1) ms.2)

@[simp] theorem fiberMatrix_apply {d : ℕ} (Γ : Finset (Fin d → ℤ)) {R S : ℕ} (hR : Γ.card ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (m i : Fin Γ.card) (s : Fin S) :
    fiberMatrix Γ hR y (m, s) i =
      UnitAddTorus.mFourier (fiberEnum Γ i).1 (y (Fin.castLE hR m) s) := by rfl

/-- Gram matrix `G = B^H B` associated with a fiber `Γ`. -/
def fiberGram {d : ℕ} (Γ : Finset (Fin d → ℤ)) {R S : ℕ} (hR : Γ.card ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) : Matrix (Fin Γ.card) (Fin Γ.card) ℂ :=
  (fiberMatrix Γ hR y)ᴴ * fiberMatrix Γ hR y

/-- Definitional unfolding of `fiberGram`. -/
theorem fiberGram_def {d : ℕ} (Γ : Finset (Fin d → ℤ)) {R S : ℕ} (hR : Γ.card ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) :
    fiberGram Γ hR y = (fiberMatrix Γ hR y)ᴴ * fiberMatrix Γ hR y := by rfl

/-- Exponential sum entry `g(ℓ₁, ℓ₂) = ∑_{m < v} ∑_{s < S} exp(-2πi (ℓ₁ - ℓ₂) · y_m^{(s)})`. -/
def fiberGramEntry {d : ℕ} {R S : ℕ} (v : ℕ) (hv : v ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (l₁ l₂ : Fin d → ℤ) : ℂ :=
  ∑ m : Fin v, ∑ s : Fin S, UnitAddTorus.mFourier (-(l₁ - l₂)) (y (Fin.castLE hv m) s)

/-- Definitional unfolding of `fiberGramEntry`. -/
theorem fiberGramEntry_def {d : ℕ} {R S : ℕ} (v : ℕ) (hv : v ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (l₁ l₂ : Fin d → ℤ) :
    fiberGramEntry v hv y l₁ l₂ =
      ∑ m : Fin v, ∑ s : Fin S, UnitAddTorus.mFourier (-(l₁ - l₂)) (y (Fin.castLE hv m) s) := by
  rfl

/-- Entrywise formula for `fiberGram`. -/
theorem fiberGram_apply {d : ℕ} (Γ : Finset (Fin d → ℤ)) {R S : ℕ} (hR : Γ.card ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (i i' : Fin Γ.card) :
    fiberGram Γ hR y i i' =
      fiberGramEntry Γ.card hR y (fiberEnum Γ i).1 (fiberEnum Γ i').1 := by
  rw [fiberGram_def, fiberGramEntry_def, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.conjTranspose_apply, fiberMatrix_apply, fiberMatrix_apply, RCLike.star_def,
    ← UnitAddTorus.mFourier_neg, ← UnitAddTorus.mFourier_add,
    show -(fiberEnum Γ i).1 + (fiberEnum Γ i').1 =
      -((fiberEnum Γ i).1 - (fiberEnum Γ i').1) by abel]

/-- Diagonal phase matrix `D_j(Δ) = diag(e^{2πi ℓ_{j,i} · Δ})` from Algorithm 1. -/
def shiftDiagMatrix {d : ℕ} (Γ : Finset (Fin d → ℤ)) (Δ : UnitAddTorus (Fin d)) :
    Matrix (Fin Γ.card) (Fin Γ.card) ℂ :=
  Matrix.diagonal fun i ↦ UnitAddTorus.mFourier (fiberEnum Γ i).1 Δ

/-- Definitional unfolding of `shiftDiagMatrix`. -/
theorem shiftDiagMatrix_def {d : ℕ} (Γ : Finset (Fin d → ℤ)) (Δ : UnitAddTorus (Fin d)) :
    shiftDiagMatrix Γ Δ = Matrix.diagonal fun i ↦ UnitAddTorus.mFourier (fiberEnum Γ i).1 Δ := by
  rfl

@[simp] theorem shiftDiagMatrix_zero {d : ℕ} (Γ : Finset (Fin d → ℤ)) :
    shiftDiagMatrix Γ 0 = 1 := by
  ext i j
  rw [shiftDiagMatrix_def]
  by_cases hij : i = j
  · subst hij; simp [UnitAddTorus.mFourier]
  · simp [hij]

/-- Right-hand side vector `(q_j)_{(m,s)} = F_N(f, ℓ_{j,m}, y_m^{(s)} + Δ)` in Algorithm 1. -/
def algFiberRHSVec {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (N : ℕ) (g : Fin d → ℤ)
    (f : KorobovSpace d α γ) (Γ : Finset (Fin d → ℤ)) {R S : ℕ} (hR : Γ.card ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (Δ : UnitAddTorus (Fin d)) :
    Fin Γ.card × Fin S → ℂ :=
  fun ms ↦ discreteFourierCoeff N g f (fiberEnum Γ ms.1).1 (y (Fin.castLE hR ms.1) ms.2 + Δ)

@[simp] theorem algFiberRHSVec_apply {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (N : ℕ) (g : Fin d → ℤ)
    (f : KorobovSpace d α γ) (Γ : Finset (Fin d → ℤ)) {R S : ℕ} (hR : Γ.card ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (Δ : UnitAddTorus (Fin d))
    (m : Fin Γ.card) (s : Fin S) :
    algFiberRHSVec N g f Γ hR y Δ (m, s) =
      discreteFourierCoeff N g f (fiberEnum Γ m).1 (y (Fin.castLE hR m) s + Δ) := by rfl

/-- Recovered Fourier coefficient vector `D_j(Δ)⁻¹ (B_j^H B_j)⁻¹ B_j^H q_j` on fiber `Γ`. -/
def fiberCoeffRand {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (N : ℕ) (g : Fin d → ℤ)
    (f : KorobovSpace d α γ) (Γ : Finset (Fin d → ℤ)) {R S : ℕ} (hR : Γ.card ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (Δ : UnitAddTorus (Fin d)) :
    Fin Γ.card → ℂ :=
  (shiftDiagMatrix Γ Δ)⁻¹ *ᵥ
    ((fiberGram Γ hR y)⁻¹ *ᵥ ((fiberMatrix Γ hR y)ᴴ *ᵥ algFiberRHSVec N g f Γ hR y Δ))

/-- Definitional unfolding of `fiberCoeffRand`. -/
theorem fiberCoeffRand_def {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (N : ℕ) (g : Fin d → ℤ)
    (f : KorobovSpace d α γ) (Γ : Finset (Fin d → ℤ)) {R S : ℕ} (hR : Γ.card ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (Δ : UnitAddTorus (Fin d)) :
    fiberCoeffRand N g f Γ hR y Δ =
      (shiftDiagMatrix Γ Δ)⁻¹ *ᵥ
        ((fiberGram Γ hR y)⁻¹ *ᵥ ((fiberMatrix Γ hR y)ᴴ *ᵥ algFiberRHSVec N g f Γ hR y Δ)) := by
  rfl

/-- Recovered coefficient `B_N(f, k, {y_m^{(s)}}, Δ)` for a frequency `k ∈ A_{α, γ, M}`. -/
def recoveredCoeff {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ) (M : ℝ)
    {R S : ℕ} (hR : maxFiberLength d α γ N g M ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (Δ : UnitAddTorus (Fin d))
    (f : KorobovSpace d α γ) (k : Fin d → ℤ) : ℂ :=
  let Γ := residueFiber d α γ N g M (QMC.intDot k g : ZMod N)
  let hΓ : Γ.card ≤ R := (card_residueFiber_le_maxFiberLength _).trans hR
  if hk : k ∈ hypCross d α γ M then
    let hkΓ : k ∈ Γ := mem_residueFiber.mpr ⟨hk, rfl⟩
    fiberCoeffRand N g f Γ hΓ y Δ ((fiberEnum Γ).symm ⟨k, hkΓ⟩)
  else 0

/-- Definitional unfolding of `recoveredCoeff`. -/
theorem recoveredCoeff_def {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ) (M : ℝ)
    {R S : ℕ} (hR : maxFiberLength d α γ N g M ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (Δ : UnitAddTorus (Fin d))
    (f : KorobovSpace d α γ) (k : Fin d → ℤ) :
    recoveredCoeff α γ N g M hR y Δ f k =
      let Γ := residueFiber d α γ N g M (QMC.intDot k g : ZMod N)
      let hΓ : Γ.card ≤ R := (card_residueFiber_le_maxFiberLength _).trans hR
      if hk : k ∈ hypCross d α γ M then
        let hkΓ : k ∈ Γ := mem_residueFiber.mpr ⟨hk, rfl⟩
        fiberCoeffRand N g f Γ hΓ y Δ ((fiberEnum Γ).symm ⟨k, hkΓ⟩)
      else 0 := by rfl

/-- Evaluation of `recoveredCoeff` at a frequency `k ∈ hypCross d α γ M`. -/
theorem recoveredCoeff_of_mem {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} {N : ℕ} {g : Fin d → ℤ} {M : ℝ}
    {R S : ℕ} (hR : maxFiberLength d α γ N g M ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (Δ : UnitAddTorus (Fin d))
    (f : KorobovSpace d α γ) {k : Fin d → ℤ} (hk : k ∈ hypCross d α γ M) :
    recoveredCoeff α γ N g M hR y Δ f k =
      let Γ := residueFiber d α γ N g M (QMC.intDot k g : ZMod N)
      let hΓ : Γ.card ≤ R := (card_residueFiber_le_maxFiberLength _).trans hR
      fiberCoeffRand N g f Γ hΓ y Δ ((fiberEnum Γ).symm ⟨k, mem_residueFiber.mpr ⟨hk, rfl⟩⟩) := by
  simp only [recoveredCoeff_def, hk, ↓reduceDIte]

/-- `recoveredCoeff` vanishes outside `hypCross d α γ M`. -/
@[simp] theorem recoveredCoeff_of_notMem {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} {N : ℕ} {g : Fin d → ℤ}
    {M : ℝ} {R S : ℕ} (hR : maxFiberLength d α γ N g M ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (Δ : UnitAddTorus (Fin d))
    (f : KorobovSpace d α γ) {k : Fin d → ℤ} (hk : k ∉ hypCross d α γ M) :
    recoveredCoeff α γ N g M hR y Δ f k = 0 := by
  simp only [recoveredCoeff_def, hk, ↓reduceDIte]

private theorem fiberCoeffRand_eq_of_eq {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} {N : ℕ} {g : Fin d → ℤ}
    {R S : ℕ} (y : Fin R → Fin S → UnitAddTorus (Fin d)) (Δ : UnitAddTorus (Fin d))
    (f : KorobovSpace d α γ) {Γ₁ Γ₂ : Finset (Fin d → ℤ)} (hΓ₁ : Γ₁.card ≤ R) (hΓ₂ : Γ₂.card ≤ R)
    (hEq : Γ₁ = Γ₂) {k : Fin d → ℤ} (hk₁ : k ∈ Γ₁) (hk₂ : k ∈ Γ₂) :
    fiberCoeffRand N g f Γ₁ hΓ₁ y Δ ((fiberEnum Γ₁).symm ⟨k, hk₁⟩) =
      fiberCoeffRand N g f Γ₂ hΓ₂ y Δ ((fiberEnum Γ₂).symm ⟨k, hk₂⟩) := by
  subst hEq; rfl

/-- Evaluation of `recoveredCoeff` on the `i`-th enumerated frequency of a residue fiber `Γ`. -/
theorem recoveredCoeff_fiberEnum {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} {N : ℕ} {g : Fin d → ℤ} {M : ℝ}
    {R S : ℕ} (hR : maxFiberLength d α γ N g M ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (Δ : UnitAddTorus (Fin d))
    (f : KorobovSpace d α γ) (r : ZMod N)
    (i : Fin (residueFiber d α γ N g M r).card) :
    let Γ := residueFiber d α γ N g M r
    let hΓ : Γ.card ≤ R := (card_residueFiber_le_maxFiberLength r).trans hR
    recoveredCoeff α γ N g M hR y Δ f (fiberEnum Γ i).1 =
      fiberCoeffRand N g f Γ hΓ y Δ i := by
  intro Γ hΓ
  have hmem : (fiberEnum Γ i).1 ∈ Γ := (fiberEnum Γ i).2
  obtain ⟨hk, hr⟩ := mem_residueFiber.mp hmem
  rw [recoveredCoeff_of_mem hR y Δ f hk]
  dsimp only
  rw [fiberCoeffRand_eq_of_eq y Δ f _ hΓ (congrArg (residueFiber d α γ N g M) hr) _ hmem]
  have hsub : (⟨(fiberEnum Γ i).1, hmem⟩ : Γ) = fiberEnum Γ i := Subtype.ext rfl
  rw [hsub, Equiv.symm_apply_apply]

/-- Randomized multiple-shift lattice approximation `A_Δ(f)` in `KorobovSpace d α γ`. -/
def approxAlgRand (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ) (M : ℝ)
    {R S : ℕ} (hR : maxFiberLength d α γ N g M ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (Δ : UnitAddTorus (Fin d))
    (f : KorobovSpace d α γ) : KorobovSpace d α γ where
  coeff := recoveredCoeff α γ N g M hR y Δ f
  summable_weighted_sq := by
    refine summable_of_ne_finset_zero (s := hypCross d α γ M) fun k hk ↦ ?_
    simp [recoveredCoeff, hk]

@[simp] theorem coeff_approxAlgRand (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ)
    (M : ℝ) {R S : ℕ} (hR : maxFiberLength d α γ N g M ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (Δ : UnitAddTorus (Fin d))
    (f : KorobovSpace d α γ) (k : Fin d → ℤ) :
    (approxAlgRand d α γ N g M hR y Δ f).coeff k = recoveredCoeff α γ N g M hR y Δ f k := by rfl

/-- Deterministic multiple-shift lattice approximation `A(f) = A_0(f)`. -/
def approxAlgDet (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ) (M : ℝ)
    {R S : ℕ} (hR : maxFiberLength d α γ N g M ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (f : KorobovSpace d α γ) :
    KorobovSpace d α γ :=
  approxAlgRand d α γ N g M hR y 0 f

/-- Definitional unfolding of `approxAlgDet`. -/
theorem approxAlgDet_def (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ) (M : ℝ)
    {R S : ℕ} (hR : maxFiberLength d α γ N g M ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (f : KorobovSpace d α γ) :
    approxAlgDet d α γ N g M hR y f = approxAlgRand d α γ N g M hR y 0 f := by rfl

@[simp] theorem coeff_approxAlgDet (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ)
    (M : ℝ) {R S : ℕ} (hR : maxFiberLength d α γ N g M ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) (f : KorobovSpace d α γ) (k : Fin d → ℤ) :
    (approxAlgDet d α γ N g M hR y f).coeff k = recoveredCoeff α γ N g M hR y 0 f k := by rfl

/-! ### 5. Figure of Merit, `P_{α, γ, N}`, CBC Generator, Shifts, and Errors -/

/-- Figure of merit `ρ(g) = inf { r_{α, γ}(k) | k ∈ L_N^⊥(g) \ {0} }` from Section 3.4. -/
def meritRho (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ) : ℝ :=
  sInf {t : ℝ | ∃ k ∈ dualLattice d N g, k ≠ 0 ∧ t = rWeight α γ k}

/-- Definitional unfolding of `meritRho`. -/
theorem meritRho_def (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ) :
    meritRho d α γ N g =
      sInf {t : ℝ | ∃ k ∈ dualLattice d N g, k ≠ 0 ∧ t = rWeight α γ k} := by rfl

/-- Worst-case squared lattice integration error
`P_{α, γ, N}(g) = ∑_{k ∈ L_N^⊥(g)\{0}} r(k)^{-2}`. -/
def korobovP (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ) : ℝ := by
  classical
  exact ∑' k : Fin d → ℤ,
    if k ∈ dualLattice d N g ∧ k ≠ 0 then (korobovSqWeight α γ k)⁻¹ else 0

/-- Definitional unfolding of `korobovP`. -/
theorem korobovP_def (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ) :
    korobovP d α γ N g = by
      classical
      exact ∑' k : Fin d → ℤ,
        if k ∈ dualLattice d N g ∧ k ≠ 0 then (korobovSqWeight α γ k)⁻¹ else 0 := by rfl

private def cbcNextCoord (N m : ℕ) (hN : 2 ≤ N) (α : ℝ) (γ : ℕ → ℝ)
    (gPrev : Fin m → ℤ) : ℤ := by
  classical
  have hne : (Finset.Ico (1 : ℤ) (N : ℤ)).Nonempty :=
    ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast (by omega : 1 < N)⟩⟩
  exact Classical.choose <| (Finset.Ico (1 : ℤ) (N : ℤ)).exists_min_image
    (fun z ↦ korobovP (m + 1) α (fun j ↦ γ j.1) N (Fin.snoc gPrev z)) hne

/-- Inductive prefix construction for Algorithm 2 (CBC minimization of `P_{α, γ, N}`). -/
def cbcPrefix (N : ℕ) (hN : 2 ≤ N) (α : ℝ) (γ : ℕ → ℝ) : (m : ℕ) → (Fin m → ℤ)
  | 0 => Fin.elim0
  | m + 1 =>
    if m = 0 then fun _ ↦ 1
    else Fin.snoc (cbcPrefix N hN α γ m) (cbcNextCoord N m hN α γ (cbcPrefix N hN α γ m))

/-- Algorithm 2 (CBC construction): `g₁ = 1` and `g_{s+1} = argmin P_{α, γ, N}(g₁,...,g_s, g)`. -/
def cbcGenVec (d N : ℕ) (hN : 2 ≤ N) (α : ℝ) (γ : Fin d → ℝ) : Fin d → ℤ :=
  cbcPrefix N hN α (fun i ↦ if h : i < d then γ ⟨i, h⟩ else 1) d

/-- Definitional unfolding of `cbcGenVec`. -/
theorem cbcGenVec_def (d N : ℕ) (hN : 2 ≤ N) (α : ℝ) (γ : Fin d → ℝ) :
    cbcGenVec d N hN α γ =
      cbcPrefix N hN α (fun i ↦ if h : i < d then γ ⟨i, h⟩ else 1) d := by rfl

/-- Coordinate `0` of `cbcPrefix` at dimension `m + 1` equals `1`. -/
theorem cbcPrefix_zero (N : ℕ) (hN : 2 ≤ N) (α : ℝ) (γ : ℕ → ℝ) (m : ℕ) :
    cbcPrefix N hN α γ (m + 1) 0 = 1 := by
  induction m with
  | zero => simp [cbcPrefix]
  | succ k ih =>
    rw [cbcPrefix, ite_eq_right_iff.mpr (fun hk ↦ absurd hk (by omega))]
    have h0 : (0 : Fin (k + 2)) = Fin.castSucc (0 : Fin (k + 1)) := rfl
    rw [h0, Fin.snoc_castSucc, ih]

/-- Every entry of `cbcPrefix N hN α γ m` belongs to `{1, ..., N - 1}`. -/
theorem cbcPrefix_mem_Ico (N : ℕ) (hN : 2 ≤ N) (α : ℝ) (γ : ℕ → ℝ) (m : ℕ) (j : Fin m) :
    cbcPrefix N hN α γ m j ∈ Finset.Ico (1 : ℤ) (N : ℤ) := by
  induction m with
  | zero => exact j.elim0
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      fin_cases j
      change cbcPrefix N hN α γ 1 0 ∈ Finset.Ico (1 : ℤ) (N : ℤ)
      rw [cbcPrefix_zero]
      exact Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast (by omega : 1 < N)⟩
    · rw [cbcPrefix, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · rw [Fin.snoc_last]
        have hne : (Finset.Ico (1 : ℤ) (N : ℤ)).Nonempty :=
          ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast (by omega : 1 < N)⟩⟩
        exact (Classical.choose_spec ((Finset.Ico (1 : ℤ) (N : ℤ)).exists_min_image _ hne)).1
      · rw [Fin.snoc_castSucc]
        exact ih j'

/-- Coordinate-by-coordinate optimality of `cbcPrefix` at step `m + 1` for `1 ≤ m`. -/
theorem cbcPrefix_succ_le (N : ℕ) (hN : 2 ≤ N) (α : ℝ) (γ : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m)
    {z : ℤ} (hz : z ∈ Finset.Ico (1 : ℤ) (N : ℤ)) :
    korobovP (m + 1) α (fun j ↦ γ j.1) N (cbcPrefix N hN α γ (m + 1)) ≤
      korobovP (m + 1) α (fun j ↦ γ j.1) N (Fin.snoc (cbcPrefix N hN α γ m) z) := by
  have hm0 : m ≠ 0 := by omega
  rw [cbcPrefix, ite_eq_right_iff.mpr fun h ↦ absurd h hm0]
  have hne : (Finset.Ico (1 : ℤ) (N : ℤ)).Nonempty :=
    ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast (by omega : 1 < N)⟩⟩
  exact (Classical.choose_spec
    ((Finset.Ico (1 : ℤ) (N : ℤ)).exists_min_image
      (fun w ↦ korobovP (m + 1) α (fun j ↦ γ j.1) N (Fin.snoc (cbcPrefix N hN α γ m) w))
      hne)).2 z hz

/-- Every entry of `cbcGenVec d N hN α γ` belongs to `{1, ..., N - 1}`. -/
theorem cbcGenVec_mem_genVecFinset (d N : ℕ) (hN : 2 ≤ N) (α : ℝ) (γ : Fin d → ℝ) :
    cbcGenVec d N hN α γ ∈ genVecFinset d N := by
  rw [mem_genVecFinset]
  intro j
  exact Finset.mem_Ico.mp (cbcPrefix_mem_Ico N hN α _ d j)

/-- Product Haar probability measure for independent uniform shifts `(y_m^{(s)})_{m<R, s<S}`. -/
def unifShiftsMeasure (d R S : ℕ) : Measure (Fin R × Fin S → UnitAddTorus (Fin d)) :=
  Measure.pi fun _ ↦ (volume : Measure (UnitAddTorus (Fin d)))

/-- Definitional unfolding of `unifShiftsMeasure`. -/
theorem unifShiftsMeasure_def (d R S : ℕ) :
    unifShiftsMeasure d R S =
      Measure.pi fun _ ↦ (volume : Measure (UnitAddTorus (Fin d))) := by rfl

/-- `unifShiftsMeasure d R S` is a probability measure. -/
scoped instance instIsProbabilityMeasureUnifShifts (d R S : ℕ) :
    IsProbabilityMeasure (unifShiftsMeasure d R S) := by
  rw [unifShiftsMeasure_def]
  infer_instance

/-- Good-shift conditioning event: `B_j^H B_j` is invertible and `‖(B_j^H B_j)⁻¹‖₂ ≤ 1 / S`. -/
def GoodShifts (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ) (M : ℝ)
    {R S : ℕ} (hR : maxFiberLength d α γ N g M ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) : Prop :=
  ∀ r ∈ fiberResidues d α γ N g M,
    let Γ := residueFiber d α γ N g M r
    let hΓ : Γ.card ≤ R := (card_residueFiber_le_maxFiberLength r).trans hR
    IsUnit (fiberGram Γ hΓ y) ∧ ‖(fiberGram Γ hΓ y)⁻¹‖ ≤ (S : ℝ)⁻¹

/-- Definitional unfolding of `GoodShifts`. -/
theorem goodShifts_def (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) (N : ℕ) (g : Fin d → ℤ) (M : ℝ)
    {R S : ℕ} (hR : maxFiberLength d α γ N g M ≤ R)
    (y : Fin R → Fin S → UnitAddTorus (Fin d)) :
    GoodShifts d α γ N g M hR y ↔
      ∀ r ∈ fiberResidues d α γ N g M,
        let Γ := residueFiber d α γ N g M r
        let hΓ : Γ.card ≤ R := (card_residueFiber_le_maxFiberLength r).trans hR
        IsUnit (fiberGram Γ hΓ y) ∧ ‖(fiberGram Γ hΓ y)⁻¹‖ ≤ (S : ℝ)⁻¹ := by rfl

section ErrorMeasures

variable {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}
  [Fact (∀ k, 0 < korobovSqWeight α γ k)]
  [Fact (Summable fun k ↦ (korobovSqWeight α γ k)⁻¹)]

/-- Worst-case `L_∞` approximation error `e_∞^{wor}(A, K_{d, α, γ})` on the RKHS unit ball. -/
def worstCaseLInfError (N : ℕ) (g : Fin d → ℤ) (M : ℝ) {R S : ℕ}
    (hR : maxFiberLength d α γ N g M ≤ R) (y : Fin R → Fin S → UnitAddTorus (Fin d)) : ℝ :=
  RKHS.worstCaseError (evalContCLM (d := d) (α := α) (γ := γ))
    (fun f ↦ evalContCLM (approxAlgDet d α γ N g M hR y f))

/-- Definitional unfolding of `worstCaseLInfError`. -/
theorem worstCaseLInfError_def (N : ℕ) (g : Fin d → ℤ) (M : ℝ) {R S : ℕ}
    (hR : maxFiberLength d α γ N g M ≤ R) (y : Fin R → Fin S → UnitAddTorus (Fin d)) :
    worstCaseLInfError (d := d) (α := α) (γ := γ) N g M hR y =
      RKHS.worstCaseError (evalContCLM (d := d) (α := α) (γ := γ))
        (fun f ↦ evalContCLM (approxAlgDet d α γ N g M hR y f)) := by rfl

/-- Characterization of `worstCaseLInfError` as `sup_{‖f‖ ≤ 1} sup_x |f(x) - A(f)(x)|`. -/
theorem worstCaseLInfError_eq_sSup (N : ℕ) (g : Fin d → ℤ) (M : ℝ) {R S : ℕ}
    (hR : maxFiberLength d α γ N g M ≤ R) (y : Fin R → Fin S → UnitAddTorus (Fin d)) :
    worstCaseLInfError (d := d) (α := α) (γ := γ) N g M hR y =
      sSup {t : ℝ | ∃ f : KorobovSpace d α γ, ‖f‖ ≤ 1 ∧
        t = ⨆ x : UnitAddTorus (Fin d),
          ‖WeightedFourierSpace.evalFun f x -
            WeightedFourierSpace.evalFun (approxAlgDet d α γ N g M hR y f) x‖} := by
  rw [worstCaseLInfError_def, RKHS.worstCaseError_def]
  congr 1; ext t; constructor <;> rintro ⟨f, hf, rfl⟩ <;> refine ⟨f, hf, ?_⟩
  · simpa [ContinuousMap.coe_sub, Pi.sub_apply, evalContCLM_apply] using
      ContinuousMap.norm_eq_iSup_norm
        (evalContCLM f - evalContCLM (approxAlgDet d α γ N g M hR y f))
  · simpa [ContinuousMap.coe_sub, Pi.sub_apply, evalContCLM_apply] using
      (ContinuousMap.norm_eq_iSup_norm
        (evalContCLM f - evalContCLM (approxAlgDet d α γ N g M hR y f))).symm

/-- Randomized `L_2` error `e_2^{ran}((A_Δ)_Δ, K_{d, α, γ})` over uniform torus shift `Δ`. -/
def randCaseL2Error (N : ℕ) (g : Fin d → ℤ) (M : ℝ) {R S : ℕ}
    (hR : maxFiberLength d α γ N g M ≤ R) (y : Fin R → Fin S → UnitAddTorus (Fin d)) : ℝ :=
  sSup {t : ℝ | ∃ f : KorobovSpace d α γ, ‖f‖ ≤ 1 ∧
    t = Real.sqrt (∫ Δ : UnitAddTorus (Fin d),
      ‖WeightedFourierSpace.toL2 f -
        WeightedFourierSpace.toL2 (approxAlgRand d α γ N g M hR y Δ f)‖ ^ 2)}

/-- Definitional unfolding of `randCaseL2Error`. -/
theorem randCaseL2Error_def (N : ℕ) (g : Fin d → ℤ) (M : ℝ) {R S : ℕ}
    (hR : maxFiberLength d α γ N g M ≤ R) (y : Fin R → Fin S → UnitAddTorus (Fin d)) :
    randCaseL2Error (d := d) (α := α) (γ := γ) N g M hR y =
      sSup {t : ℝ | ∃ f : KorobovSpace d α γ, ‖f‖ ≤ 1 ∧
        t = Real.sqrt (∫ Δ : UnitAddTorus (Fin d),
          ‖WeightedFourierSpace.toL2 f -
            WeightedFourierSpace.toL2 (approxAlgRand d α γ N g M hR y Δ f)‖ ^ 2)} := by rfl

end ErrorMeasures

end Papers.arxiv_2511_09071
