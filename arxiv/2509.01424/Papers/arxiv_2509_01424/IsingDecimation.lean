module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir R. Asadi, "Hierarchical Maximum
   Entropy via the Renormalization Group", arXiv:2509.01424 (v1),
   https://arxiv.org/abs/2509.01424. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2509_01424.RenormalizationGroup

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Hierarchical Renormalization Flow for the 1D Cyclic Ising Model

This module formalizes Section 5.3 ("Nearest-Neighbors Loss Function") of Amir R. Asadi,
"Hierarchical Maximum Entropy via the Renormalization Group" (`arXiv:2509.01424v1`) under
standard Lean axioms:

1. **Cyclic 1D Ising interaction and Gibbs measure**: nearest-neighbor cyclic spin interaction
   `isingCyclicSum`, partition function `isingCyclicZ`, and Gibbs probability measure
   `isingCyclicGibbs` on `Fin M → Bool`, together with positivity (`isingCyclicZ_pos`), singleton
   probabilities (`isingCyclicGibbs_real_singleton`), and exact closure under escort
   renormalization (`renormalizeZ_isingCyclicGibbs`, `renormalizeMeasure_isingCyclicGibbs`).
2. **Even-spin decimation and Maris–Kadanoff exact decimation**: spin splitting and interleaving
   (`evenSpins`, `oddSpins`, `interleaveSpins`, `splitSpinsEquiv`), bipartite decomposition of the
   cyclic Hamiltonian (`isingCyclicSum_interleave`), the Maris–Kadanoff two-spin decimation
   identity (`maris_kadanoff_identity`), exact odd-spin summation
   (`sum_oddSpins_exp_isingCyclicSum`), partition function scaling (`isingCyclicZ_two_mul`), and
   pushforward closure under even-spin decimation (`map_evenSpins_isingCyclicGibbs`).
3. **1D Ising hierarchy and parameter flow (Theorem 14)**: the `d`-level dyadic decimation
   hierarchy `isingHierarchy`, coupling parameter recursion `isingCouplingSeq`, positivity of
   couplings (`isingCouplingSeq_pos`), schedule validity (`validRenormSchedule_isingHierarchy`),
   and exact levelwise Gibbs parameter flow (`ising_decimation_parameter_flow`).
4. **Conditional Bernoulli product factorization and exact rejection-free sampling**: single-spin
   Boltzmann–Bernoulli law (`spinBoltzmannMeasure`, `map_spinBoltzmannMeasure_eq_bernoulli`), the
   conditional product Markov kernel on odd spins given even spins (`isingOddCondKernel`), exact
   joint disintegration (`isingCyclicGibbs_eq_compProd_oddCondKernel`,
   `condDistrib_oddSpins_isingCyclicGibbs`), level-`i` odd-spin extraction and interleaving
   (`isingLevelOddSpins`, `isingLevelInterleave`, `isingLevelSplitEquiv`), the exact backward
   disintegration step and recursion via independent Bernoulli kernels
   (`backwardStep_isingHierarchy_eq`, `backwardFrom_isingHierarchy_of_lt`), and concrete
   non-vacuity verification on `d = 2` (`isingHierarchy_two_nonvacuous`).

## Main declarations

- **Cyclic 1D Ising model**: `isingCyclicSum`, `isingCyclicSum_def`, `isingCyclicSum_apply`,
  `isingCyclicZ`, `isingCyclicZ_def`, `isingCyclicGibbs`, `isingCyclicGibbs_def`,
  `isingCyclicZ_pos`, `isProbabilityMeasure_isingCyclicGibbs`, `isingCyclicGibbs_real_singleton`,
  `renormalizeZ_isingCyclicGibbs`, `renormalizeMeasure_isingCyclicGibbs`.
- **Even-spin decimation & Maris–Kadanoff identity**: `evenSpins`, `oddSpins`, `interleaveSpins`,
  `splitSpinsEquiv`, `isingCyclicSum_interleave`, `maris_kadanoff_identity`,
  `sum_oddSpins_exp_isingCyclicSum`, `isingCyclicZ_two_mul`, `map_evenSpins_isingCyclicGibbs`.
- **Ising hierarchy & Theorem 14 parameter flow**: `isingHierarchy`, `isingCouplingSeq`,
  `isingCouplingSeq_zero`, `isingCouplingSeq_succ_of_lt`, `isingCouplingSeq_pos`,
  `validRenormSchedule_isingHierarchy`, `isProbabilityMeasure_forwardDist_isingHierarchy`,
  `ising_decimation_parameter_flow`.
- **Conditional Bernoulli factorization, backward step & non-vacuity**: `spinBoltzmannMeasure`,
  `spinBoltzmannMeasure_def`, `spinBoltzmannMeasure_real_singleton`,
  `map_spinBoltzmannMeasure_eq_bernoulli`, `isingOddCondKernel`, `isingOddCondKernel_apply`,
  `isingCyclicGibbs_eq_compProd_oddCondKernel`, `condDistrib_oddSpins_isingCyclicGibbs`,
  `isingLevelOddSpins`, `isingLevelInterleave`, `isingLevelSplitEquiv`,
  `backwardStep_isingHierarchy_eq`, `backwardFrom_isingHierarchy_of_lt`,
  `max_hierarchical_shannon_entropy_isingHierarchy`, `isingHierarchy_two_nonvacuous`.

## Source correspondence

- `\label{subsec: one-dimensional Ising}`
  (`Hierarchical_Maximum_Entropy.tex`, lines 615–626, cyclic 1D
  Ising chain and even-spin decimation $T_i$): `isingCyclicSum`, `evenSpins`, `oddSpins`,
  `interleaveSpins`, `splitSpinsEquiv`, `isingHierarchy`.
- `\label{thm: parameter flow ising}` and `\label{renormalization flow 3}` (lines 627–674,
  Theorem 14 "Parameter flow" and Maris–Kadanoff decimation identity):
  `maris_kadanoff_identity`, `isingCyclicSum_interleave`, `sum_oddSpins_exp_isingCyclicSum`,
  `isingCyclicZ_two_mul`, `map_evenSpins_isingCyclicGibbs`, `renormalizeMeasure_isingCyclicGibbs`,
  `isingCouplingSeq`, `isingCouplingSeq_pos`, `ising_decimation_parameter_flow`.
- Lines 675–684 (conditional product factorization of $P^{(i)}_{X^{(i)} \mid X^{(i+1)}}$ into
  independent Bernoulli spins in the backward disintegration for rejection-free sampling from
  $\tilde{P}^{[\lambda]}_X$): `spinBoltzmannMeasure`, `map_spinBoltzmannMeasure_eq_bernoulli`,
  `isingOddCondKernel`, `isingCyclicGibbs_eq_compProd_oddCondKernel`,
  `condDistrib_oddSpins_isingCyclicGibbs`, `isingLevelOddSpins`, `isingLevelInterleave`,
  `isingLevelSplitEquiv`, `backwardStep_isingHierarchy_eq`, `backwardFrom_isingHierarchy_of_lt`,
  `max_hierarchical_shannon_entropy_isingHierarchy`, `isingHierarchy_two_nonvacuous`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2509_01424

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β}
    (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma measure_eq_of_real_singleton {β : Type*} [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {μ ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x : β, μ.real {x} = ν.real {x}) : μ = ν := by
  ext s _
  let sf := (Set.toFinite s).toFinset
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton (s := sf),
    ← sum_measure_singleton (s := sf)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx := h x
  rwa [Measure.real, Measure.real,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hx

/-! ### 1. Cyclic 1D Ising interaction, partition function, and Gibbs measure -/

section CyclicIsing

/-- Nearest-neighbor cyclic Ising interaction sum `∑_{j=0}^{M-1} s(x_j) s(x_{(j+1) mod M})` on
`Fin M → Bool`. -/
def isingCyclicSum (M : ℕ) [NeZero M] (x : Fin M → Bool) : ℝ :=
  ∑ j : Fin M,
    ProbabilityTheory.isingSpin (x j) *
      ProbabilityTheory.isingSpin (x ⟨(j.1 + 1) % M, Nat.mod_lt _ (NeZero.pos M)⟩)

/-- Definitional unfolding of `isingCyclicSum`. -/
theorem isingCyclicSum_def (M : ℕ) [NeZero M] (x : Fin M → Bool) :
    isingCyclicSum M x =
      ∑ j : Fin M,
        ProbabilityTheory.isingSpin (x j) *
          ProbabilityTheory.isingSpin (x ⟨(j.1 + 1) % M, Nat.mod_lt _ (NeZero.pos M)⟩) := rfl

/-- Evaluation unfolding of `isingCyclicSum`. -/
@[simp, grind =]
theorem isingCyclicSum_apply (M : ℕ) [NeZero M] (x : Fin M → Bool) :
    isingCyclicSum M x =
      ∑ j : Fin M,
        ProbabilityTheory.isingSpin (x j) *
          ProbabilityTheory.isingSpin (x ⟨(j.1 + 1) % M, Nat.mod_lt _ (NeZero.pos M)⟩) := rfl

/-- Partition function `Z_M(θ) = ∑_x exp(θ ∑_{cyc} s(x_j) s(x_{j+1}))` of the 1D cyclic Ising
model. -/
def isingCyclicZ (M : ℕ) [NeZero M] (θ : ℝ) : ℝ :=
  ∑ x : Fin M → Bool, Real.exp (θ * isingCyclicSum M x)

/-- Definitional unfolding of `isingCyclicZ`. -/
theorem isingCyclicZ_def (M : ℕ) [NeZero M] (θ : ℝ) :
    isingCyclicZ M θ = ∑ x : Fin M → Bool, Real.exp (θ * isingCyclicSum M x) := rfl

/-- Cyclic 1D Ising Gibbs probability measure on `Fin M → Bool` with coupling `θ`. -/
def isingCyclicGibbs (M : ℕ) [NeZero M] (θ : ℝ) : Measure (Fin M → Bool) :=
  (Measure.count : Measure (Fin M → Bool)).tilted (fun x ↦ θ * isingCyclicSum M x)

/-- Definitional unfolding of `isingCyclicGibbs`. -/
theorem isingCyclicGibbs_def (M : ℕ) [NeZero M] (θ : ℝ) :
    isingCyclicGibbs M θ =
      (Measure.count : Measure (Fin M → Bool)).tilted (fun x ↦ θ * isingCyclicSum M x) := rfl

/-- Strict positivity of the cyclic 1D Ising partition function `isingCyclicZ M θ`. -/
theorem isingCyclicZ_pos (M : ℕ) [NeZero M] (θ : ℝ) : 0 < isingCyclicZ M θ :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- The cyclic 1D Ising Gibbs measure `isingCyclicGibbs M θ` is a probability measure. -/
instance isProbabilityMeasure_isingCyclicGibbs (M : ℕ) [NeZero M] (θ : ℝ) :
    IsProbabilityMeasure (isingCyclicGibbs M θ) :=
  isProbabilityMeasure_tilted Integrable.of_finite

/-- Real-valued singleton probability of configuration `x` under `isingCyclicGibbs M θ`. -/
@[simp, grind =]
theorem isingCyclicGibbs_real_singleton (M : ℕ) [NeZero M] (θ : ℝ) (x : Fin M → Bool) :
    (isingCyclicGibbs M θ).real {x} = Real.exp (θ * isingCyclicSum M x) / isingCyclicZ M θ :=
  tilted_count_real_singleton (fun y ↦ θ * isingCyclicSum M y) x

/-- Extended-real singleton mass of configuration `x` under `isingCyclicGibbs M θ`. -/
theorem isingCyclicGibbs_singleton (M : ℕ) [NeZero M] (θ : ℝ) (x : Fin M → Bool) :
    isingCyclicGibbs M θ {x} =
      ENNReal.ofReal (Real.exp (θ * isingCyclicSum M x) / isingCyclicZ M θ) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top (isingCyclicGibbs M θ) {x}),
    ← measureReal_def, isingCyclicGibbs_real_singleton]

/-- Escort normalization constant `renormalizeZ` of `isingCyclicGibbs M θ` at exponent `r`. -/
theorem renormalizeZ_isingCyclicGibbs (M : ℕ) [NeZero M] (θ r : ℝ) :
    renormalizeZ Measure.count (isingCyclicGibbs M θ) r =
      isingCyclicZ M (r * θ) / (isingCyclicZ M θ) ^ r := by
  rw [renormalizeZ_count, isingCyclicZ_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [isingCyclicGibbs_real_singleton,
    Real.div_rpow (Real.exp_nonneg _) (isingCyclicZ_pos M θ).le,
    ← Real.exp_mul, show θ * isingCyclicSum M x * r = r * θ * isingCyclicSum M x by ring]

/-- Closure of `isingCyclicGibbs M θ` under escort renormalization: raising the Gibbs density to
power `r` multiplies the coupling `θ` by `r`. -/
theorem renormalizeMeasure_isingCyclicGibbs (M : ℕ) [NeZero M] (θ r : ℝ) :
    renormalizeMeasure Measure.count (isingCyclicGibbs M θ) r = isingCyclicGibbs M (r * θ) := by
  refine measure_eq_of_real_singleton fun x ↦ ?_
  have hZ_pow_pos : 0 < (isingCyclicZ M θ) ^ r := Real.rpow_pos_of_pos (isingCyclicZ_pos M θ) r
  have hZ_eq : (∑ y : Fin M → Bool, ((isingCyclicGibbs M θ).real {y}) ^ r) =
      isingCyclicZ M (r * θ) / (isingCyclicZ M θ) ^ r := by
    rw [← renormalizeZ_count, renormalizeZ_isingCyclicGibbs]
  rw [renormalizeMeasure_count_singleton, hZ_eq, isingCyclicGibbs_real_singleton,
    isingCyclicGibbs_real_singleton, Real.div_rpow (Real.exp_nonneg _) (isingCyclicZ_pos M θ).le,
    ← Real.exp_mul, show θ * isingCyclicSum M x * r = r * θ * isingCyclicSum M x by ring,
    div_div_div_cancel_right₀ hZ_pow_pos.ne']

end CyclicIsing

/-! ### 2. Even-spin decimation and Maris–Kadanoff exact decimation -/

section MarisKadanoffDecimation

/-- Even-indexed spins `(x_0, x_2, ..., x_{2M-2})` of a configuration of length `2 * M`. -/
def evenSpins (M : ℕ) (x : Fin (2 * M) → Bool) : Fin M → Bool :=
  fun j ↦ x ⟨2 * j.1, by omega⟩

/-- Definitional unfolding of `evenSpins`. -/
theorem evenSpins_def (M : ℕ) (x : Fin (2 * M) → Bool) :
    evenSpins M x = fun j ↦ x ⟨2 * j.1, by omega⟩ := rfl

/-- Coordinate evaluation of `evenSpins`. -/
@[simp, grind =]
theorem evenSpins_apply (M : ℕ) (x : Fin (2 * M) → Bool) (j : Fin M) :
    evenSpins M x j = x ⟨2 * j.1, by omega⟩ := rfl

/-- Measurability of `evenSpins M`. -/
theorem measurable_evenSpins (M : ℕ) : Measurable (evenSpins M) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- Odd-indexed spins `(x_1, x_3, ..., x_{2M-1})` of a configuration of length `2 * M`. -/
def oddSpins (M : ℕ) (x : Fin (2 * M) → Bool) : Fin M → Bool :=
  fun j ↦ x ⟨2 * j.1 + 1, by omega⟩

/-- Definitional unfolding of `oddSpins`. -/
theorem oddSpins_def (M : ℕ) (x : Fin (2 * M) → Bool) :
    oddSpins M x = fun j ↦ x ⟨2 * j.1 + 1, by omega⟩ := rfl

/-- Coordinate evaluation of `oddSpins`. -/
@[simp, grind =]
theorem oddSpins_apply (M : ℕ) (x : Fin (2 * M) → Bool) (j : Fin M) :
    oddSpins M x j = x ⟨2 * j.1 + 1, by omega⟩ := rfl

/-- Measurability of `oddSpins M`. -/
theorem measurable_oddSpins (M : ℕ) : Measurable (oddSpins M) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- Interleaving even spins `y` and odd spins `z` into a configuration of length `2 * M`. -/
def interleaveSpins (M : ℕ) (y z : Fin M → Bool) : Fin (2 * M) → Bool :=
  fun k ↦ if k.1 % 2 = 0 then y ⟨k.1 / 2, by omega⟩ else z ⟨k.1 / 2, by omega⟩

/-- Definitional unfolding of `interleaveSpins`. -/
theorem interleaveSpins_def (M : ℕ) (y z : Fin M → Bool) :
    interleaveSpins M y z =
      fun k ↦ if k.1 % 2 = 0 then y ⟨k.1 / 2, by omega⟩ else z ⟨k.1 / 2, by omega⟩ := rfl

/-- Coordinate evaluation of `interleaveSpins`. -/
@[simp, grind =]
theorem interleaveSpins_apply (M : ℕ) (y z : Fin M → Bool) (k : Fin (2 * M)) :
    interleaveSpins M y z k =
      if k.1 % 2 = 0 then y ⟨k.1 / 2, by omega⟩ else z ⟨k.1 / 2, by omega⟩ := rfl

/-- Measurability of `Function.uncurry (interleaveSpins M)`. -/
theorem measurable_uncurry_interleaveSpins (M : ℕ) :
    Measurable (Function.uncurry (interleaveSpins M)) := by
  refine Measurable.of_eval fun k ↦ ?_
  dsimp only [Function.uncurry_def, interleaveSpins]
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

/-- Extracting the even spins of `interleaveSpins M y z` recovers `y`. -/
@[simp, grind =]
theorem evenSpins_interleaveSpins (M : ℕ) (y z : Fin M → Bool) :
    evenSpins M (interleaveSpins M y z) = y := by
  ext j
  dsimp only [evenSpins, interleaveSpins]
  rw [ite_eq_left (by omega)]
  congr 1; ext; dsimp only; omega

/-- Extracting the odd spins of `interleaveSpins M y z` recovers `z`. -/
@[simp, grind =]
theorem oddSpins_interleaveSpins (M : ℕ) (y z : Fin M → Bool) :
    oddSpins M (interleaveSpins M y z) = z := by
  ext j
  dsimp only [oddSpins, interleaveSpins]
  rw [ite_eq_right (by omega)]
  congr 1; ext; dsimp only; omega

/-- Interleaving the even and odd spins of `x` reconstructs `x`. -/
@[simp, grind =]
theorem interleaveSpins_evenSpins_oddSpins (M : ℕ) (x : Fin (2 * M) → Bool) :
    interleaveSpins M (evenSpins M x) (oddSpins M x) = x := by
  ext k
  dsimp only [interleaveSpins, evenSpins, oddSpins]
  split_ifs with h <;> congr 1 <;> ext <;> dsimp only <;> omega

/-- Explicit bijection `(Fin (2 * M) → Bool) ≃ (Fin M → Bool) × (Fin M → Bool)` separating even
and odd spins. -/
def splitSpinsEquiv (M : ℕ) : (Fin (2 * M) → Bool) ≃ (Fin M → Bool) × (Fin M → Bool) where
  toFun x := (evenSpins M x, oddSpins M x)
  invFun := Function.uncurry (interleaveSpins M)
  left_inv x := interleaveSpins_evenSpins_oddSpins M x
  right_inv p := Prod.ext (evenSpins_interleaveSpins M p.1 p.2) (oddSpins_interleaveSpins M p.1 p.2)

/-- Forward application of `splitSpinsEquiv`. -/
@[simp, grind =]
theorem splitSpinsEquiv_apply (M : ℕ) (x : Fin (2 * M) → Bool) :
    splitSpinsEquiv M x = (evenSpins M x, oddSpins M x) := rfl

/-- Inverse application of `splitSpinsEquiv`. -/
@[simp, grind =]
theorem splitSpinsEquiv_symm_apply (M : ℕ) (p : (Fin M → Bool) × (Fin M → Bool)) :
    (splitSpinsEquiv M).symm p = interleaveSpins M p.1 p.2 := rfl

private def sumFinEquivTwoMul (M : ℕ) : Fin M ⊕ Fin M ≃ Fin (2 * M) where
  toFun
    | Sum.inl j => ⟨2 * j.1, by omega⟩
    | Sum.inr j => ⟨2 * j.1 + 1, by omega⟩
  invFun k :=
    if k.1 % 2 = 0 then Sum.inl ⟨k.1 / 2, by omega⟩ else Sum.inr ⟨k.1 / 2, by omega⟩
  left_inv u := by
    rcases u with j | j
    · dsimp only
      rw [ite_eq_left (by omega)]
      congr 1; ext; dsimp only; omega
    · dsimp only
      rw [ite_eq_right (by omega)]
      congr 1; ext; dsimp only; omega
  right_inv k := by
    dsimp only
    split_ifs with h <;> ext <;> dsimp only <;> omega

private lemma interleaveSpins_two_mul (M : ℕ) (y z : Fin M → Bool) (k : ℕ) (hk : k < M)
    (h : 2 * k < 2 * M) :
    interleaveSpins M y z ⟨2 * k, h⟩ = y ⟨k, hk⟩ := by
  dsimp only [interleaveSpins]
  rw [ite_eq_left (by omega)]
  congr 1; ext; dsimp only; omega

private lemma interleaveSpins_two_mul_add_one (M : ℕ) (y z : Fin M → Bool) (j : Fin M)
    (h : 2 * j.1 + 1 < 2 * M := by omega) :
    interleaveSpins M y z ⟨2 * j.1 + 1, h⟩ = z j := by
  dsimp only [interleaveSpins]
  rw [ite_eq_right (by omega)]
  congr 1; ext; dsimp only; omega

/-- Bipartite decomposition of the cyclic Ising interaction on `2 * M` spins into `M` local
interactions around each odd spin `z_j` with its two even neighbors `y_j` and `y_{(j+1) mod M}`.
-/
theorem isingCyclicSum_interleave (M : ℕ) [NeZero M] (y z : Fin M → Bool) :
    isingCyclicSum (2 * M) (interleaveSpins M y z) =
      ∑ j : Fin M,
        ProbabilityTheory.isingSpin (z j) *
          (ProbabilityTheory.isingSpin (y j) +
            ProbabilityTheory.isingSpin (y ⟨(j.1 + 1) % M, Nat.mod_lt _ (NeZero.pos M)⟩)) := by
  rw [isingCyclicSum_def, ← Equiv.sum_comp (sumFinEquivTwoMul M), Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [sumFinEquivTwoMul, Equiv.coe_fn_mk]
  have hidx_even :
      (⟨(2 * j.1 + 1) % (2 * M), Nat.mod_lt _ (NeZero.pos (2 * M))⟩ : Fin (2 * M)) =
        ⟨2 * j.1 + 1, by omega⟩ := by
    ext; dsimp only; exact Nat.mod_eq_of_lt (by omega)
  have hmod_lt : (j.1 + 1) % M < M := Nat.mod_lt _ (NeZero.pos M)
  have hidx_odd :
      (⟨(2 * j.1 + 1 + 1) % (2 * M), Nat.mod_lt _ (NeZero.pos (2 * M))⟩ : Fin (2 * M)) =
        ⟨2 * ((j.1 + 1) % M), by omega⟩ := by
    ext; dsimp only
    by_cases hlt : j.1 + 1 < M
    · rw [show 2 * j.1 + 1 + 1 = 2 * (j.1 + 1) by omega,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt]
    · have heq : j.1 + 1 = M := by omega
      rw [show 2 * j.1 + 1 + 1 = 2 * M by omega, heq, Nat.mod_self, Nat.mod_self]
  rw [hidx_even, hidx_odd, interleaveSpins_two_mul M y z j.1 j.2 (by omega),
    interleaveSpins_two_mul_add_one,
    interleaveSpins_two_mul M y z ((j.1 + 1) % M) hmod_lt (by omega)]
  ring

/-- **Maris–Kadanoff two-spin decimation identity**: tracing out an intermediate Ising spin
between `b₁` and `b₂` yields `2 √cosh(2θ) exp((1/2 log cosh(2θ)) s(b₁) s(b₂))`. -/
theorem maris_kadanoff_identity (θ : ℝ) (b₁ b₂ : Bool) :
    Real.exp (θ * (ProbabilityTheory.isingSpin b₁ + ProbabilityTheory.isingSpin b₂)) +
        Real.exp (-θ * (ProbabilityTheory.isingSpin b₁ + ProbabilityTheory.isingSpin b₂)) =
      2 * Real.sqrt (Real.cosh (2 * θ)) *
        Real.exp ((1 / 2 * Real.log (Real.cosh (2 * θ))) *
          (ProbabilityTheory.isingSpin b₁ * ProbabilityTheory.isingSpin b₂)) := by
  have hcosh_pos : 0 < Real.cosh (2 * θ) := Real.cosh_pos (2 * θ)
  have hsqrt_pos : 0 < Real.sqrt (Real.cosh (2 * θ)) := Real.sqrt_pos.mpr hcosh_pos
  have hsqrt : Real.exp (1 / 2 * Real.log (Real.cosh (2 * θ))) =
      Real.sqrt (Real.cosh (2 * θ)) := by
    rw [mul_comm, ← Real.rpow_def_of_pos hcosh_pos, Real.sqrt_eq_rpow]
  cases b₁ <;> cases b₂
  · simp only [ProbabilityTheory.isingSpin_false]
    have h1 : θ * (-1 + -1) = -(2 * θ) := by ring
    have h2 : -θ * (-1 + -1) = 2 * θ := by ring
    have h3 : (1 / 2 * Real.log (Real.cosh (2 * θ))) * (-1 * -1) =
        1 / 2 * Real.log (Real.cosh (2 * θ)) := by ring
    rw [h1, h2, h3, hsqrt, mul_assoc, Real.mul_self_sqrt hcosh_pos.le, Real.cosh_eq]
    ring
  · simp only [ProbabilityTheory.isingSpin_false, ProbabilityTheory.isingSpin_true]
    have h1 : θ * (-1 + 1) = 0 := by ring
    have h2 : -θ * (-1 + 1) = 0 := by ring
    have h3 : (1 / 2 * Real.log (Real.cosh (2 * θ))) * (-1 * 1) =
        -(1 / 2 * Real.log (Real.cosh (2 * θ))) := by ring
    rw [h1, h2, h3, Real.exp_zero, Real.exp_neg, hsqrt, mul_assoc,
      mul_inv_cancel₀ hsqrt_pos.ne']
    ring
  · simp only [ProbabilityTheory.isingSpin_true, ProbabilityTheory.isingSpin_false]
    have h1 : θ * (1 + -1) = 0 := by ring
    have h2 : -θ * (1 + -1) = 0 := by ring
    have h3 : (1 / 2 * Real.log (Real.cosh (2 * θ))) * (1 * -1) =
        -(1 / 2 * Real.log (Real.cosh (2 * θ))) := by ring
    rw [h1, h2, h3, Real.exp_zero, Real.exp_neg, hsqrt, mul_assoc,
      mul_inv_cancel₀ hsqrt_pos.ne']
    ring
  · simp only [ProbabilityTheory.isingSpin_true]
    have h1 : θ * (1 + 1) = 2 * θ := by ring
    have h2 : -θ * (1 + 1) = -(2 * θ) := by ring
    have h3 : (1 / 2 * Real.log (Real.cosh (2 * θ))) * (1 * 1) =
        1 / 2 * Real.log (Real.cosh (2 * θ)) := by ring
    rw [h1, h2, h3, hsqrt, mul_assoc, Real.mul_self_sqrt hcosh_pos.le, Real.cosh_eq]
    ring

/-- Exact summation over all odd spin configurations `z : Fin M → Bool` for fixed even spins `y`.
-/
theorem sum_oddSpins_exp_isingCyclicSum (M : ℕ) [NeZero M] (θ : ℝ) (y : Fin M → Bool) :
    ∑ z : Fin M → Bool, Real.exp (θ * isingCyclicSum (2 * M) (interleaveSpins M y z)) =
      (2 * Real.sqrt (Real.cosh (2 * θ))) ^ M *
        Real.exp ((1 / 2 * Real.log (Real.cosh (2 * θ))) * isingCyclicSum M y) := by
  let yNext : Fin M → Bool := fun j ↦ y ⟨(j.1 + 1) % M, Nat.mod_lt _ (NeZero.pos M)⟩
  have hterm : ∀ z : Fin M → Bool,
      Real.exp (θ * isingCyclicSum (2 * M) (interleaveSpins M y z)) =
        ∏ j : Fin M,
          Real.exp (θ * (ProbabilityTheory.isingSpin (z j) *
            (ProbabilityTheory.isingSpin (y j) + ProbabilityTheory.isingSpin (yNext j)))) := by
    intro z
    rw [isingCyclicSum_interleave M y z, Finset.mul_sum, Real.exp_sum]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (j : Fin M) (b : Bool) ↦
    Real.exp (θ * (ProbabilityTheory.isingSpin b *
      (ProbabilityTheory.isingSpin (y j) + ProbabilityTheory.isingSpin (yNext j)))))]
  have hfactor : ∀ j : Fin M,
      (∑ b : Bool,
        Real.exp (θ * (ProbabilityTheory.isingSpin b *
          (ProbabilityTheory.isingSpin (y j) + ProbabilityTheory.isingSpin (yNext j))))) =
        (2 * Real.sqrt (Real.cosh (2 * θ))) *
          Real.exp ((1 / 2 * Real.log (Real.cosh (2 * θ))) *
            (ProbabilityTheory.isingSpin (y j) * ProbabilityTheory.isingSpin (yNext j))) := by
    intro j
    rw [Fintype.sum_bool]
    simp only [ProbabilityTheory.isingSpin_true, ProbabilityTheory.isingSpin_false, one_mul,
      neg_mul]
    rw [show θ * -(ProbabilityTheory.isingSpin (y j) + ProbabilityTheory.isingSpin (yNext j)) =
      -θ * (ProbabilityTheory.isingSpin (y j) + ProbabilityTheory.isingSpin (yNext j)) by ring]
    exact maris_kadanoff_identity θ (y j) (yNext j)
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.mul_sum, ← isingCyclicSum_def]

/-- Exact decimation identity for the cyclic 1D Ising partition function:
`Z_{2M}(θ) = (2 √cosh(2θ))^M Z_M(1/2 log cosh(2θ))`. -/
theorem isingCyclicZ_two_mul (M : ℕ) [NeZero M] (θ : ℝ) :
    isingCyclicZ (2 * M) θ =
      (2 * Real.sqrt (Real.cosh (2 * θ))) ^ M *
        isingCyclicZ M (1 / 2 * Real.log (Real.cosh (2 * θ))) := by
  rw [isingCyclicZ_def, ← Equiv.sum_comp (splitSpinsEquiv M).symm, Fintype.sum_prod_type]
  simp_rw [splitSpinsEquiv_symm_apply, sum_oddSpins_exp_isingCyclicSum]
  rw [← Finset.mul_sum, ← isingCyclicZ_def]

/-- Marginalizing `isingCyclicGibbs (2 * M) θ` onto the even spins yields `isingCyclicGibbs M θ'`
with renormalized coupling `θ' = 1 / 2 * log cosh(2θ)`. -/
theorem map_evenSpins_isingCyclicGibbs (M : ℕ) [NeZero M] (θ : ℝ) :
    (isingCyclicGibbs (2 * M) θ).map (evenSpins M) =
      isingCyclicGibbs M (1 / 2 * Real.log (Real.cosh (2 * θ))) := by
  classical
  have : IsProbabilityMeasure ((isingCyclicGibbs (2 * M) θ).map (evenSpins M)) :=
    isProbabilityMeasure_map_of_measurable _ (measurable_evenSpins M)
  refine measure_eq_of_real_singleton fun y ↦ ?_
  let f : (Fin M → Bool) → (Fin (2 * M) → Bool) := fun z ↦ interleaveSpins M y z
  have hfinj : Function.Injective f := fun z₁ z₂ h ↦ by
    have hodd := congrArg (oddSpins M) h
    simpa only [f, oddSpins_interleaveSpins] using hodd
  have hpre : evenSpins M ⁻¹' {y} =
      ⋃ z ∈ (Finset.univ : Finset (Fin M → Bool)), ({f z} : Set (Fin (2 * M) → Bool)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
      Finset.mem_univ, exists_true_left, f]
    refine ⟨fun hx ↦ ⟨oddSpins M x, ?_⟩, ?_⟩
    · rw [← hx]; exact (interleaveSpins_evenSpins_oddSpins M x).symm
    · rintro ⟨z, rfl⟩; exact evenSpins_interleaveSpins M y z
  have hmeas_sing : ((isingCyclicGibbs (2 * M) θ).map (evenSpins M)) {y} =
      ∑ z : Fin M → Bool, isingCyclicGibbs (2 * M) θ {f z} := by
    rw [Measure.map_apply (measurable_evenSpins M) (measurableSet_singleton y), hpre,
      measure_biUnion_finset
        (fun z₁ _ z₂ _ hne ↦ Set.disjoint_singleton.mpr (fun h ↦ hne (hfinj h)))
        (fun _ _ ↦ measurableSet_singleton _)]
  have hreal_sing : ((isingCyclicGibbs (2 * M) θ).map (evenSpins M)).real {y} =
      ∑ z : Fin M → Bool, (isingCyclicGibbs (2 * M) θ).real {f z} := by
    simp only [Measure.real, hmeas_sing]
    rw [ENNReal.toReal_sum (fun z _ ↦ measure_ne_top _ _)]
  have hpow_pos : 0 < (2 * Real.sqrt (Real.cosh (2 * θ))) ^ M :=
    pow_pos (mul_pos two_pos (Real.sqrt_pos.mpr (Real.cosh_pos (2 * θ)))) M
  rw [hreal_sing]
  simp_rw [isingCyclicGibbs_real_singleton, ← Finset.sum_div]
  change (∑ z : Fin M → Bool, Real.exp (θ * isingCyclicSum (2 * M) (interleaveSpins M y z))) /
      isingCyclicZ (2 * M) θ = _
  rw [sum_oddSpins_exp_isingCyclicSum, isingCyclicZ_two_mul,
    mul_div_mul_left _ _ hpow_pos.ne']

end MarisKadanoffDecimation

/-! ### 3. 1D Ising hierarchy and parameter flow -/

section IsingParameterFlow

/-- The `d`-level dyadic decimation hierarchy on `{-1, +1}^{2^{d-i}}`, retaining even-indexed
spins at each coarse-graining step. -/
@[reducible]
def isingHierarchy (d : ℕ) [NeZero d] : HierarchicalSystem d where
  space i := Fin (2 ^ (d - i.1)) → Bool
  instMeasurableSpace _ := inferInstance
  refMeasure _ := Measure.count
  instSigmaFinite _ := inferInstance
  map i hi x := fun j : Fin (2 ^ (d - (i + 1))) ↦
    x ⟨2 * j.1, by
      dsimp only
      have hpow : 2 ^ (d - i) = 2 * 2 ^ (d - (i + 1)) := by
        rw [← pow_succ', show d - (i + 1) + 1 = d - i by omega]
      omega⟩
  measurable_map _ _ := Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- State space of `isingHierarchy d` at level `i`. -/
theorem isingHierarchy_space (d : ℕ) [NeZero d] (i : Fin d) :
    (isingHierarchy d).space i = (Fin (2 ^ (d - i.1)) → Bool) := rfl

/-- Reference measure of `isingHierarchy d` at level `i`. -/
theorem isingHierarchy_refMeasure (d : ℕ) [NeZero d] (i : Fin d) :
    (isingHierarchy d).refMeasure i = Measure.count := rfl

/-- Coarse-graining map of `isingHierarchy d` at level `i`. -/
theorem isingHierarchy_map_apply (d : ℕ) [NeZero d] (i : ℕ) (hi : i + 1 < d)
    (x : Fin (2 ^ (d - i)) → Bool) (j : Fin (2 ^ (d - (i + 1)))) :
    (isingHierarchy d).map i hi x j =
      x ⟨2 * j.1, by
        have hpow : 2 ^ (d - i) = 2 * 2 ^ (d - (i + 1)) := by
          rw [← pow_succ', show d - (i + 1) + 1 = d - i by omega]
        omega⟩ := rfl

/-- Recursive coupling parameter sequence `θ_i` of the 1D cyclic Ising renormalization flow:
- `θ_0 = (λ J) / σ_0`,
- `θ_{i + 1} = (\bar{σ}_i / (2 \bar{σ}_{i + 1})) log cosh(2 θ_i)`. -/
def isingCouplingSeq (d : ℕ) [NeZero d] (J : ℝ) (σ : Fin d → ℝ) (lam : ℝ) : ℕ → ℝ
  | 0 => (lam * J) / σ ⟨0, NeZero.pos d⟩
  | i + 1 =>
    if h : i + 1 < d then
      (accumWeight σ i (Nat.lt_of_succ_lt h) / (2 * accumWeight σ (i + 1) h)) *
        Real.log (Real.cosh (2 * isingCouplingSeq d J σ lam i))
    else 0

/-- Initial coupling `isingCouplingSeq d J σ lam 0 = (lam * J) / σ ⟨0, _⟩`. -/
@[simp, grind =]
theorem isingCouplingSeq_zero (d : ℕ) [NeZero d] (J : ℝ) (σ : Fin d → ℝ) (lam : ℝ) :
    isingCouplingSeq d J σ lam 0 = (lam * J) / σ ⟨0, NeZero.pos d⟩ := rfl

/-- Recursive step of `isingCouplingSeq` for `i + 1 < d`. -/
@[simp, grind =]
theorem isingCouplingSeq_succ_of_lt (d : ℕ) [NeZero d] (J : ℝ) (σ : Fin d → ℝ) (lam : ℝ)
    (i : ℕ) (h : i + 1 < d) :
    isingCouplingSeq d J σ lam (i + 1) =
      (accumWeight σ i (Nat.lt_of_succ_lt h) / (2 * accumWeight σ (i + 1) h)) *
        Real.log (Real.cosh (2 * isingCouplingSeq d J σ lam i)) := by
  rw [isingCouplingSeq, dite_eq_left h]

private lemma one_lt_cosh_of_pos {x : ℝ} (hx : 0 < x) : 1 < Real.cosh x := by
  rw [Real.cosh_eq]
  have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have h2 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hexp_inv : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hprod : 0 < (Real.exp x - 1) * (1 - Real.exp (-x)) :=
    mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
  have hexpand : (Real.exp x - 1) * (1 - Real.exp (-x)) =
      Real.exp x + Real.exp (-x) - 1 - Real.exp x * Real.exp (-x) := by ring
  linarith

/-- Strict positivity of the couplings `isingCouplingSeq d J σ lam i` for `i < d` when `J > 0`,
`λ > 0`, and `σ_k > 0`. -/
theorem isingCouplingSeq_pos (d : ℕ) [NeZero d] {J : ℝ} (hJ : 0 < J) {σ : Fin d → ℝ}
    (hσ : ∀ k, 0 < σ k) {lam : ℝ} (hlam : 0 < lam) :
    ∀ (i : ℕ) (_ : i < d), 0 < isingCouplingSeq d J σ lam i
  | 0, _ => by
    rw [isingCouplingSeq_zero]
    exact div_pos (mul_pos hlam hJ) (hσ ⟨0, NeZero.pos d⟩)
  | i + 1, hi => by
    have ih := isingCouplingSeq_pos d hJ hσ hlam i (Nat.lt_of_succ_lt hi)
    rw [isingCouplingSeq_succ_of_lt d J σ lam i hi]
    refine mul_pos
      (div_pos (accumWeight_pos hσ i (Nat.lt_of_succ_lt hi))
        (mul_pos two_pos (accumWeight_pos hσ (i + 1) hi)))
      (Real.log_pos (one_lt_cosh_of_pos (mul_pos two_pos ih)))

/-- Every finite 1D Ising decimation hierarchy satisfies `ValidRenormSchedule` for any loss
function `L`, weights `σ`, and multiplier `lam`. -/
theorem validRenormSchedule_isingHierarchy (d : ℕ) [NeZero d]
    (L : (isingHierarchy d).space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) :
    ValidRenormSchedule (isingHierarchy d) L σ lam :=
  validRenormSchedule_of_fintype (isingHierarchy d) (fun _ ↦ rfl) L σ lam

/-- For positive weights `σ_k > 0`, every level-`i` forward distribution of the 1D Ising
hierarchy is a probability measure. -/
theorem isProbabilityMeasure_forwardDist_isingHierarchy (d : ℕ) [NeZero d]
    (L : (isingHierarchy d).space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ}
    (hσ : ∀ k, 0 < σ k) (lam : ℝ) (i : ℕ) (hi : i < d) :
    IsProbabilityMeasure (forwardDist (isingHierarchy d) L σ lam i hi) :=
  isProbabilityMeasure_forwardDist (isingHierarchy d) L hσ lam
    (validRenormSchedule_isingHierarchy d L σ lam) i hi

private lemma map_isingCyclicGibbs_of_eq {N M : ℕ} [NeZero M] (hNM : N = 2 * M) [NeZero N]
    (T : (Fin N → Bool) → (Fin M → Bool))
    (hT : ∀ (x : Fin N → Bool) (j : Fin M), T x j = x ⟨2 * j.1, by omega⟩) (θ : ℝ) :
    (isingCyclicGibbs N θ).map T =
      isingCyclicGibbs M (1 / 2 * Real.log (Real.cosh (2 * θ))) := by
  subst hNM
  have hTeq : T = evenSpins M := funext fun x ↦ funext fun j ↦ hT x j
  rw [hTeq]
  convert map_evenSpins_isingCyclicGibbs M θ

/-- **Parameter flow for the 1D cyclic Ising model**: for the nearest-neighbor loss
`L(x) = -J ∑_{cyc} x_j x_{j+1}`, every forward renormalization distribution
`forwardDist (isingHierarchy d) L σ lam i hi` is a cyclic 1D Ising Gibbs measure with coupling
`isingCouplingSeq d J σ lam i`. -/
theorem ising_decimation_parameter_flow (d : ℕ) [NeZero d] (J : ℝ) (σ : Fin d → ℝ)
    (lam : ℝ) :
    ∀ (i : ℕ) (hi : i < d),
      forwardDist (isingHierarchy d) (fun x ↦ -J * isingCyclicSum (2 ^ d) x) σ lam i hi =
        isingCyclicGibbs (2 ^ (d - i)) (isingCouplingSeq d J σ lam i)
  | 0, h0 => by
    rw [forwardDist_zero, isingCouplingSeq_zero, isingCyclicGibbs_def]
    change (Measure.count : Measure (Fin (2 ^ (d - 0)) → Bool)).tilted
        (fun x ↦ -(lam / σ ⟨0, h0⟩) * (-J * isingCyclicSum (2 ^ d) x)) =
      (Measure.count : Measure (Fin (2 ^ (d - 0)) → Bool)).tilted
        (fun x ↦ ((lam * J) / σ ⟨0, NeZero.pos d⟩) * isingCyclicSum (2 ^ (d - 0)) x)
    congr 1 with x
    simp only [Nat.sub_zero]
    ring
  | i + 1, hi => by
    have ih := ising_decimation_parameter_flow d J σ lam i (Nat.lt_of_succ_lt hi)
    rw [forwardDist_succ, forwardPushforward_def, ih]
    have hdim : 2 ^ (d - i) = 2 * 2 ^ (d - (i + 1)) := by
      rw [← pow_succ', show d - (i + 1) + 1 = d - i by omega]
    have hmap : (isingCyclicGibbs (2 ^ (d - i)) (isingCouplingSeq d J σ lam i)).map
        ((isingHierarchy d).map i hi) =
        isingCyclicGibbs (2 ^ (d - (i + 1)))
          (1 / 2 * Real.log (Real.cosh (2 * isingCouplingSeq d J σ lam i))) :=
      map_isingCyclicGibbs_of_eq hdim ((isingHierarchy d).map i hi) (fun _ _ ↦ rfl) _
    change renormalizeMeasure Measure.count
        ((isingCyclicGibbs (2 ^ (d - i)) (isingCouplingSeq d J σ lam i)).map
          ((isingHierarchy d).map i hi))
        (accumWeight σ i (Nat.lt_of_succ_lt hi) / accumWeight σ (i + 1) hi) = _
    rw [hmap, renormalizeMeasure_isingCyclicGibbs, isingCouplingSeq_succ_of_lt d J σ lam i hi]
    congr 1
    rw [← mul_assoc]
    congr 1
    rw [mul_one_div, div_div, mul_comm (accumWeight σ (i + 1) hi) 2]

end IsingParameterFlow

/-! ### 4. Conditional Bernoulli product factorization and exact sampling -/

section ConditionalBernoulliFactorization

/-- Single-spin Boltzmann–Bernoulli measure on `Bool` tilted by `b ↦ h * isingSpin b`. -/
def spinBoltzmannMeasure (h : ℝ) : Measure Bool :=
  (Measure.count : Measure Bool).tilted (fun b ↦ h * ProbabilityTheory.isingSpin b)

/-- Definitional unfolding of `spinBoltzmannMeasure`. -/
theorem spinBoltzmannMeasure_def (h : ℝ) :
    spinBoltzmannMeasure h =
      (Measure.count : Measure Bool).tilted (fun b ↦ h * ProbabilityTheory.isingSpin b) := rfl

/-- `spinBoltzmannMeasure h` is a probability measure for every local field `h : ℝ`. -/
instance isProbabilityMeasure_spinBoltzmannMeasure (h : ℝ) :
    IsProbabilityMeasure (spinBoltzmannMeasure h) :=
  isProbabilityMeasure_tilted Integrable.of_finite

/-- Real-valued singleton probability of `b : Bool` under `spinBoltzmannMeasure h`. -/
@[simp, grind =]
theorem spinBoltzmannMeasure_real_singleton (h : ℝ) (b : Bool) :
    (spinBoltzmannMeasure h).real {b} =
      Real.exp (h * ProbabilityTheory.isingSpin b) / (Real.exp h + Real.exp (-h)) := by
  rw [spinBoltzmannMeasure_def, tilted_count_real_singleton, Fintype.sum_bool]
  simp only [ProbabilityTheory.isingSpin_true, ProbabilityTheory.isingSpin_false, mul_one,
    mul_neg]

/-- Extended-real singleton mass of `b : Bool` under `spinBoltzmannMeasure h`. -/
theorem spinBoltzmannMeasure_singleton (h : ℝ) (b : Bool) :
    spinBoltzmannMeasure h {b} =
      ENNReal.ofReal (Real.exp (h * ProbabilityTheory.isingSpin b) /
        (Real.exp h + Real.exp (-h))) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top (spinBoltzmannMeasure h) {b}),
    ← measureReal_def, spinBoltzmannMeasure_real_singleton]

/-- `spinBoltzmannMeasure h` coincides on `Bool` with `ProbabilityTheory.bernoulliMeasure`
with success probability `exp h / (exp h + exp (-h))`. -/
theorem spinBoltzmannMeasure_eq_bernoulli (h : ℝ) :
    spinBoltzmannMeasure h =
      ProbabilityTheory.bernoulliMeasure true false
        ⟨Real.exp h / (Real.exp h + Real.exp (-h)),
          ⟨div_nonneg (Real.exp_pos h).le (add_pos (Real.exp_pos h) (Real.exp_pos (-h))).le,
            div_le_one_of_le₀ (le_add_of_nonneg_right (Real.exp_pos (-h)).le)
              (add_pos (Real.exp_pos h) (Real.exp_pos (-h))).le⟩⟩ := by
  let p : unitInterval :=
    ⟨Real.exp h / (Real.exp h + Real.exp (-h)),
      ⟨div_nonneg (Real.exp_pos h).le (add_pos (Real.exp_pos h) (Real.exp_pos (-h))).le,
        div_le_one_of_le₀ (le_add_of_nonneg_right (Real.exp_pos (-h)).le)
          (add_pos (Real.exp_pos h) (Real.exp_pos (-h))).le⟩⟩
  refine measure_eq_of_real_singleton fun b ↦ ?_
  have hden : Real.exp h + Real.exp (-h) ≠ 0 :=
    (add_pos (Real.exp_pos h) (Real.exp_pos (-h))).ne'
  cases b
  · rw [spinBoltzmannMeasure_real_singleton,
      ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem p
        (measurableSet_singleton false) (by simp) (by simp)]
    simp only [ProbabilityTheory.isingSpin_false, mul_neg, mul_one, p]
    field_simp [hden]
    ring
  · rw [spinBoltzmannMeasure_real_singleton,
      ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem p
        (measurableSet_singleton true) (by simp) (by simp)]
    simp only [ProbabilityTheory.isingSpin_true, mul_one, p]

/-- Pushing `spinBoltzmannMeasure h` forward to `{0, 1} ⊆ ℝ` via `b ↦ if b then 1 else 0` yields
`ProbabilityTheory.bernoulliMeasure 1 0 ⟨exp h / (exp h + exp (-h)), ...⟩`. -/
theorem map_spinBoltzmannMeasure_eq_bernoulli (h : ℝ) :
    (spinBoltzmannMeasure h).map (fun b : Bool ↦ if b then (1 : ℝ) else 0) =
      ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ)
        ⟨Real.exp h / (Real.exp h + Real.exp (-h)),
          ⟨div_nonneg (Real.exp_pos h).le (add_pos (Real.exp_pos h) (Real.exp_pos (-h))).le,
            div_le_one_of_le₀ (le_add_of_nonneg_right (Real.exp_pos (-h)).le)
              (add_pos (Real.exp_pos h) (Real.exp_pos (-h))).le⟩⟩ := by
  have hmeas : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_singleton true) measurable_const measurable_const
  rw [spinBoltzmannMeasure_eq_bernoulli h,
    ProbabilityTheory.map_bernoulliMeasure' true false hmeas]
  simp

/-- Conditional Markov kernel generating the odd spins `z : Fin M → Bool` independently from
`spinBoltzmannMeasure (θ * (s(y_j) + s(y_{(j+1) mod M})))` given even spins `y`. -/
def isingOddCondKernel (M : ℕ) [NeZero M] (θ : ℝ) :
    ProbabilityTheory.Kernel (Fin M → Bool) (Fin M → Bool) :=
  ProbabilityTheory.Kernel.ofFunOfCountable fun y ↦
    Measure.pi (fun j : Fin M ↦
      spinBoltzmannMeasure (θ * (ProbabilityTheory.isingSpin (y j) +
        ProbabilityTheory.isingSpin (y ⟨(j.1 + 1) % M, Nat.mod_lt _ (NeZero.pos M)⟩))))

/-- Evaluation of `isingOddCondKernel` at an even-spin configuration `y`. -/
@[simp, grind =]
theorem isingOddCondKernel_apply (M : ℕ) [NeZero M] (θ : ℝ) (y : Fin M → Bool) :
    isingOddCondKernel M θ y =
      Measure.pi (fun j : Fin M ↦
        spinBoltzmannMeasure (θ * (ProbabilityTheory.isingSpin (y j) +
          ProbabilityTheory.isingSpin (y ⟨(j.1 + 1) % M, Nat.mod_lt _ (NeZero.pos M)⟩)))) := rfl

/-- `isingOddCondKernel M θ` is a Markov kernel. -/
instance isMarkovKernel_isingOddCondKernel (M : ℕ) [NeZero M] (θ : ℝ) :
    ProbabilityTheory.IsMarkovKernel (isingOddCondKernel M θ) :=
  ⟨fun y ↦ by rw [isingOddCondKernel_apply]; infer_instance⟩

private lemma isingOddCondKernel_real_singleton (M : ℕ) [NeZero M] (θ : ℝ)
    (y z : Fin M → Bool) :
    (isingOddCondKernel M θ y).real {z} =
      Real.exp (θ * isingCyclicSum (2 * M) (interleaveSpins M y z)) /
        ((2 * Real.sqrt (Real.cosh (2 * θ))) ^ M *
          Real.exp ((1 / 2 * Real.log (Real.cosh (2 * θ))) * isingCyclicSum M y)) := by
  let yNext : Fin M → Bool := fun j ↦ y ⟨(j.1 + 1) % M, Nat.mod_lt _ (NeZero.pos M)⟩
  let h : Fin M → ℝ := fun j ↦
    θ * (ProbabilityTheory.isingSpin (y j) + ProbabilityTheory.isingSpin (yNext j))
  let θ' : ℝ := 1 / 2 * Real.log (Real.cosh (2 * θ))
  have hpi : (isingOddCondKernel M θ y) {z} =
      ∏ j : Fin M,
        ENNReal.ofReal (Real.exp (h j * ProbabilityTheory.isingSpin (z j)) /
          (Real.exp (h j) + Real.exp (-h j))) := by
    rw [isingOddCondKernel_apply, Measure.pi_singleton]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact spinBoltzmannMeasure_singleton (h j) (z j)
  have hnonneg : ∀ j : Fin M,
      0 ≤ Real.exp (h j * ProbabilityTheory.isingSpin (z j)) /
        (Real.exp (h j) + Real.exp (-h j)) := fun j ↦
    div_nonneg (Real.exp_pos _).le (add_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hden_eq : ∀ j : Fin M,
      Real.exp (h j) + Real.exp (-h j) =
        (2 * Real.sqrt (Real.cosh (2 * θ))) *
          Real.exp (θ' *
            (ProbabilityTheory.isingSpin (y j) * ProbabilityTheory.isingSpin (yNext j))) := by
    intro j
    have hneg : -h j =
        -θ * (ProbabilityTheory.isingSpin (y j) + ProbabilityTheory.isingSpin (yNext j)) := by
      dsimp only [h]; ring
    rw [hneg]
    exact maris_kadanoff_identity θ (y j) (yNext j)
  rw [Measure.real, hpi, ENNReal.toReal_prod]
  simp_rw [fun j ↦ ENNReal.toReal_ofReal (hnonneg j), hden_eq]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, ← Real.exp_sum]
  have hnum : (∑ j : Fin M, h j * ProbabilityTheory.isingSpin (z j)) =
      θ * isingCyclicSum (2 * M) (interleaveSpins M y z) := by
    rw [isingCyclicSum_interleave M y z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [h, yNext]; ring
  have hden_sum : (∑ j : Fin M,
      θ' * (ProbabilityTheory.isingSpin (y j) * ProbabilityTheory.isingSpin (yNext j))) =
      θ' * isingCyclicSum M y := by
    rw [← Finset.mul_sum, ← isingCyclicSum_def]
  rw [hnum, hden_sum]

private lemma map_even_odd_isingCyclicGibbs (M : ℕ) [NeZero M] (θ : ℝ) :
    (isingCyclicGibbs (2 * M) θ).map (fun x ↦ (evenSpins M x, oddSpins M x)) =
      (isingCyclicGibbs (2 * M) θ).map (evenSpins M) ⊗ₘ isingOddCondKernel M θ := by
  classical
  have hpair_meas : Measurable (fun x : Fin (2 * M) → Bool ↦ (evenSpins M x, oddSpins M x)) :=
    (measurable_evenSpins M).prodMk (measurable_oddSpins M)
  have : IsProbabilityMeasure
      ((isingCyclicGibbs (2 * M) θ).map (fun x ↦ (evenSpins M x, oddSpins M x))) :=
    isProbabilityMeasure_map_of_measurable _ hpair_meas
  have : IsProbabilityMeasure ((isingCyclicGibbs (2 * M) θ).map (evenSpins M)) :=
    isProbabilityMeasure_map_of_measurable _ (measurable_evenSpins M)
  refine measure_eq_of_real_singleton fun p ↦ ?_
  rcases p with ⟨y, z⟩
  have hpre : (fun x : Fin (2 * M) → Bool ↦ (evenSpins M x, oddSpins M x)) ⁻¹' {(y, z)} =
      {interleaveSpins M y z} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl, rfl⟩; exact (interleaveSpins_evenSpins_oddSpins M x).symm
    · rintro rfl; exact ⟨evenSpins_interleaveSpins M y z, oddSpins_interleaveSpins M y z⟩
  have hlhs : ((isingCyclicGibbs (2 * M) θ).map
      (fun x ↦ (evenSpins M x, oddSpins M x))).real {(y, z)} =
      (isingCyclicGibbs (2 * M) θ).real {interleaveSpins M y z} := by
    rw [Measure.real, Measure.map_apply hpair_meas (measurableSet_singleton (y, z)), hpre]
    rfl
  have hrhs : (((isingCyclicGibbs (2 * M) θ).map (evenSpins M)) ⊗ₘ isingOddCondKernel M θ).real
      {(y, z)} =
      (isingOddCondKernel M θ y).real {z} *
        ((isingCyclicGibbs (2 * M) θ).map (evenSpins M)).real {y} := by
    rw [Measure.real, ← Set.singleton_prod_singleton,
      Measure.compProd_apply_prod (measurableSet_singleton y) (measurableSet_singleton z),
      lintegral_singleton, ENNReal.toReal_mul]
    rfl
  let θ' : ℝ := 1 / 2 * Real.log (Real.cosh (2 * θ))
  have hexp_ne : Real.exp (θ' * isingCyclicSum M y) ≠ 0 := Real.exp_ne_zero _
  have hZ_ne : isingCyclicZ M θ' ≠ 0 := (isingCyclicZ_pos M θ').ne'
  rw [hlhs, hrhs, isingOddCondKernel_real_singleton, map_evenSpins_isingCyclicGibbs,
    isingCyclicGibbs_real_singleton, isingCyclicGibbs_real_singleton, isingCyclicZ_two_mul]
  change Real.exp (θ * isingCyclicSum (2 * M) (interleaveSpins M y z)) /
      ((2 * Real.sqrt (Real.cosh (2 * θ))) ^ M * isingCyclicZ M θ') =
    (Real.exp (θ * isingCyclicSum (2 * M) (interleaveSpins M y z)) /
        ((2 * Real.sqrt (Real.cosh (2 * θ))) ^ M * Real.exp (θ' * isingCyclicSum M y))) *
      (Real.exp (θ' * isingCyclicSum M y) / isingCyclicZ M θ')
  field_simp [hexp_ne, hZ_ne]

/-- Exact joint reconstruction of `isingCyclicGibbs (2 * M) θ` from its even-spin marginal and
the conditional independent Boltzmann–Bernoulli kernel `isingOddCondKernel M θ`. -/
theorem isingCyclicGibbs_eq_compProd_oddCondKernel (M : ℕ) [NeZero M] (θ : ℝ) :
    isingCyclicGibbs (2 * M) θ =
      ((isingCyclicGibbs (2 * M) θ).map (evenSpins M) ⊗ₘ isingOddCondKernel M θ).map
        (Function.uncurry (interleaveSpins M)) := by
  have hpair_meas : Measurable (fun x : Fin (2 * M) → Bool ↦ (evenSpins M x, oddSpins M x)) :=
    (measurable_evenSpins M).prodMk (measurable_oddSpins M)
  rw [← map_even_odd_isingCyclicGibbs M θ,
    Measure.map_map (measurable_uncurry_interleaveSpins M) hpair_meas]
  have hcomp : Function.uncurry (interleaveSpins M) ∘
      (fun x : Fin (2 * M) → Bool ↦ (evenSpins M x, oddSpins M x)) = id := by
    funext x
    exact interleaveSpins_evenSpins_oddSpins M x
  rw [hcomp, Measure.map_id]

/-- Regular conditional probability distribution of the odd spins `oddSpins M` given the even
spins `evenSpins M` under `isingCyclicGibbs (2 * M) θ` agrees almost everywhere with the
independent product kernel `isingOddCondKernel M θ`. -/
theorem condDistrib_oddSpins_isingCyclicGibbs (M : ℕ) [NeZero M] (θ : ℝ) :
    ProbabilityTheory.condDistrib (oddSpins M) (evenSpins M) (isingCyclicGibbs (2 * M) θ)
      =ᵐ[(isingCyclicGibbs (2 * M) θ).map (evenSpins M)] isingOddCondKernel M θ :=
  ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (measurable_evenSpins M) (measurable_oddSpins M) (map_even_odd_isingCyclicGibbs M θ)

/-- Odd-indexed spins `j ↦ x ⟨2 * j + 1, _⟩` extracted at level `i` (`i + 1 < d`) of
`isingHierarchy d`. -/
def isingLevelOddSpins (d i : ℕ) (hi : i + 1 < d)
    (x : Fin (2 ^ (d - i)) → Bool) : Fin (2 ^ (d - (i + 1))) → Bool :=
  fun j ↦ x ⟨2 * j.1 + 1, by
    have hpow : 2 ^ (d - i) = 2 * 2 ^ (d - (i + 1)) := by
      rw [← pow_succ', show d - (i + 1) + 1 = d - i by omega]
    omega⟩

/-- Definitional unfolding of `isingLevelOddSpins`. -/
theorem isingLevelOddSpins_def (d i : ℕ) (hi : i + 1 < d)
    (x : Fin (2 ^ (d - i)) → Bool) :
    isingLevelOddSpins d i hi x =
      fun j ↦ x ⟨2 * j.1 + 1, by
        have hpow : 2 ^ (d - i) = 2 * 2 ^ (d - (i + 1)) := by
          rw [← pow_succ', show d - (i + 1) + 1 = d - i by omega]
        omega⟩ := rfl

/-- Coordinate evaluation of `isingLevelOddSpins`. -/
@[simp, grind =]
theorem isingLevelOddSpins_apply (d i : ℕ) (hi : i + 1 < d)
    (x : Fin (2 ^ (d - i)) → Bool) (j : Fin (2 ^ (d - (i + 1)))) :
    isingLevelOddSpins d i hi x j =
      x ⟨2 * j.1 + 1, by
        have hpow : 2 ^ (d - i) = 2 * 2 ^ (d - (i + 1)) := by
          rw [← pow_succ', show d - (i + 1) + 1 = d - i by omega]
        omega⟩ := rfl

/-- Level-`i` spin interleaving map combining coarse-grained even spins `p.1` and decimated odd
spins `p.2` in `Fin (2 ^ (d - (i + 1))) → Bool` into a configuration in
`Fin (2 ^ (d - i)) → Bool`. -/
def isingLevelInterleave (d i : ℕ) (hi : i + 1 < d)
    (p : (Fin (2 ^ (d - (i + 1))) → Bool) × (Fin (2 ^ (d - (i + 1))) → Bool)) :
    Fin (2 ^ (d - i)) → Bool :=
  fun k ↦
    if k.1 % 2 = 0 then
      p.1 ⟨k.1 / 2, by
        have hpow : 2 ^ (d - i) = 2 * 2 ^ (d - (i + 1)) := by
          rw [← pow_succ', show d - (i + 1) + 1 = d - i by omega]
        omega⟩
    else
      p.2 ⟨k.1 / 2, by
        have hpow : 2 ^ (d - i) = 2 * 2 ^ (d - (i + 1)) := by
          rw [← pow_succ', show d - (i + 1) + 1 = d - i by omega]
        omega⟩

/-- Definitional unfolding of `isingLevelInterleave`. -/
theorem isingLevelInterleave_def (d i : ℕ) (hi : i + 1 < d)
    (p : (Fin (2 ^ (d - (i + 1))) → Bool) × (Fin (2 ^ (d - (i + 1))) → Bool)) :
    isingLevelInterleave d i hi p =
      fun k ↦
        if k.1 % 2 = 0 then
          p.1 ⟨k.1 / 2, by
            have hpow : 2 ^ (d - i) = 2 * 2 ^ (d - (i + 1)) := by
              rw [← pow_succ', show d - (i + 1) + 1 = d - i by omega]
            omega⟩
        else
          p.2 ⟨k.1 / 2, by
            have hpow : 2 ^ (d - i) = 2 * 2 ^ (d - (i + 1)) := by
              rw [← pow_succ', show d - (i + 1) + 1 = d - i by omega]
            omega⟩ := rfl

/-- Coordinate evaluation of `isingLevelInterleave`. -/
@[simp, grind =]
theorem isingLevelInterleave_apply (d i : ℕ) (hi : i + 1 < d)
    (p : (Fin (2 ^ (d - (i + 1))) → Bool) × (Fin (2 ^ (d - (i + 1))) → Bool))
    (k : Fin (2 ^ (d - i))) :
    isingLevelInterleave d i hi p k =
      if k.1 % 2 = 0 then
        p.1 ⟨k.1 / 2, by
          have hpow : 2 ^ (d - i) = 2 * 2 ^ (d - (i + 1)) := by
            rw [← pow_succ', show d - (i + 1) + 1 = d - i by omega]
          omega⟩
      else
        p.2 ⟨k.1 / 2, by
          have hpow : 2 ^ (d - i) = 2 * 2 ^ (d - (i + 1)) := by
            rw [← pow_succ', show d - (i + 1) + 1 = d - i by omega]
          omega⟩ := rfl

/-- Measurability of `isingLevelInterleave d i hi`. -/
theorem measurable_isingLevelInterleave (d i : ℕ) (hi : i + 1 < d) :
    Measurable (isingLevelInterleave d i hi) := by
  refine Measurable.of_eval fun k ↦ ?_
  dsimp only [isingLevelInterleave]
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

/-- Applying the coarse-graining map `(isingHierarchy d).map i hi` to `isingLevelInterleave`
recovers the even-spin configuration `p.1`. -/
theorem isingHierarchy_map_isingLevelInterleave (d : ℕ) [NeZero d] (i : ℕ) (hi : i + 1 < d)
    (p : (Fin (2 ^ (d - (i + 1))) → Bool) × (Fin (2 ^ (d - (i + 1))) → Bool)) :
    (isingHierarchy d).map i hi (isingLevelInterleave d i hi p) = p.1 := by
  dsimp only [isingHierarchy]
  funext j
  rw [isingLevelInterleave_apply]
  dsimp only
  rw [ite_eq_left (by omega)]
  exact congr_arg p.1 (by ext; dsimp only; omega)

/-- Extracting the odd-indexed spins of `isingLevelInterleave d i hi p` recovers `p.2`. -/
@[simp, grind =]
theorem isingLevelOddSpins_isingLevelInterleave (d i : ℕ) (hi : i + 1 < d)
    (p : (Fin (2 ^ (d - (i + 1))) → Bool) × (Fin (2 ^ (d - (i + 1))) → Bool)) :
    isingLevelOddSpins d i hi (isingLevelInterleave d i hi p) = p.2 := by
  funext j
  rw [isingLevelOddSpins_apply, isingLevelInterleave_apply]
  dsimp only
  rw [ite_eq_right (by omega)]
  exact congr_arg p.2 (by ext; dsimp only; omega)

/-- Interleaving the coarse-grained even spins and decimated odd spins of `x` reconstructs `x`.
-/
@[simp, grind =]
theorem isingLevelInterleave_map_oddSpins (d : ℕ) [NeZero d] (i : ℕ) (hi : i + 1 < d)
    (x : Fin (2 ^ (d - i)) → Bool) :
    isingLevelInterleave d i hi
        ((isingHierarchy d).map i hi x, isingLevelOddSpins d i hi x) = x := by
  ext k
  rw [isingLevelInterleave_apply]
  split_ifs with h
  · change (isingHierarchy d).map i hi x ⟨k.1 / 2, _⟩ = x k
    rw [isingHierarchy_map_apply]
    congr 1; ext; dsimp only; omega
  · change isingLevelOddSpins d i hi x ⟨k.1 / 2, _⟩ = x k
    rw [isingLevelOddSpins_apply]
    congr 1; ext; dsimp only; omega

/-- Explicit bijection separating a level-`i` configuration of `isingHierarchy d` into its
coarse-grained even spins and decimated odd spins at level `i + 1`. -/
def isingLevelSplitEquiv (d : ℕ) [NeZero d] (i : ℕ) (hi : i + 1 < d) :
    (Fin (2 ^ (d - i)) → Bool) ≃
      (Fin (2 ^ (d - (i + 1))) → Bool) × (Fin (2 ^ (d - (i + 1))) → Bool) where
  toFun x := ((isingHierarchy d).map i hi x, isingLevelOddSpins d i hi x)
  invFun := isingLevelInterleave d i hi
  left_inv := isingLevelInterleave_map_oddSpins d i hi
  right_inv p := Prod.ext
    (isingHierarchy_map_isingLevelInterleave d i hi p)
    (isingLevelOddSpins_isingLevelInterleave d i hi p)

/-- Forward application of `isingLevelSplitEquiv`. -/
@[simp, grind =]
theorem isingLevelSplitEquiv_apply (d : ℕ) [NeZero d] (i : ℕ) (hi : i + 1 < d)
    (x : Fin (2 ^ (d - i)) → Bool) :
    isingLevelSplitEquiv d i hi x =
      ((isingHierarchy d).map i hi x, isingLevelOddSpins d i hi x) := rfl

/-- Inverse application of `isingLevelSplitEquiv`. -/
@[simp, grind =]
theorem isingLevelSplitEquiv_symm_apply (d : ℕ) [NeZero d] (i : ℕ) (hi : i + 1 < d)
    (p : (Fin (2 ^ (d - (i + 1))) → Bool) × (Fin (2 ^ (d - (i + 1))) → Bool)) :
    (isingLevelSplitEquiv d i hi).symm p = isingLevelInterleave d i hi p := rfl

private lemma condKernel_congr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] {ρ₁ ρ₂ : Measure (α × β)}
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (h : ρ₁ = ρ₂) :
    ρ₁.condKernel = ρ₂.condKernel := by
  subst h
  rfl

private lemma compProd_eq_map_prod {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) [IsFiniteMeasure μ]
    (K : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel K]
    (K' : ProbabilityTheory.Kernel X Z) [ProbabilityTheory.IsMarkovKernel K']
    (g : X → Y → Z) (hg : Measurable fun p : X × Y ↦ g p.1 p.2)
    (hK' : ∀ x, K' x = (K x).map (g x)) :
    μ ⊗ₘ K' = (μ ⊗ₘ K).map (fun p : X × Y ↦ (p.1, g p.1 p.2)) := by
  have hΦ : Measurable (fun p : X × Y ↦ (p.1, g p.1 p.2)) := measurable_fst.prodMk hg
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply hΦ (hs.prod ht), Measure.compProd_apply (hΦ (hs.prod ht)),
    Measure.compProd_apply_prod hs ht, ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s
  · have hgx : Measurable (g x) := hg.comp (measurable_const.prodMk measurable_id)
    rw [Set.indicator_of_mem hx, hK' x, Measure.map_apply hgx ht]
    congr 1; ext y; simp [hx]
  · rw [Set.indicator_of_notMem hx]
    have hemp : Prod.mk x ⁻¹' ((fun p : X × Y ↦ (p.1, g p.1 p.2)) ⁻¹' (s ×ˢ t)) = ∅ := by
      ext y; simp [hx]
    rw [hemp, measure_empty]

private lemma snd_compProd_condKernel_evenSpins_isingCyclicGibbs (M : ℕ) [NeZero M] (θ : ℝ)
    (ν : Measure (Fin M → Bool)) [IsFiniteMeasure ν] :
    (ν ⊗ₘ (graphMeasure (evenSpins M) (isingCyclicGibbs (2 * M) θ)).condKernel).snd =
      (ν ⊗ₘ isingOddCondKernel M θ).map (Function.uncurry (interleaveSpins M)) := by
  let κ : ProbabilityTheory.Kernel (Fin M → Bool) (Fin (2 * M) → Bool) :=
    ProbabilityTheory.Kernel.ofFunOfCountable fun y ↦
      (isingOddCondKernel M θ y).map (interleaveSpins M y)
  have hmeas_inter : ∀ y : Fin M → Bool, Measurable (interleaveSpins M y) := fun y ↦
    (measurable_uncurry_interleaveSpins M).comp (measurable_const.prodMk measurable_id)
  have : ProbabilityTheory.IsMarkovKernel κ :=
    ⟨fun y ↦ isProbabilityMeasure_map_of_measurable (isingOddCondKernel M θ y) (hmeas_inter y)⟩
  let γ := graphMeasure (evenSpins M) (isingCyclicGibbs (2 * M) θ)
  have : IsProbabilityMeasure γ :=
    isProbabilityMeasure_graphMeasure (evenSpins M) (isingCyclicGibbs (2 * M) θ)
  have : IsProbabilityMeasure ((isingCyclicGibbs (2 * M) θ).map (evenSpins M)) :=
    isProbabilityMeasure_map_of_measurable _ (measurable_evenSpins M)
  let Φ : (Fin M → Bool) × (Fin M → Bool) → (Fin M → Bool) × (Fin (2 * M) → Bool) :=
    fun p ↦ (p.1, interleaveSpins M p.1 p.2)
  have hΦ_meas : Measurable Φ := measurable_fst.prodMk (measurable_uncurry_interleaveSpins M)
  have hpair_meas : Measurable (fun x : Fin (2 * M) → Bool ↦ (evenSpins M x, oddSpins M x)) :=
    (measurable_evenSpins M).prodMk (measurable_oddSpins M)
  have hdisint : γ = γ.fst ⊗ₘ κ := by
    dsimp only [γ]
    rw [fst_graphMeasure (measurable_evenSpins M),
      compProd_eq_map_prod ((isingCyclicGibbs (2 * M) θ).map (evenSpins M))
        (isingOddCondKernel M θ) κ (interleaveSpins M)
        (measurable_uncurry_interleaveSpins M) (fun _ ↦ rfl),
      ← map_even_odd_isingCyclicGibbs M θ, Measure.map_map hΦ_meas hpair_meas, graphMeasure_def]
    refine congrArg (fun f ↦ Measure.map f (isingCyclicGibbs (2 * M) θ)) ?_
    funext x
    exact Prod.ext rfl (interleaveSpins_evenSpins_oddSpins M x).symm
  have hcond_ae := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ hdisint
  rw [fst_graphMeasure (measurable_evenSpins M)] at hcond_ae
  have hcond_eq : γ.condKernel = κ := by
    refine ProbabilityTheory.Kernel.ext fun y ↦ ?_
    let θ' : ℝ := 1 / 2 * Real.log (Real.cosh (2 * θ))
    have hy_pos : 0 < ((isingCyclicGibbs (2 * M) θ).map (evenSpins M)).real {y} := by
      rw [map_evenSpins_isingCyclicGibbs M θ, isingCyclicGibbs_real_singleton]
      exact div_pos (Real.exp_pos _) (isingCyclicZ_pos M θ')
    have hy_ne : ((isingCyclicGibbs (2 * M) θ).map (evenSpins M)) {y} ≠ 0 := by
      intro h0
      simp [Measure.real, h0] at hy_pos
    rw [ae_iff] at hcond_ae
    by_contra hne
    have hle : ((isingCyclicGibbs (2 * M) θ).map (evenSpins M)) {y} ≤
        ((isingCyclicGibbs (2 * M) θ).map (evenSpins M)) {b | ¬ κ b = γ.condKernel b} :=
      measure_mono (Set.singleton_subset_iff.mpr (Ne.symm hne))
    rw [hcond_ae] at hle
    exact hy_ne (le_antisymm hle zero_le)
  change (ν ⊗ₘ γ.condKernel).snd = _
  rw [hcond_eq,
    compProd_eq_map_prod ν (isingOddCondKernel M θ) κ
      (interleaveSpins M) (measurable_uncurry_interleaveSpins M) (fun _ ↦ rfl),
    Measure.snd, Measure.map_map measurable_snd hΦ_meas]
  rfl

private lemma snd_compProd_condKernel_isingCyclicGibbs_of_eq {N M : ℕ} [NeZero M]
    (hNM : N = 2 * M) [NeZero N]
    (T : (Fin N → Bool) → (Fin M → Bool))
    (hT : ∀ (x : Fin N → Bool) (j : Fin M), T x j = x ⟨2 * j.1, by omega⟩)
    (interleave : (Fin M → Bool) × (Fin M → Bool) → (Fin N → Bool))
    (hinterleave : ∀ (p : (Fin M → Bool) × (Fin M → Bool)) (k : Fin N),
      interleave p k =
        if k.1 % 2 = 0 then p.1 ⟨k.1 / 2, by omega⟩ else p.2 ⟨k.1 / 2, by omega⟩)
    (θ : ℝ) (ν : Measure (Fin M → Bool)) [IsFiniteMeasure ν] :
    (ν ⊗ₘ (graphMeasure T (isingCyclicGibbs N θ)).condKernel).snd =
      (ν ⊗ₘ isingOddCondKernel M θ).map interleave := by
  subst hNM
  have hTeq : T = evenSpins M := funext fun x ↦ funext fun j ↦ hT x j
  have hIeq : interleave = Function.uncurry (interleaveSpins M) :=
    funext fun p ↦ funext fun k ↦ hinterleave p k
  rw [hTeq, hIeq]
  convert snd_compProd_condKernel_evenSpins_isingCyclicGibbs M θ ν

/-- **Exact Bernoulli product disintegration of each backward step of `isingHierarchy`**: for any
finite measure `ν` on level `i + 1` (`i + 1 < d`), transporting `ν` back to level `i` via
`backwardStep` of `isingHierarchy d` coincides with sampling the odd-indexed spins independently
from `isingOddCondKernel` at coupling `isingCouplingSeq d J σ lam i` and interleaving with the
coarse-grained even spins via `isingLevelInterleave d i hi`. -/
theorem backwardStep_isingHierarchy_eq (d : ℕ) [NeZero d] (J : ℝ) (σ : Fin d → ℝ) (lam : ℝ)
    (i : ℕ) (hi : i + 1 < d) (ν : Measure ((isingHierarchy d).space ⟨i + 1, hi⟩))
    [IsFiniteMeasure ν] :
    backwardStep (isingHierarchy d) (fun x ↦ -J * isingCyclicSum (2 ^ d) x) σ lam i hi ν =
      (ν ⊗ₘ isingOddCondKernel (2 ^ (d - (i + 1))) (isingCouplingSeq d J σ lam i)).map
        (isingLevelInterleave d i hi) := by
  have := instIsFiniteMeasureForwardDist (isingHierarchy d)
    (fun x ↦ -J * isingCyclicSum (2 ^ d) x) σ lam i (Nat.lt_of_succ_lt hi)
  rw [backwardStep_def,
    condKernel_congr (congrArg (graphMeasure ((isingHierarchy d).map i hi))
      (ising_decimation_parameter_flow d J σ lam i (Nat.lt_of_succ_lt hi)))]
  have hdim : 2 ^ (d - i) = 2 * 2 ^ (d - (i + 1)) := by
    rw [← pow_succ', show d - (i + 1) + 1 = d - i by omega]
  exact snd_compProd_condKernel_isingCyclicGibbs_of_eq hdim
    ((isingHierarchy d).map i hi) (fun _ _ ↦ rfl)
    (isingLevelInterleave d i hi) (fun _ _ ↦ rfl)
    (isingCouplingSeq d J σ lam i) ν

/-- Recursive step of `backwardFrom` on `isingHierarchy d` for `i + 1 < d`, expressing the
level-`i` backward-disintegrated law as the interleaved composition product of the level-`i + 1`
law with the independent Bernoulli product kernel `isingOddCondKernel`. -/
theorem backwardFrom_isingHierarchy_of_lt (d : ℕ) [NeZero d] (J : ℝ) (σ : Fin d → ℝ) (lam : ℝ)
    (i : ℕ) (hi : i + 1 < d) :
    backwardFrom (isingHierarchy d) (fun x ↦ -J * isingCyclicSum (2 ^ d) x) σ lam i
        (Nat.lt_of_succ_lt hi) =
      (backwardFrom (isingHierarchy d) (fun x ↦ -J * isingCyclicSum (2 ^ d) x) σ lam (i + 1) hi
        ⊗ₘ isingOddCondKernel (2 ^ (d - (i + 1))) (isingCouplingSeq d J σ lam i)).map
          (isingLevelInterleave d i hi) := by
  have := instIsFiniteMeasureBackwardFrom (isingHierarchy d)
    (fun x ↦ -J * isingCyclicSum (2 ^ d) x) σ lam (i + 1) hi
  rw [backwardFrom_of_lt, backwardStep_isingHierarchy_eq d J σ lam i hi]

/-- **Hierarchical Gibbs variational optimality for the 1D cyclic Ising model**: for positive
weights `σ_k > 0` and any probability distribution `P` on `Fin (2 ^ d) → Bool`, the backward
disintegrated law `P_star := backwardDisintegratedLaw (isingHierarchy d) L σ lam` achieves the
exact hierarchical Gibbs variational equality. -/
theorem max_hierarchical_shannon_entropy_isingHierarchy (d : ℕ) [NeZero d] (J : ℝ)
    {σ : Fin d → ℝ} (hσ : ∀ k, 0 < σ k) (lam : ℝ)
    (P : Measure ((isingHierarchy d).space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure P] :
    let L : (isingHierarchy d).space ⟨0, NeZero.pos d⟩ → ℝ :=
      fun x ↦ -J * isingCyclicSum (2 ^ d) x
    let P_star := backwardDisintegratedLaw (isingHierarchy d) L σ lam
    hierEntropyReal (isingHierarchy d) σ P - lam * ∫ x, L x ∂P =
      (∑ i : Fin d, accumWeight σ i.1 i.2 *
          Real.log (forwardZ (isingHierarchy d) L σ lam i.1 i.2)) -
        hierKLDivReal (isingHierarchy d) σ P P_star :=
  (max_hierarchical_shannon_entropy (isingHierarchy d)
    (fun x ↦ -J * isingCyclicSum (2 ^ d) x) hσ lam
    (validRenormSchedule_isingHierarchy d _ σ lam) P
    (fun k ↦ by
      have : IsProbabilityMeasure ((isingHierarchy d).levelLaw P k.1 k.2) :=
        instIsProbabilityMeasureLevelLaw (isingHierarchy d) P k.1 k.2
      exact hasFiniteEntropy_count_of_fintype _)
    Integrable.of_finite).2

/-- Concrete non-vacuity benchmark on `d = 2` (`4` spins decimated to `2` spins) with `J = 1`,
unit hierarchical weights `σ = (1, 1)`, and `λ = 1`: verifies schedule validity, probability
normalization of the backward-disintegrated law, exact level-`0` and level-`1` cyclic Ising
Gibbs laws, and marginal consistency at level `1`. -/
theorem isingHierarchy_two_nonvacuous :
    let L : (isingHierarchy 2).space ⟨0, by omega⟩ → ℝ :=
      fun x ↦ -(1 : ℝ) * isingCyclicSum (2 ^ 2) x
    let σ : Fin 2 → ℝ := fun _ ↦ 1
    let P_star := backwardDisintegratedLaw (isingHierarchy 2) L σ 1
    ValidRenormSchedule (isingHierarchy 2) L σ 1 ∧
      IsProbabilityMeasure P_star ∧
      forwardDist (isingHierarchy 2) L σ 1 0 (by omega) = isingCyclicGibbs 4 1 ∧
      forwardDist (isingHierarchy 2) L σ 1 1 (by omega) =
        isingCyclicGibbs 2 ((1 / 4) * Real.log (Real.cosh 2)) ∧
      (isingHierarchy 2).levelLaw P_star 1 (by omega) =
        isingCyclicGibbs 2 ((1 / 4) * Real.log (Real.cosh 2)) := by
  intro L σ P_star
  have hsched : ValidRenormSchedule (isingHierarchy 2) L σ 1 :=
    validRenormSchedule_isingHierarchy 2 L σ 1
  have hσ : ∀ k : Fin 2, 0 < σ k := fun _ ↦ zero_lt_one
  have hf0 : forwardDist (isingHierarchy 2) L σ 1 0 (by omega) = isingCyclicGibbs 4 1 := by
    have hflow := ising_decimation_parameter_flow 2 1 σ 1 0 (by omega)
    have hθ0 : isingCouplingSeq 2 1 σ 1 0 = 1 := by
      simp [isingCouplingSeq_zero, σ]
    rw [hflow, hθ0]
    rfl
  have hf1 : forwardDist (isingHierarchy 2) L σ 1 1 (by omega) =
      isingCyclicGibbs 2 ((1 / 4) * Real.log (Real.cosh 2)) := by
    have hflow := ising_decimation_parameter_flow 2 1 σ 1 1 (by omega)
    have hθ1 : isingCouplingSeq 2 1 σ 1 1 = (1 / 4) * Real.log (Real.cosh 2) := by
      rw [isingCouplingSeq_succ_of_lt 2 1 σ 1 0 (by omega), isingCouplingSeq_zero,
        accumWeight_succ, accumWeight_zero]
      simp only [σ, div_one, mul_one]
      norm_num
    rw [hflow, hθ1]
    rfl
  have hlevel1 : (isingHierarchy 2).levelLaw P_star 1 (by omega) =
      isingCyclicGibbs 2 ((1 / 4) * Real.log (Real.cosh 2)) := by
    dsimp only [P_star]
    rw [levelLaw_backwardDisintegratedLaw (isingHierarchy 2) L hσ 1 hsched 1 (by omega)]
    change backwardFrom (isingHierarchy 2) L σ 1 (2 - 1)
      (Nat.sub_lt (NeZero.pos 2) zero_lt_one) = _
    rw [backwardFrom_last]
    exact hf1
  exact ⟨hsched,
    isProbabilityMeasure_backwardDisintegratedLaw (isingHierarchy 2) L hσ 1 hsched,
    hf0, hf1, hlevel1⟩

end ConditionalBernoulliFactorization

end Papers.arxiv_2509_01424

end
