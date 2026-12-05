module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Derrida, "Lecture notes on large
   deviations in non-equilibrium diffusive systems", arXiv:2505.15618,
   https://arxiv.org/abs/2505.15618v1, DOI: https://doi.org/10.21468/SciPostPhysLectNotes.106.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_15618/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Connected.Clopen
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Equilibrium Ensembles, Gaussian Thermostats, and Kramers Dynamics (`arXiv:2505.15618v1`)

Formalization of Sections 1.1 and 2.1–2.2 of Bernard Derrida, *Lecture notes on large deviations in
non-equilibrium diffusive systems* (`arXiv:2505.15618v1`, SciPost Phys. Lect. Notes 106 (2025),
DOI `10.21468/SciPostPhysLectNotes.106`, CC0 1.0) under standard Lean axioms:

1. **Gibbs canonical ensemble, classical gas, and lattice gas** (Section 1.1): Boltzmann weights
`gibbsWeight`, partition function `partitionFunction`,
   canonical equilibrium distribution `gibbsProb` (and `PMF` wrapper `gibbsPMF`), translation
   invariance and nonnegativity of `classicalGasEnergy`, and bounded-occupation lattice-gas
   equilibrium probabilities `latticeGasGibbsProb`.
2. **Deterministic Gaussian thermostats and Liouville pushforward** (Section 2.1,
   `\label{N1}`–`\label{N4}`): single-bath multiplier
   `gaussianThermostatMultiplier`, strict positivity of the bath velocity norm squared along the
   isokinetic manifold, instantaneous and global kinetic-energy conservation (both for arbitrary
   initial offsets and bootstrapped from the initial constraint without assuming global denominator
   nonvanishing), multi-bath pairwise-disjoint thermostat dynamics `multiBathThermostatForce`
   unifying off-bath Newton evolution and simultaneous multi-bath constraint conservation, and
   pushforward evolution `deterministicEvolution`.
3. **Stochastic Langevin / Kramers Fokker–Planck dynamics** (Section 2.2): multi-particle
Kramers operator `kramersOperator` and stationarity of the
   canonical Gibbs density at uniform temperature `T > 0` for general potentials and symmetric
   pairwise potentials.

## Main declarations

- Section 1.1: `gibbsWeight`, `partitionFunction`, `gibbsProb`, `gibbsPMF`, `classicalGasEnergy`,
  `classicalGasEnergy_translate`, `latticeGasGibbsProb`, `sum_latticeGasGibbsProb`.
- Section 2.1: `gaussianThermostatMultiplier`, `sum_sq_ne_zero_of_bathKinetic_eq_zero`,
  `hasDerivAt_bathKinetic_gaussianThermostat`, `bathKinetic_eq_of_gaussianThermostat`,
  `bathKinetic_eq_zero_of_init`, `multiBathThermostatForce`,
  `bathKinetic_eq_zero_of_multiBathGaussianThermostat`, `deterministicEvolution`,
  `deterministicEvolution_apply`, `integral_deterministicEvolution`,
  `isProbabilityMeasure_deterministicEvolution`.
- Section 2.2: `kramersOperator`, `kramersOperator_gibbsDensity_eq_zero`,
  `kramersOperator_pairPotential_gibbsDensity_eq_zero`.

## Source correspondence

- `main.tex` (`arXiv:2505.15618v1`) Sections 1.1 and 2.1–2.2
  (lines 157–309):
  - `\label{gibbs}`: `gibbsWeight`, `partitionFunction`, `gibbsProb`, `sum_gibbsProb`, `gibbsPMF`.
  - `\label{EE}` and lattice-gas remark (lines 170–188): `classicalGasEnergy`,
    `classicalGasEnergy_translate`, `latticeGasGibbsProb`, `sum_latticeGasGibbsProb`.
  - `\label{N1}`–`\label{N4}` and multi-bath remark (lines 218–245):
    `gaussianThermostatMultiplier`, `sum_sq_ne_zero_of_bathKinetic_eq_zero`,
    `hasDerivAt_bathKinetic_gaussianThermostat`, `bathKinetic_eq_zero_of_init`,
    `multiBathThermostatForce`, `multiBathThermostatForce_of_notMem`,
    `multiBathThermostatForce_of_mem`, `bathKinetic_eq_zero_of_multiBathGaussianThermostat`.
  - `\label{deterministic}` (lines 247–258): `deterministicEvolution`,
    `deterministicEvolution_apply`, `integral_deterministicEvolution`,
    `isProbabilityMeasure_deterministicEvolution`.
  - `\label{langevin}`, `\label{P-evo1}` (lines 263–299): `kramersOperator`,
    `kramersOperator_gibbsDensity_eq_zero`, `kramersOperator_pairPotential_gibbsDensity_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_15618

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

/-! ### Section 1.1: Gibbs Canonical Ensemble, Classical Gas, and Lattice Gas -/

section GibbsEnsemble

/-- Unnormalized Boltzmann weight `exp (-β * E c)` of a microscopic configuration `c`. -/
noncomputable def gibbsWeight {S : Type*} (E : S → ℝ) (β : ℝ) (c : S) : ℝ :=
  Real.exp (-β * E c)

/-- Definitional expansion of `gibbsWeight`. -/
theorem gibbsWeight_def {S : Type*} (E : S → ℝ) (β : ℝ) (c : S) :
    gibbsWeight E β c = Real.exp (-β * E c) := rfl

/-- Every Boltzmann weight is strictly positive. -/
theorem gibbsWeight_pos {S : Type*} (E : S → ℝ) (β : ℝ) (c : S) : 0 < gibbsWeight E β c :=
  Real.exp_pos (-β * E c)

/-- Every Boltzmann weight is nonzero. -/
theorem gibbsWeight_ne_zero {S : Type*} (E : S → ℝ) (β : ℝ) (c : S) : gibbsWeight E β c ≠ 0 :=
  (gibbsWeight_pos E β c).ne'

/-- Canonical partition function `Z(β) = ∑ c, exp (-β * E c)` on a finite state space `S`. -/
noncomputable def partitionFunction {S : Type*} [Fintype S] (E : S → ℝ) (β : ℝ) : ℝ :=
  ∑ c : S, gibbsWeight E β c

/-- Definitional expansion of `partitionFunction`. -/
theorem partitionFunction_def {S : Type*} [Fintype S] (E : S → ℝ) (β : ℝ) :
    partitionFunction E β = ∑ c : S, gibbsWeight E β c := rfl

/-- On any nonempty finite state space, the canonical partition function is strictly positive. -/
theorem partitionFunction_pos {S : Type*} [Fintype S] [Nonempty S] (E : S → ℝ) (β : ℝ) :
    0 < partitionFunction E β :=
  Finset.sum_pos (fun c _ ↦ gibbsWeight_pos E β c) Finset.univ_nonempty

/-- On any nonempty finite state space, the canonical partition function is nonzero. -/
theorem partitionFunction_ne_zero {S : Type*} [Fintype S] [Nonempty S] (E : S → ℝ) (β : ℝ) :
    partitionFunction E β ≠ 0 :=
  (partitionFunction_pos E β).ne'

/-- Canonical Gibbs equilibrium probability `exp (-β * E c) / Z(β)` on a finite state space. -/
noncomputable def gibbsProb {S : Type*} [Fintype S] (E : S → ℝ) (β : ℝ) (c : S) : ℝ :=
  gibbsWeight E β c / partitionFunction E β

/-- Definitional expansion of `gibbsProb`. -/
theorem gibbsProb_def {S : Type*} [Fintype S] (E : S → ℝ) (β : ℝ) (c : S) :
    gibbsProb E β c = gibbsWeight E β c / partitionFunction E β := rfl

/-- Every canonical Gibbs probability is nonnegative. -/
theorem gibbsProb_nonneg {S : Type*} [Fintype S] (E : S → ℝ) (β : ℝ) (c : S) :
    0 ≤ gibbsProb E β c :=
  div_nonneg (gibbsWeight_pos E β c).le
    (Finset.sum_nonneg fun c' _ ↦ (gibbsWeight_pos E β c').le)

/-- On any nonempty finite state space, every canonical Gibbs probability is strictly positive. -/
theorem gibbsProb_pos {S : Type*} [Fintype S] [Nonempty S] (E : S → ℝ) (β : ℝ) (c : S) :
    0 < gibbsProb E β c :=
  div_pos (gibbsWeight_pos E β c) (partitionFunction_pos E β)

/-- The canonical Gibbs probabilities sum to `1` over any nonempty finite state space. -/
theorem sum_gibbsProb {S : Type*} [Fintype S] [Nonempty S] (E : S → ℝ) (β : ℝ) :
    ∑ c : S, gibbsProb E β c = 1 := by
  simp_rw [gibbsProb_def, ← Finset.sum_div, ← partitionFunction_def]
  exact div_self (partitionFunction_ne_zero E β)

/-- The canonical Gibbs equilibrium distribution bundled as a `PMF S`. -/
noncomputable def gibbsPMF {S : Type*} [Fintype S] [Nonempty S] (E : S → ℝ) (β : ℝ) : PMF S :=
  PMF.ofFintype (fun c ↦ ENNReal.ofReal (gibbsProb E β c)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ gibbsProb_nonneg E β c),
      sum_gibbsProb, ENNReal.ofReal_one])

@[simp, grind =]
theorem gibbsPMF_apply_toReal {S : Type*} [Fintype S] [Nonempty S]
    (E : S → ℝ) (β : ℝ) (c : S) :
    (gibbsPMF E β c).toReal = gibbsProb E β c := by
  simp [gibbsPMF, gibbsProb_nonneg]

@[simp, grind =]
theorem coe_toNNReal_gibbsPMF {S : Type*} [Fintype S] [Nonempty S]
    (E : S → ℝ) (β : ℝ) (c : S) :
    ((gibbsPMF E β c).toNNReal : ℝ) = gibbsProb E β c := by
  have h1 : ((gibbsPMF E β c).toNNReal : ℝ) = (gibbsPMF E β c).toReal := rfl
  rw [h1, gibbsPMF_apply_toReal]

/-- Classical gas Hamiltonian of `N` particles of mass `m` in `d` dimensions with pairwise
interaction potential `V`: kinetic energy `∑ i, ‖p_i‖^2 / (2m)` plus pairwise potential
`∑_{i ≠ j} V(q_i - q_j)`. -/
noncomputable def classicalGasEnergy {N d : ℕ} (m : ℝ) (V : (Fin d → ℝ) → ℝ)
    (q p : Fin N → Fin d → ℝ) : ℝ :=
  (∑ i : Fin N, (∑ a : Fin d, (p i a) ^ 2) / (2 * m)) +
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, V (q i - q j)

/-- Definitional expansion of `classicalGasEnergy`. -/
theorem classicalGasEnergy_def {N d : ℕ} (m : ℝ) (V : (Fin d → ℝ) → ℝ)
    (q p : Fin N → Fin d → ℝ) :
    classicalGasEnergy m V q p =
      (∑ i : Fin N, (∑ a : Fin d, (p i a) ^ 2) / (2 * m)) +
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, V (q i - q j) :=
  rfl

/-- `classicalGasEnergy` is invariant under uniform spatial translations `q_i ↦ q_i + r`. -/
theorem classicalGasEnergy_translate {N d : ℕ} (m : ℝ) (V : (Fin d → ℝ) → ℝ)
    (q p : Fin N → Fin d → ℝ) (r : Fin d → ℝ) :
    classicalGasEnergy m V (fun i ↦ q i + r) p = classicalGasEnergy m V q p := by
  simp only [classicalGasEnergy_def, add_sub_add_right_eq_sub]

/-- `classicalGasEnergy` is nonnegative when `0 < m` and `V` is everywhere nonnegative. -/
theorem classicalGasEnergy_nonneg {N d : ℕ} {m : ℝ} (hm : 0 < m)
    {V : (Fin d → ℝ) → ℝ} (hV : ∀ x, 0 ≤ V x) (q p : Fin N → Fin d → ℝ) :
    0 ≤ classicalGasEnergy m V q p :=
  add_nonneg
    (Finset.sum_nonneg fun _ _ ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by linarith))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hV _)

/-- Equilibrium probability of a finite-capacity lattice gas on `L` sites with per-site particle
numbers `n : Fin L → Fin (K + 1)` and occupation-dependent energy `E : (Fin L → ℕ) → ℝ`. -/
noncomputable def latticeGasGibbsProb {L K : ℕ} (E : (Fin L → ℕ) → ℝ) (β : ℝ)
    (n : Fin L → Fin (K + 1)) : ℝ :=
  gibbsProb (fun c : Fin L → Fin (K + 1) ↦ E (fun i ↦ (c i : ℕ))) β n

/-- Definitional expansion of `latticeGasGibbsProb`. -/
theorem latticeGasGibbsProb_def {L K : ℕ} (E : (Fin L → ℕ) → ℝ) (β : ℝ)
    (n : Fin L → Fin (K + 1)) :
    latticeGasGibbsProb E β n =
      gibbsProb (fun c : Fin L → Fin (K + 1) ↦ E (fun i ↦ (c i : ℕ))) β n :=
  rfl

/-- Every lattice-gas equilibrium configuration probability is strictly positive. -/
theorem latticeGasGibbsProb_pos {L K : ℕ} (E : (Fin L → ℕ) → ℝ) (β : ℝ)
    (n : Fin L → Fin (K + 1)) : 0 < latticeGasGibbsProb E β n :=
  gibbsProb_pos _ β n

/-- Lattice-gas equilibrium probabilities sum to `1` over all occupation configurations. -/
theorem sum_latticeGasGibbsProb {L K : ℕ} (E : (Fin L → ℕ) → ℝ) (β : ℝ) :
    ∑ n : Fin L → Fin (K + 1), latticeGasGibbsProb E β n = 1 :=
  sum_gibbsProb _ β

end GibbsEnsemble

/-! ### Section 2.1: Deterministic Heat Baths — Gaussian Thermostats and Pushforward Flow -/

section GaussianThermostat

/-- Gaussian thermostat friction multiplier
`α(t) = (∑_{j ∈ C} v_j(t) F_j(t)) / (∑_{j ∈ C} v_j(t)^2)`. -/
noncomputable def gaussianThermostatMultiplier {ι : Type*} (F v : ι → ℝ → ℝ)
    (C : Finset ι) (t : ℝ) : ℝ :=
  (∑ j ∈ C, v j t * F j t) / (∑ j ∈ C, (v j t) ^ 2)

/-- Definitional expansion of `gaussianThermostatMultiplier`. -/
theorem gaussianThermostatMultiplier_def {ι : Type*} (F v : ι → ℝ → ℝ)
    (C : Finset ι) (t : ℝ) :
    gaussianThermostatMultiplier F v C t =
      (∑ j ∈ C, v j t * F j t) / (∑ j ∈ C, (v j t) ^ 2) :=
  rfl

/-- If a nonempty bath contact set `C` satisfies the kinetic energy constraint
`∑_{j ∈ C} (m v_j(t)^2 / 2 - kB * T / 2) = 0` with `0 < m` and `0 < kB * T`, then
`∑_{j ∈ C} v_j(t)^2 ≠ 0`. -/
theorem sum_sq_ne_zero_of_bathKinetic_eq_zero {ι : Type*} {m kB T : ℝ} {v : ι → ℝ → ℝ}
    {C : Finset ι} {t : ℝ} (hC : C.Nonempty) (hm : 0 < m) (hkT : 0 < kB * T)
    (hkin : ∑ j ∈ C, (m * (v j t) ^ 2 / 2 - kB * T / 2) = 0) :
    ∑ j ∈ C, (v j t) ^ 2 ≠ 0 := by
  have hsum : (m / 2) * ∑ j ∈ C, (v j t) ^ 2 = (C.card : ℝ) * (kB * T / 2) := by
    rw [Finset.sum_sub_distrib, sub_eq_zero, Finset.sum_const, nsmul_eq_mul] at hkin
    rw [Finset.mul_sum]
    convert hkin using 2 with j
    ring
  have hrhs : 0 < (C.card : ℝ) * (kB * T / 2) :=
    mul_pos (Nat.cast_pos.mpr hC.card_pos) (half_pos hkT)
  have hpos : 0 < ∑ j ∈ C, (v j t) ^ 2 := by nlinarith [half_pos hm]
  exact hpos.ne'

/-- Under the Gaussian thermostat dynamics `m v_j'(t) = F_j(t) - α(t) v_j(t)` on `j ∈ C` with
nonzero denominator `∑_{j ∈ C} v_j(t)^2 ≠ 0`, the time derivative of
`s ↦ ∑_{j ∈ C} (m v_j(s)^2 / 2 - kB * T / 2)` vanishes at `t`. -/
theorem hasDerivAt_bathKinetic_gaussianThermostat {ι : Type*} {m kB T : ℝ}
    (hm : m ≠ 0) {F v : ι → ℝ → ℝ} {C : Finset ι} {t : ℝ}
    (hdenom : ∑ j ∈ C, (v j t) ^ 2 ≠ 0)
    (hv : ∀ j ∈ C,
      HasDerivAt (v j) ((F j t - gaussianThermostatMultiplier F v C t * v j t) / m) t) :
    HasDerivAt (fun s ↦ ∑ j ∈ C, (m * (v j s) ^ 2 / 2 - kB * T / 2)) 0 t := by
  set α : ℝ := gaussianThermostatMultiplier F v C t
  have hterm : ∀ j ∈ C,
      HasDerivAt (fun s ↦ m * (v j s) ^ 2 / 2 - kB * T / 2)
        (v j t * F j t - α * (v j t) ^ 2) t := by
    intro j hj
    have hsub := (((hv j hj).pow 2).const_mul m).div_const 2 |>.sub
      (hasDerivAt_const t (kB * T / 2))
    refine hsub.congr_deriv ?_
    field_simp [hm]; ring
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [α, gaussianThermostatMultiplier_def]
  rw [div_mul_cancel₀ _ hdenom, sub_self]

/-- Global conservation of the bath kinetic energy offset along any trajectory satisfying the
Gaussian thermostat ODE everywhere on `ℝ` with nonvanishing bath velocity norm squared. -/
theorem bathKinetic_eq_of_gaussianThermostat {ι : Type*} {m kB T : ℝ}
    (hm : m ≠ 0) {F v : ι → ℝ → ℝ} {C : Finset ι}
    (hdenom : ∀ s : ℝ, ∑ j ∈ C, (v j s) ^ 2 ≠ 0)
    (hv : ∀ (s : ℝ) (j : ι), j ∈ C →
      HasDerivAt (v j) ((F j s - gaussianThermostatMultiplier F v C s * v j s) / m) s)
    (t : ℝ) :
    ∑ j ∈ C, (m * (v j t) ^ 2 / 2 - kB * T / 2) =
      ∑ j ∈ C, (m * (v j 0) ^ 2 / 2 - kB * T / 2) := by
  have hzero : ∀ s : ℝ,
      HasDerivAt (fun u ↦ ∑ j ∈ C, (m * (v j u) ^ 2 / 2 - kB * T / 2)) 0 s :=
    fun s ↦ hasDerivAt_bathKinetic_gaussianThermostat hm (hdenom s) (fun j hj ↦ hv s j hj)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hzero s).differentiableAt)
    (fun s ↦ (hzero s).deriv) t 0

/-- Starting from an initial condition satisfying `∑_{j ∈ C} (m v_j(0)^2 / 2 - kB * T / 2) = 0` on
a nonempty contact set `C` with `0 < m` and `0 < kB * T`, any global solution of the Gaussian
thermostat ODE maintains `∑_{j ∈ C} (m v_j(t)^2 / 2 - kB * T / 2) = 0` for all `t : ℝ` without
assuming nonvanishing of `∑_{j ∈ C} v_j(t)^2` a priori. -/
theorem bathKinetic_eq_zero_of_init {ι : Type*} {C : Finset ι} {m kB T : ℝ}
    (hC : C.Nonempty) (hm : 0 < m) (hkT : 0 < kB * T) {F v : ι → ℝ → ℝ}
    (hv : ∀ (s : ℝ) (j : ι), j ∈ C →
      HasDerivAt (v j) ((F j s - gaussianThermostatMultiplier F v C s * v j s) / m) s)
    (hinit : ∑ j ∈ C, (m * (v j 0) ^ 2 / 2 - kB * T / 2) = 0) (t : ℝ) :
    ∑ j ∈ C, (m * (v j t) ^ 2 / 2 - kB * T / 2) = 0 := by
  let K : ℝ → ℝ := fun s ↦ ∑ j ∈ C, (m * (v j s) ^ 2 / 2 - kB * T / 2)
  let D : ℝ → ℝ := fun s ↦ ∑ j ∈ C, (v j s) ^ 2
  have hK_cont : Continuous K :=
    continuous_iff_continuousAt.mpr fun s ↦
      (HasDerivAt.fun_sum fun j hj ↦
        (((hv s j hj).pow 2).const_mul m |>.div_const 2).sub_const (kB * T / 2)).continuousAt
  have hD_cont : Continuous D :=
    continuous_iff_continuousAt.mpr fun s ↦
      (HasDerivAt.fun_sum fun j hj ↦ (hv s j hj).pow 2).continuousAt
  let Z : Set ℝ := {s : ℝ | K s = 0}
  have hZ_closed : IsClosed Z := isClosed_eq hK_cont continuous_const
  have hZ_open : IsOpen Z := by
    rw [Metric.isOpen_iff]
    intro s₀ hs₀
    have hDs₀ : D s₀ ≠ 0 := sum_sq_ne_zero_of_bathKinetic_eq_zero hC hm hkT hs₀
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne.preimage hD_cont) s₀ hDs₀
    refine ⟨δ, hδ, fun s hs ↦ ?_⟩
    rw [Real.ball_eq_Ioo] at hs hball
    have hderiv : ∀ u ∈ Set.Ioo (s₀ - δ) (s₀ + δ), HasDerivAt K 0 u := fun u hu ↦
      hasDerivAt_bathKinetic_gaussianThermostat hm.ne' (hball hu) (fun j hj ↦ hv u j hj)
    have hs₀_mem : s₀ ∈ Set.Ioo (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hderiv u hu).deriv) hs hs₀_mem
    exact hconst.trans hs₀
  have hZ_univ : Z = Set.univ :=
    (isClopen_iff.mp ⟨hZ_closed, hZ_open⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, hinit⟩)
  exact Set.eq_univ_iff_forall.mp hZ_univ t

/-- Effective force on particle `i` in a system coupled to a family of Gaussian thermostats indexed
by `s : Finset B` with contact sets `C : B → Finset ι`: reduces to `F i t` off all baths and to
`F i t - α_b(t) v_i(t)` on bath `b`. -/
noncomputable def multiBathThermostatForce {B ι : Type*} [DecidableEq ι]
    (s : Finset B) (C : B → Finset ι) (F v : ι → ℝ → ℝ) (i : ι) (t : ℝ) : ℝ :=
  F i t - ∑ b ∈ s, if i ∈ C b then gaussianThermostatMultiplier F v (C b) t * v i t else 0

/-- Definitional expansion of `multiBathThermostatForce`. -/
theorem multiBathThermostatForce_def {B ι : Type*} [DecidableEq ι]
    (s : Finset B) (C : B → Finset ι) (F v : ι → ℝ → ℝ) (i : ι) (t : ℝ) :
    multiBathThermostatForce s C F v i t =
      F i t - ∑ b ∈ s, if i ∈ C b then gaussianThermostatMultiplier F v (C b) t * v i t else 0 :=
  rfl

/-- For any particle `i` outside all bath contact sets, `multiBathThermostatForce` reduces to the
Newtonian force `F i t`. -/
theorem multiBathThermostatForce_of_notMem {B ι : Type*} [DecidableEq ι]
    {s : Finset B} {C : B → Finset ι} (F v : ι → ℝ → ℝ) {i : ι}
    (hi : ∀ b ∈ s, i ∉ C b) (t : ℝ) :
    multiBathThermostatForce s C F v i t = F i t := by
  simp only [multiBathThermostatForce]
  rw [Finset.sum_eq_zero (fun b hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hi b hb)), sub_zero]

/-- When bath contact sets are pairwise disjoint on `s`, a particle `i ∈ C b` (`b ∈ s`) experiences
solely the thermostat multiplier of bath `b`. -/
theorem multiBathThermostatForce_of_mem {B ι : Type*} [DecidableEq ι]
    {s : Finset B} {C : B → Finset ι} (hdisj : (s : Set B).PairwiseDisjoint C)
    (F v : ι → ℝ → ℝ) {b : B} (hb : b ∈ s) {i : ι} (hi : i ∈ C b) (t : ℝ) :
    multiBathThermostatForce s C F v i t =
      F i t - gaussianThermostatMultiplier F v (C b) t * v i t := by
  classical
  simp only [multiBathThermostatForce]
  rw [Finset.sum_eq_single b]
  · simp [hi]
  · intro b' hb' hne
    exact ite_eq_right_iff.mpr fun h ↦
      absurd h (Finset.disjoint_left.mp (hdisj hb hb' hne.symm) hi)
  · intro hnot; exact absurd hb hnot

/-- **Simultaneous multi-bath Gaussian thermostat conservation**: for a finite family `s` of
pairwise-disjoint nonempty bath contact sets `C b` at temperatures `T b` with `0 < m` and
`0 < kB * T b`, if every particle evolves under `multiBathThermostatForce` and each bath satisfies
its kinetic constraint at `t = 0`, then every bath's kinetic constraint holds for all `t : ℝ`. -/
theorem bathKinetic_eq_zero_of_multiBathGaussianThermostat {B ι : Type*} [DecidableEq ι]
    {s : Finset B} {C : B → Finset ι} {m kB : ℝ} {T : B → ℝ} {F v : ι → ℝ → ℝ}
    (hdisj : (s : Set B).PairwiseDisjoint C)
    (hC : ∀ b ∈ s, (C b).Nonempty) (hm : 0 < m) (hkT : ∀ b ∈ s, 0 < kB * T b)
    (hv : ∀ (u : ℝ) (i : ι), HasDerivAt (v i) (multiBathThermostatForce s C F v i u / m) u)
    (hinit : ∀ b ∈ s, ∑ j ∈ C b, (m * (v j 0) ^ 2 / 2 - kB * T b / 2) = 0)
    {b : B} (hb : b ∈ s) (t : ℝ) :
    ∑ j ∈ C b, (m * (v j t) ^ 2 / 2 - kB * T b / 2) = 0 :=
  bathKinetic_eq_zero_of_init (hC b hb) hm (hkT b hb)
    (fun u j hj ↦ by
      simpa [multiBathThermostatForce_of_mem hdisj F v hb hj u] using hv u j)
    (hinit b hb) t

/-- Deterministic Liouville pushforward evolution `P_t = (Φ t)_* P₀` of an initial measure `P₀`
along a flow `Φ`. -/
noncomputable def deterministicEvolution {Ω : Type*} [MeasurableSpace Ω]
    (Φ : ℝ → Ω → Ω) (P₀ : Measure Ω) (t : ℝ) : Measure Ω :=
  P₀.map (Φ t)

/-- Definitional expansion of `deterministicEvolution`. -/
theorem deterministicEvolution_def {Ω : Type*} [MeasurableSpace Ω]
    (Φ : ℝ → Ω → Ω) (P₀ : Measure Ω) (t : ℝ) :
    deterministicEvolution Φ P₀ t = P₀.map (Φ t) :=
  rfl

/-- Under an `AEMeasurable` flow map `Φ t`, the evolved measure of a measurable set `A` equals the
initial measure of its preimage `(Φ t) ⁻¹' A`. -/
theorem deterministicEvolution_apply {Ω : Type*} [MeasurableSpace Ω]
    {Φ : ℝ → Ω → Ω} {P₀ : Measure Ω} {t : ℝ} (hΦ : AEMeasurable (Φ t) P₀)
    {A : Set Ω} (hA : MeasurableSet A) :
    deterministicEvolution Φ P₀ t A = P₀ (Φ t ⁻¹' A) :=
  Measure.map_apply_of_aemeasurable hΦ hA

/-- Expectation of an observable under `deterministicEvolution Φ P₀ t` pulls back along `Φ t` to
an integral against the initial distribution `P₀`. -/
theorem integral_deterministicEvolution {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → Ω → Ω} {P₀ : Measure Ω} {t : ℝ} (hΦ : AEMeasurable (Φ t) P₀)
    {g : Ω → E} (hg : AEStronglyMeasurable g (deterministicEvolution Φ P₀ t)) :
    ∫ ω, g ω ∂(deterministicEvolution Φ P₀ t) = ∫ ω₀, g (Φ t ω₀) ∂P₀ :=
  integral_map hΦ hg

/-- Pushforward evolution `deterministicEvolution Φ P₀ t` of a probability measure `P₀` is a
probability measure. -/
theorem isProbabilityMeasure_deterministicEvolution {Ω : Type*} [MeasurableSpace Ω]
    {Φ : ℝ → Ω → Ω} {P₀ : Measure Ω} [IsProbabilityMeasure P₀] (t : ℝ) :
    IsProbabilityMeasure (deterministicEvolution Φ P₀ t) := by
  rw [deterministicEvolution_def]
  infer_instance

end GaussianThermostat

/-! ### Section 2.2: Stochastic Heat Baths — Langevin / Kramers Operator -/

section KramersOperator

/-- Multi-particle Kramers / Langevin Fokker–Planck operator acting on a phase-space density
`P : (Fin N → ℝ) → (Fin N → ℝ) → ℝ`, evaluated at position `q` and velocity `v`. -/
noncomputable def kramersOperator {N : ℕ} (m kB : ℝ) (γ T : Fin N → ℝ)
    (F : Fin N → (Fin N → ℝ) → ℝ) (P : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (q v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N,
    (-(v i) * deriv (fun x ↦ P (Function.update q i x) v) (q i)
      + (γ i / m) * deriv (fun y ↦ y * P q (Function.update v i y)) (v i)
      - (F i q / m) * deriv (fun y ↦ P q (Function.update v i y)) (v i)
      + (γ i * kB * T i / m ^ 2) *
          deriv (fun y ↦ deriv (fun w ↦ P q (Function.update v i w)) y) (v i))

/-- Definitional expansion of `kramersOperator`. -/
theorem kramersOperator_def {N : ℕ} (m kB : ℝ) (γ T : Fin N → ℝ)
    (F : Fin N → (Fin N → ℝ) → ℝ) (P : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (q v : Fin N → ℝ) :
    kramersOperator m kB γ T F P q v =
      ∑ i : Fin N,
        (-(v i) * deriv (fun x ↦ P (Function.update q i x) v) (q i)
          + (γ i / m) * deriv (fun y ↦ y * P q (Function.update v i y)) (v i)
          - (F i q / m) * deriv (fun y ↦ P q (Function.update v i y)) (v i)
          + (γ i * kB * T i / m ^ 2) *
              deriv (fun y ↦ deriv (fun w ↦ P q (Function.update v i w)) y) (v i)) :=
  rfl

private lemma sum_update_sq_eq {N : ℕ} (m : ℝ) (v : Fin N → ℝ) (i : Fin N) (y : ℝ) :
    ∑ j : Fin N, m * (Function.update v i y j) ^ 2 / 2 =
      m * y ^ 2 / 2 + ∑ j ∈ Finset.univ.erase i, m * (v j) ^ 2 / 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **Stationarity of the canonical Gibbs density for Kramers dynamics**: when all heat baths
share a common temperature `T > 0`, `0 < m`, `0 < kB`, and `F` derives from a
coordinatewise-differentiable potential `U`, the canonical Gibbs density
`P q v = c * exp (-(kB * T)⁻¹ * (∑ i, m v_i^2 / 2 + U q))` annihilates `kramersOperator`. -/
theorem kramersOperator_gibbsDensity_eq_zero {N : ℕ} {m kB T : ℝ}
    (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T) (γ : Fin N → ℝ)
    (F : Fin N → (Fin N → ℝ) → ℝ) (U : (Fin N → ℝ) → ℝ)
    (hU : ∀ (q : Fin N → ℝ) (i : Fin N),
      DifferentiableAt ℝ (fun x ↦ U (Function.update q i x)) (q i))
    (hF : ∀ (i : Fin N) (q : Fin N → ℝ),
      F i q = -deriv (fun x ↦ U (Function.update q i x)) (q i))
    (c : ℝ) (q v : Fin N → ℝ) :
    kramersOperator m kB γ (fun _ ↦ T) F
      (fun q' v' ↦ c * Real.exp (-(kB * T)⁻¹ * (∑ i : Fin N, m * (v' i) ^ 2 / 2 + U q')))
      q v = 0 := by
  set β : ℝ := (kB * T)⁻¹
  let P : (Fin N → ℝ) → (Fin N → ℝ) → ℝ :=
    fun q' v' ↦ c * Real.exp (-β * (∑ i : Fin N, m * (v' i) ^ 2 / 2 + U q'))
  have hkBT : kB * T ≠ 0 := (mul_pos hkB hT).ne'
  rw [kramersOperator_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hd_q :
      HasDerivAt (fun x ↦ P (Function.update q i x) v)
        (-β * deriv (fun x ↦ U (Function.update q i x)) (q i) * P q v) (q i) := by
    have hconst := hasDerivAt_const (q i) (∑ j : Fin N, m * (v j) ^ 2 / 2)
    have harg :
        HasDerivAt (fun x ↦ -β * (∑ j : Fin N, m * (v j) ^ 2 / 2 + U (Function.update q i x)))
          (-β * deriv (fun x ↦ U (Function.update q i x)) (q i)) (q i) := by
      simpa using (hconst.add (hU q i).hasDerivAt).const_mul (-β)
    simpa [P, Function.update_eq_self, mul_comm, mul_left_comm, mul_assoc] using
      harg.exp.const_mul c
  have hd_v_all : ∀ y : ℝ,
      HasDerivAt (fun w ↦ P q (Function.update v i w))
        (-β * m * y * P q (Function.update v i y)) y := by
    intro y
    let Krest : ℝ := (∑ j ∈ Finset.univ.erase i, m * (v j) ^ 2 / 2) + U q
    have hfun : (fun w ↦ P q (Function.update v i w)) =
        fun w ↦ c * Real.exp (-β * (m * w ^ 2 / 2 + Krest)) := by
      funext w; simp only [P, sum_update_sq_eq, Krest, add_assoc]
    have hquad : HasDerivAt (fun w ↦ m * w ^ 2 / 2 + Krest) (m * y) y := by
      refine ((((hasDerivAt_pow 2 y).const_mul m).div_const 2).add
        (hasDerivAt_const y Krest)).congr_deriv ?_
      simp only [Nat.cast_ofNat]; ring
    have hexp' : HasDerivAt (fun w ↦ c * Real.exp (-β * (m * w ^ 2 / 2 + Krest)))
        (-β * m * y * (c * Real.exp (-β * (m * y ^ 2 / 2 + Krest)))) y :=
      ((hquad.const_mul (-β)).exp.const_mul c).congr_deriv (by ring)
    rw [hfun, congrFun hfun y]; exact hexp'
  have hd_v : HasDerivAt (fun y ↦ P q (Function.update v i y)) (-β * m * v i * P q v) (v i) := by
    simpa [Function.update_eq_self] using hd_v_all (v i)
  have hd_yv : HasDerivAt (fun y ↦ y * P q (Function.update v i y))
      ((1 - β * m * (v i) ^ 2) * P q v) (v i) := by
    refine ((hasDerivAt_id (v i)).mul hd_v).congr_deriv ?_
    simp only [id_eq, Function.update_eq_self]; ring
  have hd_vv : HasDerivAt (fun y ↦ deriv (fun w ↦ P q (Function.update v i w)) y)
      (-β * m * (1 - β * m * (v i) ^ 2) * P q v) (v i) := by
    have hderiv_fun : (fun y ↦ deriv (fun w ↦ P q (Function.update v i w)) y) =
        fun y ↦ (-β * m) * (y * P q (Function.update v i y)) := by
      funext y; rw [(hd_v_all y).deriv]; ring
    rw [hderiv_fun]
    exact (hd_yv.const_mul (-β * m)).congr_deriv (by ring)
  rw [hd_q.deriv, hd_v.deriv, hd_yv.deriv, hd_vv.deriv, hF i q]
  have hm0 : m ≠ 0 := hm.ne'
  have hβkBT : β * (kB * T) = 1 := inv_mul_cancel₀ hkBT
  have hterm1 : -(v i) * (-β * deriv (fun x ↦ U (Function.update q i x)) (q i) * P q v) -
      (-deriv (fun x ↦ U (Function.update q i x)) (q i) / m) * (-β * m * v i * P q v) = 0 := by
    field_simp [hm0]; ring
  have hcoef : γ i / m + (γ i * (kB * T) / m ^ 2) * (-β * m) = 0 := by
    have h1 : γ i * (kB * T) / m ^ 2 * (-β * m) = -(γ i / m) * (β * (kB * T)) := by
      field_simp [hm0]
    rw [h1, hβkBT, mul_one, add_neg_cancel]
  have hterm2 : (γ i / m) * ((1 - β * m * (v i) ^ 2) * P q v) +
      (γ i * kB * T / m ^ 2) * (-β * m * (1 - β * m * (v i) ^ 2) * P q v) = 0 := by
    calc (γ i / m) * ((1 - β * m * (v i) ^ 2) * P q v) +
          (γ i * kB * T / m ^ 2) * (-β * m * (1 - β * m * (v i) ^ 2) * P q v)
        = (γ i / m + (γ i * (kB * T) / m ^ 2) * (-β * m)) *
            ((1 - β * m * (v i) ^ 2) * P q v) := by ring
      _ = 0 := by rw [hcoef, zero_mul]
  linarith

private lemma hasDerivAt_half_sum_pairPotential {N : ℕ} {V : ℝ → ℝ}
    (hV_diff : Differentiable ℝ V) (hV_even : ∀ r, V (-r) = V r)
    (q : Fin N → ℝ) (i : Fin N) :
    HasDerivAt
      (fun x ↦ (1 / 2 : ℝ) *
        ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a,
          V (Function.update q i x a - Function.update q i x b))
      (∑ j ∈ Finset.univ.erase i, deriv V (q i - q j)) (q i) := by
  let C0 : ℝ := ∑ a ∈ Finset.univ.erase i,
    ∑ b ∈ (Finset.univ.erase a).erase i, V (q a - q b)
  have hsplit : (fun x ↦ (1 / 2 : ℝ) *
      ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a,
        V (Function.update q i x a - Function.update q i x b)) =
      fun x ↦ (∑ j ∈ Finset.univ.erase i, V (x - q j)) + (1 / 2 : ℝ) * C0 := by
    funext x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hself : ∑ b ∈ Finset.univ.erase i,
        V (Function.update q i x i - Function.update q i x b) =
        ∑ j ∈ Finset.univ.erase i, V (x - q j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hother : ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase a,
        V (Function.update q i x a - Function.update q i x b) =
        (∑ j ∈ Finset.univ.erase i, V (x - q j)) + C0 := by
      have ha_eq : ∀ a ∈ Finset.univ.erase i,
          ∑ b ∈ Finset.univ.erase a, V (Function.update q i x a - Function.update q i x b) =
            V (x - q a) + ∑ b ∈ (Finset.univ.erase a).erase i, V (q a - q b) := by
        intro a ha
        have hai : i ∈ Finset.univ.erase a :=
          Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase ha).symm, Finset.mem_univ i⟩
        rw [← Finset.add_sum_erase _ _ hai, Function.update_of_ne (Finset.ne_of_mem_erase ha),
          Function.update_self, ← hV_even (q a - x), neg_sub]
        congr 1
        exact Finset.sum_congr rfl fun b hb ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
      rw [Finset.sum_congr rfl ha_eq, Finset.sum_add_distrib]
    rw [hself, hother]; ring
  rw [hsplit]
  have hterm : ∀ j ∈ Finset.univ.erase i,
      HasDerivAt (fun x ↦ V (x - q j)) (deriv V (q i - q j)) (q i) := fun j _ ↦ by
    have hsub : HasDerivAt (fun x : ℝ ↦ x - q j) 1 (q i) :=
      ((hasDerivAt_id (q i)).sub (hasDerivAt_const (q i) (q j))).congr_deriv (sub_zero 1)
    have hcomp := HasDerivAt.comp (q i) (hV_diff (q i - q j)).hasDerivAt hsub
    simpa only [Function.comp_def, mul_one] using hcomp
  have hsum : HasDerivAt (fun x ↦ ∑ j ∈ Finset.univ.erase i, V (x - q j))
      (∑ j ∈ Finset.univ.erase i, deriv V (q i - q j)) (q i) :=
    HasDerivAt.fun_sum hterm
  exact (hsum.add_const ((1 / 2 : ℝ) * C0))

/-- Pair-potential specialization of `kramersOperator_gibbsDensity_eq_zero`: for an even
differentiable interaction potential `V : ℝ → ℝ` with pairwise force
`F_i(q) = -∑_{j ≠ i} V'(q_i - q_j)`, the canonical distribution with potential energy
`(1 / 2) ∑_{i ≠ j} V(q_i - q_j)` is stationary under `kramersOperator` at uniform temperature
`T > 0`. -/
theorem kramersOperator_pairPotential_gibbsDensity_eq_zero {N : ℕ} {m kB T : ℝ}
    (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T) (γ : Fin N → ℝ) {V : ℝ → ℝ}
    (hV_diff : Differentiable ℝ V) (hV_even : ∀ r, V (-r) = V r)
    (c : ℝ) (q v : Fin N → ℝ) :
    kramersOperator m kB γ (fun _ ↦ T)
      (fun i q' ↦ -∑ j ∈ Finset.univ.erase i, deriv V (q' i - q' j))
      (fun q' v' ↦ c * Real.exp (-(kB * T)⁻¹ *
        ((∑ i : Fin N, m * (v' i) ^ 2 / 2) +
          (1 / 2 : ℝ) * ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, V (q' a - q' b))))
      q v = 0 :=
  kramersOperator_gibbsDensity_eq_zero hm hkB hT γ _ _
    (fun q' i ↦ (hasDerivAt_half_sum_pairPotential hV_diff hV_even q' i).differentiableAt)
    (fun i q' ↦ by rw [(hasDerivAt_half_sum_pairPotential hV_diff hV_even q' i).deriv])
    c q v

end KramersOperator

end Papers.arxiv_2505_15618
