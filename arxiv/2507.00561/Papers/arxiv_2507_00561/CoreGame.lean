module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Neuman, Sturmius Tuschmann,
   "Stochastic Graphon Games with Interventions", arXiv:2507.00561,
   https://arxiv.org/abs/2507.00561. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00561.CoreKernelOp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import TauCeti.MeasureTheory.Constructions.UnitInterval

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Hilbert-Space Network Games, Graphon Games, Targeted Interventions, and Blockwise Regularity

This module develops the Hilbert-space framework for finite network games and continuum graphon
games on the unit interval $[0, 1]$ equipped with Lebesgue measure under standard Lean axioms:

1. The isometric (up to $N^{-1/2}$) step-function embedding `stepProfile` from
   $\mathrm{Fin}\;N \to H$ into $L^2([0, 1]; H)$, together with its linearity, inner-product,
   squared-norm, injectivity, and Bochner-integral composition formulas.
2. The finite network local aggregate `networkAggregate` and its exact correspondence
   `kernelVectorL2CLM_symmKernelOfSymmMatrix_stepProfile` with `kernelVectorL2CLM` of a
   symmetric-matrix step kernel.
3. Nash equilibria `IsNetworkNashEquilibrium` and `IsGraphonNashEquilibrium` and their exact
   step-profile equivalence `isNetworkNashEquilibrium_iff_stepProfile`.
4. Average social welfare (`networkWelfare`, `graphonWelfare`), its step-profile identity
   `graphonWelfare_stepProfile`, and quadratic-budget targeted intervention optimality
   (`IsOptimalNetworkIntervention`, `IsOptimalGraphonIntervention`).
5. Interval partitions of $[0, 1]$ (`IsIntervalPartition`), the boundary-crossing cell bound
   `IsIntervalPartition.ncard_crossingCells_le`, and blockwise Lipschitz regularity for kernels
   and profiles (`IsBlockwiseLipschitzKernel`, `IsBlockwiseLipschitzProfile`).
6. Non-degenerate two-player linear-quadratic game and piecewise-constant kernel witnesses.
-/

public section

noncomputable section

open MeasureTheory TauCeti.DenseGraphLimits TauCeti.unitInterval
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2507_00561

/-! ### Private cell-integration helpers -/

private theorem measurableSet_preimage_cellFin {N : ℕ} [NeZero N] (i : Fin N) :
    MeasurableSet (cellFin N ⁻¹' ({i} : Set (Fin N))) := by
  rw [preimage_cellFin_singleton]
  exact measurableSet_preimage_cellIdx N (i : ℕ)

private theorem volume_preimage_cellFin {N : ℕ} [NeZero N] (i : Fin N) :
    (volume : Measure unitInterval) (cellFin N ⁻¹' ({i} : Set (Fin N))) = (N : ℝ≥0∞)⁻¹ := by
  rw [preimage_cellFin_singleton]
  exact volume_preimage_cellIdx i.isLt

private theorem volume_real_preimage_cellFin_singleton {N : ℕ} [NeZero N] (i : Fin N) :
    (volume : Measure unitInterval).real (cellFin N ⁻¹' ({i} : Set (Fin N))) = (N : ℝ)⁻¹ := by
  rw [Measure.real, volume_preimage_cellFin, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private theorem comp_cellFin_eq_sum_indicator {E : Type*} [AddCommMonoid E]
    {N : ℕ} [NeZero N] (g : Fin N → E) (x : unitInterval) :
    g (cellFin N x) =
      ∑ i : Fin N, (cellFin N ⁻¹' ({i} : Set (Fin N))).indicator (fun _ ↦ g i) x := by
  classical
  rw [Finset.sum_eq_single (cellFin N x)]
  · simp [Set.indicator_of_mem]
  · intro i _ hi
    exact Set.indicator_of_notMem (fun hx ↦ hi (Eq.symm hx)) _
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem stronglyMeasurable_comp_cellFin {E : Type*} [NormedAddCommGroup E]
    {N : ℕ} [NeZero N] (g : Fin N → E) :
    StronglyMeasurable (fun x : unitInterval ↦ g (cellFin N x)) := by
  have hEq :
      (fun x : unitInterval ↦ g (cellFin N x)) =
        fun x ↦ ∑ i : Fin N, (cellFin N ⁻¹' ({i} : Set (Fin N))).indicator (fun _ ↦ g i) x :=
    funext (comp_cellFin_eq_sum_indicator g)
  rw [hEq]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (stronglyMeasurable_const (b := g i)).indicator (measurableSet_preimage_cellFin (N := N) i)

private theorem memLp_comp_cellFin {E : Type*} [NormedAddCommGroup E]
    {N : ℕ} [NeZero N] (g : Fin N → E) :
    MemLp (fun x : unitInterval ↦ g (cellFin N x)) 2 (volume : Measure unitInterval) := by
  refine MemLp.of_bound (stronglyMeasurable_comp_cellFin g).aestronglyMeasurable
    (∑ i : Fin N, ‖g i‖) (Filter.Eventually.of_forall fun x ↦ ?_)
  exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (g i)) (Finset.mem_univ (cellFin N x))

private theorem integral_comp_cellFin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {N : ℕ} [NeZero N] (g : Fin N → E) :
    ∫ x : unitInterval, g (cellFin N x) ∂volume = (N : ℝ)⁻¹ • ∑ i : Fin N, g i := by
  have hEq :
      (fun x : unitInterval ↦ g (cellFin N x)) =
        fun x ↦ ∑ i : Fin N, (cellFin N ⁻¹' ({i} : Set (Fin N))).indicator (fun _ ↦ g i) x :=
    funext (comp_cellFin_eq_sum_indicator g)
  rw [hEq, integral_finsetSum]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator_const _ (measurableSet_preimage_cellFin (N := N) i),
      volume_real_preimage_cellFin_singleton]
  · intro i _
    exact (integrable_const (g i)).indicator (measurableSet_preimage_cellFin (N := N) i)

private theorem ae_comp_cellFin_iff {N : ℕ} [NeZero N] {P : Fin N → Prop} :
    (∀ᵐ x : unitInterval ∂volume, P (cellFin N x)) ↔ ∀ i : Fin N, P i := by
  constructor
  · intro h i
    have hvol : (volume : Measure unitInterval) (cellFin N ⁻¹' ({i} : Set (Fin N))) ≠ 0 := by
      rw [volume_preimage_cellFin]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top N)
    by_contra hPi
    have hsub : cellFin N ⁻¹' ({i} : Set (Fin N)) ⊆ {x : unitInterval | ¬ P (cellFin N x)} := by
      intro x hx
      have hx' : cellFin N x = i := hx
      simpa [hx'] using hPi
    have hle : (volume : Measure unitInterval) (cellFin N ⁻¹' ({i} : Set (Fin N))) ≤ 0 := by
      calc
        (volume : Measure unitInterval) (cellFin N ⁻¹' ({i} : Set (Fin N)))
            ≤ (volume : Measure unitInterval) {x : unitInterval | ¬ P (cellFin N x)} :=
          measure_mono hsub
        _ = 0 := ae_iff.mp h
    exact hvol (le_antisymm hle bot_le)
  · intro h
    exact Filter.Eventually.of_forall fun x ↦ h (cellFin N x)

/-! ### 1. Step-function profile embedding -/

section StepProfile

variable {H : Type*} [NormedAddCommGroup H]

/-- Embed a finite-player action or type profile `a : Fin N → H` as a piecewise-constant element
of $L^2([0, 1]; H)$ taking the value `a i` on the $i$-th uniform cell of $[0, 1]$. -/
def stepProfile {N : ℕ} [NeZero N] (a : Fin N → H) :
    Lp H 2 (volume : Measure unitInterval) :=
  (memLp_comp_cellFin a).toLp (fun x : unitInterval ↦ a (cellFin N x))

/-- Almost everywhere on $[0, 1]$, `stepProfile a` evaluates to `a (cellFin N x)`. -/
theorem coeFn_stepProfile {N : ℕ} [NeZero N] (a : Fin N → H) :
    (stepProfile a : unitInterval → H) =ᵐ[volume] fun x ↦ a (cellFin N x) :=
  (memLp_comp_cellFin a).coeFn_toLp

/-- Embedding the zero profile produces the zero element of $L^2([0, 1]; H)$. -/
@[simp]
theorem stepProfile_zero {N : ℕ} [NeZero N] :
    stepProfile (0 : Fin N → H) = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_stepProfile (0 : Fin N → H),
    Lp.coeFn_zero H 2 (volume : Measure unitInterval)] with x hx h0
  rw [hx, h0]
  rfl

/-- Embedding respects pointwise negation. -/
@[simp]
theorem stepProfile_neg {N : ℕ} [NeZero N] (a : Fin N → H) :
    stepProfile (-a) = -stepProfile a := by
  apply Lp.ext
  filter_upwards [coeFn_stepProfile (-a), coeFn_stepProfile a, Lp.coeFn_neg (stepProfile a)]
    with x hneg ha hlp
  rw [hneg, hlp, Pi.neg_apply, Pi.neg_apply, ha]

/-- Embedding respects pointwise addition. -/
theorem stepProfile_add {N : ℕ} [NeZero N] (a b : Fin N → H) :
    stepProfile (a + b) = stepProfile a + stepProfile b := by
  apply Lp.ext
  filter_upwards [coeFn_stepProfile (a + b), coeFn_stepProfile a, coeFn_stepProfile b,
    Lp.coeFn_add (stepProfile a) (stepProfile b)] with x hab ha hb hlp
  rw [hab, hlp, Pi.add_apply, Pi.add_apply, ha, hb]

/-- Embedding respects pointwise subtraction. -/
theorem stepProfile_sub {N : ℕ} [NeZero N] (a b : Fin N → H) :
    stepProfile (a - b) = stepProfile a - stepProfile b := by
  apply Lp.ext
  filter_upwards [coeFn_stepProfile (a - b), coeFn_stepProfile a, coeFn_stepProfile b,
    Lp.coeFn_sub (stepProfile a) (stepProfile b)] with x hab ha hb hlp
  rw [hab, hlp, Pi.sub_apply, Pi.sub_apply, ha, hb]

/-- Embedding respects scalar multiplication by reals. -/
theorem stepProfile_smul [NormedSpace ℝ H] {N : ℕ} [NeZero N] (c : ℝ) (a : Fin N → H) :
    stepProfile (c • a) = c • stepProfile a := by
  apply Lp.ext
  filter_upwards [coeFn_stepProfile (c • a), coeFn_stepProfile a,
    Lp.coeFn_smul c (stepProfile a)] with x hca ha hlp
  rw [hca, hlp, Pi.smul_apply, Pi.smul_apply, ha]

/-- Integrating any real-valued function composed with `stepProfile a` recovers the uniform
average over the $N$ players. -/
theorem integral_comp_stepProfile {N : ℕ} [NeZero N] (f : H → ℝ) (a : Fin N → H) :
    ∫ x : unitInterval, f (stepProfile a x) ∂volume = (N : ℝ)⁻¹ * ∑ i : Fin N, f (a i) := by
  have hcongr : (fun x : unitInterval ↦ f (stepProfile a x)) =ᵐ[volume]
      fun x ↦ f (a (cellFin N x)) := by
    filter_upwards [coeFn_stepProfile a] with x hx
    rw [hx]
  rw [integral_congr_ae hcongr, integral_comp_cellFin (fun i ↦ f (a i)), smul_eq_mul]

/-- The $L^2$ inner product of two embedded step profiles equals the uniform average of playerwise
inner products. -/
theorem inner_stepProfile [InnerProductSpace ℝ H] {N : ℕ} [NeZero N] (a b : Fin N → H) :
    ⟪stepProfile a, stepProfile b⟫_ℝ = (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪a i, b i⟫_ℝ := by
  rw [L2.inner_def]
  have hcongr : (fun x : unitInterval ↦ ⟪stepProfile a x, stepProfile b x⟫_ℝ) =ᵐ[volume]
      fun x ↦ ⟪a (cellFin N x), b (cellFin N x)⟫_ℝ := by
    filter_upwards [coeFn_stepProfile a, coeFn_stepProfile b] with x ha hb
    rw [ha, hb]
  rw [integral_congr_ae hcongr, integral_comp_cellFin (fun i ↦ ⟪a i, b i⟫_ℝ), smul_eq_mul]

/-- The squared $L^2$ norm of an embedded step profile equals the uniform average of squared
player norms. -/
theorem norm_stepProfile_sq [InnerProductSpace ℝ H] {N : ℕ} [NeZero N] (a : Fin N → H) :
    ‖stepProfile a‖ ^ 2 = (N : ℝ)⁻¹ * ∑ i : Fin N, ‖a i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_stepProfile]
  simp_rw [real_inner_self_eq_norm_sq]

/-- The step-function profile embedding is injective. -/
theorem stepProfile_injective {N : ℕ} [NeZero N] :
    Function.Injective (stepProfile (H := H) (N := N)) := by
  intro a b hab
  have hae : ∀ᵐ x : unitInterval ∂volume, a (cellFin N x) = b (cellFin N x) := by
    filter_upwards [coeFn_stepProfile a, coeFn_stepProfile b] with x ha hb
    rw [← ha, hab, hb]
  exact funext (ae_comp_cellFin_iff.mp hae)

end StepProfile

/-! ### 2. Network local aggregate and step-kernel operator correspondence -/

section NetworkAggregate

/-- The local network aggregate seen by player `i` under interaction matrix `G` and action profile
`a`: the $N^{-1}$-scaled weighted sum of neighbors' actions. -/
def networkAggregate {H : Type*} [AddCommMonoid H] [Module ℝ H] {N : ℕ}
    (G : Matrix (Fin N) (Fin N) ℝ) (a : Fin N → H) (i : Fin N) : H :=
  ((N : ℝ)⁻¹) • ∑ j : Fin N, G i j • a j

/-- Unapplied definitional formula for `networkAggregate`. -/
theorem networkAggregate_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {N : ℕ}
    (G : Matrix (Fin N) (Fin N) ℝ) (a : Fin N → H) :
    networkAggregate G a = fun i ↦ ((N : ℝ)⁻¹) • ∑ j : Fin N, G i j • a j := by
  rfl

/-- Evaluation formula for `networkAggregate` at player `i`. -/
@[simp]
theorem networkAggregate_apply {H : Type*} [AddCommMonoid H] [Module ℝ H] {N : ℕ}
    (G : Matrix (Fin N) (Fin N) ℝ) (a : Fin N → H) (i : Fin N) :
    networkAggregate G a i = ((N : ℝ)⁻¹) • ∑ j : Fin N, G i j • a j := by
  rfl

/-- Applying the Bochner graphon integral operator of a symmetric-matrix step kernel to a step
profile yields the step profile of the finite network aggregate. -/
theorem kernelVectorL2CLM_symmKernelOfSymmMatrix_stepProfile {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {N : ℕ} [NeZero N]
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm) (a : Fin N → H) :
    kernelVectorL2CLM H (symmKernelOfSymmMatrix G hG) (stepProfile a) =
      stepProfile (networkAggregate G a) := by
  apply Lp.ext
  filter_upwards [coeFn_kernelVectorL2CLM (symmKernelOfSymmMatrix G hG) (stepProfile a),
    coeFn_stepProfile (networkAggregate G a)] with x hx hstep
  rw [hx, hstep, networkAggregate_apply]
  have hcongr :
      (fun y : unitInterval ↦ symmKernelOfSymmMatrix G hG x y • stepProfile a y) =ᵐ[volume]
        fun y ↦ G (cellFin N x) (cellFin N y) • a (cellFin N y) := by
    filter_upwards [coeFn_stepProfile a] with y hy
    rw [symmKernelOfSymmMatrix_apply, hy]
  rw [integral_congr_ae hcongr]
  exact integral_comp_cellFin (fun j ↦ G (cellFin N x) j • a j)

end NetworkAggregate

/-! ### 3. Nash equilibria of network games and graphon games -/

section NashEquilibrium

/-- A profile `a : Fin N → H` is a Nash equilibrium of the $N$-player network game with action
sets `S`, payoff `U`, player types `θ`, and interaction matrix `G` if every player chooses a
feasible action maximizing `U · (networkAggregate G a i) (θ i)` over `S i`. -/
def IsNetworkNashEquilibrium {H : Type*} [AddCommMonoid H] [Module ℝ H] {N : ℕ}
    (S : Fin N → Set H) (U : H → H → H → ℝ) (θ : Fin N → H)
    (G : Matrix (Fin N) (Fin N) ℝ) (a : Fin N → H) : Prop :=
  (∀ i, a i ∈ S i) ∧ ∀ i, IsMaxOn (fun b ↦ U b (networkAggregate G a i) (θ i)) (S i) (a i)

/-- Unapplied definitional formula for `IsNetworkNashEquilibrium`. -/
theorem isNetworkNashEquilibrium_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {N : ℕ}
    (S : Fin N → Set H) (U : H → H → H → ℝ) (θ : Fin N → H)
    (G : Matrix (Fin N) (Fin N) ℝ) :
    IsNetworkNashEquilibrium S U θ G = fun a ↦
      (∀ i, a i ∈ S i) ∧
        ∀ i, IsMaxOn (fun b ↦ U b (networkAggregate G a i) (θ i)) (S i) (a i) := by
  rfl

/-- Characterization of `IsNetworkNashEquilibrium`. -/
@[simp]
theorem isNetworkNashEquilibrium_iff {H : Type*} [AddCommMonoid H] [Module ℝ H] {N : ℕ}
    (S : Fin N → Set H) (U : H → H → H → ℝ) (θ : Fin N → H)
    (G : Matrix (Fin N) (Fin N) ℝ) (a : Fin N → H) :
    IsNetworkNashEquilibrium S U θ G a ↔
      (∀ i, a i ∈ S i) ∧
        ∀ i, IsMaxOn (fun b ↦ U b (networkAggregate G a i) (θ i)) (S i) (a i) := by
  rfl

/-- A profile `a ∈ L^2([0, 1]; H)` is a Nash equilibrium of the graphon game with action sets
`S`, payoff `U`, type profile `θ`, and symmetric kernel `K` if almost every player `x ∈ [0, 1]`
plays a feasible action maximizing `U · ((T_K a)(x)) (θ(x))` over `S x`. -/
def IsGraphonNashEquilibrium {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : unitInterval → Set H) (U : H → H → H → ℝ)
    (θ : Lp H 2 (volume : Measure unitInterval))
    (K : SymmKernel unitInterval (volume : Measure unitInterval))
    (a : Lp H 2 (volume : Measure unitInterval)) : Prop :=
  (∀ᵐ x ∂volume, a x ∈ S x) ∧
    ∀ᵐ x ∂volume, IsMaxOn (fun b ↦ U b (kernelVectorL2CLM H K a x) (θ x)) (S x) (a x)

/-- Unapplied definitional formula for `IsGraphonNashEquilibrium`. -/
theorem isGraphonNashEquilibrium_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : unitInterval → Set H) (U : H → H → H → ℝ)
    (θ : Lp H 2 (volume : Measure unitInterval))
    (K : SymmKernel unitInterval (volume : Measure unitInterval)) :
    IsGraphonNashEquilibrium S U θ K = fun a ↦
      (∀ᵐ x ∂volume, a x ∈ S x) ∧
        ∀ᵐ x ∂volume, IsMaxOn (fun b ↦ U b (kernelVectorL2CLM H K a x) (θ x)) (S x) (a x) := by
  rfl

/-- Characterization of `IsGraphonNashEquilibrium`. -/
@[simp]
theorem isGraphonNashEquilibrium_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : unitInterval → Set H) (U : H → H → H → ℝ)
    (θ : Lp H 2 (volume : Measure unitInterval))
    (K : SymmKernel unitInterval (volume : Measure unitInterval))
    (a : Lp H 2 (volume : Measure unitInterval)) :
    IsGraphonNashEquilibrium S U θ K a ↔
      (∀ᵐ x ∂volume, a x ∈ S x) ∧
        ∀ᵐ x ∂volume, IsMaxOn (fun b ↦ U b (kernelVectorL2CLM H K a x) (θ x)) (S x) (a x) := by
  rfl

/-- Exact finite-to-continuum Nash equilibrium correspondence: a profile `a` is a Nash equilibrium
of the $N$-player network game with symmetric matrix `G` if and only if `stepProfile a` is a Nash
equilibrium of the induced step-kernel graphon game. -/
theorem isNetworkNashEquilibrium_iff_stepProfile {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {N : ℕ} [NeZero N]
    (S : Fin N → Set H) (U : H → H → H → ℝ) (θ : Fin N → H)
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm) (a : Fin N → H) :
    IsNetworkNashEquilibrium S U θ G a ↔
      IsGraphonNashEquilibrium (fun x ↦ S (cellFin N x)) U (stepProfile θ)
        (symmKernelOfSymmMatrix G hG) (stepProfile a) := by
  rw [isNetworkNashEquilibrium_iff, isGraphonNashEquilibrium_iff,
    kernelVectorL2CLM_symmKernelOfSymmMatrix_stepProfile G hG a]
  have hmem : (∀ᵐ x ∂volume, stepProfile a x ∈ S (cellFin N x)) ↔
      ∀ᵐ x ∂volume, a (cellFin N x) ∈ S (cellFin N x) := by
    refine Filter.eventually_congr ?_
    filter_upwards [coeFn_stepProfile a] with x hx
    rw [hx]
  have hmax :
      (∀ᵐ x ∂volume, IsMaxOn (fun b ↦ U b (stepProfile (networkAggregate G a) x)
        (stepProfile θ x)) (S (cellFin N x)) (stepProfile a x)) ↔
      ∀ᵐ x ∂volume, IsMaxOn (fun b ↦ U b (networkAggregate G a (cellFin N x))
        (θ (cellFin N x))) (S (cellFin N x)) (a (cellFin N x)) := by
    refine Filter.eventually_congr ?_
    filter_upwards [coeFn_stepProfile a, coeFn_stepProfile (networkAggregate G a),
      coeFn_stepProfile θ] with x ha hz hθ
    rw [ha, hz, hθ]
  rw [hmem, hmax,
    ae_comp_cellFin_iff (P := fun i ↦ a i ∈ S i),
    ae_comp_cellFin_iff (P := fun i ↦
      IsMaxOn (fun b ↦ U b (networkAggregate G a i) (θ i)) (S i) (a i))]

end NashEquilibrium

/-! ### 4. Social welfare and optimal targeted interventions -/

section WelfareAndIntervention

/-- Average social welfare of an $N$-player network game at profile `a`. -/
def networkWelfare {H : Type*} [AddCommMonoid H] [Module ℝ H] {N : ℕ}
    (U : H → H → H → ℝ) (G : Matrix (Fin N) (Fin N) ℝ)
    (θ : Fin N → H) (a : Fin N → H) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, U (a i) (networkAggregate G a i) (θ i)

/-- Definitional formula for `networkWelfare`. -/
theorem networkWelfare_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {N : ℕ}
    (U : H → H → H → ℝ) (G : Matrix (Fin N) (Fin N) ℝ)
    (θ : Fin N → H) (a : Fin N → H) :
    networkWelfare U G θ a =
      (N : ℝ)⁻¹ * ∑ i : Fin N, U (a i) (networkAggregate G a i) (θ i) := by
  rfl

/-- Continuum social welfare of a graphon game at profile `a ∈ L^2([0, 1]; H)`. -/
def graphonWelfare {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H → H → H → ℝ)
    (K : SymmKernel unitInterval (volume : Measure unitInterval))
    (θ a : Lp H 2 (volume : Measure unitInterval)) : ℝ :=
  ∫ x : unitInterval, U (a x) (kernelVectorL2CLM H K a x) (θ x) ∂volume

/-- Definitional formula for `graphonWelfare`. -/
theorem graphonWelfare_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H → H → H → ℝ)
    (K : SymmKernel unitInterval (volume : Measure unitInterval))
    (θ a : Lp H 2 (volume : Measure unitInterval)) :
    graphonWelfare U K θ a =
      ∫ x : unitInterval, U (a x) (kernelVectorL2CLM H K a x) (θ x) ∂volume := by
  rfl

/-- The continuum welfare of a step profile under a symmetric-matrix step kernel equals the
average network welfare. -/
theorem graphonWelfare_stepProfile {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {N : ℕ} [NeZero N] (U : H → H → H → ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm) (θ a : Fin N → H) :
    graphonWelfare U (symmKernelOfSymmMatrix G hG) (stepProfile θ) (stepProfile a) =
      networkWelfare U G θ a := by
  rw [graphonWelfare_def, networkWelfare_def,
    kernelVectorL2CLM_symmKernelOfSymmMatrix_stepProfile G hG a]
  have hcongr :
      (fun x : unitInterval ↦ U (stepProfile a x) (stepProfile (networkAggregate G a) x)
        (stepProfile θ x)) =ᵐ[volume]
      fun x ↦ U (a (cellFin N x)) (networkAggregate G a (cellFin N x)) (θ (cellFin N x)) := by
    filter_upwards [coeFn_stepProfile a, coeFn_stepProfile (networkAggregate G a),
      coeFn_stepProfile θ] with x ha hz hθ
    rw [ha, hz, hθ]
  rw [integral_congr_ae hcongr,
    integral_comp_cellFin (fun i ↦ U (a i) (networkAggregate G a i) (θ i)), smul_eq_mul]

/-- A type perturbation `θBar : Fin N → H` is an optimal targeted intervention in the $N$-player
network game under quadratic budget `C_B` if it satisfies the budget bound and attains a Nash
equilibrium whose welfare dominates every equilibrium attainable under any budget-feasible
perturbation `θHat`. -/
def IsOptimalNetworkIntervention {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {N : ℕ}
    (S : Fin N → Set H) (U : H → H → H → ℝ) (θ : Fin N → H)
    (G : Matrix (Fin N) (Fin N) ℝ) (C_B : ℝ) (θBar : Fin N → H) : Prop :=
  (N : ℝ)⁻¹ * ∑ i, ‖θBar i‖ ^ 2 ≤ C_B ∧
    ∃ aBar, IsNetworkNashEquilibrium S U (θ + θBar) G aBar ∧
      ∀ θHat : Fin N → H, (N : ℝ)⁻¹ * ∑ i, ‖θHat i‖ ^ 2 ≤ C_B →
        ∀ aHat, IsNetworkNashEquilibrium S U (θ + θHat) G aHat →
          networkWelfare U G (θ + θHat) aHat ≤ networkWelfare U G (θ + θBar) aBar

/-- Unapplied definitional formula for `IsOptimalNetworkIntervention`. -/
theorem isOptimalNetworkIntervention_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} (S : Fin N → Set H) (U : H → H → H → ℝ) (θ : Fin N → H)
    (G : Matrix (Fin N) (Fin N) ℝ) (C_B : ℝ) :
    IsOptimalNetworkIntervention S U θ G C_B = fun θBar ↦
      (N : ℝ)⁻¹ * ∑ i, ‖θBar i‖ ^ 2 ≤ C_B ∧
        ∃ aBar, IsNetworkNashEquilibrium S U (θ + θBar) G aBar ∧
          ∀ θHat : Fin N → H, (N : ℝ)⁻¹ * ∑ i, ‖θHat i‖ ^ 2 ≤ C_B →
            ∀ aHat, IsNetworkNashEquilibrium S U (θ + θHat) G aHat →
              networkWelfare U G (θ + θHat) aHat ≤ networkWelfare U G (θ + θBar) aBar := by
  rfl

/-- Characterization of `IsOptimalNetworkIntervention`. -/
@[simp]
theorem isOptimalNetworkIntervention_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} (S : Fin N → Set H) (U : H → H → H → ℝ) (θ : Fin N → H)
    (G : Matrix (Fin N) (Fin N) ℝ) (C_B : ℝ) (θBar : Fin N → H) :
    IsOptimalNetworkIntervention S U θ G C_B θBar ↔
      (N : ℝ)⁻¹ * ∑ i, ‖θBar i‖ ^ 2 ≤ C_B ∧
        ∃ aBar, IsNetworkNashEquilibrium S U (θ + θBar) G aBar ∧
          ∀ θHat : Fin N → H, (N : ℝ)⁻¹ * ∑ i, ‖θHat i‖ ^ 2 ≤ C_B →
            ∀ aHat, IsNetworkNashEquilibrium S U (θ + θHat) G aHat →
              networkWelfare U G (θ + θHat) aHat ≤ networkWelfare U G (θ + θBar) aBar := by
  rfl

/-- A type perturbation `θBar ∈ L^2([0, 1]; H)` is an optimal targeted intervention in the
graphon game under quadratic budget `C_B` if `‖θBar‖ ^ 2 ≤ C_B` and it attains a graphon Nash
equilibrium whose welfare dominates every equilibrium attainable under any budget-feasible
perturbation `θHat`. -/
def IsOptimalGraphonIntervention {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : unitInterval → Set H) (U : H → H → H → ℝ)
    (θ : Lp H 2 (volume : Measure unitInterval))
    (K : SymmKernel unitInterval (volume : Measure unitInterval))
    (C_B : ℝ) (θBar : Lp H 2 (volume : Measure unitInterval)) : Prop :=
  ‖θBar‖ ^ 2 ≤ C_B ∧
    ∃ aBar, IsGraphonNashEquilibrium S U (θ + θBar) K aBar ∧
      ∀ θHat : Lp H 2 (volume : Measure unitInterval), ‖θHat‖ ^ 2 ≤ C_B →
        ∀ aHat, IsGraphonNashEquilibrium S U (θ + θHat) K aHat →
          graphonWelfare U K (θ + θHat) aHat ≤ graphonWelfare U K (θ + θBar) aBar

/-- Unapplied definitional formula for `IsOptimalGraphonIntervention`. -/
theorem isOptimalGraphonIntervention_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (S : unitInterval → Set H) (U : H → H → H → ℝ)
    (θ : Lp H 2 (volume : Measure unitInterval))
    (K : SymmKernel unitInterval (volume : Measure unitInterval)) (C_B : ℝ) :
    IsOptimalGraphonIntervention S U θ K C_B = fun θBar ↦
      ‖θBar‖ ^ 2 ≤ C_B ∧
        ∃ aBar, IsGraphonNashEquilibrium S U (θ + θBar) K aBar ∧
          ∀ θHat : Lp H 2 (volume : Measure unitInterval), ‖θHat‖ ^ 2 ≤ C_B →
            ∀ aHat, IsGraphonNashEquilibrium S U (θ + θHat) K aHat →
              graphonWelfare U K (θ + θHat) aHat ≤ graphonWelfare U K (θ + θBar) aBar := by
  rfl

/-- Characterization of `IsOptimalGraphonIntervention`. -/
@[simp]
theorem isOptimalGraphonIntervention_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (S : unitInterval → Set H) (U : H → H → H → ℝ)
    (θ : Lp H 2 (volume : Measure unitInterval))
    (K : SymmKernel unitInterval (volume : Measure unitInterval))
    (C_B : ℝ) (θBar : Lp H 2 (volume : Measure unitInterval)) :
    IsOptimalGraphonIntervention S U θ K C_B θBar ↔
      ‖θBar‖ ^ 2 ≤ C_B ∧
        ∃ aBar, IsGraphonNashEquilibrium S U (θ + θBar) K aBar ∧
          ∀ θHat : Lp H 2 (volume : Measure unitInterval), ‖θHat‖ ^ 2 ≤ C_B →
            ∀ aHat, IsGraphonNashEquilibrium S U (θ + θHat) K aHat →
              graphonWelfare U K (θ + θHat) aHat ≤ graphonWelfare U K (θ + θBar) aBar := by
  rfl

end WelfareAndIntervention

/-! ### 5. Interval partitions and blockwise Lipschitz regularity on `[0, 1]` -/

section BlockwiseLipschitz

/-- A partition of `[0, 1]` into `K + 1` pairwise disjoint order-connected subsets (intervals). -/
def IsIntervalPartition (K : ℕ) (P : Fin (K + 1) → Set unitInterval) : Prop :=
  (∀ k, (P k).OrdConnected) ∧ Pairwise (Function.onFun Disjoint P) ∧ (⋃ k, P k) = Set.univ

/-- Unapplied definitional formula for `IsIntervalPartition`. -/
theorem isIntervalPartition_def (K : ℕ) :
    IsIntervalPartition K = fun P ↦
      (∀ k, (P k).OrdConnected) ∧ Pairwise (Function.onFun Disjoint P) ∧
        (⋃ k, P k) = Set.univ := by
  rfl

/-- Characterization of `IsIntervalPartition`. -/
@[simp]
theorem isIntervalPartition_iff (K : ℕ) (P : Fin (K + 1) → Set unitInterval) :
    IsIntervalPartition K P ↔
      (∀ k, (P k).OrdConnected) ∧ Pairwise (Function.onFun Disjoint P) ∧
        (⋃ k, P k) = Set.univ := by
  rfl

/-- The trivial single-piece interval partition of `[0, 1]` (`K = 0`). -/
theorem IsIntervalPartition.trivial :
    IsIntervalPartition 0 (fun _ : Fin 1 ↦ (Set.univ : Set unitInterval)) := by
  rw [isIntervalPartition_iff]
  refine ⟨fun _ ↦ Set.ordConnected_univ, ?_, Set.iUnion_const _⟩
  intro i j hij
  exact (hij (Fin.ext (by omega))).elim

private theorem cellFin_lt_of_lt {N : ℕ} [NeZero N] {i j : Fin N} (hij : i < j)
    {x y : unitInterval} (hx : cellFin N x = i) (hy : cellFin N y = j) : x < y := by
  have hi_succ : (i : ℕ) + 1 < N := lt_of_le_of_lt hij j.isLt
  have hxi : cellIdx N x = (i : ℕ) := by rw [← coe_cellFin, hx]
  have hyj : cellIdx N y = (j : ℕ) := by rw [← coe_cellFin, hy]
  have hxlt : (x : ℝ) < ((i : ℕ) + 1 : ℝ) / N :=
    ((cellIdx_eq_iff_of_succ_lt hi_succ x).mp hxi).2
  have hyle : ((j : ℕ) : ℝ) / N ≤ (y : ℝ) := by
    simpa [hyj] using cellIdx_div_le N y
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hij' : ((i : ℕ) + 1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hij
  have hdiv : ((i : ℕ) + 1 : ℝ) / N ≤ ((j : ℕ) : ℝ) / N :=
    div_le_div_of_nonneg_right hij' (le_of_lt hNpos)
  exact Subtype.coe_lt_coe.mp (lt_of_lt_of_le hxlt (le_trans hdiv hyle))

/-- For any partition of `[0, 1]` into `K + 1` intervals, at most `K` cells of the uniform
$N$-cell grid fail to be contained in a single part of the partition. -/
theorem IsIntervalPartition.ncard_crossingCells_le {K N : ℕ} [NeZero N]
    {P : Fin (K + 1) → Set unitInterval} (hP : IsIntervalPartition K P) :
    {i : Fin N | ¬ ∃ k, cellFin N ⁻¹' ({i} : Set (Fin N)) ⊆ P k}.ncard ≤ K := by
  classical
  set B : Finset (Fin N) :=
    Finset.univ.filter fun i : Fin N ↦ ¬ ∃ k, cellFin N ⁻¹' ({i} : Set (Fin N)) ⊆ P k
  have hBset :
      {i : Fin N | ¬ ∃ k, cellFin N ⁻¹' ({i} : Set (Fin N)) ⊆ P k} = (B : Set (Fin N)) := by
    ext i
    simp [B]
  rw [hBset, Set.ncard_coe_finset]
  by_cases hB : B.Nonempty
  · have hmem_part : ∀ x : unitInterval, ∃ k : Fin (K + 1), x ∈ P k := fun x ↦ by
      have hx : x ∈ ⋃ k, P k := by rw [hP.2.2]; trivial
      exact Set.mem_iUnion.mp hx
    let idx : unitInterval → Fin (K + 1) := fun x ↦ (hmem_part x).choose
    have hidx_mem : ∀ x : unitInterval, x ∈ P (idx x) := fun x ↦ (hmem_part x).choose_spec
    have hidx_eq : ∀ {x : unitInterval} {k : Fin (K + 1)}, x ∈ P k → idx x = k := by
      intro x k hxk
      by_contra hne
      exact Set.disjoint_left.mp (hP.2.1 hne) (hidx_mem x) hxk
    have hcross : ∀ i ∈ B, ∃ u v : unitInterval,
        cellFin N u = i ∧ cellFin N v = i ∧ u < v ∧ idx u ≠ idx v := by
      intro i hi
      have hnot : ¬ ∃ k, cellFin N ⁻¹' ({i} : Set (Fin N)) ⊆ P k :=
        (Finset.mem_filter.mp hi).2
      obtain ⟨x₀, hx₀⟩ := cellFin_surjective (m := N) i
      have hnot_sub : ¬ cellFin N ⁻¹' ({i} : Set (Fin N)) ⊆ P (idx x₀) :=
        fun hsub ↦ hnot ⟨idx x₀, hsub⟩
      rw [Set.not_subset] at hnot_sub
      obtain ⟨x₁, hx₁, hx₁_not⟩ := hnot_sub
      have hx₁' : cellFin N x₁ = i := hx₁
      have hne_idx : idx x₀ ≠ idx x₁ := fun heq ↦ hx₁_not (heq ▸ hidx_mem x₁)
      have hne_pt : x₀ ≠ x₁ := fun heq ↦ hne_idx (congrArg idx heq)
      rcases lt_or_gt_of_ne hne_pt with hlt | hgt
      · exact ⟨x₀, x₁, hx₀, hx₁', hlt, hne_idx⟩
      · exact ⟨x₁, x₀, hx₁', hx₀, hgt, hne_idx.symm⟩
    let u : Fin N → unitInterval := fun i ↦ if hi : i ∈ B then (hcross i hi).choose else 0
    let v : Fin N → unitInterval := fun i ↦
      if hi : i ∈ B then (hcross i hi).choose_spec.choose else 0
    have hu_cell : ∀ {i}, i ∈ B → cellFin N (u i) = i := fun {i} hi ↦ by
      simp only [u, hi, ↓reduceDIte]; exact (hcross i hi).choose_spec.choose_spec.1
    have hv_cell : ∀ {i}, i ∈ B → cellFin N (v i) = i := fun {i} hi ↦ by
      simp only [v, hi, ↓reduceDIte]; exact (hcross i hi).choose_spec.choose_spec.2.1
    have huv_lt : ∀ {i}, i ∈ B → u i < v i := fun {i} hi ↦ by
      simp only [u, v, hi, ↓reduceDIte]; exact (hcross i hi).choose_spec.choose_spec.2.2.1
    have huv_ne : ∀ {i}, i ∈ B → idx (u i) ≠ idx (v i) := fun {i} hi ↦ by
      simp only [u, v, hi, ↓reduceDIte]; exact (hcross i hi).choose_spec.choose_spec.2.2.2
    let imax : Fin N := B.max' hB
    have himax_mem : imax ∈ B := Finset.max'_mem B hB
    let f : Fin N → Fin (K + 1) := fun i ↦ idx (u i)
    have hfinj : Set.InjOn f (B : Set (Fin N)) := by
      intro i hi j hj hfeq
      by_contra hne
      have hlt_contra : ∀ {p q : Fin N}, p ∈ B → q ∈ B → p < q → idx (u p) ≠ idx (u q) := by
        intro p q hp hq hpq heq
        have hlt1 : u p < v p := huv_lt hp
        have hlt2 : v p < u q := cellFin_lt_of_lt hpq (hv_cell hp) (hu_cell hq)
        have hvp_mem : v p ∈ P (idx (u p)) :=
          (hP.1 (idx (u p))).out (hidx_mem (u p)) (heq ▸ hidx_mem (u q))
            ⟨le_of_lt hlt1, le_of_lt hlt2⟩
        exact huv_ne hp (hidx_eq hvp_mem).symm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt_contra hi hj hlt hfeq
      · exact hlt_contra hj hi hgt hfeq.symm
    have hsub : B.image f ⊆ Finset.univ.erase (idx (v imax)) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      by_cases him : i = imax
      · simpa [f, him] using huv_ne himax_mem
      · have hilt : i < imax := lt_of_le_of_ne (Finset.le_max' B i hi) him
        intro heq
        have heq' : idx (u i) = idx (v imax) := heq
        have hlt1 : u i < v i := huv_lt hi
        have hlt2 : v i < v imax := cellFin_lt_of_lt hilt (hv_cell hi) (hv_cell himax_mem)
        have hvi_mem : v i ∈ P (idx (u i)) :=
          (hP.1 (idx (u i))).out (hidx_mem (u i)) (heq' ▸ hidx_mem (v imax))
            ⟨le_of_lt hlt1, le_of_lt hlt2⟩
        exact huv_ne hi (hidx_eq hvi_mem).symm
    calc
      B.card = (B.image f).card := (Finset.card_image_of_injOn hfinj).symm
      _ ≤ (Finset.univ.erase (idx (v imax))).card := Finset.card_le_card hsub
      _ = K := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.card_empty]
    exact Nat.zero_le K

/-- A kernel `W : [0, 1] × [0, 1] → ℝ` is blockwise `L`-Lipschitz with `K + 1` blocks if there
exists an interval partition `P : Fin (K + 1) → Set unitInterval` such that `W` is `L`-Lipschitz
(in the $\ell^1$ product metric) on every product rectangle `P k × P l`. -/
def IsBlockwiseLipschitzKernel (L : ℝ) (K : ℕ) (W : unitInterval → unitInterval → ℝ) : Prop :=
  ∃ P : Fin (K + 1) → Set unitInterval, IsIntervalPartition K P ∧
    ∀ k l, ∀ x ∈ P k, ∀ x' ∈ P k, ∀ y ∈ P l, ∀ y' ∈ P l,
      |W x y - W x' y'| ≤ L * (|(x : ℝ) - (x' : ℝ)| + |(y : ℝ) - (y' : ℝ)|)

/-- Unapplied definitional formula for `IsBlockwiseLipschitzKernel`. -/
theorem isBlockwiseLipschitzKernel_def (L : ℝ) (K : ℕ) :
    IsBlockwiseLipschitzKernel L K = fun W ↦
      ∃ P : Fin (K + 1) → Set unitInterval, IsIntervalPartition K P ∧
        ∀ k l, ∀ x ∈ P k, ∀ x' ∈ P k, ∀ y ∈ P l, ∀ y' ∈ P l,
          |W x y - W x' y'| ≤ L * (|(x : ℝ) - (x' : ℝ)| + |(y : ℝ) - (y' : ℝ)|) := by
  rfl

/-- Characterization of `IsBlockwiseLipschitzKernel`. -/
@[simp]
theorem isBlockwiseLipschitzKernel_iff (L : ℝ) (K : ℕ) (W : unitInterval → unitInterval → ℝ) :
    IsBlockwiseLipschitzKernel L K W ↔
      ∃ P : Fin (K + 1) → Set unitInterval, IsIntervalPartition K P ∧
        ∀ k l, ∀ x ∈ P k, ∀ x' ∈ P k, ∀ y ∈ P l, ∀ y' ∈ P l,
          |W x y - W x' y'| ≤ L * (|(x : ℝ) - (x' : ℝ)| + |(y : ℝ) - (y' : ℝ)|) := by
  rfl

/-- Every globally `L`-Lipschitz kernel on `[0, 1] × [0, 1]` is blockwise `L`-Lipschitz with
`K = 0`. -/
theorem IsBlockwiseLipschitzKernel.of_lipschitz {L : ℝ} {W : unitInterval → unitInterval → ℝ}
    (hW : ∀ x x' y y' : unitInterval,
      |W x y - W x' y'| ≤ L * (|(x : ℝ) - (x' : ℝ)| + |(y : ℝ) - (y' : ℝ)|)) :
    IsBlockwiseLipschitzKernel L 0 W :=
  (isBlockwiseLipschitzKernel_iff L 0 W).mpr
    ⟨fun _ ↦ Set.univ, IsIntervalPartition.trivial, fun _ _ x _ x' _ y _ y' _ ↦ hW x x' y y'⟩

/-- A profile `f : [0, 1] → E` into a normed additive commutative group is blockwise `L`-Lipschitz
with `K + 1` intervals if there exists an interval partition `P : Fin (K + 1) → Set unitInterval`
such that `f` is `L`-Lipschitz on every piece `P k`. -/
def IsBlockwiseLipschitzProfile {E : Type*} [NormedAddCommGroup E] (L : ℝ) (K : ℕ)
    (f : unitInterval → E) : Prop :=
  ∃ P : Fin (K + 1) → Set unitInterval, IsIntervalPartition K P ∧
    ∀ k, ∀ x ∈ P k, ∀ x' ∈ P k, ‖f x - f x'‖ ≤ L * |(x : ℝ) - (x' : ℝ)|

/-- Unapplied definitional formula for `IsBlockwiseLipschitzProfile`. -/
theorem isBlockwiseLipschitzProfile_def {E : Type*} [NormedAddCommGroup E] (L : ℝ) (K : ℕ) :
    IsBlockwiseLipschitzProfile (E := E) L K = fun f ↦
      ∃ P : Fin (K + 1) → Set unitInterval, IsIntervalPartition K P ∧
        ∀ k, ∀ x ∈ P k, ∀ x' ∈ P k, ‖f x - f x'‖ ≤ L * |(x : ℝ) - (x' : ℝ)| := by
  rfl

/-- Characterization of `IsBlockwiseLipschitzProfile`. -/
@[simp]
theorem isBlockwiseLipschitzProfile_iff {E : Type*} [NormedAddCommGroup E] (L : ℝ) (K : ℕ)
    (f : unitInterval → E) :
    IsBlockwiseLipschitzProfile L K f ↔
      ∃ P : Fin (K + 1) → Set unitInterval, IsIntervalPartition K P ∧
        ∀ k, ∀ x ∈ P k, ∀ x' ∈ P k, ‖f x - f x'‖ ≤ L * |(x : ℝ) - (x' : ℝ)| := by
  rfl

/-- Every globally `L`-Lipschitz profile on `[0, 1]` is blockwise `L`-Lipschitz with `K = 0`. -/
theorem IsBlockwiseLipschitzProfile.of_lipschitz {E : Type*} [NormedAddCommGroup E] {L : ℝ}
    {f : unitInterval → E}
    (hf : ∀ x x' : unitInterval, ‖f x - f x'‖ ≤ L * |(x : ℝ) - (x' : ℝ)|) :
    IsBlockwiseLipschitzProfile L 0 f :=
  (isBlockwiseLipschitzProfile_iff L 0 f).mpr
    ⟨fun _ ↦ Set.univ, IsIntervalPartition.trivial, fun _ x _ x' _ ↦ hf x x'⟩

end BlockwiseLipschitz

/-! ### 6. Non-degenerate witnesses -/

section Witnesses

/-- Non-degenerate two-player linear-quadratic network game witness on `ℝ` with off-diagonal
interaction matrix `!![0, 1; 1, 0]`, heterogeneous types `![3, 9]`, and Nash equilibrium
`![10, 14]`. -/
theorem twoPlayerStepGame_isNetworkNashEquilibrium :
    IsNetworkNashEquilibrium (fun _ : Fin 2 ↦ (Set.univ : Set ℝ))
      (fun a z θ ↦ -(1 / 2 : ℝ) * a ^ 2 + (z + θ) * a)
      (![(3 : ℝ), 9]) !![(0 : ℝ), 1; 1, 0] (![(10 : ℝ), 14]) := by
  rw [isNetworkNashEquilibrium_iff]
  refine ⟨fun _ ↦ Set.mem_univ _, fun i ↦ ?_⟩
  fin_cases i
  · dsimp only
    have hagg : networkAggregate !![(0 : ℝ), 1; 1, 0] (![(10 : ℝ), 14]) 0 = 7 := by
      simp [networkAggregate_apply, Fin.sum_univ_two]
      norm_num
    intro b _
    change -(1 / 2 : ℝ) * b ^ 2 +
        (networkAggregate !![(0 : ℝ), 1; 1, 0] (![(10 : ℝ), 14]) 0 + 3) * b ≤
      -(1 / 2 : ℝ) * 10 ^ 2 +
        (networkAggregate !![(0 : ℝ), 1; 1, 0] (![(10 : ℝ), 14]) 0 + 3) * 10
    rw [hagg]
    nlinarith [sq_nonneg (b - 10)]
  · dsimp only
    have hagg : networkAggregate !![(0 : ℝ), 1; 1, 0] (![(10 : ℝ), 14]) 1 = 5 := by
      simp [networkAggregate_apply, Fin.sum_univ_two]
      norm_num
    intro b _
    change -(1 / 2 : ℝ) * b ^ 2 +
        (networkAggregate !![(0 : ℝ), 1; 1, 0] (![(10 : ℝ), 14]) 1 + 9) * b ≤
      -(1 / 2 : ℝ) * 14 ^ 2 +
        (networkAggregate !![(0 : ℝ), 1; 1, 0] (![(10 : ℝ), 14]) 1 + 9) * 14
    rw [hagg]
    nlinarith [sq_nonneg (b - 14)]

/-- Step-kernel graphon Nash equilibrium induced by the two-player linear-quadratic witness. -/
theorem twoPlayerStepGame_isGraphonNashEquilibrium
    (hG : (!![(0 : ℝ), 1; 1, 0]).IsSymm) :
    IsGraphonNashEquilibrium (fun _ : unitInterval ↦ (Set.univ : Set ℝ))
      (fun a z θ ↦ -(1 / 2 : ℝ) * a ^ 2 + (z + θ) * a)
      (stepProfile (![(3 : ℝ), 9]))
      (symmKernelOfSymmMatrix !![(0 : ℝ), 1; 1, 0] hG)
      (stepProfile (![(10 : ℝ), 14])) :=
  (isNetworkNashEquilibrium_iff_stepProfile (fun _ : Fin 2 ↦ (Set.univ : Set ℝ))
    (fun a z θ ↦ -(1 / 2 : ℝ) * a ^ 2 + (z + θ) * a)
    (![(3 : ℝ), 9]) !![(0 : ℝ), 1; 1, 0] hG (![(10 : ℝ), 14])).mp
    twoPlayerStepGame_isNetworkNashEquilibrium

/-- Exact continuum social welfare evaluation for the two-player linear-quadratic witness. -/
theorem twoPlayerStepGame_graphonWelfare
    (hG : (!![(0 : ℝ), 1; 1, 0]).IsSymm) :
    graphonWelfare (fun a z θ ↦ -(1 / 2 : ℝ) * a ^ 2 + (z + θ) * a)
      (symmKernelOfSymmMatrix !![(0 : ℝ), 1; 1, 0] hG)
      (stepProfile (![(3 : ℝ), 9])) (stepProfile (![(10 : ℝ), 14])) = 74 := by
  rw [graphonWelfare_stepProfile, networkWelfare_def]
  simp [networkAggregate_apply, Fin.sum_univ_two]
  norm_num

/-- The two-block step kernel associated with `!![0, 1; 1, 0]` is blockwise `0`-Lipschitz with
`K = 1` (two interval pieces `[0, 1/2)` and `[1/2, 1]`). -/
theorem twoPlayerStepKernel_isBlockwiseLipschitz
    (hG : (!![(0 : ℝ), 1; 1, 0]).IsSymm) :
    IsBlockwiseLipschitzKernel 0 1
      (fun x y : unitInterval ↦
        symmKernelOfSymmMatrix !![(0 : ℝ), 1; 1, 0] hG x y) := by
  rw [isBlockwiseLipschitzKernel_iff]
  refine ⟨fun k : Fin 2 ↦ cellFin 2 ⁻¹' ({k} : Set (Fin 2)),
    (isIntervalPartition_iff 1 _).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    fin_cases k
    · constructor
      intro x hx y hy z hz
      have hy' : cellIdx 2 y = 0 := by rw [← coe_cellFin]; exact congrArg Fin.val hy
      have hylt : (y : ℝ) < (1 : ℝ) / 2 := by
        simpa using ((cellIdx_eq_iff_of_succ_lt (i := 0) (m := 2) (by decide) y).mp hy').2
      have hzlt : (z : ℝ) < (1 : ℝ) / 2 := lt_of_le_of_lt (Subtype.coe_le_coe.mpr hz.2) hylt
      have hzidx : cellIdx 2 z = 0 :=
        (cellIdx_eq_iff_of_succ_lt (i := 0) (m := 2) (by decide) z).mpr
          ⟨by simpa using z.2.1, by simpa using hzlt⟩
      exact Fin.ext (by rw [coe_cellFin]; exact hzidx)
    · constructor
      intro x hx y hy z hz
      have hx' : cellIdx 2 x = 1 := by rw [← coe_cellFin]; exact congrArg Fin.val hx
      have hxle : (1 : ℝ) / 2 ≤ (x : ℝ) := by
        simpa using (cellIdx_eq_sub_one_iff (m := 2) (by decide) x).mp hx'
      have hzle : (1 : ℝ) / 2 ≤ (z : ℝ) := le_trans hxle (Subtype.coe_le_coe.mpr hz.1)
      have hzidx : cellIdx 2 z = 1 :=
        (cellIdx_eq_sub_one_iff (m := 2) (by decide) z).mpr (by simpa using hzle)
      exact Fin.ext (by rw [coe_cellFin]; exact hzidx)
  · intro k l hkl
    rw [Function.onFun, Set.disjoint_left]
    intro x hxk hxl
    exact hkl (Eq.trans (Eq.symm hxk) hxl)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact ⟨cellFin 2 x, rfl⟩
  · intro k l x hx x' hx' y hy y' hy'
    have hxk : cellFin 2 x = k := hx
    have hx'k : cellFin 2 x' = k := hx'
    have hyl : cellFin 2 y = l := hy
    have hy'l : cellFin 2 y' = l := hy'
    simp [symmKernelOfSymmMatrix_apply, hxk, hx'k, hyl, hy'l]

end Witnesses

end Papers.arxiv_2507_00561

end
