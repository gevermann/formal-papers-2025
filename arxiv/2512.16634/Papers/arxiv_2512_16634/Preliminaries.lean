module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fabian Michel, "Wasserstein error bounds for aggregations of continuous-time Markov chains",
arXiv:2512.16634 (2025-12-18), https://arxiv.org/abs/2512.16634. Original paper copyright (c)
2025 Fabian Michel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.MeasureTheory.OptimalTransport.ArensEells
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.Lumpability

import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality

/-!
# Preliminaries: Markov Chain Aggregation and Finite $W_1$ Distance

This module formalizes Sections 2.1 and 2.2 of Fabian Michel, *"Wasserstein error bounds for
aggregations of continuous-time Markov chains"* (`arXiv:2512.16634`), establishing:

1. **Markov chains and partition aggregations**: probability preservation under discrete-time
   powers, continuous-time matrix exponentials, rectangular stochastic disaggregation matrices,
   deterministic projection kernels `ProbabilityTheory.detKernel`, and fused transition/generator
   matrices `ProbabilityTheory.fusedMatrix`.
2. **State-space diameter, $1$-Lipschitz potentials, and finite $1$-Wasserstein distance**:
   `stateDiam`, `IsLipOne`, `IsBoundedLipPot`, `wassersteinVec` (with attainment, symmetry,
   triangle inequality, definiteness, and bridges to
   `OptimalTransport.FiniteProbMeasure.wassersteinDist` and `TauCeti.wassersteinEDist`),
   Kantorovich--Rubinstein duality and attainment on bounded Lipschitz potentials, and the
   discrete-metric total-variation identity and general diameter-TV upper bound.

## Main declarations

* `Papers.«arxiv-2512.16634».isProbDist_vecMul_of_isStochasticMatrix`,
  `Papers.«arxiv-2512.16634».isProbDist_vecMul_exp_smul`,
  `Papers.«arxiv-2512.16634».isProbDist_vecMul_pow`,
  `Papers.«arxiv-2512.16634».isStochasticMatrix_fusedMatrix`,
  `Papers.«arxiv-2512.16634».isMarkovGenerator_fusedMatrix_of_isMarkovSection`,
  `Papers.«arxiv-2512.16634».isProbDist_vecMul_detKernel`,
  `Papers.«arxiv-2512.16634».sum_row_sub_mul_eq_zero_of_isMarkovGenerator`,
  `Papers.«arxiv-2512.16634».sum_row_sub_mul_eq_zero_of_isStochasticMatrix`.
* `Papers.«arxiv-2512.16634».stateDiam`, `Papers.«arxiv-2512.16634».IsLipOne`,
  `Papers.«arxiv-2512.16634».IsBoundedLipPot`,
  `Papers.«arxiv-2512.16634».IsLipOne.exists_shift_isBoundedLipPot`.
* `Papers.«arxiv-2512.16634».wassersteinVec`, `Papers.«arxiv-2512.16634».toFiniteProbMeasure`,
  `Papers.«arxiv-2512.16634».wassersteinVec_eq_finiteProbMeasure_wassersteinDist`,
  `Papers.«arxiv-2512.16634».wassersteinVec_eq_wassersteinEDist_toReal`,
  `Papers.«arxiv-2512.16634».wassersteinVec_triangle`,
  `Papers.«arxiv-2512.16634».wassersteinVec_eq_zero_iff`,
  `Papers.«arxiv-2512.16634».dotProduct_sub_le_wassersteinVec`,
  `Papers.«arxiv-2512.16634».wassersteinVec_eq_sSup_isBoundedLipPot`,
  `Papers.«arxiv-2512.16634».exists_isBoundedLipPot_wassersteinVec_eq`,
  `Papers.«arxiv-2512.16634».wassersteinVec_eq_sSup_isLipOne`,
  `Papers.«arxiv-2512.16634».wassersteinVec_eq_tvDistVec_of_discrete`,
  `Papers.«arxiv-2512.16634».wassersteinVec_eq_sSup_unitBox_of_discrete`,
  `Papers.«arxiv-2512.16634».wassersteinVec_le_stateDiam_mul_tvDistVec`,
  `Papers.«arxiv-2512.16634».wassersteinVec_le_half_stateDiam_mul_l1`.

## Source correspondence

`main.tex`, `arXiv:2512.16634` (Sections 2.1 and 2.2):
* Section `\label{ssec:prelim_mc}`: `isProbDist_vecMul_exp_smul`, `isProbDist_vecMul_pow`,
  `isProbDist_vecMul_of_isStochasticMatrix`, `isStochasticMatrix_fusedMatrix`,
  `isMarkovGenerator_fusedMatrix_of_isMarkovSection`, `isProbDist_vecMul_detKernel`.
* Definition `\label{def:wasserstein_polish}` and equations `\eqref{eq:wasserstein_def_finite}`,
  `\eqref{eq:wasserstein_dual_finite}`: `stateDiam`, `IsLipOne`, `IsBoundedLipPot`,
  `IsLipOne.exists_shift_isBoundedLipPot`, `wassersteinVec`,
  `wassersteinVec_eq_finiteProbMeasure_wassersteinDist`,
  `wassersteinVec_eq_wassersteinEDist_toReal`, `dotProduct_sub_le_wassersteinVec`,
  `wassersteinVec_eq_sSup_isBoundedLipPot`, `exists_isBoundedLipPot_wassersteinVec_eq`,
  `wassersteinVec_eq_sSup_isLipOne`.
* Equations `\eqref{eq:wd_eq_tovar_discrmet}`, `\eqref{eq:wd_tovar_bound}`:
  `stateDiam_eq_one_of_discrete`, `wassersteinVec_eq_tvDistVec_of_discrete`,
  `wassersteinVec_eq_sSup_unitBox_of_discrete`, `wassersteinVec_le_stateDiam_mul_tvDistVec`,
  `wassersteinVec_le_half_stateDiam_mul_l1`.

-/

@[expose] public section

open scoped BigOperators Matrix ENNReal NNReal
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2512_16634

/-! ### 1. Markov chains and partition aggregation -/

section MarkovAggregation

/-- Left multiplication by a rectangular row-stochastic matrix preserves probability
distributions. -/
theorem isProbDist_vecMul_of_isStochasticMatrix {SBar S : Type*} [Fintype SBar] [Fintype S]
    {π : SBar → ℝ} (hπ : IsProbDist π) {A : Matrix SBar S ℝ} (hA : IsStochasticMatrix A) :
    IsProbDist (π ᵥ* A) := by
  rw [isProbDist_iff]
  refine ⟨fun j ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hπ.nonneg i) (hA.nonneg i j), ?_⟩
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  calc
    ∑ i : SBar, ∑ j : S, π i * A i j
        = ∑ i : SBar, π i * ∑ j : S, A i j :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
    _ = ∑ i : SBar, π i := Finset.sum_congr rfl fun i _ ↦ by rw [hA.row_sum i, mul_one]
    _ = 1 := hπ.sum_eq_one

/-- Evolving a finite probability distribution under a CTMC semigroup `exp (t • Q)` (`0 ≤ t`)
yields a probability distribution. -/
theorem isProbDist_vecMul_exp_smul {S : Type*} [Fintype S] [DecidableEq S] {p₀ : S → ℝ}
    (hp₀ : IsProbDist p₀) {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) :
    IsProbDist (p₀ ᵥ* NormedSpace.exp (t • Q)) :=
  (Matrix.isStochasticMatrix_exp_smul hQ ht).vecMul_isProbDist hp₀

/-- Evolving a finite probability distribution under a `k`-step DTMC transition matrix `P ^ k`
yields a probability distribution. -/
theorem isProbDist_vecMul_pow {S : Type*} [Fintype S] [DecidableEq S] {p₀ : S → ℝ}
    (hp₀ : IsProbDist p₀) {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (k : ℕ) :
    IsProbDist (p₀ ᵥ* P ^ k) :=
  (hP.pow k).vecMul_isProbDist hp₀

/-- Fusing a square row-stochastic matrix `P` between two compatible rectangular row-stochastic
matrices `A` and `L` produces a row-stochastic matrix `fusedMatrix A P L`. -/
theorem isStochasticMatrix_fusedMatrix {SBar S : Type*} [Fintype SBar] [Fintype S]
    {A : Matrix SBar S ℝ} {P : Matrix S S ℝ} {L : Matrix S SBar ℝ}
    (hA : IsStochasticMatrix A) (hP : IsStochasticMatrix P) (hL : IsStochasticMatrix L) :
    IsStochasticMatrix (fusedMatrix A P L) := by
  rw [fusedMatrix_def]
  exact (hA.mul hP).mul hL

/-- Fusing a Markov generator `Q` with a Markov section `A` for `ω` on the left and the
deterministic projection kernel `detKernel ω` on the right produces a Markov generator on `SBar`. -/
theorem isMarkovGenerator_fusedMatrix_of_isMarkovSection {SBar S : Type*} [Fintype SBar]
    [Fintype S] [DecidableEq SBar] {ω : S → SBar} {A : Matrix SBar S ℝ}
    (hA : IsMarkovSection ω A) {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    (fusedMatrix A Q (detKernel (R := ℝ) ω)).IsMarkovGenerator := by
  rw [fusedMatrix_def, Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  have hsupp := hA.isSupportedOnFibers
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_nonneg fun t _ ↦ ?_
    by_cases ht : ω t = y
    · refine mul_nonneg ?_ (detKernel_nonneg ω t y)
      rw [Matrix.mul_apply]
      refine Finset.sum_nonneg fun s _ ↦ ?_
      by_cases hs : ω s = x
      · have hst : s ≠ t := fun h ↦ hxy (hs.symm.trans (h ▸ ht))
        exact mul_nonneg (hA.isStochasticMatrix.nonneg x s) (hQ.offDiag hst)
      · rw [hsupp x s hs, zero_mul]
    · simp [detKernel_apply, ht]
  · simp only [Matrix.mul_apply]
    calc
      ∑ y : SBar, ∑ t : S, (∑ s : S, A x s * Q s t) * detKernel (R := ℝ) ω t y
          = ∑ t : S, (∑ s : S, A x s * Q s t) * ∑ y : SBar, detKernel (R := ℝ) ω t y := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum ..).symm
      _ = ∑ t : S, ∑ s : S, A x s * Q s t := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [(isStochasticMatrix_detKernel ω).row_sum t, mul_one]
      _ = ∑ s : S, A x s * ∑ t : S, Q s t := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum ..).symm
      _ = 0 := Finset.sum_eq_zero fun s _ ↦ by rw [hQ.row_sum s, mul_zero]

/-- Pushing forward a probability distribution along a deterministic projection kernel
`detKernel ω` yields a probability distribution on `SBar`. -/
theorem isProbDist_vecMul_detKernel {SBar S : Type*} [Fintype SBar] [Fintype S] [DecidableEq SBar]
    {p₀ : S → ℝ} (hp₀ : IsProbDist p₀) (ω : S → SBar) :
    IsProbDist (p₀ ᵥ* detKernel (R := ℝ) ω) :=
  isProbDist_vecMul_of_isStochasticMatrix hp₀ (isStochasticMatrix_detKernel ω)

/-- In the CTMC setting, every row of the generator approximation residual `Θ * A - A * Q` sums
to `0`. -/
theorem sum_row_sub_mul_eq_zero_of_isMarkovGenerator {SBar S : Type*} [Fintype SBar] [Fintype S]
    {Θ : Matrix SBar SBar ℝ} (hΘ : Θ.IsMarkovGenerator) {A : Matrix SBar S ℝ}
    (hA : IsStochasticMatrix A) {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (i : SBar) :
    ∑ j : S, (Θ * A - A * Q) i j = 0 := by
  simp only [Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.mul_apply]
  have h1 : ∑ j : S, ∑ k : SBar, Θ i k * A k j = 0 := by
    rw [Finset.sum_comm]
    calc
      ∑ k : SBar, ∑ j : S, Θ i k * A k j
          = ∑ k : SBar, Θ i k * ∑ j : S, A k j :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
      _ = ∑ k : SBar, Θ i k := Finset.sum_congr rfl fun k _ ↦ by rw [hA.row_sum k, mul_one]
      _ = 0 := hΘ.row_sum i
  have h2 : ∑ j : S, ∑ s : S, A i s * Q s j = 0 := by
    rw [Finset.sum_comm]
    calc
      ∑ s : S, ∑ j : S, A i s * Q s j
          = ∑ s : S, A i s * ∑ j : S, Q s j :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
      _ = 0 := Finset.sum_eq_zero fun s _ ↦ by rw [hQ.row_sum s, mul_zero]
  rw [h1, h2, sub_self]

/-- In the DTMC setting, every row of the transition approximation residual `Π * A - A * P` sums
to `0`. -/
theorem sum_row_sub_mul_eq_zero_of_isStochasticMatrix {SBar S : Type*} [Fintype SBar] [Fintype S]
    {PBar : Matrix SBar SBar ℝ} (hPBar : IsStochasticMatrix PBar) {A : Matrix SBar S ℝ}
    (hA : IsStochasticMatrix A) {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (i : SBar) :
    ∑ j : S, (PBar * A - A * P) i j = 0 := by
  simp only [Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.mul_apply]
  have h1 : ∑ j : S, ∑ k : SBar, PBar i k * A k j = 1 := by
    rw [Finset.sum_comm]
    calc
      ∑ k : SBar, ∑ j : S, PBar i k * A k j
          = ∑ k : SBar, PBar i k * ∑ j : S, A k j :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
      _ = ∑ k : SBar, PBar i k := Finset.sum_congr rfl fun k _ ↦ by rw [hA.row_sum k, mul_one]
      _ = 1 := hPBar.row_sum i
  have h2 : ∑ j : S, ∑ s : S, A i s * P s j = 1 := by
    rw [Finset.sum_comm]
    calc
      ∑ s : S, ∑ j : S, A i s * P s j
          = ∑ s : S, A i s * ∑ j : S, P s j :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
      _ = ∑ s : S, A i s := Finset.sum_congr rfl fun s _ ↦ by rw [hP.row_sum s, mul_one]
      _ = 1 := hA.row_sum i
  rw [h1, h2, sub_self]

end MarkovAggregation

/-! ### 2. State-space diameter, $1$-Lipschitz potentials, and finite $W_1$ -/

section DiameterAndPotentials

/-- Diameter $d_{\max} = \max_{r, s \in S} \mathrm{dist}(r, s)$ of a nonempty finite pseudometric
state space `S`. -/
noncomputable def stateDiam (S : Type*) [Fintype S] [Nonempty S] [PseudoMetricSpace S] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : S × S ↦ dist p.1 p.2)

theorem stateDiam_def (S : Type*) [Fintype S] [Nonempty S] [PseudoMetricSpace S] :
    stateDiam S = Finset.univ.sup' Finset.univ_nonempty (fun p : S × S ↦ dist p.1 p.2) :=
  rfl

/-- The diameter `stateDiam S` is nonnegative. -/
theorem stateDiam_nonneg (S : Type*) [Fintype S] [Nonempty S] [PseudoMetricSpace S] :
    0 ≤ stateDiam S := by
  obtain ⟨s⟩ := ‹Nonempty S›
  calc
    (0 : ℝ) = dist s s := (dist_self s).symm
    _ ≤ stateDiam S :=
      Finset.le_sup' (fun p : S × S ↦ dist p.1 p.2) (Finset.mem_univ (s, s))

/-- Every pairwise distance on `S` is bounded above by `stateDiam S`. -/
theorem dist_le_stateDiam {S : Type*} [Fintype S] [Nonempty S] [PseudoMetricSpace S] (r s : S) :
    dist r s ≤ stateDiam S :=
  Finset.le_sup' (fun p : S × S ↦ dist p.1 p.2) (Finset.mem_univ (r, s))

/-- Some pair of states `(r, s)` attains `dist r s = stateDiam S`. -/
theorem exists_dist_eq_stateDiam (S : Type*) [Fintype S] [Nonempty S] [PseudoMetricSpace S] :
    ∃ r s : S, dist r s = stateDiam S := by
  obtain ⟨p, -, hp⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun p : S × S ↦ dist p.1 p.2)
  exact ⟨p.1, p.2, hp.symm⟩

/-- On a nontrivial finite pseudometric space with the discrete metric (`r ≠ s → dist r s = 1`),
`stateDiam S = 1`. -/
theorem stateDiam_eq_one_of_discrete {S : Type*} [Fintype S] [Nontrivial S] [PseudoMetricSpace S]
    (hdisc : ∀ ⦃r s : S⦄, r ≠ s → dist r s = 1) : stateDiam S = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun p _ ↦ ?_
    by_cases hp : p.1 = p.2
    · rw [hp, dist_self]; exact zero_le_one
    · rw [hdisc hp]
  · obtain ⟨r, s, hrs⟩ := exists_pair_ne S
    calc
      (1 : ℝ) = dist r s := (hdisc hrs).symm
      _ ≤ stateDiam S := dist_le_stateDiam r s

/-- A real-valued potential `f : S → ℝ` on a pseudometric space is $1$-Lipschitz if
`|f r - f s| ≤ dist r s` for all `r, s : S`. -/
def IsLipOne {S : Type*} [PseudoMetricSpace S] (f : S → ℝ) : Prop :=
  ∀ r s : S, |f r - f s| ≤ dist r s

theorem isLipOne_def {S : Type*} [PseudoMetricSpace S] (f : S → ℝ) :
    IsLipOne f = ∀ r s : S, |f r - f s| ≤ dist r s :=
  rfl

@[simp, grind =]
theorem isLipOne_iff {S : Type*} [PseudoMetricSpace S] (f : S → ℝ) :
    IsLipOne f ↔ ∀ r s : S, |f r - f s| ≤ dist r s :=
  Iff.rfl

/-- `IsLipOne f` is equivalent to `LipschitzWith 1 f`. -/
theorem isLipOne_iff_lipschitzWith {S : Type*} [PseudoMetricSpace S] (f : S → ℝ) :
    IsLipOne f ↔ LipschitzWith 1 f := by
  rw [isLipOne_iff]
  refine ⟨fun h ↦ LipschitzWith.of_dist_le_mul fun r s ↦ ?_, fun h r s ↦ ?_⟩
  · simpa [Real.dist_eq, NNReal.coe_one, one_mul] using h r s
  · simpa [Real.dist_eq, NNReal.coe_one, one_mul] using h.dist_le_mul r s

/-- Every constant function is $1$-Lipschitz. -/
theorem isLipOne_const {S : Type*} [PseudoMetricSpace S] (c : ℝ) :
    IsLipOne (fun _ : S ↦ c) := fun r s ↦ by
  simp

/-- The zero potential is $1$-Lipschitz. -/
theorem isLipOne_zero {S : Type*} [PseudoMetricSpace S] : IsLipOne (0 : S → ℝ) :=
  isLipOne_const 0

/-- Negation preserves `IsLipOne`. -/
theorem IsLipOne.neg {S : Type*} [PseudoMetricSpace S] {f : S → ℝ} (hf : IsLipOne f) :
    IsLipOne (-f) := fun r s ↦ by
  rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
  exact hf r s

/-- Adding a constant preserves `IsLipOne`. -/
theorem IsLipOne.add_const {S : Type*} [PseudoMetricSpace S] {f : S → ℝ} (hf : IsLipOne f)
    (c : ℝ) : IsLipOne (fun s ↦ f s + c) := fun r s ↦ by
  simpa [add_sub_add_right_eq_sub] using hf r s

/-- Subtracting a constant preserves `IsLipOne`. -/
theorem IsLipOne.sub_const {S : Type*} [PseudoMetricSpace S] {f : S → ℝ} (hf : IsLipOne f)
    (c : ℝ) : IsLipOne (fun s ↦ f s - c) := fun r s ↦ by
  simpa [sub_sub_sub_cancel_right] using hf r s

/-- For any basepoint `s₀ : S`, `s ↦ dist s s₀` is $1$-Lipschitz. -/
theorem isLipOne_dist_left {S : Type*} [PseudoMetricSpace S] (s₀ : S) :
    IsLipOne (fun s ↦ dist s s₀) := fun r s ↦
  abs_dist_sub_le r s s₀

/-- A potential `f : S → ℝ` is a bounded $1$-Lipschitz potential if it is $1$-Lipschitz and
takes values in `[0, stateDiam S]`. -/
def IsBoundedLipPot {S : Type*} [Fintype S] [Nonempty S] [PseudoMetricSpace S]
    (f : S → ℝ) : Prop :=
  IsLipOne f ∧ ∀ s : S, 0 ≤ f s ∧ f s ≤ stateDiam S

theorem isBoundedLipPot_def {S : Type*} [Fintype S] [Nonempty S] [PseudoMetricSpace S]
    (f : S → ℝ) :
    IsBoundedLipPot f = (IsLipOne f ∧ ∀ s : S, 0 ≤ f s ∧ f s ≤ stateDiam S) :=
  rfl

@[simp, grind =]
theorem isBoundedLipPot_iff {S : Type*} [Fintype S] [Nonempty S] [PseudoMetricSpace S]
    (f : S → ℝ) :
    IsBoundedLipPot f ↔ IsLipOne f ∧ ∀ s : S, 0 ≤ f s ∧ f s ≤ stateDiam S :=
  Iff.rfl

theorem IsBoundedLipPot.isLipOne {S : Type*} [Fintype S] [Nonempty S] [PseudoMetricSpace S]
    {f : S → ℝ} (hf : IsBoundedLipPot f) : IsLipOne f :=
  hf.1

theorem IsBoundedLipPot.nonneg {S : Type*} [Fintype S] [Nonempty S] [PseudoMetricSpace S]
    {f : S → ℝ} (hf : IsBoundedLipPot f) (s : S) : 0 ≤ f s :=
  (hf.2 s).1

theorem IsBoundedLipPot.le_stateDiam {S : Type*} [Fintype S] [Nonempty S] [PseudoMetricSpace S]
    {f : S → ℝ} (hf : IsBoundedLipPot f) (s : S) : f s ≤ stateDiam S :=
  (hf.2 s).2

/-- The zero potential satisfies `IsBoundedLipPot`. -/
theorem isBoundedLipPot_zero {S : Type*} [Fintype S] [Nonempty S] [PseudoMetricSpace S] :
    IsBoundedLipPot (0 : S → ℝ) :=
  ⟨isLipOne_zero, fun _ ↦ ⟨le_rfl, stateDiam_nonneg S⟩⟩

/-- The set of bounded $1$-Lipschitz potentials is closed in `S → ℝ`. -/
theorem isClosed_setOf_isBoundedLipPot (S : Type*) [Fintype S] [Nonempty S] [PseudoMetricSpace S] :
    IsClosed {f : S → ℝ | IsBoundedLipPot f} := by
  have h1 : IsClosed {f : S → ℝ | IsLipOne f} := by
    rw [show {f : S → ℝ | IsLipOne f} =
        ⋂ r : S, ⋂ s : S, {f : S → ℝ | |f r - f s| ≤ dist r s} by
      ext f; simp [isLipOne_iff]]
    exact isClosed_iInter fun r ↦ isClosed_iInter fun s ↦
      isClosed_le ((continuous_apply r).sub (continuous_apply s)).abs continuous_const
  have h2 : IsClosed {f : S → ℝ | ∀ s : S, 0 ≤ f s ∧ f s ≤ stateDiam S} := by
    rw [show {f : S → ℝ | ∀ s : S, 0 ≤ f s ∧ f s ≤ stateDiam S} =
        ⋂ s : S, ({f : S → ℝ | 0 ≤ f s} ∩ {f : S → ℝ | f s ≤ stateDiam S}) by
      ext f; simp]
    exact isClosed_iInter fun s ↦
      (isClosed_le continuous_const (continuous_apply s)).inter
        (isClosed_le (continuous_apply s) continuous_const)
  rw [show {f : S → ℝ | IsBoundedLipPot f} =
      {f : S → ℝ | IsLipOne f} ∩ {f : S → ℝ | ∀ s : S, 0 ≤ f s ∧ f s ≤ stateDiam S} by
    ext f; simp [isBoundedLipPot_iff]]
  exact h1.inter h2

/-- The set of bounded $1$-Lipschitz potentials is compact in `S → ℝ`. -/
theorem isCompact_setOf_isBoundedLipPot (S : Type*) [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] : IsCompact {f : S → ℝ | IsBoundedLipPot f} := by
  have hbox : IsCompact (Set.univ.pi fun _ : S ↦ Set.Icc (0 : ℝ) (stateDiam S)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hbox.of_isClosed_subset (isClosed_setOf_isBoundedLipPot S) fun f hf s _ ↦
    ⟨hf.nonneg s, hf.le_stateDiam s⟩

/-- Any $1$-Lipschitz potential `f` can be shifted by a constant to a potential `g` satisfying
`IsBoundedLipPot g` with identical pairwise differences `g r - g s = f r - f s`. -/
theorem IsLipOne.exists_shift_isBoundedLipPot {S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] {f : S → ℝ} (hf : IsLipOne f) :
    ∃ g : S → ℝ, IsBoundedLipPot g ∧ ∀ r s : S, g r - g s = f r - f s := by
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  refine ⟨fun s ↦ f s - f s₀, ⟨hf.sub_const (f s₀), fun s ↦ ⟨?_, ?_⟩⟩, fun r s ↦ by ring⟩
  · rw [sub_nonneg, ← hs₀]
    exact Finset.inf'_le f (Finset.mem_univ s)
  · calc
      f s - f s₀ ≤ |f s - f s₀| := le_abs_self _
      _ ≤ dist s s₀ := hf s s₀
      _ ≤ stateDiam S := dist_le_stateDiam s s₀

/-- A vector `v : S → ℝ` summing to `0` evaluates identically against any two potentials having
the same pairwise differences. -/
theorem dotProduct_eq_of_forall_sub_eq {S : Type*} [Fintype S] [Nonempty S] {v f g : S → ℝ}
    (hv : ∑ s, v s = 0) (hfg : ∀ r s : S, g r - g s = f r - f s) : v ⬝ᵥ g = v ⬝ᵥ f := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hdiff : ∀ s, g s = f s + (g s₀ - f s₀) := fun s ↦ by linarith [hfg s s₀]
  simp only [dotProduct]
  calc
    ∑ s, v s * g s = ∑ s, v s * (f s + (g s₀ - f s₀)) :=
      Finset.sum_congr rfl fun s _ ↦ by rw [hdiff s]
    _ = ∑ s, v s * f s + (∑ s, v s) * (g s₀ - f s₀) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ = ∑ s, v s * f s := by rw [hv, zero_mul, add_zero]

/-- If `∑ s, p s = ∑ s, q s` and `g r - g s = f r - f s` for all `r, s`, then
`(p - q) ⬝ᵥ g = (p - q) ⬝ᵥ f`. -/
theorem dotProduct_sub_eq_of_sum_eq {S : Type*} [Fintype S] [Nonempty S] {p q f g : S → ℝ}
    (hmass : ∑ s, p s = ∑ s, q s) (hfg : ∀ r s : S, g r - g s = f r - f s) :
    (p - q) ⬝ᵥ g = (p - q) ⬝ᵥ f :=
  dotProduct_eq_of_forall_sub_eq
    (by simp only [Pi.sub_apply, Finset.sum_sub_distrib, hmass, sub_self]) hfg

end DiameterAndPotentials

section WassersteinVec

/-- Finite-state $1$-Wasserstein distance between two real vectors `p, q : S → ℝ`, defined as the
infimum of the transport cost `∑ u, ∑ v, dist u v * γ u v` over discrete couplings
`MeasureTheory.IsDiscreteCoupling p q γ`. -/
noncomputable def wassersteinVec {S : Type*} [Fintype S] [PseudoMetricSpace S] (p q : S → ℝ) :
    ℝ :=
  sInf {r : ℝ | ∃ γ : S → S → ℝ,
    MeasureTheory.IsDiscreteCoupling p q γ ∧ ∑ u, ∑ v, dist u v * γ u v = r}

theorem wassersteinVec_def {S : Type*} [Fintype S] [PseudoMetricSpace S] (p q : S → ℝ) :
    wassersteinVec p q = sInf {r : ℝ | ∃ γ : S → S → ℝ,
      MeasureTheory.IsDiscreteCoupling p q γ ∧ ∑ u, ∑ v, dist u v * γ u v = r} :=
  rfl

private theorem wassersteinVec_bddBelow {S : Type*} [Fintype S] [PseudoMetricSpace S]
    (p q : S → ℝ) :
    BddBelow {r : ℝ | ∃ γ : S → S → ℝ,
      MeasureTheory.IsDiscreteCoupling p q γ ∧ ∑ u, ∑ v, dist u v * γ u v = r} :=
  ⟨0, by rintro _ ⟨γ, hγ, rfl⟩; exact Finset.sum_nonneg fun u _ ↦
    Finset.sum_nonneg fun v _ ↦ mul_nonneg dist_nonneg (hγ.nonneg u v)⟩

private theorem exists_isDiscreteCoupling_of_nonneg_of_sum_eq {S : Type*} [Fintype S]
    {p q : S → ℝ} (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s) (hmass : ∑ s, p s = ∑ s, q s) :
    ∃ γ : S → S → ℝ, MeasureTheory.IsDiscreteCoupling p q γ := by
  set M : ℝ := ∑ s, p s
  by_cases hM : M = 0
  · have hp0 : ∀ s, p s = 0 := fun s ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hp i).mp hM s (Finset.mem_univ s)
    have hq0 : ∀ s, q s = 0 := fun s ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hq i).mp
        (hmass.symm.trans hM) s (Finset.mem_univ s)
    exact ⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl, fun u ↦ by simp [hp0 u], fun v ↦ by simp [hq0 v]⟩
  · refine ⟨fun u v ↦ p u * q v / M, fun u v ↦ div_nonneg (mul_nonneg (hp u) (hq v))
        (Finset.sum_nonneg fun s _ ↦ hp s), fun u ↦ ?_, fun v ↦ ?_⟩
    · calc
        ∑ v : S, p u * q v / M = (p u * ∑ v : S, q v) / M := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
        _ = p u := by rw [← hmass]; exact mul_div_cancel_right₀ (p u) hM
    · calc
        ∑ u : S, p u * q v / M = ((∑ u : S, p u) * q v) / M := by
          rw [← Finset.sum_div, ← Finset.sum_mul]
        _ = q v := mul_div_cancel_left₀ (q v) hM

/-- `wassersteinVec p q` is always nonnegative. -/
theorem wassersteinVec_nonneg {S : Type*} [Fintype S] [PseudoMetricSpace S] (p q : S → ℝ) :
    0 ≤ wassersteinVec p q := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact Finset.sum_nonneg fun u _ ↦
    Finset.sum_nonneg fun v _ ↦ mul_nonneg dist_nonneg (hγ.nonneg u v)

/-- Every discrete coupling bounds `wassersteinVec p q` from above by its transport cost. -/
theorem wassersteinVec_le_of_isDiscreteCoupling {S : Type*} [Fintype S] [PseudoMetricSpace S]
    {p q : S → ℝ} {γ : S → S → ℝ} (hγ : MeasureTheory.IsDiscreteCoupling p q γ) :
    wassersteinVec p q ≤ ∑ u, ∑ v, dist u v * γ u v :=
  csInf_le (wassersteinVec_bddBelow p q) ⟨γ, hγ, rfl⟩

/-- The finite $1$-Wasserstein distance from a nonnegative vector to itself is `0`. -/
theorem wassersteinVec_self {S : Type*} [Fintype S] [PseudoMetricSpace S] {p : S → ℝ}
    (hp : ∀ s, 0 ≤ p s) : wassersteinVec p p = 0 := by
  classical
  refine le_antisymm ?_ (wassersteinVec_nonneg p p)
  have hle := wassersteinVec_le_of_isDiscreteCoupling (MeasureTheory.isDiscreteCoupling_diag hp)
  have hzero : (∑ u : S, ∑ v : S, dist u v * (if u = v then p u else 0)) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
      by_cases huv : u = v
      · subst huv; simp
      · simp [huv]
  exact hle.trans_eq hzero

/-- Symmetry of `wassersteinVec`. -/
theorem wassersteinVec_comm {S : Type*} [Fintype S] [PseudoMetricSpace S] (p q : S → ℝ) :
    wassersteinVec p q = wassersteinVec q p := by
  have hset : {r : ℝ | ∃ γ : S → S → ℝ,
      MeasureTheory.IsDiscreteCoupling p q γ ∧ ∑ u, ∑ v, dist u v * γ u v = r} =
      {r : ℝ | ∃ γ : S → S → ℝ,
        MeasureTheory.IsDiscreteCoupling q p γ ∧ ∑ u, ∑ v, dist u v * γ u v = r} := by
    ext r
    constructor <;> rintro ⟨γ, hγ, rfl⟩ <;> refine ⟨fun u v ↦ γ v u, isDiscreteCoupling_symm hγ, ?_⟩
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [dist_comm]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [dist_comm]
  rw [wassersteinVec_def, wassersteinVec_def, hset]

/-- Nonnegative scalar homogeneity of `wassersteinVec`. -/
theorem wassersteinVec_smul {S : Type*} [Fintype S] [PseudoMetricSpace S] {c : ℝ} (hc : 0 ≤ c)
    (p q : S → ℝ) : wassersteinVec (c • p) (c • q) = c * wassersteinVec p q := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp only [zero_smul, zero_mul]
    exact wassersteinVec_self (p := (0 : S → ℝ)) (fun _ ↦ le_rfl)
  · have hset : {r : ℝ | ∃ γ : S → S → ℝ,
        MeasureTheory.IsDiscreteCoupling (c • p) (c • q) γ ∧ ∑ u, ∑ v, dist u v * γ u v = r} =
        ((c * ·) '' {r : ℝ | ∃ γ : S → S → ℝ,
          MeasureTheory.IsDiscreteCoupling p q γ ∧ ∑ u, ∑ v, dist u v * γ u v = r}) := by
      ext r
      constructor
      · rintro ⟨γ, hγ, rfl⟩
        refine ⟨∑ u, ∑ v, dist u v * (c⁻¹ * γ u v), ⟨fun u v ↦ c⁻¹ * γ u v, ⟨?_, ?_, ?_⟩, rfl⟩, ?_⟩
        · exact fun u v ↦ mul_nonneg (inv_nonneg.mpr hcpos.le) (hγ.nonneg u v)
        · intro u; rw [← Finset.mul_sum, hγ.sum_snd u, Pi.smul_apply, smul_eq_mul,
            inv_mul_cancel_left₀ hcpos.ne']
        · intro v; rw [← Finset.mul_sum, hγ.sum_fst v, Pi.smul_apply, smul_eq_mul,
            inv_mul_cancel_left₀ hcpos.ne']
        · simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
            rw [← mul_assoc, mul_comm c (dist u v), mul_assoc, mul_inv_cancel_left₀ hcpos.ne']
      · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
        refine ⟨fun u v ↦ c * γ u v, ⟨fun u v ↦ mul_nonneg hcpos.le (hγ.nonneg u v),
          fun u ↦ by rw [← Finset.mul_sum, hγ.sum_snd u]; rfl,
          fun v ↦ by rw [← Finset.mul_sum, hγ.sum_fst v]; rfl⟩, ?_⟩
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    rw [wassersteinVec_def, wassersteinVec_def, hset]
    by_cases hne : {r : ℝ | ∃ γ : S → S → ℝ,
        MeasureTheory.IsDiscreteCoupling p q γ ∧ ∑ u, ∑ v, dist u v * γ u v = r}.Nonempty
    · have hbd := wassersteinVec_bddBelow p q
      have hbd' : BddBelow ((c * ·) '' {r : ℝ | ∃ γ : S → S → ℝ,
          MeasureTheory.IsDiscreteCoupling p q γ ∧ ∑ u, ∑ v, dist u v * γ u v = r}) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨s, ⟨γ, hγ, rfl⟩, rfl⟩
        exact mul_nonneg hcpos.le (Finset.sum_nonneg fun u _ ↦
          Finset.sum_nonneg fun v _ ↦ mul_nonneg dist_nonneg (hγ.nonneg u v))
      refine le_antisymm ?_ ?_
      · rw [← div_le_iff₀' hcpos]
        refine le_csInf hne fun s hs ↦ ?_
        rw [div_le_iff₀' hcpos]
        exact csInf_le hbd' ⟨s, hs, rfl⟩
      · refine le_csInf (hne.image (c * ·)) ?_
        rintro _ ⟨s, hs, rfl⟩
        exact mul_le_mul_of_nonneg_left (csInf_le hbd hs) hcpos.le
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Set.image_empty, Real.sInf_empty, mul_zero]

/-- Existence of an optimal discrete coupling attaining `wassersteinVec p q` whenever `p, q ≥ 0`
and `∑ s, p s = ∑ s, q s`. -/
theorem exists_isDiscreteCoupling_wassersteinVec_eq {S : Type*} [Fintype S] [PseudoMetricSpace S]
    {p q : S → ℝ} (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s) (hmass : ∑ s, p s = ∑ s, q s) :
    ∃ γ : S → S → ℝ, MeasureTheory.IsDiscreteCoupling p q γ ∧
      ∑ u, ∑ v, dist u v * γ u v = wassersteinVec p q := by
  obtain ⟨γ₀, hγ₀⟩ := exists_isDiscreteCoupling_of_nonneg_of_sum_eq hp hq hmass
  have hcont : Continuous (fun γ : S → S → ℝ ↦ ∑ u, ∑ v, dist u v * γ u v) :=
    continuous_finsetSum _ fun u _ ↦ continuous_finsetSum _ fun v _ ↦
      continuous_const.mul ((continuous_apply v).comp (continuous_apply u))
  obtain ⟨γ, hγ, hmin⟩ := (MeasureTheory.isCompact_setOf_isDiscreteCoupling p q).exists_isMinOn
    ⟨γ₀, hγ₀⟩ hcont.continuousOn
  refine ⟨γ, hγ, le_antisymm ?_ (wassersteinVec_le_of_isDiscreteCoupling hγ)⟩
  refine le_csInf ⟨_, γ₀, hγ₀, rfl⟩ ?_
  rintro _ ⟨γ', hγ', rfl⟩
  exact isMinOn_iff.mp hmin γ' hγ'

end WassersteinVec

section Bridges

/-- View a finite probability distribution `hp : IsProbDist p` as an
`OptimalTransport.FiniteProbMeasure S`. -/
noncomputable def toFiniteProbMeasure {S : Type*} [Fintype S] {p : S → ℝ}
    (hp : IsProbDist p) : OptimalTransport.FiniteProbMeasure S where
  toFun := Finsupp.equivFunOnFinite.symm p
  nonneg s := hp.nonneg s
  sum_eq_one := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact hp.sum_eq_one

theorem toFiniteProbMeasure_def {S : Type*} [Fintype S] {p : S → ℝ} (hp : IsProbDist p) :
    toFiniteProbMeasure hp =
      ⟨Finsupp.equivFunOnFinite.symm p, hp.nonneg,
        by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; exact hp.sum_eq_one⟩ :=
  rfl

@[simp, grind =]
theorem toFiniteProbMeasure_toFun_apply {S : Type*} [Fintype S] {p : S → ℝ}
    (hp : IsProbDist p) (s : S) : (toFiniteProbMeasure hp).toFun s = p s :=
  rfl

/-- Integration against `toFiniteProbMeasure hp` coincides with the dot product `p ⬝ᵥ f`. -/
theorem integral_toFiniteProbMeasure {S : Type*} [Fintype S] {p : S → ℝ}
    (hp : IsProbDist p) (f : S → ℝ) : (toFiniteProbMeasure hp).integral f = p ⬝ᵥ f := by
  rw [OptimalTransport.FiniteProbMeasure.integral_def,
    Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  simp [dotProduct]

private lemma mapDomain_fst_apply {S : Type*} [Fintype S] (π : S × S →₀ ℝ) (u : S) :
    (π.mapDomain Prod.fst) u = ∑ v : S, π (u, v) := by
  classical
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fintype.sum_prod_type]
  calc
    ∑ x : S, ∑ y : S, Finsupp.single (x, y).1 (π (x, y)) u
        = ∑ x : S, (if x = u then ∑ y : S, π (x, y) else 0) :=
          Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x = u <;> simp [hx]
    _ = ∑ v : S, π (u, v) := by simp

private lemma mapDomain_snd_apply {S : Type*} [Fintype S] (π : S × S →₀ ℝ) (v : S) :
    (π.mapDomain Prod.snd) v = ∑ u : S, π (u, v) := by
  classical
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
    Fintype.sum_prod_type_right]
  calc
    ∑ y : S, ∑ x : S, Finsupp.single (x, y).2 (π (x, y)) v
        = ∑ y : S, (if y = v then ∑ x : S, π (x, y) else 0) :=
          Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y = v <;> simp [hy]
    _ = ∑ u : S, π (u, v) := by simp

/-- On a finite metric space, `wassersteinVec p q` agrees with
`OptimalTransport.FiniteProbMeasure.wassersteinDist`. -/
theorem wassersteinVec_eq_finiteProbMeasure_wassersteinDist {S : Type*} [Fintype S] [MetricSpace S]
    {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    wassersteinVec p q =
      OptimalTransport.FiniteProbMeasure.wassersteinDist
        (toFiniteProbMeasure hp) (toFiniteProbMeasure hq) := by
  classical
  have hset : {r : ℝ | ∃ γ : S → S → ℝ,
      MeasureTheory.IsDiscreteCoupling p q γ ∧ ∑ u, ∑ v, dist u v * γ u v = r} =
      {r : ℝ | ∃ π : S × S →₀ ℝ,
        OptimalTransport.FiniteProbMeasure.IsCoupling
          (toFiniteProbMeasure hp) (toFiniteProbMeasure hq) π ∧
          π.sum (fun z w ↦ w * dist z.1 z.2) = r} := by
    ext r
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      refine ⟨Finsupp.equivFunOnFinite.symm (Function.uncurry γ), ⟨?_, ?_, ?_⟩, ?_⟩
      · intro z; exact hγ.nonneg z.1 z.2
      · ext u; rw [mapDomain_fst_apply]; simpa using hγ.sum_snd u
      · ext v; rw [mapDomain_snd_apply]; simpa using hγ.sum_fst v
      · rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _), Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by simp [mul_comm]
    · rintro ⟨π, hπ, rfl⟩
      refine ⟨fun u v ↦ π (u, v), ⟨fun u v ↦ hπ.1 (u, v), fun u ↦ ?_, fun v ↦ ?_⟩, ?_⟩
      · have hu := congrArg (fun f : S →₀ ℝ ↦ f u) hπ.2.1
        rw [mapDomain_fst_apply] at hu
        exact hu
      · have hv := congrArg (fun f : S →₀ ℝ ↦ f v) hπ.2.2
        rw [mapDomain_snd_apply] at hv
        exact hv
      · rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _), Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
  rw [wassersteinVec_def, OptimalTransport.FiniteProbMeasure.wassersteinDist_def, hset]

/-- The `PMF`-induced measure `hp.toPMF.toMeasure` agrees with
`MeasureTheory.finiteProbMeasure id p`. -/
theorem toPMF_toMeasure_eq_finiteProbMeasure {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {p : S → ℝ} (hp : IsProbDist p) :
    hp.toPMF.toMeasure = MeasureTheory.finiteProbMeasure id p := by
  classical
  refine Measure.ext_of_singleton fun s ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s), hp.toPMF_apply,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
  rw [Finset.sum_eq_single s (fun i _ his ↦ by simp [Set.indicator_of_notMem, his]) (by simp)]
  simp

/-- For probability distributions `p, q` on a finite pseudometric space with measurable singletons,
`wassersteinVec p q` equals
`(TauCeti.wassersteinEDist 1 hp.toPMF.toMeasure hq.toPMF.toMeasure).toReal`. -/
theorem wassersteinVec_eq_wassersteinEDist_toReal {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [PseudoMetricSpace S] {p q : S → ℝ} (hp : IsProbDist p)
    (hq : IsProbDist q) :
    wassersteinVec p q =
      (TauCeti.wassersteinEDist 1 hp.toPMF.toMeasure hq.toPMF.toMeasure).toReal := by
  rw [toPMF_toMeasure_eq_finiteProbMeasure hp, toPMF_toMeasure_eq_finiteProbMeasure hq]
  obtain ⟨γ, hγ, hγeq⟩ := MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
    one_ne_zero ENNReal.one_ne_top (id : S → S) (id : S → S) hp hq
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, id_eq] at hγeq
  have hcost : ∀ W : S → S → ℝ, (∀ u v, 0 ≤ W u v) →
      (∑ u : S, ∑ v : S, ENNReal.ofReal (W u v) * edist u v) =
        ENNReal.ofReal (∑ u : S, ∑ v : S, dist u v * W u v) := by
    intro W hW
    rw [ENNReal.ofReal_sum_of_nonneg fun u _ ↦
      Finset.sum_nonneg fun v _ ↦ mul_nonneg dist_nonneg (hW u v)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun v _ ↦ mul_nonneg dist_nonneg (hW u v)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [edist_dist, ← ENNReal.ofReal_mul (hW u v), mul_comm]
  rw [hcost γ hγ.nonneg] at hγeq
  have hle1 : wassersteinVec p q ≤
      (TauCeti.wassersteinEDist 1 (MeasureTheory.finiteProbMeasure id p)
        (MeasureTheory.finiteProbMeasure id q)).toReal := by
    have h1 := wassersteinVec_le_of_isDiscreteCoupling hγ
    have h2 : (ENNReal.ofReal (∑ u, ∑ v, dist u v * γ u v)).toReal =
        ∑ u, ∑ v, dist u v * γ u v :=
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun u _ ↦
        Finset.sum_nonneg fun v _ ↦ mul_nonneg dist_nonneg (hγ.nonneg u v))
    rw [← h2, ← hγeq] at h1
    exact h1
  have hle2 : (TauCeti.wassersteinEDist 1 (MeasureTheory.finiteProbMeasure id p)
      (MeasureTheory.finiteProbMeasure id q)).toReal ≤ wassersteinVec p q := by
    obtain ⟨γ₀, hγ₀, hγ₀eq⟩ := exists_isDiscreteCoupling_wassersteinVec_eq
      hp.nonneg hq.nonneg (hp.sum_eq_one.trans hq.sum_eq_one.symm)
    have hbound := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
      one_ne_zero ENNReal.one_ne_top (id : S → S) (id : S → S) hγ₀
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, id_eq] at hbound
    rw [hcost γ₀ hγ₀.nonneg, hγ₀eq] at hbound
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rwa [ENNReal.toReal_ofReal (wassersteinVec_nonneg p q)] at hreal
  exact le_antisymm hle1 hle2

/-- Positive definiteness of `wassersteinVec` on a metric space for equal-mass nonnegative vectors.
-/
theorem wassersteinVec_eq_zero_iff {S : Type*} [Fintype S] [MetricSpace S] {p q : S → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s) (hmass : ∑ s, p s = ∑ s, q s) :
    wassersteinVec p q = 0 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ wassersteinVec_self hp⟩
  obtain ⟨γ, hγ, hγeq⟩ := exists_isDiscreteCoupling_wassersteinVec_eq hp hq hmass
  rw [h] at hγeq
  have hzero : ∀ u v : S, dist u v * γ u v = 0 := fun u v ↦ by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ mul_nonneg dist_nonneg (hγ.nonneg a b)).mp hγeq u
      (Finset.mem_univ u)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg dist_nonneg (hγ.nonneg u b)).mp h1 v (Finset.mem_univ v)
  have hoff : ∀ u v : S, u ≠ v → γ u v = 0 := fun u v huv ↦
    (mul_eq_zero.mp (hzero u v)).resolve_left (dist_pos.mpr huv).ne'
  ext s
  classical
  calc
    p s = ∑ v : S, γ s v := (hγ.sum_snd s).symm
    _ = γ s s := Finset.sum_eq_single s (fun v _ hvs ↦ hoff s v hvs.symm) (by simp)
    _ = ∑ u : S, γ u s :=
      (Finset.sum_eq_single s (fun u _ hus ↦ hoff u s hus) (by simp)).symm
    _ = q s := hγ.sum_fst s

end Bridges

section KantorovichRubinstein

/-- Weak duality: for any $1$-Lipschitz potential `f` and any equal-mass nonnegative vectors `p, q`,
`(p - q) ⬝ᵥ f ≤ wassersteinVec p q`. -/
theorem dotProduct_sub_le_wassersteinVec {S : Type*} [Fintype S] [PseudoMetricSpace S]
    {p q : S → ℝ} (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s) (hmass : ∑ s, p s = ∑ s, q s)
    {f : S → ℝ} (hf : IsLipOne f) : (p - q) ⬝ᵥ f ≤ wassersteinVec p q := by
  obtain ⟨γ₀, hγ₀⟩ := exists_isDiscreteCoupling_of_nonneg_of_sum_eq hp hq hmass
  refine le_csInf ⟨_, γ₀, hγ₀, rfl⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have hp_sum : ∑ u, p u * f u = ∑ u, ∑ v, f u * γ u v := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← hγ.sum_snd u, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
  have hq_sum : ∑ v, q v * f v = ∑ u, ∑ v, f v * γ u v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← hγ.sum_fst v, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
  have hdiff : (p - q) ⬝ᵥ f = ∑ u, ∑ v, (f u - f v) * γ u v := by
    rw [sub_dotProduct, dotProduct, dotProduct, hp_sum, hq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hdiff]
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hf u v)) (hγ.nonneg u v)

/-- Symmetric weak duality: `|(p - q) ⬝ᵥ f| ≤ wassersteinVec p q` for `IsLipOne f`. -/
theorem abs_dotProduct_sub_le_wassersteinVec {S : Type*} [Fintype S] [PseudoMetricSpace S]
    {p q : S → ℝ} (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s) (hmass : ∑ s, p s = ∑ s, q s)
    {f : S → ℝ} (hf : IsLipOne f) : |(p - q) ⬝ᵥ f| ≤ wassersteinVec p q := by
  refine abs_le.mpr ⟨?_, dotProduct_sub_le_wassersteinVec hp hq hmass hf⟩
  have hneg := dotProduct_sub_le_wassersteinVec hp hq hmass hf.neg
  rw [dotProduct_neg] at hneg
  linarith

private theorem exists_isLipOne_wassersteinVec_le_dotProduct_of_isProbDist {S : Type*} [Fintype S]
    [PseudoMetricSpace S] {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    ∃ f : S → ℝ, IsLipOne f ∧ wassersteinVec p q ≤ (p - q) ⬝ᵥ f := by
  have : Nonempty S := hp.nonempty
  let μS : PMF S := hp.toPMF
  let νS : PMF S := hq.toPMF
  let c : S × S → ℝ := fun z ↦ dist z.1 z.2
  obtain ⟨A, φ, ψ, -, hfeas, hdual_eq⟩ := TauCeti.exists_cost_eq_finiteDualValue c μS νS
  let f : S → ℝ := fun r ↦ Finset.univ.inf' Finset.univ_nonempty (fun s ↦ dist r s - ψ s)
  have hf : IsLipOne f := by
    intro r₁ r₂
    have hle : ∀ u v : S, f u - f v ≤ dist u v := fun u v ↦ by
      rw [sub_le_iff_le_add]
      obtain ⟨s, -, hs⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun s ↦ dist v s - ψ s)
      have hfu : f u ≤ dist u s - ψ s :=
        Finset.inf'_le (fun s ↦ dist u s - ψ s) (Finset.mem_univ s)
      have htri := dist_triangle u v s
      linarith
    exact abs_le.mpr ⟨by linarith [hle r₂ r₁, dist_comm r₁ r₂], hle r₁ r₂⟩
  have hφf : ∀ r : S, φ r ≤ f r := fun r ↦
    Finset.le_inf' Finset.univ_nonempty (fun s ↦ dist r s - ψ s) fun s _ ↦ by
      linarith [hfeas r s]
  have hψf : ∀ s : S, ψ s ≤ -f s := fun s ↦ by
    have h := Finset.inf'_le (fun t ↦ dist s t - ψ t) (Finset.mem_univ s)
    rw [dist_self, zero_sub] at h
    change f s ≤ -ψ s at h
    linarith
  have hA_cpl : MeasureTheory.IsDiscreteCoupling p q (fun u v ↦ A.toRealFun (u, v)) :=
    ⟨fun u v ↦ A.toRealFun_nonneg (u, v),
     fun u ↦ by rw [A.sum_toRealFun_row u]; exact hp.toReal_toPMF_apply u,
     fun v ↦ by rw [A.sum_toRealFun_col v]; exact hq.toReal_toPMF_apply v⟩
  have hW_le_cost : wassersteinVec p q ≤ A.cost c := by
    refine (wassersteinVec_le_of_isDiscreteCoupling hA_cpl).trans_eq ?_
    rw [TauCeti.TransportMatrix.cost_def, Fintype.sum_prod_type]
  have hdual_le : TauCeti.finiteDualValue μS νS φ ψ ≤ (p - q) ⬝ᵥ f := by
    rw [TauCeti.finiteDualValue_def, sub_dotProduct, dotProduct, dotProduct]
    have h1 : ∑ r, (μS r).toReal * φ r ≤ ∑ r, p r * f r :=
      Finset.sum_le_sum fun r _ ↦ by
        rw [hp.toReal_toPMF_apply r]
        exact mul_le_mul_of_nonneg_left (hφf r) (hp.nonneg r)
    have h2 : ∑ s, (νS s).toReal * ψ s ≤ -∑ s, q s * f s := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [hq.toReal_toPMF_apply s, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (hψf s) (hq.nonneg s)
    linarith
  exact ⟨f, hf, hW_le_cost.trans (hdual_eq.trans_le hdual_le)⟩

/-- Finite Kantorovich--Rubinstein duality over bounded $1$-Lipschitz potentials for equal-mass
nonnegative vectors. -/
theorem wassersteinVec_eq_sSup_isBoundedLipPot {S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] {p q : S → ℝ} (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s)
    (hmass : ∑ s, p s = ∑ s, q s) :
    wassersteinVec p q =
      sSup {r : ℝ | ∃ f : S → ℝ, IsBoundedLipPot f ∧ (p - q) ⬝ᵥ f = r} := by
  have hne : {r : ℝ | ∃ f : S → ℝ, IsBoundedLipPot f ∧ (p - q) ⬝ᵥ f = r}.Nonempty :=
    ⟨0, 0, isBoundedLipPot_zero, dotProduct_zero _⟩
  have hbd : ∀ r ∈ {r : ℝ | ∃ f : S → ℝ, IsBoundedLipPot f ∧ (p - q) ⬝ᵥ f = r},
      r ≤ wassersteinVec p q := by
    rintro r ⟨f, hf, rfl⟩
    exact dotProduct_sub_le_wassersteinVec hp hq hmass hf.isLipOne
  refine le_antisymm ?_ (csSup_le hne hbd)
  set M : ℝ := ∑ s, p s
  by_cases hM : M = 0
  · have hp0 : p = 0 := funext fun s ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hp i).mp hM s (Finset.mem_univ s)
    have hq0 : q = 0 := funext fun s ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hq i).mp
        (hmass.symm.trans hM) s (Finset.mem_univ s)
    have hW0 : wassersteinVec p q = 0 := by
      rw [hp0, hq0]
      exact wassersteinVec_self (p := (0 : S → ℝ)) (fun _ ↦ le_rfl)
    rw [hW0]
    exact le_csSup ⟨wassersteinVec p q, hbd⟩ ⟨0, isBoundedLipPot_zero, dotProduct_zero _⟩
  · have hMpos : 0 < M := lt_of_le_of_ne (Finset.sum_nonneg fun s _ ↦ hp s) (Ne.symm hM)
    have hp' : IsProbDist (M⁻¹ • p) :=
      ⟨fun s ↦ mul_nonneg (inv_nonneg.mpr hMpos.le) (hp s), by
        simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, show ∑ s, p s = M from rfl,
          inv_mul_cancel₀ hMpos.ne']⟩
    have hq' : IsProbDist (M⁻¹ • q) :=
      ⟨fun s ↦ mul_nonneg (inv_nonneg.mpr hMpos.le) (hq s), by
        simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hmass, inv_mul_cancel₀ hMpos.ne']⟩
    obtain ⟨f, hf, hfle⟩ := exists_isLipOne_wassersteinVec_le_dotProduct_of_isProbDist hp' hq'
    obtain ⟨g, hg, hgf⟩ := hf.exists_shift_isBoundedLipPot
    have hW : wassersteinVec p q = M * wassersteinVec (M⁻¹ • p) (M⁻¹ • q) := by
      have hp_eq : p = M • (M⁻¹ • p) := by rw [smul_smul, mul_inv_cancel₀ hMpos.ne', one_smul]
      have hq_eq : q = M • (M⁻¹ • q) := by rw [smul_smul, mul_inv_cancel₀ hMpos.ne', one_smul]
      conv_lhs => rw [hp_eq, hq_eq]
      exact wassersteinVec_smul hMpos.le _ _
    have hdot : (p - q) ⬝ᵥ g = M * ((M⁻¹ • p - M⁻¹ • q) ⬝ᵥ f) := by
      rw [dotProduct_sub_eq_of_sum_eq hmass hgf]
      have hsm : p - q = M • (M⁻¹ • p - M⁻¹ • q) := by
        simp only [smul_sub, smul_smul, mul_inv_cancel₀ hMpos.ne', one_smul]
      rw [hsm, smul_dotProduct, smul_eq_mul]
    refine le_trans ?_ (le_csSup ⟨wassersteinVec p q, hbd⟩ ⟨g, hg, rfl⟩)
    rw [hW, hdot]
    exact mul_le_mul_of_nonneg_left hfle hMpos.le

/-- Dual attainment: there exists a bounded $1$-Lipschitz potential `f` attaining
`(p - q) ⬝ᵥ f = wassersteinVec p q`. -/
theorem exists_isBoundedLipPot_wassersteinVec_eq {S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] {p q : S → ℝ} (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s)
    (hmass : ∑ s, p s = ∑ s, q s) :
    ∃ f : S → ℝ, IsBoundedLipPot f ∧ (p - q) ⬝ᵥ f = wassersteinVec p q := by
  have hcont : Continuous (fun f : S → ℝ ↦ (p - q) ⬝ᵥ f) :=
    continuous_finsetSum _ fun s _ ↦ continuous_const.mul (continuous_apply s)
  obtain ⟨f, hf, hmax⟩ := (isCompact_setOf_isBoundedLipPot S).exists_isMaxOn
    ⟨0, isBoundedLipPot_zero⟩ hcont.continuousOn
  refine ⟨f, hf, ?_⟩
  rw [wassersteinVec_eq_sSup_isBoundedLipPot hp hq hmass]
  refine le_antisymm (le_csSup ⟨(p - q) ⬝ᵥ f, ?_⟩ ⟨f, hf, rfl⟩)
      (csSup_le ⟨_, 0, isBoundedLipPot_zero, rfl⟩ ?_)
  · rintro _ ⟨g, hg, rfl⟩
    exact isMaxOn_iff.mp hmax g hg
  · rintro _ ⟨g, hg, rfl⟩
    exact isMaxOn_iff.mp hmax g hg

/-- Unbounded $1$-Lipschitz dual representation of `wassersteinVec`. -/
theorem wassersteinVec_eq_sSup_isLipOne {S : Type*} [Fintype S] [PseudoMetricSpace S]
    {p q : S → ℝ} (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s) (hmass : ∑ s, p s = ∑ s, q s) :
    wassersteinVec p q = sSup {r : ℝ | ∃ f : S → ℝ, IsLipOne f ∧ (p - q) ⬝ᵥ f = r} := by
  by_cases hne : Nonempty S
  · have hbd : ∀ r ∈ {r : ℝ | ∃ f : S → ℝ, IsLipOne f ∧ (p - q) ⬝ᵥ f = r},
        r ≤ wassersteinVec p q := by
      rintro r ⟨f, hf, rfl⟩
      exact dotProduct_sub_le_wassersteinVec hp hq hmass hf
    obtain ⟨f, hf, hfeq⟩ := exists_isBoundedLipPot_wassersteinVec_eq hp hq hmass
    refine le_antisymm ?_ (csSup_le ⟨0, 0, isLipOne_zero, dotProduct_zero _⟩ hbd)
    rw [← hfeq]
    exact le_csSup ⟨wassersteinVec p q, hbd⟩ ⟨f, hf.isLipOne, rfl⟩
  · have hE : IsEmpty S := not_nonempty_iff.mp hne
    have hpq : p = q := funext fun s ↦ False.elim (hE.false s)
    subst hpq
    have h0 : ∀ s, 0 ≤ p s := hp
    rw [wassersteinVec_self h0]
    have hset : {r : ℝ | ∃ f : S → ℝ, IsLipOne f ∧ (p - p) ⬝ᵥ f = r} = {0} := by
      ext r
      simp only [sub_self, zero_dotProduct, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, isLipOne_zero, hr.symm⟩⟩
    rw [hset, csSup_singleton]

/-- Triangle inequality for `wassersteinVec` on equal-mass nonnegative vectors. -/
theorem wassersteinVec_triangle {S : Type*} [Fintype S] [PseudoMetricSpace S] {p r q : S → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hr : ∀ s, 0 ≤ r s) (hq : ∀ s, 0 ≤ q s)
    (hpr : ∑ s, p s = ∑ s, r s) (hrq : ∑ s, r s = ∑ s, q s) :
    wassersteinVec p q ≤ wassersteinVec p r + wassersteinVec r q := by
  by_cases hne : Nonempty S
  · obtain ⟨f, hf, hfeq⟩ := exists_isBoundedLipPot_wassersteinVec_eq hp hq (hpr.trans hrq)
    rw [← hfeq, show p - q = (p - r) + (r - q) by ext s; simp [sub_add_sub_cancel],
      add_dotProduct]
    exact add_le_add (dotProduct_sub_le_wassersteinVec hp hr hpr hf.isLipOne)
      (dotProduct_sub_le_wassersteinVec hr hq hrq hf.isLipOne)
  · have hE : IsEmpty S := not_nonempty_iff.mp hne
    have h1 : p = q := funext fun s ↦ False.elim (hE.false s)
    subst h1
    rw [wassersteinVec_self hp]
    exact add_nonneg (wassersteinVec_nonneg p r) (wassersteinVec_nonneg r p)

end KantorovichRubinstein

section DiscreteAndTV

private lemma tvDistVec_eq_dotProduct_ite_of_sum_eq {S : Type*} [Fintype S] {p q : S → ℝ}
    (hmass : ∑ s, p s = ∑ s, q s) :
    (p - q) ⬝ᵥ (fun s ↦ if q s ≤ p s then (1 : ℝ) else 0) = tvDistVec p q := by
  classical
  have hzero : ∑ s, (p s - q s) = 0 := by rw [Finset.sum_sub_distrib, hmass, sub_self]
  have hpos : ∑ s ∈ Finset.univ.filter (fun s ↦ q s ≤ p s), |p s - q s| =
      ∑ s ∈ Finset.univ.filter (fun s ↦ q s ≤ p s), (p s - q s) :=
    Finset.sum_congr rfl fun s hs ↦
      abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hs).2)
  have hneg : ∑ s ∈ (Finset.univ.filter (fun s ↦ q s ≤ p s))ᶜ, |p s - q s| =
      -∑ s ∈ (Finset.univ.filter (fun s ↦ q s ≤ p s))ᶜ, (p s - q s) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ abs_of_neg (sub_neg.mpr ?_)
    by_contra hle
    exact (Finset.mem_compl.mp hs) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, not_lt.mp hle⟩)
  have hsum : ∑ s, |p s - q s| =
      2 * ∑ s ∈ Finset.univ.filter (fun s ↦ q s ≤ p s), (p s - q s) := by
    rw [← Finset.sum_add_sum_compl (Finset.univ.filter (fun s ↦ q s ≤ p s))
        (fun s ↦ |p s - q s|), hpos, hneg]
    linarith [Finset.sum_add_sum_compl (Finset.univ.filter (fun s ↦ q s ≤ p s))
      (fun s ↦ p s - q s)]
  rw [dotProduct, tvDistVec_apply, hsum]
  calc
    ∑ s, (p - q) s * (if q s ≤ p s then (1 : ℝ) else 0)
        = ∑ s ∈ Finset.univ.filter (fun s ↦ q s ≤ p s), (p s - q s) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          dsimp only [Pi.sub_apply]
          split_ifs <;> simp
    _ = (1 / 2 : ℝ) * (2 * ∑ s ∈ Finset.univ.filter (fun s ↦ q s ≤ p s), (p s - q s)) := by
          ring

/-- Under the discrete metric (`r ≠ s → dist r s = 1`), `wassersteinVec p q` equals `tvDistVec p q`
for any equal-mass nonnegative vectors `p, q`. -/
theorem wassersteinVec_eq_tvDistVec_of_discrete {S : Type*} [Fintype S] [PseudoMetricSpace S]
    (hdisc : ∀ ⦃r s : S⦄, r ≠ s → dist r s = 1) {p q : S → ℝ} (hp : ∀ s, 0 ≤ p s)
    (hq : ∀ s, 0 ≤ q s) (hmass : ∑ s, p s = ∑ s, q s) :
    wassersteinVec p q = tvDistVec p q := by
  classical
  refine le_antisymm ?_ ?_
  · rw [wassersteinVec_eq_sSup_isLipOne hp hq hmass]
    refine csSup_le ⟨0, 0, isLipOne_zero, dotProduct_zero _⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    by_cases hne : Nonempty S
    · obtain ⟨smin, -, hsmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
      obtain ⟨smax, -, hsmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
      let c : ℝ := (f smin + f smax) / 2
      have hosc : f smax - f smin ≤ 1 := by
        by_cases hEq : smax = smin
        · rw [hEq, sub_self]; exact zero_le_one
        · exact (le_abs_self _).trans ((hf smax smin).trans_eq (hdisc hEq))
      have hbound : ∀ s, |f s - c| ≤ (1 / 2 : ℝ) := fun s ↦ by
        have hlo : f smin ≤ f s := hsmin ▸ Finset.inf'_le f (Finset.mem_univ s)
        have hhi : f s ≤ f smax := hsmax ▸ Finset.le_sup' f (Finset.mem_univ s)
        rw [abs_le]
        dsimp only [c]
        constructor <;> linarith
      have hshift : (p - q) ⬝ᵥ f = (p - q) ⬝ᵥ (fun s ↦ f s - c) :=
        (dotProduct_sub_eq_of_sum_eq hmass fun r s ↦ by ring).symm
      rw [hshift, dotProduct, tvDistVec_apply]
      calc
        ∑ s, (p s - q s) * (f s - c)
            ≤ ∑ s, |(p s - q s) * (f s - c)| := Finset.sum_le_sum fun s _ ↦ le_abs_self _
        _ ≤ ∑ s, |p s - q s| * (1 / 2 : ℝ) := Finset.sum_le_sum fun s _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbound s) (abs_nonneg _)
        _ = (1 / 2 : ℝ) * ∑ s, |p s - q s| := by rw [← Finset.sum_mul, mul_comm]
    · have hE : IsEmpty S := not_nonempty_iff.mp hne
      simp [tvDistVec_apply]
  · let f₀ : S → ℝ := fun s ↦ if q s ≤ p s then 1 else 0
    have hf₀ : IsLipOne f₀ := fun r s ↦ by
      by_cases hrs : r = s
      · subst hrs; simp
      · rw [hdisc hrs]
        dsimp only [f₀]
        split_ifs <;> norm_num
    rw [← tvDistVec_eq_dotProduct_ite_of_sum_eq hmass]
    exact dotProduct_sub_le_wassersteinVec hp hq hmass hf₀

/-- Under the discrete metric, `wassersteinVec p q` equals the supremum of `(p - q) ⬝ᵥ f` over
unit-box potentials `0 ≤ f s ≤ 1`. -/
theorem wassersteinVec_eq_sSup_unitBox_of_discrete {S : Type*} [Fintype S] [PseudoMetricSpace S]
    (hdisc : ∀ ⦃r s : S⦄, r ≠ s → dist r s = 1) {p q : S → ℝ} (hp : ∀ s, 0 ≤ p s)
    (hq : ∀ s, 0 ≤ q s) (hmass : ∑ s, p s = ∑ s, q s) :
    wassersteinVec p q =
      sSup {r : ℝ | ∃ f : S → ℝ, (∀ s, 0 ≤ f s ∧ f s ≤ 1) ∧ (p - q) ⬝ᵥ f = r} := by
  have hsub : ∀ f : S → ℝ, (∀ s, 0 ≤ f s ∧ f s ≤ 1) → IsLipOne f := fun f hf r s ↦ by
    by_cases hrs : r = s
    · subst hrs; simp
    · rw [hdisc hrs, abs_le]
      constructor <;> linarith [(hf r).1, (hf r).2, (hf s).1, (hf s).2]
  have hbd : ∀ r ∈ {r : ℝ | ∃ f : S → ℝ, (∀ s, 0 ≤ f s ∧ f s ≤ 1) ∧ (p - q) ⬝ᵥ f = r},
      r ≤ wassersteinVec p q := by
    rintro r ⟨f, hf, rfl⟩
    exact dotProduct_sub_le_wassersteinVec hp hq hmass (hsub f hf)
  refine le_antisymm ?_ (csSup_le ⟨0, 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, dotProduct_zero _⟩ hbd)
  classical
  let f₀ : S → ℝ := fun s ↦ if q s ≤ p s then 1 else 0
  have hf₀ : ∀ s, 0 ≤ f₀ s ∧ f₀ s ≤ 1 := fun s ↦ by
    dsimp only [f₀]; split_ifs <;> norm_num
  rw [wassersteinVec_eq_tvDistVec_of_discrete hdisc hp hq hmass,
    ← tvDistVec_eq_dotProduct_ite_of_sum_eq hmass]
  exact le_csSup ⟨wassersteinVec p q, hbd⟩ ⟨f₀, hf₀, rfl⟩

/-- General upper bound: `wassersteinVec p q ≤ stateDiam S * tvDistVec p q`. -/
theorem wassersteinVec_le_stateDiam_mul_tvDistVec {S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] {p q : S → ℝ} (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s)
    (hmass : ∑ s, p s = ∑ s, q s) : wassersteinVec p q ≤ stateDiam S * tvDistVec p q := by
  obtain ⟨f, hf, hfeq⟩ := exists_isBoundedLipPot_wassersteinVec_eq hp hq hmass
  have hshift : (p - q) ⬝ᵥ f = (p - q) ⬝ᵥ (fun s ↦ f s - stateDiam S / 2) :=
    (dotProduct_sub_eq_of_sum_eq hmass fun r s ↦ by ring).symm
  have hbound : ∀ s, |f s - stateDiam S / 2| ≤ stateDiam S / 2 := fun s ↦ by
    rw [abs_le]
    constructor <;> linarith [hf.nonneg s, hf.le_stateDiam s]
  rw [← hfeq, hshift, dotProduct, tvDistVec_apply]
  calc
    ∑ s, (p s - q s) * (f s - stateDiam S / 2)
        ≤ ∑ s, |(p s - q s) * (f s - stateDiam S / 2)| := Finset.sum_le_sum fun _ _ ↦ le_abs_self _
    _ ≤ ∑ s, |p s - q s| * (stateDiam S / 2) := Finset.sum_le_sum fun s _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbound s) (abs_nonneg _)
    _ = stateDiam S * ((1 / 2 : ℝ) * ∑ s, |p s - q s|) := by
          rw [← Finset.sum_mul]; ring

/-- Diameter-$\ell^1$ bound: `wassersteinVec p q ≤ (stateDiam S / 2) * ∑ s, |p s - q s|`. -/
theorem wassersteinVec_le_half_stateDiam_mul_l1 {S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] {p q : S → ℝ} (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s)
    (hmass : ∑ s, p s = ∑ s, q s) :
    wassersteinVec p q ≤ (stateDiam S / 2) * ∑ s, |p s - q s| := by
  calc
    wassersteinVec p q ≤ stateDiam S * tvDistVec p q :=
      wassersteinVec_le_stateDiam_mul_tvDistVec hp hq hmass
    _ = (stateDiam S / 2) * ∑ s, |p s - q s| := by rw [tvDistVec_apply]; ring

end DiscreteAndTV

end Papers.arxiv_2512_16634
