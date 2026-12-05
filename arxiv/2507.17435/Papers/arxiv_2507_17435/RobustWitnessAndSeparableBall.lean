module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye-Chao Liu, Jannis Halbey, Sebastian
   Pokutta, Sébastien Designolle, "Unified Toolbox for Multipartite Entanglement Certification",
   arXiv:2507.17435 (v3), https://arxiv.org/abs/2507.17435, DOI:
   https://doi.org/10.1103/tfsh-lwdj. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17435.DistanceAndWitness

import Mathlib.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Robust Entanglement Witnesses and Separable-Ball Extrapolation

Pure-state `ε`-net discretization error bounds, rigorous entanglement witnesses with error control
and anchor-quality analysis, white-noise robustness thresholds, separable-ball extrapolation, and
an explicit `n`-qubit separable ball (`arXiv:2507.17435v3`), proved under standard Lean axioms.

## Main declarations

- **Pure-state `ε`-nets and discretization bounds**: `IsSeparablePureNet`,
  `IsSeparablePureNet.convexHull_subset`, `IsSeparablePureNet.exists_mem_convexHull_norm_sub_le`,
  `exists_isMinOn_norm_sub_convexHull`, and `norm_sub_minOn_convexHull_bounds`.
- **Centered shrinking and robust entanglement witnesses**: `IsCenteredSeparableShrink`,
  `isCenteredSeparableShrink_one`, `isCenteredSeparableShrink_zero`,
  `re_trace_mul_centeredShrink`, `robustWitness`, `isHermitian_robustWitness`,
  `re_trace_robustWitness_mul_nonneg`, `re_trace_sub_mul_ge_of_isSeparablePureNet`,
  `certifiesKEntanglement_robustWitness_iff`,
  `certifiesKEntanglement_robustWitness_closestSeparableState`, and
  `certifiesKEntanglement_robustWitness_of_near_closest`.
- **Two-qubit counterexamples**: `twoQubitPhiPlus`, `isKEntangled_twoQubitPhiPlus`,
  `exists_errata_robustWitness_maximization_counterexample`, and
  `exists_errata_robustWitness_bad_anchor_counterexample`.
- **White-noise robustness and separable-ball extrapolation**: `whiteNoiseState`,
  `whiteNoiseState_reparam`, `whiteNoiseThreshold`, `isLeast_whiteNoiseThreshold`,
  `IsSeparableBallRadius`, `whiteNoiseState_mem_kSeparableStates_of_isSeparableBallRadius_le`,
  `whiteNoiseState_mem_kSeparableStates_of_isSeparableBallRadius`, `isSeparableBallRadius_nQubit`,
  and `whiteNoiseThreshold_twoQubitPhiPlus_eq`.

## Source correspondence

Read against `LHPD25_v3.tex` (`arXiv:2507.17435v3`):
- Lines 309-319 (`Eq. (6)`): `IsSeparablePureNet`, `IsSeparablePureNet.convexHull_subset`,
  `IsSeparablePureNet.exists_mem_convexHull_norm_sub_le`, and
  `norm_sub_minOn_convexHull_bounds`.
- Lines 321-335 and Appendix D (`\label{prop:witness_robust}`, `\eqref{eq:witness_robust}`,
  lines 1515-1538): `IsCenteredSeparableShrink`,
  `re_trace_mul_centeredShrink`, `robustWitness`, `re_trace_robustWitness_mul_nonneg`,
  `certifiesKEntanglement_robustWitness_iff`,
  `certifiesKEntanglement_robustWitness_closestSeparableState`, and
  `certifiesKEntanglement_robustWitness_of_near_closest`.
- Lines 343-360 and Appendix E (`\label{prop:sep_ball_Id}`,
  lines 1542-1574): `whiteNoiseState`, `whiteNoiseState_reparam`, `whiteNoiseThreshold`,
  `isLeast_whiteNoiseThreshold`, `IsSeparableBallRadius`,
  `whiteNoiseState_mem_kSeparableStates_of_isSeparableBallRadius`, and
  `isSeparableBallRadius_nQubit`.

## Formalization notes

- Appendix D (`\label{App:proof_robust}`, lines 1517-1533) uses a maximization LMO convention
  and downward inequalities when bounding `Tr(Λ τ)`, which does not yield `0 ≤ Tr(W τ)` over
  `𝒮_k` (`exists_errata_robustWitness_maximization_counterexample`). Replacing maximization by
  minimization over `S` yields valid witnesses; moreover, anchor proximity to the closest
  separable state is essential (`exists_errata_robustWitness_bad_anchor_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_17435

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Pure-state `ε`-nets and discretization error bound -/

section PureEpsilonNet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A set `S` is an `ε`-net of `kSeparablePureStates α k` if `0 < ε`,
`S ⊆ kSeparablePureStates α k`, and every `ψ ∈ kSeparablePureStates α k` lies within
Frobenius distance `ε` of some `φ ∈ S`. -/
def IsSeparablePureNet (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ) (ε : ℝ)
    (S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)) : Prop :=
  0 < ε ∧ S ⊆ kSeparablePureStates α k ∧
    ∀ ψ ∈ kSeparablePureStates α k, ∃ φ ∈ S, ‖ψ - φ‖ ≤ ε

/-- Definitional equation for `IsSeparablePureNet`. -/
theorem isSeparablePureNet_def (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ) (ε : ℝ)
    (S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)) :
    IsSeparablePureNet α k ε S =
      (0 < ε ∧ S ⊆ kSeparablePureStates α k ∧
        ∀ ψ ∈ kSeparablePureStates α k, ∃ φ ∈ S, ‖ψ - φ‖ ≤ ε) := by rfl

/-- Characterization of `IsSeparablePureNet`. -/
theorem isSeparablePureNet_iff {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ} {ε : ℝ}
    {S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)} :
    IsSeparablePureNet α k ε S ↔
      0 < ε ∧ S ⊆ kSeparablePureStates α k ∧
        ∀ ψ ∈ kSeparablePureStates α k, ∃ φ ∈ S, ‖ψ - φ‖ ≤ ε := by rfl

/-- Strict positivity of the net radius `ε` in `IsSeparablePureNet`. -/
theorem IsSeparablePureNet.pos {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ} {ε : ℝ}
    {S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)} (hS : IsSeparablePureNet α k ε S) : 0 < ε :=
  hS.1

/-- Every point of a separable pure `ε`-net is a `k`-separable pure state. -/
theorem IsSeparablePureNet.subset_pure {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ} {ε : ℝ}
    {S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)} (hS : IsSeparablePureNet α k ε S) :
    S ⊆ kSeparablePureStates α k := hS.2.1

/-- Covering property of a separable pure `ε`-net. -/
theorem IsSeparablePureNet.approx {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ} {ε : ℝ}
    {S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)} (hS : IsSeparablePureNet α k ε S)
    {ψ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hψ : ψ ∈ kSeparablePureStates α k) :
    ∃ φ ∈ S, ‖ψ - φ‖ ≤ ε := hS.2.2 ψ hψ

/-- The real convex hull of any subset of `kSeparablePureStates α k` is contained in
`kSeparableStates α k`. -/
theorem convexHull_subset_kSeparableStates_of_subset {α : ι → Type*} [∀ i, Fintype (α i)]
    {k : ℕ} {S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)} (hS : S ⊆ kSeparablePureStates α k) :
    convexHull ℝ S ⊆ kSeparableStates α k := by
  rw [kSeparableStates_def]; exact convexHull_mono hS

/-- The real convex hull of a pure-state `ε`-net is contained in `kSeparableStates α k`. -/
theorem IsSeparablePureNet.convexHull_subset {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ε : ℝ} {S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)} (hS : IsSeparablePureNet α k ε S) :
    convexHull ℝ S ⊆ kSeparableStates α k :=
  convexHull_subset_kSeparableStates_of_subset hS.subset_pure

/-- Every `k`-separable mixed state lies within Frobenius distance `ε` of `convexHull ℝ S`. -/
theorem IsSeparablePureNet.exists_mem_convexHull_norm_sub_le {α : ι → Type*}
    [∀ i, Fintype (α i)] {k : ℕ} {ε : ℝ} {S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)}
    (hS : IsSeparablePureNet α k ε S) {σ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    (hσ : σ ∈ kSeparableStates α k) :
    ∃ σ' ∈ convexHull ℝ S, ‖σ - σ'‖ ≤ ε := by
  classical
  rw [mem_kSeparableStates_iff] at hσ
  obtain ⟨κ, _, w, ψ, hw_nn, hw_sum, hψ_mem, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hσ
  choose φ hφ_mem hφ_dist using fun i ↦ hS.approx (hψ_mem i)
  refine ⟨∑ i, w i • φ i, (convex_convexHull ℝ S).sum_mem (fun i _ ↦ hw_nn i) hw_sum
    (fun i _ ↦ subset_convexHull ℝ S (hφ_mem i)), ?_⟩
  rw [← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  calc
    ‖∑ i, w i • (ψ i - φ i)‖ ≤ ∑ i, ‖w i • (ψ i - φ i)‖ := norm_sum_le _ _
    _ = ∑ i, w i * ‖ψ i - φ i‖ := Finset.sum_congr rfl fun i _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hw_nn i)]
    _ ≤ ∑ i, w i * ε := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hφ_dist i) (hw_nn i)
    _ = ε := by rw [← Finset.sum_mul, hw_sum, one_mul]

/-- Any separable pure `ε`-net on a nonempty system with `k ≤ Fintype.card ι` is nonempty. -/
theorem IsSeparablePureNet.nonempty_of_le {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] {k : ℕ} {ε : ℝ} {S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)}
    (hS : IsSeparablePureNet α k ε S) (hk : k ≤ Fintype.card ι) : S.Nonempty := by
  obtain ⟨ψ, hψ⟩ := nonempty_kSeparablePureStates α hk
  obtain ⟨φ, hφ, _⟩ := hS.approx hψ
  exact ⟨φ, hφ⟩

/-- When `S` is compact and `k ≤ Fintype.card ι` on a nonempty system, the discretized Frobenius
distance problem over `convexHull ℝ S` attains its minimum. -/
theorem exists_isMinOn_norm_sub_convexHull {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] {k : ℕ} {ε : ℝ} {S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)}
    (hS : IsSeparablePureNet α k ε S) (hSc : IsCompact S) (hk : k ≤ Fintype.card ι)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    ∃ σ_ε ∈ convexHull ℝ S, IsMinOn (fun τ ↦ ‖ρ - τ‖) (convexHull ℝ S) σ_ε :=
  hSc.convexHull.exists_isMinOn (hS.nonempty_of_le hk).convexHull (by fun_prop)

/-- Discretization error bound for the closest-separable-state distance over a pure-state `ε`-net:
any minimizer `σ_ε ∈ convexHull ℝ S` satisfies
`0 ≤ ‖ρ - σ_ε‖ - ‖ρ - closestSeparableState α k ρ‖ ≤ ε`. -/
theorem norm_sub_minOn_convexHull_bounds {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] {k : ℕ} {ε : ℝ} {S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)}
    (hS : IsSeparablePureNet α k ε S) (hk : k ≤ Fintype.card ι)
    {ρ σ_ε : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hσ_mem : σ_ε ∈ convexHull ℝ S)
    (hσ_min : IsMinOn (fun τ ↦ ‖ρ - τ‖) (convexHull ℝ S) σ_ε) :
    0 ≤ ‖ρ - σ_ε‖ - ‖ρ - closestSeparableState α k ρ‖ ∧
      ‖ρ - σ_ε‖ - ‖ρ - closestSeparableState α k ρ‖ ≤ ε := by
  have hlo : ‖ρ - closestSeparableState α k ρ‖ ≤ ‖ρ - σ_ε‖ :=
    norm_sub_closestSeparableState_le α hk ρ (hS.convexHull_subset hσ_mem)
  obtain ⟨σ', hσ'_mem, hσ'_dist⟩ :=
    hS.exists_mem_convexHull_norm_sub_le (closestSeparableState_mem α hk ρ)
  have hup : ‖ρ - σ_ε‖ ≤ ‖ρ - σ'‖ := hσ_min hσ'_mem
  have htri : ‖ρ - σ'‖ ≤ ‖ρ - closestSeparableState α k ρ‖ +
      ‖closestSeparableState α k ρ - σ'‖ := by
    calc
      ‖ρ - σ'‖ = ‖(ρ - closestSeparableState α k ρ) + (closestSeparableState α k ρ - σ')‖ := by
        congr 1; abel
      _ ≤ ‖ρ - closestSeparableState α k ρ‖ + ‖closestSeparableState α k ρ - σ'‖ :=
        norm_add_le _ _
  exact ⟨sub_nonneg.mpr hlo, by linarith⟩

end PureEpsilonNet

/-! ### 2. Rigorous entanglement witness with error control and counterexamples -/

section RobustWitness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Centered homothetic inner approximation of `kSeparableStates α k`: `0 ≤ η ≤ 1`,
`S ⊆ kSeparablePureStates α k`, and `η • τ + (1 - η) • maximallyMixedState α ∈ convexHull ℝ S`
for every `τ ∈ kSeparableStates α k`. -/
def IsCenteredSeparableShrink (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) (η : ℝ) (S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)) : Prop :=
  0 ≤ η ∧ η ≤ 1 ∧ S ⊆ kSeparablePureStates α k ∧
    ∀ τ ∈ kSeparableStates α k, η • τ + (1 - η) • maximallyMixedState α ∈ convexHull ℝ S

/-- Definitional equation for `IsCenteredSeparableShrink`. -/
theorem isCenteredSeparableShrink_def (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (k : ℕ) (η : ℝ) (S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)) :
    IsCenteredSeparableShrink α k η S = (0 ≤ η ∧ η ≤ 1 ∧ S ⊆ kSeparablePureStates α k ∧
      ∀ τ ∈ kSeparableStates α k,
        η • τ + (1 - η) • maximallyMixedState α ∈ convexHull ℝ S) := by rfl

/-- Characterization of `IsCenteredSeparableShrink`. -/
theorem isCenteredSeparableShrink_iff {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] {k : ℕ} {η : ℝ} {S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)} :
    IsCenteredSeparableShrink α k η S ↔ 0 ≤ η ∧ η ≤ 1 ∧ S ⊆ kSeparablePureStates α k ∧
      ∀ τ ∈ kSeparableStates α k,
        η • τ + (1 - η) • maximallyMixedState α ∈ convexHull ℝ S := by rfl

/-- Full pure set `kSeparablePureStates α k` gives centered shrinking factor `η = 1`. -/
theorem isCenteredSeparableShrink_one (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (k : ℕ) :
    IsCenteredSeparableShrink α k 1 (kSeparablePureStates α k) := by
  refine ⟨zero_le_one, le_rfl, Set.Subset.rfl, fun τ hτ ↦ ?_⟩
  rw [mem_kSeparableStates_iff] at hτ
  simpa using hτ

/-- Any subset containing `maximallyMixedState α` in its convex hull gives `η = 0`. -/
theorem isCenteredSeparableShrink_zero {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] {k : ℕ} {S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)}
    (hS : S ⊆ kSeparablePureStates α k) (hmix : maximallyMixedState α ∈ convexHull ℝ S) :
    IsCenteredSeparableShrink α k 0 S :=
  ⟨le_rfl, zero_le_one, hS, fun _ _ ↦ by simpa using hmix⟩

/-- For any traceless matrix `Λ`, evaluating against a centered shrink scales `Re Tr(Λ τ)`
by `η`. -/
theorem re_trace_mul_centeredShrink (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {Λ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hΛ : Λ.trace = 0) (η : ℝ)
    (τ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    ((Λ * (η • τ + (1 - η) • maximallyMixedState α)).trace).re = η * ((Λ * τ).trace).re := by
  have hmul : Λ * (η • τ + (1 - η) • maximallyMixedState α) =
      η • (Λ * τ) + ((1 - η) * (Fintype.card (∀ i, α i) : ℝ)⁻¹) • Λ := by
    rw [maximallyMixedState_def, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      mul_one, smul_smul]
  rw [hmul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hΛ, smul_zero, add_zero,
    Complex.real_smul, Complex.re_ofReal_mul]

/-- Difference of two trace-one operators is traceless, so evaluating against a centered shrink
scales `Re Tr((σ - ρ) τ)` by `η`. -/
theorem re_trace_sub_mul_centeredShrink (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] {ρ σ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    (hρ : ρ.trace = 1) (hσ : σ.trace = 1) (η : ℝ) (τ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    (((σ - ρ) * (η • τ + (1 - η) • maximallyMixedState α)).trace).re =
      η * (((σ - ρ) * τ).trace).re :=
  re_trace_mul_centeredShrink α (by rw [Matrix.trace_sub, hσ, hρ, sub_self]) η τ

/-- Rigorous entanglement witness operator `W = ‖Λ‖⁻¹ • (Λ - (β - (1 - η) * ‖Λ‖) • 1)`. -/
def robustWitness (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (Λ : Matrix (∀ i, α i) (∀ i, α i) ℂ) (β η : ℝ) : Matrix (∀ i, α i) (∀ i, α i) ℂ :=
  ‖Λ‖⁻¹ • (Λ - (β - (1 - η) * ‖Λ‖) • 1)

/-- Definitional equation for `robustWitness`. -/
theorem robustWitness_def (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (Λ : Matrix (∀ i, α i) (∀ i, α i) ℂ) (β η : ℝ) :
    robustWitness α Λ β η = ‖Λ‖⁻¹ • (Λ - (β - (1 - η) * ‖Λ‖) • 1) := by rfl

/-- Matrix entry `(x, y)` of `robustWitness α Λ β η`. -/
@[simp] theorem robustWitness_apply (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (Λ : Matrix (∀ i, α i) (∀ i, α i) ℂ) (β η : ℝ) (x y : ∀ i, α i) :
    robustWitness α Λ β η x y =
      ‖Λ‖⁻¹ • (Λ x y - (β - (1 - η) * ‖Λ‖) •
        (1 : Matrix (∀ i, α i) (∀ i, α i) ℂ) x y) := by
  simp [robustWitness_def, Matrix.smul_apply, Matrix.sub_apply]

private lemma isHermitian_real_smul_one' {m : Type*} [DecidableEq m] (r : ℝ) :
    (r • (1 : Matrix m m ℂ)).IsHermitian := by
  ext x y; by_cases hxy : x = y <;> simp [hxy, eq_comm]

/-- `robustWitness α Λ β η` is Hermitian whenever `Λ` is Hermitian. -/
theorem isHermitian_robustWitness (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {Λ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hΛ : Λ.IsHermitian) (β η : ℝ) :
    (robustWitness α Λ β η).IsHermitian := by
  rw [robustWitness_def, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_sub, hΛ.eq, (isHermitian_real_smul_one' _).eq]

/-- Expectation identity for `robustWitness α Λ β η` on any unit-trace operator `τ`. -/
theorem re_trace_robustWitness_mul_of_trace_eq_one (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (Λ : Matrix (∀ i, α i) (∀ i, α i) ℂ) (β η : ℝ)
    {τ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hτ : τ.trace = 1) :
    ((robustWitness α Λ β η * τ).trace).re =
      ‖Λ‖⁻¹ * (((Λ * τ).trace).re - (β - (1 - η) * ‖Λ‖)) := by
  have hmul : robustWitness α Λ β η * τ = ‖Λ‖⁻¹ • (Λ * τ - (β - (1 - η) * ‖Λ‖) • τ) := by
    rw [robustWitness_def, Matrix.smul_mul, sub_mul, Matrix.smul_mul, one_mul]
  rw [hmul, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, hτ, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.sub_re, Complex.real_smul, mul_one, Complex.ofReal_re]

private lemma le_re_trace_mul_of_mem_convexHull {m : Type*} [Fintype m]
    {Λ : Matrix m m ℂ} {S : Set (Matrix m m ℂ)} {β : ℝ}
    (hmin : ∀ φ ∈ S, β ≤ ((Λ * φ).trace).re) {x : Matrix m m ℂ} (hx : x ∈ convexHull ℝ S) :
    β ≤ ((Λ * x).trace).re := by
  have hconv : Convex ℝ {M : Matrix m m ℂ | β ≤ ((Λ * M).trace).re} :=
    fun u hu v hv a b ha hb hab ↦ by
      simp only [Set.mem_ofPred_eq] at hu hv ⊢
      rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, Complex.add_re, Complex.real_smul, Complex.real_smul,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      nlinarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb,
        show a * β + b * β = β by rw [← add_mul, hab, one_mul]]
  exact convexHull_min (fun φ hφ ↦ hmin φ hφ) hconv hx

/-- Separable nonnegativity of `robustWitness`: under the minimization convention on a centered
shrinking set `S`, `0 ≤ Re Tr(robustWitness α (σ - ρ) β η * τ)` for all `τ ∈ kSeparableStates`. -/
theorem re_trace_robustWitness_mul_nonneg {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] {k : ℕ} {η : ℝ} {S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)}
    {ρ σ φ : Matrix (∀ i, α i) (∀ i, α i) ℂ} {β : ℝ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hshrink : IsCenteredSeparableShrink α k η S)
    (hmin : ∀ φ' ∈ S, (((σ - ρ) * φ).trace).re ≤ (((σ - ρ) * φ').trace).re)
    (hβ : β = (((σ - ρ) * φ).trace).re)
    {τ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hτ : τ ∈ kSeparableStates α k) :
    0 ≤ ((robustWitness α (σ - ρ) β η * τ).trace).re := by
  have hτ_dm := isDensityMatrix_of_mem_kSeparableStates hτ
  rw [re_trace_robustWitness_mul_of_trace_eq_one α (σ - ρ) β η hτ_dm.trace]
  refine mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) ?_
  have hconv := le_re_trace_mul_of_mem_convexHull (fun φ' hφ' ↦ hβ ▸ hmin φ' hφ')
    (hshrink.2.2.2 τ hτ)
  rw [re_trace_sub_mul_centeredShrink α hρ.trace hσ.trace η τ] at hconv
  have hcs := (abs_le.mp (re_abs_trace_mul_le_frobenius_norm (σ - ρ) hτ_dm)).1
  nlinarith [hshrink.2.1, hcs]

private lemma re_abs_trace_mul_le_norm_mul_norm {m : Type*} [Fintype m] (A B : Matrix m m ℂ) :
    |((A * B).trace).re| ≤ ‖A‖ * ‖B‖ := by
  have htr : (A * B).trace = ⟪Aᴴ, B⟫_ℂ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hconj : ‖Aᴴ‖ = ‖A‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.normSq_conj]
    exact Finset.sum_comm
  calc
    |((A * B).trace).re| ≤ ‖(A * B).trace‖ := Complex.abs_re_le_norm _
    _ = ‖⟪Aᴴ, B⟫_ℂ‖ := by rw [htr]
    _ ≤ ‖Aᴴ‖ * ‖B‖ := norm_inner_le_norm Aᴴ B
    _ = ‖A‖ * ‖B‖ := by rw [hconj]

/-- Pure-`ε`-net lower bound: if `φ` minimizes `φ' ↦ Re Tr((σ - ρ) φ')` over a pure `ε`-net `S`,
then `β - ε * ‖σ - ρ‖ ≤ Re Tr((σ - ρ) τ)` for every `τ ∈ kSeparableStates α k`. -/
theorem re_trace_sub_mul_ge_of_isSeparablePureNet {α : ι → Type*} [∀ i, Fintype (α i)]
    {k : ℕ} {ε : ℝ} {S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)}
    {ρ σ φ : Matrix (∀ i, α i) (∀ i, α i) ℂ} {β : ℝ} (hS : IsSeparablePureNet α k ε S)
    (hmin : ∀ φ' ∈ S, (((σ - ρ) * φ).trace).re ≤ (((σ - ρ) * φ').trace).re)
    (hβ : β = (((σ - ρ) * φ).trace).re)
    {τ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hτ : τ ∈ kSeparableStates α k) :
    β - ε * ‖σ - ρ‖ ≤ (((σ - ρ) * τ).trace).re := by
  obtain ⟨τ', hτ'_mem, hτ'_dist⟩ := hS.exists_mem_convexHull_norm_sub_le hτ
  have hconv := le_re_trace_mul_of_mem_convexHull (fun φ' hφ' ↦ hβ ▸ hmin φ' hφ') hτ'_mem
  have hdiff : (((σ - ρ) * τ').trace).re - (((σ - ρ) * τ).trace).re =
      (((σ - ρ) * (τ' - τ)).trace).re := by rw [mul_sub, Matrix.trace_sub, Complex.sub_re]
  have hbound : |(((σ - ρ) * (τ' - τ)).trace).re| ≤ ‖σ - ρ‖ * ε := by
    refine (re_abs_trace_mul_le_norm_mul_norm (σ - ρ) (τ' - τ)).trans ?_
    rw [norm_sub_rev τ' τ]; exact mul_le_mul_of_nonneg_left hτ'_dist (norm_nonneg _)
  linarith [(abs_le.mp hbound).2]

/-- Pure-`ε`-net version of separable nonnegativity for `robustWitness` with `η = 1 - ε`. -/
theorem re_trace_robustWitness_mul_nonneg_of_isSeparablePureNet {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {k : ℕ} {ε : ℝ}
    {S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)} {ρ σ φ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {β : ℝ} (hS : IsSeparablePureNet α k ε S)
    (hmin : ∀ φ' ∈ S, (((σ - ρ) * φ).trace).re ≤ (((σ - ρ) * φ').trace).re)
    (hβ : β = (((σ - ρ) * φ).trace).re)
    {τ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hτ : τ ∈ kSeparableStates α k) :
    0 ≤ ((robustWitness α (σ - ρ) β (1 - ε) * τ).trace).re := by
  rw [re_trace_robustWitness_mul_of_trace_eq_one α (σ - ρ) β (1 - ε)
    (isDensityMatrix_of_mem_kSeparableStates hτ).trace]
  refine mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) ?_
  linarith [re_trace_sub_mul_ge_of_isSeparablePureNet hS hmin hβ hτ]

/-- Exact certification characterization for `robustWitness α (σ - ρ) β η`: under LMO
minimization on `S`, `robustWitness` certifies `k`-entanglement of `ρ` iff
`Re Tr((σ - ρ) ρ) < β - (1 - η) ‖σ - ρ‖`. -/
theorem certifiesKEntanglement_robustWitness_iff {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] {k : ℕ} {η : ℝ} {S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)}
    {ρ σ φ : Matrix (∀ i, α i) (∀ i, α i) ℂ} {β : ℝ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hne : σ ≠ ρ)
    (hshrink : IsCenteredSeparableShrink α k η S)
    (hmin : ∀ φ' ∈ S, (((σ - ρ) * φ).trace).re ≤ (((σ - ρ) * φ').trace).re)
    (hβ : β = (((σ - ρ) * φ).trace).re) :
    CertifiesKEntanglement α k (robustWitness α (σ - ρ) β η) ρ ↔
      (((σ - ρ) * ρ).trace).re < β - (1 - η) * ‖σ - ρ‖ := by
  have hnorm_pos : 0 < ‖σ - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [certifiesKEntanglement_iff]
  refine ⟨fun ⟨_, _, hneg⟩ ↦ ?_, fun hlt ↦ ⟨isHermitian_robustWitness α
    (hσ.isHermitian.sub hρ.isHermitian) β η,
    fun τ hτ ↦ re_trace_robustWitness_mul_nonneg hρ hσ hshrink hmin hβ hτ, ?_⟩⟩
  · rw [re_trace_robustWitness_mul_of_trace_eq_one α (σ - ρ) β η hρ.trace] at hneg
    by_contra hge
    push Not at hge
    linarith [mul_nonneg (inv_pos.mpr hnorm_pos).le (show 0 ≤ (((σ - ρ) * ρ).trace).re -
      (β - (1 - η) * ‖σ - ρ‖) by linarith)]
  · rw [re_trace_robustWitness_mul_of_trace_eq_one α (σ - ρ) β η hρ.trace]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hnorm_pos) (sub_neg.mpr hlt)

/-- At `σ* = closestSeparableState α k ρ`, the variational inequality yields
`Re Tr((σ* - ρ) σ*) ≤ Re Tr((σ* - ρ) φ)` for every `φ ∈ S ⊆ 𝒮_k`. -/
theorem re_trace_closestSeparableState_sub_mul_self_le {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] {k : ℕ} (hk : k ≤ Fintype.card ι)
    {ρ φ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ.IsHermitian)
    {S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)} (hS : S ⊆ kSeparablePureStates α k)
    (hφ : φ ∈ S) :
    (((closestSeparableState α k ρ - ρ) * closestSeparableState α k ρ).trace).re ≤
      (((closestSeparableState α k ρ - ρ) * φ).trace).re := by
  have hvar := re_trace_closestSeparableState_sub_mul_le_zero α hk hρ
    (kSeparablePureStates_subset_kSeparableStates α k (hS hφ))
  rw [mul_sub, Matrix.trace_sub, Complex.sub_re] at hvar
  linarith

private lemma re_trace_sub_mul_sub_self_eq_norm_sq {m : Type*} [Fintype m]
    {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (( (A - B) * A).trace).re - (((A - B) * B).trace).re = ‖A - B‖ ^ 2 := by
  have hnorm := norm_sq_eq_re_inner (𝕜 := ℂ) (A - B)
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, (hA.sub hB).eq,
    RCLike.re_to_complex] at hnorm
  rw [hnorm, mul_sub, Matrix.trace_sub, Complex.sub_re]

/-- Optimal-anchor certification theorem: for `k`-entangled `ρ`, using
`σ = closestSeparableState α k ρ` and `η > 1 - ‖σ - ρ‖`, `robustWitness` certifies `ρ`. -/
theorem certifiesKEntanglement_robustWitness_closestSeparableState {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {k : ℕ} {η : ℝ}
    {S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)} {ρ φ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {β : ℝ} (hEnt : IsKEntangled α k ρ) (hk : k ≤ Fintype.card ι)
    (hshrink : IsCenteredSeparableShrink α k η S)
    (hη : 1 - ‖closestSeparableState α k ρ - ρ‖ < η) (hφ : φ ∈ S)
    (hmin : ∀ φ' ∈ S, (((closestSeparableState α k ρ - ρ) * φ).trace).re ≤
      (((closestSeparableState α k ρ - ρ) * φ').trace).re)
    (hβ : β = (((closestSeparableState α k ρ - ρ) * φ).trace).re) :
    CertifiesKEntanglement α k (robustWitness α (closestSeparableState α k ρ - ρ) β η) ρ := by
  have hρ := hEnt.isDensityMatrix
  obtain ⟨x₀⟩ := hρ.nonempty
  have : ∀ i, Nonempty (α i) := fun i ↦ ⟨x₀ i⟩
  set σ := closestSeparableState α k ρ
  have hσ := isDensityMatrix_closestSeparableState α hk ρ
  have hne : σ ≠ ρ := fun h ↦ hEnt.not_mem_kSeparableStates (h ▸ closestSeparableState_mem α hk ρ)
  rw [certifiesKEntanglement_robustWitness_iff hρ hσ hne hshrink hmin hβ]
  have hle : (((σ - ρ) * σ).trace).re ≤ β :=
    hβ ▸ re_trace_closestSeparableState_sub_mul_self_le hk hρ.isHermitian hshrink.2.2.1 hφ
  have hsq := re_trace_sub_mul_sub_self_eq_norm_sq hσ.isHermitian hρ.isHermitian
  have hmargin : (1 - η) * ‖σ - ρ‖ < ‖σ - ρ‖ ^ 2 := by
    rw [sq]; exact mul_lt_mul_of_pos_right (by linarith) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  linarith

/-- Perturbation corollary: any anchor `σ ∈ kSeparableStates α k` sufficiently close to
`σ* = closestSeparableState α k ρ` yields a certifying `robustWitness`. -/
theorem certifiesKEntanglement_robustWitness_of_near_closest {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {k : ℕ} {η : ℝ}
    {S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)} {ρ σ φ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {β : ℝ} (hEnt : IsKEntangled α k ρ) (hk : k ≤ Fintype.card ι)
    (hshrink : IsCenteredSeparableShrink α k η S) (hσ_mem : σ ∈ kSeparableStates α k)
    (hnear : (3 - η) * ‖σ - closestSeparableState α k ρ‖ <
      ‖closestSeparableState α k ρ - ρ‖ ^ 2 - (1 - η) * ‖closestSeparableState α k ρ - ρ‖)
    (hφ : φ ∈ S)
    (hmin : ∀ φ' ∈ S, (((σ - ρ) * φ).trace).re ≤ (((σ - ρ) * φ').trace).re)
    (hβ : β = (((σ - ρ) * φ).trace).re) :
    CertifiesKEntanglement α k (robustWitness α (σ - ρ) β η) ρ := by
  have hρ := hEnt.isDensityMatrix
  obtain ⟨x₀⟩ := hρ.nonempty
  have : ∀ i, Nonempty (α i) := fun i ↦ ⟨x₀ i⟩
  set σs := closestSeparableState α k ρ
  have hσ_dm := isDensityMatrix_of_mem_kSeparableStates hσ_mem
  have hφ_dm := isDensityMatrix_of_mem_kSeparablePureStates (hshrink.2.2.1 hφ)
  have hne : σ ≠ ρ := fun h ↦ hEnt.not_mem_kSeparableStates (h ▸ hσ_mem)
  rw [certifiesKEntanglement_robustWitness_iff hρ hσ_dm hne hshrink hmin hβ]
  have hvar := re_trace_closestSeparableState_sub_mul_self_le hk hρ.isHermitian
    hshrink.2.2.1 hφ
  have hsq := re_trace_sub_mul_sub_self_eq_norm_sq
    (isDensityMatrix_closestSeparableState α hk ρ).isHermitian hρ.isHermitian
  have hopt : (((σs - ρ) * (ρ - φ)).trace).re ≤ -‖σs - ρ‖ ^ 2 := by
    rw [mul_sub, Matrix.trace_sub, Complex.sub_re]; linarith
  have hpert1 := re_abs_trace_mul_le_frobenius_norm (σ - σs) hρ
  have hpert2 := re_abs_trace_mul_le_frobenius_norm (σ - σs) hφ_dm
  have hdecomp : (((σ - ρ) * ρ).trace).re - β = (((σs - ρ) * (ρ - φ)).trace).re +
      ((((σ - σs) * ρ).trace).re - (((σ - σs) * φ).trace).re) := by
    have h1 : σ - ρ = (σs - ρ) + (σ - σs) := by abel
    rw [hβ, h1, add_mul, add_mul, Matrix.trace_add, Matrix.trace_add, Complex.add_re,
      Complex.add_re, mul_sub, Matrix.trace_sub, Complex.sub_re]; ring
  have hnorm_le : ‖σ - ρ‖ ≤ ‖σs - ρ‖ + ‖σ - σs‖ := by
    calc
      ‖σ - ρ‖ = ‖(σs - ρ) + (σ - σs)‖ := by congr 1; abel
      _ ≤ ‖σs - ρ‖ + ‖σ - σs‖ := norm_add_le _ _
  have hrem_le := mul_le_mul_of_nonneg_left hnorm_le (sub_nonneg.mpr hshrink.2.1)
  linarith [(abs_le.mp hpert1).2, (abs_le.mp hpert2).1]

/-- Existence of a positive anchor radius `δ > 0` around `closestSeparableState α k ρ` such that
every `σ ∈ kSeparableStates α k` within `δ` yields a certifying `robustWitness`. -/
theorem exists_radius_certifiesKEntanglement_robustWitness {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {k : ℕ} {η : ℝ}
    {S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)} {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    (hEnt : IsKEntangled α k ρ) (hk : k ≤ Fintype.card ι)
    (hshrink : IsCenteredSeparableShrink α k η S)
    (hη : 1 - ‖closestSeparableState α k ρ - ρ‖ < η) :
    ∃ δ > 0, ∀ σ ∈ kSeparableStates α k, ‖σ - closestSeparableState α k ρ‖ < δ →
      ∀ φ ∈ S, (∀ φ' ∈ S, (((σ - ρ) * φ).trace).re ≤ (((σ - ρ) * φ').trace).re) →
        CertifiesKEntanglement α k (robustWitness α (σ - ρ) (((σ - ρ) * φ).trace).re η) ρ := by
  have hρ := hEnt.isDensityMatrix
  obtain ⟨x₀⟩ := hρ.nonempty
  have : ∀ i, Nonempty (α i) := fun i ↦ ⟨x₀ i⟩
  set σs := closestSeparableState α k ρ
  have hne : σs ≠ ρ := fun h ↦ hEnt.not_mem_kSeparableStates (h ▸ closestSeparableState_mem α hk ρ)
  have hnorm_pos : 0 < ‖σs - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hnum : 0 < ‖σs - ρ‖ ^ 2 - (1 - η) * ‖σs - ρ‖ := by rw [sq]; nlinarith
  have hden : 0 < 3 - η := by linarith [hshrink.2.1]
  refine ⟨(‖σs - ρ‖ ^ 2 - (1 - η) * ‖σs - ρ‖) / (3 - η), div_pos hnum hden,
    fun σ hσ hdist φ _ hmin ↦ certifiesKEntanglement_robustWitness_of_near_closest hEnt hk
      hshrink hσ ((lt_div_iff₀' hden).mp hdist) ‹_› hmin rfl⟩

private lemma trace_pureProjector_mul_pureProjector {m : Type*} [Fintype m] (u v : m → ℂ) :
    (pureProjector u * pureProjector v).trace = ((‖star u ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
  have htr : (pureProjector u * pureProjector v).trace =
      (star u ⬝ᵥ v) * star (star u ⬝ᵥ v) := by
    calc
      (pureProjector u * pureProjector v).trace
          = ∑ i : m, ∑ j : m, u i * star (u j) * (v j * star (v i)) := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureProjector_apply]
      _ = (∑ j : m, star (u j) * v j) * ∑ i : m, u i * star (v i) := by
            rw [Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = (star u ⬝ᵥ v) * star (star u ⬝ᵥ v) := by
            congr 1; simp [dotProduct, star_sum, mul_comm]
  rw [htr, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma re_trace_pureProjector_mul_pureProjector {m : Type*} [Fintype m] (u v : m → ℂ) :
    ((pureProjector u * pureProjector v).trace).re = ‖star u ⬝ᵥ v‖ ^ 2 := by
  rw [trace_pureProjector_mul_pureProjector, Complex.ofReal_re]

private lemma sum_finTwoArrow {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Fin 2) → α) :
    ∑ x : Fin 2 → Fin 2, f x = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    ⟨fun p ↦ ![p.1, p.2], fun x ↦ (x 0, x 1), fun _ ↦ rfl,
      fun x ↦ by ext i; fin_cases i <;> rfl⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, e]; abel

/-- Two-qubit Bell state vector `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2`. -/
def twoQubitPhiPlusKet : (Fin 2 → Fin 2) → ℂ :=
  fun x ↦ if x 0 = x 1 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

/-- Definitional equation for `twoQubitPhiPlusKet`. -/
theorem twoQubitPhiPlusKet_def : twoQubitPhiPlusKet =
    fun x ↦ if x 0 = x 1 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0 := by rfl

/-- Entry formula for `twoQubitPhiPlusKet`. -/
@[simp] theorem twoQubitPhiPlusKet_apply (x : Fin 2 → Fin 2) :
    twoQubitPhiPlusKet x = if x 0 = x 1 then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
  simp [twoQubitPhiPlusKet]

/-- Two-qubit Bell projector `|Φ⁺⟩⟨Φ⁺|`. -/
def twoQubitPhiPlus : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  pureProjector twoQubitPhiPlusKet

/-- Definitional equation for `twoQubitPhiPlus`. -/
theorem twoQubitPhiPlus_def : twoQubitPhiPlus = pureProjector twoQubitPhiPlusKet := by rfl

private lemma ofReal_inv_sqrt2_sq :
    Complex.ofReal ((Real.sqrt 2)⁻¹) * Complex.ofReal ((Real.sqrt 2)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma real_smul_matrix {m n : Type*} (r : ℝ) (M : Matrix m n ℂ) :
    r • M = (r : ℂ) • M := by
  ext i j; simp [Complex.real_smul]

/-- Matrix entry `(x, y)` of the two-qubit Bell projector `twoQubitPhiPlus`. -/
@[simp] theorem twoQubitPhiPlus_apply (x y : Fin 2 → Fin 2) :
    twoQubitPhiPlus x y = if x 0 = x 1 ∧ y 0 = y 1 then (2 : ℂ)⁻¹ else 0 := by
  rw [twoQubitPhiPlus_def, pureProjector_apply]
  by_cases hx : x 0 = x 1 <;> by_cases hy : y 0 = y 1
  · simp only [twoQubitPhiPlusKet, hx, hy, ↓reduceIte, RCLike.star_def, Complex.conj_ofReal,
      one_div, and_self, ofReal_inv_sqrt2_sq]
  · simp [twoQubitPhiPlusKet, hx, hy]
  · simp [twoQubitPhiPlusKet, hx, hy]
  · simp [twoQubitPhiPlusKet, hx, hy]

/-- `twoQubitPhiPlus` is a density matrix. -/
theorem isDensityMatrix_twoQubitPhiPlus : twoQubitPhiPlus.IsDensityMatrix := by
  rw [twoQubitPhiPlus_def, isDensityMatrix_pureProjector_iff, sum_finTwoArrow]
  simp only [twoQubitPhiPlusKet, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num [Complex.norm_real, Real.norm_of_nonneg]

/-- Purity/self-overlap identity `Re Tr(twoQubitPhiPlus * twoQubitPhiPlus) = 1`. -/
theorem re_trace_twoQubitPhiPlus_self :
    ((twoQubitPhiPlus * twoQubitPhiPlus).trace).re = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, twoQubitPhiPlus_apply,
    sum_finTwoArrow]
  norm_num

private lemma re_trace_maximallyMixed_fin2
    {M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ} (hM : M.trace = 1) :
    ((maximallyMixedState (fun _ : Fin 2 ↦ Fin 2) * M).trace).re = 1 / 4 := by
  rw [maximallyMixedState_def, Matrix.smul_mul, one_mul, Matrix.trace_smul, hM,
    Complex.real_smul, mul_one, Complex.ofReal_re, Fintype.card_fun, Fintype.card_fin]
  norm_num

/-- Upper bound `Re Tr(|Φ⁺⟩⟨Φ⁺| τ) ≤ 1 / 2` for every two-qubit separable state `τ ∈ 𝒮_2`. -/
theorem re_trace_twoQubitPhiPlus_mul_le_half
    {τ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ}
    (hτ : τ ∈ kSeparableStates (fun _ : Fin 2 ↦ Fin 2) 2) :
    ((twoQubitPhiPlus * τ).trace).re ≤ 1 / 2 := by
  have hconv : Convex ℝ {M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ |
      ((twoQubitPhiPlus * M).trace).re ≤ 1 / 2} := fun u hu v hv a b ha hb hab ↦ by
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Complex.add_re, Complex.real_smul, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    nlinarith
  rw [mem_kSeparableStates_iff] at hτ
  refine convexHull_min (fun σ hσ ↦ ?_) hconv hτ
  rw [mem_kSeparablePureStates_iff] at hσ
  have hcard : IsKSeparablePure (fun _ : Fin 2 ↦ Fin 2) (Fintype.card (Fin 2)) σ := by
    simpa [Fintype.card_fin] using hσ
  obtain ⟨φ, hφ, rfl⟩ := (isKSeparablePure_card_iff (fun _ : Fin 2 ↦ Fin 2) σ).mp hcard
  change ((twoQubitPhiPlus * Matrix.piKronecker fun i ↦ pureProjector (φ i)).trace).re ≤ 1 / 2
  rw [← pureProjector_prod_eq_piKronecker, twoQubitPhiPlus_def,
    re_trace_pureProjector_mul_pureProjector, dotProduct, sum_finTwoArrow]
  simp only [twoQubitPhiPlusKet, Pi.star_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.prod_univ_two, ↓reduceIte, one_ne_zero, zero_ne_one, star_zero,
    zero_mul, add_zero, RCLike.star_def, Complex.conj_ofReal]
  have hr : ‖((1 / Real.sqrt 2 : ℝ) : ℂ) * (φ 0 0 * φ 1 0) +
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (φ 0 1 * φ 1 1)‖ ≤
      (1 / Real.sqrt 2) * (‖φ 0 0‖ * ‖φ 1 0‖ + ‖φ 0 1‖ * ‖φ 1 1‖) := by
    rw [← mul_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (by simp only [norm_mul, le_refl])) (by positivity)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hr 2
  have hcs : (‖φ 0 0‖ * ‖φ 1 0‖ + ‖φ 0 1‖ * ‖φ 1 1‖) ^ 2 ≤
      (‖φ 0 0‖ ^ 2 + ‖φ 0 1‖ ^ 2) * (‖φ 1 0‖ ^ 2 + ‖φ 1 1‖ ^ 2) := by
    nlinarith [sq_nonneg (‖φ 0 0‖ * ‖φ 1 1‖ - ‖φ 0 1‖ * ‖φ 1 0‖)]
  have h0 : ‖φ 0 0‖ ^ 2 + ‖φ 0 1‖ ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hφ 0
  have h1 : ‖φ 1 0‖ ^ 2 + ‖φ 1 1‖ ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hφ 1
  rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
  rw [h0, h1, mul_one] at hcs
  linarith

/-- The two-qubit Bell state `twoQubitPhiPlus` is `2`-entangled. -/
theorem isKEntangled_twoQubitPhiPlus :
    IsKEntangled (fun _ : Fin 2 ↦ Fin 2) 2 twoQubitPhiPlus := by
  refine isKEntangled_iff.mpr ⟨isDensityMatrix_twoQubitPhiPlus, fun hmem ↦ ?_⟩
  linarith [re_trace_twoQubitPhiPlus_mul_le_half hmem, re_trace_twoQubitPhiPlus_self]

/-- Counterexample (a) to the Appendix D maximization sign convention: under
`∀ φ' ∈ S, Re Tr((σ - ρ) φ') ≤ Re Tr((σ - ρ) φ)` with `η = 1` on `S = kSeparablePureStates _ 2`,
the resulting `robustWitness` can be strictly negative on a separable state `τ ∈ 𝒮_2`. -/
theorem exists_errata_robustWitness_maximization_counterexample :
    ∃ (ρ σ φ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ),
      IsKEntangled (fun _ : Fin 2 ↦ Fin 2) 2 ρ ∧
        σ ∈ kSeparableStates (fun _ : Fin 2 ↦ Fin 2) 2 ∧ σ ≠ ρ ∧
        φ ∈ kSeparablePureStates (fun _ : Fin 2 ↦ Fin 2) 2 ∧
        (∀ φ' ∈ kSeparablePureStates (fun _ : Fin 2 ↦ Fin 2) 2,
          (((σ - ρ) * φ').trace).re ≤ (((σ - ρ) * φ).trace).re) ∧
        ∃ τ ∈ kSeparableStates (fun _ : Fin 2 ↦ Fin 2) 2,
          ((robustWitness (fun _ : Fin 2 ↦ Fin 2) (σ - ρ)
            (((σ - ρ) * φ).trace).re 1 * τ).trace).re < 0 := by
  let α : Fin 2 → Type := fun _ ↦ Fin 2
  have hk : 2 ≤ Fintype.card (Fin 2) := by simp
  let ρ := twoQubitPhiPlus
  let σ := maximallyMixedState α
  let φ := pureProjector (Pi.single (![0, 1] : Fin 2 → Fin 2) (1 : ℂ))
  let τ := pureProjector (Pi.single (![0, 0] : Fin 2 → Fin 2) (1 : ℂ))
  have hρ_ent : IsKEntangled α 2 ρ := isKEntangled_twoQubitPhiPlus
  have hσ_mem : σ ∈ kSeparableStates α 2 := maximallyMixedState_mem_kSeparableStates α hk
  have hne : σ ≠ ρ := fun h ↦ hρ_ent.not_mem_kSeparableStates (h ▸ hσ_mem)
  have hφ_mem := pureProjector_piSingle_mem_kSeparablePureStates α hk ![0, 1]
  have hτ_mem := pureProjector_piSingle_mem_kSeparableStates α hk ![0, 0]
  have hφ_bell : ((ρ * φ).trace).re = 0 := by
    simp only [ρ, φ, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, twoQubitPhiPlus_apply,
      pureProjector_apply, Pi.single_apply, sum_finTwoArrow]
    norm_num
  have hτ_bell : ((ρ * τ).trace).re = 1 / 2 := by
    simp only [ρ, τ, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, twoQubitPhiPlus_apply,
      pureProjector_apply, Pi.single_apply, sum_finTwoArrow]
    norm_num
  have hφ_val : (((σ - ρ) * φ).trace).re = 1 / 4 := by
    rw [sub_mul, Matrix.trace_sub, Complex.sub_re,
      re_trace_maximallyMixed_fin2 (isDensityMatrix_of_mem_kSeparablePureStates hφ_mem).trace,
      hφ_bell, sub_zero]
  have hmax : ∀ φ' ∈ kSeparablePureStates α 2,
      (((σ - ρ) * φ').trace).re ≤ (((σ - ρ) * φ).trace).re := by
    intro φ' hφ'
    rw [hφ_val, sub_mul, Matrix.trace_sub, Complex.sub_re,
      re_trace_maximallyMixed_fin2 (isDensityMatrix_of_mem_kSeparablePureStates hφ').trace]
    obtain ⟨_, ψ, -, -, rfl⟩ := isKSeparablePure_iff.mp (mem_kSeparablePureStates_iff.mp hφ')
    have hnn : 0 ≤ ((ρ * pureProjector ψ).trace).re := by
      rw [show ρ = twoQubitPhiPlus from rfl, twoQubitPhiPlus_def,
        re_trace_pureProjector_mul_pureProjector]; exact sq_nonneg _
    linarith
  have hτ_val : (((σ - ρ) * τ).trace).re = -1 / 4 := by
    rw [sub_mul, Matrix.trace_sub, Complex.sub_re,
      re_trace_maximallyMixed_fin2 (isDensityMatrix_of_mem_kSeparableStates hτ_mem).trace,
      hτ_bell]
    norm_num
  refine ⟨ρ, σ, φ, hρ_ent, hσ_mem, hne, hφ_mem, hmax, τ, hτ_mem, ?_⟩
  rw [re_trace_robustWitness_mul_of_trace_eq_one α (σ - ρ) _ 1
    (isDensityMatrix_of_mem_kSeparableStates hτ_mem).trace, hφ_val, hτ_val]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hne))) (by norm_num)

/-- Counterexample (b) showing anchor quality is essential: under LMO minimization on
`S = kSeparablePureStates (fun _ : Fin 2 ↦ Fin 2) 2` with `η = 1`,
`ρ = (1 / 2) • twoQubitPhiPlus + (1 / 2) • maximallyMixedState _` and anchor
`σ = pureProjector (Pi.single ![0, 1] 1) ∈ 𝒮_2` give `0 < Re Tr(robustWitness * ρ)`,
failing `CertifiesKEntanglement`. -/
theorem exists_errata_robustWitness_bad_anchor_counterexample :
    let α : Fin 2 → Type := fun _ ↦ Fin 2
    let ρ := (1 / 2 : ℝ) • twoQubitPhiPlus + (1 / 2 : ℝ) • maximallyMixedState α
    let σ := pureProjector (Pi.single (![0, 1] : Fin 2 → Fin 2) (1 : ℂ))
    IsKEntangled α 2 ρ ∧ σ ∈ kSeparableStates α 2 ∧ σ ≠ ρ ∧
      ∃ φ ∈ kSeparablePureStates α 2,
        (∀ φ' ∈ kSeparablePureStates α 2,
          (((σ - ρ) * φ).trace).re ≤ (((σ - ρ) * φ').trace).re) ∧
        0 < ((robustWitness α (σ - ρ) (((σ - ρ) * φ).trace).re 1 * ρ).trace).re ∧
        ¬ CertifiesKEntanglement α 2
          (robustWitness α (σ - ρ) (((σ - ρ) * φ).trace).re 1) ρ := by
  intro α ρ σ
  have hk : 2 ≤ Fintype.card (Fin 2) := by simp
  have hρ_dm : ρ.IsDensityMatrix := Matrix.convex_setOf_isDensityMatrix
    isDensityMatrix_twoQubitPhiPlus (isDensityMatrix_maximallyMixedState α)
    (by norm_num) (by norm_num) (by norm_num)
  have hρ_bell : ((twoQubitPhiPlus * ρ).trace).re = 5 / 8 := by
    dsimp [ρ]
    rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Complex.add_re, Complex.real_smul, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, re_trace_twoQubitPhiPlus_self,
      show (twoQubitPhiPlus * maximallyMixedState α).trace =
        (maximallyMixedState α * twoQubitPhiPlus).trace from Matrix.trace_mul_comm _ _,
      re_trace_maximallyMixed_fin2 isDensityMatrix_twoQubitPhiPlus.trace]
    norm_num
  have hρ_ent : IsKEntangled α 2 ρ := isKEntangled_iff.mpr ⟨hρ_dm, fun hmem ↦ by
    linarith [re_trace_twoQubitPhiPlus_mul_le_half hmem]⟩
  have hσ_mem := pureProjector_piSingle_mem_kSeparableStates α hk ![0, 1]
  have hne : σ ≠ ρ := fun h ↦ hρ_ent.not_mem_kSeparableStates (h ▸ hσ_mem)
  let φ := pureProjector (Pi.single (![0, 0] : Fin 2 → Fin 2) (1 : ℂ))
  have hφ_mem := pureProjector_piSingle_mem_kSeparablePureStates α hk ![0, 0]
  have hσ_φ : ((σ * φ).trace).re = 0 := by
    dsimp [σ, φ]; rw [re_trace_pureProjector_mul_pureProjector, dotProduct, sum_finTwoArrow]
    have h01 : (![0, 1] : Fin 2 → Fin 2) ≠ ![0, 0] := by decide
    simp [h01]
  have hbell_φ : ((twoQubitPhiPlus * φ).trace).re = 1 / 2 := by
    simp only [φ, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, twoQubitPhiPlus_apply,
      pureProjector_apply, Pi.single_apply, sum_finTwoArrow]
    norm_num
  have htr_sub : ∀ M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ, M.trace = 1 →
      (((σ - ρ) * M).trace).re =
        ((σ * M).trace).re - (1 / 2 : ℝ) * ((twoQubitPhiPlus * M).trace).re - 1 / 8 := by
    intro M hM; dsimp [ρ]
    rw [sub_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Complex.sub_re, Complex.add_re, Complex.real_smul,
      Complex.real_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      re_trace_maximallyMixed_fin2 hM]
    ring
  have hφ_val : (((σ - ρ) * φ).trace).re = -3 / 8 := by
    rw [htr_sub φ (isDensityMatrix_of_mem_kSeparablePureStates hφ_mem).trace, hσ_φ, hbell_φ]
    norm_num
  have hmin : ∀ φ' ∈ kSeparablePureStates α 2,
      (((σ - ρ) * φ).trace).re ≤ (((σ - ρ) * φ').trace).re := by
    intro φ' hφ'
    rw [hφ_val, htr_sub φ' (isDensityMatrix_of_mem_kSeparablePureStates hφ').trace]
    have hup := re_trace_twoQubitPhiPlus_mul_le_half
      (kSeparablePureStates_subset_kSeparableStates α 2 hφ')
    obtain ⟨_, ψ, -, -, rfl⟩ := isKSeparablePure_iff.mp (mem_kSeparablePureStates_iff.mp hφ')
    have hnn : 0 ≤ ((σ * pureProjector ψ).trace).re := by
      dsimp [σ]; rw [re_trace_pureProjector_mul_pureProjector]; exact sq_nonneg _
    linarith
  have hσ_bell : ((σ * twoQubitPhiPlus).trace).re = 0 := by
    simp only [σ, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, twoQubitPhiPlus_apply,
      pureProjector_apply, Pi.single_apply, sum_finTwoArrow]
    norm_num
  have hσ_ρ : ((σ * ρ).trace).re = 1 / 8 := by
    dsimp [ρ]
    rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Complex.add_re, Complex.real_smul, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, hσ_bell,
      show (σ * maximallyMixedState α).trace = (maximallyMixedState α * σ).trace from
        Matrix.trace_mul_comm _ _,
      re_trace_maximallyMixed_fin2 (isDensityMatrix_of_mem_kSeparableStates hσ_mem).trace]
    norm_num
  have hρ_val : (((σ - ρ) * ρ).trace).re = -5 / 16 := by
    rw [htr_sub ρ hρ_dm.trace, hσ_ρ, hρ_bell]; norm_num
  have hpos : 0 < ((robustWitness α (σ - ρ) (((σ - ρ) * φ).trace).re 1 * ρ).trace).re := by
    rw [re_trace_robustWitness_mul_of_trace_eq_one α (σ - ρ) _ 1 hρ_dm.trace, hφ_val, hρ_val]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hne))) (by norm_num)
  exact ⟨hρ_ent, hσ_mem, hne, φ, hφ_mem, hmin, hpos,
    fun hcert ↦ by linarith [hcert.re_trace_mul_lt_zero]⟩

end RobustWitness

/-! ### 3. White-noise robustness and separable-ball extrapolation -/

section WhiteNoiseAndSeparableBall

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- White-noise depolarized family `ρ(p) = (1 - p) • ρ + p • maximallyMixedState α`. -/
def whiteNoiseState (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) (p : ℝ) : Matrix (∀ i, α i) (∀ i, α i) ℂ :=
  (1 - p) • ρ + p • maximallyMixedState α

/-- Definitional equation for `whiteNoiseState`. -/
theorem whiteNoiseState_def (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) (p : ℝ) :
    whiteNoiseState α ρ p = (1 - p) • ρ + p • maximallyMixedState α := by rfl

/-- Matrix entry `(x, y)` of `whiteNoiseState α ρ p`. -/
@[simp] theorem whiteNoiseState_apply (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) (p : ℝ) (x y : ∀ i, α i) :
    whiteNoiseState α ρ p x y = ((1 - p) • ρ + p • maximallyMixedState α) x y := by rfl

/-- At `p = 0`, `whiteNoiseState α ρ 0 = ρ`. -/
@[simp] theorem whiteNoiseState_zero (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    whiteNoiseState α ρ 0 = ρ := by simp [whiteNoiseState_def]

/-- At `p = 1`, `whiteNoiseState α ρ 1 = maximallyMixedState α`. -/
@[simp] theorem whiteNoiseState_one (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    whiteNoiseState α ρ 1 = maximallyMixedState α := by simp [whiteNoiseState_def]

/-- `whiteNoiseState α ρ p` is Hermitian whenever `ρ` is Hermitian. -/
theorem isHermitian_whiteNoiseState (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ.IsHermitian)
    (p : ℝ) : (whiteNoiseState α ρ p).IsHermitian := by
  have hmix : (maximallyMixedState α).IsHermitian := by
    rw [maximallyMixedState_def]; exact isHermitian_real_smul_one' _
  rw [whiteNoiseState_def, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, star_trivial, star_trivial,
    hρ.eq, hmix.eq]

/-- On a nonempty multipartite system, `whiteNoiseState α ρ p` has trace `1` when `ρ.trace = 1`. -/
theorem trace_whiteNoiseState (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    [∀ i, Nonempty (α i)] {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ.trace = 1) (p : ℝ) :
    (whiteNoiseState α ρ p).trace = 1 := by
  rw [whiteNoiseState_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ,
    (isDensityMatrix_maximallyMixedState α).trace, Complex.real_smul, Complex.real_smul,
    mul_one, mul_one, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one]

/-- For `p ∈ Set.Icc 0 1` and a density matrix `ρ`, `whiteNoiseState α ρ p` is a density matrix. -/
theorem isDensityMatrix_whiteNoiseState (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ.IsDensityMatrix)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (whiteNoiseState α ρ p).IsDensityMatrix := by
  obtain ⟨x₀⟩ := hρ.nonempty
  have : ∀ i, Nonempty (α i) := fun i ↦ ⟨x₀ i⟩
  rw [whiteNoiseState_def]
  exact Matrix.convex_setOf_isDensityMatrix hρ (isDensityMatrix_maximallyMixedState α)
    (sub_nonneg.mpr hp.2) hp.1 (sub_add_cancel 1 p)

/-- Reparameterization of iterated white-noise mixing: for `1 + ε ≠ 0`,
`whiteNoiseState α (whiteNoiseState α ρ p) (ε / (1 + ε)) =
  whiteNoiseState α ρ ((p + ε) / (1 + ε))`. -/
theorem whiteNoiseState_reparam (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) (p ε : ℝ)
    (hε : 1 + ε ≠ 0) :
    whiteNoiseState α (whiteNoiseState α ρ p) (ε / (1 + ε)) =
      whiteNoiseState α ρ ((p + ε) / (1 + ε)) := by
  simp only [whiteNoiseState_def, smul_add, smul_smul, add_assoc]
  have c1 : (1 - ε / (1 + ε)) * (1 - p) = 1 - (p + ε) / (1 + ε) := by
    field_simp [hε]; ring
  have c2 : (1 - ε / (1 + ε)) * p + ε / (1 + ε) = (p + ε) / (1 + ε) := by
    field_simp [hε]; ring
  rw [c1, ← add_smul, c2]

/-- Minimal white-noise threshold `p ∈ [0, 1]` for which `whiteNoiseState α ρ p ∈ 𝒮_k`. -/
def whiteNoiseThreshold (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) : ℝ :=
  sInf {p ∈ Set.Icc (0 : ℝ) 1 | whiteNoiseState α ρ p ∈ kSeparableStates α k}

/-- Definitional equation for `whiteNoiseThreshold`. -/
theorem whiteNoiseThreshold_def (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    whiteNoiseThreshold α k ρ =
      sInf {p ∈ Set.Icc (0 : ℝ) 1 | whiteNoiseState α ρ p ∈ kSeparableStates α k} := by rfl

/-- Attainment of `whiteNoiseThreshold α k ρ` as the least element of
`{p ∈ Set.Icc 0 1 | whiteNoiseState α ρ p ∈ kSeparableStates α k}` when `k ≤ Fintype.card ι`. -/
theorem isLeast_whiteNoiseThreshold (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)] {k : ℕ} (hk : k ≤ Fintype.card ι)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    IsLeast {p ∈ Set.Icc (0 : ℝ) 1 | whiteNoiseState α ρ p ∈ kSeparableStates α k}
      (whiteNoiseThreshold α k ρ) := by
  let S : Set ℝ := {p ∈ Set.Icc (0 : ℝ) 1 | whiteNoiseState α ρ p ∈ kSeparableStates α k}
  have hclosed : IsClosed S := isClosed_Icc.inter ((isClosed_kSeparableStates α k).preimage
    (show Continuous (whiteNoiseState α ρ) by unfold whiteNoiseState; fun_prop))
  have hne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by
    simpa [whiteNoiseState_one] using maximallyMixedState_mem_kSeparableStates α hk⟩
  exact hclosed.isLeast_csInf hne ⟨0, fun _ hp ↦ hp.1.1⟩

/-- The threshold `whiteNoiseThreshold α k ρ` belongs to `Set.Icc 0 1`. -/
theorem whiteNoiseThreshold_mem_Icc (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)] {k : ℕ} (hk : k ≤ Fintype.card ι)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    whiteNoiseThreshold α k ρ ∈ Set.Icc (0 : ℝ) 1 :=
  (isLeast_whiteNoiseThreshold α hk ρ).1.1

/-- For `p ∈ Set.Icc (whiteNoiseThreshold α k ρ) 1`, `whiteNoiseState α ρ p ∈ 𝒮_k`. -/
theorem whiteNoiseState_mem_kSeparableStates_of_ge_threshold {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)] {k : ℕ}
    (hk : k ≤ Fintype.card ι) (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) {p : ℝ}
    (hp_ge : whiteNoiseThreshold α k ρ ≤ p) (hp_le : p ≤ 1) :
    whiteNoiseState α ρ p ∈ kSeparableStates α k := by
  set p0 := whiteNoiseThreshold α k ρ
  have hp0 := isLeast_whiteNoiseThreshold α hk ρ
  rcases hp0.1.1.2.eq_or_lt with _ | hp0_lt
  · simpa [show p = 1 by linarith] using maximallyMixedState_mem_kSeparableStates α hk
  · set t : ℝ := (p - p0) / (1 - p0)
    have hden : 0 < 1 - p0 := sub_pos.mpr hp0_lt
    have hcomb : whiteNoiseState α ρ p =
        (1 - t) • whiteNoiseState α ρ p0 + t • maximallyMixedState α := by
      simp only [whiteNoiseState_def, smul_add, smul_smul]
      have c1 : (1 - t) * (1 - p0) = 1 - p := by dsimp [t]; field_simp [hden.ne']; ring
      have c2 : (1 - t) * p0 + t = p := by dsimp [t]; field_simp [hden.ne']; ring
      rw [add_assoc, c1, ← add_smul, c2]
    rw [hcomb]
    exact (convex_kSeparableStates α k) hp0.1.2 (maximallyMixedState_mem_kSeparableStates α hk)
      (sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)))
      (div_nonneg (sub_nonneg.mpr hp_ge) hden.le) (sub_add_cancel 1 t)

/-- A positive radius `a > 0` is a `k`-separable Frobenius-ball radius around
`maximallyMixedState α` if every Hermitian unit-trace matrix `τ` within distance `a` of
`maximallyMixedState α` belongs to `kSeparableStates α k`. -/
def IsSeparableBallRadius (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) (a : ℝ) : Prop :=
  0 < a ∧ ∀ τ : Matrix (∀ i, α i) (∀ i, α i) ℂ,
    τ.IsHermitian → τ.trace = 1 → ‖τ - maximallyMixedState α‖ ≤ a → τ ∈ kSeparableStates α k

/-- Definitional equation for `IsSeparableBallRadius`. -/
theorem isSeparableBallRadius_def (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (k : ℕ) (a : ℝ) :
    IsSeparableBallRadius α k a = (0 < a ∧ ∀ τ : Matrix (∀ i, α i) (∀ i, α i) ℂ,
      τ.IsHermitian → τ.trace = 1 → ‖τ - maximallyMixedState α‖ ≤ a →
        τ ∈ kSeparableStates α k) := by rfl

/-- Characterization of `IsSeparableBallRadius`. -/
theorem isSeparableBallRadius_iff {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] {k : ℕ} {a : ℝ} :
    IsSeparableBallRadius α k a ↔ 0 < a ∧ ∀ τ : Matrix (∀ i, α i) (∀ i, α i) ℂ,
      τ.IsHermitian → τ.trace = 1 → ‖τ - maximallyMixedState α‖ ≤ a →
        τ ∈ kSeparableStates α k := by rfl

/-- Separable-ball extrapolation (`≤ δ` form): if `ρ` is Hermitian with unit trace,
`σ ∈ kSeparableStates α k` lies within distance `δ` of `whiteNoiseState α ρ p`, and
`δ / a ≤ ε` for a separable-ball radius `a`, then `whiteNoiseState α ρ ((p + ε) / (1 + ε))` is
`k`-separable. -/
theorem whiteNoiseState_mem_kSeparableStates_of_isSeparableBallRadius_le {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)] {k : ℕ} {a : ℝ}
    {ρ σ : Matrix (∀ i, α i) (∀ i, α i) ℂ} {p δ ε : ℝ}
    (hρ_herm : ρ.IsHermitian) (hρ_tr : ρ.trace = 1) (ha : IsSeparableBallRadius α k a)
    (hσ : σ ∈ kSeparableStates α k) (hδ : ‖whiteNoiseState α ρ p - σ‖ ≤ δ)
    (hε : δ / a ≤ ε) :
    whiteNoiseState α ρ ((p + ε) / (1 + ε)) ∈ kSeparableStates α k := by
  have hδ_nn : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hε_nn : 0 ≤ ε := (div_nonneg hδ_nn ha.1.le).trans hε
  rcases hε_nn.eq_or_lt with hε0 | hε_pos
  · have hdiv0 := le_antisymm (hε.trans hε0.symm.le) (div_nonneg hδ_nn ha.1.le)
    have hδ0 := (div_eq_zero_iff.mp hdiv0).resolve_right ha.1.ne'
    have heq : whiteNoiseState α ρ p = σ :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (hδ.trans hδ0.le) (norm_nonneg _)))
    simpa [← hε0, heq] using hσ
  · have h1ε : 1 + ε ≠ 0 := by linarith
    let ρx : Matrix (∀ i, α i) (∀ i, α i) ℂ :=
      maximallyMixedState α + ε⁻¹ • (whiteNoiseState α ρ p - σ)
    have hσ_dm := isDensityMatrix_of_mem_kSeparableStates hσ
    have hρx_herm : ρx.IsHermitian := by
      dsimp [ρx]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_sub, (isDensityMatrix_maximallyMixedState α).isHermitian.eq,
        (isHermitian_whiteNoiseState α hρ_herm p).eq, hσ_dm.isHermitian.eq]
    have hρx_tr : ρx.trace = 1 := by
      dsimp [ρx]
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
        trace_whiteNoiseState α hρ_tr p, hσ_dm.trace, sub_self, smul_zero, add_zero,
        (isDensityMatrix_maximallyMixedState α).trace]
    have hρx_ball : ‖ρx - maximallyMixedState α‖ ≤ a := by
      rw [show ρx - maximallyMixedState α = ε⁻¹ • (whiteNoiseState α ρ p - σ) by dsimp [ρx]; abel,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)]
      calc
        ε⁻¹ * ‖whiteNoiseState α ρ p - σ‖ ≤ ε⁻¹ * δ :=
          mul_le_mul_of_nonneg_left hδ (inv_nonneg.mpr hε_pos.le)
        _ ≤ ε⁻¹ * (ε * a) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ ha.1).mp hε) (inv_nonneg.mpr hε_pos.le)
        _ = a := by field_simp [hε_pos.ne']
    have hreparam : (1 / (1 + ε)) • σ + (ε / (1 + ε)) • ρx =
        whiteNoiseState α ρ ((p + ε) / (1 + ε)) := by
      rw [← whiteNoiseState_reparam α ρ p ε h1ε, whiteNoiseState_def]
      dsimp [ρx]
      rw [show 1 - ε / (1 + ε) = 1 / (1 + ε) by field_simp [h1ε]; ring,
        smul_add, smul_smul, show (ε / (1 + ε)) * ε⁻¹ = 1 / (1 + ε) by
          field_simp [h1ε, hε_pos.ne'], smul_sub]
      abel
    rw [← hreparam]
    exact (convex_kSeparableStates α k) hσ (ha.2 ρx hρx_herm hρx_tr hρx_ball)
      (by positivity) (by positivity) (by field_simp [h1ε])

/-- Separable-ball extrapolation (`= δ` form) for a density matrix `ρ`. -/
theorem whiteNoiseState_mem_kSeparableStates_of_isSeparableBallRadius {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {k : ℕ} {a : ℝ}
    {ρ σ : Matrix (∀ i, α i) (∀ i, α i) ℂ} {p δ ε : ℝ}
    (hρ : ρ.IsDensityMatrix) (ha : IsSeparableBallRadius α k a)
    (hσ : σ ∈ kSeparableStates α k) (hδ : ‖whiteNoiseState α ρ p - σ‖ = δ)
    (hε : δ / a ≤ ε) :
    whiteNoiseState α ρ ((p + ε) / (1 + ε)) ∈ kSeparableStates α k := by
  obtain ⟨x₀⟩ := hρ.nonempty
  have : ∀ i, Nonempty (α i) := fun i ↦ ⟨x₀ i⟩
  exact whiteNoiseState_mem_kSeparableStates_of_isSeparableBallRadius_le
    hρ.isHermitian hρ.trace ha hσ hδ.le hε

end WhiteNoiseAndSeparableBall

/-! ### 4. Explicit `n`-qubit separable ball and two-qubit Bell threshold -/

section NQubitSeparableBall

private def pauliBasisMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => TauCeti.pauli ![1, 0, 0]
  | 2 => TauCeti.pauli ![0, 1, 0]
  | 3 => TauCeti.pauli ![0, 0, 1]

private lemma isHermitian_pauliBasisMat (j : Fin 4) : (pauliBasisMat j).IsHermitian := by
  fin_cases j <;> [exact Matrix.isHermitian_one; exact TauCeti.isHermitian_pauli _;
    exact TauCeti.isHermitian_pauli _; exact TauCeti.isHermitian_pauli _]

private lemma trace_pauliBasisMat_mul (j l : Fin 4) :
    (pauliBasisMat j * pauliBasisMat l).trace = if j = l then (2 : ℂ) else 0 := by
  fin_cases j <;> fin_cases l <;>
    simp [pauliBasisMat, TauCeti.trace_pauli, TauCeti.trace_pauli_mul_pauli, dotProduct,
      Fin.sum_univ_three]

private lemma sum_pauliBasisMat_mul_apply (a b c d : Fin 2) :
    ∑ j : Fin 4, pauliBasisMat j a b * pauliBasisMat j c d =
      if a = d ∧ b = c then (2 : ℂ) else 0 := by
  rw [Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [pauliBasisMat, TauCeti.pauli_apply] <;> ring

private def pauliEigenvec (j : Fin 4) (b : Bool) : Fin 2 → ℂ :=
  match j, b with
  | 0, false => ![1, 0]
  | 0, true => ![0, 1]
  | 1, false => ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]
  | 1, true => ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)]
  | 2, false => ![((1 / Real.sqrt 2 : ℝ) : ℂ), Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)]
  | 2, true => ![((1 / Real.sqrt 2 : ℝ) : ℂ), -(Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ))]
  | 3, false => ![1, 0]
  | 3, true => ![0, 1]

private lemma sum_norm_sq_pauliEigenvec (j : Fin 4) (b : Bool) :
    ∑ a : Fin 2, ‖pauliEigenvec j b a‖ ^ 2 = 1 := by
  rw [Fin.sum_univ_two]
  fin_cases j <;> cases b <;> simp [pauliEigenvec, Complex.norm_real] <;> norm_num

private lemma pureProjector_pauliEigenvec_add_and_sub :
    (∀ j : Fin 4,
        pureProjector (pauliEigenvec j false) + pureProjector (pauliEigenvec j true) = 1) ∧
      (∀ j : Fin 4, j ≠ 0 →
        pureProjector (pauliEigenvec j false) - pureProjector (pauliEigenvec j true) =
          pauliBasisMat j) := by
  have hc2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [one_div, ofReal_inv_sqrt2_sq]; norm_num
  have hsc : (starRingEnd ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hsn : (starRingEnd ℂ) (-((1 / Real.sqrt 2 : ℝ) : ℂ)) = -((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [map_neg, hsc]
  have hsi : (starRingEnd ℂ) (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
      -(Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by
    rw [map_mul, Complex.conj_I, hsc]; ring
  have hsni : (starRingEnd ℂ) (-(Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ))) =
      Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [map_neg, hsi, neg_neg]
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · fin_cases j
    · ext x y; fin_cases x <;> fin_cases y <;> simp [pauliEigenvec, pureProjector_apply]
    · ext x y; rw [Matrix.add_apply, pureProjector_apply, pureProjector_apply, Matrix.one_apply]
      fin_cases x <;> fin_cases y <;> dsimp [pauliEigenvec]
      · rw [hsc, ← two_mul, hc2]; norm_num
      · rw [hsc, hsn]; ring
      · rw [hsc]; ring
      · rw [hsc, hsn, neg_mul, mul_neg, neg_neg, ← two_mul, hc2]; norm_num
    · ext x y; rw [Matrix.add_apply, pureProjector_apply, pureProjector_apply, Matrix.one_apply]
      fin_cases x <;> fin_cases y <;> dsimp [pauliEigenvec]
      · rw [hsc, ← two_mul, hc2]; norm_num
      · rw [hsi, hsni]; ring
      · rw [hsc]; ring
      · rw [hsi, hsni]; ring_nf; rw [Complex.I_sq, sq, ofReal_inv_sqrt2_sq]; norm_num
    · ext x y; fin_cases x <;> fin_cases y <;> simp [pauliEigenvec, pureProjector_apply]
  · fin_cases j
    · exact absurd rfl hj
    · ext x y; rw [Matrix.sub_apply, pureProjector_apply, pureProjector_apply]
      change _ = TauCeti.pauli ![1, 0, 0] x y; rw [TauCeti.pauli_apply]
      fin_cases x <;> fin_cases y <;> dsimp [pauliEigenvec]
      · rw [hsc, sub_self]
      · rw [hsc, hsn, mul_neg, sub_neg_eq_add, ← two_mul, hc2]; norm_num
      · rw [hsc, neg_mul, sub_neg_eq_add, ← two_mul, hc2]; norm_num
      · rw [hsc, hsn, neg_mul, mul_neg, neg_neg, sub_self, neg_zero]
    · ext x y; rw [Matrix.sub_apply, pureProjector_apply, pureProjector_apply]
      change _ = TauCeti.pauli ![0, 1, 0] x y; rw [TauCeti.pauli_apply]
      fin_cases x <;> fin_cases y <;> dsimp [pauliEigenvec]
      · rw [hsc, sub_self]
      · rw [hsi, hsni]; ring_nf; rw [sq, ofReal_inv_sqrt2_sq]; ring
      · rw [hsc]; ring_nf; rw [sq, ofReal_inv_sqrt2_sq]; ring
      · rw [hsi, hsni, neg_mul, mul_neg, sub_self, neg_zero]
    · ext x y; fin_cases x <;> fin_cases y <;>
        simp [pauliEigenvec, pauliBasisMat, TauCeti.pauli_apply, pureProjector_apply]

private def pauliProd (n : ℕ) (f : Fin n → Fin 4) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.piKronecker (fun i ↦ pauliBasisMat (f i))

private lemma isHermitian_pauliProd (n : ℕ) (f : Fin n → Fin 4) :
    (pauliProd n f).IsHermitian :=
  Matrix.IsHermitian.piKronecker fun i ↦ isHermitian_pauliBasisMat (f i)

private lemma pauliProd_zero (n : ℕ) : pauliProd n 0 = 1 := by
  simp [pauliProd, pauliBasisMat]

private lemma trace_pauliProd_mul (n : ℕ) (f g : Fin n → Fin 4) :
    (pauliProd n f * pauliProd n g).trace = if f = g then (2 : ℂ) ^ n else 0 := by
  rw [pauliProd, pauliProd, Matrix.piKronecker_mul, Matrix.trace_piKronecker]
  by_cases h : f = g
  · subst h; simp [trace_pauliBasisMat_mul]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [trace_pauliBasisMat_mul, hi])

private lemma pauliExpansion (n : ℕ) (A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    A = ∑ f : Fin n → Fin 4, ((2 : ℂ)⁻¹ ^ n * (pauliProd n f * A).trace) • pauliProd n f := by
  ext x y; rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ z, ∑ f : Fin n → Fin 4, ∑ w : Fin n → Fin 2,
      (2 : ℂ)⁻¹ ^ n * (pauliProd n f z w * A w z) * pauliProd n f x y =
      ∑ w : Fin n → Fin 2, A w z * (2 : ℂ)⁻¹ ^ n *
        ∑ f : Fin n → Fin 4, pauliProd n f z w * pauliProd n f x y := fun z ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ ↦ by ring
  simp_rw [h1]
  have hdelta : ∀ z w : Fin n → Fin 2,
      ∑ f : Fin n → Fin 4, pauliProd n f z w * pauliProd n f x y =
        if z = y ∧ w = x then (2 : ℂ) ^ n else 0 := fun z w ↦ by
    simp_rw [pauliProd, Matrix.piKronecker_apply, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i j ↦ pauliBasisMat j (z i) (w i) * pauliBasisMat j (x i) (y i))]
    simp_rw [sum_pauliBasisMat_mul_apply]
    by_cases hzw : z = y ∧ w = x
    · rcases hzw with ⟨rfl, rfl⟩; simp
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hzw]
      have hex : ∃ i, ¬(z i = y i ∧ w i = x i) := by
        by_contra hall; push Not at hall
        exact hzw ⟨funext fun i ↦ (hall i).1, funext fun i ↦ (hall i).2⟩
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp_rw [hdelta, mul_ite, mul_zero]
  rw [Finset.sum_comm, Fintype.sum_eq_single x (fun w hw ↦ Finset.sum_eq_zero fun z _ ↦ by
    simp [show ¬(z = y ∧ w = x) from fun h ↦ hw h.2]),
    Fintype.sum_eq_single y (fun z hz ↦ by simp [hz])]
  simp only [and_self, ↓reduceIte, mul_assoc, ← mul_pow,
    inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_pow, mul_one]

private lemma pauli_coeff_real {n : ℕ} {τ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hτ : τ.IsHermitian) (f : Fin n → Fin 4) :
    (pauliProd n f * τ).trace = (((pauliProd n f * τ).trace).re : ℂ) := by
  have hconj : star (pauliProd n f * τ).trace = (pauliProd n f * τ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (isHermitian_pauliProd n f).eq,
      hτ.eq, Matrix.trace_mul_comm]
  exact (Complex.conj_eq_iff_re.mp hconj).symm

private lemma inv_pow_two_smul_one_add_pauliProd_mem_kSeparableStates {n : ℕ}
    {f : Fin n → Fin 4} (hf : f ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ((2 : ℝ)⁻¹ ^ n) • ((1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) +
      (s : ℂ) • pauliProd n f) ∈
      kSeparableStates (fun _ : Fin n ↦ Fin 2) n := by
  let E : Fin n → Bool → Matrix (Fin 2) (Fin 2) ℂ := fun i b ↦ pureProjector (pauliEigenvec (f i) b)
  let Q : (Fin n → Bool) → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
    fun b ↦ Matrix.piKronecker (fun i ↦ E i (b i))
  let sgn : (Fin n → Bool) → ℝ :=
    fun b ↦ ∏ i : Fin n, if f i = 0 then 1 else if b i then -1 else 1
  have hQ_mem : ∀ b, Q b ∈ kSeparableStates (fun _ : Fin n ↦ Fin 2) n := fun b ↦ by
    refine kSeparablePureStates_subset_kSeparableStates _ n (mem_kSeparablePureStates_iff.mpr ?_)
    have hcard : IsKSeparablePure (fun _ : Fin n ↦ Fin 2) (Fintype.card (Fin n)) (Q b) :=
      (isKSeparablePure_card_iff (fun _ : Fin n ↦ Fin 2) (Q b)).mpr
        ⟨fun i ↦ pauliEigenvec (f i) (b i), fun i ↦ sum_norm_sq_pauliEigenvec (f i) (b i), rfl⟩
    simpa [Fintype.card_fin] using hcard
  have hsum_Q : ∑ b : Fin n → Bool, Q b = 1 := by
    ext x y; rw [Matrix.sum_apply]; simp_rw [Q, Matrix.piKronecker_apply]
    rw [← Fintype.prod_sum (fun i bi ↦ E i bi (x i) (y i))]
    have hsite : ∀ i : Fin n, ∑ bi : Bool, E i bi (x i) (y i) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) (x i) (y i) := fun i ↦ by
      rw [Fintype.sum_bool, add_comm]
      exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M (x i) (y i))
        (pureProjector_pauliEigenvec_add_and_sub.1 (f i))
    simp_rw [hsite, ← Matrix.piKronecker_apply, Matrix.piKronecker_one]
  have hsum_sgnQ : ∑ b : Fin n → Bool, (sgn b : ℂ) • Q b = pauliProd n f := by
    ext x y; rw [Matrix.sum_apply]
    simp_rw [Matrix.smul_apply, smul_eq_mul, Q, Matrix.piKronecker_apply, sgn,
      Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    rw [(Fintype.prod_sum (fun (i : Fin n) (bi : Bool) ↦
      ((if f i = 0 then (1 : ℝ) else if bi then -1 else 1 : ℝ) : ℂ) *
        E i bi (x i) (y i))).symm, pauliProd, Matrix.piKronecker_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_bool]
    by_cases hfi : f i = 0
    · simp only [hfi, ↓reduceIte, Complex.ofReal_one, one_mul, add_comm]
      simpa [E, hfi, pauliBasisMat] using congrArg
        (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M (x i) (y i))
        (pureProjector_pauliEigenvec_add_and_sub.1 0)
    · simp only [hfi, ↓reduceIte, Bool.false_eq_true, Complex.ofReal_one, one_mul,
        Complex.ofReal_neg, neg_one_mul]
      rw [neg_add_eq_sub]
      simpa [E] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M (x i) (y i))
        (pureProjector_pauliEigenvec_add_and_sub.2 (f i) hfi)
  have hsum_sgn : ∑ b : Fin n → Bool, sgn b = 0 := by
    dsimp [sgn]
    rw [← Fintype.prod_sum (fun i (bi : Bool) ↦ if f i = 0 then (1 : ℝ) else if bi then -1 else 1)]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hf
    have hi0_ne : f i₀ ≠ 0 := hi₀
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi0_ne])
  have hsgn_sq : ∀ b, sgn b ^ 2 = 1 := fun b ↦ by
    dsimp [sgn]; rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ ↦ by split_ifs <;> norm_num
  have hw_nn : ∀ b, 0 ≤ (2 : ℝ)⁻¹ ^ n * (1 + s * sgn b) := fun b ↦ by
    have h1 : (s * sgn b) ^ 2 = 1 := by
      rw [mul_pow, hsgn_sq b, mul_one]; rcases hs with rfl | rfl <;> norm_num
    exact mul_nonneg (by positivity) (by nlinarith)
  have hw_sum : ∑ b : Fin n → Bool, (2 : ℝ)⁻¹ ^ n * (1 + s * sgn b) = 1 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← Finset.mul_sum, hsum_sgn,
      mul_zero, add_zero, nsmul_eq_mul, mul_one, inv_pow, Nat.cast_pow, Nat.cast_ofNat,
      inv_mul_cancel₀ (by positivity)]
  have hcomb : ((2 : ℝ)⁻¹ ^ n) • ((1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) +
      (s : ℂ) • pauliProd n f) =
      ∑ b : Fin n → Bool, ((2 : ℝ)⁻¹ ^ n * (1 + s * sgn b)) • Q b := by
    change (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) • (1 + (s : ℂ) • pauliProd n f) =
      ∑ b : Fin n → Bool, (((2 : ℝ)⁻¹ ^ n * (1 + s * sgn b) : ℝ) : ℂ) • Q b
    calc
      (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) • (1 + (s : ℂ) • pauliProd n f)
          = (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) • (∑ b, Q b + (s : ℂ) • ∑ b, (sgn b : ℂ) • Q b) := by
            rw [hsum_Q, hsum_sgnQ]
      _ = ∑ b, ((((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * (1 + (s : ℂ) * (sgn b : ℂ))) • Q b := by
            rw [smul_add, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp only [smul_smul, ← add_smul]; congr 1; ring
      _ = ∑ b, (((2 : ℝ)⁻¹ ^ n * (1 + s * sgn b) : ℝ) : ℂ) • Q b :=
            Finset.sum_congr rfl fun b _ ↦ by push_cast; rfl
  rw [hcomb]
  exact (convex_kSeparableStates _ n).sum_mem (fun b _ ↦ hw_nn b) hw_sum (fun b _ ↦ hQ_mem b)

/-- Explicit `n`-qubit Gurvits-Barnum separable ball around `maximallyMixedState`: for all
`1 ≤ n` and `k ≤ n`, `a = 1 / Real.sqrt ((2 : ℝ) ^ n * ((4 : ℝ) ^ n - 1))` is a
`k`-separable-ball radius. -/
theorem isSeparableBallRadius_nQubit {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    IsSeparableBallRadius (fun _ : Fin n ↦ Fin 2) k
      (1 / Real.sqrt ((2 : ℝ) ^ n * ((4 : ℝ) ^ n - 1))) := by
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n - 1 := by
    have : (4 : ℝ) ≤ (4 : ℝ) ^ n := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hn)
    linarith
  refine ⟨by positivity, fun τ hτ_herm hτ_tr hτ_ball ↦ ?_⟩
  refine kSeparableStates_subset_of_le _ (by simpa [Fintype.card_fin] using hk) ?_
  let c : (Fin n → Fin 4) → ℝ := fun f ↦ (2 : ℝ)⁻¹ ^ n * ((pauliProd n f * τ).trace).re
  have hexp : τ = ∑ f : Fin n → Fin 4, (c f : ℂ) • pauliProd n f := by
    conv_lhs => rw [pauliExpansion n τ]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [pauli_coeff_real hτ_herm f]
    simp [c]
  have hc0 : c 0 = (2 : ℝ)⁻¹ ^ n := by
    dsimp [c]; rw [pauliProd_zero, one_mul, hτ_tr, Complex.one_re, mul_one]
  have hmix : maximallyMixedState (fun _ : Fin n ↦ Fin 2) =
      ((2 : ℝ)⁻¹ ^ n) • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by
    rw [maximallyMixedState_def, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast; rw [inv_pow]
  let S : Finset (Fin n → Fin 4) := Finset.univ.erase 0
  have hdiff : τ - maximallyMixedState (fun _ : Fin n ↦ Fin 2) =
      ∑ f ∈ S, (c f : ℂ) • pauliProd n f := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n → Fin 4))
      (fun f ↦ (c f : ℂ) • pauliProd n f) (Finset.mem_univ 0)
    have h0 : (c 0 : ℂ) • pauliProd n 0 = maximallyMixedState (fun _ : Fin n ↦ Fin 2) := by
      rw [hc0, pauliProd_zero, hmix]; rfl
    rw [hexp, ← hsplit, h0]; abel
  have hnorm_sq : ‖τ - maximallyMixedState (fun _ : Fin n ↦ Fin 2)‖ ^ 2 =
      ∑ f ∈ S, (2 : ℝ) ^ n * c f ^ 2 := by
    set D := τ - maximallyMixedState (fun _ : Fin n ↦ Fin 2)
    have hDh : D.IsHermitian := hτ_herm.sub
      (by rw [hmix]; exact isHermitian_real_smul_one' _)
    have hns : ((‖D‖ ^ 2 : ℝ) : ℂ) = (D * D).trace := by
      have h1 := norm_sq_eq_re_inner (𝕜 := ℂ) D
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hDh.eq, RCLike.re_to_complex] at h1
      have hconj : star (D * D).trace = (D * D).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hDh.eq]
      exact (congrArg Complex.ofReal h1).trans (Complex.conj_eq_iff_re.mp hconj)
    have hDD : (D * D).trace = ∑ f ∈ S, (((2 : ℝ) ^ n * c f ^ 2 : ℝ) : ℂ) := by
      rw [hdiff, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_smul, trace_pauliProd_mul]
      refine Finset.sum_congr rfl fun f hf ↦ ?_
      rw [Finset.sum_eq_single f (fun g _ hg ↦ by simp [Ne.symm hg])
        (fun hfn ↦ absurd hf hfn)]
      simp only [↓reduceIte, smul_eq_mul]; push_cast; ring
    have hre := congrArg Complex.re (hns.trans hDD)
    simpa only [Complex.ofReal_re, Complex.re_sum] using hre
  let W : ℝ := ∑ f ∈ S, (2 : ℝ) ^ n * |c f|
  have hS_card : (S.card : ℝ) = (4 : ℝ) ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_sub (Nat.one_le_pow n 4 (by norm_num)),
      Nat.cast_pow]; norm_num
  have hW_sq : W ^ 2 ≤ 1 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun f ↦ (2 : ℝ) ^ n * |c f|)
    have h1 : ∑ _f ∈ S, (1 : ℝ) ^ 2 = (4 : ℝ) ^ n - 1 := by simp [hS_card]
    have h2 : ∑ f ∈ S, ((2 : ℝ) ^ n * |c f|) ^ 2 =
        (2 : ℝ) ^ n * ‖τ - maximallyMixedState (fun _ : Fin n ↦ Fin 2)‖ ^ 2 := by
      rw [hnorm_sq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ ↦ by rw [mul_pow, sq_abs]; ring
    have hball_sq := pow_le_pow_left₀ (norm_nonneg _) hτ_ball 2
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)] at hball_sq
    calc
      W ^ 2 = (∑ f ∈ S, (1 : ℝ) * ((2 : ℝ) ^ n * |c f|)) ^ 2 := by simp [W]
      _ ≤ (∑ _f ∈ S, (1 : ℝ) ^ 2) * ∑ f ∈ S, ((2 : ℝ) ^ n * |c f|) ^ 2 := hcs
      _ = ((2 : ℝ) ^ n * ((4 : ℝ) ^ n - 1)) *
          ‖τ - maximallyMixedState (fun _ : Fin n ↦ Fin 2)‖ ^ 2 := by rw [h1, h2]; ring
      _ ≤ ((2 : ℝ) ^ n * ((4 : ℝ) ^ n - 1)) * (1 / ((2 : ℝ) ^ n * ((4 : ℝ) ^ n - 1))) :=
        mul_le_mul_of_nonneg_left hball_sq (by positivity)
      _ = 1 := by field_simp
  have hW_le : W ≤ 1 := by
    have : 0 ≤ W := Finset.sum_nonneg fun f _ ↦ by positivity
    nlinarith
  let sgn : (Fin n → Fin 4) → ℝ := fun f ↦ if 0 ≤ c f then 1 else -1
  let σf : (Fin n → Fin 4) → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := fun f ↦
    ((2 : ℝ)⁻¹ ^ n) • ((1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) + (sgn f : ℂ) • pauliProd n f)
  let ι' := Option S
  let w : ι' → ℝ | none => 1 - W | some f => (2 : ℝ) ^ n * |c f.1|
  let z : ι' → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ
    | none => maximallyMixedState (fun _ : Fin n ↦ Fin 2) | some f => σf f.1
  have hτ_eq : τ = ∑ j : ι', w j • z j := by
    rw [Fintype.sum_option]
    have hrest : ∑ f : S, ((2 : ℝ) ^ n * |c f.1|) • σf f.1 =
        ((∑ f ∈ S, |c f| : ℝ) : ℂ) • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) +
          ∑ f ∈ S, (c f : ℂ) • pauliProd n f := by
      rw [Finset.sum_coe_sort S (fun f ↦ ((2 : ℝ) ^ n * |c f|) • σf f), Complex.ofReal_sum,
        Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      have hs : sgn f * |c f| = c f := by
        dsimp [sgn]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (not_le.mp h), neg_neg]
      dsimp [σf]
      change (((2 : ℝ) ^ n * |c f| : ℝ) : ℂ) • ((((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) •
          ((1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) + (sgn f : ℂ) • pauliProd n f)) =
        ((|c f| : ℝ) : ℂ) • 1 + (c f : ℂ) • pauliProd n f
      rw [smul_smul, ← Complex.ofReal_mul,
        show ((2 : ℝ) ^ n * |c f|) * (2 : ℝ)⁻¹ ^ n = |c f| by
          rw [mul_assoc, mul_left_comm, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one],
        smul_add, smul_smul, ← Complex.ofReal_mul, mul_comm (|c f|), hs]
    have hnone : (1 - W : ℝ) • maximallyMixedState (fun _ : Fin n ↦ Fin 2) =
        (((1 - W) * (2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by
      rw [hmix, smul_smul]; rfl
    have hW_eq : W * (2 : ℝ)⁻¹ ^ n = ∑ f ∈ S, |c f| := by
      dsimp [W]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun f _ ↦ by
        rw [mul_comm, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
    rw [hrest, hnone, ← add_assoc, ← add_smul, ← Complex.ofReal_add,
      show (1 - W) * (2 : ℝ)⁻¹ ^ n + ∑ f ∈ S, |c f| = (2 : ℝ)⁻¹ ^ n by rw [← hW_eq]; ring,
      ← real_smul_matrix, ← hmix, ← hdiff]
    abel
  rw [hτ_eq]
  refine (convex_kSeparableStates _ n).sum_mem
    (fun j _ ↦ by cases j <;> [exact sub_nonneg.mpr hW_le; positivity]) ?_ (fun j _ ↦ by
      cases j with
      | none => exact maximallyMixedState_mem_kSeparableStates _ (by simp)
      | some f =>
        refine inv_pow_two_smul_one_add_pauliProd_mem_kSeparableStates
          (Finset.mem_erase.mp f.2).1 ?_
        dsimp [sgn]; split_ifs <;> simp)
  rw [Fintype.sum_option, Finset.sum_coe_sort S (fun f ↦ (2 : ℝ) ^ n * |c f|)]
  change (1 - W) + W = 1; ring

private lemma finTwo_eq (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private lemma four_smul_twoQubitPhiPlus_eq_pauli :
    (4 : ℂ) • twoQubitPhiPlus =
      pauliProd 2 ![0, 0] + pauliProd 2 ![1, 1] - pauliProd 2 ![2, 2] + pauliProd 2 ![3, 3] := by
  ext x y
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul,
    twoQubitPhiPlus_apply, pauliProd, Matrix.piKronecker_apply, Fin.prod_univ_two,
    pauliBasisMat, TauCeti.pauli_apply]
  rcases finTwo_eq (x 0) with hx0 | hx0 <;> rcases finTwo_eq (x 1) with hx1 | hx1 <;>
    rcases finTwo_eq (y 0) with hy0 | hy0 <;> rcases finTwo_eq (y 1) with hy1 | hy1 <;>
    simp [hx0, hx1, hy0, hy1, Matrix.one_apply] <;> norm_num

/-- At white-noise level `p = 2 / 3`, the Werner state `whiteNoiseState _ twoQubitPhiPlus (2 / 3)`
is `2`-separable. -/
theorem whiteNoiseState_twoQubitPhiPlus_two_thirds_mem :
    whiteNoiseState (fun _ : Fin 2 ↦ Fin 2) twoQubitPhiPlus (2 / 3) ∈
      kSeparableStates (fun _ : Fin 2 ↦ Fin 2) 2 := by
  let α : Fin 2 → Type := fun _ ↦ Fin 2
  let σ1 := (2 : ℝ)⁻¹ ^ 2 • ((1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) +
    ((1 : ℝ) : ℂ) • pauliProd 2 ![1, 1])
  let σ2 := (2 : ℝ)⁻¹ ^ 2 • ((1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) +
    ((-1 : ℝ) : ℂ) • pauliProd 2 ![2, 2])
  let σ3 := (2 : ℝ)⁻¹ ^ 2 • ((1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) +
    ((1 : ℝ) : ℂ) • pauliProd 2 ![3, 3])
  have h11 : σ1 ∈ kSeparableStates α 2 :=
    inv_pow_two_smul_one_add_pauliProd_mem_kSeparableStates (by decide) (Or.inl rfl)
  have h22 : σ2 ∈ kSeparableStates α 2 :=
    inv_pow_two_smul_one_add_pauliProd_mem_kSeparableStates (by decide) (Or.inr rfl)
  have h33 : σ3 ∈ kSeparableStates α 2 :=
    inv_pow_two_smul_one_add_pauliProd_mem_kSeparableStates (by decide) (Or.inl rfl)
  have h12 := (convex_kSeparableStates α 2) h11 h22 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have havg : (1 / 3 : ℝ) • σ1 + (1 / 3 : ℝ) • σ2 + (1 / 3 : ℝ) • σ3 ∈ kSeparableStates α 2 := by
    rw [show (1 / 3 : ℝ) • σ1 + (1 / 3 : ℝ) • σ2 + (1 / 3 : ℝ) • σ3 =
      (2 / 3 : ℝ) • ((1 / 2 : ℝ) • σ1 + (1 / 2 : ℝ) • σ2) + (1 / 3 : ℝ) • σ3 by module]
    exact (convex_kSeparableStates α 2) h12 h33 (by norm_num) (by norm_num) (by norm_num)
  have heq : whiteNoiseState α twoQubitPhiPlus (2 / 3) =
      (1 / 3 : ℝ) • σ1 + (1 / 3 : ℝ) • σ2 + (1 / 3 : ℝ) • σ3 := by
    have h00 : pauliProd 2 ![0, 0] = 1 := by
      simpa [show (![0, 0] : Fin 2 → Fin 4) = 0 from by ext i; fin_cases i <;> rfl] using
        pauliProd_zero 2
    have hmix : maximallyMixedState α =
        (1 / 4 : ℝ) • (1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) := by
      rw [maximallyMixedState_def, Fintype.card_fun, Fintype.card_fin]; norm_num
    have hphi := four_smul_twoQubitPhiPlus_eq_pauli
    rw [h00] at hphi; rw [whiteNoiseState_def, hmix]
    simp only [σ1, σ2, σ3, real_smul_matrix]
    have hbell : ((1 - (2 / 3 : ℝ) : ℝ) : ℂ) • twoQubitPhiPlus =
        ((1 / 12 : ℝ) : ℂ) • ((4 : ℂ) • twoQubitPhiPlus) := by
      rw [smul_smul]; congr 1; push_cast; norm_num
    rw [hbell, hphi]; push_cast; module
  rwa [heq]

/-- Exact white-noise separability threshold of the two-qubit Bell state `twoQubitPhiPlus`:
`whiteNoiseThreshold (fun _ : Fin 2 ↦ Fin 2) 2 twoQubitPhiPlus = 2 / 3`. -/
theorem whiteNoiseThreshold_twoQubitPhiPlus_eq :
    whiteNoiseThreshold (fun _ : Fin 2 ↦ Fin 2) 2 twoQubitPhiPlus = 2 / 3 := by
  let α : Fin 2 → Type := fun _ ↦ Fin 2
  have hleast := isLeast_whiteNoiseThreshold α (by simp : 2 ≤ Fintype.card (Fin 2)) twoQubitPhiPlus
  refine le_antisymm (hleast.2 ⟨⟨by norm_num, by norm_num⟩,
    whiteNoiseState_twoQubitPhiPlus_two_thirds_mem⟩) ?_
  by_contra hlt
  push Not at hlt
  have hle := re_trace_twoQubitPhiPlus_mul_le_half hleast.1.2
  have hval : ((twoQubitPhiPlus *
      whiteNoiseState α twoQubitPhiPlus (whiteNoiseThreshold α 2 twoQubitPhiPlus)).trace).re =
      1 - (3 / 4 : ℝ) * whiteNoiseThreshold α 2 twoQubitPhiPlus := by
    rw [whiteNoiseState_def, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.real_smul, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, re_trace_twoQubitPhiPlus_self,
      show (twoQubitPhiPlus * maximallyMixedState α).trace =
        (maximallyMixedState α * twoQubitPhiPlus).trace from Matrix.trace_mul_comm _ _,
      re_trace_maximallyMixed_fin2 isDensityMatrix_twoQubitPhiPlus.trace]
    ring
  linarith

end NQubitSeparableBall

end Papers.arxiv_2507_17435
