module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Kuang, Alexis Montoison, Vishwas Rao,
   François Pacaud, Mihai Anitescu, "Recovering sparse DFT from missing signals via interior
   point method on GPU", arXiv:2502.04217 (v1), https://arxiv.org/abs/2502.04217v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Basic
public import Papers.arxiv_2502_04217.FourierFormulation
public import Papers.arxiv_2502_04217.KKTWellPosedness

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Barrier Homotopy KKT System, Duality Measure, and Centrality Neighborhood

This module formalizes the primal-dual interior-point barrier homotopy KKT system, the duality
measure, limit recovery of KKT optimality as $\mu \to 0$, and the centrality neighborhood
conditions from Wei Kuang, Alexis Montoison, Vishwas Rao, François Pacaud,
and Mihai Anitescu, *Recovering sparse DFT from missing signals via interior
point method on GPU* (`arXiv:2502.04217v1`), under standard Lean axioms.

## Main declarations

- **Barrier homotopy KKT system and duality measure**: `IsBarrierKKTSolution`,
  `isBarrierKKTSolution_def`, `isBarrierKKTSolution_iff`, `dualityMeasure`, `dualityMeasure_def`,
  `dualityMeasure_pos`, `mul_dualityMeasure_eq`, `dualityMeasure_eq_of_isBarrierKKTSolution`,
  `isKKTSolution_of_tendsto_isBarrierKKTSolution`.
- **Centrality neighborhood conditions**: `eucNorm`, `primalGradNorm`, `SatisfiesCentrality`,
  `satisfiesCentrality_def`, `satisfiesCentrality_of_isBarrierKKTSolution`.
- **Swapped-sign centrality variant**: `SatisfiesLiteralPaperCentrality`,
  `satisfiesLiteralPaperCentrality_def`.

## Source correspondence

- Section 3.3, Eqs. (3.23)–(3.25) (`\label{eq:kktmu}`, lines 617–650): `IsBarrierKKTSolution`,
  `dualityMeasure`, `dualityMeasure_eq_of_isBarrierKKTSolution`,
  `isKKTSolution_of_tendsto_isBarrierKKTSolution`.
- Section 3.3, Definition 3.5, Eq. (3.26) (`\label{eq:centralpath}`, lines 651–663): `eucNorm`,
  `primalGradNorm`, `SatisfiesCentrality`, `satisfiesCentrality_of_isBarrierKKTSolution`.

## Formalization Notes

- **Section 3.3, Definition 3.5, Eq. (3.26) (`arXiv:2502.04217v1`, lines 658–659)**: Lines
  658–659 print $\|\boldsymbol{z} - \boldsymbol{\beta} - \boldsymbol{s}_1\| \le C\mu$ and
  $\|\boldsymbol{z} + \boldsymbol{\beta} - \boldsymbol{s}_2\| \le C\mu$ with swapped signs on
  $\boldsymbol{\beta}$ relative to Eqs. (3.12), (3.14), and (3.23); `SatisfiesCentrality` uses the
  matching residuals $\boldsymbol{z} + \boldsymbol{\beta} - \boldsymbol{s}_1$ and
  $\boldsymbol{z} - \boldsymbol{\beta} - \boldsymbol{s}_2$, while `SatisfiesLiteralPaperCentrality`
  records the literal swapped-sign predicate for the counterexample in `CentralPathSpeed.lean`.
-/

public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2502_04217

/-! ### 1. Barrier Homotopy KKT System, Duality Measure, and Limit Recovery -/

/-- Action of the product of two $n \times n$ diagonal matrices on the all-ones vector. -/
theorem diagonal_mul_diagonal_mulVec_ones {n : ℕ} (s ν : Fin n → ℝ) :
    (Matrix.diagonal s * Matrix.diagonal ν) *ᵥ (fun _ ↦ (1 : ℝ)) = fun i ↦ s i * ν i := by
  ext i; simp [Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]

/-- Barrier homotopy Karush–Kuhn–Tucker conditions with barrier parameter $\mu$ for the
standard-form slack quadratic program, expressing perturbed complementarity via diagonal matrices
$\mathrm{diag}(s_k)\,\mathrm{diag}(\nu_k)\,e = \mu e$ with $(s_k, \nu_k) > 0$. -/
def IsBarrierKKTSolution {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam μ : ℝ)
    (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) : Prop :=
  Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - y₁ + y₂ = 0 ∧ (fun _ ↦ lam) - y₁ - y₂ = 0 ∧
  y₁ - ν₁ = 0 ∧ y₂ - ν₂ = 0 ∧ z + β - s₁ = 0 ∧ z - β - s₂ = 0 ∧
  ((∀ i, 0 < s₁ i) ∧ (∀ i, 0 < ν₁ i) ∧
    (Matrix.diagonal s₁ * Matrix.diagonal ν₁) *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ μ) ∧
  ((∀ i, 0 < s₂ i) ∧ (∀ i, 0 < ν₂ i) ∧
    (Matrix.diagonal s₂ * Matrix.diagonal ν₂) *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ μ)

/-- Unfolding characterization for `IsBarrierKKTSolution`. -/
theorem isBarrierKKTSolution_def {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam μ : ℝ)
    (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) :
    IsBarrierKKTSolution Mperp b lam μ β z s₁ s₂ y₁ y₂ ν₁ ν₂ ↔
      Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - y₁ + y₂ = 0 ∧ (fun _ ↦ lam) - y₁ - y₂ = 0 ∧
      y₁ - ν₁ = 0 ∧ y₂ - ν₂ = 0 ∧ z + β - s₁ = 0 ∧ z - β - s₂ = 0 ∧
      ((∀ i, 0 < s₁ i) ∧ (∀ i, 0 < ν₁ i) ∧
        (Matrix.diagonal s₁ * Matrix.diagonal ν₁) *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ μ) ∧
      ((∀ i, 0 < s₂ i) ∧ (∀ i, 0 < ν₂ i) ∧
        (Matrix.diagonal s₂ * Matrix.diagonal ν₂) *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ μ) := by rfl

/-- Coordinatewise characterization of `IsBarrierKKTSolution` with $s_{1,i}\nu_{1,i} = \mu$ and
$s_{2,i}\nu_{2,i} = \mu$ for all $i \in \mathrm{Fin}\, n$. -/
@[grind =]
theorem isBarrierKKTSolution_iff {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam μ : ℝ)
    (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) :
    IsBarrierKKTSolution Mperp b lam μ β z s₁ s₂ y₁ y₂ ν₁ ν₂ ↔
      Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - y₁ + y₂ = 0 ∧ (fun _ ↦ lam) - y₁ - y₂ = 0 ∧
      y₁ - ν₁ = 0 ∧ y₂ - ν₂ = 0 ∧ z + β - s₁ = 0 ∧ z - β - s₂ = 0 ∧
      ((∀ i, 0 < s₁ i) ∧ (∀ i, 0 < ν₁ i) ∧ (∀ i, s₁ i * ν₁ i = μ)) ∧
      ((∀ i, 0 < s₂ i) ∧ (∀ i, 0 < ν₂ i) ∧ (∀ i, s₂ i * ν₂ i = μ)) := by
  rw [isBarrierKKTSolution_def]; simp only [diagonal_mul_diagonal_mulVec_ones, funext_iff]

/-- Pairwise coordinate complementarity products for any `IsBarrierKKTSolution`. -/
theorem IsBarrierKKTSolution.mul_eq {obs : Type*} [Fintype obs] {n : ℕ}
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam μ : ℝ} {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ}
    (h : IsBarrierKKTSolution Mperp b lam μ β z s₁ s₂ y₁ y₂ ν₁ ν₂) (i : Fin n) :
    s₁ i * ν₁ i = μ ∧ s₂ i * ν₂ i = μ := by
  rw [isBarrierKKTSolution_iff] at h
  exact ⟨h.2.2.2.2.2.2.1.2.2 i, h.2.2.2.2.2.2.2.2.2 i⟩

/-- Any `IsBarrierKKTSolution` has vanishing primal Lagrangian gradient. -/
theorem IsBarrierKKTSolution.slackLagrangianGrad_eq_zero {obs : Type*} [Fintype obs] {n : ℕ}
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam μ : ℝ} {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ}
    (h : IsBarrierKKTSolution Mperp b lam μ β z s₁ s₂ y₁ y₂ ν₁ ν₂) :
    slackLagrangianGrad Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ = 0 := by
  rcases h with ⟨h1, h2, h3, h4, -⟩; rw [slackLagrangianGrad_def, h1, h2, h3, h4]; rfl

/-- Any `IsBarrierKKTSolution` is primal feasible for the standard-form slack quadratic program. -/
theorem IsBarrierKKTSolution.isSlackFeasible {obs : Type*} [Fintype obs] {n : ℕ}
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam μ : ℝ} {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ}
    (h : IsBarrierKKTSolution Mperp b lam μ β z s₁ s₂ y₁ y₂ ν₁ ν₂) :
    IsSlackFeasible β z s₁ s₂ := by
  rw [isSlackFeasible_def]
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, fun j ↦ (h.2.2.2.2.2.2.1.1 j).le,
    fun j ↦ (h.2.2.2.2.2.2.2.1 j).le⟩

/-- In positive dimension, any `IsBarrierKKTSolution` forces $\mu > 0$. -/
theorem IsBarrierKKTSolution.mu_pos {obs : Type*} [Fintype obs] {n : ℕ} [NeZero n]
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam μ : ℝ} {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ}
    (h : IsBarrierKKTSolution Mperp b lam μ β z s₁ s₂ y₁ y₂ ν₁ ν₂) : 0 < μ := by
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  rw [← (h.mul_eq i₀).1]; exact mul_pos (h.2.2.2.2.2.2.1.1 i₀) (h.2.2.2.2.2.2.1.2.1 i₀)

/-- Primal-dual interior-point duality measure
$\mu = \frac{1}{2n} (\nu_1^\top s_1 + \nu_2^\top s_2)$. -/
noncomputable def dualityMeasure {n : ℕ} (s₁ s₂ ν₁ ν₂ : Fin n → ℝ) : ℝ :=
  (1 / (2 * (n : ℝ))) * (ν₁ ⬝ᵥ s₁ + ν₂ ⬝ᵥ s₂)

/-- Unfolding equation for `dualityMeasure`. -/
theorem dualityMeasure_def {n : ℕ} (s₁ s₂ ν₁ ν₂ : Fin n → ℝ) :
    dualityMeasure s₁ s₂ ν₁ ν₂ = (1 / (2 * (n : ℝ))) * (ν₁ ⬝ᵥ s₁ + ν₂ ⬝ᵥ s₂) := by rfl

/-- Rescaling identity $2n\,\mu = \nu_1^\top s_1 + \nu_2^\top s_2$ in positive dimension. -/
theorem mul_dualityMeasure_eq {n : ℕ} [NeZero n] (s₁ s₂ ν₁ ν₂ : Fin n → ℝ) :
    (2 * (n : ℝ)) * dualityMeasure s₁ s₂ ν₁ ν₂ = ν₁ ⬝ᵥ s₁ + ν₂ ⬝ᵥ s₂ := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [dualityMeasure_def]; field_simp [hn]

/-- Nonnegativity of `dualityMeasure` for componentwise nonnegative $(s_1, s_2, \nu_1, \nu_2)$. -/
theorem dualityMeasure_nonneg {n : ℕ} {s₁ s₂ ν₁ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 ≤ s₁ i) (hs₂ : ∀ i, 0 ≤ s₂ i) (hν₁ : ∀ i, 0 ≤ ν₁ i) (hν₂ : ∀ i, 0 ≤ ν₂ i) :
    0 ≤ dualityMeasure s₁ s₂ ν₁ ν₂ := by
  rw [dualityMeasure_def]
  have h1 : 0 ≤ ν₁ ⬝ᵥ s₁ := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hν₁ i) (hs₁ i)
  have h2 : 0 ≤ ν₂ ⬝ᵥ s₂ := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hν₂ i) (hs₂ i)
  positivity

/-- Strict positivity of `dualityMeasure` in positive dimension when
$(s_1, s_2, \nu_1, \nu_2) > 0$. -/
theorem dualityMeasure_pos {n : ℕ} [NeZero n] {s₁ s₂ ν₁ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₁ : ∀ i, 0 < ν₁ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    0 < dualityMeasure s₁ s₂ ν₁ ν₂ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h1 : 0 < ν₁ ⬝ᵥ s₁ := Finset.sum_pos (fun i _ ↦ mul_pos (hν₁ i) (hs₁ i)) Finset.univ_nonempty
  have h2 : 0 < ν₂ ⬝ᵥ s₂ := Finset.sum_pos (fun i _ ↦ mul_pos (hν₂ i) (hs₂ i)) Finset.univ_nonempty
  rw [dualityMeasure_def]; positivity

/-- Intrinsic identity `dualityMeasure s₁ s₂ ν₁ ν₂ = μ` at every solution of
`IsBarrierKKTSolution` in positive dimension. -/
theorem dualityMeasure_eq_of_isBarrierKKTSolution {obs : Type*} [Fintype obs] {n : ℕ} [NeZero n]
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam μ : ℝ} {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ}
    (h : IsBarrierKKTSolution Mperp b lam μ β z s₁ s₂ y₁ y₂ ν₁ ν₂) :
    dualityMeasure s₁ s₂ ν₁ ν₂ = μ := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hd : ∀ (s ν : Fin n → ℝ), (∀ i, s i * ν i = μ) → ν ⬝ᵥ s = (n : ℝ) * μ := fun s ν hm ↦ by
    simp only [dotProduct]; rw [Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, hm i]]
    simp [nsmul_eq_mul]
  rw [dualityMeasure_def, hd s₁ ν₁ (fun i ↦ (h.mul_eq i).1), hd s₂ ν₂ (fun i ↦ (h.mul_eq i).2)]
  field_simp [hn]; ring

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter ι} (s : Finset α)
    {f : α → ι → ℝ} {g : α → ℝ} (hf : ∀ a ∈ s, Filter.Tendsto (f a) l (𝓝 (g a))) :
    Filter.Tendsto (fun k ↦ ∑ a ∈ s, f a k) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_mulVec_nhds {ι α β : Type*} [Fintype β] {l : Filter ι}
    (M : Matrix α β ℝ) {u : ι → β → ℝ} {uStar : β → ℝ} (hu : Filter.Tendsto u l (𝓝 uStar)) :
    Filter.Tendsto (fun k ↦ M *ᵥ u k) l (𝓝 (M *ᵥ uStar)) := by
  rw [tendsto_pi_nhds] at hu ⊢; intro r; simp only [Matrix.mulVec, dotProduct]
  exact tendsto_sum_finset Finset.univ fun j _ ↦ (hu j).const_mul (M r j)

/-- Recovery of the Karush–Kuhn–Tucker conditions as the barrier parameter tends to zero:
any convergent family of solutions of `IsBarrierKKTSolution` along a nontrivial filter with
$\mu_k \to 0$ converges to a solution of `IsKKTSolution`. -/
theorem isKKTSolution_of_tendsto_isBarrierKKTSolution {ι obs : Type*} [Fintype obs] {n : ℕ}
    {l : Filter ι} [l.NeBot] {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam : ℝ} {μ : ι → ℝ}
    {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : ι → Fin n → ℝ}
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
    (hBarrier : ∀ k,
      IsBarrierKKTSolution Mperp b lam (μ k) (β k) (z k) (s₁ k) (s₂ k) (y₁ k) (y₂ k) (ν₁ k) (ν₂ k))
    (hμ : Filter.Tendsto μ l (𝓝 0))
    (hβ : Filter.Tendsto β l (𝓝 βStar)) (hz : Filter.Tendsto z l (𝓝 zStar))
    (hs₁ : Filter.Tendsto s₁ l (𝓝 s₁Star)) (hs₂ : Filter.Tendsto s₂ l (𝓝 s₂Star))
    (hy₁ : Filter.Tendsto y₁ l (𝓝 y₁Star)) (hy₂ : Filter.Tendsto y₂ l (𝓝 y₂Star))
    (hν₁ : Filter.Tendsto ν₁ l (𝓝 ν₁Star)) (hν₂ : Filter.Tendsto ν₂ l (𝓝 ν₂Star)) :
    IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star := by
  rw [isKKTSolution_def]
  have eq_zero_of_tendsto : ∀ {f : ι → Fin n → ℝ} {fStar : Fin n → ℝ},
      (∀ k, f k = 0) → Filter.Tendsto f l (𝓝 fStar) → fStar = 0 := fun {f fStar} hf0 hft ↦
    tendsto_nhds_unique hft ((funext hf0 : f = fun _ ↦ 0) ▸ tendsto_const_nhds)
  have nonneg_of_pos : ∀ {v : ι → Fin n → ℝ} {vStar : Fin n → ℝ},
      (∀ k j, 0 < v k j) → Filter.Tendsto v l (𝓝 vStar) → ∀ j, 0 ≤ vStar j :=
    fun hv hvt j ↦ ge_of_tendsto ((tendsto_pi_nhds.1 hvt) j)
      (Filter.Eventually.of_forall fun k ↦ (hv k j).le)
  have compl_lim : ∀ {s ν : ι → Fin n → ℝ} {sStar νStar : Fin n → ℝ},
      (∀ k j, s k j * ν k j = μ k) → Filter.Tendsto s l (𝓝 sStar) →
      Filter.Tendsto ν l (𝓝 νStar) → sStar ⬝ᵥ νStar = 0 := fun {s ν sStar νStar} hm hs hν ↦ by
    have ht1 : Filter.Tendsto (fun k ↦ s k ⬝ᵥ ν k) l (𝓝 (sStar ⬝ᵥ νStar)) :=
      tendsto_sum_finset Finset.univ fun j _ ↦ ((tendsto_pi_nhds.1 hs) j).mul
        ((tendsto_pi_nhds.1 hν) j)
    have ht2 : Filter.Tendsto (fun k ↦ s k ⬝ᵥ ν k) l (𝓝 0) := by
      have heq : (fun k ↦ s k ⬝ᵥ ν k) = fun k ↦ ∑ _j : Fin n, μ k := by
        ext k; simp only [dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ hm k j
      rw [heq, show (0 : ℝ) = ∑ _j : Fin n, (0 : ℝ) by simp]
      exact tendsto_sum_finset Finset.univ fun _ _ ↦ hμ
    exact tendsto_nhds_unique ht1 ht2
  have hb : Filter.Tendsto (fun _ : ι ↦ b) l (𝓝 b) := tendsto_const_nhds
  have hMβ := tendsto_mulVec_nhds Mperpᵀ ((tendsto_mulVec_nhds Mperp hβ).sub hb)
  have hlamc : Filter.Tendsto (fun _ : ι ↦ fun _ : Fin n ↦ lam) l (𝓝 fun _ ↦ lam) :=
    tendsto_const_nhds
  exact ⟨eq_zero_of_tendsto (fun k ↦ (hBarrier k).1) ((hMβ.sub hy₁).add hy₂),
    eq_zero_of_tendsto (fun k ↦ (hBarrier k).2.1) ((hlamc.sub hy₁).sub hy₂),
    eq_zero_of_tendsto (fun k ↦ (hBarrier k).2.2.1) (hy₁.sub hν₁),
    eq_zero_of_tendsto (fun k ↦ (hBarrier k).2.2.2.1) (hy₂.sub hν₂),
    eq_zero_of_tendsto (fun k ↦ (hBarrier k).2.2.2.2.1) ((hz.add hβ).sub hs₁),
    eq_zero_of_tendsto (fun k ↦ (hBarrier k).2.2.2.2.2.1) ((hz.sub hβ).sub hs₂),
    nonneg_of_pos (fun k ↦ (hBarrier k).2.2.2.2.2.2.1.1) hs₁,
    nonneg_of_pos (fun k ↦ (hBarrier k).2.2.2.2.2.2.1.2.1) hν₁,
    compl_lim (fun k j ↦ ((hBarrier k).mul_eq j).1) hs₁ hν₁,
    nonneg_of_pos (fun k ↦ (hBarrier k).2.2.2.2.2.2.2.1) hs₂,
    nonneg_of_pos (fun k ↦ (hBarrier k).2.2.2.2.2.2.2.2.1) hν₂,
    compl_lim (fun k j ↦ ((hBarrier k).mul_eq j).2) hs₂ hν₂⟩

/-! ### 2. Euclidean Residual Norms and Centrality Neighborhood Conditions -/

/-- Euclidean $\ell_2$ norm $\sqrt{\sum_i v_i^2}$ on $\mathbb{R}^n$. -/
noncomputable def eucNorm {n : ℕ} (v : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)

/-- Unfolding equation for `eucNorm`. -/
theorem eucNorm_def {n : ℕ} (v : Fin n → ℝ) : eucNorm v = Real.sqrt (∑ i, v i ^ 2) := by rfl

/-- The Euclidean norm of the zero vector is zero. -/
@[simp, grind =]
theorem eucNorm_zero {n : ℕ} : eucNorm (0 : Fin n → ℝ) = 0 := by simp [eucNorm]

/-- Nonnegativity of `eucNorm`. -/
theorem eucNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ eucNorm v := Real.sqrt_nonneg _

/-- Squared Euclidean norm identity `eucNorm v ^ 2 = ∑ i, v i ^ 2`. -/
@[simp, grind =]
theorem sq_eucNorm {n : ℕ} (v : Fin n → ℝ) : eucNorm v ^ 2 = ∑ i, v i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Coordinatewise bound $|v_i| \le \mathrm{eucNorm}(v)$ for every $i \in \mathrm{Fin}\, n$. -/
theorem abs_apply_le_eucNorm {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : |v i| ≤ eucNorm v := by
  rw [← Real.sqrt_sq_eq_abs, eucNorm_def]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i))

/-- Four-block Euclidean $\ell_2$ norm of the primal Lagrangian gradient
$\nabla_{(\beta, z, s_1, s_2)} L(\beta, z, s_1, s_2, y_1, y_2, \nu_1, \nu_2)$. -/
noncomputable def primalGradNorm {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ)
    (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) : ℝ :=
  let g := slackLagrangianGrad Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂
  Real.sqrt (∑ i, g.1 i ^ 2 + ∑ i, g.2.1 i ^ 2 + ∑ i, g.2.2.1 i ^ 2 + ∑ i, g.2.2.2 i ^ 2)

/-- Unfolding equation for `primalGradNorm`. -/
theorem primalGradNorm_def {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ)
    (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) :
    primalGradNorm Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ =
      let g := slackLagrangianGrad Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂
      Real.sqrt
        (∑ i, g.1 i ^ 2 + ∑ i, g.2.1 i ^ 2 + ∑ i, g.2.2.1 i ^ 2 + ∑ i, g.2.2.2 i ^ 2) := by rfl

/-- Nonnegativity of `primalGradNorm`. -/
theorem primalGradNorm_nonneg {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ)
    (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) :
    0 ≤ primalGradNorm Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ := Real.sqrt_nonneg _

/-- Squared four-block Euclidean norm of `slackLagrangianGrad`. -/
theorem sq_primalGradNorm {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam : ℝ)
    (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) :
    primalGradNorm Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ ^ 2 =
      (∑ i, (Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - y₁ + y₂) i ^ 2) +
      (∑ i, ((fun _ : Fin n ↦ lam) - y₁ - y₂) i ^ 2) +
      (∑ i, (y₁ - ν₁) i ^ 2) + (∑ i, (y₂ - ν₂) i ^ 2) := by
  rw [primalGradNorm_def, slackLagrangianGrad_def]; dsimp only
  exact Real.sq_sqrt (add_nonneg (add_nonneg (add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Centrality conditions with residual constant $C$ and centrality parameter $\gamma$ around the
central path, bounding the primal Lagrangian gradient norm and equality constraint residuals
$z + \beta - s_1$, $z - \beta - s_2$ by $C\mu$ and enforcing $(s_1, s_2, \nu_1, \nu_2) > 0$ with
pairwise centrality $s_{k,i} \nu_{k,i} \ge \gamma \mu$, where $\mu$ is `dualityMeasure`. -/
def SatisfiesCentrality {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam C γ : ℝ)
    (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) : Prop :=
  let μ := dualityMeasure s₁ s₂ ν₁ ν₂
  primalGradNorm Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ ≤ C * μ ∧
  eucNorm (z + β - s₁) ≤ C * μ ∧ eucNorm (z - β - s₂) ≤ C * μ ∧
  (∀ i, 0 < s₁ i ∧ 0 < s₂ i ∧ 0 < ν₁ i ∧ 0 < ν₂ i) ∧
  (∀ i, γ * μ ≤ s₁ i * ν₁ i ∧ γ * μ ≤ s₂ i * ν₂ i)

/-- Unfolding characterization for `SatisfiesCentrality`. -/
theorem satisfiesCentrality_def {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam C γ : ℝ)
    (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) :
    SatisfiesCentrality Mperp b lam C γ β z s₁ s₂ y₁ y₂ ν₁ ν₂ ↔
      primalGradNorm Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ ≤ C * dualityMeasure s₁ s₂ ν₁ ν₂ ∧
      eucNorm (z + β - s₁) ≤ C * dualityMeasure s₁ s₂ ν₁ ν₂ ∧
      eucNorm (z - β - s₂) ≤ C * dualityMeasure s₁ s₂ ν₁ ν₂ ∧
      (∀ i, 0 < s₁ i ∧ 0 < s₂ i ∧ 0 < ν₁ i ∧ 0 < ν₂ i) ∧
      (∀ i, γ * dualityMeasure s₁ s₂ ν₁ ν₂ ≤ s₁ i * ν₁ i ∧
        γ * dualityMeasure s₁ s₂ ν₁ ν₂ ≤ s₂ i * ν₂ i) := by rfl

/-- In positive dimension, any iterate satisfying `SatisfiesCentrality` has strictly positive
duality measure. -/
theorem SatisfiesCentrality.dualityMeasure_pos {obs : Type*} [Fintype obs] {n : ℕ} [NeZero n]
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam C γ : ℝ} {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ}
    (h : SatisfiesCentrality Mperp b lam C γ β z s₁ s₂ y₁ y₂ ν₁ ν₂) :
    0 < dualityMeasure s₁ s₂ ν₁ ν₂ :=
  Papers.arxiv_2502_04217.dualityMeasure_pos
    (fun i ↦ (h.2.2.2.1 i).1) (fun i ↦ (h.2.2.2.1 i).2.1)
    (fun i ↦ (h.2.2.2.1 i).2.2.1) (fun i ↦ (h.2.2.2.1 i).2.2.2)

/-- Pairwise upper bound $s_{k,i} \nu_{k,i} \le 2n\,\mu$ for any iterate satisfying
`SatisfiesCentrality` in positive dimension. -/
theorem SatisfiesCentrality.mul_le_two_mul_n_mul_dualityMeasure
    {obs : Type*} [Fintype obs] {n : ℕ} [NeZero n]
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam C γ : ℝ} {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ}
    (h : SatisfiesCentrality Mperp b lam C γ β z s₁ s₂ y₁ y₂ ν₁ ν₂) (i : Fin n) :
    s₁ i * ν₁ i ≤ (2 * (n : ℝ)) * dualityMeasure s₁ s₂ ν₁ ν₂ ∧
      s₂ i * ν₂ i ≤ (2 * (n : ℝ)) * dualityMeasure s₁ s₂ ν₁ ν₂ := by
  rw [mul_dualityMeasure_eq]; have hpos := h.2.2.2.1
  have h1_le : s₁ i * ν₁ i ≤ ν₁ ⬝ᵥ s₁ := by
    rw [mul_comm]; exact Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hpos j).2.2.1.le (hpos j).1.le) (Finset.mem_univ i)
  have h2_le : s₂ i * ν₂ i ≤ ν₂ ⬝ᵥ s₂ := by
    rw [mul_comm]; exact Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hpos j).2.2.2.le (hpos j).2.1.le) (Finset.mem_univ i)
  have hd1_nn : 0 ≤ ν₁ ⬝ᵥ s₁ := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hpos j).2.2.1.le (hpos j).1.le
  have hd2_nn : 0 ≤ ν₂ ⬝ᵥ s₂ := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hpos j).2.2.2.le (hpos j).2.1.le
  exact ⟨by linarith, by linarith⟩

/-- Every solution of `IsBarrierKKTSolution` in positive dimension automatically satisfies
`SatisfiesCentrality` whenever $0 \le C$ and $\gamma \le 1$. -/
theorem satisfiesCentrality_of_isBarrierKKTSolution {obs : Type*} [Fintype obs] {n : ℕ} [NeZero n]
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam μ C γ : ℝ} (hC : 0 ≤ C) (hγ : γ ≤ 1)
    {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ}
    (h : IsBarrierKKTSolution Mperp b lam μ β z s₁ s₂ y₁ y₂ ν₁ ν₂) :
    SatisfiesCentrality Mperp b lam C γ β z s₁ s₂ y₁ y₂ ν₁ ν₂ := by
  rw [satisfiesCentrality_def, dualityMeasure_eq_of_isBarrierKKTSolution h]
  have hCμ : 0 ≤ C * μ := mul_nonneg hC h.mu_pos.le
  have hgrad0 : primalGradNorm Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ = 0 := by
    rw [primalGradNorm_def, h.slackLagrangianGrad_eq_zero]; simp
  refine ⟨by linarith, by rw [h.2.2.2.2.1, eucNorm_zero]; exact hCμ,
    by rw [h.2.2.2.2.2.1, eucNorm_zero]; exact hCμ,
    fun i ↦ ⟨h.2.2.2.2.2.2.1.1 i, h.2.2.2.2.2.2.2.1 i,
      h.2.2.2.2.2.2.1.2.1 i, h.2.2.2.2.2.2.2.2.1 i⟩, fun i ↦ ?_⟩
  rw [(h.mul_eq i).1, (h.mul_eq i).2]; exact ⟨by nlinarith [h.mu_pos], by nlinarith [h.mu_pos]⟩

/-- Literal swapped-sign centrality predicate replacing `z + β - s₁` and `z - β - s₂` with
`z - β - s₁` and `z + β - s₂`. -/
def SatisfiesLiteralPaperCentrality {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam C γ : ℝ)
    (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) : Prop :=
  let μ := dualityMeasure s₁ s₂ ν₁ ν₂
  primalGradNorm Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ ≤ C * μ ∧
  eucNorm (z - β - s₁) ≤ C * μ ∧ eucNorm (z + β - s₂) ≤ C * μ ∧
  (∀ i, 0 < s₁ i ∧ 0 < s₂ i ∧ 0 < ν₁ i ∧ 0 < ν₂ i) ∧
  (∀ i, γ * μ ≤ s₁ i * ν₁ i ∧ γ * μ ≤ s₂ i * ν₂ i)

/-- Unfolding characterization for `SatisfiesLiteralPaperCentrality`. -/
theorem satisfiesLiteralPaperCentrality_def {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (b : obs → ℝ) (lam C γ : ℝ)
    (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ) :
    SatisfiesLiteralPaperCentrality Mperp b lam C γ β z s₁ s₂ y₁ y₂ ν₁ ν₂ ↔
      primalGradNorm Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂ ≤ C * dualityMeasure s₁ s₂ ν₁ ν₂ ∧
      eucNorm (z - β - s₁) ≤ C * dualityMeasure s₁ s₂ ν₁ ν₂ ∧
      eucNorm (z + β - s₂) ≤ C * dualityMeasure s₁ s₂ ν₁ ν₂ ∧
      (∀ i, 0 < s₁ i ∧ 0 < s₂ i ∧ 0 < ν₁ i ∧ 0 < ν₂ i) ∧
      (∀ i, γ * dualityMeasure s₁ s₂ ν₁ ν₂ ≤ s₁ i * ν₁ i ∧
        γ * dualityMeasure s₁ s₂ ν₁ ν₂ ≤ s₂ i * ν₂ i) := by rfl

end Papers.arxiv_2502_04217
