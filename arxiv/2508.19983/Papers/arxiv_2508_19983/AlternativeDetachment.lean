module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Franco, J. J. L. Velázquez, "Critical
   lack of equilibrium in stochastic kinetic proofreading", arXiv:2508.19983,
   https://arxiv.org/abs/2508.19983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19983.Parameters

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Alternative Model 1: Detachment Rate Depending on $\Delta$

This module formalizes Section 8.1 of E. Franco and J. J. L. Velázquez, *Critical lack of
equilibrium in stochastic kinetic proofreading* (`arXiv:2508.19983`), analyzing the kinetic
proofreading network in which the cycle affinity $\Delta$ enters through the $k$-dependent
detachment rate $e^{\sigma + k\Delta}$.

## Main declarations

- `Papers.arxiv_2508_19983.detachmentCycleRatio`,
  `Papers.arxiv_2508_19983.detachmentCycleRatio_eq_exp`,
  `Papers.arxiv_2508_19983.detachmentCycleRatio_eq_one_iff`: cycle affinity ratio equals
  $e^\Delta$ (detailed balance iff $\Delta = 0$).
- `Papers.arxiv_2508_19983.detachmentSteadyS`, `Papers.arxiv_2508_19983.detachmentSteadyZero`,
  `Papers.arxiv_2508_19983.detachmentSteadyRec`,
  `Papers.arxiv_2508_19983.detachmentHom_exp_iff`: steady-state residuals of `\eqref{ODEsalt1}`
  and exponential WKB reformulation `\eqref{hom alt1}`.
- `Papers.arxiv_2508_19983.detachmentTruncSol`,
  `Papers.arxiv_2508_19983.detachmentTruncSol_nonneg`,
  `Papers.arxiv_2508_19983.detachmentTruncSol_mono`,
  `Papers.arxiv_2508_19983.detachmentTruncSol_le_exp`: finite-truncation solutions constructed
  via a discrete maximum principle.
- `Papers.arxiv_2508_19983.detachmentUnitSeq`, `Papers.arxiv_2508_19983.detachmentSteadySeq`,
  `Papers.arxiv_2508_19983.detachmentSteadySeq_zero`,
  `Papers.arxiv_2508_19983.detachmentSteadySeq_recurrence`,
  `Papers.arxiv_2508_19983.detachmentSteadySeq_pos`,
  `Papers.arxiv_2508_19983.tendsto_detachmentSteadySeq_div_exp`,
  `Papers.arxiv_2508_19983.detachmentSteadySeq_weighted_summable`,
  `Papers.arxiv_2508_19983.detachmentSteadySeq_summable`,
  `Papers.arxiv_2508_19983.detachmentSteadySeq_steadyS`: exact positive steady-state sequence
  and asymptotic $\lim_{k \to \infty} \tilde{n}_k / e^{-\sigma - k(E + \Delta)} = \tilde{n}_S$,
  showing the spatial decay exponent $E + \Delta$ is independent of $\sigma$.
- `Papers.arxiv_2508_19983.exists_detachmentSteadySeq_asymptotic_constant`: verbatim
  confirmation of `\eqref{behaviour nk alt1}` with $C = e^{-2\sigma}$.
- `Papers.arxiv_2508_19983.detachmentWrittenLine2077_erratum`: omission of $\tilde{n}_S$ in
  the intermediate display at `main.tex:2077`.

## Source correspondence

In `main.tex` (`arXiv:2508.19983`):
- Section 8.1: cycle `\eqref{cycleDelta1}`, ODE system `\eqref{ODEsalt1}`, homogeneous WKB equation
  `\eqref{hom alt1}`, and steady-state asymptotic `\eqref{behaviour nk alt1}`.

## Formalization Notes

In Section 8.1, `\eqref{behaviour nk alt1}` (`main.tex:2043`) holds for the suitable constant
$C = e^{-2\sigma}$ (`exists_detachmentSteadySeq_asymptotic_constant`), while the intermediate
display at `main.tex:2077` omits the factor $\tilde{n}_S$ on the right-hand side
(`detachmentWrittenLine2077_erratum`).
-/

public section

open Filter Topology

namespace Papers.arxiv_2508_19983

/-! ### Detachment Rate Depending on $\Delta$ -/

section DetachmentModel

/-- Cycle product ratio for the $\Delta$-dependent detachment network:
$\frac{e^{-kE} \cdot \alpha \cdot e^{\sigma + (k+1)\Delta}}{e^{\sigma + k\Delta} \cdot
(\alpha e^E) \cdot e^{-(k+1)E}}$. -/
@[expose] noncomputable def detachmentCycleRatio (α E Δ σ : ℝ) (k : ℕ) : ℝ :=
  (Real.exp (-(k : ℝ) * E) * α * Real.exp (σ + ((k : ℝ) + 1) * Δ)) /
    (Real.exp (σ + (k : ℝ) * Δ) * (α * Real.exp E) * Real.exp (-((k : ℝ) + 1) * E))

/-- The cycle product ratio equals $e^\Delta$ for every cycle $k \in \mathbb{N}$. -/
theorem detachmentCycleRatio_eq_exp {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) (k : ℕ) :
    detachmentCycleRatio α E Δ σ k = Real.exp Δ := by
  rw [detachmentCycleRatio]
  have h1 : Real.exp (-(k : ℝ) * E) * Real.exp (σ + ((k : ℝ) + 1) * Δ) =
      Real.exp (-(k : ℝ) * E + (σ + ((k : ℝ) + 1) * Δ)) := by
    rw [← Real.exp_add]
  have h2 : Real.exp (σ + (k : ℝ) * Δ) * Real.exp E * Real.exp (-((k : ℝ) + 1) * E) =
      Real.exp (σ + (k : ℝ) * Δ - (k : ℝ) * E) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    (Real.exp (-(k : ℝ) * E) * α * Real.exp (σ + ((k : ℝ) + 1) * Δ)) /
        (Real.exp (σ + (k : ℝ) * Δ) * (α * Real.exp E) * Real.exp (-((k : ℝ) + 1) * E))
      = (α * (Real.exp (-(k : ℝ) * E) * Real.exp (σ + ((k : ℝ) + 1) * Δ))) /
          (α * (Real.exp (σ + (k : ℝ) * Δ) * Real.exp E * Real.exp (-((k : ℝ) + 1) * E))) := by
          ring
    _ = Real.exp (-(k : ℝ) * E + (σ + ((k : ℝ) + 1) * Δ)) /
          Real.exp (σ + (k : ℝ) * Δ - (k : ℝ) * E) := by
          rw [h1, h2, mul_div_mul_left _ _ hα]
    _ = Real.exp Δ := by
          rw [← Real.exp_sub]
          congr 1
          ring

/-- The $\Delta$-dependent detachment network satisfies the Wegscheider cycle detailed-balance
condition if and only if $\Delta = 0$. -/
theorem detachmentCycleRatio_eq_one_iff {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) (k : ℕ) :
    detachmentCycleRatio α E Δ σ k = 1 ↔ Δ = 0 := by
  rw [detachmentCycleRatio_eq_exp hα, Real.exp_eq_one_iff]

/-- Free-ligand steady-state residual for the $\Delta$-dependent detachment network:
$-\frac{n_S}{1 - e^{-E}} + e^\sigma \sum_{k=0}^\infty n_k e^{k\Delta}$. -/
@[expose] noncomputable def detachmentSteadyS (E Δ σ nS : ℝ) (n : ℕ → ℝ) : ℝ :=
  - nS / (1 - Real.exp (-E)) + Real.exp σ * ∑' k : ℕ, n k * Real.exp ((k : ℝ) * Δ)

/-- Boundary steady-state residual at $k = 0$ for the $\Delta$-dependent detachment network:
$n_S - e^\sigma n_0 + \alpha e^E n_1 - \alpha n_0$. -/
@[expose] noncomputable def detachmentSteadyZero (α E σ nS : ℝ) (n : ℕ → ℝ) : ℝ :=
  nS - Real.exp σ * n 0 + α * Real.exp E * n 1 - α * n 0

/-- Interior steady-state residual at $k \ge 1$ for the $\Delta$-dependent detachment network:
$n_S e^{-kE} - (e^{\sigma + k\Delta} + \alpha e^E + \alpha) n_k + \alpha e^E n_{k+1} +
\alpha n_{k-1}$. -/
@[expose] noncomputable def detachmentSteadyRec (α E Δ σ nS : ℝ) (n : ℕ → ℝ) (k : ℕ) : ℝ :=
  nS * Real.exp (-(k : ℝ) * E) -
    (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * n k +
    α * Real.exp E * n (k + 1) + α * n (k - 1)

/-- Under the exponential substitution $\tilde{n}_k^{(h)} = e^{W_k}$, the homogeneous interior
recurrence is equivalent to
$\alpha(e^{E + W_{k+1} - W_k} + e^{W_{k-1} - W_k}) = e^{\sigma + k\Delta} + \alpha + \alpha e^E$. -/
theorem detachmentHom_exp_iff (α E Δ σ : ℝ) (W : ℕ → ℝ) (k : ℕ) :
    α * Real.exp E * Real.exp (W (k + 1)) + α * Real.exp (W (k - 1)) -
        (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * Real.exp (W k) = 0 ↔
      α * (Real.exp (E + W (k + 1) - W k) + Real.exp (W (k - 1) - W k)) =
        Real.exp (σ + (k : ℝ) * Δ) + α + α * Real.exp E := by
  have h1 : Real.exp E * Real.exp (W (k + 1)) =
      Real.exp (E + W (k + 1) - W k) * Real.exp (W k) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (W (k - 1)) = Real.exp (W (k - 1) - W k) * Real.exp (W k) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hfac : α * Real.exp E * Real.exp (W (k + 1)) + α * Real.exp (W (k - 1)) -
      (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * Real.exp (W k) =
      (α * (Real.exp (E + W (k + 1) - W k) + Real.exp (W (k - 1) - W k)) -
        (Real.exp (σ + (k : ℝ) * Δ) + α + α * Real.exp E)) * Real.exp (W k) := by
    rw [mul_assoc α (Real.exp E), h1, h2]
    ring
  rw [hfac, mul_eq_zero, or_iff_left (Real.exp_pos (W k)).ne', sub_eq_zero]

private noncomputable def detachmentLinearOp (α E Δ σ : ℝ) (K : ℕ) :
    (Fin (K + 1) → ℝ) →ₗ[ℝ] (Fin (K + 1) → ℝ) where
  toFun x k :=
    if hk0 : (k : ℕ) = 0 then
      (Real.exp σ + α) * x k -
        (if hkK : (k : ℕ) < K then α * Real.exp E * x ⟨(k : ℕ) + 1, by omega⟩ else 0)
    else
      (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * x k -
        (if hkK : (k : ℕ) < K then α * Real.exp E * x ⟨(k : ℕ) + 1, by omega⟩ else 0) -
        α * x ⟨(k : ℕ) - 1, by omega⟩
  map_add' x y := by
    ext k
    dsimp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext k
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private lemma detachmentLinearOp_zero_of_lt (α E Δ σ : ℝ) (K : ℕ) (x : Fin (K + 1) → ℝ)
    {k : Fin (K + 1)} (hk0 : (k : ℕ) = 0) (hkK : (k : ℕ) < K) :
    detachmentLinearOp α E Δ σ K x k =
      (Real.exp σ + α) * x k - α * Real.exp E * x ⟨(k : ℕ) + 1, by omega⟩ := by
  dsimp only [detachmentLinearOp, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  rfl

private lemma detachmentLinearOp_zero_of_not_lt (α E Δ σ : ℝ) (K : ℕ) (x : Fin (K + 1) → ℝ)
    {k : Fin (K + 1)} (hk0 : (k : ℕ) = 0) (hkK : ¬ (k : ℕ) < K) :
    detachmentLinearOp α E Δ σ K x k = (Real.exp σ + α) * x k := by
  dsimp only [detachmentLinearOp, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  exact sub_zero _

private lemma detachmentLinearOp_pos_of_lt (α E Δ σ : ℝ) (K : ℕ) (x : Fin (K + 1) → ℝ)
    {k : Fin (K + 1)} (hk0 : (k : ℕ) ≠ 0) (hkK : (k : ℕ) < K) :
    detachmentLinearOp α E Δ σ K x k =
      (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * x k -
        α * Real.exp E * x ⟨(k : ℕ) + 1, by omega⟩ - α * x ⟨(k : ℕ) - 1, by omega⟩ := by
  dsimp only [detachmentLinearOp, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  · contradiction
  · rfl

private lemma detachmentLinearOp_pos_of_not_lt (α E Δ σ : ℝ) (K : ℕ) (x : Fin (K + 1) → ℝ)
    {k : Fin (K + 1)} (hk0 : (k : ℕ) ≠ 0) (hkK : ¬ (k : ℕ) < K) :
    detachmentLinearOp α E Δ σ K x k =
      (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * x k -
        α * x ⟨(k : ℕ) - 1, by omega⟩ := by
  dsimp only [detachmentLinearOp, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  · contradiction
  · rw [sub_zero]

private lemma detachmentLinearOp_dmp {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) (K : ℕ)
    {x : Fin (K + 1) → ℝ} (hx : ∀ k : Fin (K + 1), 0 ≤ detachmentLinearOp α E Δ σ K x k) :
    ∀ k : Fin (K + 1), 0 ≤ x k := by
  let y : Fin (K + 1) → ℝ := fun k ↦ Real.exp ((k : ℝ) * E) * x k
  by_contra! hneg
  obtain ⟨k₁, hk₁⟩ := hneg
  obtain ⟨m, _, hm_min⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
  have hyk₁ : y k₁ < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hk₁
  have hm_lt : y m < 0 := lt_of_le_of_lt (hm_min k₁ (Finset.mem_univ k₁)) hyk₁
  have hm_nonneg : 0 ≤ Real.exp ((m : ℝ) * E) * detachmentLinearOp α E Δ σ K x m :=
    mul_nonneg (Real.exp_pos _).le (hx m)
  have hαE : 0 < α * Real.exp E := mul_pos hα (Real.exp_pos E)
  have hnext_eq : ∀ hmK : (m : ℕ) < K,
      Real.exp ((m : ℝ) * E) * (α * Real.exp E * x ⟨(m : ℕ) + 1, by omega⟩) =
        α * y ⟨(m : ℕ) + 1, by omega⟩ := by
    intro hmK
    have hexp : Real.exp ((m : ℝ) * E) * Real.exp E =
        Real.exp ((((m : ℕ) + 1 : ℕ) : ℝ) * E) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    simp only [y]
    linear_combination α * x ⟨(m : ℕ) + 1, by omega⟩ * hexp
  by_cases hm0 : (m : ℕ) = 0
  · by_cases hmK : (m : ℕ) < K
    · have hle : y m ≤ y ⟨(m : ℕ) + 1, by omega⟩ :=
        hm_min ⟨(m : ℕ) + 1, by omega⟩ (Finset.mem_univ _)
      have hval : Real.exp ((m : ℝ) * E) * detachmentLinearOp α E Δ σ K x m =
          Real.exp σ * y m + α * (y m - y ⟨(m : ℕ) + 1, by omega⟩) := by
        rw [detachmentLinearOp_zero_of_lt α E Δ σ K x hm0 hmK, mul_sub, hnext_eq hmK]
        simp only [y]
        ring
      have h1 : Real.exp σ * y m < 0 := mul_neg_of_pos_of_neg (Real.exp_pos σ) hm_lt
      have h2 : α * (y m - y ⟨(m : ℕ) + 1, by omega⟩) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hα.le (sub_nonpos.mpr hle)
      linarith
    · have hval : Real.exp ((m : ℝ) * E) * detachmentLinearOp α E Δ σ K x m =
          (Real.exp σ + α) * y m := by
        rw [detachmentLinearOp_zero_of_not_lt α E Δ σ K x hm0 hmK]
        simp only [y]
        ring
      have hpos : 0 < Real.exp σ + α := by positivity
      linarith [mul_neg_of_pos_of_neg hpos hm_lt]
  · have hle_prev : y m ≤ y ⟨(m : ℕ) - 1, by omega⟩ :=
      hm_min ⟨(m : ℕ) - 1, by omega⟩ (Finset.mem_univ _)
    have hprev_eq : Real.exp ((m : ℝ) * E) * (α * x ⟨(m : ℕ) - 1, by omega⟩) =
        α * Real.exp E * y ⟨(m : ℕ) - 1, by omega⟩ := by
      have hexp : Real.exp ((m : ℝ) * E) =
          Real.exp E * Real.exp ((((m : ℕ) - 1 : ℕ) : ℝ) * E) := by
        rw [← Real.exp_add]
        congr 1
        rw [Nat.cast_pred (Nat.pos_of_ne_zero hm0)]
        ring
      simp only [y]
      linear_combination α * x ⟨(m : ℕ) - 1, by omega⟩ * hexp
    by_cases hmK : (m : ℕ) < K
    · have hle_next : y m ≤ y ⟨(m : ℕ) + 1, by omega⟩ :=
        hm_min ⟨(m : ℕ) + 1, by omega⟩ (Finset.mem_univ _)
      have hval : Real.exp ((m : ℝ) * E) * detachmentLinearOp α E Δ σ K x m =
          Real.exp (σ + (m : ℝ) * Δ) * y m +
            α * (y m - y ⟨(m : ℕ) + 1, by omega⟩) +
            α * Real.exp E * (y m - y ⟨(m : ℕ) - 1, by omega⟩) := by
        rw [detachmentLinearOp_pos_of_lt α E Δ σ K x hm0 hmK, mul_sub, mul_sub,
          hnext_eq hmK, hprev_eq]
        simp only [y]
        ring
      have h1 : Real.exp (σ + (m : ℝ) * Δ) * y m < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hm_lt
      have h2 : α * (y m - y ⟨(m : ℕ) + 1, by omega⟩) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hα.le (sub_nonpos.mpr hle_next)
      have h3 : α * Real.exp E * (y m - y ⟨(m : ℕ) - 1, by omega⟩) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hαE.le (sub_nonpos.mpr hle_prev)
      linarith
    · have hval : Real.exp ((m : ℝ) * E) * detachmentLinearOp α E Δ σ K x m =
          (Real.exp (σ + (m : ℝ) * Δ) + α) * y m +
            α * Real.exp E * (y m - y ⟨(m : ℕ) - 1, by omega⟩) := by
        rw [detachmentLinearOp_pos_of_not_lt α E Δ σ K x hm0 hmK, mul_sub, hprev_eq]
        simp only [y]
        ring
      have hpos : 0 < Real.exp (σ + (m : ℝ) * Δ) + α := by positivity
      have h1 : (Real.exp (σ + (m : ℝ) * Δ) + α) * y m < 0 :=
        mul_neg_of_pos_of_neg hpos hm_lt
      have h2 : α * Real.exp E * (y m - y ⟨(m : ℕ) - 1, by omega⟩) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hαE.le (sub_nonpos.mpr hle_prev)
      linarith

private lemma detachmentLinearOp_surjective {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) (K : ℕ) :
    Function.Surjective (detachmentLinearOp α E Δ σ K) := by
  rw [← LinearMap.injective_iff_surjective, injective_iff_map_eq_zero]
  intro x hx
  ext k
  have h1 : 0 ≤ x k := detachmentLinearOp_dmp hα E Δ σ K (fun j ↦ by simp [hx]) k
  have h2 : 0 ≤ (-x) k := detachmentLinearOp_dmp hα E Δ σ K (fun j ↦ by simp [hx]) k
  simp only [Pi.neg_apply, Left.nonneg_neg_iff] at h2
  exact le_antisymm h2 h1

/-- Finite-truncation solution on $\{0, \dots, K\}$ (extended by $0$ for $k > K$) to the
detachment-modified steady-state equations with source $n_S = 1$. -/
noncomputable def detachmentTruncSol (α E Δ σ : ℝ) (K : ℕ) (k : ℕ) : ℝ :=
  if hα : 0 < α then
    if hk : k < K + 1 then
      Classical.choose (detachmentLinearOp_surjective hα E Δ σ K
        (fun j ↦ Real.exp (-(j : ℝ) * E))) ⟨k, hk⟩
    else 0
  else 0

private lemma detachmentTruncSol_op {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) (K : ℕ)
    (j : Fin (K + 1)) :
    detachmentLinearOp α E Δ σ K (fun i : Fin (K + 1) ↦ detachmentTruncSol α E Δ σ K i) j =
      Real.exp (-(j : ℝ) * E) := by
  have hspec := Classical.choose_spec
    (detachmentLinearOp_surjective hα E Δ σ K (fun i : Fin (K + 1) ↦ Real.exp (-(i : ℝ) * E)))
  have hcongr : (fun i : Fin (K + 1) ↦ detachmentTruncSol α E Δ σ K i) =
      Classical.choose (detachmentLinearOp_surjective hα E Δ σ K
        (fun i : Fin (K + 1) ↦ Real.exp (-(i : ℝ) * E))) := by
    ext i
    simp [detachmentTruncSol, hα, i.isLt]
  rw [hcongr]
  exact congrFun hspec j

/-- Nonnegativity of the finite-truncation solutions `detachmentTruncSol`. -/
theorem detachmentTruncSol_nonneg {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) (K k : ℕ) :
    0 ≤ detachmentTruncSol α E Δ σ K k := by
  by_cases hk : k < K + 1
  · exact detachmentLinearOp_dmp hα E Δ σ K
      (fun j ↦ by rw [detachmentTruncSol_op hα]; positivity) ⟨k, hk⟩
  · simp [detachmentTruncSol, hα, hk]

/-- Monotonicity of `detachmentTruncSol` with respect to the truncation cutoff $K$. -/
theorem detachmentTruncSol_mono {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {K₁ K₂ : ℕ}
    (hK : K₁ ≤ K₂) (k : ℕ) :
    detachmentTruncSol α E Δ σ K₁ k ≤ detachmentTruncSol α E Δ σ K₂ k := by
  induction hK with
  | refl => exact le_rfl
  | @step K _ ih =>
    refine ih.trans ?_
    by_cases hk : k < K + 2
    · let diff : Fin (K + 2) → ℝ :=
        fun j ↦ detachmentTruncSol α E Δ σ (K + 1) j - detachmentTruncSol α E Δ σ K j
      have hdiff : ∀ j : Fin (K + 2), 0 ≤ detachmentLinearOp α E Δ σ (K + 1) diff j := by
        intro j
        have hsub : detachmentLinearOp α E Δ σ (K + 1) diff j =
            detachmentLinearOp α E Δ σ (K + 1)
              (fun i : Fin (K + 2) ↦ detachmentTruncSol α E Δ σ (K + 1) i) j -
            detachmentLinearOp α E Δ σ (K + 1)
              (fun i : Fin (K + 2) ↦ detachmentTruncSol α E Δ σ K i) j := by
          change detachmentLinearOp α E Δ σ (K + 1)
            ((fun i : Fin (K + 2) ↦ detachmentTruncSol α E Δ σ (K + 1) i) -
              (fun i : Fin (K + 2) ↦ detachmentTruncSol α E Δ σ K i)) j = _
          rw [map_sub, Pi.sub_apply]
        rw [hsub, detachmentTruncSol_op hα E Δ σ (K + 1) j]
        by_cases hjK : (j : ℕ) < K + 1
        · have hop := detachmentTruncSol_op hα E Δ σ K ⟨j, hjK⟩
          have heq : detachmentLinearOp α E Δ σ (K + 1)
              (fun i : Fin (K + 2) ↦ detachmentTruncSol α E Δ σ K i) j =
              detachmentLinearOp α E Δ σ K
              (fun i : Fin (K + 1) ↦ detachmentTruncSol α E Δ σ K i) ⟨j, hjK⟩ := by
            by_cases hj0 : (j : ℕ) = 0
            · by_cases hjK' : (j : ℕ) < K
              · rw [detachmentLinearOp_zero_of_lt α E Δ σ (K + 1) _ hj0 hjK,
                  detachmentLinearOp_zero_of_lt α E Δ σ K _ (k := ⟨j, hjK⟩) hj0 hjK']
              · have hnot : ¬ ((j : ℕ) + 1 < K + 1) := by omega
                rw [detachmentLinearOp_zero_of_lt α E Δ σ (K + 1) _ hj0 hjK,
                  detachmentLinearOp_zero_of_not_lt α E Δ σ K _ (k := ⟨j, hjK⟩) hj0 hjK']
                simp [detachmentTruncSol, hα, hnot]
            · by_cases hjK' : (j : ℕ) < K
              · rw [detachmentLinearOp_pos_of_lt α E Δ σ (K + 1) _ hj0 hjK,
                  detachmentLinearOp_pos_of_lt α E Δ σ K _ (k := ⟨j, hjK⟩) hj0 hjK']
              · have hnot : ¬ ((j : ℕ) + 1 < K + 1) := by omega
                rw [detachmentLinearOp_pos_of_lt α E Δ σ (K + 1) _ hj0 hjK,
                  detachmentLinearOp_pos_of_not_lt α E Δ σ K _ (k := ⟨j, hjK⟩) hj0 hjK']
                simp [detachmentTruncSol, hα, hnot]
          rw [heq, hop, sub_self]
        · have hj_eq : (j : ℕ) = K + 1 := by omega
          have hj0 : (j : ℕ) ≠ 0 := by omega
          have hop_val : detachmentLinearOp α E Δ σ (K + 1)
              (fun i : Fin (K + 2) ↦ detachmentTruncSol α E Δ σ K i) j =
              - α * detachmentTruncSol α E Δ σ K K := by
            rw [detachmentLinearOp_pos_of_not_lt α E Δ σ (K + 1) _ hj0 hjK]
            have hzero : detachmentTruncSol α E Δ σ K j = 0 := by
              simp [detachmentTruncSol, hα, hjK]
            rw [hzero]
            simp [hj_eq]
          rw [hop_val]
          have h1 : 0 < Real.exp (-(j : ℝ) * E) := Real.exp_pos _
          have h2 : 0 ≤ α * detachmentTruncSol α E Δ σ K K :=
            mul_nonneg hα.le (detachmentTruncSol_nonneg hα E Δ σ K K)
          linarith
      have hnonneg := detachmentLinearOp_dmp hα E Δ σ (K + 1) hdiff ⟨k, hk⟩
      exact sub_nonneg.mp hnonneg
    · have hk1 : ¬ (k < K + 1) := by omega
      simp [detachmentTruncSol, hα, hk, hk1]

/-- Uniform exponential upper bound $n_k^{(K)} \le e^{-\sigma - kE}$ when $\alpha > 0$ and
$\Delta \ge 0$. -/
theorem detachmentTruncSol_le_exp {α Δ : ℝ} (hα : 0 < α) (hΔ : 0 ≤ Δ) (E σ : ℝ) (K k : ℕ) :
    detachmentTruncSol α E Δ σ K k ≤ Real.exp (-σ - (k : ℝ) * E) := by
  by_cases hk : k < K + 1
  · let u : Fin (K + 1) → ℝ := fun j ↦ Real.exp (-σ - (j : ℝ) * E)
    let sol : Fin (K + 1) → ℝ := fun j ↦ detachmentTruncSol α E Δ σ K j
    have hdiff : ∀ j : Fin (K + 1), 0 ≤ detachmentLinearOp α E Δ σ K (u - sol) j := by
      intro j
      have hsub : detachmentLinearOp α E Δ σ K (u - sol) j =
          detachmentLinearOp α E Δ σ K u j - detachmentLinearOp α E Δ σ K sol j := by
        rw [map_sub, Pi.sub_apply]
      rw [hsub, detachmentTruncSol_op hα E Δ σ K j]
      by_cases hj0 : (j : ℕ) = 0
      · have h0 : u j = Real.exp (-σ) := by simp [u, hj0]
        have heq1 : Real.exp σ * Real.exp (-σ) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        by_cases hjK : (j : ℕ) < K
        · have h1 : Real.exp E * u ⟨(j : ℕ) + 1, by omega⟩ = Real.exp (-σ) := by
            simp only [u, hj0, zero_add, Nat.cast_one, ← Real.exp_add]
            congr 1
            ring
          have hval : detachmentLinearOp α E Δ σ K u j = 1 := by
            rw [detachmentLinearOp_zero_of_lt _ _ _ _ _ _ hj0 hjK, h0]
            linear_combination heq1 - α * h1
          rw [hval, hj0]
          simp only [CharP.cast_eq_zero, neg_zero, zero_mul, Real.exp_zero, sub_self, le_refl]
        · have hval : detachmentLinearOp α E Δ σ K u j = 1 + α * Real.exp (-σ) := by
            rw [detachmentLinearOp_zero_of_not_lt _ _ _ _ _ _ hj0 hjK, h0]
            linear_combination heq1
          rw [hval, hj0]
          simp only [CharP.cast_eq_zero, neg_zero, zero_mul, Real.exp_zero, add_sub_cancel_left]
          positivity
      · have hjpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
        have heq_prev : u ⟨(j : ℕ) - 1, by omega⟩ = Real.exp (-σ - (j : ℝ) * E) * Real.exp E := by
          simp only [u, ← Real.exp_add]
          congr 1
          rw [Nat.cast_pred hjpos]
          ring
        have heq_diag : Real.exp (σ + (j : ℝ) * Δ) * u j =
            Real.exp ((j : ℝ) * Δ) * Real.exp (-(j : ℝ) * E) := by
          simp only [u, ← Real.exp_add]
          congr 1
          ring
        have hjΔ : 1 ≤ Real.exp ((j : ℝ) * Δ) :=
          Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hΔ)
        by_cases hjK : (j : ℕ) < K
        · have heq_next : Real.exp E * u ⟨(j : ℕ) + 1, by omega⟩ =
              Real.exp (-σ - (j : ℝ) * E) := by
            simp only [u, ← Real.exp_add]
            congr 1
            push_cast
            ring
          have hval : detachmentLinearOp α E Δ σ K u j =
              Real.exp ((j : ℝ) * Δ) * Real.exp (-(j : ℝ) * E) := by
            rw [detachmentLinearOp_pos_of_lt _ _ _ _ _ _ hj0 hjK, heq_prev]
            have hmul : α * Real.exp E * u ⟨(j : ℕ) + 1, by omega⟩ =
                α * Real.exp (-σ - (j : ℝ) * E) := by
              rw [mul_assoc, heq_next]
            rw [hmul]
            have hdiag : (Real.exp (σ + (j : ℝ) * Δ) + α * Real.exp E + α) * u j =
                Real.exp (σ + (j : ℝ) * Δ) * u j + α * Real.exp E * u j + α * u j := by ring
            rw [hdiag, heq_diag]
            simp only [u]
            ring
          rw [hval]
          exact sub_nonneg.mpr (le_mul_of_one_le_left (Real.exp_pos _).le hjΔ)
        · have hval : detachmentLinearOp α E Δ σ K u j =
              Real.exp ((j : ℝ) * Δ) * Real.exp (-(j : ℝ) * E) +
                α * Real.exp (-σ - (j : ℝ) * E) := by
            rw [detachmentLinearOp_pos_of_not_lt _ _ _ _ _ _ hj0 hjK, heq_prev]
            have hdiag : (Real.exp (σ + (j : ℝ) * Δ) + α * Real.exp E + α) * u j =
                Real.exp (σ + (j : ℝ) * Δ) * u j + α * Real.exp E * u j + α * u j := by ring
            rw [hdiag, heq_diag]
            simp only [u]
            ring
          rw [hval]
          have h1 : Real.exp (-(j : ℝ) * E) ≤ Real.exp ((j : ℝ) * Δ) * Real.exp (-(j : ℝ) * E) :=
            le_mul_of_one_le_left (Real.exp_pos _).le hjΔ
          have h2 : 0 ≤ α * Real.exp (-σ - (j : ℝ) * E) := by positivity
          linarith
    have hnonneg := detachmentLinearOp_dmp hα E Δ σ K hdiff ⟨k, hk⟩
    exact sub_nonneg.mp hnonneg
  · have hzero : detachmentTruncSol α E Δ σ K k = 0 := by simp [detachmentTruncSol, hα, hk]
    rw [hzero]
    exact (Real.exp_pos _).le

/-- Monotone $K \to \infty$ limit of the unit-source finite-truncation solutions
`detachmentTruncSol`. -/
@[expose] noncomputable def detachmentUnitSeq (α E Δ σ : ℝ) (k : ℕ) : ℝ :=
  ⨆ K : ℕ, detachmentTruncSol α E Δ σ K k

private lemma detachmentUnitSeq_tendsto {α Δ : ℝ} (hα : 0 < α) (hΔ : 0 ≤ Δ) (E σ : ℝ) (k : ℕ) :
    Tendsto (fun K : ℕ ↦ detachmentTruncSol α E Δ σ K k) atTop
      (𝓝 (detachmentUnitSeq α E Δ σ k)) := by
  refine tendsto_atTop_ciSup (fun K₁ K₂ hK ↦ detachmentTruncSol_mono hα E Δ σ hK k) ?_
  exact ⟨Real.exp (-σ - (k : ℝ) * E), by
    rintro _ ⟨K, rfl⟩
    exact detachmentTruncSol_le_exp hα hΔ E σ K k⟩

/-- Constructive steady-state sequence $(\tilde{n}_k)_{k \in \mathbb{N}}$ for the
$\Delta$-dependent detachment network with source concentration $\tilde{n}_S \in \mathbb{R}$,
obtained as $\tilde{n}_S$ times `detachmentUnitSeq`. -/
@[expose] noncomputable def detachmentSteadySeq (α E Δ σ nS : ℝ) (k : ℕ) : ℝ :=
  nS * detachmentUnitSeq α E Δ σ k

theorem detachmentSteadySeq_def (α E Δ σ nS : ℝ) (k : ℕ) :
    detachmentSteadySeq α E Δ σ nS k = nS * ⨆ K : ℕ, detachmentTruncSol α E Δ σ K k := rfl

private lemma detachmentSteadySeq_eq_mul_unit (α E Δ σ nS : ℝ) (k : ℕ) :
    detachmentSteadySeq α E Δ σ nS k = nS * detachmentUnitSeq α E Δ σ k := rfl

private lemma detachmentUnitSeq_zero_eq {α Δ : ℝ} (hα : 0 < α) (hΔ : 0 ≤ Δ) (E σ : ℝ) :
    detachmentSteadyZero α E σ 1 (detachmentUnitSeq α E Δ σ) = 0 := by
  have hlim0 := detachmentUnitSeq_tendsto hα hΔ E σ 0
  have hlim1 := detachmentUnitSeq_tendsto hα hΔ E σ 1
  have hzero : ∀ K : ℕ, 1 ≤ K →
      1 - Real.exp σ * detachmentTruncSol α E Δ σ K 0 +
        α * Real.exp E * detachmentTruncSol α E Δ σ K 1 -
        α * detachmentTruncSol α E Δ σ K 0 = 0 := by
    intro K hK
    have hop := detachmentTruncSol_op hα E Δ σ K ⟨0, Nat.zero_lt_succ K⟩
    rw [detachmentLinearOp_zero_of_lt _ _ _ _ _ _ rfl (by exact hK)] at hop
    simp only [CharP.cast_eq_zero, neg_zero, zero_mul, Real.exp_zero, zero_add] at hop
    linarith
  have htend : Tendsto (fun K : ℕ ↦ 1 - Real.exp σ * detachmentTruncSol α E Δ σ K 0 +
      α * Real.exp E * detachmentTruncSol α E Δ σ K 1 -
      α * detachmentTruncSol α E Δ σ K 0) atTop
      (𝓝 (detachmentSteadyZero α E σ 1 (detachmentUnitSeq α E Δ σ))) := by
    rw [detachmentSteadyZero]
    exact (((tendsto_const_nhds.sub (hlim0.const_mul (Real.exp σ))).add
      (hlim1.const_mul (α * Real.exp E))).sub (hlim0.const_mul α))
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr'
    (by filter_upwards [eventually_ge_atTop 1] with K hK; exact (hzero K hK).symm))

private lemma detachmentUnitSeq_rec_eq {α Δ : ℝ} (hα : 0 < α) (hΔ : 0 ≤ Δ) (E σ : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    detachmentSteadyRec α E Δ σ 1 (detachmentUnitSeq α E Δ σ) k = 0 := by
  have hlimk := detachmentUnitSeq_tendsto hα hΔ E σ k
  have hlimp := detachmentUnitSeq_tendsto hα hΔ E σ (k + 1)
  have hlimm := detachmentUnitSeq_tendsto hα hΔ E σ (k - 1)
  have hrec : ∀ K : ℕ, k + 1 ≤ K →
      Real.exp (-(k : ℝ) * E) -
        (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * detachmentTruncSol α E Δ σ K k +
        α * Real.exp E * detachmentTruncSol α E Δ σ K (k + 1) +
        α * detachmentTruncSol α E Δ σ K (k - 1) = 0 := by
    intro K hK
    have hop := detachmentTruncSol_op hα E Δ σ K ⟨k, by omega⟩
    have hk0 : ((⟨k, by omega⟩ : Fin (K + 1)) : ℕ) ≠ 0 := by dsimp; omega
    have hkK : ((⟨k, by omega⟩ : Fin (K + 1)) : ℕ) < K := by dsimp; omega
    rw [detachmentLinearOp_pos_of_lt α E Δ σ K _ hk0 hkK] at hop
    linarith
  have htend : Tendsto (fun K : ℕ ↦ Real.exp (-(k : ℝ) * E) -
      (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * detachmentTruncSol α E Δ σ K k +
      α * Real.exp E * detachmentTruncSol α E Δ σ K (k + 1) +
      α * detachmentTruncSol α E Δ σ K (k - 1)) atTop
      (𝓝 (detachmentSteadyRec α E Δ σ 1 (detachmentUnitSeq α E Δ σ) k)) := by
    rw [detachmentSteadyRec, one_mul]
    exact (((tendsto_const_nhds.sub
      (hlimk.const_mul (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α))).add
      (hlimp.const_mul (α * Real.exp E))).add (hlimm.const_mul α))
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr'
    (by filter_upwards [eventually_ge_atTop (k + 1)] with K hK; exact (hrec K hK).symm))

/-- Exact steady-state boundary equation at $k = 0$ for `detachmentSteadySeq`. -/
theorem detachmentSteadySeq_zero {α Δ : ℝ} (hα : 0 < α) (hΔ : 0 ≤ Δ) (E σ nS : ℝ) :
    detachmentSteadyZero α E σ nS (detachmentSteadySeq α E Δ σ nS) = 0 := by
  have h0 := detachmentUnitSeq_zero_eq hα hΔ E σ
  rw [detachmentSteadyZero] at h0 ⊢
  simp only [detachmentSteadySeq_eq_mul_unit]
  linear_combination nS * h0

/-- Exact steady-state interior recurrence for all $k \ge 1$ for `detachmentSteadySeq`. -/
theorem detachmentSteadySeq_recurrence {α Δ : ℝ} (hα : 0 < α) (hΔ : 0 ≤ Δ) (E σ nS : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    detachmentSteadyRec α E Δ σ nS (detachmentSteadySeq α E Δ σ nS) k = 0 := by
  have hr := detachmentUnitSeq_rec_eq hα hΔ E σ hk
  rw [detachmentSteadyRec] at hr ⊢
  simp only [detachmentSteadySeq_eq_mul_unit]
  linear_combination nS * hr

/-- Strict positivity of `detachmentSteadySeq` for all $k \in \mathbb{N}$ when $n_S > 0$. -/
theorem detachmentSteadySeq_pos {α Δ : ℝ} (hα : 0 < α) (hΔ : 0 ≤ Δ) (E σ : ℝ)
    {nS : ℝ} (hnS : 0 < nS) (k : ℕ) :
    0 < detachmentSteadySeq α E Δ σ nS k := by
  rw [detachmentSteadySeq_eq_mul_unit]
  refine mul_pos hnS ?_
  have hnonneg : ∀ m : ℕ, 0 ≤ detachmentUnitSeq α E Δ σ m := fun m ↦
    ge_of_tendsto (detachmentUnitSeq_tendsto hα hΔ E σ m)
      (Eventually.of_forall fun K ↦ detachmentTruncSol_nonneg hα E Δ σ K m)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 := detachmentUnitSeq_zero_eq hα hΔ E σ
    rw [detachmentSteadyZero] at h0
    have hpos : 0 < Real.exp σ + α := by positivity
    have hmul : (Real.exp σ + α) * detachmentUnitSeq α E Δ σ 0 =
        1 + α * Real.exp E * detachmentUnitSeq α E Δ σ 1 := by linarith
    have hrhs : 0 < 1 + α * Real.exp E * detachmentUnitSeq α E Δ σ 1 := by
      have : 0 ≤ α * Real.exp E * detachmentUnitSeq α E Δ σ 1 :=
        mul_nonneg (mul_pos hα (Real.exp_pos E)).le (hnonneg 1)
      linarith
    exact pos_of_mul_pos_right (hmul ▸ hrhs) hpos.le
  · have hr := detachmentUnitSeq_rec_eq hα hΔ E σ hk
    rw [detachmentSteadyRec, one_mul] at hr
    have hpos : 0 < Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α := by positivity
    have hmul : (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) *
        detachmentUnitSeq α E Δ σ k =
        Real.exp (-(k : ℝ) * E) + α * Real.exp E * detachmentUnitSeq α E Δ σ (k + 1) +
        α * detachmentUnitSeq α E Δ σ (k - 1) := by linarith
    have hrhs : 0 < Real.exp (-(k : ℝ) * E) +
        α * Real.exp E * detachmentUnitSeq α E Δ σ (k + 1) +
        α * detachmentUnitSeq α E Δ σ (k - 1) := by
      have h1 : 0 ≤ α * Real.exp E * detachmentUnitSeq α E Δ σ (k + 1) :=
        mul_nonneg (mul_pos hα (Real.exp_pos E)).le (hnonneg (k + 1))
      have h2 : 0 ≤ α * detachmentUnitSeq α E Δ σ (k - 1) :=
        mul_nonneg hα.le (hnonneg (k - 1))
      linarith [Real.exp_pos (-(k : ℝ) * E)]
    exact pos_of_mul_pos_right (hmul ▸ hrhs) hpos.le

private lemma halfLine_dmp {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) (K₀ : ℕ) {z : ℕ → ℝ}
    (hz0 : 0 ≤ z K₀)
    (hz_op : ∀ k : ℕ, K₀ < k →
      0 ≤ (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * z k -
        α * Real.exp E * z (k + 1) - α * z (k - 1))
    (hz_lim : Tendsto z atTop (𝓝 0)) :
    ∀ k : ℕ, K₀ ≤ k → 0 ≤ z k := by
  by_contra! hneg
  obtain ⟨k₁, hk₁_ge, hk₁_lt⟩ := hneg
  have hk₁_gt : K₀ < k₁ := lt_of_le_of_ne hk₁_ge (fun h ↦ by subst h; linarith)
  have hball := Metric.tendsto_atTop.mp hz_lim (|z k₁| / 2) (half_pos (abs_pos.mpr hk₁_lt.ne))
  obtain ⟨N₀, hN₀⟩ := hball
  let M := max k₁ N₀
  have hne : (Finset.Icc K₀ M).Nonempty :=
    Finset.nonempty_Icc.mpr (hk₁_ge.trans (le_max_left _ _))
  obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image (Finset.Icc K₀ M) z hne
  rw [Finset.mem_Icc] at hm_mem
  have hm_le_k1 : z m ≤ z k₁ := hm_min k₁ (Finset.mem_Icc.mpr ⟨hk₁_ge, le_max_left _ _⟩)
  have hm_lt : z m < 0 := lt_of_le_of_lt hm_le_k1 hk₁_lt
  have hm_gt : K₀ < m := lt_of_le_of_ne hm_mem.1 (fun h ↦ by subst h; linarith)
  have hm_prev : z m ≤ z (m - 1) :=
    hm_min (m - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hm_next : z m ≤ z (m + 1) := by
    by_cases hmM : m + 1 ≤ M
    · exact hm_min (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hmM⟩)
    · have hge_N₀ : N₀ ≤ m + 1 := by omega
      have hdist := hN₀ (m + 1) hge_N₀
      rw [Real.dist_eq, sub_zero, abs_lt] at hdist
      have hk1_neg : |z k₁| = - z k₁ := abs_of_neg hk₁_lt
      linarith
  have hop := hz_op m hm_gt
  have h1 : Real.exp (σ + (m : ℝ) * Δ) * z m < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hm_lt
  have h2 : α * Real.exp E * (z m - z (m + 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos hα (Real.exp_pos E)).le (sub_nonpos.mpr hm_next)
  have h3 : α * (z m - z (m - 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hα.le (sub_nonpos.mpr hm_prev)
  linarith

private lemma detachmentUnitSeq_tendsto_zero {α E Δ : ℝ} (hα : 0 < α) (hE : 0 < E) (hΔ : 0 ≤ Δ)
    (σ : ℝ) :
    Tendsto (detachmentUnitSeq α E Δ σ) atTop (𝓝 0) := by
  have hnonneg : ∀ k : ℕ, 0 ≤ detachmentUnitSeq α E Δ σ k := fun k ↦
    ge_of_tendsto (detachmentUnitSeq_tendsto hα hΔ E σ k)
      (Eventually.of_forall fun K ↦ detachmentTruncSol_nonneg hα E Δ σ K k)
  have hle : ∀ k : ℕ, detachmentUnitSeq α E Δ σ k ≤ Real.exp (-σ - (k : ℝ) * E) := fun k ↦
    ciSup_le fun K ↦ detachmentTruncSol_le_exp hα hΔ E σ K k
  have hexp_lim : Tendsto (fun k : ℕ ↦ Real.exp (-σ - (k : ℝ) * E)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ -σ + (k : ℝ) * (-E)) atTop atBot :=
      tendsto_const_nhds.add_atBot
        (Tendsto.atTop_mul_const_of_neg (neg_neg_of_pos hE) tendsto_natCast_atTop_atTop)
    refine Real.tendsto_exp_atBot.comp (h1.congr fun k ↦ by ring)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_lim hnonneg hle

private lemma detachmentBase_op_eq (α E Δ σ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    let b : ℕ → ℝ := fun m ↦ Real.exp (-σ - (m : ℝ) * (E + Δ))
    let c₀ : ℝ := α * (Real.exp Δ - 1) * (Real.exp E - Real.exp (-Δ))
    (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * b k -
      α * Real.exp E * b (k + 1) - α * b (k - 1) =
      Real.exp (-(k : ℝ) * E) - c₀ * b k := by
  intro b c₀
  have hdiag : Real.exp (σ + (k : ℝ) * Δ) * b k = Real.exp (-(k : ℝ) * E) := by
    simp only [b, ← Real.exp_add]
    congr 1
    ring
  have hnext : Real.exp E * b (k + 1) = Real.exp (-Δ) * b k := by
    simp only [b, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hprev : b (k - 1) = Real.exp (E + Δ) * b k := by
    simp only [b, ← Real.exp_add]
    congr 1
    rw [Nat.cast_pred hk]
    ring
  have hEΔ : Real.exp (E + Δ) = Real.exp E * Real.exp Δ := Real.exp_add E Δ
  have hΔΔ : Real.exp (-Δ) * Real.exp Δ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * b k -
        α * Real.exp E * b (k + 1) - α * b (k - 1)
      = Real.exp (σ + (k : ℝ) * Δ) * b k +
          α * (Real.exp E * b k + b k - Real.exp E * b (k + 1) - b (k - 1)) := by ring
    _ = Real.exp (-(k : ℝ) * E) - c₀ * b k := by
        rw [hdiag, hnext, hprev, hEΔ]
        dsimp only [c₀]
        linear_combination -α * b k * hΔΔ

private lemma detachmentUnitSeq_upper_barrier {α E Δ σ δ₀ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : 0 < Δ) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 2) {K₀ : ℕ} (hK₀_ge : 1 ≤ K₀)
    (h1 : ∀ k : ℕ, K₀ ≤ k →
      α * (Real.exp Δ - 1) * (Real.exp E - Real.exp (-Δ)) * Real.exp (-σ - (k : ℝ) * Δ) ≤
        δ₀ / 2)
    (hη_op : ∀ k : ℕ, K₀ < k →
      0 ≤ (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) *
            (Real.exp (-(E + 2 * Δ)) ^ k) -
          α * Real.exp E * (Real.exp (-(E + 2 * Δ)) ^ (k + 1)) -
          α * (Real.exp (-(E + 2 * Δ)) ^ (k - 1))) :
    ∀ k : ℕ, K₀ ≤ k →
      detachmentUnitSeq α E Δ σ k ≤
        (1 + δ₀) * Real.exp (-σ - (k : ℝ) * (E + Δ)) +
          (Real.exp (-σ - (K₀ : ℝ) * E) * (Real.exp (-(E + 2 * Δ)))⁻¹ ^ K₀) *
            Real.exp (-(E + 2 * Δ)) ^ k := by
  let b : ℕ → ℝ := fun m ↦ Real.exp (-σ - (m : ℝ) * (E + Δ))
  let u := detachmentUnitSeq α E Δ σ
  let c₀ : ℝ := α * (Real.exp Δ - 1) * (Real.exp E - Real.exp (-Δ))
  let η : ℝ := Real.exp (-(E + 2 * Δ))
  let C₁ := Real.exp (-σ - (K₀ : ℝ) * E) * η⁻¹ ^ K₀
  let W : ℕ → ℝ := fun m ↦ (1 + δ₀) * b m + C₁ * η ^ m
  have hη_pos : 0 < η := Real.exp_pos _
  have hη_lt1 : η < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hη_lim : Tendsto (fun m : ℕ ↦ η ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hη_pos.le hη_lt1
  have hu_lim : Tendsto u atTop (𝓝 0) := detachmentUnitSeq_tendsto_zero hα hE hΔ.le σ
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    have harg : Tendsto (fun m : ℕ ↦ -σ + (m : ℝ) * (-(E + Δ))) atTop atBot :=
      tendsto_const_nhds.add_atBot
        (Tendsto.atTop_mul_const_of_neg (by linarith) tendsto_natCast_atTop_atTop)
    exact Real.tendsto_exp_atBot.comp (harg.congr fun m ↦ by ring)
  have hW0 : 0 ≤ (W - u) K₀ := by
    simp only [Pi.sub_apply, W]
    have hC₁ : C₁ * η ^ K₀ = Real.exp (-σ - (K₀ : ℝ) * E) := by
      simp only [C₁, mul_assoc, ← mul_pow, inv_mul_cancel₀ hη_pos.ne', one_pow, mul_one]
    have huK₀ : u K₀ ≤ Real.exp (-σ - (K₀ : ℝ) * E) :=
      ciSup_le fun K ↦ detachmentTruncSol_le_exp hα hΔ.le E σ K K₀
    have hbK₀ : 0 ≤ (1 + δ₀) * b K₀ := by positivity
    linarith
  have hW_op : ∀ k : ℕ, K₀ < k →
      0 ≤ (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * (W - u) k -
        α * Real.exp E * (W - u) (k + 1) - α * (W - u) (k - 1) := by
    intro k hk
    have hk1 : 1 ≤ k := by omega
    have hu_rec := detachmentUnitSeq_rec_eq hα hΔ.le E σ hk1
    rw [detachmentSteadyRec, one_mul] at hu_rec
    have hcb : c₀ * b k = (c₀ * Real.exp (-σ - (k : ℝ) * Δ)) * Real.exp (-(k : ℝ) * E) := by
      have hexp : b k = Real.exp (-σ - (k : ℝ) * Δ) * Real.exp (-(k : ℝ) * E) := by
        simp only [b, ← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    have hcb_le : c₀ * b k ≤ (δ₀ / 2) * Real.exp (-(k : ℝ) * E) := by
      rw [hcb]
      exact mul_le_mul_of_nonneg_right (h1 k (by omega)) (Real.exp_pos _).le
    have hWb : (1 + δ₀) * (Real.exp (-(k : ℝ) * E) - c₀ * b k) - Real.exp (-(k : ℝ) * E) ≥
        ((1 + δ₀) * (1 - δ₀ / 2) - 1) * Real.exp (-(k : ℝ) * E) := by
      nlinarith
    have hpoly : 0 ≤ (1 + δ₀) * (1 - δ₀ / 2) - 1 := by
      have : (1 + δ₀) * (1 - δ₀ / 2) - 1 = δ₀ * (1 - δ₀) / 2 := by ring
      rw [this]
      have : 0 ≤ 1 - δ₀ := by linarith
      positivity
    have hW_b_nonneg : 0 ≤ (1 + δ₀) * (Real.exp (-(k : ℝ) * E) - c₀ * b k) -
        Real.exp (-(k : ℝ) * E) :=
      le_trans (mul_nonneg hpoly (Real.exp_pos _).le) hWb
    have hηk := mul_nonneg (by positivity : 0 ≤ C₁) (hη_op k hk)
    have hsplit : (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * (W - u) k -
        α * Real.exp E * (W - u) (k + 1) - α * (W - u) (k - 1) =
        (1 + δ₀) * ((Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * b k -
          α * Real.exp E * b (k + 1) - α * b (k - 1)) +
        C₁ * ((Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * (η ^ k) -
          α * Real.exp E * (η ^ (k + 1)) - α * (η ^ (k - 1))) -
        ((Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * u k -
          α * Real.exp E * u (k + 1) - α * u (k - 1)) := by
      simp only [Pi.sub_apply, W]
      ring
    have hu_eq : (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * u k -
        α * Real.exp E * u (k + 1) - α * u (k - 1) = Real.exp (-(k : ℝ) * E) := by
      linarith
    rw [hsplit, detachmentBase_op_eq α E Δ σ hk1, hu_eq]
    linarith
  have hW_lim : Tendsto (W - u) atTop (𝓝 0) := by
    have : (W - u) = fun m ↦ (1 + δ₀) * b m + C₁ * η ^ m - u m := rfl
    rw [this]
    simpa using (((hb_lim.const_mul (1 + δ₀)).add (hη_lim.const_mul C₁)).sub hu_lim)
  intro k hk
  exact sub_nonneg.mp (halfLine_dmp hα E Δ σ K₀ hW0 hW_op hW_lim k hk)

private lemma detachmentUnitSeq_lower_barrier {α E Δ σ δ₀ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : 0 < Δ) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 2) {K₀ : ℕ} (hK₀_ge : 1 ≤ K₀)
    (hη_op : ∀ k : ℕ, K₀ < k →
      0 ≤ (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) *
            (Real.exp (-(E + 2 * Δ)) ^ k) -
          α * Real.exp E * (Real.exp (-(E + 2 * Δ)) ^ (k + 1)) -
          α * (Real.exp (-(E + 2 * Δ)) ^ (k - 1))) :
    ∀ k : ℕ, K₀ ≤ k →
      (1 - δ₀) * Real.exp (-σ - (k : ℝ) * (E + Δ)) -
          ((1 - δ₀) * Real.exp (-σ - (K₀ : ℝ) * (E + Δ)) *
            (Real.exp (-(E + 2 * Δ)))⁻¹ ^ K₀) * Real.exp (-(E + 2 * Δ)) ^ k ≤
        detachmentUnitSeq α E Δ σ k := by
  let b : ℕ → ℝ := fun m ↦ Real.exp (-σ - (m : ℝ) * (E + Δ))
  let u := detachmentUnitSeq α E Δ σ
  let c₀ : ℝ := α * (Real.exp Δ - 1) * (Real.exp E - Real.exp (-Δ))
  let η : ℝ := Real.exp (-(E + 2 * Δ))
  let C₂ := (1 - δ₀) * b K₀ * η⁻¹ ^ K₀
  let V : ℕ → ℝ := fun m ↦ (1 - δ₀) * b m - C₂ * η ^ m
  have hc₀_pos : 0 < c₀ := by
    have h1 : 0 < Real.exp Δ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hΔ)
    have h2 : 0 < Real.exp E - Real.exp (-Δ) := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    exact mul_pos (mul_pos hα h1) h2
  have hη_pos : 0 < η := Real.exp_pos _
  have hη_lt1 : η < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hη_lim : Tendsto (fun m : ℕ ↦ η ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hη_pos.le hη_lt1
  have hu_lim : Tendsto u atTop (𝓝 0) := detachmentUnitSeq_tendsto_zero hα hE hΔ.le σ
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    have harg : Tendsto (fun m : ℕ ↦ -σ + (m : ℝ) * (-(E + Δ))) atTop atBot :=
      tendsto_const_nhds.add_atBot
        (Tendsto.atTop_mul_const_of_neg (by linarith) tendsto_natCast_atTop_atTop)
    exact Real.tendsto_exp_atBot.comp (harg.congr fun m ↦ by ring)
  have hV0 : 0 ≤ (u - V) K₀ := by
    simp only [Pi.sub_apply, V]
    have hC₂ : C₂ * η ^ K₀ = (1 - δ₀) * b K₀ := by
      simp only [C₂, mul_assoc, ← mul_pow, inv_mul_cancel₀ hη_pos.ne', one_pow, mul_one]
    have huK₀ : 0 ≤ u K₀ :=
      ge_of_tendsto (detachmentUnitSeq_tendsto hα hΔ.le E σ K₀)
        (Eventually.of_forall fun K ↦ detachmentTruncSol_nonneg hα E Δ σ K K₀)
    linarith
  have hV_op : ∀ k : ℕ, K₀ < k →
      0 ≤ (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * (u - V) k -
        α * Real.exp E * (u - V) (k + 1) - α * (u - V) (k - 1) := by
    intro k hk
    have hk1 : 1 ≤ k := by omega
    have hu_rec := detachmentUnitSeq_rec_eq hα hΔ.le E σ hk1
    rw [detachmentSteadyRec, one_mul] at hu_rec
    have hu_eq : (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * u k -
        α * Real.exp E * u (k + 1) - α * u (k - 1) = Real.exp (-(k : ℝ) * E) := by
      linarith
    have hsplit : (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * (u - V) k -
        α * Real.exp E * (u - V) (k + 1) - α * (u - V) (k - 1) =
        ((Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * u k -
          α * Real.exp E * u (k + 1) - α * u (k - 1)) -
        (1 - δ₀) * ((Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * b k -
          α * Real.exp E * b (k + 1) - α * b (k - 1)) +
        C₂ * ((Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * (η ^ k) -
          α * Real.exp E * (η ^ (k + 1)) - α * (η ^ (k - 1))) := by
      simp only [Pi.sub_apply, V]
      ring
    rw [hsplit, hu_eq, detachmentBase_op_eq α E Δ σ hk1]
    have h1mδ : 0 ≤ 1 - δ₀ := by linarith
    have hcb_nonneg : 0 ≤ c₀ * b k := mul_nonneg hc₀_pos.le (Real.exp_pos _).le
    have hterm1 : 0 ≤ Real.exp (-(k : ℝ) * E) -
        (1 - δ₀) * (Real.exp (-(k : ℝ) * E) - c₀ * b k) := by
      have : Real.exp (-(k : ℝ) * E) - (1 - δ₀) * (Real.exp (-(k : ℝ) * E) - c₀ * b k) =
          δ₀ * Real.exp (-(k : ℝ) * E) + (1 - δ₀) * (c₀ * b k) := by ring
      rw [this]
      positivity
    have hC₂_nonneg : 0 ≤ C₂ := by positivity
    exact add_nonneg hterm1 (mul_nonneg hC₂_nonneg (hη_op k hk))
  have hV_lim : Tendsto (u - V) atTop (𝓝 0) := by
    have : (u - V) = fun m ↦ u m - ((1 - δ₀) * b m - C₂ * η ^ m) := rfl
    rw [this]
    simpa using (hu_lim.sub ((hb_lim.const_mul (1 - δ₀)).sub (hη_lim.const_mul C₂)))
  intro k hk
  exact sub_nonneg.mp (halfLine_dmp hα E Δ σ K₀ hV0 hV_op hV_lim k hk)

/-- Exact exponential decay asymptotic for `detachmentSteadySeq`: when $\alpha, E, \Delta > 0$,
$\lim_{k \to \infty} \frac{\tilde{n}_k}{e^{-\sigma - k(E + \Delta)}} = \tilde{n}_S$,
so the spatial decay exponent $E + \Delta$ is independent of $\sigma$. -/
theorem tendsto_detachmentSteadySeq_div_exp {α E Δ : ℝ} (hα : 0 < α) (hE : 0 < E) (hΔ : 0 < Δ)
    (σ nS : ℝ) :
    Tendsto (fun k : ℕ ↦ detachmentSteadySeq α E Δ σ nS k /
        Real.exp (-σ - (k : ℝ) * (E + Δ)))
      atTop (𝓝 nS) := by
  let b : ℕ → ℝ := fun k ↦ Real.exp (-σ - (k : ℝ) * (E + Δ))
  let u := detachmentUnitSeq α E Δ σ
  let c₀ : ℝ := α * (Real.exp Δ - 1) * (Real.exp E - Real.exp (-Δ))
  have hc₀_pos : 0 < c₀ := by
    have h1 : 0 < Real.exp Δ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hΔ)
    have h2 : 0 < Real.exp E - Real.exp (-Δ) := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    exact mul_pos (mul_pos hα h1) h2
  let η : ℝ := Real.exp (-(E + 2 * Δ))
  have hη_pos : 0 < η := Real.exp_pos _
  have hunit_lim : Tendsto (fun k : ℕ ↦ u k / b k) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set δ₀ := min (ε / 2) (1 / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hε) (by norm_num)
    have hδ₀_le : δ₀ ≤ 1 / 2 := min_le_right _ _
    have hδ₀_eps : δ₀ ≤ ε / 2 := min_le_left _ _
    have h1 : ∀ᶠ k : ℕ in atTop, c₀ * Real.exp (-σ - (k : ℝ) * Δ) ≤ δ₀ / 2 := by
      have hlim : Tendsto (fun k : ℕ ↦ c₀ * Real.exp (-σ - (k : ℝ) * Δ)) atTop (𝓝 0) := by
        have harg : Tendsto (fun k : ℕ ↦ -σ + (k : ℝ) * (-Δ)) atTop atBot :=
          tendsto_const_nhds.add_atBot
            (Tendsto.atTop_mul_const_of_neg (neg_neg_of_pos hΔ) tendsto_natCast_atTop_atTop)
        simpa using (Real.tendsto_exp_atBot.comp (harg.congr fun k ↦ by ring)).const_mul c₀
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (δ₀ / 2) (by positivity)
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      have hhk := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hhk
      exact hhk.le
    have h2 : ∀ᶠ k : ℕ in atTop,
        0 ≤ Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α -
          α * Real.exp E * η - α * η⁻¹ := by
      have hlim : Tendsto (fun k : ℕ ↦ Real.exp (σ + (k : ℝ) * Δ)) atTop atTop := by
        have harg : Tendsto (fun k : ℕ ↦ σ + (k : ℝ) * Δ) atTop atTop :=
          tendsto_const_nhds.add_atTop
            (Tendsto.atTop_mul_const hΔ tendsto_natCast_atTop_atTop)
        exact Real.tendsto_exp_atTop.comp harg
      exact (hlim.eventually_ge_atTop (α * Real.exp E * η + α * η⁻¹)).mono fun k hk ↦ by
        have : 0 < α * Real.exp E + α := by positivity
        linarith
    obtain ⟨K₀, hK₀⟩ := (eventually_ge_atTop 1 |>.and (h1.and h2)).exists_forall_of_atTop
    have hK₀_ge : 1 ≤ K₀ := (hK₀ K₀ le_rfl).1
    have hη_op : ∀ k : ℕ, K₀ < k →
        0 ≤ (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * (η ^ k) -
          α * Real.exp E * (η ^ (k + 1)) - α * (η ^ (k - 1)) := by
      intro k hk
      have h2k := (hK₀ k (by omega)).2.2
      have hk1 : η ^ (k + 1) = η * η ^ k := pow_succ' η k
      have hkm1 : η ^ (k - 1) = η⁻¹ * η ^ k := by
        have hsub : η ^ (k - 1) * η = η ^ k := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [← hsub]
        field_simp [hη_pos.ne']
      rw [hk1, hkm1]
      have hfac : (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α) * η ^ k -
          α * Real.exp E * (η * η ^ k) - α * (η⁻¹ * η ^ k) =
          (Real.exp (σ + (k : ℝ) * Δ) + α * Real.exp E + α -
            α * Real.exp E * η - α * η⁻¹) * η ^ k := by ring
      rw [hfac]
      exact mul_nonneg h2k (pow_nonneg hη_pos.le k)
    let C₁ := Real.exp (-σ - (K₀ : ℝ) * E) * η⁻¹ ^ K₀
    let C₂ := (1 - δ₀) * b K₀ * η⁻¹ ^ K₀
    have hu_le_W := detachmentUnitSeq_upper_barrier hα hE hΔ hδ₀_pos hδ₀_le hK₀_ge
      (fun k hk ↦ (hK₀ k hk).2.1) hη_op
    have hV_le_u := detachmentUnitSeq_lower_barrier hα hE hΔ hδ₀_pos hδ₀_le hK₀_ge hη_op
    have hratio_lim : Tendsto (fun k : ℕ ↦ η ^ k / b k) atTop (𝓝 0) := by
      have hcongr : (fun k : ℕ ↦ η ^ k / b k) =
          fun k : ℕ ↦ Real.exp σ * Real.exp (-Δ) ^ k := by
        ext k
        simp only [η, b, ← Real.exp_nat_mul, ← Real.exp_add]
        rw [div_eq_iff (Real.exp_pos _).ne', ← Real.exp_add]
        congr 1
        ring
      rw [hcongr]
      have hlt : Real.exp (-Δ) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hΔ)
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt).const_mul
        (Real.exp σ)
    have hrem : ∀ᶠ k : ℕ in atTop,
        max (|C₁|) (|C₂|) * (η ^ k / b k) < ε - δ₀ := by
      have hpos_eps : 0 < ε - δ₀ := by linarith
      have hlim_rem : Tendsto (fun k : ℕ ↦ max (|C₁|) (|C₂|) * (η ^ k / b k)) atTop (𝓝 0) := by
        simpa using hratio_lim.const_mul (max (|C₁|) (|C₂|))
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_rem (ε - δ₀) hpos_eps
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      have hhk := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg (le_max_of_le_left (abs_nonneg _))
          (div_nonneg (pow_nonneg hη_pos.le _) (Real.exp_pos _).le))] at hhk
      exact hhk
    obtain ⟨K₁, hK₁⟩ := (eventually_ge_atTop K₀ |>.and hrem).exists_forall_of_atTop
    refine ⟨K₁, fun k hk ↦ ?_⟩
    have hkK₀ : K₀ ≤ k := (hK₁ k hk).1
    have hremk : max (|C₁|) (|C₂|) * (η ^ k / b k) < ε - δ₀ := (hK₁ k hk).2
    have hb_pos : 0 < b k := Real.exp_pos _
    have hup : u k / b k ≤ (1 + δ₀) + C₁ * (η ^ k / b k) := by
      rw [div_le_iff₀ hb_pos]
      have h1 := hu_le_W k hkK₀
      have h2 : ((1 + δ₀) + C₁ * (η ^ k / b k)) * b k = (1 + δ₀) * b k + C₁ * η ^ k := by
        field_simp [hb_pos.ne']
      linarith
    have hlo : (1 - δ₀) - C₂ * (η ^ k / b k) ≤ u k / b k := by
      rw [le_div_iff₀ hb_pos]
      have h1 := hV_le_u k hkK₀
      have h2 : ((1 - δ₀) - C₂ * (η ^ k / b k)) * b k = (1 - δ₀) * b k - C₂ * η ^ k := by
        field_simp [hb_pos.ne']
      linarith
    have hC₁_bound : C₁ * (η ^ k / b k) ≤ max (|C₁|) (|C₂|) * (η ^ k / b k) :=
      mul_le_mul_of_nonneg_right ((le_abs_self C₁).trans (le_max_left _ _))
        (div_nonneg (pow_nonneg hη_pos.le _) hb_pos.le)
    have hC₂_bound : C₂ * (η ^ k / b k) ≤ max (|C₁|) (|C₂|) * (η ^ k / b k) :=
      mul_le_mul_of_nonneg_right ((le_abs_self C₂).trans (le_max_right _ _))
        (div_nonneg (pow_nonneg hη_pos.le _) hb_pos.le)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hcongr : (fun k : ℕ ↦ detachmentSteadySeq α E Δ σ nS k / b k) =
      fun k : ℕ ↦ nS * (u k / b k) := by
    ext k
    simp [detachmentSteadySeq_eq_mul_unit, u, mul_div_assoc]
  rw [hcongr]
  simpa using hunit_lim.const_mul nS

/-- Summability of $e^{k\Delta} \tilde{n}_k$ for `detachmentSteadySeq` when
$\alpha, E, \Delta > 0$. -/
theorem detachmentSteadySeq_weighted_summable {α E Δ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : 0 < Δ) (σ nS : ℝ) :
    Summable (fun k : ℕ ↦ detachmentSteadySeq α E Δ σ nS k * Real.exp ((k : ℝ) * Δ)) := by
  have hlim := tendsto_detachmentSteadySeq_div_exp hα hE hΔ σ 1
  have hbound : ∀ᶠ k : ℕ in atTop,
      ‖detachmentSteadySeq α E Δ σ nS k * Real.exp ((k : ℝ) * Δ)‖ ≤
        (2 * |nS| * Real.exp (-σ)) * (Real.exp (-E)) ^ k := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hhk := hN k hk
    rw [Real.dist_eq, abs_lt] at hhk
    have hb_pos : 0 < Real.exp (-σ - (k : ℝ) * (E + Δ)) := Real.exp_pos _
    have hu_le : detachmentUnitSeq α E Δ σ k ≤ 2 * Real.exp (-σ - (k : ℝ) * (E + Δ)) := by
      have h1 : detachmentSteadySeq α E Δ σ 1 k / Real.exp (-σ - (k : ℝ) * (E + Δ)) ≤ 2 := by
        linarith
      rw [detachmentSteadySeq_eq_mul_unit, one_mul, div_le_iff₀ hb_pos] at h1
      exact h1
    have hu_nonneg : 0 ≤ detachmentUnitSeq α E Δ σ k := by
      have hpos := detachmentSteadySeq_pos hα hΔ.le E σ zero_lt_one k
      rw [detachmentSteadySeq_eq_mul_unit, one_mul] at hpos
      exact hpos.le
    rw [detachmentSteadySeq_eq_mul_unit, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hu_nonneg, abs_of_pos (Real.exp_pos _)]
    have hexp_eq : Real.exp (-σ - (k : ℝ) * (E + Δ)) * Real.exp ((k : ℝ) * Δ) =
        Real.exp (-σ) * (Real.exp (-E)) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc
      |nS| * detachmentUnitSeq α E Δ σ k * Real.exp ((k : ℝ) * Δ)
        ≤ |nS| * (2 * Real.exp (-σ - (k : ℝ) * (E + Δ))) * Real.exp ((k : ℝ) * Δ) := by
          gcongr
      _ = (2 * |nS| * Real.exp (-σ)) * (Real.exp (-E)) ^ k := by
          linear_combination 2 * |nS| * hexp_eq
  refine Summable.of_norm_bounded_eventually_nat ?_ hbound
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hE))).mul_left _

/-- Summability of $(\tilde{n}_k)_{k \in \mathbb{N}}$ for `detachmentSteadySeq`. -/
theorem detachmentSteadySeq_summable {α E Δ : ℝ} (hα : 0 < α) (hE : 0 < E) (hΔ : 0 < Δ)
    (σ nS : ℝ) :
    Summable (detachmentSteadySeq α E Δ σ nS) := by
  have hw : Summable (fun k : ℕ ↦ detachmentUnitSeq α E Δ σ k * Real.exp ((k : ℝ) * Δ)) := by
    simpa [detachmentSteadySeq_eq_mul_unit] using
      detachmentSteadySeq_weighted_summable hα hE hΔ σ 1
  have hu_nonneg : ∀ k : ℕ, 0 ≤ detachmentUnitSeq α E Δ σ k := fun k ↦ by
    have hpos := detachmentSteadySeq_pos hα hΔ.le E σ zero_lt_one k
    rw [detachmentSteadySeq_eq_mul_unit, one_mul] at hpos
    exact hpos.le
  have hu_sum : Summable (detachmentUnitSeq α E Δ σ) :=
    Summable.of_nonneg_of_le hu_nonneg (fun k ↦ by
      have h1 : 1 ≤ Real.exp ((k : ℝ) * Δ) :=
        Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hΔ.le)
      exact le_mul_of_one_le_right (hu_nonneg k) h1) hw
  have hcongr : detachmentSteadySeq α E Δ σ nS = fun k ↦ nS * detachmentUnitSeq α E Δ σ k := rfl
  rw [hcongr]
  exact hu_sum.mul_left nS

/-- Exact free-ligand steady-state equation
`detachmentSteadyS E Δ σ nS (detachmentSteadySeq ...) = 0`. -/
theorem detachmentSteadySeq_steadyS {α E Δ : ℝ} (hα : 0 < α) (hE : 0 < E) (hΔ : 0 < Δ)
    (σ nS : ℝ) :
    detachmentSteadyS E Δ σ nS (detachmentSteadySeq α E Δ σ nS) = 0 := by
  let n := detachmentSteadySeq α E Δ σ nS
  let F : ℕ → ℝ := fun k ↦ α * (Real.exp E * n (k + 1) - n k)
  have h0 : Real.exp σ * (n 0 * Real.exp ((0 : ℕ) * Δ)) - nS * Real.exp (-(0 : ℕ) * E) = F 0 := by
    have hz := detachmentSteadySeq_zero hα hΔ.le E σ nS
    rw [detachmentSteadyZero] at hz
    simp only [F, CharP.cast_eq_zero, zero_mul, Real.exp_zero, mul_one, neg_zero, zero_add]
    linarith
  have hk : ∀ k : ℕ, 1 ≤ k →
      Real.exp σ * (n k * Real.exp ((k : ℝ) * Δ)) - nS * Real.exp (-(k : ℝ) * E) =
        F k - F (k - 1) := by
    intro k hk1
    have hr := detachmentSteadySeq_recurrence hα hΔ.le E σ nS hk1
    rw [detachmentSteadyRec] at hr
    have hsplit : Real.exp (σ + (k : ℝ) * Δ) * n k =
        Real.exp σ * (n k * Real.exp ((k : ℝ) * Δ)) := by
      rw [Real.exp_add]
      ring
    simp only [F, Nat.sub_add_cancel hk1]
    linarith
  have hsum_K : ∀ K : ℕ,
      ∑ k ∈ Finset.range (K + 1),
        (Real.exp σ * (n k * Real.exp ((k : ℝ) * Δ)) - nS * Real.exp (-(k : ℝ) * E)) = F K := by
    intro K
    induction K with
    | zero => simpa using h0
    | @succ K ih =>
      rw [Finset.sum_range_succ, ih, hk (K + 1) (by omega), Nat.add_sub_cancel]
      ring
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have hn_lim : Tendsto n atTop (𝓝 0) :=
      (detachmentSteadySeq_summable hα hE hΔ σ nS).tendsto_atTop_zero
    have hn1_lim : Tendsto (fun k : ℕ ↦ n (k + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr hn_lim
    have hF_eq : F = fun k : ℕ ↦ α * (Real.exp E * n (k + 1) - n k) := rfl
    rw [hF_eq]
    simpa using ((hn1_lim.const_mul (Real.exp E)).sub hn_lim).const_mul α
  have hsum1 : Summable (fun k : ℕ ↦ Real.exp σ * (n k * Real.exp ((k : ℝ) * Δ))) :=
    (detachmentSteadySeq_weighted_summable hα hE hΔ σ nS).mul_left _
  have hsum2 : Summable (fun k : ℕ ↦ nS * Real.exp (-(k : ℝ) * E)) := by
    have hcongr : (fun k : ℕ ↦ nS * Real.exp (-(k : ℝ) * E)) =
        fun k : ℕ ↦ nS * (Real.exp (-E)) ^ k := by
      ext k
      rw [← Real.exp_nat_mul]
      congr 2
      ring
    rw [hcongr]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hE))).mul_left _
  have htsum_zero :
      (∑' k : ℕ, (Real.exp σ * (n k * Real.exp ((k : ℝ) * Δ)) - nS * Real.exp (-(k : ℝ) * E))) =
        0 := by
    have htend_tsum := (hsum1.sub hsum2).hasSum.tendsto_sum_nat
    have htend_shift : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range (K + 1),
        (Real.exp σ * (n k * Real.exp ((k : ℝ) * Δ)) - nS * Real.exp (-(k : ℝ) * E)))
        atTop (𝓝 (∑' k : ℕ,
          (Real.exp σ * (n k * Real.exp ((k : ℝ) * Δ)) - nS * Real.exp (-(k : ℝ) * E)))) :=
      (tendsto_add_atTop_iff_nat 1).mpr htend_tsum
    have htend_F : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range (K + 1),
        (Real.exp σ * (n k * Real.exp ((k : ℝ) * Δ)) - nS * Real.exp (-(k : ℝ) * E)))
        atTop (𝓝 0) :=
      hF_lim.congr fun K ↦ (hsum_K K).symm
    exact tendsto_nhds_unique htend_shift htend_F
  rw [hsum1.tsum_sub hsum2, tsum_mul_left, tsum_mul_left] at htsum_zero
  have hgeom : (∑' k : ℕ, Real.exp (-(k : ℝ) * E)) = (1 - Real.exp (-E))⁻¹ := by
    have hcongr : (fun k : ℕ ↦ Real.exp (-(k : ℝ) * E)) = fun k : ℕ ↦ (Real.exp (-E)) ^ k := by
      ext k
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hcongr, tsum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hE))]
  rw [hgeom] at htsum_zero
  rw [detachmentSteadyS, div_eq_mul_inv]
  linarith

/-- Verbatim confirmation of `\eqref{behaviour nk alt1}` (`main.tex:2042-2045`): for every
$\alpha, E, \Delta > 0$ and $\sigma, \tilde{n}_S \in \mathbb{R}$, there exists a constant
$C > 0$ (specifically $C = e^{-2\sigma}$) such that
$\tilde{n}_k / e^{\sigma - k(E + \Delta)} \to C \tilde{n}_S$ as $k \to \infty$. -/
theorem exists_detachmentSteadySeq_asymptotic_constant {α E Δ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : 0 < Δ) (σ nS : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun k : ℕ ↦ detachmentSteadySeq α E Δ σ nS k /
          Real.exp (σ - (k : ℝ) * (E + Δ)))
        atTop (𝓝 (C * nS)) := by
  refine ⟨Real.exp (-2 * σ), Real.exp_pos _, ?_⟩
  have hlim := tendsto_detachmentSteadySeq_div_exp hα hE hΔ σ nS
  have hcongr : (fun k : ℕ ↦ detachmentSteadySeq α E Δ σ nS k /
      Real.exp (σ - (k : ℝ) * (E + Δ))) =
      fun k : ℕ ↦ Real.exp (-2 * σ) *
        (detachmentSteadySeq α E Δ σ nS k / Real.exp (-σ - (k : ℝ) * (E + Δ))) := by
    ext k
    have hexp : Real.exp (-σ - (k : ℝ) * (E + Δ)) =
        Real.exp (-2 * σ) * Real.exp (σ - (k : ℝ) * (E + Δ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    field_simp [(Real.exp_pos _).ne']
  rw [hcongr]
  simpa using hlim.const_mul (Real.exp (-2 * σ))

/-- Discrepancy at `main.tex:2077`: the intermediate asymptotic display writes
$n_k^{(p)} \tilde{n}_S + a \psi_k^+ \sim e^{-\sigma - k(\Delta + E)}$, omitting the factor
$\tilde{n}_S$; since $\tilde{n}_k / e^{-\sigma - k(E + \Delta)} \to \tilde{n}_S$ (and
$\psi_k^- \sim e^{-k^2\Delta/2}$ is subleading), the ratio fails to converge to $1$ whenever
$\tilde{n}_S \ne 1$. -/
theorem detachmentWrittenLine2077_erratum {α E Δ : ℝ} (hα : 0 < α) (hE : 0 < E) (hΔ : 0 < Δ)
    (σ : ℝ) {nS : ℝ} (hnS : nS ≠ 1) :
    Tendsto (fun k : ℕ ↦ detachmentSteadySeq α E Δ σ nS k /
        Real.exp (-σ - (k : ℝ) * (E + Δ)))
      atTop (𝓝 nS) ∧
    ¬ Tendsto (fun k : ℕ ↦ detachmentSteadySeq α E Δ σ nS k /
        Real.exp (-σ - (k : ℝ) * (E + Δ)))
      atTop (𝓝 1) := by
  have hlim := tendsto_detachmentSteadySeq_div_exp hα hE hΔ σ nS
  refine ⟨hlim, fun h1 ↦ hnS (tendsto_nhds_unique hlim h1)⟩

end DetachmentModel

end Papers.arxiv_2508_19983
