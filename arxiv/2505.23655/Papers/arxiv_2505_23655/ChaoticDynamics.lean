module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter David Fagan, "Keyed Chaotic Dynamics
   for Privacy-Preserving Neural Inference", arXiv:2505.23655, https://arxiv.org/abs/2505.23655.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23655.Defs
public import TauCeti.Dynamics.CatMap

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chaotic Graph Dynamical Systems and Diagnostics (`arXiv:2505.23655`, Section 3.2)

Mathematical properties of the graph coupling construction (Section 3.2.1, Eq. (2)),
diffusively coupled node dynamics (Section 3.2.2, Eqs. (3)–(4)), candidate chaotic maps
(Table 1), and the two-trajectory Lyapunov exponent estimator (Section 3.2.3) from
Peter David Fagan, *Keyed Chaotic Dynamics for Privacy-Preserving Neural Inference*
(`arXiv:2505.23655`).

## Main results

- `coupledWeightMatrix_diag`, `coupledWeightMatrix_bot`, `coupledWeightMatrix_isSymm`,
  `coupledWeightMatrix_nonneg`: structural properties of Hadamard weight masking (Eq. (2)).
- `diffusiveUpdate_eq_local_add_coupling`, `diffusiveUpdate_eq_one_sub_laplacian_mulVec`,
  `diffusiveUpdate_const`, `diffusiveUpdate_iterate_const`, `sum_diffusiveUpdate_eq_of_isSymm`,
  `diffusiveUpdate_mem_Icc`, `diffusiveUpdate_iterate_mem_Icc`: Laplacian representation,
  synchronization manifold invariance, symmetric sum conservation, and convex boundedness
  preservation for diffusive coupling (Eqs. (3)–(4)).
- `logisticMap_mem_Icc`, `logisticMap_mem_Ioo`, `tentMap_mem_Icc`,
  `tentMap_half_dist_eq_two_mul`, `logisticMap_four_semiconj_tentMap_half`: invariance,
  uniform expansion, and topological semi-conjugacy of the logistic and tent maps (Table 1).
- `tableBakerMap_iterate_left`, `tableBakerMap_iterate_right`, `tableBakerMap_left_contraction`:
  contractive dynamics of the literal Table 1 Baker's map formula (`## Formalization Notes`).
- `standardMap_eq_modTwoPi_lift`, `standardMapLift_bijective`: modular reduction and
  invertibility of Chirikov's standard map (Table 1).
- `swap_mul_arnoldCatMatrix_mul_swap`, `det_arnoldCatMatrix`, `arnoldCatMap_leftInvOn`,
  `arnoldCatMap_rightInvOn`, `arnoldCatMatrix_unstable_eigenvector`: conjugacy to
  `TauCeti.catMap`, unit determinant, toral bijectivity, and positive Lyapunov exponent of
  Arnold's cat map (Table 1).
- `norm_renormalizePerturbed_sub_lt`, `norm_renormalizePerturbed_sub_eq`,
  `lyapunovEstimate_smul_eq_log`, `lyapunovEstimate_smul_pos_iff`: renormalization bounds and
  exact log-expansion recovery for the two-trajectory Lyapunov estimator (Section 3.2.3).
-/

public section

namespace Papers.arxiv_2505_23655

/-! ### Section 3.2.1: Graph Coupling Matrix Properties (Eq. (2)) -/

/-- A simple graph has no self-loops, so the diagonal of `coupledWeightMatrix` vanishes. -/
@[simp] theorem coupledWeightMatrix_diag {d : ℕ} (G : SimpleGraph (Fin d))
    (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    coupledWeightMatrix G W i i = 0 :=
  coupledWeightMatrix_apply_of_not_adj G W (G.loopless.irrefl i)

/-- Masking against the empty graph `⊥` produces the zero coupling matrix. -/
@[simp] theorem coupledWeightMatrix_bot {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) :
    coupledWeightMatrix (⊥ : SimpleGraph (Fin d)) W = 0 := by
  ext i j
  exact coupledWeightMatrix_apply_of_not_adj ⊥ W (by simp)

/-- Symmetric base weights remain symmetric after Hadamard masking with an undirected graph. -/
theorem coupledWeightMatrix_isSymm {d : ℕ} (G : SimpleGraph (Fin d))
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsSymm) :
    (coupledWeightMatrix G W).IsSymm := by
  classical
  ext i j
  simp only [Matrix.transpose_apply, coupledWeightMatrix_apply]
  by_cases hij : G.Adj i j
  · have hji : G.Adj j i := G.symm.symm _ _ hij
    simp [hij, hji, Matrix.IsSymm.apply hW j i]
  · have hji : ¬G.Adj j i := fun h ↦ hij (G.symm.symm _ _ h)
    simp [hij, hji]

/-- Nonnegative base weights remain nonnegative after Hadamard masking. -/
theorem coupledWeightMatrix_nonneg {d : ℕ} (G : SimpleGraph (Fin d))
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : ∀ i j, 0 ≤ W i j) (i j : Fin d) :
    0 ≤ coupledWeightMatrix G W i j := by
  classical
  rw [coupledWeightMatrix_apply]
  split_ifs
  · exact hW i j
  · exact le_rfl

/-! ### Section 3.2.2: Diffusive Coupling Properties (Eqs. (3)–(4)) -/

/-- Eq. (3) decomposition: `diffusiveUpdate` is the sum of local and coupling updates. -/
theorem diffusiveUpdate_eq_local_add_coupling {d : ℕ} (fLocal : ℝ → ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    diffusiveUpdate fLocal W x = localUpdate fLocal x + diffusiveCouplingTerm fLocal W x := by
  ext i
  rw [Pi.add_apply, diffusiveUpdate_apply, localUpdate_apply, diffusiveCouplingTerm_apply]

/-- Graph-Laplacian form of Eq. (4):
`diffusiveUpdate fLocal W x = (1 - L(W)) *ᵥ localUpdate fLocal x`. -/
theorem diffusiveUpdate_eq_one_sub_laplacian_mulVec {d : ℕ} (fLocal : ℝ → ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    diffusiveUpdate fLocal W x =
      (1 - weightedLaplacian W).mulVec (localUpdate fLocal x) := by
  rw [weightedLaplacian_eq_diagonal_sub, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec]
  ext i
  simp only [Pi.sub_apply]
  rw [Matrix.mulVec_diagonal, diffusiveUpdate_apply, localUpdate_apply]
  simp only [Matrix.mulVec, dotProduct, localUpdate_apply]
  have hsplit :
      ∑ j : Fin d, W i j * (fLocal (x j) - fLocal (x i)) =
        (∑ j : Fin d, W i j * fLocal (x j)) - (∑ j : Fin d, W i j) * fLocal (x i) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsplit]
  ring

/-- When `W = 0`, diffusive coupling vanishes and nodes evolve independently. -/
@[simp] theorem diffusiveUpdate_zero {d : ℕ} (fLocal : ℝ → ℝ) (x : Fin d → ℝ) :
    diffusiveUpdate fLocal 0 x = localUpdate fLocal x := by
  ext i
  rw [diffusiveUpdate_apply, localUpdate_apply]
  simp

/-- Synchronization manifold invariance: on a spatially uniform state, coupling vanishes. -/
theorem diffusiveUpdate_const {d : ℕ} (fLocal : ℝ → ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    diffusiveUpdate fLocal W (fun _ ↦ c) = fun _ ↦ fLocal c := by
  ext i
  rw [diffusiveUpdate_apply]
  simp

/-- Iterating diffusively coupled dynamics from a synchronized state matches iterating `fLocal`. -/
theorem diffusiveUpdate_iterate_const {d : ℕ} (fLocal : ℝ → ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (t : ℕ) :
    (diffusiveUpdate fLocal W)^[t] (fun _ ↦ c) = fun _ ↦ fLocal^[t] c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, diffusiveUpdate_const, ih]

/-- For symmetric coupling weights `Wᵀ = W`, the total diffusive coupling flux sums to zero. -/
theorem sum_diffusiveCouplingTerm_eq_zero_of_isSymm {d : ℕ} (fLocal : ℝ → ℝ)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsSymm) (x : Fin d → ℝ) :
    ∑ i : Fin d, diffusiveCouplingTerm fLocal W x i = 0 := by
  have h1 :
      ∑ i : Fin d, ∑ j : Fin d, W i j * (fLocal (x j) - fLocal (x i)) =
        (∑ i : Fin d, ∑ j : Fin d, W i j * fLocal (x j)) -
          ∑ i : Fin d, ∑ j : Fin d, W i j * fLocal (x i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h2 :
      ∑ i : Fin d, ∑ j : Fin d, W i j * fLocal (x j) =
        ∑ i : Fin d, ∑ j : Fin d, W i j * fLocal (x i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.IsSymm.apply hW j i]
  simp_rw [diffusiveCouplingTerm_apply]
  rw [h1, h2, sub_self]

/-- For symmetric coupling weights, diffusive coupling conserves the sum of local node outputs. -/
theorem sum_diffusiveUpdate_eq_of_isSymm {d : ℕ} (fLocal : ℝ → ℝ)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsSymm) (x : Fin d → ℝ) :
    ∑ i : Fin d, diffusiveUpdate fLocal W x i = ∑ i : Fin d, fLocal (x i) := by
  have hsum :
      ∑ i : Fin d, diffusiveUpdate fLocal W x i =
        (∑ i : Fin d, fLocal (x i)) + ∑ i : Fin d, diffusiveCouplingTerm fLocal W x i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diffusiveUpdate_apply, diffusiveCouplingTerm_apply]
  rw [hsum, sum_diffusiveCouplingTerm_eq_zero_of_isSymm fLocal hW x, add_zero]

/-- Convex-combination identity for `diffusiveUpdate`: each updated coordinate is a linear
combination of `fLocal (x j)` with weights `(1 - ∑_j W_{ij})` on `i` and `W_{ij}` on `j`. -/
theorem diffusiveUpdate_eq_convex_comb {d : ℕ} (fLocal : ℝ → ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (i : Fin d) :
    diffusiveUpdate fLocal W x i =
      (1 - ∑ j : Fin d, W i j) * fLocal (x i) + ∑ j : Fin d, W i j * fLocal (x j) := by
  rw [diffusiveUpdate_apply]
  have hsplit :
      ∑ j : Fin d, W i j * (fLocal (x j) - fLocal (x i)) =
        (∑ j : Fin d, W i j * fLocal (x j)) - (∑ j : Fin d, W i j) * fLocal (x i) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsplit]
  ring

/-- Nonnegative sub-stochastic diffusive coupling preserves any closed interval `[a, b]`. -/
theorem diffusiveUpdate_mem_Icc {d : ℕ} {fLocal : ℝ → ℝ} {W : Matrix (Fin d) (Fin d) ℝ}
    {x : Fin d → ℝ} {a b : ℝ}
    (hW0 : ∀ i j, 0 ≤ W i j) (hW1 : ∀ i, ∑ j : Fin d, W i j ≤ 1)
    (hf : ∀ i, fLocal (x i) ∈ Set.Icc a b) (i : Fin d) :
    diffusiveUpdate fLocal W x i ∈ Set.Icc a b := by
  rw [diffusiveUpdate_eq_convex_comb]
  have hrem : 0 ≤ 1 - ∑ j : Fin d, W i j := sub_nonneg.mpr (hW1 i)
  constructor
  · have hsum : (∑ j : Fin d, W i j) * a ≤ ∑ j : Fin d, W i j * fLocal (x j) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hf j).1 (hW0 i j)
    have hself : (1 - ∑ j : Fin d, W i j) * a ≤ (1 - ∑ j : Fin d, W i j) * fLocal (x i) :=
      mul_le_mul_of_nonneg_left (hf i).1 hrem
    linarith
  · have hsum : ∑ j : Fin d, W i j * fLocal (x j) ≤ (∑ j : Fin d, W i j) * b := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hf j).2 (hW0 i j)
    have hself : (1 - ∑ j : Fin d, W i j) * fLocal (x i) ≤ (1 - ∑ j : Fin d, W i j) * b :=
      mul_le_mul_of_nonneg_left (hf i).2 hrem
    linarith

/-- Nonnegative sub-stochastic diffusive coupling preserves any open interval `(a, b)`. -/
theorem diffusiveUpdate_mem_Ioo {d : ℕ} {fLocal : ℝ → ℝ} {W : Matrix (Fin d) (Fin d) ℝ}
    {x : Fin d → ℝ} {a b : ℝ}
    (hW0 : ∀ i j, 0 ≤ W i j) (hW1 : ∀ i, ∑ j : Fin d, W i j ≤ 1)
    (hf : ∀ i, fLocal (x i) ∈ Set.Ioo a b) (i : Fin d) :
    diffusiveUpdate fLocal W x i ∈ Set.Ioo a b := by
  rw [diffusiveUpdate_eq_convex_comb]
  have hrem : 0 ≤ 1 - ∑ j : Fin d, W i j := sub_nonneg.mpr (hW1 i)
  constructor
  · by_cases hsum0 : ∑ j : Fin d, W i j = 1
    · have hlt : ∃ j : Fin d, 0 < W i j := by
        by_contra hall
        push Not at hall
        have hzero : ∑ j : Fin d, W i j = 0 :=
          Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (hW0 i j)
        linarith
      rcases hlt with ⟨j₀, hj₀⟩
      have hstrict : (∑ j : Fin d, W i j) * a < ∑ j : Fin d, W i j * fLocal (x j) := by
        rw [Finset.sum_mul]
        exact Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (le_of_lt (hf j).1) (hW0 i j))
          ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left (hf j₀).1 hj₀⟩
      have hself : (1 - ∑ j : Fin d, W i j) * a = (1 - ∑ j : Fin d, W i j) * fLocal (x i) := by
        simp [hsum0]
      linarith
    · have hrem_pos : 0 < 1 - ∑ j : Fin d, W i j := lt_of_le_of_ne hrem (by
        intro heq; exact hsum0 (by linarith))
      have hsum : (∑ j : Fin d, W i j) * a ≤ ∑ j : Fin d, W i j * fLocal (x j) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_of_lt (hf j).1) (hW0 i j)
      have hself : (1 - ∑ j : Fin d, W i j) * a < (1 - ∑ j : Fin d, W i j) * fLocal (x i) :=
        mul_lt_mul_of_pos_left (hf i).1 hrem_pos
      linarith
  · by_cases hsum0 : ∑ j : Fin d, W i j = 1
    · have hlt : ∃ j : Fin d, 0 < W i j := by
        by_contra hall
        push Not at hall
        have hzero : ∑ j : Fin d, W i j = 0 :=
          Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (hW0 i j)
        linarith
      rcases hlt with ⟨j₀, hj₀⟩
      have hstrict : ∑ j : Fin d, W i j * fLocal (x j) < (∑ j : Fin d, W i j) * b := by
        rw [Finset.sum_mul]
        exact Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (le_of_lt (hf j).2) (hW0 i j))
          ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left (hf j₀).2 hj₀⟩
      have hself : (1 - ∑ j : Fin d, W i j) * fLocal (x i) = (1 - ∑ j : Fin d, W i j) * b := by
        simp [hsum0]
      linarith
    · have hrem_pos : 0 < 1 - ∑ j : Fin d, W i j := lt_of_le_of_ne hrem (by
        intro heq; exact hsum0 (by linarith))
      have hsum : ∑ j : Fin d, W i j * fLocal (x j) ≤ (∑ j : Fin d, W i j) * b := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_of_lt (hf j).2) (hW0 i j)
      have hself : (1 - ∑ j : Fin d, W i j) * fLocal (x i) < (1 - ∑ j : Fin d, W i j) * b :=
        mul_lt_mul_of_pos_left (hf i).2 hrem_pos
      linarith

/-- Iterated boundedness preservation (`main.tex:231`): if `fLocal` maps `[a, b]` into `[a, b]`
and `W` is nonnegative sub-stochastic, then all iterates of `diffusiveUpdate fLocal W`
remain in `[a, b]^d`. -/
theorem diffusiveUpdate_iterate_mem_Icc {d : ℕ} {fLocal : ℝ → ℝ}
    {W : Matrix (Fin d) (Fin d) ℝ} {a b : ℝ}
    (hW0 : ∀ i j, 0 ≤ W i j) (hW1 : ∀ i, ∑ j : Fin d, W i j ≤ 1)
    (hf : ∀ u ∈ Set.Icc a b, fLocal u ∈ Set.Icc a b)
    {x : Fin d → ℝ} (hx : ∀ i, x i ∈ Set.Icc a b) (t : ℕ) (i : Fin d) :
    ((diffusiveUpdate fLocal W)^[t] x) i ∈ Set.Icc a b := by
  induction t generalizing i with
  | zero => exact hx i
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact diffusiveUpdate_mem_Icc hW0 hW1 (fun j ↦ hf _ (ih j)) i

/-! ### Section 3.2.2: Candidate Node-Level Chaotic Maps (Table 1) -/

/-- The logistic map `x ↦ r x (1 - x)` preserves `[0, 1]` for `0 ≤ r ≤ 4`. -/
theorem logisticMap_mem_Icc {r x : ℝ} (hr0 : 0 ≤ r) (hr4 : r ≤ 4) (hx : x ∈ Set.Icc 0 1) :
    logisticMap r x ∈ Set.Icc 0 1 := by
  rw [logisticMap_apply]
  simp only [Set.mem_Icc] at hx ⊢
  constructor
  · exact mul_nonneg (mul_nonneg hr0 hx.1) (sub_nonneg.mpr hx.2)
  · have hsq : 0 ≤ (2 * x - 1) ^ 2 := sq_nonneg _
    have hprod : x * (1 - x) ≤ 1 / 4 := by nlinarith
    have hprod0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    nlinarith

/-- The logistic map preserves the open interval `(0, 1)` for `0 < r < 4`. -/
theorem logisticMap_mem_Ioo {r x : ℝ} (hr0 : 0 < r) (hr4 : r < 4) (hx : x ∈ Set.Ioo 0 1) :
    logisticMap r x ∈ Set.Ioo 0 1 := by
  rw [logisticMap_apply]
  simp only [Set.mem_Ioo] at hx ⊢
  constructor
  · exact mul_pos (mul_pos hr0 hx.1) (sub_pos.mpr hx.2)
  · have hsq : 0 ≤ (2 * x - 1) ^ 2 := sq_nonneg _
    have hprod : x * (1 - x) ≤ 1 / 4 := by nlinarith
    have hprod0 : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
    nlinarith

/-- At the critical parameter `r = 4`, the logistic map hits `1 ∉ (0, 1)` at `x = 1/2`. -/
theorem logisticMap_four_half : logisticMap 4 (1 / 2) = 1 := by
  rw [logisticMap_apply]
  norm_num

/-- The tent map preserves `[0, 1]` for `0 < μ < 1`. -/
theorem tentMap_mem_Icc {μ x : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hx : x ∈ Set.Icc 0 1) :
    tentMap μ x ∈ Set.Icc 0 1 := by
  simp only [Set.mem_Icc] at hx ⊢
  by_cases h : x < μ
  · rw [tentMap_of_lt h]
    constructor
    · exact div_nonneg hx.1 (le_of_lt hμ0)
    · exact (div_le_one hμ0).mpr (le_of_lt h)
  · rw [tentMap_of_le (not_lt.mp h)]
    have hden : 0 < 1 - μ := sub_pos.mpr hμ1
    constructor
    · exact div_nonneg (sub_nonneg.mpr hx.2) (le_of_lt hden)
    · exact (div_le_one hden).mpr (by linarith [not_lt.mp h])

/-- At `x = μ`, the tent map hits `1 ∉ (0, 1)` (`## Formalization Notes` on Table 1 range). -/
theorem tentMap_at_peak {μ : ℝ} (hμ1 : μ ≠ 1) : tentMap μ μ = 1 := by
  rw [tentMap_of_le le_rfl]
  exact div_self (sub_ne_zero.mpr (Ne.symm hμ1))

/-- Uniform expansion by factor `2` on each linear branch of the symmetric tent map (`μ = 1/2`),
corresponding to local Lyapunov exponent `log 2 > 0`. -/
theorem tentMap_half_dist_eq_two_mul {x y : ℝ}
    (hbranch : (x < 1 / 2 ∧ y < 1 / 2) ∨ (1 / 2 ≤ x ∧ 1 / 2 ≤ y)) :
    |tentMap (1 / 2) x - tentMap (1 / 2) y| = 2 * |x - y| := by
  rcases hbranch with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have htx : tentMap (1 / 2) x = 2 * x := by
      rw [tentMap_of_lt hx]; ring
    have hty : tentMap (1 / 2) y = 2 * y := by
      rw [tentMap_of_lt hy]; ring
    rw [htx, hty, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  · have htx : tentMap (1 / 2) x = 2 * (1 - x) := by
      rw [tentMap_of_le hx]; ring
    have hty : tentMap (1 / 2) y = 2 * (1 - y) := by
      rw [tentMap_of_le hy]; ring
    rw [htx, hty]
    have heq : 2 * (1 - x) - 2 * (1 - y) = -(2 * (x - y)) := by ring
    rw [heq, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- Topological semi-conjugacy between the chaotic logistic map `r = 4` and the symmetric
tent map `μ = 1/2` via `θ ↦ sin²(π θ / 2)`. -/
theorem logisticMap_four_semiconj_tentMap_half (θ : ℝ) :
    logisticMap 4 ((Real.sin (Real.pi * θ / 2)) ^ 2) =
      (Real.sin (Real.pi * tentMap (1 / 2) θ / 2)) ^ 2 := by
  have hlhs :
      logisticMap 4 ((Real.sin (Real.pi * θ / 2)) ^ 2) = (Real.sin (Real.pi * θ)) ^ 2 := by
    rw [logisticMap_apply]
    have hcos : 1 - (Real.sin (Real.pi * θ / 2)) ^ 2 = (Real.cos (Real.pi * θ / 2)) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (Real.pi * θ / 2)
      linarith
    rw [hcos]
    have hdbl : Real.sin (Real.pi * θ) =
        2 * Real.sin (Real.pi * θ / 2) * Real.cos (Real.pi * θ / 2) := by
      calc
        Real.sin (Real.pi * θ) = Real.sin (2 * (Real.pi * θ / 2)) := by ring_nf
        _ = 2 * Real.sin (Real.pi * θ / 2) * Real.cos (Real.pi * θ / 2) := Real.sin_two_mul _
    rw [hdbl]
    ring
  rw [hlhs]
  by_cases h : θ < 1 / 2
  · rw [tentMap_of_lt h]
    have harg : Real.pi * (θ / (1 / 2)) / 2 = Real.pi * θ := by ring
    rw [harg]
  · rw [tentMap_of_le (not_lt.mp h)]
    have harg : Real.pi * ((1 - θ) / (1 - 1 / 2)) / 2 = Real.pi - Real.pi * θ := by ring
    rw [harg, Real.sin_pi_sub]

/-- Iterated semi-conjugacy of `logisticMap 4` and `tentMap (1/2)`. -/
theorem logisticMap_four_iterate_semiconj_tentMap_half (θ : ℝ) (t : ℕ) :
    (logisticMap 4)^[t] ((Real.sin (Real.pi * θ / 2)) ^ 2) =
      (Real.sin (Real.pi * ((tentMap (1 / 2))^[t] θ) / 2)) ^ 2 := by
  induction t generalizing θ with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      logisticMap_four_semiconj_tentMap_half, ih]

/-- Closed-form iterates of the literal Table 1 Baker's map formula (`main.tex:185-193`) on the
left branch `0 ≤ x < s` for `s ∈ (0, 1)`. -/
theorem tableBakerMap_iterate_left {s x y : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hx0 : 0 ≤ x) (hxs : x < s) (t : ℕ) :
    (tableBakerMap s)^[t] (x, y) = (s ^ t * x, y) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    have hpow_le : s ^ t ≤ 1 := pow_le_one₀ (le_of_lt hs0) (le_of_lt hs1)
    have hlt : (s ^ t * x, y).1 < s := by
      have h1 : s ^ t * x ≤ 1 * x := mul_le_mul_of_nonneg_right hpow_le hx0
      linarith
    rw [tableBakerMap_of_lt hlt]
    ext
    · simp only [pow_succ']
      ring
    · rfl

/-- Closed-form iterates of the literal Table 1 Baker's map formula (`main.tex:185-193`) on the
right branch `s ≤ x ≤ 1` for `s ∈ (0, 1)`. -/
theorem tableBakerMap_iterate_right {s x y : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hxs : s ≤ x) (hx1 : x ≤ 1) (t : ℕ) :
    (tableBakerMap s)^[t] (x, y) =
      (1 - (1 - s) ^ t * (1 - x), 1 - (1 - s) ^ t * (1 - y)) := by
  induction t with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, sub_sub_cancel]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    have h1ms0 : 0 ≤ 1 - s := sub_nonneg.mpr (le_of_lt hs1)
    have h1ms1 : 1 - s ≤ 1 := by linarith
    have hpow_le : (1 - s) ^ t ≤ 1 := pow_le_one₀ h1ms0 h1ms1
    have hge : s ≤ (1 - (1 - s) ^ t * (1 - x), 1 - (1 - s) ^ t * (1 - y)).1 := by
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
      have hmul : (1 - s) ^ t * (1 - x) ≤ 1 * (1 - x) :=
        mul_le_mul_of_nonneg_right hpow_le h1x
      linarith
    rw [tableBakerMap_of_le hge]
    ext
    · simp only [pow_succ']
      ring
    · simp only [pow_succ']
      ring

/-- Contraction property of the literal Table 1 Baker's map formula on `[0, s)`:
trajectories shrink exponentially at rate `s ^ t` rather than expanding
(`## Formalization Notes`, `main.tex:185-193`). -/
theorem tableBakerMap_left_contraction {s x₁ x₂ y : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hx₁0 : 0 ≤ x₁) (hx₁s : x₁ < s) (hx₂0 : 0 ≤ x₂) (hx₂s : x₂ < s) (t : ℕ) :
    |((tableBakerMap s)^[t] (x₁, y)).1 - ((tableBakerMap s)^[t] (x₂, y)).1| =
      s ^ t * |x₁ - x₂| := by
  rw [tableBakerMap_iterate_left hs0 hs1 hx₁0 hx₁s t,
    tableBakerMap_iterate_left hs0 hs1 hx₂0 hx₂s t]
  simp only [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hs0) t)]

/-- `modTwoPi` lands in `[0, 2π)`. -/
theorem modTwoPi_mem_Ico (x : ℝ) : modTwoPi x ∈ Set.Ico 0 (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  rw [modTwoPi_eq_mul_fract]
  simp only [Set.mem_Ico]
  constructor
  · exact mul_nonneg (le_of_lt h2pi) (Int.fract_nonneg _)
  · calc
      2 * Real.pi * Int.fract (x / (2 * Real.pi)) < 2 * Real.pi * 1 :=
        mul_lt_mul_of_pos_left (Int.fract_lt_one _) h2pi
      _ = 2 * Real.pi := mul_one _

/-- Periodicity of `modTwoPi` under integer multiples of `2π`. -/
theorem modTwoPi_add_int_mul (x : ℝ) (k : ℤ) :
    modTwoPi (x + k * (2 * Real.pi)) = modTwoPi x := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
  rw [modTwoPi_eq_mul_fract, modTwoPi_eq_mul_fract]
  congr 1
  have hdiv : (x + k * (2 * Real.pi)) / (2 * Real.pi) = x / (2 * Real.pi) + k := by
    field_simp [h2pi]
  rw [hdiv, Int.fract_add_intCast]

/-- Table 1's standard map agrees with reducing the unreduced Chirikov lift `standardMapLift`
coordinatewise modulo `2π`. -/
theorem standardMap_eq_modTwoPi_lift (K : ℝ) (p : ℝ × ℝ) :
    standardMap K p =
      (modTwoPi (standardMapLift K p).1, modTwoPi (standardMapLift K p).2) := by
  ext
  · rw [standardMap_fst, standardMapLift_fst]
  · rw [standardMap_snd, standardMapLift_snd]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
    set p' := p.1 + K * Real.sin p.2
    have hdiff :
        p.2 + p' = (p.2 + modTwoPi p') + (⌊p' / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
      rw [modTwoPi_eq_mul_fract]
      simp only [Int.fract]
      field_simp [h2pi]
      ring
    rw [hdiff, modTwoPi_add_int_mul]

/-- The unreduced Chirikov standard map lift is a bijection on `ℝ × ℝ`. -/
theorem standardMapLift_bijective (K : ℝ) : Function.Bijective (standardMapLift K) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun q ↦ (q.1 - K * Real.sin (q.2 - q.1), q.2 - q.1), ?_, ?_⟩
  · intro ⟨p, θ⟩
    ext
    · simp only [standardMapLift_fst, standardMapLift_snd, add_sub_cancel_right]
    · simp only [standardMapLift_fst, standardMapLift_snd, add_sub_cancel_right]
  · intro ⟨p, θ⟩
    ext
    · simp only [standardMapLift_fst, sub_add_cancel]
    · simp only [standardMapLift_snd, sub_add_cancel]

/-- Coordinate-swap involution `[[0, 1], [1, 0]]` conjugating Table 1's `arnoldCatMatrix`
to `TauCeti.catMap`. -/
def arnoldSwapMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Entrywise evaluation of `arnoldSwapMatrix`. -/
theorem arnoldSwapMatrix_apply (i j : Fin 2) :
    arnoldSwapMatrix i j = if i = j then 0 else 1 := by
  unfold arnoldSwapMatrix
  rfl

/-- Table 1's Arnold cat map matrix `[[1, 1], [1, 2]]` is conjugate via coordinate swap to
upstream `TauCeti.catMap` (`[[2, 1], [1, 1]]`). -/
theorem swap_mul_arnoldCatMatrix_mul_swap :
    arnoldSwapMatrix * arnoldCatMatrix * arnoldSwapMatrix = TauCeti.catMap := by
  rw [TauCeti.catMap_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [arnoldSwapMatrix_apply, arnoldCatMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Arnold's cat map matrix is unimodular (`det = 1`), derived directly from
`TauCeti.det_catMap`. -/
theorem det_arnoldCatMatrix : arnoldCatMatrix.det = 1 := by
  have hswap : arnoldSwapMatrix.det = -1 := by
    rw [Matrix.det_fin_two]
    simp [arnoldSwapMatrix_apply]
  have h := congrArg Matrix.det swap_mul_arnoldCatMatrix_mul_swap
  rw [Matrix.det_mul, Matrix.det_mul, hswap, TauCeti.det_catMap] at h
  linarith

/-- Arnold's cat map matrix has trace `3`. -/
theorem trace_arnoldCatMatrix : arnoldCatMatrix.trace = 3 := by
  simp [Matrix.trace, arnoldCatMatrix_apply, Fin.sum_univ_two]

/-- Arnold's cat map maps every point into the half-open unit square `[0, 1)²`. -/
theorem arnoldCatMap_mem_unitSquare (p : ℝ × ℝ) :
    arnoldCatMap p ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
  simp only [Set.mem_prod, Set.mem_Ico, arnoldCatMap_fst, arnoldCatMap_snd]
  exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩

private theorem fract_sub_int_cancel (a : ℝ) (k : ℤ) : Int.fract (a - k) = Int.fract a := by
  simpa [sub_eq_add_neg] using Int.fract_add_intCast a (-k)

/-- Left inverse property of `arnoldCatMapInv` on `[0, 1)²`. -/
theorem arnoldCatMap_leftInvOn :
    Set.LeftInvOn arnoldCatMapInv arnoldCatMap (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) := by
  rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  ext
  · simp only [arnoldCatMapInv_fst, arnoldCatMap_fst, arnoldCatMap_snd]
    set k₁ : ℤ := ⌊x + y⌋
    set k₂ : ℤ := ⌊x + 2 * y⌋
    have h1 : 2 * Int.fract (x + y) - Int.fract (x + 2 * y) = x + ((k₂ - 2 * k₁ : ℤ) : ℝ) := by
      simp only [Int.fract, k₁, k₂, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      ring
    rw [h1, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hx0, hx1⟩]
  · simp only [arnoldCatMapInv_snd, arnoldCatMap_fst, arnoldCatMap_snd]
    set k₁ : ℤ := ⌊x + y⌋
    set k₂ : ℤ := ⌊x + 2 * y⌋
    have h2 : -Int.fract (x + y) + Int.fract (x + 2 * y) = y + ((k₁ - k₂ : ℤ) : ℝ) := by
      simp only [Int.fract, k₁, k₂, Int.cast_sub]
      ring
    rw [h2, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hy0, hy1⟩]

/-- Right inverse property of `arnoldCatMapInv` on `[0, 1)²`. -/
theorem arnoldCatMap_rightInvOn :
    Set.RightInvOn arnoldCatMapInv arnoldCatMap (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) := by
  rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  ext
  · simp only [arnoldCatMap_fst, arnoldCatMapInv_fst, arnoldCatMapInv_snd]
    set k₁ : ℤ := ⌊2 * x - y⌋
    set k₂ : ℤ := ⌊-x + y⌋
    have h1 : Int.fract (2 * x - y) + Int.fract (-x + y) = x - ((k₁ + k₂ : ℤ) : ℝ) := by
      simp only [Int.fract, k₁, k₂, Int.cast_add]
      ring
    rw [h1, fract_sub_int_cancel, Int.fract_eq_self.mpr ⟨hx0, hx1⟩]
  · simp only [arnoldCatMap_snd, arnoldCatMapInv_fst, arnoldCatMapInv_snd]
    set k₁ : ℤ := ⌊2 * x - y⌋
    set k₂ : ℤ := ⌊-x + y⌋
    have h2 : Int.fract (2 * x - y) + 2 * Int.fract (-x + y) = y - ((k₁ + 2 * k₂ : ℤ) : ℝ) := by
      simp only [Int.fract, k₁, k₂, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      ring
    rw [h2, fract_sub_int_cancel, Int.fract_eq_self.mpr ⟨hy0, hy1⟩]

/-- Positive Lyapunov exponent of Arnold's cat map: the golden-ratio eigenvector
`(1, (1 + √5) / 2)` is stretched by eigenvalue `λ = (3 + √5) / 2 > 1`, so `log λ > 0`. -/
theorem arnoldCatMatrix_unstable_eigenvector :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    let lam : ℝ := (3 + Real.sqrt 5) / 2
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else φ
    (arnoldCatMatrix.map (Int.cast : ℤ → ℝ)).mulVec v = lam • v ∧
      1 < lam ∧ 0 < Real.log lam := by
  intro φ lam v
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hrt5 : 2 < Real.sqrt 5 := by
    have : (2 : ℝ) ^ 2 < 5 := by norm_num
    exact Real.lt_sqrt_of_sq_lt this
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        arnoldCatMatrix_apply, Pi.smul_apply, smul_eq_mul, v, φ, lam]
      norm_num
      ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        arnoldCatMatrix_apply, Pi.smul_apply, smul_eq_mul, v, φ, lam]
      norm_num
      nlinarith [hsq5]
  · simp only [lam]
    linarith
  · apply Real.log_pos
    simp only [lam]
    linarith

/-! ### Section 3.2.3: Two-Trajectory Lyapunov Exponent Diagnostics -/

/-- With regularization `epsReg > 0`, the renormalized perturbed state lies strictly within
Euclidean distance `ε` of the reference trajectory (preventing division by zero,
`main.tex:241-244`). -/
theorem norm_renormalizePerturbed_sub_lt {d : ℕ} {ε epsReg : ℝ}
    (hε : 0 < ε) (hreg : 0 < epsReg) (x xHat : EuclideanSpace ℝ (Fin d)) :
    ‖renormalizePerturbed ε epsReg x xHat - x‖ < ε := by
  rw [renormalizePerturbed_sub, norm_smul, Real.norm_eq_abs]
  have hden : 0 < ‖xHat - x‖ + epsReg := by positivity
  rw [abs_of_pos (div_pos hε hden), div_mul_eq_mul_div, div_lt_iff₀ hden]
  have hlt : ‖xHat - x‖ < ‖xHat - x‖ + epsReg := lt_add_of_pos_right _ hreg
  exact mul_lt_mul_of_pos_left hlt hε

/-- Without regularization (`epsReg = 0`), renormalizing a distinct perturbed state restores
its Euclidean separation to exactly `ε`. -/
theorem norm_renormalizePerturbed_sub_eq {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x xHat : EuclideanSpace ℝ (Fin d)} (hne : xHat ≠ x) :
    ‖renormalizePerturbed ε 0 x xHat - x‖ = ε := by
  rw [renormalizePerturbed_sub, add_zero, norm_smul, Real.norm_eq_abs]
  have hnorm : 0 < ‖xHat - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [abs_of_pos (div_pos hε hnorm), div_mul_cancel₀ _ (ne_of_gt hnorm)]

private theorem twoTrajectoryPair_smul_norm {d : ℕ} {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {x₀ xHat₀ : EuclideanSpace ℝ (Fin d)} (hsep : ‖xHat₀ - x₀‖ = ε) (t : ℕ) :
    ‖(twoTrajectoryPair (fun x ↦ α • x) ε 0 x₀ xHat₀ t).2 -
      (twoTrajectoryPair (fun x ↦ α • x) ε 0 x₀ xHat₀ t).1‖ = ε := by
  induction t with
  | zero => simpa using hsep
  | succ t ih =>
    rw [twoTrajectoryPair_succ]
    dsimp only
    have hdiff_ne :
        α • (twoTrajectoryPair (fun x ↦ α • x) ε 0 x₀ xHat₀ t).2 ≠
          α • (twoTrajectoryPair (fun x ↦ α • x) ε 0 x₀ xHat₀ t).1 := by
      intro heq
      have hsub : α • ((twoTrajectoryPair (fun x ↦ α • x) ε 0 x₀ xHat₀ t).2 -
          (twoTrajectoryPair (fun x ↦ α • x) ε 0 x₀ xHat₀ t).1) = 0 := by
        rw [smul_sub, heq, sub_self]
      have hnorm : ‖α • ((twoTrajectoryPair (fun x ↦ α • x) ε 0 x₀ xHat₀ t).2 -
          (twoTrajectoryPair (fun x ↦ α • x) ε 0 x₀ xHat₀ t).1)‖ = α * ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα, ih]
      rw [hsub, norm_zero] at hnorm
      linarith [mul_pos hα hε]
    exact norm_renormalizePerturbed_sub_eq hε hdiff_ne

/-- On a uniform linear scaling map `F(x) = α • x` (`α > 0`), the exact two-trajectory
estimator (`epsReg = 0`) recovers `λ = log α` identically for every horizon `T ≥ 1`
(`main.tex:236-244`). -/
theorem lyapunovEstimate_smul_eq_log {d : ℕ} {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {T : ℕ} (hT : 0 < T) {x₀ xHat₀ : EuclideanSpace ℝ (Fin d)} (hsep : ‖xHat₀ - x₀‖ = ε) :
    lyapunovEstimate (fun x ↦ α • x) ε 0 T x₀ xHat₀ = Real.log α := by
  rw [lyapunovEstimate_eq_avg]
  have hterm : ∀ t : Fin T,
      Real.log (‖trajectorySeparation (fun x ↦ α • x) ε 0 x₀ xHat₀ t.1‖ / ε) = Real.log α := by
    intro t
    rw [trajectorySeparation_eq_sub]
    have hprev := twoTrajectoryPair_smul_norm hα hε hsep t.1
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hα, hprev,
      mul_div_cancel_right₀ _ (ne_of_gt hε)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT)
  field_simp [hTne]

/-- Exact diagnostic equivalence for linear expansion: the two-trajectory Lyapunov estimate
is strictly positive if and only if the expansion factor satisfies `α > 1` (`main.tex:244`). -/
theorem lyapunovEstimate_smul_pos_iff {d : ℕ} {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {T : ℕ} (hT : 0 < T) {x₀ xHat₀ : EuclideanSpace ℝ (Fin d)} (hsep : ‖xHat₀ - x₀‖ = ε) :
    0 < lyapunovEstimate (fun x ↦ α • x) ε 0 T x₀ xHat₀ ↔ 1 < α := by
  rw [lyapunovEstimate_smul_eq_log hα hε hT hsep, Real.log_pos_iff (le_of_lt hα)]

end Papers.arxiv_2505_23655
