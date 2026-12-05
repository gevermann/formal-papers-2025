module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Cass, Francesco Piatti, Jeffrey Pei,
   "Numerical Schemes for Signature Kernels", arXiv:2502.08470,
   https://arxiv.org/abs/2502.08470v1, DOI: https://doi.org/10.1137/25m1740681. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import Papers.arxiv_2502_08470.PowerSeriesPropagator
public import TauCeti.Analysis.SpecialFunctions.BesselI

/-!
# Multi-Step Grid Power-Series Propagator and Bounds

Formalizes Definition 3.1 (recursive grid coefficients $p^{ij}$, $q^{ij}$, and $\Lambda_{ij}$),
Remark 3.3 (endpoint symmetry and agreement with the exact piecewise-constant Volterra Goursat
solution), and Proposition 3.3 (multi-step bound $\|\Lambda_{ij}\|_{i+j+1} \le f(i + j)$ with
$f(k) = \prod_{m=0}^{k} I_0(2\sqrt{m K}\Delta)$) of *Numerical Schemes for Signature Kernels*
(`arXiv:2502.08470`) under standard Lean axioms.

## Source correspondence

Formalizes Section 3.1 (Multi-step estimate: Definition 3.1 `\label{lambda}`, Remark 3.3
`\label{symmetry1}`, norm `\label{norm2}`, Proposition 3.3 `\label{multistepestimate}` and
`\label{fdefinition}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_08470

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Nat

section GridRecursion

variable {u u' v v' : ℝ}
variable (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
variable (C : Fin P_I.n → Fin P_J.n → ℝ)

private noncomputable def gridCoeffPQ (i j : ℕ) : (ℕ → ℝ) × (ℕ → ℝ) :=
  (match j with
   | 0 => unitSeq
   | j' + 1 =>
     if h : i < P_I.n ∧ j' < P_J.n then
       let prev := gridCoeffPQ i j'
       goursatTopCoeff (C ⟨i, h.1⟩ ⟨j', h.2⟩)
         (P_J.pts ⟨j' + 1, by omega⟩ - P_J.pts ⟨j', by omega⟩) prev.1 prev.2
     else unitSeq,
   match i with
   | 0 => unitSeq
   | i' + 1 =>
     if h : i' < P_I.n ∧ j < P_J.n then
       let prev := gridCoeffPQ i' j
       goursatTopCoeff (C ⟨i', h.1⟩ ⟨j, h.2⟩)
         (P_I.pts ⟨i' + 1, by omega⟩ - P_I.pts ⟨i', by omega⟩) prev.2 prev.1
     else unitSeq)
termination_by i + j

/-- Definition 3.1: horizontal edge power-series coefficient sequence $p^{ij}$ on the grid
$D_I \times D_J$. -/
noncomputable def gridCoeffP (i j : ℕ) : ℕ → ℝ := (gridCoeffPQ P_I P_J C i j).1

/-- Definition 3.1: vertical edge power-series coefficient sequence $q^{ij}$ on the grid
$D_I \times D_J$. -/
noncomputable def gridCoeffQ (i j : ℕ) : ℕ → ℝ := (gridCoeffPQ P_I P_J C i j).2

/-- Definition 3.1: pair $\Lambda_{ij} = (p^{i,j+1}, q^{i+1,j})$ of top and right boundary
coefficient sequences for cell $(i, j)$. -/
noncomputable def gridLambda (i : Fin P_I.n) (j : Fin P_J.n) : (ℕ → ℝ) × (ℕ → ℝ) :=
  (gridCoeffP P_I P_J C i.1 (j.1 + 1), gridCoeffQ P_I P_J C (i.1 + 1) j.1)

/-- Definitional unfolding of `gridLambda`. -/
theorem gridLambda_def (i : Fin P_I.n) (j : Fin P_J.n) :
    gridLambda P_I P_J C i j =
      (gridCoeffP P_I P_J C i.1 (j.1 + 1), gridCoeffQ P_I P_J C (i.1 + 1) j.1) := by
  rw [gridLambda]

/-- Bottom grid boundary condition $p^{i, 0} = (1, 0, 0, \dots)$. -/
@[simp] theorem gridCoeffP_zero_right (i : ℕ) : gridCoeffP P_I P_J C i 0 = unitSeq := by
  rw [gridCoeffP, gridCoeffPQ.eq_def]

/-- Left grid boundary condition $q^{0, j} = (1, 0, 0, \dots)$. -/
@[simp] theorem gridCoeffQ_zero_left (j : ℕ) : gridCoeffQ P_I P_J C 0 j = unitSeq := by
  rw [gridCoeffQ, gridCoeffPQ.eq_def]

/-- Vertical propagation recurrence for $p^{i, j+1}$. -/
theorem gridCoeffP_succ_right (i : Fin P_I.n) (j : Fin P_J.n) :
    gridCoeffP P_I P_J C i.1 (j.1 + 1) =
      goursatTopCoeff (C i j) (P_J.pts j.succ - P_J.pts j.castSucc)
        (gridCoeffP P_I P_J C i.1 j.1) (gridCoeffQ P_I P_J C i.1 j.1) := by
  rw [gridCoeffP, gridCoeffPQ.eq_def]
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd ⟨i.2, j.2⟩ h

/-- Horizontal propagation recurrence for $q^{i+1, j}$. -/
theorem gridCoeffQ_succ_left (i : Fin P_I.n) (j : Fin P_J.n) :
    gridCoeffQ P_I P_J C (i.1 + 1) j.1 =
      goursatTopCoeff (C i j) (P_I.pts i.succ - P_I.pts i.castSucc)
        (gridCoeffQ P_I P_J C i.1 j.1) (gridCoeffP P_I P_J C i.1 j.1) := by
  rw [gridCoeffQ, gridCoeffPQ.eq_def]
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd ⟨i.2, j.2⟩ h

/-- Cell-level characterization $\Lambda_{ij} = \Lambda_{C_{ij};\,[s_i,s_{i+1}]\times[t_j,t_{j+1}]}
(p^{ij}, q^{ij})$. -/
theorem gridLambda_eq_goursatPropagator (i : Fin P_I.n) (j : Fin P_J.n) :
    gridLambda P_I P_J C i j =
      goursatPropagator (C i j) (P_I.pts i.succ - P_I.pts i.castSucc)
        (P_J.pts j.succ - P_J.pts j.castSucc)
        (gridCoeffP P_I P_J C i.1 j.1, gridCoeffQ P_I P_J C i.1 j.1) := by
  rw [gridLambda_def, goursatPropagator_def, gridCoeffP_succ_right, gridCoeffQ_succ_left]

private lemma goursatTopCoeff_zero_C_unitSeq (Δcd : ℝ) :
    goursatTopCoeff 0 Δcd unitSeq unitSeq = unitSeq := by
  funext n; rw [goursatTopCoeff_unitSeq, zero_mul]; cases n <;> simp

private lemma gridCoeffPQ_eq_unitSeq_of_zero {C : Fin P_I.n → Fin P_J.n → ℝ}
    (hC : ∀ i j, C i j = 0) :
    ∀ m i j, i + j = m → gridCoeffPQ P_I P_J C i j = (unitSeq, unitSeq) := by
  intro m; induction m with
  | zero =>
    intro i j hij
    rw [show i = 0 by omega, show j = 0 by omega, gridCoeffPQ.eq_def]
  | succ m ih =>
    intro i j hij; rw [gridCoeffPQ.eq_def]; ext n
    · cases j with
      | zero => rfl
      | succ j' =>
        dsimp only; split_ifs with h
        · rw [ih i j' (by omega), hC ⟨i, h.1⟩ ⟨j', h.2⟩, goursatTopCoeff_zero_C_unitSeq]
        · rfl
    · cases i with
      | zero => rfl
      | succ i' =>
        dsimp only; split_ifs with h
        · rw [ih i' j (by omega), hC ⟨i', h.1⟩ ⟨j, h.2⟩, goursatTopCoeff_zero_C_unitSeq]
        · rfl

/-- When all coupling constants vanish, every horizontal grid coefficient sequence is `unitSeq`. -/
theorem gridCoeffP_eq_unitSeq_of_zero {C : Fin P_I.n → Fin P_J.n → ℝ}
    (hC : ∀ i j, C i j = 0) (i j : ℕ) : gridCoeffP P_I P_J C i j = unitSeq := by
  rw [gridCoeffP, gridCoeffPQ_eq_unitSeq_of_zero P_I P_J hC (i + j) i j rfl]

/-- When all coupling constants vanish, every vertical grid coefficient sequence is `unitSeq`. -/
theorem gridCoeffQ_eq_unitSeq_of_zero {C : Fin P_I.n → Fin P_J.n → ℝ}
    (hC : ∀ i j, C i j = 0) (i j : ℕ) : gridCoeffQ P_I P_J C i j = unitSeq := by
  rw [gridCoeffQ, gridCoeffPQ_eq_unitSeq_of_zero P_I P_J hC (i + j) i j rfl]

end GridRecursion

/-- Multi-step Bessel product bound $f(k) = \prod_{m=0}^{k} I_0(2\sqrt{m K}\Delta)$. -/
noncomputable def multiStepBound (K Δ : ℝ) (k : ℕ) : ℝ :=
  ∏ m ∈ Finset.range (k + 1), Real.besselI 0 (2 * Real.sqrt ((m : ℝ) * K) * Δ)

/-- Definitional unfolding of `multiStepBound`. -/
theorem multiStepBound_def (K Δ : ℝ) (k : ℕ) :
    multiStepBound K Δ k =
      ∏ m ∈ Finset.range (k + 1), Real.besselI 0 (2 * Real.sqrt ((m : ℝ) * K) * Δ) := by
  rw [multiStepBound]

/-- Base value $f(0) = 1$. -/
@[simp] theorem multiStepBound_zero (K Δ : ℝ) : multiStepBound K Δ 0 = 1 := by
  simp [multiStepBound_def, Real.besselI_zero]

/-- Multiplicative step $f(k + 1) = f(k) \cdot I_0(2\sqrt{(k + 1) K}\Delta)$. -/
theorem multiStepBound_succ (K Δ : ℝ) (k : ℕ) :
    multiStepBound K Δ (k + 1) =
      multiStepBound K Δ k * Real.besselI 0 (2 * Real.sqrt (((k + 1 : ℕ) : ℝ) * K) * Δ) := by
  rw [multiStepBound_def, multiStepBound_def, Finset.prod_range_succ]

/-- Lower bound $1 \le f(k)$. -/
theorem one_le_multiStepBound (K Δ : ℝ) (k : ℕ) : 1 ≤ multiStepBound K Δ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [multiStepBound_succ]
    exact one_le_mul_of_one_le_of_one_le ih (Real.one_le_besselI_zero_left _)

/-- Monotonicity of `multiStepBound K Δ` in the diagonal index $k$. -/
theorem multiStepBound_mono (K Δ : ℝ) : Monotone (multiStepBound K Δ) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [multiStepBound_succ]
    have h1 := Real.one_le_besselI_zero_left (2 * Real.sqrt (((k + 1 : ℕ) : ℝ) * K) * Δ)
    have hf0 : 0 ≤ multiStepBound K Δ k := zero_le_one.trans (one_le_multiStepBound K Δ k)
    nlinarith

section MultiStep

variable {u u' v v' K Δ : ℝ}
variable (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
variable (C : Fin P_I.n → Fin P_J.n → ℝ)

private lemma weightedSeqTerm_unitSeq_prop_le {c δ : ℝ} (hK : 0 < K) (hΔ : 0 < Δ)
    (hc : |c| ≤ K) (hδ0 : 0 ≤ δ) (hδ : δ ≤ Δ) (n : ℕ) :
    weightedSeqTerm (((0 + 1 : ℕ) : ℝ) * K * Δ) (goursatTopCoeff c δ unitSeq unitSeq) n ≤ 1 := by
  rw [weightedSeqTerm_def, goursatTopCoeff_unitSeq]
  have hfac : ((n ! : ℝ) ^ 2) ≠ 0 := by positivity
  have hr : ((0 + 1 : ℕ) : ℝ) * K * Δ = K * Δ := by simp
  rw [hr, mul_div_cancel₀ _ hfac, abs_div, abs_pow, abs_mul, abs_of_nonneg hδ0,
    abs_of_pos (pow_pos (mul_pos hK hΔ) n), div_le_one (pow_pos (mul_pos hK hΔ) n)]
  exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hδ0) (mul_le_mul hc hδ hδ0 hK.le) n

private lemma gridLambda_bound_by_diag (hK : 0 < K) (hΔ : 0 < Δ)
    (hC : ∀ i j, |C i j| ≤ K) (hI : P_I.mesh ≤ Δ) (hJ : P_J.mesh ≤ Δ) :
    ∀ m : ℕ, ∀ (i : Fin P_I.n) (j : Fin P_J.n), i.1 + j.1 = m →
      IsWeightedBounded (((m + 1 : ℕ) : ℝ) * K * Δ) (gridLambda P_I P_J C i j).1 ∧
      IsWeightedBounded (((m + 1 : ℕ) : ℝ) * K * Δ) (gridLambda P_I P_J C i j).2 ∧
      weightedPairNorm (((m + 1 : ℕ) : ℝ) * K * Δ) (gridLambda P_I P_J C i j) ≤
        multiStepBound K Δ m := by
  intro m; induction m with
  | zero =>
    intro i j hij
    have hP0 : gridCoeffP P_I P_J C i.1 j.1 = unitSeq := by
      rw [show j.1 = 0 by omega, gridCoeffP_zero_right]
    have hQ0 : gridCoeffQ P_I P_J C i.1 j.1 = unitSeq := by
      rw [show i.1 = 0 by omega, gridCoeffQ_zero_left]
    have hb1 := (weightedSeqNorm_le_iff (r := (((0 + 1 : ℕ) : ℝ) * K * Δ))
      (p := (gridLambda P_I P_J C i j).1) (M := 1)).mpr fun n ↦ by
      rw [gridLambda_def]; dsimp only; rw [gridCoeffP_succ_right, hP0, hQ0]
      simpa using weightedSeqTerm_unitSeq_prop_le hK hΔ (hC i j) (P_J.sub_nonneg_pts j)
        ((P_J.sub_le_mesh j).trans hJ) n
    have hb2 := (weightedSeqNorm_le_iff (r := (((0 + 1 : ℕ) : ℝ) * K * Δ))
      (p := (gridLambda P_I P_J C i j).2) (M := 1)).mpr fun n ↦ by
      rw [gridLambda_def]; dsimp only; rw [gridCoeffQ_succ_left, hP0, hQ0]
      simpa using weightedSeqTerm_unitSeq_prop_le hK hΔ (hC i j) (P_I.sub_nonneg_pts i)
        ((P_I.sub_le_mesh i).trans hI) n
    exact ⟨hb1.1, hb2.1, by
      rw [weightedPairNorm_def, multiStepBound_zero]; exact max_le hb1.2 hb2.2⟩
  | succ m ih =>
    intro i j hij
    have hp_prev : IsWeightedBounded (((m + 1 : ℕ) : ℝ) * K * Δ) (gridCoeffP P_I P_J C i.1 j.1) ∧
        weightedSeqNorm (((m + 1 : ℕ) : ℝ) * K * Δ) (gridCoeffP P_I P_J C i.1 j.1) ≤
          multiStepBound K Δ m := by
      cases hj : j.1 with
      | zero =>
        rw [gridCoeffP_zero_right]
        exact ⟨isWeightedBounded_unitSeq _, by
          rw [weightedSeqNorm_unitSeq]; exact one_le_multiStepBound K Δ m⟩
      | succ j' =>
        have hih := ih i ⟨j', by omega⟩ (by dsimp; omega)
        have hEq : gridCoeffP P_I P_J C i.1 (j' + 1) =
            (gridLambda P_I P_J C i ⟨j', by omega⟩).1 := by rw [gridLambda_def]
        rw [hEq]
        exact ⟨hih.1, le_trans (le_max_left _ _)
          (by simpa only [weightedPairNorm_def] using hih.2.2)⟩
    have hq_prev : IsWeightedBounded (((m + 1 : ℕ) : ℝ) * K * Δ) (gridCoeffQ P_I P_J C i.1 j.1) ∧
        weightedSeqNorm (((m + 1 : ℕ) : ℝ) * K * Δ) (gridCoeffQ P_I P_J C i.1 j.1) ≤
          multiStepBound K Δ m := by
      cases hi : i.1 with
      | zero =>
        rw [gridCoeffQ_zero_left]
        exact ⟨isWeightedBounded_unitSeq _, by
          rw [weightedSeqNorm_unitSeq]; exact one_le_multiStepBound K Δ m⟩
      | succ i' =>
        have hih := ih ⟨i', by omega⟩ j (by dsimp; omega)
        have hEq : gridCoeffQ P_I P_J C (i' + 1) j.1 =
            (gridLambda P_I P_J C ⟨i', by omega⟩ j).2 := by rw [gridLambda_def]
        rw [hEq]
        exact ⟨hih.2.1, le_trans (le_max_right _ _)
          (by simpa only [weightedPairNorm_def] using hih.2.2)⟩
    have hpair_le : weightedPairNorm (((m + 1 : ℕ) : ℝ) * K * Δ)
        (gridCoeffP P_I P_J C i.1 j.1, gridCoeffQ P_I P_J C i.1 j.1) ≤ multiStepBound K Δ m := by
      rw [weightedPairNorm_def]; exact max_le hp_prev.2 hq_prev.2
    have hγ : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hbes0 : 0 ≤ Real.besselI 0 (2 * Real.sqrt (((m + 1 : ℕ) : ℝ) * K) * Δ) :=
      (Real.besselI_zero_left_pos _).le
    rw [gridLambda_def, gridCoeffP_succ_right, gridCoeffQ_succ_left]
    refine ⟨isWeightedBounded_goursatTopCoeff hK hΔ hγ (hC i j) (P_J.sub_nonneg_pts j)
        ((P_J.sub_le_mesh j).trans hJ) hp_prev.1 hq_prev.1,
      isWeightedBounded_goursatTopCoeff hK hΔ hγ (hC i j) (P_I.sub_nonneg_pts i)
        ((P_I.sub_le_mesh i).trans hI) hq_prev.1 hp_prev.1, ?_⟩
    rw [weightedPairNorm_def, multiStepBound_succ]
    refine max_le
      ((weightedSeqNorm_goursatTopCoeff_le hK hΔ hγ (hC i j) (P_J.sub_nonneg_pts j)
        ((P_J.sub_le_mesh j).trans hJ) hp_prev.1 hq_prev.1).trans
        (mul_le_mul_of_nonneg_right hpair_le hbes0))
      ((weightedSeqNorm_goursatTopCoeff_le hK hΔ hγ (hC i j) (P_I.sub_nonneg_pts i)
        ((P_I.sub_le_mesh i).trans hI) hq_prev.1 hp_prev.1).trans
        (mul_le_mul_of_nonneg_right
          (by rw [weightedPairNorm_def, max_comm]; simpa only [weightedPairNorm_def] using hpair_le)
          hbes0))

/-- Proposition 3.3 (weighted boundedness): both components of $\Lambda_{ij}$ are
weighted-bounded at scale $(i + j + 1) K \Delta$. -/
theorem isWeightedBounded_gridLambda (hK : 0 < K) (hΔ : 0 < Δ)
    (hC : ∀ i j, |C i j| ≤ K) (hI : P_I.mesh ≤ Δ) (hJ : P_J.mesh ≤ Δ)
    (i : Fin P_I.n) (j : Fin P_J.n) :
    IsWeightedBounded (((i.1 + j.1 + 1 : ℕ) : ℝ) * K * Δ) (gridLambda P_I P_J C i j).1 ∧
    IsWeightedBounded (((i.1 + j.1 + 1 : ℕ) : ℝ) * K * Δ) (gridLambda P_I P_J C i j).2 :=
  let h := gridLambda_bound_by_diag P_I P_J C hK hΔ hC hI hJ (i.1 + j.1) i j rfl
  ⟨h.1, h.2.1⟩

/-- Proposition 3.3 (multi-step estimate): $\|\Lambda_{ij}\|_{i+j+1} \le f(i + j)$. -/
theorem weightedPairNorm_gridLambda_le (hK : 0 < K) (hΔ : 0 < Δ)
    (hC : ∀ i j, |C i j| ≤ K) (hI : P_I.mesh ≤ Δ) (hJ : P_J.mesh ≤ Δ)
    (i : Fin P_I.n) (j : Fin P_J.n) :
    weightedPairNorm (((i.1 + j.1 + 1 : ℕ) : ℝ) * K * Δ) (gridLambda P_I P_J C i j) ≤
      multiStepBound K Δ (i.1 + j.1) :=
  (gridLambda_bound_by_diag P_I P_J C hK hΔ hC hI hJ (i.1 + j.1) i j rfl).2.2

/-- Companion multi-step bound for the cell input sequences $(p^{ij}, q^{ij})$: whenever
$i + j \ge 1$, both are weighted-bounded at scale $(i + j) K \Delta$ with pair norm at most
$f(i + j - 1)$. -/
theorem isWeightedBounded_gridCoeffP_Q (hK : 0 < K) (hΔ : 0 < Δ)
    (hC : ∀ i j, |C i j| ≤ K) (hI : P_I.mesh ≤ Δ) (hJ : P_J.mesh ≤ Δ)
    (i : Fin P_I.n) (j : Fin P_J.n) (hij : 1 ≤ i.1 + j.1) :
    IsWeightedBounded (((i.1 + j.1 : ℕ) : ℝ) * K * Δ) (gridCoeffP P_I P_J C i.1 j.1) ∧
    IsWeightedBounded (((i.1 + j.1 : ℕ) : ℝ) * K * Δ) (gridCoeffQ P_I P_J C i.1 j.1) ∧
    weightedPairNorm (((i.1 + j.1 : ℕ) : ℝ) * K * Δ)
      (gridCoeffP P_I P_J C i.1 j.1, gridCoeffQ P_I P_J C i.1 j.1) ≤
        multiStepBound K Δ (i.1 + j.1 - 1) := by
  have hp : IsWeightedBounded (((i.1 + j.1 : ℕ) : ℝ) * K * Δ) (gridCoeffP P_I P_J C i.1 j.1) ∧
      weightedSeqNorm (((i.1 + j.1 : ℕ) : ℝ) * K * Δ) (gridCoeffP P_I P_J C i.1 j.1) ≤
        multiStepBound K Δ (i.1 + j.1 - 1) := by
    cases hj : j.1 with
    | zero =>
      rw [gridCoeffP_zero_right]
      exact ⟨isWeightedBounded_unitSeq _, by
        rw [weightedSeqNorm_unitSeq]; exact one_le_multiStepBound K Δ _⟩
    | succ j' =>
      have h := gridLambda_bound_by_diag P_I P_J C hK hΔ hC hI hJ (i.1 + j') i ⟨j', by omega⟩ rfl
      rw [show i.1 + j' + 1 = i.1 + (j' + 1) by omega,
        show i.1 + j' = i.1 + (j' + 1) - 1 by omega] at h
      have hP : gridCoeffP P_I P_J C i.1 (j' + 1) =
          (gridLambda P_I P_J C i ⟨j', by omega⟩).1 := by rw [gridLambda_def]
      rw [hP]
      exact ⟨h.1, le_trans (le_max_left _ _) (by simpa only [weightedPairNorm_def] using h.2.2)⟩
  have hq : IsWeightedBounded (((i.1 + j.1 : ℕ) : ℝ) * K * Δ) (gridCoeffQ P_I P_J C i.1 j.1) ∧
      weightedSeqNorm (((i.1 + j.1 : ℕ) : ℝ) * K * Δ) (gridCoeffQ P_I P_J C i.1 j.1) ≤
        multiStepBound K Δ (i.1 + j.1 - 1) := by
    cases hi : i.1 with
    | zero =>
      rw [gridCoeffQ_zero_left]
      exact ⟨isWeightedBounded_unitSeq _, by
        rw [weightedSeqNorm_unitSeq]; exact one_le_multiStepBound K Δ _⟩
    | succ i' =>
      have h := gridLambda_bound_by_diag P_I P_J C hK hΔ hC hI hJ (i' + j.1) ⟨i', by omega⟩ j rfl
      rw [show i' + j.1 + 1 = i' + 1 + j.1 by omega,
        show i' + j.1 = i' + 1 + j.1 - 1 by omega] at h
      have hQ : gridCoeffQ P_I P_J C (i' + 1) j.1 =
          (gridLambda P_I P_J C ⟨i', by omega⟩ j).2 := by rw [gridLambda_def]
      rw [hQ]
      exact ⟨h.2.1, le_trans (le_max_right _ _) (by simpa only [weightedPairNorm_def] using h.2.2)⟩
  exact ⟨hp.1, hq.1, by rw [weightedPairNorm_def]; exact max_le hp.2 hq.2⟩

end MultiStep

/-! ### Section 5: Grid-to-solution identity and Remark 3.3 -/

section GridSolution

variable {u u' v v' : ℝ}
variable (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
variable (C : Fin P_I.n → Fin P_J.n → ℝ)

private lemma exists_pos_bounds :
    ∃ K Δ : ℝ, 0 < K ∧ 0 < Δ ∧ (∀ i j, |C i j| ≤ K) ∧ P_I.mesh ≤ Δ ∧ P_J.mesh ≤ Δ := by
  have hsum0 : (0 : ℝ) ≤ ∑ i : Fin P_I.n, ∑ j : Fin P_J.n, |C i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hmesh0 : (0 : ℝ) ≤ max P_I.mesh P_J.mesh := le_max_of_le_left P_I.mesh_nonneg
  refine ⟨1 + ∑ i : Fin P_I.n, ∑ j : Fin P_J.n, |C i j|, 1 + max P_I.mesh P_J.mesh,
    by linarith, by linarith, fun i j ↦ ?_, by linarith [le_max_left P_I.mesh P_J.mesh],
    by linarith [le_max_right P_I.mesh P_J.mesh]⟩
  have hj : |C i j| ≤ ∑ j' : Fin P_J.n, |C i j'| :=
    Finset.single_le_sum (f := fun j' ↦ |C i j'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  have hi : ∑ j' : Fin P_J.n, |C i j'| ≤ ∑ i' : Fin P_I.n, ∑ j' : Fin P_J.n, |C i' j'| :=
    Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin P_J.n, |C i' j'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  linarith

private lemma exists_isWeightedBounded_gridCoeffP (i : Fin P_I.n) (j : Fin (P_J.n + 1)) :
    ∃ r : ℝ, 0 < r ∧ IsWeightedBounded r (gridCoeffP P_I P_J C i.1 j.1) := by
  cases hj : j.1 with
  | zero => exact ⟨1, zero_lt_one, by rw [gridCoeffP_zero_right]; exact isWeightedBounded_unitSeq 1⟩
  | succ j' =>
    obtain ⟨K, Δ, hK, hΔ, hC, hI, hJ⟩ := exists_pos_bounds P_I P_J C
    exact ⟨(((i.1 + j' + 1 : ℕ) : ℝ) * K * Δ), by positivity, by
      simpa [gridLambda_def] using
        (isWeightedBounded_gridLambda P_I P_J C hK hΔ hC hI hJ i ⟨j', by omega⟩).1⟩

private lemma exists_isWeightedBounded_gridCoeffQ (i : Fin (P_I.n + 1)) (j : Fin P_J.n) :
    ∃ r : ℝ, 0 < r ∧ IsWeightedBounded r (gridCoeffQ P_I P_J C i.1 j.1) := by
  cases hi : i.1 with
  | zero => exact ⟨1, zero_lt_one, by rw [gridCoeffQ_zero_left]; exact isWeightedBounded_unitSeq 1⟩
  | succ i' =>
    obtain ⟨K, Δ, hK, hΔ, hC, hI, hJ⟩ := exists_pos_bounds P_I P_J C
    exact ⟨(((i' + j.1 + 1 : ℕ) : ℝ) * K * Δ), by positivity, by
      simpa [gridLambda_def] using
        (isWeightedBounded_gridLambda P_I P_J C hK hΔ hC hI hJ ⟨i', by omega⟩ j).2⟩

/-- Exact Riemann solution on cell $(i, j)$ reconstructed from the recursive boundary power series
$p^{ij}$ and $q^{ij}$. -/
noncomputable def gridCellSol (i : Fin P_I.n) (j : Fin P_J.n) (s t : ℝ) : ℝ :=
  goursatRiemannSol (C i j) (P_I.pts i.castSucc) (P_J.pts j.castSucc)
    (fun r ↦ ∑' n : ℕ, gridCoeffP P_I P_J C i.1 j.1 n * (r - P_I.pts i.castSucc) ^ n)
    (fun r ↦ ∑' n : ℕ, gridCoeffQ P_I P_J C i.1 j.1 n * (r - P_J.pts j.castSucc) ^ n) s t

/-- Definitional unfolding of `gridCellSol`. -/
theorem gridCellSol_def (i : Fin P_I.n) (j : Fin P_J.n) (s t : ℝ) :
    gridCellSol P_I P_J C i j s t =
      goursatRiemannSol (C i j) (P_I.pts i.castSucc) (P_J.pts j.castSucc)
        (fun r ↦ ∑' n : ℕ, gridCoeffP P_I P_J C i.1 j.1 n * (r - P_I.pts i.castSucc) ^ n)
        (fun r ↦ ∑' n : ℕ, gridCoeffQ P_I P_J C i.1 j.1 n * (r - P_J.pts j.castSucc) ^ n) s t := by
  rw [gridCellSol]

private lemma tsum_pow_zero_eval (p : ℕ → ℝ) (a : ℝ) :
    (∑' n : ℕ, p n * (a - a) ^ n) = p 0 := by
  rw [sub_self, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

private lemma hasSum_gridCell_edges (a : Fin P_I.n) (b : Fin P_J.n)
    (h0 : gridCoeffP P_I P_J C a.1 b.1 0 = gridCoeffQ P_I P_J C a.1 b.1 0) :
    (∀ s ∈ Icc (P_I.pts a.castSucc) (P_I.pts a.succ),
      HasSum (fun n ↦ gridCoeffP P_I P_J C a.1 (b.1 + 1) n * (s - P_I.pts a.castSucc) ^ n)
        (gridCellSol P_I P_J C a b s (P_J.pts b.succ))) ∧
    (∀ t ∈ Icc (P_J.pts b.castSucc) (P_J.pts b.succ),
      HasSum (fun n ↦ gridCoeffQ P_I P_J C (a.1 + 1) b.1 n * (t - P_J.pts b.castSucc) ^ n)
        (gridCellSol P_I P_J C a b (P_I.pts a.succ) t)) := by
  obtain ⟨rp, hrp, hp⟩ := exists_isWeightedBounded_gridCoeffP P_I P_J C a b.castSucc
  obtain ⟨rq, hrq, hq⟩ := exists_isWeightedBounded_gridCoeffQ P_I P_J C a.castSucc b
  simp only [Fin.val_castSucc] at hp hq
  have hσ := contDiffOn_one_tsum_pow hrp hp (P_I.pts a.castSucc)
    (Icc (P_I.pts a.castSucc) (P_I.pts a.succ))
  have hτ := contDiffOn_one_tsum_pow hrq hq (P_J.pts b.castSucc)
    (Icc (P_J.pts b.castSucc) (P_J.pts b.succ))
  have hmatch :
      (∑' n : ℕ, gridCoeffP P_I P_J C a.1 b.1 n *
        (P_I.pts a.castSucc - P_I.pts a.castSucc) ^ n) =
      (∑' n : ℕ, gridCoeffQ P_I P_J C a.1 b.1 n *
        (P_J.pts b.castSucc - P_J.pts b.castSucc) ^ n) := by
    rw [tsum_pow_zero_eval, tsum_pow_zero_eval, h0]
  refine ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩
  · rw [gridCoeffP_succ_right, gridCellSol_def]
    exact hasSum_goursatTopCoeff (P_I.pts_castSucc_le_succ a) (P_J.pts_castSucc_le_succ b)
      hσ hτ hmatch (summable_pow_of_isWeightedBounded hrp hp _)
      (summable_pow_of_isWeightedBounded hrq hq _)
      (fun r _ ↦ (summable_pow_of_isWeightedBounded hrp hp _).hasSum)
      (fun r _ ↦ (summable_pow_of_isWeightedBounded hrq hq _).hasSum) hs
  · rw [gridCoeffQ_succ_left, gridCellSol_def]
    exact hasSum_goursatRightCoeff (P_I.pts_castSucc_le_succ a) (P_J.pts_castSucc_le_succ b)
      hσ hτ hmatch (summable_pow_of_isWeightedBounded hrp hp _)
      (summable_pow_of_isWeightedBounded hrq hq _)
      (fun r _ ↦ (summable_pow_of_isWeightedBounded hrp hp _).hasSum)
      (fun r _ ↦ (summable_pow_of_isWeightedBounded hrq hq _).hasSum) ht

private lemma gridCoeffP_zero_eq_gridCoeffQ_zero_aux :
    ∀ m : ℕ, ∀ (i : Fin P_I.n) (j : Fin P_J.n), i.1 + j.1 ≤ m →
      gridCoeffP P_I P_J C i.1 j.1 0 = gridCoeffQ P_I P_J C i.1 j.1 0 := by
  intro m; induction m with
  | zero =>
    intro i j hij
    rw [show i.1 = 0 by omega, show j.1 = 0 by omega, gridCoeffP_zero_right, gridCoeffQ_zero_left]
  | succ m ih =>
    intro i j hij
    cases hi : i.1 with
    | zero =>
      cases hj : j.1 with
      | zero => rw [gridCoeffP_zero_right, gridCoeffQ_zero_left]
      | succ j' =>
        have hP := gridCoeffP_succ_right P_I P_J C ⟨0, by omega⟩ ⟨j', by omega⟩
        have hih := ih ⟨0, by omega⟩ ⟨j', by omega⟩ (by dsimp; omega)
        simp only [gridCoeffQ_zero_left, unitSeq_zero] at hih; simp only at hP
        rw [hP, gridCoeffQ_zero_left, gridCoeffQ_zero_left, goursatTopCoeff_def]; simp [hih]
    | succ i' =>
      cases hj : j.1 with
      | zero =>
        have hQ := gridCoeffQ_succ_left P_I P_J C ⟨i', by omega⟩ ⟨0, by omega⟩
        have hih := ih ⟨i', by omega⟩ ⟨0, by omega⟩ (by dsimp; omega)
        simp only [gridCoeffP_zero_right, unitSeq_zero] at hih; simp only at hQ
        rw [hQ, gridCoeffP_zero_right, gridCoeffP_zero_right, goursatTopCoeff_def]; simp [hih.symm]
      | succ j' =>
        let i₀ : Fin P_I.n := ⟨i', by omega⟩
        let j₀ : Fin P_J.n := ⟨j', by omega⟩
        have hc1 := hasSum_gridCell_edges P_I P_J C i j₀ (ih i j₀ (by dsimp [j₀]; omega))
        have hc2 := hasSum_gridCell_edges P_I P_J C i₀ j (ih i₀ j (by dsimp [i₀]; omega))
        have hc0 := hasSum_gridCell_edges P_I P_J C i₀ j₀ (ih i₀ j₀ (by dsimp [i₀, j₀]; omega))
        have hPval : gridCoeffP P_I P_J C (i' + 1) (j' + 1) 0 =
            gridCellSol P_I P_J C i j₀ (P_I.pts i.castSucc) (P_J.pts j₀.succ) := by
          have h := (hc1.1 (P_I.pts i.castSucc) ⟨le_rfl, P_I.pts_castSucc_le_succ i⟩).tsum_eq
          rw [tsum_pow_zero_eval, hi] at h; exact h
        have hQval : gridCoeffQ P_I P_J C (i' + 1) (j' + 1) 0 =
            gridCellSol P_I P_J C i₀ j (P_I.pts i₀.succ) (P_J.pts j.castSucc) := by
          have h := (hc2.2 (P_J.pts j.castSucc) ⟨le_rfl, P_J.pts_castSucc_le_succ j⟩).tsum_eq
          rw [tsum_pow_zero_eval, hj] at h; exact h
        obtain ⟨rq1, hrq1, hq1⟩ := exists_isWeightedBounded_gridCoeffQ P_I P_J C i.castSucc j₀
        obtain ⟨rp2, hrp2, hp2⟩ := exists_isWeightedBounded_gridCoeffP P_I P_J C i₀ j.castSucc
        simp only [Fin.val_castSucc] at hq1 hp2
        have hL1 : gridCellSol P_I P_J C i j₀ (P_I.pts i.castSucc) (P_J.pts j₀.succ) =
            ∑' n : ℕ, gridCoeffQ P_I P_J C (i' + 1) j₀.1 n *
              (P_J.pts j₀.succ - P_J.pts j₀.castSucc) ^ n := by
          have hm1 : (∑' n : ℕ, gridCoeffP P_I P_J C i.1 j₀.1 n *
                (P_I.pts i.castSucc - P_I.pts i.castSucc) ^ n) =
              (∑' n : ℕ, gridCoeffQ P_I P_J C i.1 j₀.1 n *
                (P_J.pts j₀.castSucc - P_J.pts j₀.castSucc) ^ n) := by
            rw [tsum_pow_zero_eval, tsum_pow_zero_eval]; exact ih i j₀ (by dsimp [j₀]; omega)
          rw [gridCellSol_def, goursatRiemannSol_left (P_J.pts_castSucc_le_succ j₀)
            (contDiffOn_one_tsum_pow hrq1 hq1 _ _) hm1 ⟨P_J.pts_castSucc_le_succ j₀, le_rfl⟩, hi]
        have hB2 : gridCellSol P_I P_J C i₀ j (P_I.pts i₀.succ) (P_J.pts j.castSucc) =
            ∑' n : ℕ, gridCoeffP P_I P_J C i₀.1 (j' + 1) n *
              (P_I.pts i₀.succ - P_I.pts i₀.castSucc) ^ n := by
          rw [gridCellSol_def, goursatRiemannSol_bottom (P_I.pts_castSucc_le_succ i₀)
            (contDiffOn_one_tsum_pow hrp2 hp2 _ _) ⟨P_I.pts_castSucc_le_succ i₀, le_rfl⟩, hj]
        have hright00 := (hc0.2 (P_J.pts j₀.succ) ⟨P_J.pts_castSucc_le_succ j₀, le_rfl⟩).tsum_eq
        have htop00 := (hc0.1 (P_I.pts i₀.succ) ⟨P_I.pts_castSucc_le_succ i₀, le_rfl⟩).tsum_eq
        exact hPval.trans
          (hL1.trans (hright00.trans (htop00.symm.trans (hB2.symm.trans hQval.symm))))

/-- Corner compatibility $p^{ij}_0 = q^{ij}_0$ at every grid cell $(i, j)$. -/
theorem gridCoeffP_zero_eq_gridCoeffQ_zero (i : Fin P_I.n) (j : Fin P_J.n) :
    gridCoeffP P_I P_J C i.1 j.1 0 = gridCoeffQ P_I P_J C i.1 j.1 0 :=
  gridCoeffP_zero_eq_gridCoeffQ_zero_aux P_I P_J C (i.1 + j.1) i j le_rfl

/-- Remark 3.3 (endpoint symmetry): evaluating the final top-edge power series at $s_{\ell_x}$
agrees with evaluating the final right-edge power series at $t_{\ell_y}$. -/
theorem gridLambda_endpoint_symm :
    (∑' n : ℕ, gridCoeffP P_I P_J C (P_I.n - 1) P_J.n n *
        (P_I.pts (Fin.last P_I.n) - P_I.pts ⟨P_I.n - 1, by have := P_I.hn; omega⟩) ^ n) =
    (∑' n : ℕ, gridCoeffQ P_I P_J C P_I.n (P_J.n - 1) n *
        (P_J.pts (Fin.last P_J.n) - P_J.pts ⟨P_J.n - 1, by have := P_J.hn; omega⟩) ^ n) := by
  let iLast : Fin P_I.n := ⟨P_I.n - 1, by have := P_I.hn; omega⟩
  let jLast : Fin P_J.n := ⟨P_J.n - 1, by have := P_J.hn; omega⟩
  have hc := hasSum_gridCell_edges P_I P_J C iLast jLast
    (gridCoeffP_zero_eq_gridCoeffQ_zero P_I P_J C iLast jLast)
  have htop := (hc.1 (P_I.pts iLast.succ) ⟨P_I.pts_castSucc_le_succ iLast, le_rfl⟩).tsum_eq
  have hright := (hc.2 (P_J.pts jLast.succ) ⟨P_J.pts_castSucc_le_succ jLast, le_rfl⟩).tsum_eq
  have hi_succ : iLast.succ = Fin.last P_I.n := by ext; simp [iLast]; have := P_I.hn; omega
  have hj_succ : jLast.succ = Fin.last P_J.n := by ext; simp [jLast]; have := P_J.hn; omega
  have hi_add : iLast.1 + 1 = P_I.n := by simp [iLast]; have := P_I.hn; omega
  have hj_add : jLast.1 + 1 = P_J.n := by simp [jLast]; have := P_J.hn; omega
  rw [hi_succ, hj_succ, hj_add] at htop
  rw [hi_succ, hj_succ, hi_add] at hright
  exact htop.trans hright.symm

section VolterraSol

variable {k : ℝ × ℝ → ℝ}
variable (hk : ContinuousOn k (Icc u u' ×ˢ Icc v v'))
variable (hbot : ∀ s ∈ Icc u u', k (s, v) = 1)
variable (hleft : ∀ t ∈ Icc v v', k (u, t) = 1)
variable (hcell : ∀ (i : Fin P_I.n) (j : Fin P_J.n),
  ∀ s ∈ Icc (P_I.pts i.castSucc) (P_I.pts i.succ),
  ∀ t ∈ Icc (P_J.pts j.castSucc) (P_J.pts j.succ),
    k (s, t) = k (s, P_J.pts j.castSucc) + k (P_I.pts i.castSucc, t) -
      k (P_I.pts i.castSucc, P_J.pts j.castSucc) +
      C i j * ∫ r in P_I.pts i.castSucc..s, ∫ w in P_J.pts j.castSucc..t, k (r, w))

include hk hbot hleft hcell in
private lemma hasSum_gridCoeff_eq_aux :
    ∀ m : ℕ,
      (∀ (i : Fin P_I.n) (j : Fin (P_J.n + 1)), i.1 + j.1 = m →
        ∀ s ∈ Icc (P_I.pts i.castSucc) (P_I.pts i.succ),
          HasSum (fun n : ℕ ↦ gridCoeffP P_I P_J C i.1 j.1 n * (s - P_I.pts i.castSucc) ^ n)
            (k (s, P_J.pts j))) ∧
      (∀ (i : Fin (P_I.n + 1)) (j : Fin P_J.n), i.1 + j.1 = m →
        ∀ t ∈ Icc (P_J.pts j.castSucc) (P_J.pts j.succ),
          HasSum (fun n : ℕ ↦ gridCoeffQ P_I P_J C i.1 j.1 n * (t - P_J.pts j.castSucc) ^ n)
            (k (P_I.pts i, t))) := by
  have hcell_step : ∀ (a : Fin P_I.n) (b : Fin P_J.n),
      (∀ s ∈ Icc (P_I.pts a.castSucc) (P_I.pts a.succ),
        HasSum (fun n ↦ gridCoeffP P_I P_J C a.1 b.1 n * (s - P_I.pts a.castSucc) ^ n)
          (k (s, P_J.pts b.castSucc))) →
      (∀ t ∈ Icc (P_J.pts b.castSucc) (P_J.pts b.succ),
        HasSum (fun n ↦ gridCoeffQ P_I P_J C a.1 b.1 n * (t - P_J.pts b.castSucc) ^ n)
          (k (P_I.pts a.castSucc, t))) →
      (∀ s ∈ Icc (P_I.pts a.castSucc) (P_I.pts a.succ),
        HasSum (fun n ↦ gridCoeffP P_I P_J C a.1 (b.1 + 1) n * (s - P_I.pts a.castSucc) ^ n)
          (k (s, P_J.pts b.succ))) ∧
      (∀ t ∈ Icc (P_J.pts b.castSucc) (P_J.pts b.succ),
        HasSum (fun n ↦ gridCoeffQ P_I P_J C (a.1 + 1) b.1 n * (t - P_J.pts b.castSucc) ^ n)
          (k (P_I.pts a.succ, t))) := by
    intro a b hbot_eq hleft_eq
    obtain ⟨rp, hrp, hp⟩ := exists_isWeightedBounded_gridCoeffP P_I P_J C a b.castSucc
    obtain ⟨rq, hrq, hq⟩ := exists_isWeightedBounded_gridCoeffQ P_I P_J C a.castSucc b
    simp only [Fin.val_castSucc] at hp hq
    have hσ : ContDiffOn ℝ 1 (fun r ↦ k (r, P_J.pts b.castSucc))
        (Icc (P_I.pts a.castSucc) (P_I.pts a.succ)) :=
      (contDiffOn_one_tsum_pow hrp hp _ _).congr fun r hr ↦ (hbot_eq r hr).tsum_eq.symm
    have hτ : ContDiffOn ℝ 1 (fun r ↦ k (P_I.pts a.castSucc, r))
        (Icc (P_J.pts b.castSucc) (P_J.pts b.succ)) :=
      (contDiffOn_one_tsum_pow hrq hq _ _).congr fun r hr ↦ (hleft_eq r hr).tsum_eq.symm
    have hk_cell : ContinuousOn k
        (Icc (P_I.pts a.castSucc) (P_I.pts a.succ) ×ˢ Icc (P_J.pts b.castSucc) (P_J.pts b.succ)) :=
      hk.mono (Set.prod_mono
        (Icc_subset_Icc (P_I.pts_mem_Icc a.castSucc).1 (P_I.pts_mem_Icc a.succ).2)
        (Icc_subset_Icc (P_J.pts_mem_Icc b.castSucc).1 (P_J.pts_mem_Icc b.succ).2))
    have hsol := goursat_eq_riemannSol_of_integral_eq
      (P_I.pts_castSucc_le_succ a) (P_J.pts_castSucc_le_succ b) hσ hτ rfl hk_cell (hcell a b)
    refine ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hsol s hs (P_J.pts b.succ) ⟨P_J.pts_castSucc_le_succ b, le_rfl⟩, gridCoeffP_succ_right]
      exact hasSum_goursatTopCoeff (P_I.pts_castSucc_le_succ a) (P_J.pts_castSucc_le_succ b)
        hσ hτ rfl (summable_pow_of_isWeightedBounded hrp hp _)
        (summable_pow_of_isWeightedBounded hrq hq _) hbot_eq hleft_eq hs
    · rw [hsol (P_I.pts a.succ) ⟨P_I.pts_castSucc_le_succ a, le_rfl⟩ t ht, gridCoeffQ_succ_left]
      exact hasSum_goursatRightCoeff (P_I.pts_castSucc_le_succ a) (P_J.pts_castSucc_le_succ b)
        hσ hτ rfl (summable_pow_of_isWeightedBounded hrp hp _)
        (summable_pow_of_isWeightedBounded hrq hq _) hbot_eq hleft_eq ht
  intro m; induction m with
  | zero =>
    refine ⟨fun i j hij s hs ↦ ?_, fun i j hij t ht ↦ ?_⟩
    · have hj0 : j = 0 := Fin.ext (by change j.1 = 0; omega)
      subst hj0
      rw [Fin.val_zero, gridCoeffP_zero_right, P_J.pts_zero,
        hbot s ⟨(P_I.pts_mem_Icc i.castSucc).1.trans hs.1, hs.2.trans (P_I.pts_mem_Icc i.succ).2⟩]
      exact hasSum_unitSeq_pow _
    · have hi0 : i = 0 := Fin.ext (by change i.1 = 0; omega)
      subst hi0
      rw [Fin.val_zero, gridCoeffQ_zero_left, P_I.pts_zero,
        hleft t ⟨(P_J.pts_mem_Icc j.castSucc).1.trans ht.1, ht.2.trans (P_J.pts_mem_Icc j.succ).2⟩]
      exact hasSum_unitSeq_pow _
  | succ m ih =>
    refine ⟨fun i j hij s hs ↦ ?_, fun i j hij t ht ↦ ?_⟩
    · cases hj : j.1 with
      | zero =>
        have hj0 : j = 0 := Fin.ext hj; subst hj0
        rw [gridCoeffP_zero_right, P_J.pts_zero,
          hbot s ⟨(P_I.pts_mem_Icc i.castSucc).1.trans hs.1, hs.2.trans (P_I.pts_mem_Icc i.succ).2⟩]
        exact hasSum_unitSeq_pow _
      | succ j' =>
        let j₀ : Fin P_J.n := ⟨j', by omega⟩
        rw [show j = j₀.succ from Fin.ext (by simp [j₀, hj])]
        exact (hcell_step i j₀ (ih.1 i j₀.castSucc (by simp [j₀]; omega))
          (ih.2 i.castSucc j₀ (by simp [j₀]; omega))).1 s hs
    · cases hi : i.1 with
      | zero =>
        have hi0 : i = 0 := Fin.ext hi; subst hi0
        rw [gridCoeffQ_zero_left, P_I.pts_zero,
          hleft t ⟨(P_J.pts_mem_Icc j.castSucc).1.trans ht.1,
            ht.2.trans (P_J.pts_mem_Icc j.succ).2⟩]
        exact hasSum_unitSeq_pow _
      | succ i' =>
        let i₀ : Fin P_I.n := ⟨i', by omega⟩
        rw [show i = i₀.succ from Fin.ext (by simp [i₀, hi])]
        exact (hcell_step i₀ j (ih.1 i₀ j.castSucc (by simp [i₀]; omega))
          (ih.2 i₀.castSucc j (by simp [i₀]; omega))).2 t ht

include hk hbot hleft hcell in
/-- Exact horizontal-edge power-series identity for any continuous solution `k` of the
piecewise-constant Volterra Goursat equation on the grid. -/
theorem hasSum_gridCoeffP_eq (i : Fin P_I.n) (j : Fin (P_J.n + 1)) {s : ℝ}
    (hs : s ∈ Icc (P_I.pts i.castSucc) (P_I.pts i.succ)) :
    HasSum (fun n : ℕ ↦ gridCoeffP P_I P_J C i.1 j.1 n * (s - P_I.pts i.castSucc) ^ n)
      (k (s, P_J.pts j)) :=
  (hasSum_gridCoeff_eq_aux P_I P_J C hk hbot hleft hcell (i.1 + j.1)).1 i j rfl s hs

include hk hbot hleft hcell in
/-- Exact vertical-edge power-series identity for any continuous solution `k` of the
piecewise-constant Volterra Goursat equation on the grid. -/
theorem hasSum_gridCoeffQ_eq (i : Fin (P_I.n + 1)) (j : Fin P_J.n) {t : ℝ}
    (ht : t ∈ Icc (P_J.pts j.castSucc) (P_J.pts j.succ)) :
    HasSum (fun n : ℕ ↦ gridCoeffQ P_I P_J C i.1 j.1 n * (t - P_J.pts j.castSucc) ^ n)
      (k (P_I.pts i, t)) :=
  (hasSum_gridCoeff_eq_aux P_I P_J C hk hbot hleft hcell (i.1 + j.1)).2 i j rfl t ht

include hk hbot hleft hcell in
/-- Remark 3.3 (terminal value): both final boundary power series evaluate to $k(u', v')$. -/
theorem gridLambda_endpoint_eq_sol :
    (∑' n : ℕ, gridCoeffP P_I P_J C (P_I.n - 1) P_J.n n *
        (P_I.pts (Fin.last P_I.n) - P_I.pts ⟨P_I.n - 1, by have := P_I.hn; omega⟩) ^ n) =
      k (u', v') ∧
    (∑' n : ℕ, gridCoeffQ P_I P_J C P_I.n (P_J.n - 1) n *
        (P_J.pts (Fin.last P_J.n) - P_J.pts ⟨P_J.n - 1, by have := P_J.hn; omega⟩) ^ n) =
      k (u', v') := by
  let iLast : Fin P_I.n := ⟨P_I.n - 1, by have := P_I.hn; omega⟩
  have hi_succ : iLast.succ = Fin.last P_I.n := by ext; simp [iLast]; have := P_I.hn; omega
  have hp := (hasSum_gridCoeffP_eq P_I P_J C hk hbot hleft hcell iLast (Fin.last P_J.n)
    (s := P_I.pts (Fin.last P_I.n))
    ⟨by rw [← hi_succ]; exact P_I.pts_castSucc_le_succ iLast, by rw [← hi_succ]⟩).tsum_eq
  rw [P_I.pts_last, P_J.pts_last] at hp
  exact ⟨by simpa [iLast, P_I.pts_last] using hp,
    by rw [← gridLambda_endpoint_symm]; simpa [iLast, P_I.pts_last] using hp⟩

end VolterraSol

end GridSolution

end Papers.arxiv_2502_08470
