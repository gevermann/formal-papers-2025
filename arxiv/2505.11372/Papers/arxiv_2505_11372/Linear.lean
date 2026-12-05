module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyad AlSharawi, Jose S. Cánovas,
   "Increasing delay as a strategy to prove stability", arXiv:2505.11372v2,
   https://arxiv.org/abs/2505.11372, DOI: https://doi.org/10.1080/10236198.2025.2508263.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.DelayExpansion
public import PaperLib.Dynamics.DifferenceEquation.MixedMonotoneDelay

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Linear Delay Expansion, Spectral Stability, and Equilibria (`arXiv:2505.11372v2`, Section 3)

This module formalizes Section 3 of Ziyad AlSharawi and Jose S. Cánovas,
*Increasing delay as a strategy to prove stability* (`arXiv:2505.11372v2`), in Lean under standard
Lean axioms on top of `Dynamics.linearDelayOp`, `Dynamics.delayCompanion`,
`Dynamics.delayExpandCoeffs`, `Dynamics.delayExpandCompanion`, `Dynamics.delayCharPoly`,
`Dynamics.delayAuxPoly`, `Polynomial.l1Norm`, and `Dynamics.l1Norm`.

## Main declarations

- **Linear delay expansion and leading-zero invariance**:
  `Papers.«arxiv-2505.11372».linearDelay_one_step_eq`,
  `Papers.«arxiv-2505.11372».linearDelay_m_step_eq`,
  `Papers.«arxiv-2505.11372».delayExpandCoeffs_of_leading_zeros`,
  `Papers.«arxiv-2505.11372».delayExpandPadded_linearDelayOp_of_leading_zeros`,
  `Papers.«arxiv-2505.11372».exists_delayExpandPadded_ne_of_leading_zeros_succ`.
- **Scalar global attractivity, Schur stability, and spectral factorization**:
  `Papers.«arxiv-2505.11372».IsLinearZeroGloballyAttracting`,
  `Papers.«arxiv-2505.11372».IsLinearExpandedZeroGloballyAttracting`,
  `Papers.«arxiv-2505.11372».isLinearZeroGloballyAttracting_tfae`,
  `Papers.«arxiv-2505.11372».isLinearExpandedZeroGloballyAttracting_tfae`,
  `Papers.«arxiv-2505.11372».delayCharPoly_one_eq`,
  `Papers.«arxiv-2505.11372».complexifiedSpectrum_delayExpandCompanion_one`,
  `Papers.«arxiv-2505.11372».trace_delayCompanion`,
  `Papers.«arxiv-2505.11372».trace_delayExpandCompanion_one`,
  `Papers.«arxiv-2505.11372».delayCharPoly_eq_mul_delayAuxPoly`,
  `Papers.«arxiv-2505.11372».complexifiedSpectrum_delayExpandCompanion`,
  `Papers.«arxiv-2505.11372».linear_zero_globallyAttracting_of_expanded`,
  `Papers.«arxiv-2505.11372».expanded_zero_globallyAttracting_of_auxPoly`,
  `Papers.«arxiv-2505.11372».linear_zero_globallyAttracting_iff_exists_polyL1Norm_lt_two`,
  `Papers.«arxiv-2505.11372».linear_zero_globallyAttracting_iff_exists_l1Norm_lt_one`.

## Source correspondence

- Equations (3.1)–(3.5), Lemma 3.1, and Remark 3.1: `linearDelay_one_step_eq`,
  `linearDelay_m_step_eq`, `delayExpandCoeffs_of_leading_zeros`,
  `delayExpandPadded_linearDelayOp_of_leading_zeros`,
  `exists_delayExpandPadded_ne_of_leading_zeros_succ`.
- Subsection 3.1 (Proposition 3.2, Example 3.3, Lemma 3.4, Tables 1–2, Theorems 3.5–3.6, Figure 1,
  necessary root conditions):
  `complexifiedSpectrum_delayExpandCompanion_one`, `delayCharPoly_eq_mul_delayAuxPoly`,
  `easyExampleCoeffs`, `table1_coeffs_and_polyL1Norm`, `table2_delayAuxPoly`,
  `linear_zero_globallyAttracting_of_expanded`, `expanded_zero_globallyAttracting_of_auxPoly`,
  `linear_zero_globallyAttracting_iff_exists_polyL1Norm_lt_two`,
  `linearTwoByTwo_l1Norm_real_eigs`, `linearTwoByTwo_l1Norm_complex_eigs`,
  `hasRootsInUnitDisk_necessary_conditions`.
- Subsection 3.2 (Theorem 3.7, Example 3.8):
  `linearRowSum`, `linearLeadingCumSum`, `delayExpand_linearDelayOp_ones_succ`,
  `isScalarFixedPt_linearDelay_of_rowSum_eq_one`,
  `isScalarFixedPt_linearDelay_of_leadingCumSum_eq_neg_one`, `ex37Coeffs`.
-/

@[expose] public section

namespace Dynamics
export PaperLib.Dynamics (l1Norm l1Norm_def)
end Dynamics

open Filter Polynomial
open scoped Topology Matrix

namespace Papers.arxiv_2505_11372

/-! ### 1. Linear Delay Expansion and Leading-Zero Invariance -/

section LinearExpansionFormulae

/-- One-step expansion formula for the linear delay operator:
$F_1(u) = a_0 a_k u_k + \sum_{j=0}^{k-1} (a_0 a_j + a_{j+1}) u_j$. -/
theorem linearDelay_one_step_eq {k : ℕ} (a u : Fin (k + 1) → ℝ) :
    Dynamics.delayExpand (Dynamics.linearDelayOp a) 1 u =
      a 0 * a (Fin.last k) * u (Fin.last k) +
        ∑ j : Fin k, (a 0 * a j.castSucc + a j.succ) * u j.castSucc := by
  rw [Dynamics.delayExpand_linearDelayOp, Dynamics.linearDelayOp_apply, Fin.sum_univ_castSucc,
    Dynamics.delayExpandCoeffs_succ_last, Dynamics.delayExpandCoeffs_zero, add_comm]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Dynamics.delayExpandCoeffs_succ_castSucc, Dynamics.delayExpandCoeffs_zero,
      mul_comm (a j.castSucc) (a 0)]

/-- Iterated linear delay expansion and companion-transpose recurrence:
1. $F_m = \mathrm{linearDelayOp}(b_m)$ where $b_m = (J_0^\top)^m a$.
2. $b_0 = a$.
3. $b_{m+1, j} = b_{0, j} b_{m, 0} + b_{m, j+1}$ for $j < k$ and
   $b_{m+1, k} = b_{m, 0} b_{0, k}$. -/
theorem linearDelay_m_step_eq {k : ℕ} (a : Fin (k + 1) → ℝ) (m : ℕ) :
    Dynamics.delayExpand (Dynamics.linearDelayOp a) m =
        Dynamics.linearDelayOp (Dynamics.delayExpandCoeffs a m) ∧
      Dynamics.delayExpandCoeffs a 0 = a ∧
      (∀ j : Fin k,
        Dynamics.delayExpandCoeffs a (m + 1) j.castSucc =
          Dynamics.delayExpandCoeffs a 0 j.castSucc * Dynamics.delayExpandCoeffs a m 0 +
            Dynamics.delayExpandCoeffs a m j.succ) ∧
      Dynamics.delayExpandCoeffs a (m + 1) (Fin.last k) =
        Dynamics.delayExpandCoeffs a m 0 * Dynamics.delayExpandCoeffs a 0 (Fin.last k) := by
  refine ⟨Dynamics.delayExpand_linearDelayOp a m, Dynamics.delayExpandCoeffs_zero a,
    fun j ↦ ?_, ?_⟩
  · rw [Dynamics.delayExpandCoeffs_succ_castSucc, Dynamics.delayExpandCoeffs_zero]
  · rw [Dynamics.delayExpandCoeffs_succ_last, Dynamics.delayExpandCoeffs_zero, mul_comm]

/-- If the first $r$ coefficients $a_0, \dots, a_{r-1}$ vanish ($r \le k$), then for every
$m \le r$, `delayExpandCoeffs a m` shifts $a$ left by $m$ and pads the trailing entries with zero.
-/
theorem delayExpandCoeffs_of_leading_zeros {k r : ℕ} {a : Fin (k + 1) → ℝ} (hr : r ≤ k)
    (hzero : ∀ j : Fin (k + 1), j.1 < r → a j = 0) :
    ∀ {m : ℕ}, m ≤ r → ∀ j : Fin (k + 1),
      Dynamics.delayExpandCoeffs a m j =
        if h : m + j.1 ≤ k then a ⟨m + j.1, Nat.lt_succ_of_le h⟩ else 0 := by
  intro m hm
  induction m with
  | zero =>
    intro j
    split_ifs with hj
    · simp only [Dynamics.delayExpandCoeffs_zero, Nat.zero_add, Fin.eta]
    · exfalso; apply hj; omega
  | succ m ih =>
    intro j
    have hm_lt : m < r := Nat.lt_of_succ_le hm
    have ih' := ih (Nat.le_of_lt hm_lt)
    have hbm0 : Dynamics.delayExpandCoeffs a m 0 = 0 := by
      have hm_le : m + (0 : Fin (k + 1)).1 ≤ k := by
        simp only [Fin.val_zero, Nat.add_zero]
        exact hm_lt.le.trans hr
      rw [ih' 0]
      simp only [hm_le, ↓reduceDIte]
      exact hzero _ (by simpa using hm_lt)
    cases j using Fin.lastCases with
    | last =>
      rw [Dynamics.delayExpandCoeffs_succ_last, hbm0, mul_zero]
      split_ifs with h
      · exfalso; simp only [Fin.val_last] at h; omega
      · rfl
    | cast p =>
      rw [Dynamics.delayExpandCoeffs_succ_castSucc, hbm0, mul_zero, zero_add, ih' p.succ]
      have hsum : m + 1 + p.castSucc.1 = m + p.succ.1 := by
        simp only [Fin.val_castSucc, Fin.val_succ]; omega
      simp_rw [hsum]

/-- At $m \le r$, the leading entry `delayExpandCoeffs a m 0` recovers $a_m$ when $a_0 = \dots =
a_{r-1} = 0$ ($r \le k$). -/
theorem delayExpandCoeffs_zero_of_leading_zeros {k r : ℕ} {a : Fin (k + 1) → ℝ} (hr : r ≤ k)
    (hzero : ∀ j : Fin (k + 1), j.1 < r → a j = 0) {m : ℕ} (hm : m ≤ r) :
    Dynamics.delayExpandCoeffs a m 0 = a ⟨m, Nat.lt_succ_of_le (hm.trans hr)⟩ := by
  have hm_le : m + (0 : Fin (k + 1)).1 ≤ k := by
    simp only [Fin.val_zero, Nat.add_zero]
    exact hm.trans hr
  rw [delayExpandCoeffs_of_leading_zeros hr hzero hm 0]
  simp only [hm_le, ↓reduceDIte]
  rfl

/-- Recurrence invariance under leading zeros: if $a_0 = \dots = a_{r-1} = 0$ ($r \le k$), then
for all $m \le r$, the padded expanded operator `delayExpandPadded (linearDelayOp a) m` depends only
on the first $k + 1$ arguments and equals `linearDelayOp a` evaluated on them. -/
theorem delayExpandPadded_linearDelayOp_of_leading_zeros {k r : ℕ} {a : Fin (k + 1) → ℝ}
    (hr : r ≤ k) (hzero : ∀ j : Fin (k + 1), j.1 < r → a j = 0) {m : ℕ} (hm : m ≤ r)
    (u : Fin (k + 1 + m) → ℝ) :
    Dynamics.delayExpandPadded (Dynamics.linearDelayOp a) m u =
      Dynamics.linearDelayOp a (fun j : Fin (k + 1) ↦ u ⟨j.1, by omega⟩) := by
  rw [Dynamics.delayExpandPadded_apply, Dynamics.delayExpand_linearDelayOp,
    Dynamics.linearDelayOp_apply, Dynamics.linearDelayOp_apply]
  have hb := delayExpandCoeffs_of_leading_zeros hr hzero hm
  have h1 :
      (∑ j : Fin (k + 1), Dynamics.delayExpandCoeffs a m j * u ⟨m + j.1, by omega⟩) =
        ∑ j : Fin (k + 1),
          if h : m + j.1 ≤ k then a ⟨m + j.1, Nat.lt_succ_of_le h⟩ * u ⟨m + j.1, by omega⟩
          else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hb j]
    split_ifs <;> simp
  rw [h1]
  have hsplit :
      (∑ l : Fin (k + 1), a l * u ⟨l.1, by omega⟩) =
        (∑ l : Fin (k + 1), if l.1 < m then a l * u ⟨l.1, by omega⟩ else 0) +
          ∑ l : Fin (k + 1), if m ≤ l.1 then a l * u ⟨l.1, by omega⟩ else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hlm : l.1 < m <;> simp [hlm, Nat.not_lt.mp]
  have hzero_head :
      (∑ l : Fin (k + 1), if l.1 < m then a l * u ⟨l.1, by omega⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by
      split_ifs with hl
      · rw [hzero l (hl.trans_le hm), zero_mul]
      · rfl
  rw [hsplit, hzero_head, zero_add]
  refine Finset.sum_bij
    (fun j _ ↦ (⟨(j.1 + m) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro j₁ _ j₂ _ heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    ext
    have hmod1 : (j₁.1 + m) % (k + 1) =
        if j₁.1 + m < k + 1 then j₁.1 + m else j₁.1 + m - (k + 1) := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hmod2 : (j₂.1 + m) % (k + 1) =
        if j₂.1 + m < k + 1 then j₂.1 + m else j₂.1 + m - (k + 1) := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod1, hmod2] at hval
    split_ifs at hval <;> omega
  · intro l _
    by_cases hl : m ≤ l.1
    · refine ⟨⟨l.1 - m, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only
      rw [show l.1 - m + m = l.1 by omega, Nat.mod_eq_of_lt l.isLt]
    · refine ⟨⟨l.1 + (k + 1 - m), by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only
      have heq : l.1 + (k + 1 - m) + m = (k + 1) + l.1 := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt l.isLt]
  · intro j _
    by_cases hj : m + j.1 ≤ k
    · have hm_le : m ≤ (j.1 + m) % (k + 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp only [hj, ↓reduceDIte, hm_le, ↓reduceIte]
      have hidx1 : (⟨m + j.1, Nat.lt_succ_of_le hj⟩ : Fin (k + 1)) =
          ⟨(j.1 + m) % (k + 1), Nat.mod_lt _ (by omega)⟩ := by
        ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hidx2 : (⟨m + j.1, by omega⟩ : Fin (k + 1 + m)) =
          ⟨(j.1 + m) % (k + 1),
            Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ := by
        ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hidx1, hidx2]
    · have hlt : (j.1 + m) % (k + 1) < m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [hj, ↓reduceDIte, Nat.not_le_of_lt hlt, ↓reduceIte]

/-- Non-trivial change at step $r + 1$: whenever $r \le k$ and $a_r \neq 0$,
`delayExpandPadded (linearDelayOp a) (r + 1)` genuinely differs from `linearDelayOp a`
(evaluated on `u` restricted to the first $k + 1$ entries). -/
theorem exists_delayExpandPadded_ne_of_leading_zeros_succ {k r : ℕ} {a : Fin (k + 1) → ℝ}
    (hr : r ≤ k) (har : a ⟨r, Nat.lt_succ_of_le hr⟩ ≠ 0) :
    ∃ u : Fin (k + 1 + (r + 1)) → ℝ,
      Dynamics.delayExpandPadded (Dynamics.linearDelayOp a) (r + 1) u ≠
        Dynamics.linearDelayOp a (fun j : Fin (k + 1) ↦ u ⟨j.1, by omega⟩) := by
  let idx : Fin (k + 1 + (r + 1)) := ⟨r, by omega⟩
  let u0 : Fin (k + 1 + (r + 1)) → ℝ := Pi.single idx 1
  refine ⟨u0, ?_⟩
  have hlhs :
      Dynamics.delayExpandPadded (Dynamics.linearDelayOp a) (r + 1) u0 = 0 := by
    rw [Dynamics.delayExpandPadded_apply, Dynamics.delayExpand_linearDelayOp,
      Dynamics.linearDelayOp_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (⟨r + 1 + j.1, by omega⟩ : Fin (k + 1 + (r + 1))) ≠ idx := by
      intro heq
      have := congrArg Fin.val heq
      dsimp only [idx] at this
      omega
    simp [u0, hne]
  have hrhs :
      Dynamics.linearDelayOp a (fun j : Fin (k + 1) ↦ u0 ⟨j.1, by omega⟩) =
        a ⟨r, Nat.lt_succ_of_le hr⟩ := by
    rw [Dynamics.linearDelayOp_apply,
      Fintype.sum_eq_single (⟨r, Nat.lt_succ_of_le hr⟩ : Fin (k + 1))]
    · have heq : (⟨r, by omega⟩ : Fin (k + 1 + (r + 1))) = idx := rfl
      simp [u0, heq]
    · intro j hj
      have hne : (⟨j.1, by omega⟩ : Fin (k + 1 + (r + 1))) ≠ idx := by
        intro heq
        apply hj
        have hv : j.1 = r := congrArg Fin.val heq
        exact Fin.ext hv
      simp [u0, hne]
  rw [hlhs, hrhs]
  exact har.symm

end LinearExpansionFormulae

/-! ### 2. Global Attractivity Equivalence, Companion Spectra, and Main Stability Theorems -/

section LinearStabilityTheory

/-- The zero equilibrium of the linear delay difference equation
$x_{n+1} = \sum_{j=0}^k a_j x_{n-j}$ is globally attracting if every scalar lag solution converges
to $0$. -/
def IsLinearZeroGloballyAttracting {k : ℕ} (a : Fin (k + 1) → ℝ) : Prop :=
  ∀ x : ℕ → ℝ, Dynamics.IsLagDelaySolution (Dynamics.linearDelayOp a) x →
    Filter.Tendsto x Filter.atTop (𝓝 0)

/-- The zero equilibrium of the $m$-step expanded linear delay system is globally attracting if
every scalar lag solution of `delayExpandPadded (linearDelayOp a) m` converges to $0$. -/
def IsLinearExpandedZeroGloballyAttracting {k : ℕ} (a : Fin (k + 1) → ℝ) (m : ℕ) : Prop :=
  ∀ z : ℕ → ℝ,
    Dynamics.IsLagDelaySolution (Dynamics.delayExpandPadded (Dynamics.linearDelayOp a) m) z →
      Filter.Tendsto z Filter.atTop (𝓝 0)

private noncomputable def paddedCoeffs {k : ℕ} (a : Fin (k + 1) → ℝ) (m : ℕ) :
    Fin (k + m + 1) → ℝ :=
  fun idx ↦ if h : m ≤ idx.1 then Dynamics.delayExpandCoeffs a m ⟨idx.1 - m, by omega⟩ else 0

private lemma delayExpandPadded_linearDelayOp_eq_linearDelayOp {k : ℕ} (a : Fin (k + 1) → ℝ)
    (m : ℕ) (u : Fin (k + 1 + m) → ℝ) :
    Dynamics.delayExpandPadded (Dynamics.linearDelayOp a) m u =
      Dynamics.linearDelayOp (paddedCoeffs a m) (u ∘ Fin.cast (Nat.add_right_comm k m 1)) := by
  rw [Dynamics.delayExpandPadded_apply, Dynamics.delayExpand_linearDelayOp,
    Dynamics.linearDelayOp_apply, Dynamics.linearDelayOp_apply]
  let e : Fin m ⊕ Fin (k + 1) ≃ Fin (k + m + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  symm
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  have hleft :
      (∑ i : Fin m,
        paddedCoeffs a m (e (Sum.inl i)) *
          (u ∘ Fin.cast (Nat.add_right_comm k m 1)) (e (Sum.inl i))) = 0 :=
    Fintype.sum_eq_zero _ fun i ↦ by
      have hlt : ¬ m ≤ (e (Sum.inl i)).1 := by
        have hv : (e (Sum.inl i)).1 = i.1 := by simp [e]
        rw [hv]
        exact Nat.not_le_of_lt i.isLt
      simp [paddedCoeffs, hlt]
  have hright :
      (∑ j : Fin (k + 1),
        paddedCoeffs a m (e (Sum.inr j)) *
          (u ∘ Fin.cast (Nat.add_right_comm k m 1)) (e (Sum.inr j))) =
        ∑ j : Fin (k + 1), Dynamics.delayExpandCoeffs a m j * u ⟨m + j.1, by omega⟩ :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hval : (e (Sum.inr j)).1 = m + j.1 := by
        simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right,
          Fin.val_natAdd]
      have hge : m ≤ (e (Sum.inr j)).1 := by rw [hval]; exact Nat.le_add_right m j.1
      have hidx : (⟨(e (Sum.inr j)).1 - m, by omega⟩ : Fin (k + 1)) = j := by
        ext; simp [hval]
      have hidxu :
          Fin.cast (Nat.add_right_comm k m 1) (e (Sum.inr j)) = ⟨m + j.1, by omega⟩ := by
        ext; simp [hval]
      simp [paddedCoeffs, hge, hidx, hidxu]
  rw [hleft, zero_add, hright]

private lemma delayCompanion_paddedCoeffs_submatrix {k : ℕ} (a : Fin (k + 1) → ℝ) (m : ℕ) :
    (Dynamics.delayCompanion (paddedCoeffs a m)).submatrix
        (finCongr (Nat.add_right_comm k 1 m)) (finCongr (Nat.add_right_comm k 1 m)) =
      Dynamics.delayExpandCompanion (Dynamics.delayExpandCoeffs a m) m := by
  ext i j
  simp only [Matrix.submatrix_apply, Dynamics.delayExpandCompanion_def,
    Dynamics.delayCompanion_apply, finCongr_apply, Fin.val_cast, paddedCoeffs]

private lemma isLagDelaySolution_delayExpandPadded_iff {k : ℕ} (a : Fin (k + 1) → ℝ) (m : ℕ)
    (z : ℕ → ℝ) :
    Dynamics.IsLagDelaySolution (Dynamics.delayExpandPadded (Dynamics.linearDelayOp a) m) z ↔
      Dynamics.IsLagDelaySolution (Dynamics.linearDelayOp (paddedCoeffs a m)) z := by
  simp only [Dynamics.isLagDelaySolution_iff, delayExpandPadded_linearDelayOp_eq_linearDelayOp]
  refine forall_congr' fun n ↦ ?_
  have hidx : n + (k + 1 + m) = n + (k + m + 1) := by omega
  rw [hidx]
  refine iff_of_eq (congrArg
    (fun v ↦ z (n + (k + m + 1)) = Dynamics.linearDelayOp (paddedCoeffs a m) v) ?_)
  ext i
  simp only [Function.comp_apply, Fin.val_cast]
  congr 1
  omega

private lemma tendsto_zero_mulVec_of_isSchurStable {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSchurStable) (u : Fin n → ℝ) :
    Tendsto (fun t : ℕ ↦ (M ^ t) *ᵥ u) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℕ ↦ M ^ t) atTop (𝓝 0) := Matrix.isSchurStable_iff.mp hM
  have hcont : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A *ᵥ u) := by
    refine continuous_pi fun i ↦ ?_
    have hentry (j : Fin n) : Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j :=
      (continuous_apply j).comp (continuous_apply i)
    change Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ ∑ j : Fin n, A i j * u j
    exact continuous_finsetSum Finset.univ fun j _ ↦ (hentry j).mul continuous_const
  have h := (hcont.tendsto 0).comp hlim
  rwa [Matrix.zero_mulVec] at h

private lemma isDiscreteGloballyAsymptoticallyStableIn_delayStepMap_of_isSchurStable {k : ℕ}
    {a : Fin (k + 1) → ℝ} (hJ : (Dynamics.delayCompanion a).IsSchurStable) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
      (Dynamics.delayStepMap (Dynamics.linearDelayOp a)) Set.univ 0 := by
  let J := Dynamics.delayCompanion a
  have hJ_lim : Tendsto (fun t : ℕ ↦ J ^ t) atTop (𝓝 0) := Matrix.isSchurStable_iff.mp hJ
  let r : ℕ → ℝ := fun t ↦ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), |(J ^ t) i j|
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have hcont : Continuous (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ ↦
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), |M i j|) := by fun_prop
    simpa [r, Function.comp_def] using (hcont.tendsto 0).comp hJ_lim
  obtain ⟨B, hB⟩ := hr_lim.isBoundedUnder_le.bddAbove_range
  let K : ℝ := max B 0 + 1
  have hK_pos : 0 < K := by positivity
  have hr_le : ∀ t : ℕ, r t ≤ K := fun t ↦
    (hB ⟨t, rfl⟩).trans ((le_max_left B 0).trans (le_add_of_nonneg_right zero_le_one))
  have hnorm_bound : ∀ (u : Fin (k + 1) → ℝ) (t : ℕ),
      ‖(Dynamics.delayStepMap (Dynamics.linearDelayOp a))^[t] u‖ ≤ K * ‖u‖ := by
    intro u t
    rw [Dynamics.iterate_delayStepMap_linearDelayOp]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK_pos.le (norm_nonneg u))).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    have hrow_le : ∑ j : Fin (k + 1), |(J ^ t) i j| ≤ r t :=
      Finset.single_le_sum (f := fun p : Fin (k + 1) ↦ ∑ j : Fin (k + 1), |(J ^ t) p j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    calc |((J ^ t) *ᵥ u) i|
        = |∑ j : Fin (k + 1), (J ^ t) i j * u j| := rfl
      _ ≤ ∑ j : Fin (k + 1), |(J ^ t) i j * u j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin (k + 1), |(J ^ t) i j| * |u j| :=
          Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin (k + 1), |(J ^ t) i j| * ‖u‖ := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm u j
      _ = (∑ j : Fin (k + 1), |(J ^ t) i j|) * ‖u‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ r t * ‖u‖ := mul_le_mul_of_nonneg_right hrow_le (norm_nonneg u)
      _ ≤ K * ‖u‖ := mul_le_mul_of_nonneg_right (hr_le t) (norm_nonneg u)
  rw [Dynamics.isDiscreteGloballyAsymptoticallyStableIn_iff_norm]
  refine ⟨fun ε hε ↦ ⟨ε / K, div_pos hε hK_pos, fun u _ hu t ↦ ?_⟩, fun u _ ↦ ?_⟩
  · rw [sub_zero] at hu ⊢
    exact (hnorm_bound u t).trans_lt ((mul_lt_mul_of_pos_left hu hK_pos).trans_eq
      (mul_div_cancel₀ ε hK_pos.ne'))
  · simpa only [sub_zero, Dynamics.iterate_delayStepMap_linearDelayOp] using
      tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_zero_mulVec_of_isSchurStable hJ u)

/-- Four-way equivalence for linear delay stability: global attractivity of $0$ for scalar
solutions, global asymptotic stability of $0$ for `delayStepMap`, Schur stability of
`delayCompanion a`, and open unit-disk containment of `complexifiedSpectrum` all coincide. -/
theorem isLinearZeroGloballyAttracting_tfae {k : ℕ} (a : Fin (k + 1) → ℝ) :
    List.TFAE [
      IsLinearZeroGloballyAttracting a,
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
        (Dynamics.delayStepMap (Dynamics.linearDelayOp a)) Set.univ 0,
      (Dynamics.delayCompanion a).IsSchurStable,
      ∀ z ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' (Dynamics.delayCompanion a)), ‖z‖ < 1
    ] := by
  tfae_have 3 → 2 := fun hJ ↦
    isDiscreteGloballyAsymptoticallyStableIn_delayStepMap_of_isSchurStable hJ
  tfae_have 2 → 1 := by
    intro hgas x hx
    let u₀ : Fin (k + 1) → ℝ := fun j ↦ x (k - j.1)
    have hlim : Tendsto (fun t : ℕ ↦ (Dynamics.delayStepMap (Dynamics.linearDelayOp a))^[t] u₀)
        atTop (𝓝 0) := hgas.tendsto (Set.mem_univ u₀)
    have hcoord := (tendsto_pi_nhds.mp hlim) (Fin.last k)
    refine hcoord.congr fun t ↦ ?_
    have hwin := Dynamics.iterate_delayStepMap_window_of_rec hx t 0
    have heq := congrFun hwin (Fin.last k)
    simpa [u₀] using heq
  tfae_have 1 → 3 := by
    intro hattr
    rw [Matrix.isSchurStable_iff]
    refine tendsto_pi_nhds.mpr fun row ↦ tendsto_pi_nhds.mpr fun col ↦ ?_
    let v : Fin (k + 1) → ℝ := Pi.single col 1
    let x : ℕ → ℝ := Dynamics.lagDelayOrbit (Dynamics.linearDelayOp a) v
    have hx_sol : Dynamics.IsLagDelaySolution (Dynamics.linearDelayOp a) x :=
      Dynamics.isLagDelaySolution_lagDelayOrbit (Dynamics.linearDelayOp a) v
    have hx_lim : Tendsto x atTop (𝓝 0) := hattr x hx_sol
    have hwin_init : (fun j : Fin (k + 1) ↦ x (0 + (k - j.1))) = v := by
      ext j
      simpa [x] using Dynamics.lagDelayOrbit_sub (Dynamics.linearDelayOp a) v j
    have hshift : Tendsto (fun t : ℕ ↦ x (t + (k - row.1))) atTop (𝓝 0) :=
      hx_lim.comp (tendsto_add_atTop_nat (k - row.1))
    refine hshift.congr fun t ↦ ?_
    have hwin := Dynamics.iterate_delayStepMap_window_of_rec hx_sol t 0
    rw [hwin_init, Dynamics.iterate_delayStepMap_linearDelayOp] at hwin
    have hrow := congrFun hwin row
    simpa [v, Matrix.mulVec_single] using hrow.symm
  tfae_have 3 ↔ 4 := by
    rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk, Polynomial.hasRootsInUnitDisk_iff]
    refine forall_congr' fun z ↦ ?_
    rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly]
  tfae_finish

/-- Three-way equivalence for the $m$-step expanded linear delay system: global attractivity of $0$
for scalar solutions of `delayExpandPadded`, Schur stability of `delayExpandCompanion`, and open
unit-disk containment of its spectrum all coincide. -/
theorem isLinearExpandedZeroGloballyAttracting_tfae {k : ℕ} (a : Fin (k + 1) → ℝ) (m : ℕ) :
    List.TFAE [
      IsLinearExpandedZeroGloballyAttracting a m,
      (Dynamics.delayExpandCompanion (Dynamics.delayExpandCoeffs a m) m).IsSchurStable,
      ∀ z ∈ Dynamics.complexifiedSpectrum
        (Matrix.toLin' (Dynamics.delayExpandCompanion (Dynamics.delayExpandCoeffs a m) m)),
        ‖z‖ < 1
    ] := by
  have h1 : IsLinearExpandedZeroGloballyAttracting a m ↔
      IsLinearZeroGloballyAttracting (paddedCoeffs a m) := by
    simp only [IsLinearExpandedZeroGloballyAttracting, IsLinearZeroGloballyAttracting,
      isLagDelaySolution_delayExpandPadded_iff]
  have hchar : (Dynamics.delayCompanion (paddedCoeffs a m)).charpoly =
      (Dynamics.delayExpandCompanion (Dynamics.delayExpandCoeffs a m) m).charpoly := by
    rw [← delayCompanion_paddedCoeffs_submatrix a m]
    simpa [Matrix.reindex_apply] using
      (Matrix.charpoly_reindex (finCongr (Nat.add_right_comm k 1 m)).symm
        (Dynamics.delayCompanion (paddedCoeffs a m))).symm
  have h2 : (Dynamics.delayCompanion (paddedCoeffs a m)).IsSchurStable ↔
      (Dynamics.delayExpandCompanion (Dynamics.delayExpandCoeffs a m) m).IsSchurStable := by
    rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk,
      Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk, hchar]
  have hspec :
      Dynamics.complexifiedSpectrum (Matrix.toLin' (Dynamics.delayCompanion (paddedCoeffs a m))) =
        Dynamics.complexifiedSpectrum
          (Matrix.toLin' (Dynamics.delayExpandCompanion (Dynamics.delayExpandCoeffs a m) m)) := by
    rw [← delayCompanion_paddedCoeffs_submatrix a m,
      Dynamics.complexifiedSpectrum_toLin'_submatrix_equiv]
  have htfae := isLinearZeroGloballyAttracting_tfae (paddedCoeffs a m)
  tfae_have 1 ↔ 2 := h1.trans (((htfae.out 1 3).trans h2))
  tfae_have 2 ↔ 3 := by
    rw [← h2, ← hspec]
    exact htfae.out 3 4
  tfae_finish

/-- `IsLinearZeroGloballyAttracting a` holds if and only if `delayCompanion a` is Schur stable. -/
theorem isLinearZeroGloballyAttracting_iff_isSchurStable {k : ℕ} (a : Fin (k + 1) → ℝ) :
    IsLinearZeroGloballyAttracting a ↔ (Dynamics.delayCompanion a).IsSchurStable :=
  (isLinearZeroGloballyAttracting_tfae a).out 1 3

/-- `IsLinearExpandedZeroGloballyAttracting a m` holds if and only if
`delayExpandCompanion (delayExpandCoeffs a m) m` is Schur stable. -/
theorem isLinearExpandedZeroGloballyAttracting_iff_isSchurStable {k : ℕ} (a : Fin (k + 1) → ℝ)
    (m : ℕ) :
    IsLinearExpandedZeroGloballyAttracting a m ↔
      (Dynamics.delayExpandCompanion (Dynamics.delayExpandCoeffs a m) m).IsSchurStable :=
  (isLinearExpandedZeroGloballyAttracting_tfae a m).out 1 2

/-- Characteristic polynomial factorization for $m = 1$:
$p_1(\lambda) = (\lambda + a_0) p_0(\lambda)$. -/
theorem delayCharPoly_one_eq {k : ℕ} (a : Fin (k + 1) → ℝ) :
    Dynamics.delayCharPoly a 1 = (X + C (a 0)) * Dynamics.delayCharPoly a 0 := by
  rw [Dynamics.delayCharPoly_eq_mul, Dynamics.delayAuxPoly_one, mul_comm]

/-- Spectrum identity for the one-step expanded companion matrix:
$\sigma_{\mathbb{C}}(J_1) = \sigma_{\mathbb{C}}(J_0) \cup \{-a_0\}$. -/
theorem complexifiedSpectrum_delayExpandCompanion_one {k : ℕ} (a : Fin (k + 1) → ℝ) :
    Dynamics.complexifiedSpectrum
        (Matrix.toLin' (Dynamics.delayExpandCompanion (Dynamics.delayExpandCoeffs a 1) 1)) =
      Dynamics.complexifiedSpectrum (Matrix.toLin' (Dynamics.delayCompanion a)) ∪
        {(-a 0 : ℂ)} := by
  ext z
  simp only [Set.mem_union, Set.mem_singleton_iff,
    Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    Dynamics.charpoly_delayExpandCompanion, Dynamics.charpoly_delayCompanion, delayCharPoly_one_eq,
    map_mul, map_add, aeval_X, aeval_C, Complex.coe_algebraMap, mul_eq_zero, add_eq_zero_iff_eq_neg,
    or_comm]

/-- Trace of the unexpanded companion matrix `delayCompanion a` equals `a 0`. -/
theorem trace_delayCompanion {k : ℕ} (a : Fin (k + 1) → ℝ) :
    (Dynamics.delayCompanion a).trace = a 0 := by
  rw [Matrix.trace, Fin.sum_univ_succ]
  have hdiag : ∀ i : Fin k, Matrix.diag (Dynamics.delayCompanion a) i.succ = 0 := fun i ↦ by
    change Dynamics.delayCompanion a i.succ i.succ = 0
    rw [Dynamics.delayCompanion_succ]
    have hne : i.succ ≠ i.castSucc := Fin.ne_of_val_ne (by simp)
    simp [hne]
  change Dynamics.delayCompanion a 0 0 +
      ∑ i : Fin k, Matrix.diag (Dynamics.delayCompanion a) i.succ = a 0
  rw [Dynamics.delayCompanion_zero, Finset.sum_eq_zero fun i _ ↦ hdiag i, add_zero]

/-- Trace of the one-step expanded companion matrix
`delayExpandCompanion (delayExpandCoeffs a 1) 1` equals $0$. -/
theorem trace_delayExpandCompanion_one {k : ℕ} (a : Fin (k + 1) → ℝ) :
    (Dynamics.delayExpandCompanion (Dynamics.delayExpandCoeffs a 1) 1).trace = 0 := by
  rw [Dynamics.delayExpandCompanion_def, Matrix.trace, Fin.sum_univ_succ]
  let c : Fin (k + 1 + 1) → ℝ := fun idx ↦
    if h : 1 ≤ idx.1 then Dynamics.delayExpandCoeffs a 1 ⟨idx.1 - 1, by omega⟩ else 0
  have h0 : Matrix.diag (Dynamics.delayCompanion c) 0 = 0 := by
    change Dynamics.delayCompanion c 0 0 = 0
    rw [Dynamics.delayCompanion_zero]
    simp [c]
  have htail : ∀ i : Fin (k + 1), Matrix.diag (Dynamics.delayCompanion c) i.succ = 0 := fun i ↦ by
    change Dynamics.delayCompanion c i.succ i.succ = 0
    rw [Dynamics.delayCompanion_succ]
    have hne : i.succ ≠ i.castSucc := Fin.ne_of_val_ne (by simp)
    simp [hne]
  change Matrix.diag (Dynamics.delayCompanion c) 0 +
      ∑ i : Fin (k + 1), Matrix.diag (Dynamics.delayCompanion c) i.succ = 0
  rw [h0, Finset.sum_eq_zero fun i _ ↦ htail i, add_zero]

/-- General characteristic polynomial factorization $p_m(\lambda) = p_0(\lambda) q_m(\lambda)$. -/
theorem delayCharPoly_eq_mul_delayAuxPoly {k : ℕ} (a : Fin (k + 1) → ℝ) (m : ℕ) :
    Dynamics.delayCharPoly a m = Dynamics.delayCharPoly a 0 * Dynamics.delayAuxPoly a m :=
  Dynamics.delayCharPoly_eq_mul a m

/-- Spectrum union formula $\sigma_{\mathbb{C}}(J_m) = \sigma_{\mathbb{C}}(J_0) \cup
\{z \in \mathbb{C} \mid q_m(z) = 0\}$. -/
theorem complexifiedSpectrum_delayExpandCompanion {k : ℕ} (a : Fin (k + 1) → ℝ) (m : ℕ) :
    Dynamics.complexifiedSpectrum
        (Matrix.toLin' (Dynamics.delayExpandCompanion (Dynamics.delayExpandCoeffs a m) m)) =
      Dynamics.complexifiedSpectrum (Matrix.toLin' (Dynamics.delayCompanion a)) ∪
        {z : ℂ | Polynomial.aeval z (Dynamics.delayAuxPoly a m) = 0} := by
  ext z
  simp only [Set.mem_union, Set.mem_ofPred_eq,
    Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    Dynamics.charpoly_delayExpandCompanion, Dynamics.charpoly_delayCompanion]
  rw [delayCharPoly_eq_mul_delayAuxPoly, map_mul, mul_eq_zero]

/-- Explicit formula for the second auxiliary polynomial when $k \ge 1$:
$q_2(\lambda) = \lambda^2 + a_0 \lambda + (a_0^2 + a_1)$. -/
theorem delayAuxPoly_two_eq {k : ℕ} (hk : 1 ≤ k) (a : Fin (k + 1) → ℝ) :
    Dynamics.delayAuxPoly a 2 = X ^ 2 + C (a 0) * X + C (a 0 ^ 2 + a ⟨1, by omega⟩) := by
  rw [Dynamics.delayAuxPoly_two]
  have h10 : Dynamics.delayExpandCoeffs a 1 0 = a 0 ^ 2 + a ⟨1, by omega⟩ := by
    let p0 : Fin k := ⟨0, hk⟩
    have h := Dynamics.delayExpandCoeffs_succ_castSucc a 0 p0
    have h0eq : p0.castSucc = (0 : Fin (k + 1)) := by ext; rfl
    have h1eq : p0.succ = (⟨1, by omega⟩ : Fin (k + 1)) := by ext; rfl
    rw [h0eq, h1eq, Dynamics.delayExpandCoeffs_zero] at h
    linarith [sq (a 0)]
  rw [h10]

/-- If the zero equilibrium of the $m$-step expanded linear system is globally attracting for some
$m \in \mathbb{N}$, then the zero equilibrium of the original linear system is globally attracting.
-/
theorem linear_zero_globallyAttracting_of_expanded {k : ℕ} {a : Fin (k + 1) → ℝ} {m : ℕ}
    (hm : IsLinearExpandedZeroGloballyAttracting a m) :
    IsLinearZeroGloballyAttracting a := by
  rw [isLinearZeroGloballyAttracting_iff_isSchurStable]
  rw [isLinearExpandedZeroGloballyAttracting_iff_isSchurStable] at hm
  exact Dynamics.isSchurStable_delayCompanion_of_isSchurStable_delayExpandCompanion hm

/-- If the zero equilibrium of the original linear system is globally attracting and all complex
roots of $q_m$ lie in the open unit disk, then the zero equilibrium of the $m$-step expanded
linear system is globally attracting. -/
theorem expanded_zero_globallyAttracting_of_auxPoly {k : ℕ} {a : Fin (k + 1) → ℝ} {m : ℕ}
    (h0 : IsLinearZeroGloballyAttracting a) (hq : (Dynamics.delayAuxPoly a m).HasRootsInUnitDisk) :
    IsLinearExpandedZeroGloballyAttracting a m := by
  rw [isLinearExpandedZeroGloballyAttracting_iff_isSchurStable,
    Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk,
    Dynamics.charpoly_delayExpandCompanion_eq_mul, Polynomial.hasRootsInUnitDisk_mul_iff]
  rw [isLinearZeroGloballyAttracting_iff_isSchurStable,
    Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk] at h0
  exact ⟨h0, hq⟩

/-- Main $\ell^1$ polynomial characterization of linear delay stability: the zero equilibrium is
globally attracting if and only if there exists $m \in \mathbb{N}$ such that
$\|p_m\|_{\ell_1} < 2$. -/
theorem linear_zero_globallyAttracting_iff_exists_polyL1Norm_lt_two {k : ℕ}
    (a : Fin (k + 1) → ℝ) :
    IsLinearZeroGloballyAttracting a ↔
      ∃ m : ℕ, (Dynamics.delayCharPoly a m).l1Norm < 2 := by
  rw [isLinearZeroGloballyAttracting_iff_isSchurStable]
  exact Dynamics.isSchurStable_delayCompanion_iff_exists_poly_l1Norm_lt_two a

/-- Main $\ell^1$ coefficient-norm characterization of linear delay stability: the zero equilibrium
is globally attracting if and only if there exists $m \in \mathbb{N}$ such that
$\|V_m\|_1 < 1$. -/
theorem linear_zero_globallyAttracting_iff_exists_l1Norm_lt_one {k : ℕ}
    (a : Fin (k + 1) → ℝ) :
    IsLinearZeroGloballyAttracting a ↔
      ∃ m : ℕ, Dynamics.l1Norm (Dynamics.delayExpandCoeffs a m) < 1 := by
  rw [isLinearZeroGloballyAttracting_iff_isSchurStable]
  exact Dynamics.isSchurStable_delayCompanion_iff_exists_l1Norm_lt_one a

end LinearStabilityTheory

/-! ### 3. Examples, Tables 1–2, Two-Dimensional Regions, and Necessary Conditions -/

section ExamplesAndNecessaryConditions

/-- Example 3.3 coefficients $(5/4, -3/8)$ for $x_{n+1} = \frac{5}{4} x_n - \frac{3}{8} x_{n-1}$,
whose characteristic eigenvalues are $1/2$ and $3/4$. -/
noncomputable def easyExampleCoeffs : Fin 2 → ℝ := ![5 / 4, -3 / 8]

/-- Characterization of the original and one-step expanded Example 3.3 dynamics:
1. $p_0(\lambda) = (\lambda - 1/2)(\lambda - 3/4)$, so $1/2$ and $3/4$ lie in $\mathbb{D}$ and
   `IsLinearZeroGloballyAttracting easyExampleCoeffs` holds.
2. $p_1(\lambda) = (\lambda + 5/4) p_0(\lambda)$, so $-5/4 \in \sigma_{\mathbb{C}}(J_1)$ lies
   outside the closed unit disk and `¬ IsLinearExpandedZeroGloballyAttracting easyExampleCoeffs 1`.
-/
theorem easyExampleCoeffs_spectrum_and_stability :
    Dynamics.delayCharPoly easyExampleCoeffs 0 =
        (X - C (1 / 2 : ℝ)) * (X - C (3 / 4 : ℝ)) ∧
      IsLinearZeroGloballyAttracting easyExampleCoeffs ∧
      Dynamics.delayCharPoly easyExampleCoeffs 1 =
        (X + C (5 / 4 : ℝ)) * ((X - C (1 / 2 : ℝ)) * (X - C (3 / 4 : ℝ))) ∧
      ¬ IsLinearExpandedZeroGloballyAttracting easyExampleCoeffs 1 := by
  have hp0 : Dynamics.delayCharPoly easyExampleCoeffs 0 =
      (X - C (1 / 2 : ℝ)) * (X - C (3 / 4 : ℝ)) := by
    rw [Dynamics.delayCharPoly_def, Dynamics.delayExpandCoeffs_zero, Fin.sum_univ_two]
    simp only [Nat.add_zero, Fin.val_zero, Nat.sub_zero, Fin.val_one, Nat.sub_self, pow_zero,
      mul_one, pow_one, easyExampleCoeffs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    simp only [sub_mul, mul_sub, ← map_mul]
    have hc : C (5 / 4 : ℝ) = C (1 / 2 : ℝ) + C (3 / 4 : ℝ) := by rw [← map_add]; norm_num
    have hd : C (-3 / 8 : ℝ) = -(C (1 / 2 * (3 / 4) : ℝ)) := by rw [← map_neg]; norm_num
    rw [hc, hd]
    ring
  have hstab : IsLinearZeroGloballyAttracting easyExampleCoeffs := by
    rw [isLinearZeroGloballyAttracting_iff_isSchurStable]
    exact Dynamics.isSchurStable_delayCompanion_delayWitnessCoeffs
  have hp1 : Dynamics.delayCharPoly easyExampleCoeffs 1 =
      (X + C (5 / 4 : ℝ)) * ((X - C (1 / 2 : ℝ)) * (X - C (3 / 4 : ℝ))) := by
    rw [delayCharPoly_one_eq, hp0]
    simp [easyExampleCoeffs]
  have hunstab : ¬ IsLinearExpandedZeroGloballyAttracting easyExampleCoeffs 1 := by
    rw [isLinearExpandedZeroGloballyAttracting_iff_isSchurStable,
      Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk,
      Dynamics.charpoly_delayExpandCompanion, hp1, Polynomial.hasRootsInUnitDisk_iff]
    intro h
    have hlt := h (-5 / 4 : ℂ) (by simp; norm_num)
    norm_num at hlt
  exact ⟨hp0, hstab, hp1, hunstab⟩

/-- Exact Table 1 data for `easyExampleCoeffs = ![5/4, -3/8]`, steps $m = 0, 1, 2, 3, 4$:
each `delayExpandCoeffs` vector and the exact rational `(delayCharPoly _ m).l1Norm`
(reaching $4011/2048 < 2$ at $m = 4$). -/
theorem table1_coeffs_and_polyL1Norm :
    Dynamics.delayExpandCoeffs easyExampleCoeffs 0 = ![5 / 4, -3 / 8] ∧
      (Dynamics.delayCharPoly easyExampleCoeffs 0).l1Norm = 21 / 8 ∧
      Dynamics.delayExpandCoeffs easyExampleCoeffs 1 = ![19 / 16, -15 / 32] ∧
      (Dynamics.delayCharPoly easyExampleCoeffs 1).l1Norm = 85 / 32 ∧
      Dynamics.delayExpandCoeffs easyExampleCoeffs 2 = ![65 / 64, -57 / 128] ∧
      (Dynamics.delayCharPoly easyExampleCoeffs 2).l1Norm = 315 / 128 ∧
      Dynamics.delayExpandCoeffs easyExampleCoeffs 3 = ![211 / 256, -195 / 512] ∧
      (Dynamics.delayCharPoly easyExampleCoeffs 3).l1Norm = 1129 / 512 ∧
      Dynamics.delayExpandCoeffs easyExampleCoeffs 4 = ![665 / 1024, -633 / 2048] ∧
      (Dynamics.delayCharPoly easyExampleCoeffs 4).l1Norm = 4011 / 2048 := by
  have hstep (m : ℕ) :
      Dynamics.delayExpandCoeffs easyExampleCoeffs (m + 1) 0 =
          (5 / 4) * Dynamics.delayExpandCoeffs easyExampleCoeffs m 0 +
            Dynamics.delayExpandCoeffs easyExampleCoeffs m 1 ∧
        Dynamics.delayExpandCoeffs easyExampleCoeffs (m + 1) 1 =
          (-3 / 8) * Dynamics.delayExpandCoeffs easyExampleCoeffs m 0 := by
    have h0 := Dynamics.delayExpandCoeffs_succ_castSucc easyExampleCoeffs m (0 : Fin 1)
    have h1 := Dynamics.delayExpandCoeffs_succ_last easyExampleCoeffs m
    change Dynamics.delayExpandCoeffs easyExampleCoeffs (m + 1) 0 =
      easyExampleCoeffs 0 * Dynamics.delayExpandCoeffs easyExampleCoeffs m 0 +
        Dynamics.delayExpandCoeffs easyExampleCoeffs m 1 at h0
    change Dynamics.delayExpandCoeffs easyExampleCoeffs (m + 1) 1 =
      easyExampleCoeffs 1 * Dynamics.delayExpandCoeffs easyExampleCoeffs m 0 at h1
    rw [h0, h1]
    simp [easyExampleCoeffs]
  have hb0 : Dynamics.delayExpandCoeffs easyExampleCoeffs 0 = ![5 / 4, -3 / 8] := by
    rw [Dynamics.delayExpandCoeffs_zero]; rfl
  have hb1 : Dynamics.delayExpandCoeffs easyExampleCoeffs 1 = ![19 / 16, -15 / 32] := by
    ext i; fin_cases i
    · change Dynamics.delayExpandCoeffs easyExampleCoeffs (0 + 1) 0 = 19 / 16
      rw [(hstep 0).1, hb0]; norm_num
    · change Dynamics.delayExpandCoeffs easyExampleCoeffs (0 + 1) 1 = -15 / 32
      rw [(hstep 0).2, hb0]; norm_num
  have hb2 : Dynamics.delayExpandCoeffs easyExampleCoeffs 2 = ![65 / 64, -57 / 128] := by
    ext i; fin_cases i
    · change Dynamics.delayExpandCoeffs easyExampleCoeffs (1 + 1) 0 = 65 / 64
      rw [(hstep 1).1, hb1]; norm_num
    · change Dynamics.delayExpandCoeffs easyExampleCoeffs (1 + 1) 1 = -57 / 128
      rw [(hstep 1).2, hb1]; norm_num
  have hb3 : Dynamics.delayExpandCoeffs easyExampleCoeffs 3 = ![211 / 256, -195 / 512] := by
    ext i; fin_cases i
    · change Dynamics.delayExpandCoeffs easyExampleCoeffs (2 + 1) 0 = 211 / 256
      rw [(hstep 2).1, hb2]; norm_num
    · change Dynamics.delayExpandCoeffs easyExampleCoeffs (2 + 1) 1 = -195 / 512
      rw [(hstep 2).2, hb2]; norm_num
  have hb4 : Dynamics.delayExpandCoeffs easyExampleCoeffs 4 = ![665 / 1024, -633 / 2048] := by
    ext i; fin_cases i
    · change Dynamics.delayExpandCoeffs easyExampleCoeffs (3 + 1) 0 = 665 / 1024
      rw [(hstep 3).1, hb3]; norm_num
    · change Dynamics.delayExpandCoeffs easyExampleCoeffs (3 + 1) 1 = -633 / 2048
      rw [(hstep 3).2, hb3]; norm_num
  have hp (m : ℕ) (c0 c1 : ℝ) (h : Dynamics.delayExpandCoeffs easyExampleCoeffs m = ![c0, c1]) :
      (Dynamics.delayCharPoly easyExampleCoeffs m).l1Norm = 1 + |c0| + |c1| := by
    rw [Dynamics.l1Norm_delayCharPoly, Dynamics.l1Norm_def, Fin.sum_univ_two, h]
    simp [add_assoc]
  refine ⟨hb0, ?_, hb1, ?_, hb2, ?_, hb3, ?_, hb4, ?_⟩
  · rw [hp 0 _ _ hb0]; norm_num
  · rw [hp 1 _ _ hb1]; norm_num
  · rw [hp 2 _ _ hb2]; norm_num
  · rw [hp 3 _ _ hb3]; norm_num
  · rw [hp 4 _ _ hb4]; norm_num

/-- Exact Table 2 auxiliary polynomials $q_m(x)$ ($m = 0, 1, 2, 3, 4$) for
`easyExampleCoeffs = ![5/4, -3/8]`. -/
theorem table2_delayAuxPoly :
    Dynamics.delayAuxPoly easyExampleCoeffs 0 = 1 ∧
      Dynamics.delayAuxPoly easyExampleCoeffs 1 = X + C (5 / 4 : ℝ) ∧
      Dynamics.delayAuxPoly easyExampleCoeffs 2 =
        X ^ 2 + C (5 / 4 : ℝ) * X + C (19 / 16 : ℝ) ∧
      Dynamics.delayAuxPoly easyExampleCoeffs 3 =
        X ^ 3 + C (5 / 4 : ℝ) * X ^ 2 + C (19 / 16 : ℝ) * X + C (65 / 64 : ℝ) ∧
      Dynamics.delayAuxPoly easyExampleCoeffs 4 =
        X ^ 4 + C (5 / 4 : ℝ) * X ^ 3 + C (19 / 16 : ℝ) * X ^ 2 +
          C (65 / 64 : ℝ) * X + C (211 / 256 : ℝ) := by
  have ht := table1_coeffs_and_polyL1Norm
  have hb00 : Dynamics.delayExpandCoeffs easyExampleCoeffs 0 0 = 5 / 4 := by
    rw [ht.1]; norm_num
  have hb10 : Dynamics.delayExpandCoeffs easyExampleCoeffs 1 0 = 19 / 16 := by
    rw [ht.2.2.1]; norm_num
  have hb20 : Dynamics.delayExpandCoeffs easyExampleCoeffs 2 0 = 65 / 64 := by
    rw [ht.2.2.2.2.1]; norm_num
  have hb30 : Dynamics.delayExpandCoeffs easyExampleCoeffs 3 0 = 211 / 256 := by
    rw [ht.2.2.2.2.2.2.1]; norm_num
  have hq0 : Dynamics.delayAuxPoly easyExampleCoeffs 0 = 1 :=
    Dynamics.delayAuxPoly_zero easyExampleCoeffs
  have hq1 : Dynamics.delayAuxPoly easyExampleCoeffs 1 = X + C (5 / 4 : ℝ) := by
    rw [Dynamics.delayAuxPoly_succ, hq0, hb00]; ring
  have hq2 : Dynamics.delayAuxPoly easyExampleCoeffs 2 =
      X ^ 2 + C (5 / 4 : ℝ) * X + C (19 / 16 : ℝ) := by
    rw [Dynamics.delayAuxPoly_succ, hq1, hb10]; ring
  have hq3 : Dynamics.delayAuxPoly easyExampleCoeffs 3 =
      X ^ 3 + C (5 / 4 : ℝ) * X ^ 2 + C (19 / 16 : ℝ) * X + C (65 / 64 : ℝ) := by
    rw [Dynamics.delayAuxPoly_succ, hq2, hb20]; ring
  have hq4 : Dynamics.delayAuxPoly easyExampleCoeffs 4 =
      X ^ 4 + C (5 / 4 : ℝ) * X ^ 3 + C (19 / 16 : ℝ) * X ^ 2 +
        C (65 / 64 : ℝ) * X + C (211 / 256 : ℝ) := by
    rw [Dynamics.delayAuxPoly_succ, hq3, hb30]; ring
  exact ⟨hq0, hq1, hq2, hq3, hq4⟩

/-- At $m = 4$ for `easyExampleCoeffs = ![5/4, -3/8]`, all roots of $q_4$ lie in the open unit
disk, so both `IsLinearZeroGloballyAttracting` and `IsLinearExpandedZeroGloballyAttracting _ 4`
hold. (Note: `easyExampleCoeffs` has $\|V_4\|_1 < 1$, hence $p_4$ and therefore $q_4$ have all
roots in $\mathbb{D}$.) -/
theorem easyExampleCoeffs_auxPoly_four_hasRootsInUnitDisk :
    (Dynamics.delayAuxPoly easyExampleCoeffs 4).HasRootsInUnitDisk ∧
      IsLinearExpandedZeroGloballyAttracting easyExampleCoeffs 4 := by
  have hp4 : (Dynamics.delayCharPoly easyExampleCoeffs 4).HasRootsInUnitDisk :=
    Dynamics.hasRootsInUnitDisk_delayCharPoly_of_l1Norm_lt_one
      Dynamics.l1Norm_delayExpandCoeffs_delayWitnessCoeffs_four.2
  rw [delayCharPoly_eq_mul_delayAuxPoly, Polynomial.hasRootsInUnitDisk_mul_iff] at hp4
  exact ⟨hp4.2,
    expanded_zero_globallyAttracting_of_auxPoly easyExampleCoeffs_spectrum_and_stability.2.1 hp4.2⟩

/-- Explicit coefficient vectors $V_0, V_1, V_2$ and their $\ell^1$ norms for the 2-delay
equation $x_{n+1} = (\lambda_1 + \lambda_2) x_n - \lambda_1 \lambda_2 x_{n-1}$ with real
eigenvalues $\lambda_1, \lambda_2 \in \mathbb{R}$ (Figure 1(ii)):
- $\|V_0\|_1 = |\lambda_1 + \lambda_2| + |\lambda_1 \lambda_2|$,
- $\|V_1\|_1 = |(\lambda_1 + \lambda_2)^2 - \lambda_1 \lambda_2| +
    |\lambda_1 \lambda_2 (\lambda_1 + \lambda_2)|$,
- $\|V_2\|_1 = |(\lambda_1 + \lambda_2)((\lambda_1 + \lambda_2)^2 - 2\lambda_1\lambda_2)| +
    |\lambda_1 \lambda_2 ((\lambda_1 + \lambda_2)^2 - \lambda_1 \lambda_2)|$. -/
theorem linearTwoByTwo_l1Norm_real_eigs (lam₁ lam₂ : ℝ) :
    let a : Fin 2 → ℝ := ![lam₁ + lam₂, -(lam₁ * lam₂)]
    Dynamics.l1Norm (Dynamics.delayExpandCoeffs a 0) =
        |lam₁ + lam₂| + |lam₁ * lam₂| ∧
      Dynamics.l1Norm (Dynamics.delayExpandCoeffs a 1) =
        |lam₁ ^ 2 + lam₁ * lam₂ + lam₂ ^ 2| + |lam₁ * lam₂ * (lam₁ + lam₂)| ∧
      Dynamics.l1Norm (Dynamics.delayExpandCoeffs a 2) =
        |(lam₁ + lam₂) * (lam₁ ^ 2 + lam₂ ^ 2)| +
          |lam₁ * lam₂ * (lam₁ ^ 2 + lam₁ * lam₂ + lam₂ ^ 2)| := by
  intro a
  have hstep (m : ℕ) :
      Dynamics.delayExpandCoeffs a (m + 1) 0 =
          (lam₁ + lam₂) * Dynamics.delayExpandCoeffs a m 0 +
            Dynamics.delayExpandCoeffs a m 1 ∧
        Dynamics.delayExpandCoeffs a (m + 1) 1 =
          -(lam₁ * lam₂) * Dynamics.delayExpandCoeffs a m 0 := by
    have h0 := Dynamics.delayExpandCoeffs_succ_castSucc a m (0 : Fin 1)
    have h1 := Dynamics.delayExpandCoeffs_succ_last a m
    change Dynamics.delayExpandCoeffs a (m + 1) 0 =
      a 0 * Dynamics.delayExpandCoeffs a m 0 + Dynamics.delayExpandCoeffs a m 1 at h0
    change Dynamics.delayExpandCoeffs a (m + 1) 1 =
      a 1 * Dynamics.delayExpandCoeffs a m 0 at h1
    rw [h0, h1]
    simp [a]
  have hb00 : Dynamics.delayExpandCoeffs a 0 0 = lam₁ + lam₂ := by simp [a]
  have hb01 : Dynamics.delayExpandCoeffs a 0 1 = -(lam₁ * lam₂) := by simp [a]
  have hb10 : Dynamics.delayExpandCoeffs a 1 0 = lam₁ ^ 2 + lam₁ * lam₂ + lam₂ ^ 2 := by
    rw [(hstep 0).1, hb00, hb01]; ring
  have hb11 : Dynamics.delayExpandCoeffs a 1 1 = -(lam₁ * lam₂ * (lam₁ + lam₂)) := by
    rw [(hstep 0).2, hb00]; ring
  have hb20 : Dynamics.delayExpandCoeffs a 2 0 = (lam₁ + lam₂) * (lam₁ ^ 2 + lam₂ ^ 2) := by
    rw [(hstep 1).1, hb10, hb11]; ring
  have hb21 : Dynamics.delayExpandCoeffs a 2 1 =
      -(lam₁ * lam₂ * (lam₁ ^ 2 + lam₁ * lam₂ + lam₂ ^ 2)) := by
    rw [(hstep 1).2, hb10]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [Dynamics.l1Norm_def, Fin.sum_univ_two, hb00, hb01, abs_neg]
  · rw [Dynamics.l1Norm_def, Fin.sum_univ_two, hb10, hb11, abs_neg]
  · rw [Dynamics.l1Norm_def, Fin.sum_univ_two, hb20, hb21, abs_neg]

/-- Exact $\ell^1$ norms $\|V_0\|_1, \|V_1\|_1, \|V_2\|_1$ for a conjugate pair of complex
eigenvalues $\lambda_{1,2} = x \pm i y$ ($x_{n+1} = 2x\,x_n - (x^2+y^2)x_{n-1}$, Figure 1(i)):
- $\|V_0\|_1 = 2|x| + (x^2 + y^2)$,
- $\|V_1\|_1 = |3x^2 - y^2| + 2|x|(x^2 + y^2)$,
- $\|V_2\|_1 = 4|x(x^2 - y^2)| + (x^2 + y^2)|3x^2 - y^2|$. -/
theorem linearTwoByTwo_l1Norm_complex_eigs (x y : ℝ) :
    let a : Fin 2 → ℝ := ![2 * x, -(x ^ 2 + y ^ 2)]
    Dynamics.l1Norm (Dynamics.delayExpandCoeffs a 0) = 2 * |x| + (x ^ 2 + y ^ 2) ∧
      Dynamics.l1Norm (Dynamics.delayExpandCoeffs a 1) =
        |3 * x ^ 2 - y ^ 2| + 2 * |x| * (x ^ 2 + y ^ 2) ∧
      Dynamics.l1Norm (Dynamics.delayExpandCoeffs a 2) =
        4 * |x * (x ^ 2 - y ^ 2)| + (x ^ 2 + y ^ 2) * |3 * x ^ 2 - y ^ 2| := by
  intro a
  have hstep (m : ℕ) :
      Dynamics.delayExpandCoeffs a (m + 1) 0 =
          (2 * x) * Dynamics.delayExpandCoeffs a m 0 +
            Dynamics.delayExpandCoeffs a m 1 ∧
        Dynamics.delayExpandCoeffs a (m + 1) 1 =
          -(x ^ 2 + y ^ 2) * Dynamics.delayExpandCoeffs a m 0 := by
    have h0 := Dynamics.delayExpandCoeffs_succ_castSucc a m (0 : Fin 1)
    have h1 := Dynamics.delayExpandCoeffs_succ_last a m
    change Dynamics.delayExpandCoeffs a (m + 1) 0 =
      a 0 * Dynamics.delayExpandCoeffs a m 0 + Dynamics.delayExpandCoeffs a m 1 at h0
    change Dynamics.delayExpandCoeffs a (m + 1) 1 =
      a 1 * Dynamics.delayExpandCoeffs a m 0 at h1
    rw [h0, h1]
    simp [a]
  have hb00 : Dynamics.delayExpandCoeffs a 0 0 = 2 * x := by simp [a]
  have hb01 : Dynamics.delayExpandCoeffs a 0 1 = -(x ^ 2 + y ^ 2) := by simp [a]
  have hb10 : Dynamics.delayExpandCoeffs a 1 0 = 3 * x ^ 2 - y ^ 2 := by
    rw [(hstep 0).1, hb00, hb01]; ring
  have hb11 : Dynamics.delayExpandCoeffs a 1 1 = -(2 * x * (x ^ 2 + y ^ 2)) := by
    rw [(hstep 0).2, hb00]; ring
  have hb20 : Dynamics.delayExpandCoeffs a 2 0 = 4 * (x * (x ^ 2 - y ^ 2)) := by
    rw [(hstep 1).1, hb10, hb11]; ring
  have hb21 : Dynamics.delayExpandCoeffs a 2 1 =
      -((x ^ 2 + y ^ 2) * (3 * x ^ 2 - y ^ 2)) := by
    rw [(hstep 1).2, hb10]; ring
  have hnn : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [Dynamics.l1Norm_def, Fin.sum_univ_two, hb00, hb01, abs_neg, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hnn]
  · rw [Dynamics.l1Norm_def, Fin.sum_univ_two, hb10, hb11, abs_neg, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hnn, mul_assoc]
  · rw [Dynamics.l1Norm_def, Fin.sum_univ_two, hb20, hb21, abs_neg, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_mul (x ^ 2 + y ^ 2), abs_of_nonneg hnn]

private lemma aeval_ofReal_eq_zero_iff (p : ℝ[X]) (r : ℝ) :
    Polynomial.aeval (r : ℂ) p = 0 ↔ p.eval r = 0 := by
  have hcast : Polynomial.aeval (r : ℂ) p = algebraMap ℝ ℂ (p.eval r) := by
    change Polynomial.aeval (algebraMap ℝ ℂ r) p = _
    rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id]
  rw [hcast, map_eq_zero_iff _ (algebraMap ℝ ℂ).injective]

private lemma monic_tendsto_atTop_and_neg {p : ℝ[X]} (hmon : p.Monic) (hdeg : 0 < p.natDegree) :
    Filter.Tendsto (fun x : ℝ ↦ p.eval x) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun x : ℝ ↦ (-1 : ℝ) ^ p.natDegree * p.eval (-x))
        Filter.atTop Filter.atTop := by
  have hdeg_pos : 0 < p.degree := by
    rw [p.degree_eq_natDegree hmon.ne_zero]; exact_mod_cast hdeg
  have htop := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdeg_pos
    (by rw [hmon.leadingCoeff]; exact zero_le_one)
  refine ⟨htop, ?_⟩
  let q : ℝ[X] := C ((-1 : ℝ) ^ p.natDegree) * p.comp (-X)
  have hcomp_deg : (p.comp (-X)).natDegree = p.natDegree := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
  have hcomp_lead : (p.comp (-X)).leadingCoeff = (-1 : ℝ) ^ p.natDegree := by
    rw [Polynomial.leadingCoeff_comp (by simp : (-X : ℝ[X]).natDegree ≠ 0),
      hmon.leadingCoeff, one_mul, Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X]
  have hcomp_mon_ne : C ((-1 : ℝ) ^ p.natDegree) ≠ 0 :=
    C_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have hcomp_ne : p.comp (-X) ≠ 0 := by
    intro h0
    have hlc : (p.comp (-X)).leadingCoeff = 0 := by rw [h0, Polynomial.leadingCoeff_zero]
    rw [hcomp_lead] at hlc
    exact pow_ne_zero p.natDegree (by norm_num) hlc
  have hq_mon : q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcomp_lead,
      ← mul_pow]
    norm_num
  have hq_deg : q.natDegree = p.natDegree := by
    rw [Polynomial.natDegree_mul hcomp_mon_ne hcomp_ne, Polynomial.natDegree_C, zero_add,
      hcomp_deg]
  have hq_deg_pos : 0 < q.degree := by
    rw [q.degree_eq_natDegree hq_mon.ne_zero, hq_deg]; exact_mod_cast hdeg
  have hq_top := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hq_deg_pos
    (by rw [hq_mon.leadingCoeff]; exact zero_le_one)
  refine hq_top.congr fun x ↦ ?_
  simp [q]

private lemma multiset_norm_prod_lt_one_of_ne_zero {s : Multiset ℂ} (hne : s ≠ 0)
    (hlt : ∀ z ∈ s, ‖z‖ < 1) : (s.map norm).prod < 1 := by
  induction s using Multiset.induction_on with
  | empty => exact False.elim (hne rfl)
  | @cons a t ih =>
    by_cases ht : t = 0
    · subst ht
      change (({a} : Multiset ℂ).map norm).prod < 1
      rw [Multiset.map_singleton, Multiset.prod_singleton]
      exact hlt a (Multiset.mem_cons_self a 0)
    · have ha_lt : ‖a‖ < 1 := hlt a (by simp)
      have ha_nn : 0 ≤ ‖a‖ := norm_nonneg a
      have ht_lt : (t.map norm).prod < 1 := ih ht (fun z hz ↦ hlt z (by simp [hz]))
      have ht_nn : 0 ≤ (t.map norm).prod :=
        Multiset.prod_nonneg fun r hr ↦ by
          obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hr
          exact norm_nonneg w
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact (mul_le_mul_of_nonneg_left ht_lt.le ha_nn).trans_lt (by linarith)

private lemma prod_map_neg_eq (s : Multiset ℂ) :
    (s.map fun a : ℂ ↦ -a).prod = (-1 : ℂ) ^ s.card * s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.prod_cons, ih]
    ring

private lemma norm_prod_eq (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih => rw [Multiset.prod_cons, norm_mul, Multiset.map_cons, Multiset.prod_cons, ih]

/-- **Necessary Jury / Schur–Cohn unit-disk conditions for monic polynomials**: if a monic
polynomial $p \in \mathbb{R}[X]$ of positive degree `n = p.natDegree` has all complex roots in
$\mathbb{D}$ (in particular whenever $\|p_m\|_{\ell_1} < 2$ for some $m$, or for $p_m$ directly),
then:
1. $|p(0)| < 1$,
2. $0 < p(1)$, and
3. $0 < (-1)^{\deg p} p(-1)$. -/
theorem hasRootsInUnitDisk_necessary_conditions {p : ℝ[X]} (hmon : p.Monic)
    (hdeg : 0 < p.natDegree) (hp : p.HasRootsInUnitDisk) :
    |p.eval 0| < 1 ∧ 0 < p.eval 1 ∧ 0 < (-1 : ℝ) ^ p.natDegree * p.eval (-1) := by
  have hp1_ne : p.eval 1 ≠ 0 := hp.eval_one_ne_zero
  have hpm1_ne : p.eval (-1) ≠ 0 := hp.eval_neg_one_ne_zero
  obtain ⟨htop, hbot⟩ := monic_tendsto_atTop_and_neg hmon hdeg
  have hp1_pos : 0 < p.eval 1 := by
    by_contra hle
    push Not at hle
    have hlt : p.eval 1 < 0 := lt_of_le_of_ne hle hp1_ne
    obtain ⟨b, hb_pos, hb1⟩ :=
      ((tendsto_atTop.mp htop 0).and (eventually_ge_atTop (1 : ℝ))).exists
    obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc hb1 p.continuousOn ⟨hlt.le, hb_pos⟩
    have hr_lt := hp (r : ℂ) ((aeval_ofReal_eq_zero_iff p r).mpr hr0)
    have hr_ge : 1 ≤ |r| := (le_abs_self r).trans' hr_mem.1
    rw [Complex.norm_real, Real.norm_eq_abs] at hr_lt
    linarith
  have hpm1_pos : 0 < (-1 : ℝ) ^ p.natDegree * p.eval (-1) := by
    by_contra hle
    push Not at hle
    have hne : (-1 : ℝ) ^ p.natDegree * p.eval (-1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) hpm1_ne
    have hlt : (-1 : ℝ) ^ p.natDegree * p.eval (-1) < 0 := lt_of_le_of_ne hle hne
    obtain ⟨b, hb_pos, hb1⟩ :=
      ((tendsto_atTop.mp hbot 0).and (eventually_ge_atTop (1 : ℝ))).exists
    have hcont : ContinuousOn (fun x : ℝ ↦ (-1 : ℝ) ^ p.natDegree * p.eval (-x)) (Set.Icc 1 b) :=
      continuousOn_const.mul (p.continuousOn.comp continuousOn_neg fun _ _ ↦ Set.mem_univ _)
    obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc hb1 hcont ⟨hlt.le, hb_pos⟩
    have hr0' : p.eval (-r) = 0 :=
      (mul_eq_zero.mp hr0).resolve_left (pow_ne_zero _ (by norm_num))
    have hr_lt := hp (-r : ℂ) (by
      simpa only [Complex.ofReal_neg] using (aeval_ofReal_eq_zero_iff p (-r)).mpr hr0')
    have hr_ge : 1 ≤ |-r| := by rw [abs_neg]; exact (le_abs_self r).trans' hr_mem.1
    rw [← Complex.ofReal_neg, Complex.norm_real, Real.norm_eq_abs] at hr_lt
    linarith
  have hp0_abs : |p.eval 0| < 1 := by
    let pℂ : ℂ[X] := p.map (algebraMap ℝ ℂ)
    have hpℂ_mon : pℂ.Monic := hmon.map (algebraMap ℝ ℂ)
    have hsplit := IsAlgClosed.splits pℂ
    have hcard_c : pℂ.roots.card = pℂ.natDegree := hsplit.natDegree_eq_card_roots.symm
    have hcard : pℂ.roots.card = p.natDegree := by
      rw [hcard_c, Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpℂ_mon hcard_c
    have hroots_lt : ∀ z ∈ pℂ.roots, ‖z‖ < 1 := fun z hz ↦ by
      apply hp z
      have hroot : Polynomial.IsRoot pℂ z := Polynomial.isRoot_of_mem_roots hz
      rw [Polynomial.IsRoot.def] at hroot
      simpa [pℂ, Polynomial.eval_map_algebraMap] using hroot
    have hprod0 : pℂ.eval 0 = (-1 : ℂ) ^ pℂ.roots.card * pℂ.roots.prod := by
      have h := congrArg (Polynomial.eval (0 : ℂ)) hprod
      rw [Polynomial.eval_multiset_prod] at h
      simp only [Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, zero_sub] at h
      rw [← h]
      exact prod_map_neg_eq pℂ.roots
    have hev0 : ‖pℂ.eval 0‖ = |p.eval 0| := by
      have h1 : pℂ.eval 0 = algebraMap ℝ ℂ (Polynomial.eval 0 p) := by
        change (p.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ 0) = algebraMap ℝ ℂ (p.eval 0)
        rw [Polynomial.eval_map, Polynomial.eval₂_hom]
      rw [h1, Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs]
    have hne_roots : pℂ.roots ≠ 0 := by
      intro hemp
      rw [hemp, Multiset.card_zero] at hcard
      omega
    have hprod_lt : (pℂ.roots.map norm).prod < 1 :=
      multiset_norm_prod_lt_one_of_ne_zero hne_roots hroots_lt
    rw [← hev0, hprod0, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod_eq]
    exact hprod_lt
  exact ⟨hp0_abs, hp1_pos, hpm1_pos⟩

/-- Necessary conditions for `delayCharPoly a m` whenever `(delayCharPoly a m).l1Norm < 2`
(in fact `p.l1Norm < 2` for any monic polynomial of positive degree already forces
`|p(0)| < 1`, `0 < p(1)`, and `0 < (-1)^(deg p) p(-1)`). -/
theorem hasRootsInUnitDisk_necessary_conditions_delayCharPoly {k : ℕ} {a : Fin (k + 1) → ℝ}
    {m : ℕ} (hp : (Dynamics.delayCharPoly a m).l1Norm < 2) :
    |(Dynamics.delayCharPoly a m).eval 0| < 1 ∧
      0 < (Dynamics.delayCharPoly a m).eval 1 ∧
      0 < (-1 : ℝ) ^ (k + 1 + m) * (Dynamics.delayCharPoly a m).eval (-1) := by
  have hdisk := Dynamics.hasRootsInUnitDisk_delayCharPoly_of_poly_l1Norm_lt_two hp
  have hmon : (Dynamics.delayCharPoly a m).Monic := Dynamics.monic_delayCharPoly a m
  have hdeg : (Dynamics.delayCharPoly a m).natDegree = k + 1 + m :=
    Dynamics.natDegree_delayCharPoly a m
  have hnec := hasRootsInUnitDisk_necessary_conditions hmon (by rw [hdeg]; omega) hdisk
  rwa [hdeg] at hnec

end ExamplesAndNecessaryConditions

/-! ### 4. Equilibria of Expanded Linear Systems (Subsection 3.2) -/

section LinearEquilibria

/-- Coefficient row sum $\alpha_k := \sum_{j=0}^k a_j = F_0(1, \dots, 1)$. -/
def linearRowSum {k : ℕ} (a : Fin (k + 1) → ℝ) : ℝ := ∑ j : Fin (k + 1), a j

/-- Cumulative sum of leading expanded coefficients $\beta_m := \sum_{j=0}^m b_{j, 0}$. -/
def linearLeadingCumSum {k : ℕ} (a : Fin (k + 1) → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), Dynamics.delayExpandCoeffs a j 0

/-- One-step recurrence for the all-ones sum $F_m(1, \dots, 1)$:
$F_{m+1}(1, \dots, 1) = (\alpha_k - 1) b_{m, 0} + F_m(1, \dots, 1)$. -/
theorem delayExpand_linearDelayOp_ones_step {k : ℕ} (a : Fin (k + 1) → ℝ) (m : ℕ) :
    Dynamics.delayExpand (Dynamics.linearDelayOp a) (m + 1) (fun _ ↦ 1) =
      (linearRowSum a - 1) * Dynamics.delayExpandCoeffs a m 0 +
        Dynamics.delayExpand (Dynamics.linearDelayOp a) m (fun _ ↦ 1) := by
  rw [Dynamics.delayExpand_linearDelayOp, Dynamics.delayExpand_linearDelayOp,
    Dynamics.linearDelayOp_apply, Dynamics.linearDelayOp_apply]
  simp only [mul_one, linearRowSum]
  rw [Fin.sum_univ_castSucc, Dynamics.delayExpandCoeffs_succ_last]
  have hhead :
      (∑ j : Fin k, Dynamics.delayExpandCoeffs a (m + 1) j.castSucc) =
        (∑ j : Fin k, a j.castSucc * Dynamics.delayExpandCoeffs a m 0) +
          ∑ j : Fin k, Dynamics.delayExpandCoeffs a m j.succ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Dynamics.delayExpandCoeffs_succ_castSucc]
  rw [hhead, Fin.sum_univ_castSucc (f := a),
    Fin.sum_univ_succ (f := Dynamics.delayExpandCoeffs a m), ← Finset.sum_mul]
  ring

/-- Exact closed form for the all-ones sum at step $m + 1$:
$F_{m+1}(1, \dots, 1) = (\alpha_k - 1)(1 + \beta_m) + 1$. -/
theorem delayExpand_linearDelayOp_ones_succ {k : ℕ} (a : Fin (k + 1) → ℝ) (m : ℕ) :
    Dynamics.delayExpand (Dynamics.linearDelayOp a) (m + 1) (fun _ ↦ 1) =
      (linearRowSum a - 1) * (1 + linearLeadingCumSum a m) + 1 := by
  induction m with
  | zero =>
    rw [delayExpand_linearDelayOp_ones_step, Dynamics.delayExpand_zero,
      Dynamics.linearDelayOp_apply, linearLeadingCumSum, Finset.sum_range_one,
      Dynamics.delayExpandCoeffs_zero]
    simp only [mul_one, linearRowSum]
    ring
  | succ m ih =>
    rw [delayExpand_linearDelayOp_ones_step, ih]
    change (linearRowSum a - 1) * Dynamics.delayExpandCoeffs a (m + 1) 0 +
        ((linearRowSum a - 1) * (1 + linearLeadingCumSum a m) + 1) =
      (linearRowSum a - 1) *
          (1 + ∑ j ∈ Finset.range (m + 1 + 1), Dynamics.delayExpandCoeffs a j 0) +
        1
    rw [Finset.sum_range_succ]
    change (linearRowSum a - 1) * Dynamics.delayExpandCoeffs a (m + 1) 0 +
        ((linearRowSum a - 1) * (1 + linearLeadingCumSum a m) + 1) =
      (linearRowSum a - 1) *
          (1 + (linearLeadingCumSum a m + Dynamics.delayExpandCoeffs a (m + 1) 0)) +
        1
    ring

/-- **Linear fixed-point characterization (i)**: if $\alpha_k = 1$, then every
$\bar{x} \in \mathbb{R}$ is a scalar fixed point of $F_m$ for all $m \in \mathbb{N}$. -/
theorem isScalarFixedPt_linearDelay_of_rowSum_eq_one {k : ℕ} {a : Fin (k + 1) → ℝ}
    (hα : linearRowSum a = 1) (m : ℕ) (xbar : ℝ) :
    Dynamics.IsScalarFixedPt (Dynamics.delayExpand (Dynamics.linearDelayOp a) m) xbar := by
  rw [Dynamics.isScalarFixedPt_iff, Dynamics.delayExpand_linearDelayOp,
    Dynamics.linearDelayOp_apply]
  have h1 : (∑ j : Fin (k + 1), Dynamics.delayExpandCoeffs a m j) = 1 := by
    cases m with
    | zero =>
      rw [Dynamics.delayExpandCoeffs_zero]
      exact hα
    | succ m =>
      have h := delayExpand_linearDelayOp_ones_succ a m
      rw [hα, sub_self, zero_mul, zero_add, Dynamics.delayExpand_linearDelayOp,
        Dynamics.linearDelayOp_apply] at h
      simpa only [mul_one] using h
  calc ∑ j : Fin (k + 1), Dynamics.delayExpandCoeffs a m j * xbar
      = (∑ j : Fin (k + 1), Dynamics.delayExpandCoeffs a m j) * xbar := (Finset.sum_mul _ _ _).symm
    _ = 1 * xbar := by rw [h1]
    _ = xbar := one_mul xbar

/-- **Linear fixed-point characterization (ii)**: even when $\alpha_k \neq 1$, if $\beta_m = -1$ for
some $m \in \mathbb{N}$, then every $\bar{x} \in \mathbb{R}$ is a scalar fixed point of $F_{m+1}$.
-/
theorem isScalarFixedPt_linearDelay_of_leadingCumSum_eq_neg_one {k : ℕ} {a : Fin (k + 1) → ℝ}
    {m : ℕ} (hβ : linearLeadingCumSum a m = -1) (xbar : ℝ) :
    Dynamics.IsScalarFixedPt (Dynamics.delayExpand (Dynamics.linearDelayOp a) (m + 1)) xbar := by
  rw [Dynamics.isScalarFixedPt_iff, Dynamics.delayExpand_linearDelayOp,
    Dynamics.linearDelayOp_apply]
  have h1 : (∑ j : Fin (k + 1), Dynamics.delayExpandCoeffs a (m + 1) j) = 1 := by
    have h := delayExpand_linearDelayOp_ones_succ a m
    rw [hβ, add_neg_cancel, mul_zero, zero_add, Dynamics.delayExpand_linearDelayOp,
      Dynamics.linearDelayOp_apply] at h
    simpa only [mul_one] using h
  calc ∑ j : Fin (k + 1), Dynamics.delayExpandCoeffs a (m + 1) j * xbar
      = (∑ j : Fin (k + 1), Dynamics.delayExpandCoeffs a (m + 1) j) * xbar :=
          (Finset.sum_mul _ _ _).symm
    _ = 1 * xbar := by rw [h1]
    _ = xbar := one_mul xbar

/-- Example 3.8 coefficients `![a0, -(a0^2 + a0 + 1), a2]` on `Fin 3 → ℝ`. -/
noncomputable def ex37Coeffs (a0 a2 : ℝ) : Fin 3 → ℝ := ![a0, -(a0 ^ 2 + a0 + 1), a2]

/-- Verification of Example 3.8: for `a = ex37Coeffs a0 a2`,
- $\beta_0 = a_0$, $\beta_1 = -1$, $\beta_2 = a_2 - (a_0 + 1)(a_0^2 + a_0 + 1)$, and
  $\alpha_2 = a_2 - (a_0^2 + 1)$;
- when $a_2 \neq a_0^2 + 2$, $0$ is the unique fixed point of $F_0$;
- every $\bar{x} \in \mathbb{R}$ is a scalar fixed point of $F_2$;
- when $a_2 \neq a_0^2 + 2$ and $a_2 \neq (a_0 + 1)(a_0^2 + a_0 + 1) - 1$, $0$ is the unique fixed
  point of $F_3$. -/
theorem ex37_properties (a0 a2 : ℝ) :
    linearLeadingCumSum (ex37Coeffs a0 a2) 0 = a0 ∧
      linearLeadingCumSum (ex37Coeffs a0 a2) 1 = -1 ∧
      linearLeadingCumSum (ex37Coeffs a0 a2) 2 = a2 - (a0 + 1) * (a0 ^ 2 + a0 + 1) ∧
      linearRowSum (ex37Coeffs a0 a2) = a2 - (a0 ^ 2 + 1) ∧
      (a2 ≠ a0 ^ 2 + 2 → ∀ xbar : ℝ,
        Dynamics.IsScalarFixedPt (Dynamics.linearDelayOp (ex37Coeffs a0 a2)) xbar → xbar = 0) ∧
      (∀ xbar : ℝ,
        Dynamics.IsScalarFixedPt
          (Dynamics.delayExpand (Dynamics.linearDelayOp (ex37Coeffs a0 a2)) 2) xbar) ∧
      (a2 ≠ a0 ^ 2 + 2 → a2 ≠ (a0 + 1) * (a0 ^ 2 + a0 + 1) - 1 → ∀ xbar : ℝ,
        Dynamics.IsScalarFixedPt
          (Dynamics.delayExpand (Dynamics.linearDelayOp (ex37Coeffs a0 a2)) 3) xbar →
          xbar = 0) := by
  let a := ex37Coeffs a0 a2
  have ha0 : a 0 = a0 := rfl
  have ha1 : a 1 = -(a0 ^ 2 + a0 + 1) := rfl
  have ha2 : a 2 = a2 := rfl
  have hb00 : Dynamics.delayExpandCoeffs a 0 0 = a0 := by simp [a, ha0]
  have hb01 : Dynamics.delayExpandCoeffs a 0 1 = -(a0 ^ 2 + a0 + 1) := by simp [a, ha1]
  have hb02 : Dynamics.delayExpandCoeffs a 0 2 = a2 := by simp [a, ha2]
  have hstep (m : ℕ) :
      Dynamics.delayExpandCoeffs a (m + 1) 0 =
          a0 * Dynamics.delayExpandCoeffs a m 0 + Dynamics.delayExpandCoeffs a m 1 ∧
        Dynamics.delayExpandCoeffs a (m + 1) 1 =
          -(a0 ^ 2 + a0 + 1) * Dynamics.delayExpandCoeffs a m 0 +
            Dynamics.delayExpandCoeffs a m 2 ∧
        Dynamics.delayExpandCoeffs a (m + 1) 2 = a2 * Dynamics.delayExpandCoeffs a m 0 := by
    have h0 := Dynamics.delayExpandCoeffs_succ_castSucc a m (0 : Fin 2)
    have h1 := Dynamics.delayExpandCoeffs_succ_castSucc a m (1 : Fin 2)
    have h2 := Dynamics.delayExpandCoeffs_succ_last a m
    change Dynamics.delayExpandCoeffs a (m + 1) 0 =
      a 0 * Dynamics.delayExpandCoeffs a m 0 + Dynamics.delayExpandCoeffs a m 1 at h0
    change Dynamics.delayExpandCoeffs a (m + 1) 1 =
      a 1 * Dynamics.delayExpandCoeffs a m 0 + Dynamics.delayExpandCoeffs a m 2 at h1
    change Dynamics.delayExpandCoeffs a (m + 1) 2 =
      a 2 * Dynamics.delayExpandCoeffs a m 0 at h2
    rw [h0, h1, h2, ha0, ha1, ha2]
    exact ⟨rfl, rfl, rfl⟩
  have hb10 : Dynamics.delayExpandCoeffs a 1 0 = -(a0 + 1) := by
    rw [(hstep 0).1, hb00, hb01]; ring
  have hb11 : Dynamics.delayExpandCoeffs a 1 1 = -(a0 ^ 2 + a0 + 1) * a0 + a2 := by
    rw [(hstep 0).2.1, hb00, hb02]
  have hb20 : Dynamics.delayExpandCoeffs a 2 0 =
      a2 - (a0 + 1) * (a0 ^ 2 + a0 + 1) + 1 := by
    rw [(hstep 1).1, hb10, hb11]; ring
  have hβ0 : linearLeadingCumSum a 0 = a0 := by
    rw [linearLeadingCumSum, Finset.sum_range_one, hb00]
  have hβ1 : linearLeadingCumSum a 1 = -1 := by
    rw [linearLeadingCumSum, Finset.sum_range_succ, Finset.sum_range_one, hb00, hb10]; ring
  have hβ2 : linearLeadingCumSum a 2 = a2 - (a0 + 1) * (a0 ^ 2 + a0 + 1) := by
    rw [linearLeadingCumSum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hb00, hb10, hb20]; ring
  have hα : linearRowSum a = a2 - (a0 ^ 2 + 1) := by
    rw [linearRowSum, Fin.sum_univ_three, ha0, ha1, ha2]; ring
  refine ⟨hβ0, hβ1, hβ2, hα, ?_, ?_, ?_⟩
  · intro hne xbar hx
    rw [Dynamics.isScalarFixedPt_iff, Dynamics.linearDelayOp_apply] at hx
    have hsum : (∑ j : Fin 3, a j * xbar) = (linearRowSum a) * xbar := by
      rw [linearRowSum, Finset.sum_mul]
    rw [hsum, hα] at hx
    have hdiff : (a2 - (a0 ^ 2 + 1) - 1) * xbar = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (by intro heq; apply hne; linarith)
  · exact fun xbar ↦ isScalarFixedPt_linearDelay_of_leadingCumSum_eq_neg_one hβ1 xbar
  · intro hne1 hne2 xbar hx
    rw [Dynamics.isScalarFixedPt_iff, Dynamics.delayExpand_linearDelayOp,
      Dynamics.linearDelayOp_apply] at hx
    have hones := delayExpand_linearDelayOp_ones_succ a 2
    rw [Dynamics.delayExpand_linearDelayOp, Dynamics.linearDelayOp_apply] at hones
    simp only [mul_one] at hones
    have hsum : (∑ j : Fin 3, Dynamics.delayExpandCoeffs a 3 j * xbar) =
        ((linearRowSum a - 1) * (1 + linearLeadingCumSum a 2) + 1) * xbar := by
      rw [← Finset.sum_mul, hones]
    rw [hsum, hα, hβ2] at hx
    have hdiff : ((a2 - (a0 ^ 2 + 1) - 1) * (1 + (a2 - (a0 + 1) * (a0 ^ 2 + a0 + 1)))) * xbar =
        0 := by linarith
    rcases mul_eq_zero.mp hdiff with hfac | hx0
    · rcases mul_eq_zero.mp hfac with hf1 | hf2
      · exfalso; apply hne1; linarith
      · exfalso; apply hne2; linarith
    · exact hx0

end LinearEquilibria

end Papers.arxiv_2505_11372
