module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, Tren M.
   J. T. Baltussen, W. P. M. H. Heemels, "Data-Driven Stabilization Using Prior Knowledge on
   Stabilizability and Controllability", arXiv:2510.25452 (v1),
   https://arxiv.org/abs/2510.25452, DOI: https://doi.org/10.1109/TAC.2026.3740618. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Papers.arxiv_2510_25452.Defs
public import Papers.arxiv_2510_25452.LMIStabilization
public import Papers.arxiv_2510_25452.RankDeficientPartition

import PaperLib.Analysis.Complex.UnitDiskStability
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.DiscreteLyapunov.DiscreteKYPBase
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Numerical Example: Data-Driven Stabilization of a Three-Tank System

This module formalizes the three-tank numerical example for `arXiv:2510.25452v1` (*Data-Driven
Stabilization Using Prior Knowledge on Stabilizability and Controllability*, Section V):

1. **Continuous-time model `(ex3Ac, ex3Bc)`**: uncontrollable due to the one-way gravity drain
   from tank 3 to tank 2 (`not_isControllable_ex3Ac_ex3Bc`), yet continuously stabilizable
   (`isContinuousStabilizable_ex3Ac_ex3Bc` via `ex3Kc`).
2. **Displayed 4-decimal ZOH pair `(ex3Apaper, ex3Bpaper)` and gain `ex3K`**: uncontrollable
   (`ex3Apaper_ex3Bpaper_not_mem_sigmaCont`) and stabilized by `ex3K`
   (`ex3Apaper_closedLoop_isSchurStable`, `ex3Apaper_ex3Bpaper_mem_sigmaStab`).
3. **Exact ZOH discretization `(ex3AZoh, ex3BZoh)` at sampling time `h = 1 / 10`**: explicit row-3
   dynamics (`ex3AZoh_two_zero`, `ex3AZoh_two_one`, `ex3AZoh_two_two`, `ex3BZoh_two_zero`),
   Taylor power-series expansion (`ex3BZoh_eq_tsum`), degree-5 Taylor truncation bounds
   `≤ 10⁻⁶` against `(ex3ATaylor5, ex3BTaylor5)` and `≤ 10⁻⁴` against `(ex3Apaper, ex3Bpaper)`,
   uncontrollability, and Schur stabilization via `ex3K`.
4. **Exact ZOH open-loop trajectory (`T = 5`)**: `(ex3XZohMinus, ex3Uminus, ex3XZohPlus)` is
   consistent with `(ex3AZoh, ex3BZoh)` (`ex3AZoh_ex3BZoh_mem_sigmaD_ex3XZoh`), has
   `rank X_- = 2 < 3` (`rank_ex3XZohMinus`), admits the row-space decomposition `S = I`
   (`isRowSpaceDecomp_ex3XZohMinus`), satisfies the rank-deficient range conditions
   (`satisfiesRankDeficientRangeCond_ex3XZoh`), fails standard informativity for stabilization
   (`not_isInformativeForStabilization_ex3XZoh`), is $\Sigma_{\mathrm{stab}}$-informative
   (`isPkInformative_sigmaStab_ex3XZoh`), admits a feasible reduced-order LMI
   (`exists_lmi_ex3XZoh`), and is stabilized for every `(A, B) ∈ SigmaD ∩ SigmaStab` by the
   explicit gain `ex3K` (`ex3K_isSchurStable_of_mem_sigmaD_inter_sigmaStab_ex3XZoh`).
5. **Displayed 4-decimal trajectory table and rounded LMI solution**: `ex3XminusTable`,
   `ex3XplusTable`, `ex3XhatMinusTable`, and `ex3ThetaPaper` satisfy the same rank and range
   conditions and agree with the exact ZOH trajectory within `10⁻⁴`
   (`abs_ex3XZohMinus_sub_ex3XminusTable_le`, `abs_ex3XZohPlus_sub_ex3XplusTable_le`). Note that
   treating the 4-decimal rounded table without rounding tolerance yields an empty unrounded
   consistent set (`sigmaD_ex3Table_eq_empty`) because `rank [XhatMinus; Uminus] = 3 < 5`
   overdetermines `(A₁₁, B₁)` across the five rounded columns; hence data-consistency and gain
   soundness are proved on the exact ZOH trajectory `(ex3XZohMinus, ex3Uminus, ex3XZohPlus)`.

All declarations are proved under standard Lean axioms.

## Source correspondence

Corresponds to `examples.tex:1-109` (`\label{fig:three_tank}`,
equations `(24)-(35)`, the `T = 5` input-state table, the rounded LMI matrix $\Theta$, and
feedback gain $K = [-2.7728\ \ -9.7123\ \ 0]$).
-/

public section

namespace Papers.arxiv_2510_25452

open scoped Matrix

/-! ### 1. Structural helper lemmas -/

section Helpers

private lemma pow_row_two_of_row_two_zero (A : Matrix (Fin 3) (Fin 3) ℝ)
    (h20 : A 2 0 = 0) (h21 : A 2 1 = 0) (k : ℕ) :
    (A ^ k) 2 0 = 0 ∧ (A ^ k) 2 1 = 0 ∧ (A ^ k) 2 2 = (A 2 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨ih0, ih1, ih2⟩
    have hmul : ∀ j : Fin 3, (A ^ (k + 1)) 2 j = A 2 2 * (A ^ k) 2 j := fun j ↦ by
      rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_three, h20, h21]; ring
    exact ⟨by rw [hmul 0, ih0, mul_zero], by rw [hmul 1, ih1, mul_zero],
      by rw [hmul 2, ih2, pow_succ']⟩

private lemma not_isControllable_of_row_two_zero (A : Matrix (Fin 3) (Fin 3) ℝ)
    (B : Matrix (Fin 3) (Fin 1) ℝ) (hA0 : A 2 0 = 0) (hA1 : A 2 1 = 0) (hB : B 2 0 = 0) :
    ¬ Matrix.IsControllable A B := by
  intro hctrl
  have hle : Matrix.reachableSubmodule A B ≤
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) := by
    rw [Matrix.reachableSubmodule_def]
    refine iSup_le fun k ↦ ?_
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.proj_apply, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_one]
    have hpow := pow_row_two_of_row_two_zero A hA0 hA1 k
    have hAB : (A ^ k * B) 2 0 = 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_three, hpow.1, hpow.2.1, hB]; ring
    simp [hAB]
  have hmem : Pi.single (2 : Fin 3) (1 : ℝ) ∈ Matrix.reachableSubmodule A B := by
    rw [Matrix.isControllable_iff.mp hctrl]; exact Submodule.mem_top
  have hzero := hle hmem
  rw [LinearMap.mem_ker, LinearMap.proj_apply, Pi.single_eq_same] at hzero
  exact one_ne_zero hzero

private lemma isSchurStable_fin_two_of_box (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h00l : (936 : ℝ) / 1000 ≤ M 0 0) (h00u : M 0 0 ≤ 937 / 1000)
    (h01l : (23 : ℝ) / 1000 ≤ M 0 1) (h01u : M 0 1 ≤ 25 / 1000)
    (h10l : (-224 : ℝ) / 1000 ≤ M 1 0) (h10u : M 1 0 ≤ -223 / 1000)
    (h11l : (4 : ℝ) / 1000 ≤ M 1 1) (h11u : M 1 1 ≤ 5 / 1000) :
    M.IsSchurStable := by
  rw [Matrix.isSchurStable_fin_two_iff]
  have htr : M.trace = M 0 0 + M 1 1 := Matrix.trace_fin_two M
  have hdet : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M
  exact ⟨by nlinarith, by nlinarith, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩

private lemma isSchurStable_fin_three_of_block (M : Matrix (Fin 3) (Fin 3) ℝ)
    (h20 : M 2 0 = 0) (h21 : M 2 1 = 0)
    (h11 : (M.submatrix Fin.castSucc Fin.castSucc).IsSchurStable) (h22 : |M 2 2| < 1) :
    M.IsSchurStable := by
  let e : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSumFinEquiv
  let Mblk : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := M.submatrix e e
  have hblk : Mblk = Matrix.fromBlocks (M.submatrix Fin.castSucc Fin.castSucc)
      Mblk.toBlocks₁₂ 0 Mblk.toBlocks₂₂ := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · simp only [Mblk, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      fin_cases i; fin_cases j <;> [exact h20; exact h21]
    · rfl
  have h22_val : Mblk.toBlocks₂₂ 0 0 = M 2 2 := by
    change Mblk (Sum.inr 0) (Sum.inr 0) = M 2 2
    have hidx : finSumFinEquiv (Sum.inr (0 : Fin 1)) = (2 : Fin 3) := by decide
    simp [Mblk, e, hidx]
  have h22' : Mblk.toBlocks₂₂.IsSchurStable := by
    rw [Matrix.isSchurStable_fin_one_iff, h22_val]; exact h22
  have hMblk : Mblk.IsSchurStable := by
    rw [hblk, Matrix.isSchurStable_fromBlocks_zero₂₁]; exact ⟨h11, h22'⟩
  have hreidx : Matrix.reindex e.symm e.symm M = Mblk := by
    ext i j; simp [Mblk, Matrix.reindex_apply]
  exact (Matrix.isSchurStable_reindex e.symm M).mp (hreidx ▸ hMblk)

end Helpers

/-! ### 2. Continuous-time three-tank model `(ex3Ac, ex3Bc)` -/

section ContinuousTimeModel

/-- Continuous-time state matrix $A_c \in \mathbb{R}^{3 \times 3}$ of the three-tank system
with $a_1 = a_2 = a_3 = 1$, $k_{01} = 0.1$, $k_{12} = 0.5$, and $k_{23} = 0.5$. -/
noncomputable def ex3Ac : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-3 / 5, 1 / 2, 0], ![1 / 2, -1 / 2, 1 / 2], ![0, 0, -1 / 2]]

/-- Definitional unfolding of `ex3Ac`. -/
theorem ex3Ac_def :
    ex3Ac =
      Matrix.of ![![(-3 / 5 : ℝ), 1 / 2, 0], ![1 / 2, -1 / 2, 1 / 2], ![0, 0, -1 / 2]] := by
  rfl

/-- Entrywise evaluation of `ex3Ac`. -/
@[simp, grind =]
theorem ex3Ac_apply (i j : Fin 3) :
    ex3Ac i j =
      ![![(-3 / 5 : ℝ), 1 / 2, 0], ![1 / 2, -1 / 2, 1 / 2], ![0, 0, -1 / 2]] i j := by
  rfl

/-- Continuous-time input matrix $B_c = [0\ \ 1\ \ 0]^\top \in \mathbb{R}^{3 \times 1}$. -/
def ex3Bc : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![0], ![1], ![0]]

/-- Definitional unfolding of `ex3Bc`. -/
theorem ex3Bc_def : ex3Bc = Matrix.of ![![(0 : ℝ)], ![1], ![0]] := by rfl

/-- Entrywise evaluation of `ex3Bc`. -/
@[simp, grind =]
theorem ex3Bc_apply (i : Fin 3) (j : Fin 1) :
    ex3Bc i j = ![![(0 : ℝ)], ![1], ![0]] i j := by rfl

/-- Continuous-time stabilizing feedback gain $K_c = [-1\ \ -1\ \ 0]$. -/
def ex3Kc : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![-1, -1, 0]]

/-- Definitional unfolding of `ex3Kc`. -/
theorem ex3Kc_def : ex3Kc = Matrix.of ![![(-1 : ℝ), -1, 0]] := by rfl

/-- Entrywise evaluation of `ex3Kc`. -/
@[simp, grind =]
theorem ex3Kc_apply (i : Fin 1) (j : Fin 3) :
    ex3Kc i j = ![![(-1 : ℝ), -1, 0]] i j := by rfl

/-- The continuous-time state matrix `ex3Ac` has determinant `-1 / 40` and is invertible. -/
theorem det_ex3Ac : ex3Ac.det = -1 / 40 := by
  rw [Matrix.det_fin_three]; simp; norm_num

/-- The continuous-time three-tank pair `(ex3Ac, ex3Bc)` is not controllable. -/
theorem not_isControllable_ex3Ac_ex3Bc : ¬ Matrix.IsControllable ex3Ac ex3Bc :=
  not_isControllable_of_row_two_zero ex3Ac ex3Bc (by simp) (by simp) (by simp)

/-- The continuous-time three-tank pair `(ex3Ac, ex3Bc)` is continuously stabilizable,
witnessed by `ex3Kc`. -/
theorem isContinuousStabilizable_ex3Ac_ex3Bc : Matrix.IsContinuousStabilizable ex3Ac ex3Bc := by
  rw [Matrix.isContinuousStabilizable_iff]
  refine ⟨ex3Kc, ?_⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := ex3Ac + ex3Bc * ex3Kc
  have hM : M =
      Matrix.of ![![(-3 / 5 : ℝ), 1 / 2, 0], ![-1 / 2, -3 / 2, 1 / 2], ![0, 0, -1 / 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply] <;> norm_num
  rw [show ex3Ac + ex3Bc * ex3Kc = M from rfl, hM, Matrix.isHurwitzStable_fin_three_iff_entries,
    Matrix.trace_fin_three, Matrix.det_fin_three]
  simp; norm_num

end ContinuousTimeModel

/-! ### 3. Displayed 4-decimal discrete-time pair `(ex3Apaper, ex3Bpaper)` and gain `ex3K` -/

section DisplayedDiscreteModel

/-- Displayed 4-decimal ZOH state matrix $A_{\mathrm{true}}$ from `(24)-(35)`. -/
noncomputable def ex3Apaper : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![9429 / 10000, 473 / 10000, 12 / 10000],
      ![473 / 10000, 9524 / 10000, 476 / 10000], ![0, 0, 9512 / 10000]]

/-- Definitional unfolding of `ex3Apaper`. -/
theorem ex3Apaper_def :
    ex3Apaper = Matrix.of
      ![![(9429 / 10000 : ℝ), 473 / 10000, 12 / 10000],
        ![473 / 10000, 9524 / 10000, 476 / 10000], ![0, 0, 9512 / 10000]] := by rfl

/-- Entrywise evaluation of `ex3Apaper`. -/
@[simp, grind =]
theorem ex3Apaper_apply (i j : Fin 3) :
    ex3Apaper i j =
      ![![(9429 / 10000 : ℝ), 473 / 10000, 12 / 10000],
        ![473 / 10000, 9524 / 10000, 476 / 10000], ![0, 0, 9512 / 10000]] i j := by rfl

/-- Displayed 4-decimal ZOH input matrix $B_{\mathrm{true}}$ from `(24)-(35)`. -/
noncomputable def ex3Bpaper : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of ![![24 / 10000], ![976 / 10000], ![0]]

/-- Definitional unfolding of `ex3Bpaper`. -/
theorem ex3Bpaper_def :
    ex3Bpaper = Matrix.of ![![(24 / 10000 : ℝ)], ![976 / 10000], ![0]] := by rfl

/-- Entrywise evaluation of `ex3Bpaper`. -/
@[simp, grind =]
theorem ex3Bpaper_apply (i : Fin 3) (j : Fin 1) :
    ex3Bpaper i j = ![![(24 / 10000 : ℝ)], ![976 / 10000], ![0]] i j := by rfl

/-- Stabilizing state-feedback gain $K = [-2.7728\ \ -9.7123\ \ 0]$. -/
noncomputable def ex3K : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of ![![-27728 / 10000, -97123 / 10000, 0]]

/-- Definitional unfolding of `ex3K`. -/
theorem ex3K_def :
    ex3K = Matrix.of ![![(-27728 / 10000 : ℝ), -97123 / 10000, 0]] := by rfl

/-- Entrywise evaluation of `ex3K`. -/
@[simp, grind =]
theorem ex3K_apply (i : Fin 1) (j : Fin 3) :
    ex3K i j = ![![(-27728 / 10000 : ℝ), -97123 / 10000, 0]] i j := by rfl

/-- Reduced-order stabilizing gain $K_1 = [-2.7728\ \ -9.7123]$. -/
noncomputable def ex3K1 : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![-27728 / 10000, -97123 / 10000]]

/-- Definitional unfolding of `ex3K1`. -/
theorem ex3K1_def : ex3K1 = Matrix.of ![![(-27728 / 10000 : ℝ), -97123 / 10000]] := by rfl

/-- Entrywise evaluation of `ex3K1`. -/
@[simp, grind =]
theorem ex3K1_apply (i : Fin 1) (j : Fin 2) :
    ex3K1 i j = ![![(-27728 / 10000 : ℝ), -97123 / 10000]] i j := by rfl

/-- The displayed discrete-time pair `(ex3Apaper, ex3Bpaper)` is not controllable. -/
theorem ex3Apaper_ex3Bpaper_not_mem_sigmaCont : (ex3Apaper, ex3Bpaper) ∉ SigmaCont 3 1 := by
  rw [mem_sigmaCont_iff]
  exact not_isControllable_of_row_two_zero ex3Apaper ex3Bpaper (by simp) (by simp) (by simp)

/-- The closed-loop matrix `ex3Apaper + ex3Bpaper * ex3K` is Schur stable. -/
theorem ex3Apaper_closedLoop_isSchurStable : (ex3Apaper + ex3Bpaper * ex3K).IsSchurStable := by
  refine isSchurStable_fin_three_of_block (ex3Apaper + ex3Bpaper * ex3K)
    (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply]) ?_
    (by simp [Matrix.mul_apply]; norm_num)
  refine isSchurStable_fin_two_of_box _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [Matrix.mul_apply] <;> norm_num

/-- The displayed discrete-time pair `(ex3Apaper, ex3Bpaper)` lies in `SigmaStab 3 1`. -/
theorem ex3Apaper_ex3Bpaper_mem_sigmaStab : (ex3Apaper, ex3Bpaper) ∈ SigmaStab 3 1 :=
  mem_sigmaStab_iff_exists_add.mpr ⟨ex3K, ex3Apaper_closedLoop_isSchurStable⟩

end DisplayedDiscreteModel

/-! ### 4. Exact ZOH discretization `(ex3AZoh, ex3BZoh)` and Taylor bounds -/

section ExactZohModel

/-- Exact ZOH discrete-time state matrix $A_{\mathrm{ZOH}} = \exp(\tfrac{1}{10} A_c)$. -/
noncomputable def ex3AZoh : Matrix (Fin 3) (Fin 3) ℝ :=
  NormedSpace.exp ((1 / 10 : ℝ) • ex3Ac)

/-- Definitional unfolding of `ex3AZoh`. -/
theorem ex3AZoh_def : ex3AZoh = NormedSpace.exp ((1 / 10 : ℝ) • ex3Ac) := by rfl

/-- Entrywise evaluation of `ex3AZoh`. -/
@[simp, grind =]
theorem ex3AZoh_apply (i j : Fin 3) :
    ex3AZoh i j = NormedSpace.exp ((1 / 10 : ℝ) • ex3Ac) i j := by rfl

/-- Exact ZOH discrete-time input matrix
$B_{\mathrm{ZOH}} = A_c^{-1} (A_{\mathrm{ZOH}} - I) B_c$. -/
noncomputable def ex3BZoh : Matrix (Fin 3) (Fin 1) ℝ :=
  ex3Ac⁻¹ * (ex3AZoh - 1) * ex3Bc

/-- Definitional unfolding of `ex3BZoh`. -/
theorem ex3BZoh_def : ex3BZoh = ex3Ac⁻¹ * (ex3AZoh - 1) * ex3Bc := by rfl

/-- Entrywise evaluation of `ex3BZoh`. -/
@[simp, grind =]
theorem ex3BZoh_apply (i : Fin 3) (j : Fin 1) :
    ex3BZoh i j = (ex3Ac⁻¹ * (ex3AZoh - 1) * ex3Bc : Matrix (Fin 3) (Fin 1) ℝ) i j := by rfl

/-- Degree-`5` Taylor partial sum $\sum_{k=0}^4 \frac{1}{k!} (\tfrac{1}{10} A_c)^k$ for
`ex3AZoh`. -/
noncomputable def ex3ATaylor5 : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ k ∈ Finset.range 5, ((k.factorial : ℝ)⁻¹ • (((1 / 10 : ℝ) • ex3Ac) ^ k))

/-- Definitional unfolding of `ex3ATaylor5`. -/
theorem ex3ATaylor5_def :
    ex3ATaylor5 =
      ∑ k ∈ Finset.range 5, ((k.factorial : ℝ)⁻¹ • (((1 / 10 : ℝ) • ex3Ac) ^ k)) := by rfl

/-- Entrywise evaluation of `ex3ATaylor5`. -/
@[simp, grind =]
theorem ex3ATaylor5_apply (i j : Fin 3) :
    ex3ATaylor5 i j =
      ∑ k ∈ Finset.range 5, (k.factorial : ℝ)⁻¹ * (((1 / 10 : ℝ) • ex3Ac) ^ k) i j := by
  rw [ex3ATaylor5_def, Matrix.sum_apply]
  simp [Matrix.smul_apply, smul_eq_mul]

/-- Degree-`5` Taylor partial sum
$\sum_{k=0}^4 \frac{1}{(k+1)!} (\tfrac{1}{10})^{k+1} A_c^k B_c$ for `ex3BZoh`. -/
noncomputable def ex3BTaylor5 : Matrix (Fin 3) (Fin 1) ℝ :=
  ∑ k ∈ Finset.range 5,
    ((((k + 1).factorial : ℝ)⁻¹ * (1 / 10 : ℝ) ^ (k + 1)) • (ex3Ac ^ k * ex3Bc))

/-- Definitional unfolding of `ex3BTaylor5`. -/
theorem ex3BTaylor5_def :
    ex3BTaylor5 = ∑ k ∈ Finset.range 5,
      ((((k + 1).factorial : ℝ)⁻¹ * (1 / 10 : ℝ) ^ (k + 1)) • (ex3Ac ^ k * ex3Bc)) := by rfl

/-- Entrywise evaluation of `ex3BTaylor5`. -/
@[simp, grind =]
theorem ex3BTaylor5_apply (i : Fin 3) (j : Fin 1) :
    ex3BTaylor5 i j = ∑ k ∈ Finset.range 5,
      (((k + 1).factorial : ℝ)⁻¹ * (1 / 10 : ℝ) ^ (k + 1)) * (ex3Ac ^ k * ex3Bc) i j := by
  rw [ex3BTaylor5_def, Matrix.sum_apply]
  simp [Matrix.smul_apply, smul_eq_mul]

private noncomputable def ex3H : Matrix (Fin 3) (Fin 3) ℝ := (1 / 10 : ℝ) • ex3Ac

private lemma ex3H_eq :
    ex3H =
      Matrix.of ![![(-3 / 50 : ℝ), 1 / 20, 0], ![1 / 20, -1 / 20, 1 / 20], ![0, 0, -1 / 20]] :=
  by ext i j; fin_cases i <;> fin_cases j <;> simp [ex3H] <;> norm_num

private lemma ex3H_pow_two :
    ex3H ^ 2 = Matrix.of ![![(61 / 10000 : ℝ), -11 / 2000, 1 / 400],
      ![-11 / 2000, 1 / 200, -1 / 200], ![0, 0, 1 / 400]] := by
  rw [pow_two]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex3H_eq, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma ex3H_pow_three :
    ex3H ^ 3 = Matrix.of ![![(-641 / 1000000 : ℝ), 29 / 50000, -1 / 2500],
      ![29 / 50000, -21 / 40000, 1 / 2000], ![0, 0, -1 / 8000]] := by
  have h3 : ex3H ^ 3 = ex3H ^ 2 * ex3H := pow_succ ex3H 2
  rw [h3, ex3H_pow_two]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex3H_eq, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma ex3H_pow_four :
    ex3H ^ 4 = Matrix.of ![![(3373 / 50000000 : ℝ), -1221 / 20000000, 49 / 1000000],
      ![-1221 / 20000000, 221 / 4000000, -41 / 800000], ![0, 0, 1 / 160000]] := by
  have h4 : ex3H ^ 4 = ex3H ^ 3 * ex3H := pow_succ ex3H 3
  rw [h4, ex3H_pow_three]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex3H_eq, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma ex3ATaylor5_eq :
    ex3ATaylor5 = Matrix.of
      ![![(377178391 / 400000000 : ℝ), 22725179 / 480000000, 9483 / 8000000],
        ![22725179 / 480000000, 91431821 / 96000000, 913559 / 19200000],
        ![0, 0, 3652721 / 3840000]] := by
  ext i j
  have h1 : (1 / 10 : ℝ) • ex3Ac = ex3H := rfl
  rw [ex3ATaylor5_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [h1, pow_zero, pow_one, ex3H_pow_two, ex3H_pow_three, ex3H_pow_four]
  fin_cases i <;> fin_cases j <;> simp [ex3H_eq, Nat.factorial] <;> norm_num

private lemma mul_ex3Bc_eq (M : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    (M * ex3Bc) i 0 = M i 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]; simp

private lemma ex3BTaylor5_eq :
    ex3BTaylor5 = Matrix.of ![![(19285593 / 8000000000 : ℝ)], ![156129907 / 1600000000], ![0]] :=
  by
  ext i j; obtain rfl : j = 0 := Fin.eq_zero j
  have hAc : ex3Ac = (10 : ℝ) • ex3H := by ext a b; simp [ex3H]
  have hpow : ∀ k : ℕ, (ex3Ac ^ k * ex3Bc) i 0 = (10 : ℝ) ^ k * (ex3H ^ k) i 1 := fun k ↦ by
    rw [mul_ex3Bc_eq, hAc, smul_pow, Matrix.smul_apply, smul_eq_mul]
  have hsum : ex3BTaylor5 i 0 = ∑ k ∈ Finset.range 5,
      (((k + 1).factorial : ℝ)⁻¹ * (1 / 10 : ℝ) ^ (k + 1)) * ((10 : ℝ) ^ k * (ex3H ^ k) i 1) := by
    rw [ex3BTaylor5_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hpow k]
  rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one, ex3H_pow_two, ex3H_pow_three, ex3H_pow_four]
  fin_cases i <;> simp [ex3H_eq, Nat.factorial, Matrix.one_apply] <;> norm_num

private lemma ex3H_pow_row_two (k : ℕ) :
    (ex3H ^ k) 2 0 = 0 ∧ (ex3H ^ k) 2 1 = 0 ∧ (ex3H ^ k) 2 2 = (-1 / 20 : ℝ) ^ k := by
  have hpow := pow_row_two_of_row_two_zero ex3H (by simp [ex3H_eq]) (by simp [ex3H_eq]) k
  simpa [ex3H_eq] using hpow

/-- Entry `(2, 0)` of the exact ZOH state matrix `ex3AZoh` is `0`. -/
theorem ex3AZoh_two_zero : ex3AZoh 2 0 = 0 := by
  have hs := Matrix.exp_series_hasSum_exp_apply ex3H 2 0
  have hz : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (ex3H ^ k) 2 0) = 0 := by
    ext k; simp [(ex3H_pow_row_two k).1]
  rw [hz] at hs; exact hs.unique hasSum_zero

/-- Entry `(2, 1)` of the exact ZOH state matrix `ex3AZoh` is `0`. -/
theorem ex3AZoh_two_one : ex3AZoh 2 1 = 0 := by
  have hs := Matrix.exp_series_hasSum_exp_apply ex3H 2 1
  have hz : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (ex3H ^ k) 2 1) = 0 := by
    ext k; simp [(ex3H_pow_row_two k).2.1]
  rw [hz] at hs; exact hs.unique hasSum_zero

/-- Entry `(2, 2)` of the exact ZOH state matrix `ex3AZoh` equals `Real.exp (-1 / 20)`. -/
theorem ex3AZoh_two_two : ex3AZoh 2 2 = Real.exp (-1 / 20) := by
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ (-1 / 20 : ℝ))
  have hpow : ∀ k : ℕ, (ex3H ^ k) 2 2 = (D ^ k) 0 0 := fun k ↦ by
    rw [(ex3H_pow_row_two k).2.2, Matrix.diagonal_pow]; simp
  have heq := Matrix.exp_apply_eq_of_forall_pow_apply_eq ex3H D 2 2 0 0 hpow
  dsimp only [D] at heq
  simpa [ex3AZoh_apply, ex3H, Matrix.exp_diagonal, Real.exp_eq_exp_ℝ] using heq

/-- The uncontrollable ZOH eigenvalue `ex3AZoh 2 2` has magnitude strictly less than `1`. -/
theorem abs_ex3AZoh_two_two_lt_one : |ex3AZoh 2 2| < 1 := by
  rw [ex3AZoh_two_two, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; norm_num

/-- Entry `(2, 0)` of the exact ZOH input matrix `ex3BZoh` is `0`. -/
theorem ex3BZoh_two_zero : ex3BZoh 2 0 = 0 := by
  have hdet : IsUnit ex3Ac.det := isUnit_iff_ne_zero.mpr (by rw [det_ex3Ac]; norm_num)
  have hmul : ex3Ac * ex3BZoh = (ex3AZoh - 1) * ex3Bc := by
    rw [ex3BZoh_def, Matrix.mul_assoc, ← Matrix.mul_assoc ex3Ac ex3Ac⁻¹,
      Matrix.mul_nonsing_inv ex3Ac hdet, Matrix.one_mul]
  have hrow := congrFun (congrFun hmul 2) 0
  have h20 : ex3Ac 2 0 = 0 := by simp
  have h21 : ex3Ac 2 1 = 0 := by simp
  have h22 : ex3Ac 2 2 = -1 / 2 := by simp
  rw [Matrix.mul_apply, Fin.sum_univ_three, h20, h21, h22, mul_ex3Bc_eq, Matrix.sub_apply,
    Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1), sub_zero, ex3AZoh_two_one] at hrow
  linarith

private lemma abs_ex3H_pow_le (k : ℕ) (i j : Fin 3) : |(ex3H ^ k) i j| ≤ (3 / 20 : ℝ) ^ k := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    have hrow : ∑ m : Fin 3, |ex3H i m| ≤ 3 / 20 := by
      fin_cases i <;> simp [ex3H_eq, Fin.sum_univ_three] <;> norm_num
    calc |∑ m : Fin 3, ex3H i m * (ex3H ^ k) m j|
        ≤ ∑ m : Fin 3, |ex3H i m * (ex3H ^ k) m j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m : Fin 3, |ex3H i m| * |(ex3H ^ k) m j| :=
          Finset.sum_congr rfl fun m _ ↦ abs_mul _ _
      _ ≤ ∑ m : Fin 3, |ex3H i m| * (3 / 20 : ℝ) ^ k :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (ih m j) (abs_nonneg _)
      _ = (∑ m : Fin 3, |ex3H i m|) * (3 / 20 : ℝ) ^ k := (Finset.sum_mul _ _ _).symm
      _ ≤ (3 / 20 : ℝ) * (3 / 20 : ℝ) ^ k := mul_le_mul_of_nonneg_right hrow (by positivity)
      _ = (3 / 20 : ℝ) ^ (k + 1) := (pow_succ' _ k).symm

private lemma factorial_add_five_ge (k : ℕ) : 120 * 6 ^ k ≤ (k + 5).factorial := by
  induction k with
  | zero => simp [Nat.factorial]
  | succ k ih =>
    rw [show k + 1 + 5 = (k + 5) + 1 from by omega, Nat.factorial_succ, pow_succ']; nlinarith

private lemma geom_tail_bound {f : ℕ → ℝ} {s C r : ℝ} (hs : HasSum f s)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hf : ∀ k, |f k| ≤ C * r ^ k) : |s| ≤ C * (1 - r)⁻¹ := by
  have hsumG : Summable (fun k : ℕ ↦ C * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hsumF : Summable f := Summable.of_norm_bounded hsumG fun k ↦ by
    simpa [Real.norm_eq_abs] using hf k
  have hsumNorm : Summable (fun k ↦ ‖f k‖) := hsumF.norm
  rw [← hs.tsum_eq]
  calc |∑' k : ℕ, f k| = ‖∑' k : ℕ, f k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖f k‖ := norm_tsum_le_tsum_norm hsumNorm
    _ ≤ ∑' k : ℕ, C * r ^ k := hsumNorm.tsum_le_tsum (fun k ↦ by
        simpa [Real.norm_eq_abs] using hf k) hsumG
    _ = C * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]

/-- Power-series `HasSum` identity for each entry of `ex3BZoh`. -/
theorem hasSum_ex3BZoh_apply (i : Fin 3) :
    HasSum (fun k : ℕ ↦
        ((k + 1).factorial : ℝ)⁻¹ * (1 / 10 : ℝ) ^ (k + 1) * (ex3Ac ^ k * ex3Bc) i 0)
      (ex3BZoh i 0) := by
  let bTerm : Fin 3 → ℕ → ℝ :=
    fun m k ↦ ((k + 1).factorial : ℝ)⁻¹ * (1 / 10 : ℝ) * (ex3H ^ k) m 1
  have hbSum : ∀ m : Fin 3, Summable (bTerm m) := fun m ↦ by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (r := (3 / 20 : ℝ)) (by norm_num) (by norm_num)) fun k ↦ ?_
    rw [Real.norm_eq_abs]
    have hfac : ((k + 1).factorial : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _))
    have h1 : |((k + 1).factorial : ℝ)⁻¹ * (1 / 10 : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; nlinarith
    calc |bTerm m k|
        = |((k + 1).factorial : ℝ)⁻¹ * (1 / 10 : ℝ)| * |(ex3H ^ k) m 1| := abs_mul _ _
      _ ≤ 1 * (3 / 20 : ℝ) ^ k :=
          mul_le_mul h1 (abs_ex3H_pow_le k m 1) (abs_nonneg _) zero_le_one
      _ = (3 / 20 : ℝ) ^ k := one_mul _
  let Bmat : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun m _ ↦ ∑' k : ℕ, bTerm m k
  have hAcB : ex3Ac * Bmat = (ex3AZoh - 1) * ex3Bc := by
    ext r j; fin_cases j
    have hL : HasSum (fun k : ℕ ↦ ∑ m : Fin 3, ex3Ac r m * bTerm m k) ((ex3Ac * Bmat) r 0) := by
      rw [Matrix.mul_apply]; exact hasSum_sum fun m _ ↦ (hbSum m).hasSum.mul_left (ex3Ac r m)
    have hL_eq : (fun k : ℕ ↦ ∑ m : Fin 3, ex3Ac r m * bTerm m k) =
        (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ * (ex3H ^ (k + 1)) r 1) := by
      ext k
      have hterm : ∑ m : Fin 3, ex3Ac r m * bTerm m k =
          ((k + 1).factorial : ℝ)⁻¹ * ∑ m : Fin 3, ((1 / 10 : ℝ) * ex3Ac r m) * (ex3H ^ k) m 1 :=
        by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp [bTerm]; ring
      rw [hterm, pow_succ', Matrix.mul_apply]; rfl
    have hR : HasSum (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ * (ex3H ^ (k + 1)) r 1)
        (((ex3AZoh - 1) * ex3Bc : Matrix (Fin 3) (Fin 1) ℝ) r 0) := by
      have hH : ex3H = (1 / 10 : ℝ) • ex3Ac := rfl
      have hs := (Matrix.exp_series_hasSum_exp_apply ex3H r 1).congr_fun fun k ↦ by
        rw [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
      have hs1 := (hasSum_nat_add_iff' 1).mpr hs
      simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
        one_mul] at hs1
      have heq : NormedSpace.exp ex3H r 1 - (1 : Matrix (Fin 3) (Fin 3) ℝ) r 1 =
          ((ex3AZoh - 1) * ex3Bc : Matrix (Fin 3) (Fin 1) ℝ) r 0 := by
        rw [mul_ex3Bc_eq, Matrix.sub_apply, ex3AZoh_apply, hH]
      rwa [heq] at hs1
    rw [hL_eq] at hL; exact hL.unique hR
  have hdet : IsUnit ex3Ac.det := isUnit_iff_ne_zero.mpr (by rw [det_ex3Ac]; norm_num)
  have hBeq : Bmat = ex3BZoh := by
    calc Bmat = (ex3Ac⁻¹ * ex3Ac) * Bmat := by
          rw [Matrix.nonsing_inv_mul ex3Ac hdet, Matrix.one_mul]
      _ = ex3Ac⁻¹ * ((ex3AZoh - 1) * ex3Bc) := by rw [Matrix.mul_assoc, hAcB]
      _ = ex3BZoh := (Matrix.mul_assoc _ _ _).symm
  have hBi : ex3BZoh i 0 = ∑' k : ℕ, bTerm i k := by rw [← hBeq]; rfl
  have hhas := (hbSum i).hasSum
  rw [← hBi] at hhas
  refine hhas.congr_fun fun k ↦ ?_
  have hAc : ex3Ac = (10 : ℝ) • ex3H := by ext a b; simp [ex3H]
  rw [mul_ex3Bc_eq, hAc, smul_pow, Matrix.smul_apply, smul_eq_mul]
  have h10 : (1 / 10 : ℝ) ^ (k + 1) * (10 : ℝ) ^ k = 1 / 10 := by
    rw [pow_succ, mul_assoc, mul_comm (1 / 10 : ℝ) ((10 : ℝ) ^ k), ← mul_assoc, ← mul_pow]
    norm_num
  dsimp [bTerm]
  calc ((k + 1).factorial : ℝ)⁻¹ * (1 / 10 : ℝ) ^ (k + 1) * ((10 : ℝ) ^ k * (ex3H ^ k) i 1)
      = ((k + 1).factorial : ℝ)⁻¹ * ((1 / 10 : ℝ) ^ (k + 1) * (10 : ℝ) ^ k) *
          (ex3H ^ k) i 1 := by ring
    _ = ((k + 1).factorial : ℝ)⁻¹ * (1 / 10) * (ex3H ^ k) i 1 := by rw [h10]

/-- Power-series expansion `ex3BZoh = ∑' k, (((k+1)!⁻¹ * (1/10)^(k+1)) • (ex3Ac^k * ex3Bc))`. -/
theorem ex3BZoh_eq_tsum :
    ex3BZoh =
      ∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹ * (1 / 10 : ℝ) ^ (k + 1)) • (ex3Ac ^ k * ex3Bc) := by
  have hs : HasSum
      (fun k : ℕ ↦ (((k + 1).factorial : ℝ)⁻¹ * (1 / 10 : ℝ) ^ (k + 1)) • (ex3Ac ^ k * ex3Bc))
      ex3BZoh := by
    change HasSum
      (fun k i j ↦ ((((k + 1).factorial : ℝ)⁻¹ * (1 / 10 : ℝ) ^ (k + 1)) •
        (ex3Ac ^ k * ex3Bc)) i j)
      (fun i j ↦ ex3BZoh i j)
    rw [Pi.hasSum]; intro i; rw [Pi.hasSum]; intro j; obtain rfl : j = 0 := Fin.eq_zero j
    refine (hasSum_ex3BZoh_apply i).congr_fun fun k ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul]
  exact hs.tsum_eq.symm

/-- Degree-5 Taylor approximation error bound for `ex3AZoh`: `|ex3AZoh i j - ex3ATaylor5 i j| ≤
10⁻⁶` for all entries `(i, j)`. -/
theorem abs_ex3AZoh_sub_ex3ATaylor5_le (i j : Fin 3) :
    |ex3AZoh i j - ex3ATaylor5 i j| ≤ (10 : ℝ) ^ (-6 : ℤ) := by
  have hs := (Matrix.exp_series_hasSum_exp_apply ex3H i j).congr_fun fun k ↦ by
    rw [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
  have hs5 := (hasSum_nat_add_iff' 5).mpr hs
  have hpart : ∑ k ∈ Finset.range 5, (k.factorial : ℝ)⁻¹ * (ex3H ^ k) i j = ex3ATaylor5 i j := by
    rw [ex3ATaylor5_apply]; rfl
  rw [hpart] at hs5
  refine (geom_tail_bound hs5 (C := (3 / 20 : ℝ) ^ 5 / 120) (r := 1 / 40)
    (by norm_num) (by norm_num) fun k ↦ ?_).trans (by norm_num)
  have hfac : ((120 : ℝ) * 6 ^ k) ≤ ((k + 5).factorial : ℝ) := by
    exact_mod_cast factorial_add_five_ge k
  have hfac_inv : ((k + 5).factorial : ℝ)⁻¹ ≤ (120 : ℝ)⁻¹ * (6 : ℝ)⁻¹ ^ k :=
    (inv_anti₀ (by positivity) hfac).trans (by rw [mul_inv, inv_pow])
  have hpow : |(ex3H ^ (k + 5)) i j| ≤ (3 / 20 : ℝ) ^ 5 * (3 / 20 : ℝ) ^ k := by
    rw [← pow_add, add_comm 5 k]; exact abs_ex3H_pow_le (k + 5) i j
  calc |((k + 5).factorial : ℝ)⁻¹ * (ex3H ^ (k + 5)) i j|
      = ((k + 5).factorial : ℝ)⁻¹ * |(ex3H ^ (k + 5)) i j| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ ((120 : ℝ)⁻¹ * (6 : ℝ)⁻¹ ^ k) * ((3 / 20 : ℝ) ^ 5 * (3 / 20 : ℝ) ^ k) :=
        mul_le_mul hfac_inv hpow (abs_nonneg _) (by positivity)
    _ = ((3 / 20 : ℝ) ^ 5 / 120) * (1 / 40 : ℝ) ^ k := by
        rw [show (1 / 40 : ℝ) = (6 : ℝ)⁻¹ * (3 / 20) by norm_num, mul_pow]; ring

/-- Degree-5 Taylor approximation error bound for `ex3BZoh`: `|ex3BZoh i 0 - ex3BTaylor5 i 0| ≤
10⁻⁶` for all `i`. -/
theorem abs_ex3BZoh_sub_ex3BTaylor5_le (i : Fin 3) :
    |ex3BZoh i 0 - ex3BTaylor5 i 0| ≤ (10 : ℝ) ^ (-6 : ℤ) := by
  have hs5 := (hasSum_nat_add_iff' 5).mpr (hasSum_ex3BZoh_apply i)
  have hpart : ∑ k ∈ Finset.range 5,
      ((k + 1).factorial : ℝ)⁻¹ * (1 / 10 : ℝ) ^ (k + 1) * (ex3Ac ^ k * ex3Bc) i 0 =
      ex3BTaylor5 i 0 := by rw [ex3BTaylor5_apply]
  rw [hpart] at hs5
  refine (geom_tail_bound hs5 (C := (3 / 20 : ℝ) ^ 5 / 7200) (r := 1 / 40)
    (by norm_num) (by norm_num) fun k ↦ ?_).trans (by norm_num)
  have hAc : ex3Ac = (10 : ℝ) • ex3H := by ext a b; simp [ex3H]
  have h10 : (1 / 10 : ℝ) ^ (k + 5 + 1) * (10 : ℝ) ^ (k + 5) = 1 / 10 := by
    rw [pow_succ, mul_assoc, mul_comm (1 / 10 : ℝ) ((10 : ℝ) ^ (k + 5)), ← mul_assoc, ← mul_pow]
    norm_num
  have hterm : ((k + 5 + 1).factorial : ℝ)⁻¹ * (1 / 10 : ℝ) ^ (k + 5 + 1) *
      (ex3Ac ^ (k + 5) * ex3Bc) i 0 =
      ((k + 5 + 1).factorial : ℝ)⁻¹ * (1 / 10 : ℝ) * (ex3H ^ (k + 5)) i 1 := by
    rw [mul_ex3Bc_eq, hAc, smul_pow, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_assoc ((k + 5 + 1).factorial : ℝ)⁻¹, h10, mul_assoc]
  rw [hterm]
  have hfac : (720 : ℝ) * 6 ^ k ≤ ((k + 5 + 1).factorial : ℝ) := by
    have h6 : 6 * (120 * 6 ^ k) ≤ (k + 5 + 1) * (k + 5).factorial :=
      Nat.mul_le_mul (by omega) (factorial_add_five_ge k)
    rw [← Nat.factorial_succ] at h6
    exact_mod_cast (by linarith : 720 * 6 ^ k ≤ (k + 5 + 1).factorial)
  have hfac_inv : ((k + 5 + 1).factorial : ℝ)⁻¹ ≤ (720 : ℝ)⁻¹ * (6 : ℝ)⁻¹ ^ k :=
    (inv_anti₀ (by positivity) hfac).trans (by rw [mul_inv, inv_pow])
  have hpow : |(ex3H ^ (k + 5)) i 1| ≤ (3 / 20 : ℝ) ^ 5 * (3 / 20 : ℝ) ^ k := by
    rw [← pow_add, add_comm 5 k]; exact abs_ex3H_pow_le (k + 5) i 1
  calc |((k + 5 + 1).factorial : ℝ)⁻¹ * (1 / 10 : ℝ) * (ex3H ^ (k + 5)) i 1|
      = ((k + 5 + 1).factorial : ℝ)⁻¹ * (1 / 10 : ℝ) * |(ex3H ^ (k + 5)) i 1| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ ((720 : ℝ)⁻¹ * (6 : ℝ)⁻¹ ^ k) * (1 / 10 : ℝ) *
          ((3 / 20 : ℝ) ^ 5 * (3 / 20 : ℝ) ^ k) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hfac_inv (by norm_num)) hpow
          (abs_nonneg _) (by positivity)
    _ = ((3 / 20 : ℝ) ^ 5 / 7200) * (1 / 40 : ℝ) ^ k := by
        rw [show (1 / 40 : ℝ) = (6 : ℝ)⁻¹ * (3 / 20) by norm_num, mul_pow]; ring

/-- Entrywise agreement within `10⁻⁴` between exact `ex3AZoh` and displayed `ex3Apaper`. -/
theorem abs_ex3AZoh_sub_ex3Apaper_le (i j : Fin 3) :
    |ex3AZoh i j - ex3Apaper i j| ≤ (10 : ℝ) ^ (-4 : ℤ) := by
  have h1 := abs_ex3AZoh_sub_ex3ATaylor5_le i j
  have h2 : |ex3ATaylor5 i j - ex3Apaper i j| ≤ 5 * (10 : ℝ) ^ (-5 : ℤ) := by
    rw [ex3ATaylor5_eq]; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have htri : |ex3AZoh i j - ex3Apaper i j| ≤
      |ex3AZoh i j - ex3ATaylor5 i j| + |ex3ATaylor5 i j - ex3Apaper i j| := by
    simpa [sub_eq_add_neg, add_assoc] using
      abs_add_le (ex3AZoh i j - ex3ATaylor5 i j) (ex3ATaylor5 i j - ex3Apaper i j)
  linarith [show (10 : ℝ) ^ (-6 : ℤ) + 5 * (10 : ℝ) ^ (-5 : ℤ) ≤ (10 : ℝ) ^ (-4 : ℤ) by norm_num]

/-- Entrywise agreement within `10⁻⁴` between exact `ex3BZoh` and displayed `ex3Bpaper`. -/
theorem abs_ex3BZoh_sub_ex3Bpaper_le (i : Fin 3) :
    |ex3BZoh i 0 - ex3Bpaper i 0| ≤ (10 : ℝ) ^ (-4 : ℤ) := by
  have h1 := abs_ex3BZoh_sub_ex3BTaylor5_le i
  have h2 : |ex3BTaylor5 i 0 - ex3Bpaper i 0| ≤ 2 * (10 : ℝ) ^ (-5 : ℤ) := by
    rw [ex3BTaylor5_eq]; fin_cases i <;> simp <;> norm_num
  have htri : |ex3BZoh i 0 - ex3Bpaper i 0| ≤
      |ex3BZoh i 0 - ex3BTaylor5 i 0| + |ex3BTaylor5 i 0 - ex3Bpaper i 0| := by
    simpa [sub_eq_add_neg, add_assoc] using
      abs_add_le (ex3BZoh i 0 - ex3BTaylor5 i 0) (ex3BTaylor5 i 0 - ex3Bpaper i 0)
  linarith [show (10 : ℝ) ^ (-6 : ℤ) + 2 * (10 : ℝ) ^ (-5 : ℤ) ≤ (10 : ℝ) ^ (-4 : ℤ) by norm_num]

/-- The exact ZOH pair `(ex3AZoh, ex3BZoh)` is not controllable. -/
theorem ex3AZoh_ex3BZoh_not_mem_sigmaCont : (ex3AZoh, ex3BZoh) ∉ SigmaCont 3 1 := by
  rw [mem_sigmaCont_iff]
  exact not_isControllable_of_row_two_zero ex3AZoh ex3BZoh
    ex3AZoh_two_zero ex3AZoh_two_one ex3BZoh_two_zero

/-- The closed-loop matrix `ex3AZoh + ex3BZoh * ex3K` is Schur stable. -/
theorem ex3AZoh_closedLoop_isSchurStable : (ex3AZoh + ex3BZoh * ex3K).IsSchurStable := by
  refine isSchurStable_fin_three_of_block (ex3AZoh + ex3BZoh * ex3K)
    (by rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, ex3AZoh_two_zero,
      ex3BZoh_two_zero, zero_mul, add_zero])
    (by rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, ex3AZoh_two_one,
      ex3BZoh_two_zero, zero_mul, add_zero])
    ?_ (by rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, ex3BZoh_two_zero,
      zero_mul, add_zero]; exact abs_ex3AZoh_two_two_lt_one)
  let M11 : Matrix (Fin 2) (Fin 2) ℝ :=
    (ex3AZoh + ex3BZoh * ex3K).submatrix Fin.castSucc Fin.castSucc
  have herr : ∀ a b : Fin 2,
      |M11 a b - (ex3ATaylor5 + ex3BTaylor5 * ex3K) a.castSucc b.castSucc| ≤
        (10 : ℝ) ^ (-6 : ℤ) * (1 + |ex3K 0 b.castSucc|) := by
    intro a b
    have hdiff : M11 a b - (ex3ATaylor5 + ex3BTaylor5 * ex3K) a.castSucc b.castSucc =
        (ex3AZoh a.castSucc b.castSucc - ex3ATaylor5 a.castSucc b.castSucc) +
          (ex3BZoh a.castSucc 0 - ex3BTaylor5 a.castSucc 0) * ex3K 0 b.castSucc := by
      simp [M11, Matrix.mul_apply]; ring
    rw [hdiff]
    calc |(ex3AZoh a.castSucc b.castSucc - ex3ATaylor5 a.castSucc b.castSucc) +
            (ex3BZoh a.castSucc 0 - ex3BTaylor5 a.castSucc 0) * ex3K 0 b.castSucc|
        ≤ |ex3AZoh a.castSucc b.castSucc - ex3ATaylor5 a.castSucc b.castSucc| +
            |(ex3BZoh a.castSucc 0 - ex3BTaylor5 a.castSucc 0) * ex3K 0 b.castSucc| :=
          abs_add_le _ _
      _ = |ex3AZoh a.castSucc b.castSucc - ex3ATaylor5 a.castSucc b.castSucc| +
            |ex3BZoh a.castSucc 0 - ex3BTaylor5 a.castSucc 0| * |ex3K 0 b.castSucc| := by
          rw [abs_mul]
      _ ≤ (10 : ℝ) ^ (-6 : ℤ) + (10 : ℝ) ^ (-6 : ℤ) * |ex3K 0 b.castSucc| :=
          add_le_add (abs_ex3AZoh_sub_ex3ATaylor5_le a.castSucc b.castSucc)
            (mul_le_mul_of_nonneg_right
              (abs_ex3BZoh_sub_ex3BTaylor5_le a.castSucc) (abs_nonneg _))
      _ = (10 : ℝ) ^ (-6 : ℤ) * (1 + |ex3K 0 b.castSucc|) := by ring
  have h00 := abs_le.mp (herr 0 0)
  have h01 := abs_le.mp (herr 0 1)
  have h10 := abs_le.mp (herr 1 0)
  have h11 := abs_le.mp (herr 1 1)
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, ex3ATaylor5_eq,
    ex3BTaylor5_eq, Fin.castSucc_zero, Fin.castSucc_one, Fin.isValue, ex3K_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    at h00 h01 h10 h11
  refine isSchurStable_fin_two_of_box M11 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (norm_num at h00 h01 h10 h11 ⊢; linarith)

/-- The exact ZOH pair `(ex3AZoh, ex3BZoh)` lies in `SigmaStab 3 1`. -/
theorem ex3AZoh_ex3BZoh_mem_sigmaStab : (ex3AZoh, ex3BZoh) ∈ SigmaStab 3 1 :=
  mem_sigmaStab_iff_exists_add.mpr ⟨ex3K, ex3AZoh_closedLoop_isSchurStable⟩

end ExactZohModel

/-! ### 5. Exact ZOH open-loop trajectory (`T = 5`) and gain soundness -/

section ExactZohTrajectory

/-- Open-loop scalar input sequence $u(0..4) = [1, 0, -1, 0, 1]$ (`0` for $t \ge 5$). -/
noncomputable def ex3U (t : ℕ) : Fin 1 → ℝ :=
  fun _ ↦ match t with | 0 => 1 | 2 => -1 | 4 => 1 | _ => 0

/-- Definitional unfolding of `ex3U`. -/
theorem ex3U_def :
    ex3U = fun t (_ : Fin 1) ↦ match t with | 0 => (1 : ℝ) | 2 => -1 | 4 => 1 | _ => 0 := by rfl

/-- Entrywise evaluation of `ex3U`. -/
@[simp, grind =]
theorem ex3U_apply (t : ℕ) (i : Fin 1) :
    ex3U t i = match t with | 0 => (1 : ℝ) | 2 => -1 | 4 => 1 | _ => 0 := by rfl

/-- Exact ZOH open-loop trajectory $x(t)$ generated from $x(0) = [1, 2, 0]^\top$ under `ex3U`. -/
noncomputable def ex3XZoh : ℕ → Fin 3 → ℝ
  | 0 => ![1, 2, 0]
  | t + 1 => ex3AZoh *ᵥ ex3XZoh t + ex3BZoh *ᵥ ex3U t

/-- Definitional unfolding of `ex3XZoh`. -/
theorem ex3XZoh_def :
    ex3XZoh =
      Nat.rec ![(1 : ℝ), 2, 0] (fun t prev ↦ ex3AZoh *ᵥ prev + ex3BZoh *ᵥ ex3U t) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    change ex3AZoh *ᵥ ex3XZoh t + ex3BZoh *ᵥ ex3U t = _
    rw [ih]

/-- Initial state `ex3XZoh 0 = ![1, 2, 0]`. -/
@[simp, grind =]
theorem ex3XZoh_zero : ex3XZoh 0 = ![(1 : ℝ), 2, 0] := by rfl

/-- One-step recursion `ex3XZoh (t + 1) = ex3AZoh *ᵥ ex3XZoh t + ex3BZoh *ᵥ ex3U t`. -/
@[simp, grind =]
theorem ex3XZoh_succ (t : ℕ) :
    ex3XZoh (t + 1) = ex3AZoh *ᵥ ex3XZoh t + ex3BZoh *ᵥ ex3U t := by rfl

/-- Input data matrix $U_- = [u(0)\ \cdots\ u(4)] \in \mathbb{R}^{1 \times 5}$. -/
noncomputable def ex3Uminus : Matrix (Fin 1) (Fin 5) ℝ := trajInputMatrix ex3U 5

/-- Definitional unfolding of `ex3Uminus`. -/
theorem ex3Uminus_def : ex3Uminus = trajInputMatrix ex3U 5 := by rfl

/-- Entrywise evaluation of `ex3Uminus`. -/
@[simp, grind =]
theorem ex3Uminus_apply (i : Fin 1) (t : Fin 5) :
    ex3Uminus i t = match (t : ℕ) with | 0 => (1 : ℝ) | 2 => -1 | 4 => 1 | _ => 0 := by
  simp [ex3Uminus_def]

/-- Exact ZOH past state matrix $X_- = [x(0)\ \cdots\ x(4)] \in \mathbb{R}^{3 \times 5}$. -/
noncomputable def ex3XZohMinus : Matrix (Fin 3) (Fin 5) ℝ := trajStateMinus ex3XZoh 5

/-- Definitional unfolding of `ex3XZohMinus`. -/
theorem ex3XZohMinus_def : ex3XZohMinus = trajStateMinus ex3XZoh 5 := by rfl

/-- Entrywise evaluation of `ex3XZohMinus`. -/
@[simp, grind =]
theorem ex3XZohMinus_apply (i : Fin 3) (t : Fin 5) :
    ex3XZohMinus i t = ex3XZoh (t : ℕ) i := by
  simp [ex3XZohMinus_def]

/-- Exact ZOH future state matrix $X_+ = [x(1)\ \cdots\ x(5)] \in \mathbb{R}^{3 \times 5}$. -/
noncomputable def ex3XZohPlus : Matrix (Fin 3) (Fin 5) ℝ := trajStatePlus ex3XZoh 5

/-- Definitional unfolding of `ex3XZohPlus`. -/
theorem ex3XZohPlus_def : ex3XZohPlus = trajStatePlus ex3XZoh 5 := by rfl

/-- Entrywise evaluation of `ex3XZohPlus`. -/
@[simp, grind =]
theorem ex3XZohPlus_apply (i : Fin 3) (t : Fin 5) :
    ex3XZohPlus i t = ex3XZoh ((t : ℕ) + 1) i := by
  simp [ex3XZohPlus_def]

/-- Top two rows $\hat{X}_- \in \mathbb{R}^{2 \times 5}$ of `ex3XZohMinus`. -/
noncomputable def ex3XhatMinusZoh : Matrix (Fin 2) (Fin 5) ℝ :=
  Matrix.of fun i t ↦ ex3XZohMinus i.castSucc t

/-- Definitional unfolding of `ex3XhatMinusZoh`. -/
theorem ex3XhatMinusZoh_def :
    ex3XhatMinusZoh = Matrix.of fun (i : Fin 2) (t : Fin 5) ↦ ex3XZohMinus i.castSucc t := by
  rfl

/-- Entrywise evaluation of `ex3XhatMinusZoh`. -/
@[simp, grind =]
theorem ex3XhatMinusZoh_apply (i : Fin 2) (t : Fin 5) :
    ex3XhatMinusZoh i t = ex3XZoh (t : ℕ) i.castSucc := by
  simp [ex3XhatMinusZoh_def]

/-- The exact ZOH pair `(ex3AZoh, ex3BZoh)` is data-consistent with
`(ex3XZohMinus, ex3Uminus, ex3XZohPlus)` and stabilizable. -/
theorem ex3AZoh_ex3BZoh_mem_sigmaD_ex3XZoh :
    (ex3AZoh, ex3BZoh) ∈ SigmaD ex3XZohMinus ex3Uminus ex3XZohPlus ∩ SigmaStab 3 1 :=
  ⟨mem_sigmaD_iff.mpr (trajStatePlus_eq_of_lti fun t _ ↦ ex3XZoh_succ t),
    ex3AZoh_ex3BZoh_mem_sigmaStab⟩

/-- The third component `ex3XZoh t 2` vanishes along the entire trajectory. -/
theorem ex3XZoh_two_eq_zero (t : ℕ) : ex3XZoh t 2 = 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ex3XZoh_succ, Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_one, ex3AZoh_two_zero, ex3AZoh_two_one,
      ex3BZoh_two_zero, ih]
    ring

private noncomputable def ex3XApprox6 : Fin 6 → Fin 3 → ℝ
  | 0 => ![1, 2, 0]
  | 1 => ![208009 / 200000, 409951 / 200000, 0]
  | 2 => ![4311 / 4000, 2001457 / 1000000, 0]
  | 3 => ![1108607 / 1000000, 1859661 / 1000000, 0]
  | 4 => ![5667 / 5000, 364731 / 200000, 0]
  | 5 => ![231497 / 200000, 1888117 / 1000000, 0]

private lemma ex3XApprox6_two_zero (t : Fin 6) : ex3XApprox6 t 2 = 0 := by
  fin_cases t <;> rfl

private lemma ex3XApprox6_step_err (t : Fin 5) (i : Fin 3) :
    |ex3XApprox6 t.succ i -
        (ex3ATaylor5 *ᵥ ex3XApprox6 t.castSucc + ex3BTaylor5 *ᵥ ex3U (t : ℕ)) i| ≤
      (10 : ℝ) ^ (-6 : ℤ) := by
  fin_cases t <;> fin_cases i <;>
    simp [ex3XApprox6, ex3ATaylor5_eq, ex3BTaylor5_eq, dotProduct] <;> norm_num

private lemma abs_ex3XZoh_step_le (t : Fin 5) {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 3 / 100000)
    (hprev : ∀ j : Fin 2, |ex3XZoh (t : ℕ) j.castSucc - ex3XApprox6 t.castSucc j.castSucc| ≤ e)
    (i : Fin 3) :
    |ex3XZoh ((t : ℕ) + 1) i - ex3XApprox6 t.succ i| ≤ e + 6 / 1000000 := by
  have h2 : ex3XZoh (t : ℕ) 2 = 0 := ex3XZoh_two_eq_zero t
  have h2a : ex3XApprox6 t.castSucc 2 = 0 := ex3XApprox6_two_zero t.castSucc
  have hXbound : |ex3XApprox6 t.castSucc 0| + |ex3XApprox6 t.castSucc 1| ≤ 33 / 10 := by
    fin_cases t <;> simp [ex3XApprox6] <;> norm_num
  have hp0 : |ex3XZoh (t : ℕ) 0 - ex3XApprox6 t.castSucc 0| ≤ e := by simpa using hprev 0
  have hp1 : |ex3XZoh (t : ℕ) 1 - ex3XApprox6 t.castSucc 1| ≤ e := by simpa using hprev 1
  have ha0 : |ex3XZoh (t : ℕ) 0| ≤
      |ex3XZoh (t : ℕ) 0 - ex3XApprox6 t.castSucc 0| + |ex3XApprox6 t.castSucc 0| := by
    simpa [sub_add_cancel] using
      abs_add_le (ex3XZoh (t : ℕ) 0 - ex3XApprox6 t.castSucc 0) (ex3XApprox6 t.castSucc 0)
  have ha1 : |ex3XZoh (t : ℕ) 1| ≤
      |ex3XZoh (t : ℕ) 1 - ex3XApprox6 t.castSucc 1| + |ex3XApprox6 t.castSucc 1| := by
    simpa [sub_add_cancel] using
      abs_add_le (ex3XZoh (t : ℕ) 1 - ex3XApprox6 t.castSucc 1) (ex3XApprox6 t.castSucc 1)
  have hXl1 : |ex3XZoh (t : ℕ) 0| + |ex3XZoh (t : ℕ) 1| ≤ 7 / 2 := by linarith
  have hArow : |ex3ATaylor5 i 0| + |ex3ATaylor5 i 1| ≤ 1 := by
    rw [ex3ATaylor5_eq]; fin_cases i <;> simp <;> norm_num
  have hU : |ex3U (t : ℕ) 0| ≤ 1 := by
    fin_cases t <;> simp
  have hstep : |(ex3ATaylor5 *ᵥ ex3XApprox6 t.castSucc + ex3BTaylor5 *ᵥ ex3U (t : ℕ)) i -
      ex3XApprox6 t.succ i| ≤ 1 / 1000000 := by
    rw [abs_sub_comm]
    simpa [show (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 by norm_num] using ex3XApprox6_step_err t i
  have hA0 : |ex3AZoh i 0 - ex3ATaylor5 i 0| ≤ 1 / 1000000 := by
    simpa [show (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 by norm_num] using
      abs_ex3AZoh_sub_ex3ATaylor5_le i 0
  have hA1 : |ex3AZoh i 1 - ex3ATaylor5 i 1| ≤ 1 / 1000000 := by
    simpa [show (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 by norm_num] using
      abs_ex3AZoh_sub_ex3ATaylor5_le i 1
  have hB0 : |ex3BZoh i 0 - ex3BTaylor5 i 0| ≤ 1 / 1000000 := by
    simpa [show (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 by norm_num] using
      abs_ex3BZoh_sub_ex3BTaylor5_le i
  have hdecomp : ex3XZoh ((t : ℕ) + 1) i - ex3XApprox6 t.succ i =
      ((ex3AZoh i 0 - ex3ATaylor5 i 0) * ex3XZoh (t : ℕ) 0 +
        (ex3AZoh i 1 - ex3ATaylor5 i 1) * ex3XZoh (t : ℕ) 1) +
      (ex3ATaylor5 i 0 * (ex3XZoh (t : ℕ) 0 - ex3XApprox6 t.castSucc 0) +
        ex3ATaylor5 i 1 * (ex3XZoh (t : ℕ) 1 - ex3XApprox6 t.castSucc 1)) +
      (ex3BZoh i 0 - ex3BTaylor5 i 0) * ex3U (t : ℕ) 0 +
      ((ex3ATaylor5 *ᵥ ex3XApprox6 t.castSucc + ex3BTaylor5 *ᵥ ex3U (t : ℕ)) i -
        ex3XApprox6 t.succ i) := by
    rw [ex3XZoh_succ, Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_one, h2]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one,
      h2a, mul_zero, add_zero]
    ring
  have hb1 : |(ex3AZoh i 0 - ex3ATaylor5 i 0) * ex3XZoh (t : ℕ) 0 +
      (ex3AZoh i 1 - ex3ATaylor5 i 1) * ex3XZoh (t : ℕ) 1| ≤ 7 / 2000000 := by
    calc |(ex3AZoh i 0 - ex3ATaylor5 i 0) * ex3XZoh (t : ℕ) 0 +
          (ex3AZoh i 1 - ex3ATaylor5 i 1) * ex3XZoh (t : ℕ) 1|
        ≤ |(ex3AZoh i 0 - ex3ATaylor5 i 0) * ex3XZoh (t : ℕ) 0| +
            |(ex3AZoh i 1 - ex3ATaylor5 i 1) * ex3XZoh (t : ℕ) 1| := abs_add_le _ _
      _ = |ex3AZoh i 0 - ex3ATaylor5 i 0| * |ex3XZoh (t : ℕ) 0| +
            |ex3AZoh i 1 - ex3ATaylor5 i 1| * |ex3XZoh (t : ℕ) 1| := by rw [abs_mul, abs_mul]
      _ ≤ (1 / 1000000) * |ex3XZoh (t : ℕ) 0| + (1 / 1000000) * |ex3XZoh (t : ℕ) 1| :=
          add_le_add (mul_le_mul_of_nonneg_right hA0 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hA1 (abs_nonneg _))
      _ ≤ 7 / 2000000 := by linarith
  have hb2 : |ex3ATaylor5 i 0 * (ex3XZoh (t : ℕ) 0 - ex3XApprox6 t.castSucc 0) +
      ex3ATaylor5 i 1 * (ex3XZoh (t : ℕ) 1 - ex3XApprox6 t.castSucc 1)| ≤ e := by
    calc |ex3ATaylor5 i 0 * (ex3XZoh (t : ℕ) 0 - ex3XApprox6 t.castSucc 0) +
          ex3ATaylor5 i 1 * (ex3XZoh (t : ℕ) 1 - ex3XApprox6 t.castSucc 1)|
        ≤ |ex3ATaylor5 i 0 * (ex3XZoh (t : ℕ) 0 - ex3XApprox6 t.castSucc 0)| +
            |ex3ATaylor5 i 1 * (ex3XZoh (t : ℕ) 1 - ex3XApprox6 t.castSucc 1)| := abs_add_le _ _
      _ = |ex3ATaylor5 i 0| * |ex3XZoh (t : ℕ) 0 - ex3XApprox6 t.castSucc 0| +
            |ex3ATaylor5 i 1| * |ex3XZoh (t : ℕ) 1 - ex3XApprox6 t.castSucc 1| := by
          rw [abs_mul, abs_mul]
      _ ≤ |ex3ATaylor5 i 0| * e + |ex3ATaylor5 i 1| * e :=
          add_le_add (mul_le_mul_of_nonneg_left hp0 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hp1 (abs_nonneg _))
      _ = (|ex3ATaylor5 i 0| + |ex3ATaylor5 i 1|) * e := by ring
      _ ≤ 1 * e := mul_le_mul_of_nonneg_right hArow he0
      _ = e := one_mul e
  have hb3 : |(ex3BZoh i 0 - ex3BTaylor5 i 0) * ex3U (t : ℕ) 0| ≤ 1 / 1000000 := by
    rw [abs_mul]
    exact (mul_le_mul hB0 hU (abs_nonneg _) (by norm_num)).trans (mul_one _).le
  rw [hdecomp]
  have ha := abs_add_le
    (((ex3AZoh i 0 - ex3ATaylor5 i 0) * ex3XZoh (t : ℕ) 0 +
        (ex3AZoh i 1 - ex3ATaylor5 i 1) * ex3XZoh (t : ℕ) 1) +
      (ex3ATaylor5 i 0 * (ex3XZoh (t : ℕ) 0 - ex3XApprox6 t.castSucc 0) +
        ex3ATaylor5 i 1 * (ex3XZoh (t : ℕ) 1 - ex3XApprox6 t.castSucc 1)) +
      (ex3BZoh i 0 - ex3BTaylor5 i 0) * ex3U (t : ℕ) 0)
    ((ex3ATaylor5 *ᵥ ex3XApprox6 t.castSucc + ex3BTaylor5 *ᵥ ex3U (t : ℕ)) i -
      ex3XApprox6 t.succ i)
  have hb := abs_add_le
    (((ex3AZoh i 0 - ex3ATaylor5 i 0) * ex3XZoh (t : ℕ) 0 +
        (ex3AZoh i 1 - ex3ATaylor5 i 1) * ex3XZoh (t : ℕ) 1) +
      (ex3ATaylor5 i 0 * (ex3XZoh (t : ℕ) 0 - ex3XApprox6 t.castSucc 0) +
        ex3ATaylor5 i 1 * (ex3XZoh (t : ℕ) 1 - ex3XApprox6 t.castSucc 1)))
    ((ex3BZoh i 0 - ex3BTaylor5 i 0) * ex3U (t : ℕ) 0)
  have hc := abs_add_le
    ((ex3AZoh i 0 - ex3ATaylor5 i 0) * ex3XZoh (t : ℕ) 0 +
      (ex3AZoh i 1 - ex3ATaylor5 i 1) * ex3XZoh (t : ℕ) 1)
    (ex3ATaylor5 i 0 * (ex3XZoh (t : ℕ) 0 - ex3XApprox6 t.castSucc 0) +
      ex3ATaylor5 i 1 * (ex3XZoh (t : ℕ) 1 - ex3XApprox6 t.castSucc 1))
  linarith

private lemma abs_ex3XZoh_sub_ex3XApprox6_le (t : Fin 6) (i : Fin 3) :
    |ex3XZoh (t : ℕ) i - ex3XApprox6 t i| ≤ 6 * (t : ℝ) * (10 : ℝ) ^ (-6 : ℤ) := by
  have h0 : ∀ j : Fin 3, |ex3XZoh 0 j - ex3XApprox6 0 j| ≤ 0 := fun j ↦ by simp [ex3XApprox6]
  have h1 : ∀ j : Fin 3, |ex3XZoh 1 j - ex3XApprox6 1 j| ≤ 6 / 1000000 := fun j ↦ by
    simpa using abs_ex3XZoh_step_le 0 le_rfl (by norm_num) (fun k ↦ h0 k.castSucc) j
  have h2 : ∀ j : Fin 3, |ex3XZoh 2 j - ex3XApprox6 2 j| ≤ 12 / 1000000 := fun j ↦ by
    have hs : |ex3XZoh 2 j - ex3XApprox6 2 j| ≤ 6 / 1000000 + 6 / 1000000 := by
      simpa using abs_ex3XZoh_step_le 1 (by norm_num) (by norm_num) (fun k ↦ h1 k.castSucc) j
    linarith
  have h3 : ∀ j : Fin 3, |ex3XZoh 3 j - ex3XApprox6 3 j| ≤ 18 / 1000000 := fun j ↦ by
    have hs : |ex3XZoh 3 j - ex3XApprox6 3 j| ≤ 12 / 1000000 + 6 / 1000000 := by
      simpa using abs_ex3XZoh_step_le 2 (by norm_num) (by norm_num) (fun k ↦ h2 k.castSucc) j
    linarith
  have h4 : ∀ j : Fin 3, |ex3XZoh 4 j - ex3XApprox6 4 j| ≤ 24 / 1000000 := fun j ↦ by
    have hs : |ex3XZoh 4 j - ex3XApprox6 4 j| ≤ 18 / 1000000 + 6 / 1000000 := by
      simpa using abs_ex3XZoh_step_le 3 (by norm_num) (by norm_num) (fun k ↦ h3 k.castSucc) j
    linarith
  have h5 : ∀ j : Fin 3, |ex3XZoh 5 j - ex3XApprox6 5 j| ≤ 30 / 1000000 := fun j ↦ by
    have hs : |ex3XZoh 5 j - ex3XApprox6 5 j| ≤ 24 / 1000000 + 6 / 1000000 := by
      simpa using abs_ex3XZoh_step_le 4 (by norm_num) (by norm_num) (fun k ↦ h4 k.castSucc) j
    linarith
  rw [show (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 by norm_num]
  fin_cases t
  · simpa using h0 i
  · simpa using (h1 i).trans (by norm_num)
  · simpa using (h2 i).trans (by norm_num)
  · simpa using (h3 i).trans (by norm_num)
  · simpa using (h4 i).trans (by norm_num)
  · simpa using (h5 i).trans (by norm_num)

private lemma rank_decomp_range_of_row_two_zero
    {Xminus Xplus : Matrix (Fin 3) (Fin 5) ℝ} {Uminus : Matrix (Fin 1) (Fin 5) ℝ}
    (hXm2 : ∀ t : Fin 5, Xminus 2 t = 0) (hXp2 : ∀ t : Fin 5, Xplus 2 t = 0)
    (Xhat : Matrix (Fin 2) (Fin 5) ℝ)
    (hXhat : ∀ i : Fin 2, ∀ t : Fin 5, Xhat i t = Xminus i.castSucc t)
    (hdet2 : (Xhat.submatrix id (![0, 1] : Fin 2 → Fin 5)).det ≠ 0)
    (hdet3 : ((Matrix.fromRows Xhat Uminus).submatrix
      (finSumFinEquiv (m := 2) (n := 1)).symm (![0, 1, 2] : Fin 3 → Fin 5)).det ≠ 0) :
    (Xminus.rank = 2 ∧ Xminus.rank < 3) ∧
      (∃ hrank : Xminus.rank = 2,
        IsRowSpaceDecomp Xminus 1 (Xhat.submatrix (finCongr hrank) id)) ∧
      SatisfiesRankDeficientRangeCond Xminus Uminus Xplus := by
  let M2 : Matrix (Fin 2) (Fin 2) ℝ := Xhat.submatrix id (![0, 1] : Fin 2 → Fin 5)
  have hM2_unit : IsUnit M2.det := isUnit_iff_ne_zero.mpr hdet2
  let M3 : Matrix (Fin 3) (Fin 3) ℝ :=
    (Matrix.fromRows Xhat Uminus).submatrix
      (finSumFinEquiv (m := 2) (n := 1)).symm (![0, 1, 2] : Fin 3 → Fin 5)
  have hM3_unit : IsUnit M3.det := isUnit_iff_ne_zero.mpr hdet3
  have hsolve2 : ∀ y : Fin 2 → ℝ, ∃ w : Fin 5 → ℝ, Xhat *ᵥ w = y := fun y ↦ by
    let z : Fin 2 → ℝ := M2⁻¹ *ᵥ y
    let w : Fin 5 → ℝ := fun t ↦ if t = 0 then z 0 else if t = 1 then z 1 else 0
    refine ⟨w, funext fun i ↦ ?_⟩
    have hMz : (M2 *ᵥ z) i = y i := by
      have h := congrFun (Matrix.mulVec_mulVec y M2 M2⁻¹) i
      rwa [Matrix.mul_nonsing_inv M2 hM2_unit, Matrix.one_mulVec] at h
    rw [← hMz]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two, M2, w]
  have hrank_le : Xminus.rank ≤ 2 := by
    let S2 : Submodule ℝ (Fin 3 → ℝ) :=
      Submodule.span ℝ ({Pi.single (0 : Fin 3) (1 : ℝ), Pi.single 1 1} : Set (Fin 3 → ℝ))
    have hsub : LinearMap.range Xminus.mulVecLin ≤ S2 := by
      rintro _ ⟨w, rfl⟩
      have heq : Xminus *ᵥ w =
          (Xminus *ᵥ w) 0 • Pi.single (0 : Fin 3) (1 : ℝ) +
            (Xminus *ᵥ w) 1 • Pi.single (1 : Fin 3) (1 : ℝ) := by
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, hXm2]
      rw [show (Xminus.mulVecLin w : Fin 3 → ℝ) = Xminus *ᵥ w from rfl, heq]
      exact S2.add_mem (S2.smul_mem _ (Submodule.subset_span (by simp)))
        (S2.smul_mem _ (Submodule.subset_span (by simp)))
    have hcard : ({Pi.single (0 : Fin 3) (1 : ℝ), Pi.single 1 1} :
        Set (Fin 3 → ℝ)).toFinset.card ≤ 2 := by
      simpa [Set.toFinset_insert] using
        (Finset.card_insert_le (Pi.single (0 : Fin 3) (1 : ℝ))
          ({Pi.single (1 : Fin 3) (1 : ℝ)} : Set (Fin 3 → ℝ)).toFinset)
    exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card _).trans hcard)
  let E2 : Matrix (Fin 5) (Fin 2) ℝ := Matrix.of fun t k ↦ if t = ![0, 1] k then 1 else 0
  have hXE2 : Xhat * E2 = M2 := by
    ext i k; rw [Matrix.mul_apply, Fin.sum_univ_five]; fin_cases k <;> simp [E2, M2]
  have hM2_rank : M2.rank = 2 := by
    rw [Matrix.rank_of_isUnit M2 ((Matrix.isUnit_iff_isUnit_det M2).mpr hM2_unit),
      Fintype.card_fin]
  have hXhat_rank : Xhat.rank = 2 := by
    have hle : M2.rank ≤ Xhat.rank := hXE2 ▸ Matrix.rank_mul_le_left Xhat E2
    have hge : Xhat.rank ≤ 2 := by simpa [Fintype.card_fin] using Matrix.rank_le_card_height Xhat
    omega
  have hrank_ge : 2 ≤ Xminus.rank := by
    let P : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
    have hPX : P * Xminus = Xhat := by
      ext i t; rw [Matrix.mul_apply, Fin.sum_univ_three, hXhat]; fin_cases i <;> simp [P]
    calc 2 = Xhat.rank := hXhat_rank.symm
      _ = (P * Xminus).rank := by rw [hPX]
      _ ≤ Xminus.rank := Matrix.rank_mul_le_right P Xminus
  have hrank : Xminus.rank = 2 := le_antisymm hrank_le hrank_ge
  have hdecomp : IsRowSpaceDecomp Xminus 1 (Xhat.submatrix (finCongr hrank) id) := by
    rw [isRowSpaceDecomp_iff]
    refine ⟨by simp, ?_, ?_⟩
    · change (Xhat.submatrix (finCongr hrank) (Equiv.refl (Fin 5))).rank = Xminus.rank
      rw [Matrix.rank_submatrix, hXhat_rank, hrank]
    · ext (i | j) t
      · simp only [Matrix.one_mul, Matrix.submatrix_apply, id_eq, Matrix.fromRows_apply_inl,
          hXhat, kalmanCtrlBlockEquiv_inl]
        congr 1
      · simp only [Matrix.one_mul, Matrix.submatrix_apply, id_eq, Matrix.fromRows_apply_inr,
          Matrix.zero_apply, kalmanCtrlBlockEquiv_inr]
        have hj : Fin.cast (Nat.add_sub_cancel' (by simpa using Xminus.rank_le_card_height))
            (Fin.natAdd Xminus.rank j) = (2 : Fin 3) := by
          apply Fin.ext; have hj0 : (j : ℕ) = 0 := by omega
          simp [hrank, hj0]
        rw [hj, hXm2]
  have hrange : SatisfiesRankDeficientRangeCond Xminus Uminus Xplus := by
    rw [satisfiesRankDeficientRangeCond_iff]
    have hmem_range :
        ∀ x : Fin 3 → ℝ, x ∈ LinearMap.range Xminus.mulVecLin ↔ x 2 = 0 := fun x ↦ by
      refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hx2 ↦ ?_⟩
      · rw [← hw]; simp [Matrix.mulVec, dotProduct, hXm2]
      · obtain ⟨w, hw⟩ := hsolve2 ![x 0, x 1]
        refine ⟨w, funext fun i ↦ ?_⟩
        fin_cases i
        · simpa [Matrix.mulVec, dotProduct, hXhat] using congrFun hw 0
        · simpa [Matrix.mulVec, dotProduct, hXhat] using congrFun hw 1
        · simp [Matrix.mulVec, dotProduct, hXm2, hx2]
    refine ⟨fun _ ⟨w, hw⟩ ↦ (hmem_range _).mpr ?_, fun x u ↦ ?_⟩
    · rw [← hw]; simp [Matrix.mulVec, dotProduct, hXp2]
    · refine ⟨fun ⟨w, hx, _⟩ ↦ ⟨w, hx⟩, fun hx ↦ ?_⟩
      have hx2 : x 2 = 0 := (hmem_range x).mp hx
      let rhs : Fin 3 → ℝ := ![x 0, x 1, u 0]
      let z : Fin 3 → ℝ := M3⁻¹ *ᵥ rhs
      have hMz : M3 *ᵥ z = rhs := funext fun i ↦ by
        have hi := congrFun (Matrix.mulVec_mulVec rhs M3 M3⁻¹) i
        rwa [Matrix.mul_nonsing_inv M3 hM3_unit, Matrix.one_mulVec] at hi
      have hf0 : (finSumFinEquiv (m := 2) (n := 1)).symm 0 = Sum.inl 0 := by decide
      have hf1 : (finSumFinEquiv (m := 2) (n := 1)).symm 1 = Sum.inl 1 := by decide
      have hf2 : (finSumFinEquiv (m := 2) (n := 1)).symm 2 = Sum.inr 0 := by decide
      let w : Fin 5 → ℝ :=
        fun t ↦ if t = 0 then z 0 else if t = 1 then z 1 else if t = 2 then z 2 else 0
      refine ⟨w, funext fun i ↦ ?_, funext fun j ↦ ?_⟩
      · fin_cases i
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three,
            M3, w, rhs, hXhat, hf0] using congrFun hMz 0
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three,
            M3, w, rhs, hXhat, hf1] using congrFun hMz 1
        · simp [Matrix.mulVec, dotProduct, hXm2, hx2]
      · fin_cases j
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three,
          M3, w, rhs, hf2] using congrFun hMz 2
  exact ⟨⟨hrank, by omega⟩, ⟨hrank, hdecomp⟩, hrange⟩

private lemma det2_ex3XhatMinusZoh_lt :
    (ex3XhatMinusZoh.submatrix id (![0, 1] : Fin 2 → Fin 5)).det < -3 / 100 := by
  have h10 := abs_le.mp (abs_ex3XZoh_sub_ex3XApprox6_le 1 0)
  have h11 := abs_le.mp (abs_ex3XZoh_sub_ex3XApprox6_le 1 1)
  simp only [Fin.val_one, Nat.cast_one, mul_one, ex3XApprox6] at h10 h11
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    ex3XhatMinusZoh_apply, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one, Fin.val_zero,
    ex3XZoh_zero]
  norm_num at h10 h11 ⊢; linarith

private lemma det3_fromRows_ex3XhatMinusZoh_lt :
    ((Matrix.fromRows ex3XhatMinusZoh ex3Uminus).submatrix
      (finSumFinEquiv (m := 2) (n := 1)).symm (![0, 1, 2] : Fin 3 → Fin 5)).det < -9 / 100 := by
  have h10 := abs_le.mp (abs_ex3XZoh_sub_ex3XApprox6_le 1 0)
  have h11 := abs_le.mp (abs_ex3XZoh_sub_ex3XApprox6_le 1 1)
  have h20 := abs_le.mp (abs_ex3XZoh_sub_ex3XApprox6_le 2 0)
  have h21 := abs_le.mp (abs_ex3XZoh_sub_ex3XApprox6_le 2 1)
  simp only [Fin.val_one, Nat.cast_one, mul_one, Fin.val_two, Nat.cast_ofNat, ex3XApprox6]
    at h10 h11 h20 h21
  have hf0 : (finSumFinEquiv (m := 2) (n := 1)).symm 0 = Sum.inl 0 := by decide
  have hf1 : (finSumFinEquiv (m := 2) (n := 1)).symm 1 = Sum.inl 1 := by decide
  have hf2 : (finSumFinEquiv (m := 2) (n := 1)).symm 2 = Sum.inr 0 := by decide
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, hf0, hf1, hf2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
    ex3XhatMinusZoh_apply, ex3Uminus_apply, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
    Fin.val_zero, Fin.val_one, ex3XZoh_zero]
  norm_num at h10 h11 h20 h21 ⊢; nlinarith

private lemma ex3XZoh_data_props :
    (ex3XZohMinus.rank = 2 ∧ ex3XZohMinus.rank < 3) ∧
      (∃ hrank : ex3XZohMinus.rank = 2,
        IsRowSpaceDecomp ex3XZohMinus 1 (ex3XhatMinusZoh.submatrix (finCongr hrank) id)) ∧
      SatisfiesRankDeficientRangeCond ex3XZohMinus ex3Uminus ex3XZohPlus :=
  rank_decomp_range_of_row_two_zero
    (fun t ↦ by rw [ex3XZohMinus_apply, ex3XZoh_two_eq_zero])
    (fun t ↦ by rw [ex3XZohPlus_apply, ex3XZoh_two_eq_zero])
    ex3XhatMinusZoh (fun _ _ ↦ rfl)
    (det2_ex3XhatMinusZoh_lt.trans (by norm_num)).ne
    (det3_fromRows_ex3XhatMinusZoh_lt.trans (by norm_num)).ne

/-- The exact ZOH past state matrix `ex3XZohMinus` has rank `2 < 3`. -/
theorem rank_ex3XZohMinus : ex3XZohMinus.rank = 2 ∧ ex3XZohMinus.rank < 3 :=
  ex3XZoh_data_props.1

/-- `ex3XZohMinus` admits the row-space decomposition `S = 1` with reduced matrix
`ex3XhatMinusZoh`. -/
theorem isRowSpaceDecomp_ex3XZohMinus :
    IsRowSpaceDecomp ex3XZohMinus (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (ex3XhatMinusZoh.submatrix (finCongr rank_ex3XZohMinus.1) id) :=
  ex3XZoh_data_props.2.1.choose_spec

/-- The exact ZOH dataset `(ex3XZohMinus, ex3Uminus, ex3XZohPlus)` satisfies the rank-deficient
range conditions. -/
theorem satisfiesRankDeficientRangeCond_ex3XZoh :
    SatisfiesRankDeficientRangeCond ex3XZohMinus ex3Uminus ex3XZohPlus :=
  ex3XZoh_data_props.2.2

/-- Because `ex3XZohMinus.rank = 2 < 3`, the dataset `(ex3XZohMinus, ex3Uminus, ex3XZohPlus)` is
not informative for stabilization without prior knowledge. -/
theorem not_isInformativeForStabilization_ex3XZoh :
    ¬ IsInformativeForStabilization ex3XZohMinus ex3Uminus ex3XZohPlus := by
  intro hinf
  have hrank := rank_eq_of_isInformativeForStabilization ex3AZoh_ex3BZoh_mem_sigmaD_ex3XZoh.1 hinf
  linarith [rank_ex3XZohMinus.1]

/-- With prior knowledge `SigmaStab 3 1`, the dataset `(ex3XZohMinus, ex3Uminus, ex3XZohPlus)` is
`SigmaStab`-informative for stabilization. -/
theorem isPkInformative_sigmaStab_ex3XZoh :
    IsPkInformativeForStabilization ex3XZohMinus ex3Uminus ex3XZohPlus (SigmaStab 3 1) :=
  isPkInformative_sigmaStab_of_range_cond ex3AZoh_ex3BZoh_mem_sigmaD_ex3XZoh
    satisfiesRankDeficientRangeCond_ex3XZoh

/-- The reduced-order data-driven stabilization LMI is feasible for `(ex3XZohMinus, ex3Uminus,
ex3XZohPlus)`. -/
theorem exists_lmi_ex3XZoh :
    let XhatMinus := ex3XhatMinusZoh.submatrix (finCongr rank_ex3XZohMinus.1) id
    let XhatPlus := rowSpacePlus ex3XZohMinus 1 ex3XZohPlus
    ∃ Θ : Matrix (Fin 5) (Fin ex3XZohMinus.rank) ℝ,
      (XhatMinus * Θ).IsSymm ∧
      (Matrix.fromBlocks (XhatMinus * Θ) (XhatPlus * Θ) ((XhatPlus * Θ)ᵀ)
        (XhatMinus * Θ)).PosDef :=
  exists_lmi_of_range_cond ex3AZoh_ex3BZoh_mem_sigmaD_ex3XZoh
    satisfiesRankDeficientRangeCond_ex3XZoh isRowSpaceDecomp_ex3XZohMinus

/-- Explicit gain soundness on the exact ZOH dataset: `ex3K` stabilizes every system `(A, B)` in
`SigmaD ex3XZohMinus ex3Uminus ex3XZohPlus ∩ SigmaStab 3 1`. -/
theorem ex3K_isSchurStable_of_mem_sigmaD_inter_sigmaStab_ex3XZoh
    {A : Matrix (Fin 3) (Fin 3) ℝ} {B : Matrix (Fin 3) (Fin 1) ℝ}
    (hAB : (A, B) ∈ SigmaD ex3XZohMinus ex3Uminus ex3XZohPlus ∩ SigmaStab 3 1) :
    (A + B * ex3K).IsSchurStable := by
  let e := kalmanCtrlBlockEquiv (by simpa using ex3XZohMinus.rank_le_card_height)
  obtain ⟨A₁₁, A₁₂, A₂₂, B₁, hA, hB, _, hA22, hform⟩ :=
    exists_rowSpace_partition_of_range_cond hAB isRowSpaceDecomp_ex3XZohMinus
      satisfiesRankDeficientRangeCond_ex3XZoh
  obtain ⟨A0₁₁, A0₁₂, A0₂₂, B0₁, hA0, hB0, _, _, hform0⟩ :=
    exists_rowSpace_partition_of_range_cond ex3AZoh_ex3BZoh_mem_sigmaD_ex3XZoh
      isRowSpaceDecomp_ex3XZohMinus satisfiesRankDeficientRangeCond_ex3XZoh
  have hcols : Matrix.fromCols A₁₁ B₁ = Matrix.fromCols A0₁₁ B0₁ := hform.trans hform0.symm
  have hA11 : A₁₁ = A0₁₁ := by ext i j; simpa using congrFun (congrFun hcols i) (Sum.inl j)
  have hB1 : B₁ = B0₁ := by ext i j; simpa using congrFun (congrFun hcols i) (Sum.inr j)
  have hA_eq : A.submatrix e e = Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂ := by simpa using hA
  have hB_eq : B.submatrix e id = Matrix.fromRows B₁ 0 := by simpa using hB
  have hA0_eq : ex3AZoh.submatrix e e = Matrix.fromBlocks A0₁₁ A0₁₂ 0 A0₂₂ := by simpa using hA0
  have hB0_eq : ex3BZoh.submatrix e id = Matrix.fromRows B0₁ 0 := by simpa using hB0
  let K₁ : Matrix (Fin 1) (Fin ex3XZohMinus.rank) ℝ := (ex3K.submatrix id e).toCols₁
  let K₂ : Matrix (Fin 1) (Fin (3 - ex3XZohMinus.rank)) ℝ := (ex3K.submatrix id e).toCols₂
  have hK_sub : ex3K.submatrix id e = Matrix.fromCols K₁ K₂ := (Matrix.fromCols_toCols _).symm
  have hcl_sub : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (N : Matrix (Fin 3) (Fin 1) ℝ)
      {M₁₁ M₁₂ M₂₂ N₁},
      M.submatrix e e = Matrix.fromBlocks M₁₁ M₁₂ 0 M₂₂ →
      N.submatrix e id = Matrix.fromRows N₁ 0 →
      (M + N * ex3K).submatrix e e =
        Matrix.fromBlocks (M₁₁ + N₁ * K₁) (M₁₂ + N₁ * K₂) 0 M₂₂ := fun M N _ _ _ _ hM hN ↦ by
    have hmul : (N * ex3K).submatrix e e = N.submatrix e id * ex3K.submatrix id e := by
      ext i j; simp [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [Matrix.submatrix_add, Pi.add_apply, Pi.add_apply, hM, hmul, hN, hK_sub,
      Matrix.fromRows_mul_fromCols, Matrix.zero_mul, Matrix.zero_mul, Matrix.fromBlocks_add,
      add_zero, add_zero]
  have h0_stab : ((ex3AZoh + ex3BZoh * ex3K).submatrix e e).IsSchurStable := by
    have hreidx : Matrix.reindex e.symm e.symm (ex3AZoh + ex3BZoh * ex3K) =
        (ex3AZoh + ex3BZoh * ex3K).submatrix e e := by ext i j; simp [Matrix.reindex_apply]
    rw [← hreidx, Matrix.isSchurStable_reindex]; exact ex3AZoh_closedLoop_isSchurStable
  rw [hcl_sub ex3AZoh ex3BZoh hA0_eq hB0_eq, Matrix.isSchurStable_fromBlocks_zero₂₁] at h0_stab
  have hblk_stab : ((A + B * ex3K).submatrix e e).IsSchurStable := by
    rw [hcl_sub A B hA_eq hB_eq, Matrix.isSchurStable_fromBlocks_zero₂₁, hA11, hB1]
    exact ⟨h0_stab.1, hA22⟩
  have hreidx : Matrix.reindex e.symm e.symm (A + B * ex3K) = (A + B * ex3K).submatrix e e := by
    ext i j; simp [Matrix.reindex_apply]
  exact (Matrix.isSchurStable_reindex e.symm _).mp (hreidx ▸ hblk_stab)

end ExactZohTrajectory

/-! ### 6. Displayed 4-decimal trajectory table and rounded LMI solution -/

section DisplayedTable

/-- Displayed 4-decimal past state matrix $X_-$ from the numerical table (`T = 5`). -/
noncomputable def ex3XminusTable : Matrix (Fin 3) (Fin 5) ℝ :=
  Matrix.of
    ![![1, 104 / 100, 10778 / 10000, 11086 / 10000, 11334 / 10000],
      ![2, 20498 / 10000, 20015 / 10000, 18597 / 10000, 18237 / 10000], ![0, 0, 0, 0, 0]]

/-- Definitional unfolding of `ex3XminusTable`. -/
theorem ex3XminusTable_def :
    ex3XminusTable = Matrix.of
      ![![(1 : ℝ), 104 / 100, 10778 / 10000, 11086 / 10000, 11334 / 10000],
        ![2, 20498 / 10000, 20015 / 10000, 18597 / 10000, 18237 / 10000], ![0, 0, 0, 0, 0]] := by
  rfl

/-- Entrywise evaluation of `ex3XminusTable`. -/
@[simp, grind =]
theorem ex3XminusTable_apply (i : Fin 3) (t : Fin 5) :
    ex3XminusTable i t =
      ![![(1 : ℝ), 104 / 100, 10778 / 10000, 11086 / 10000, 11334 / 10000],
        ![2, 20498 / 10000, 20015 / 10000, 18597 / 10000, 18237 / 10000], ![0, 0, 0, 0, 0]] i t :=
  by rfl

/-- Displayed 4-decimal future state matrix $X_+$ from the numerical table (`T = 5`). -/
noncomputable def ex3XplusTable : Matrix (Fin 3) (Fin 5) ℝ :=
  Matrix.of
    ![![104 / 100, 10778 / 10000, 11086 / 10000, 11334 / 10000, 11575 / 10000],
      ![20498 / 10000, 20015 / 10000, 18597 / 10000, 18237 / 10000, 18881 / 10000],
      ![0, 0, 0, 0, 0]]

/-- Definitional unfolding of `ex3XplusTable`. -/
theorem ex3XplusTable_def :
    ex3XplusTable = Matrix.of
      ![![(104 / 100 : ℝ), 10778 / 10000, 11086 / 10000, 11334 / 10000, 11575 / 10000],
        ![20498 / 10000, 20015 / 10000, 18597 / 10000, 18237 / 10000, 18881 / 10000],
        ![0, 0, 0, 0, 0]] := by rfl

/-- Entrywise evaluation of `ex3XplusTable`. -/
@[simp, grind =]
theorem ex3XplusTable_apply (i : Fin 3) (t : Fin 5) :
    ex3XplusTable i t =
      ![![(104 / 100 : ℝ), 10778 / 10000, 11086 / 10000, 11334 / 10000, 11575 / 10000],
        ![20498 / 10000, 20015 / 10000, 18597 / 10000, 18237 / 10000, 18881 / 10000],
        ![0, 0, 0, 0, 0]] i t := by rfl

/-- Top two rows $\hat{X}_- \in \mathbb{R}^{2 \times 5}$ of `ex3XminusTable`. -/
noncomputable def ex3XhatMinusTable : Matrix (Fin 2) (Fin 5) ℝ :=
  Matrix.of fun i t ↦ ex3XminusTable i.castSucc t

/-- Definitional unfolding of `ex3XhatMinusTable`. -/
theorem ex3XhatMinusTable_def :
    ex3XhatMinusTable = Matrix.of fun (i : Fin 2) (t : Fin 5) ↦ ex3XminusTable i.castSucc t := by
  rfl

/-- Entrywise evaluation of `ex3XhatMinusTable`. -/
@[simp, grind =]
theorem ex3XhatMinusTable_apply (i : Fin 2) (t : Fin 5) :
    ex3XhatMinusTable i t =
      ![![(1 : ℝ), 104 / 100, 10778 / 10000, 11086 / 10000, 11334 / 10000],
        ![2, 20498 / 10000, 20015 / 10000, 18597 / 10000, 18237 / 10000],
        ![0, 0, 0, 0, 0]] i.castSucc t := by rfl

/-- Displayed 4-decimal LMI solution matrix $\Theta \in \mathbb{R}^{5 \times 2}$. -/
noncomputable def ex3ThetaPaper : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of
    ![![-474426 / 10000, -9001 / 10000], ![-303733 / 10000, 177153 / 10000],
      ![-15964 / 10000, 323315 / 10000], ![492034 / 10000, 204120 / 10000],
      ![360139 / 10000, -689591 / 10000]]

/-- Definitional unfolding of `ex3ThetaPaper`. -/
theorem ex3ThetaPaper_def :
    ex3ThetaPaper = Matrix.of
      ![![(-474426 / 10000 : ℝ), -9001 / 10000], ![-303733 / 10000, 177153 / 10000],
        ![-15964 / 10000, 323315 / 10000], ![492034 / 10000, 204120 / 10000],
        ![360139 / 10000, -689591 / 10000]] := by rfl

/-- Entrywise evaluation of `ex3ThetaPaper`. -/
@[simp, grind =]
theorem ex3ThetaPaper_apply (t : Fin 5) (j : Fin 2) :
    ex3ThetaPaper t j =
      ![![(-474426 / 10000 : ℝ), -9001 / 10000], ![-303733 / 10000, 177153 / 10000],
        ![-15964 / 10000, 323315 / 10000], ![492034 / 10000, 204120 / 10000],
        ![360139 / 10000, -689591 / 10000]] t j := by rfl

private lemma ex3Table_data_props :
    (ex3XminusTable.rank = 2 ∧ ex3XminusTable.rank < 3) ∧
      (∃ hrank : ex3XminusTable.rank = 2,
        IsRowSpaceDecomp ex3XminusTable 1 (ex3XhatMinusTable.submatrix (finCongr hrank) id)) ∧
      SatisfiesRankDeficientRangeCond ex3XminusTable ex3Uminus ex3XplusTable :=
  rank_decomp_range_of_row_two_zero (fun t ↦ by fin_cases t <;> rfl)
    (fun t ↦ by fin_cases t <;> rfl) ex3XhatMinusTable (fun _ _ ↦ rfl)
    (by rw [Matrix.det_fin_two]; simp; norm_num)
    (by
      have hf0 : (finSumFinEquiv (m := 2) (n := 1)).symm 0 = Sum.inl 0 := by decide
      have hf1 : (finSumFinEquiv (m := 2) (n := 1)).symm 1 = Sum.inl 1 := by decide
      have hf2 : (finSumFinEquiv (m := 2) (n := 1)).symm 2 = Sum.inr 0 := by decide
      rw [Matrix.det_fin_three]
      simp [hf0, hf1, hf2]
      norm_num)

/-- The displayed table past state matrix `ex3XminusTable` has rank `2 < 3`. -/
theorem rank_ex3XminusTable : ex3XminusTable.rank = 2 ∧ ex3XminusTable.rank < 3 :=
  ex3Table_data_props.1

/-- `ex3XminusTable` admits the row-space decomposition `S = 1` with reduced matrix
`ex3XhatMinusTable`. -/
theorem isRowSpaceDecomp_ex3XminusTable :
    IsRowSpaceDecomp ex3XminusTable (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (ex3XhatMinusTable.submatrix (finCongr rank_ex3XminusTable.1) id) :=
  ex3Table_data_props.2.1.choose_spec

/-- The displayed table dataset `(ex3XminusTable, ex3Uminus, ex3XplusTable)` satisfies the
rank-deficient range conditions. -/
theorem satisfiesRankDeficientRangeCond_ex3XminusTable :
    SatisfiesRankDeficientRangeCond ex3XminusTable ex3Uminus ex3XplusTable :=
  ex3Table_data_props.2.2

/-- Agreement within `10⁻⁴` between `ex3XZohMinus` and the 4-decimal `ex3XminusTable`. -/
theorem abs_ex3XZohMinus_sub_ex3XminusTable_le (i : Fin 3) (t : Fin 5) :
    |ex3XZohMinus i t - ex3XminusTable i t| ≤ (10 : ℝ) ^ (-4 : ℤ) := by
  have h1 := abs_ex3XZoh_sub_ex3XApprox6_le t.castSucc i
  have h2 : |ex3XApprox6 t.castSucc i - ex3XminusTable i t| ≤ 5 * (10 : ℝ) ^ (-5 : ℤ) := by
    fin_cases t <;> fin_cases i <;> simp [ex3XApprox6] <;> norm_num
  have htri : |ex3XZohMinus i t - ex3XminusTable i t| ≤
      |ex3XZoh (t : ℕ) i - ex3XApprox6 t.castSucc i| +
        |ex3XApprox6 t.castSucc i - ex3XminusTable i t| := by
    simpa [ex3XZohMinus_apply, sub_eq_add_neg, add_assoc] using
      abs_add_le (ex3XZoh (t : ℕ) i - ex3XApprox6 t.castSucc i)
        (ex3XApprox6 t.castSucc i - ex3XminusTable i t)
  have ht_le : ((t.castSucc : Fin 6) : ℝ) ≤ 4 := by
    exact_mod_cast Nat.lt_succ_iff.mp t.isLt
  simp only [Fin.val_castSucc] at h1 ht_le
  rw [show (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 by norm_num] at h1
  rw [show (10 : ℝ) ^ (-5 : ℤ) = 1 / 100000 by norm_num] at h2
  rw [show (10 : ℝ) ^ (-4 : ℤ) = 1 / 10000 by norm_num]
  linarith

/-- Agreement within `10⁻⁴` between `ex3XZohPlus` and the 4-decimal `ex3XplusTable`. -/
theorem abs_ex3XZohPlus_sub_ex3XplusTable_le (i : Fin 3) (t : Fin 5) :
    |ex3XZohPlus i t - ex3XplusTable i t| ≤ (10 : ℝ) ^ (-4 : ℤ) := by
  have h1 := abs_ex3XZoh_sub_ex3XApprox6_le t.succ i
  have h2 : |ex3XApprox6 t.succ i - ex3XplusTable i t| ≤ 5 * (10 : ℝ) ^ (-5 : ℤ) := by
    fin_cases t <;> fin_cases i <;> simp [ex3XApprox6] <;> norm_num
  have htri : |ex3XZohPlus i t - ex3XplusTable i t| ≤
      |ex3XZoh ((t : ℕ) + 1) i - ex3XApprox6 t.succ i| +
        |ex3XApprox6 t.succ i - ex3XplusTable i t| := by
    simpa [ex3XZohPlus_apply, sub_eq_add_neg, add_assoc] using
      abs_add_le (ex3XZoh ((t : ℕ) + 1) i - ex3XApprox6 t.succ i)
        (ex3XApprox6 t.succ i - ex3XplusTable i t)
  have ht_le : ((t.succ : Fin 6) : ℝ) ≤ 5 := by
    exact_mod_cast Nat.succ_le_of_lt t.isLt
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at h1 ht_le
  rw [show (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 by norm_num] at h1
  rw [show (10 : ℝ) ^ (-5 : ℤ) = 1 / 100000 by norm_num] at h2
  rw [show (10 : ℝ) ^ (-4 : ℤ) = 1 / 10000 by norm_num]
  linarith

/-- Due to 4-decimal display rounding across the five columns, the unrounded consistent set
`SigmaD ex3XminusTable ex3Uminus ex3XplusTable` is empty. -/
theorem sigmaD_ex3Table_eq_empty : SigmaD ex3XminusTable ex3Uminus ex3XplusTable = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨A, B⟩ hAB
  rw [mem_sigmaD_iff] at hAB
  let c : Fin 5 → ℝ := ![-8458007, 14299456, -8458007, 2437861, 0]
  have hcX0 : ∑ t : Fin 5, ex3XminusTable 0 t * c t = 0 := by
    simp [c, Fin.sum_univ_five]; norm_num
  have hcX1 : ∑ t : Fin 5, ex3XminusTable 1 t * c t = 0 := by
    simp [c, Fin.sum_univ_five]; norm_num
  have hcU : ∑ t : Fin 5, ex3Uminus 0 t * c t = 0 := by simp [c, Fin.sum_univ_five]
  have h0 : ∑ t : Fin 5, ex3XplusTable 0 t * c t =
      ∑ t : Fin 5, (A * ex3XminusTable + B * ex3Uminus) 0 t * c t :=
    Finset.sum_congr rfl fun t _ ↦ by rw [congrFun (congrFun hAB 0) t]
  have hR : ∑ t : Fin 5, (A * ex3XminusTable + B * ex3Uminus) 0 t * c t = 0 := by
    have hx2 : ∀ t : Fin 5, ex3XminusTable 2 t = 0 := fun t ↦ by fin_cases t <;> rfl
    have hexp : ∑ t : Fin 5, (A * ex3XminusTable + B * ex3Uminus) 0 t * c t =
        A 0 0 * (∑ t : Fin 5, ex3XminusTable 0 t * c t) +
          A 0 1 * (∑ t : Fin 5, ex3XminusTable 1 t * c t) +
          B 0 0 * (∑ t : Fin 5, ex3Uminus 0 t * c t) := by
      have hrow : ∀ t : Fin 5, (A * ex3XminusTable + B * ex3Uminus) 0 t * c t =
          A 0 0 * (ex3XminusTable 0 t * c t) + A 0 1 * (ex3XminusTable 1 t * c t) +
            B 0 0 * (ex3Uminus 0 t * c t) := fun t ↦ by
        rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three,
          Fin.sum_univ_one, hx2 t]
        ring
      simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, hcX0, hcX1, hcU]; ring
  have hL : ∑ t : Fin 5, ex3XplusTable 0 t * c t = 1075747 / 500 := by
    simp [c, Fin.sum_univ_five]; norm_num
  rw [hL, hR] at h0; norm_num at h0

/-- The 4-decimal rounded LMI matrix `ex3ThetaPaper` satisfies small symmetry and feedback-gain
rounding residuals against `ex3XhatMinusTable` and `ex3K1`. -/
theorem ex3ThetaPaper_residual :
    |(ex3XhatMinusTable * ex3ThetaPaper) 0 1 - (ex3XhatMinusTable * ex3ThetaPaper) 1 0| ≤
        2 * (10 : ℝ) ^ (-3 : ℤ) ∧
      (∀ j : Fin 2,
        |(ex3Uminus * ex3ThetaPaper - ex3K1 * (ex3XhatMinusTable * ex3ThetaPaper)) 0 j| ≤
          3 * (10 : ℝ) ^ (-2 : ℤ)) := by
  refine ⟨by simp [Matrix.mul_apply, Fin.sum_univ_five]; norm_num, fun j ↦ ?_⟩
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_two] <;> norm_num

end DisplayedTable

end Papers.arxiv_2510_25452
