module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bělík, Jesse Chan, Akil Narayan,
   "Efficient and Robust Carathéodory-Steinitz Pruning of Positive Discrete Measures",
   arXiv:2510.14916 (v3), https://arxiv.org/abs/2510.14916v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sort
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2510_14916.DiscreteMeasures

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Carathéodory-Steinitz Pruning, Finite Tchakaloff's Theorem, and Moment Polyhedra

This module formalizes single-step kernel pruning, the constructive Carathéodory-Steinitz pruning
(CSP) algorithm, conic and convex Carathéodory theorems, Tchakaloff's measure compression theorem
for finitely supported discrete measures, and the extreme-point sparsity of linear programming
moment-weight polyhedra, following Section 2 of `arXiv:2510.14916`.

## Main declarations

* `PruneSign`, `posKernelIndices`, `negKernelIndices`, `zeroKernelIndices`: sign choices and
  index partitions $S_+$, $S_-$, $S_0$ of a kernel vector $\mathbf{n} \in \mathbb{R}^K$.
* `cspStepPos`, `cspStepNeg`, `csp_interior_pos_iff`, `csp_boundary_pos_iff`,
  `csp_boundary_neg_iff`: pruning step constants $c_+, c_-$ and exact positivity/boundary
  equivalences for $\mathbf{w} - c \mathbf{n}$.
* `selectPruneStep`, `minNormSigSelect`, `selectPruneStep_minNormSigSelect_spec`: general sign
  selection rule and minimum-norm perturbation selector.
* `cspAlgorithm`, `cspAlgorithm_spec`, `cspFullRankAlgorithm`,
  `exists_csp_terminates_gt_minimal_quadrature`: constructive iterative CSP algorithm, full-rank
  continuation, and non-minimality witness.
* `caratheodory_conic`, `caratheodory_convex`, `finite_tchakaloff`: constructive proofs of conic
  and convex Carathéodory theorems and finite Tchakaloff quadrature compression.
* `momentWeightPolyhedron`, `momentWeightPolyhedron_eq_affineKernel`,
  `card_support_le_of_mem_extremePoints_momentWeightPolyhedron`,
  `card_support_le_of_unique_lp_minimizer`: moment-weight polyhedron $W$, affine cokernel
  representation, and $N$-sparsity of extreme points and unique LP minimizers.

## Source correspondence

* `contents.tex` (`arXiv:2510.14916`):
  - Section `\label{ssec:tchakaloff}`,
    `contents.tex:73-75`: `finite_tchakaloff`, `caratheodory_conic`, `caratheodory_convex`.
  - Section `\label{ssec:cs-pruning}`, `\eqref{eq:mc-def}`, `contents.tex:113-117`,
    `\eqref{eq:sigma}`, `\eqref{eq:sigselect-example}`: `posKernelIndices`, `negKernelIndices`,
    `zeroKernelIndices`, `cspStepPos`, `cspStepNeg`, `csp_interior_pos_iff`,
    `csp_boundary_pos_iff`, `csp_boundary_neg_iff`, `selectPruneStep`, `minNormSigSelect`.
  - `\label{alg:csp}`, `contents.tex:152-154`: `cspAlgorithm`, `cspAlgorithm_spec`,
    `cspFullRankAlgorithm`, `exists_csp_terminates_gt_minimal_quadrature`.
  - Section `\label{ssec:alternatives}`, `\eqref{eq:W1}`, `\eqref{eq:W2}`, `\eqref{eq:lp}`:
    `momentWeightPolyhedron`, `momentWeightPolyhedron_eq_affineKernel`,
    `card_support_le_of_mem_extremePoints_momentWeightPolyhedron`,
    `card_support_le_of_unique_lp_minimizer`.
-/

public section

open MeasureTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2510_14916

section SingleStepPruning

/-- Sign choice $\sigma \in \{+, -\}$ selecting between the positive and negative pruning step
constants $c_+$ and $c_-$ (`\eqref{eq:sigma}`). -/
inductive PruneSign : Type
  | pos : PruneSign
  | neg : PruneSign

/-- Decidable equality on `PruneSign`. -/
instance instDecidableEqPruneSign : DecidableEq PruneSign := fun a b ↦
  match a, b with
  | .pos, .pos => isTrue rfl
  | .neg, .neg => isTrue rfl
  | .pos, .neg => isFalse (by intro h; cases h)
  | .neg, .pos => isFalse (by intro h; cases h)

/-- Finite enumeration of `PruneSign`. -/
instance instFintypePruneSign : Fintype PruneSign where
  elems := {.pos, .neg}
  complete x := by cases x <;> simp

/-- Subset $S_+ = \{m \mid n_m > 0\}$ of strictly positive kernel entries (`contents.tex:104`). -/
noncomputable def posKernelIndices {K : ℕ} (n : Fin K → ℝ) : Finset (Fin K) := by
  classical exact Finset.univ.filter (fun m ↦ 0 < n m)

/-- Subset $S_- = \{m \mid n_m < 0\}$ of strictly negative kernel entries (`contents.tex:104`). -/
noncomputable def negKernelIndices {K : ℕ} (n : Fin K → ℝ) : Finset (Fin K) := by
  classical exact Finset.univ.filter (fun m ↦ n m < 0)

/-- Subset $S_0 = \{m \mid n_m = 0\}$ of zero kernel entries (`contents.tex:105`). -/
noncomputable def zeroKernelIndices {K : ℕ} (n : Fin K → ℝ) : Finset (Fin K) := by
  classical exact Finset.univ.filter (fun m ↦ n m = 0)

@[simp, grind =]
theorem mem_posKernelIndices {K : ℕ} {n : Fin K → ℝ} {m : Fin K} :
    m ∈ posKernelIndices n ↔ 0 < n m := by classical simp [posKernelIndices]

@[simp, grind =]
theorem mem_negKernelIndices {K : ℕ} {n : Fin K → ℝ} {m : Fin K} :
    m ∈ negKernelIndices n ↔ n m < 0 := by classical simp [negKernelIndices]

@[simp, grind =]
theorem mem_zeroKernelIndices {K : ℕ} {n : Fin K → ℝ} {m : Fin K} :
    m ∈ zeroKernelIndices n ↔ n m = 0 := by classical simp [zeroKernelIndices]

/-- Disjointness of $S_+$ and $S_-$. -/
theorem disjoint_posKernelIndices_negKernelIndices {K : ℕ} (n : Fin K → ℝ) :
    Disjoint (posKernelIndices n) (negKernelIndices n) := by
  exact Finset.disjoint_left.mpr fun m hp hn ↦
    lt_asymm (mem_posKernelIndices.mp hp) (mem_negKernelIndices.mp hn)

/-- Disjointness of $S_+$ and $S_0$. -/
theorem disjoint_posKernelIndices_zeroKernelIndices {K : ℕ} (n : Fin K → ℝ) :
    Disjoint (posKernelIndices n) (zeroKernelIndices n) := by
  exact Finset.disjoint_left.mpr fun m hp hz ↦
    (mem_posKernelIndices.mp hp).ne' (mem_zeroKernelIndices.mp hz)

/-- Disjointness of $S_-$ and $S_0$. -/
theorem disjoint_negKernelIndices_zeroKernelIndices {K : ℕ} (n : Fin K → ℝ) :
    Disjoint (negKernelIndices n) (zeroKernelIndices n) := by
  exact Finset.disjoint_left.mpr fun m hn hz ↦
    (mem_negKernelIndices.mp hn).ne (mem_zeroKernelIndices.mp hz)

/-- Partition identity $[K] = S_+ \cup S_- \cup S_0$ (`contents.tex:106`). -/
theorem posKernelIndices_union_neg_union_zero {K : ℕ} (n : Fin K → ℝ) :
    posKernelIndices n ∪ negKernelIndices n ∪ zeroKernelIndices n = Finset.univ := by
  ext m
  simp only [Finset.mem_union, mem_posKernelIndices, mem_negKernelIndices, mem_zeroKernelIndices,
    Finset.mem_univ, iff_true]
  rcases lt_trichotomy 0 (n m) with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr h.symm
  · exact Or.inl (Or.inr h)

theorem mem_posKernelIndices_union_negKernelIndices {K : ℕ} {n : Fin K → ℝ} {m : Fin K} :
    m ∈ posKernelIndices n ∪ negKernelIndices n ↔ n m ≠ 0 := by
  simp only [Finset.mem_union, mem_posKernelIndices, mem_negKernelIndices]
  exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩

/-- Nonemptiness of $S_+ \cup S_-$ characterizes nonzero kernel vectors (`contents.tex:108`). -/
theorem posKernelIndices_union_negKernelIndices_nonempty_iff {K : ℕ} {n : Fin K → ℝ} :
    (posKernelIndices n ∪ negKernelIndices n).Nonempty ↔ n ≠ 0 := by
  simp only [Finset.Nonempty, mem_posKernelIndices_union_negKernelIndices, ne_eq, funext_iff,
    Pi.zero_apply, not_forall]

/-- Positive pruning step constant $c_+ = \min_{m \in S_+} (w_m / n_m)$ (`\eqref{eq:mc-def}`). -/
noncomputable def cspStepPos {K : ℕ} (w n : Fin K → ℝ)
    (hpos : (posKernelIndices n).Nonempty) : ℝ :=
  (posKernelIndices n).inf' hpos (fun m ↦ w m / n m)

/-- Definitional unfolding of `cspStepPos`. -/
theorem cspStepPos_def {K : ℕ} (w n : Fin K → ℝ) (hpos : (posKernelIndices n).Nonempty) :
    cspStepPos w n hpos = (posKernelIndices n).inf' hpos (fun m ↦ w m / n m) := by rfl

/-- Negative pruning step constant $c_- = \max_{m \in S_-} (w_m / n_m)$ (`\eqref{eq:mc-def}`). -/
noncomputable def cspStepNeg {K : ℕ} (w n : Fin K → ℝ)
    (hneg : (negKernelIndices n).Nonempty) : ℝ :=
  (negKernelIndices n).sup' hneg (fun m ↦ w m / n m)

/-- Definitional unfolding of `cspStepNeg`. -/
theorem cspStepNeg_def {K : ℕ} (w n : Fin K → ℝ) (hneg : (negKernelIndices n).Nonempty) :
    cspStepNeg w n hneg = (negKernelIndices n).sup' hneg (fun m ↦ w m / n m) := by rfl

/-- Upper bound $c_+ \leq w_m / n_m$ on $S_+$. -/
theorem cspStepPos_le {K : ℕ} (w n : Fin K → ℝ) (hpos : (posKernelIndices n).Nonempty)
    {m : Fin K} (hm : m ∈ posKernelIndices n) :
    cspStepPos w n hpos ≤ w m / n m := by exact Finset.inf'_le _ hm

/-- Attainment of $c_+$ on $S_+$ (`\eqref{eq:mc-def}`). -/
theorem exists_mem_posKernelIndices_eq_cspStepPos {K : ℕ} (w n : Fin K → ℝ)
    (hpos : (posKernelIndices n).Nonempty) :
    ∃ m ∈ posKernelIndices n, cspStepPos w n hpos = w m / n m := by
  obtain ⟨m, hm, heq⟩ := Finset.exists_mem_eq_inf' hpos (fun m ↦ w m / n m)
  exact ⟨m, hm, heq⟩

/-- Lower bound $w_m / n_m \leq c_-$ on $S_-$. -/
theorem le_cspStepNeg {K : ℕ} (w n : Fin K → ℝ) (hneg : (negKernelIndices n).Nonempty)
    {m : Fin K} (hm : m ∈ negKernelIndices n) :
    w m / n m ≤ cspStepNeg w n hneg := by exact Finset.le_sup' (fun m ↦ w m / n m) hm

/-- Attainment of $c_-$ on $S_-$ (`\eqref{eq:mc-def}`). -/
theorem exists_mem_negKernelIndices_eq_cspStepNeg {K : ℕ} (w n : Fin K → ℝ)
    (hneg : (negKernelIndices n).Nonempty) :
    ∃ m ∈ negKernelIndices n, cspStepNeg w n hneg = w m / n m := by
  obtain ⟨m, hm, heq⟩ := Finset.exists_mem_eq_sup' hneg (fun m ↦ w m / n m)
  exact ⟨m, hm, heq⟩

/-- For nonnegative weights, $c_+ = \min_{m \in S_+} \lvert w_m / n_m \rvert$
(`\eqref{eq:mc-def}`). -/
theorem cspStepPos_eq_inf'_abs {K : ℕ} {w : Fin K → ℝ} (hw : ∀ m, 0 ≤ w m) (n : Fin K → ℝ)
    (hpos : (posKernelIndices n).Nonempty) :
    cspStepPos w n hpos = (posKernelIndices n).inf' hpos (fun m ↦ |w m / n m|) := by
  exact Finset.inf'_congr hpos rfl fun m hm ↦
    (abs_of_nonneg (div_nonneg (hw m) (mem_posKernelIndices.mp hm).le)).symm

/-- For nonnegative weights, $c_- = -\min_{m \in S_-} \lvert w_m / n_m \rvert$
(`\eqref{eq:mc-def}`). -/
theorem cspStepNeg_eq_neg_inf'_abs {K : ℕ} {w : Fin K → ℝ} (hw : ∀ m, 0 ≤ w m) (n : Fin K → ℝ)
    (hneg : (negKernelIndices n).Nonempty) :
    cspStepNeg w n hneg = -(negKernelIndices n).inf' hneg (fun m ↦ |w m / n m|) := by
  rw [cspStepNeg_def]
  obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_inf' hneg (fun m ↦ |w m / n m|)
  refine le_antisymm ((Finset.sup'_le_iff hneg _).mpr fun k hk ↦ ?_) ?_
  · have hle_k : w k / n k ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (hw k) (mem_negKernelIndices.mp hk).le
    linarith [hm_eq ▸ Finset.inf'_le (f := fun j ↦ |w j / n j|) hk, abs_of_nonpos hle_k]
  · rw [hm_eq, abs_of_nonpos (div_nonpos_of_nonneg_of_nonpos (hw m)
      (mem_negKernelIndices.mp hm).le), neg_neg]
    exact Finset.le_sup' (f := fun j ↦ w j / n j) hm

/-- Nonnegativity $0 \leq c_+$ for nonnegative weights. -/
theorem cspStepPos_nonneg {K : ℕ} {w : Fin K → ℝ} (hw : ∀ m, 0 ≤ w m) (n : Fin K → ℝ)
    (hpos : (posKernelIndices n).Nonempty) : 0 ≤ cspStepPos w n hpos := by
  rw [cspStepPos_def, Finset.le_inf'_iff]
  exact fun m hm ↦ div_nonneg (hw m) (mem_posKernelIndices.mp hm).le

/-- Strict positivity $0 < c_+$ when $\mathbf{w} > \mathbf{0}$ (`contents.tex:113`). -/
theorem zero_lt_cspStepPos {K : ℕ} {w : Fin K → ℝ} (hw : ∀ m, 0 < w m) (n : Fin K → ℝ)
    (hpos : (posKernelIndices n).Nonempty) : 0 < cspStepPos w n hpos := by
  exact (Finset.lt_inf'_iff hpos).mpr fun m hm ↦ div_pos (hw m) (mem_posKernelIndices.mp hm)

/-- Nonpositivity $c_- \leq 0$ for nonnegative weights. -/
theorem cspStepNeg_nonpos {K : ℕ} {w : Fin K → ℝ} (hw : ∀ m, 0 ≤ w m) (n : Fin K → ℝ)
    (hneg : (negKernelIndices n).Nonempty) : cspStepNeg w n hneg ≤ 0 := by
  exact (Finset.sup'_le_iff hneg _).mpr fun m hm ↦
    div_nonpos_of_nonneg_of_nonpos (hw m) (mem_negKernelIndices.mp hm).le

/-- Strict negativity $c_- < 0$ when $\mathbf{w} > \mathbf{0}$ (`contents.tex:113`). -/
theorem cspStepNeg_lt_zero {K : ℕ} {w : Fin K → ℝ} (hw : ∀ m, 0 < w m) (n : Fin K → ℝ)
    (hneg : (negKernelIndices n).Nonempty) : cspStepNeg w n hneg < 0 := by
  exact (Finset.sup'_lt_iff hneg).mpr fun m hm ↦
    div_neg_of_pos_of_neg (hw m) (mem_negKernelIndices.mp hm)

/-- General interior positivity equivalence without assuming both $S_+$ and $S_-$ are nonempty,
treating empty $S_\pm$ as $\pm\infty$ (`contents.tex:113-115`). -/
theorem csp_interior_pos_general_iff {K N : ℕ} (V : Matrix (Fin K) (Fin N) ℝ)
    {w n : Fin K → ℝ} {η : Fin N → ℝ} (hw : ∀ m, 0 < w m)
    (hV : Vᵀ *ᵥ w = η) (hn : Vᵀ *ᵥ n = 0) (c : ℝ) :
    ((∀ hneg : (negKernelIndices n).Nonempty, cspStepNeg w n hneg < c) ∧
      (∀ hpos : (posKernelIndices n).Nonempty, c < cspStepPos w n hpos)) ↔
      Vᵀ *ᵥ (w - c • n) = η ∧ ∀ m, 0 < (w - c • n) m := by
  have hmom : Vᵀ *ᵥ (w - c • n) = η := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hV, hn, smul_zero, sub_zero]
  constructor
  · rintro ⟨hc_neg, hc_pos⟩
    refine ⟨hmom, fun m ↦ sub_pos.mpr ?_⟩
    rcases lt_trichotomy 0 (n m) with hm | hm | hm
    · have hm_mem : m ∈ posKernelIndices n := mem_posKernelIndices.mpr hm
      exact (lt_div_iff₀ hm).mp ((Finset.lt_inf'_iff ⟨m, hm_mem⟩).mp (hc_pos ⟨m, hm_mem⟩) m hm_mem)
    · simpa [← hm] using hw m
    · have hm_mem : m ∈ negKernelIndices n := mem_negKernelIndices.mpr hm
      exact (div_lt_iff_of_neg hm).mp
        ((Finset.sup'_lt_iff ⟨m, hm_mem⟩).mp (hc_neg ⟨m, hm_mem⟩) m hm_mem)
  · rintro ⟨_, hpos_vec⟩
    exact ⟨fun hneg ↦ (Finset.sup'_lt_iff hneg).mpr fun m hm ↦
        (div_lt_iff_of_neg (mem_negKernelIndices.mp hm)).mpr (sub_pos.mp (hpos_vec m)),
      fun hpos ↦ (Finset.lt_inf'_iff hpos).mpr fun m hm ↦
        (lt_div_iff₀ (mem_posKernelIndices.mp hm)).mpr (sub_pos.mp (hpos_vec m))⟩

/-- Interior positivity equivalence (`contents.tex:115`): for $\mathbf{w} > \mathbf{0}$ and
$\mathbf{V}^T \mathbf{n} = \mathbf{0}$ with both $S_+$ and $S_-$ nonempty,
$c \in (c_-, c_+)$ if and only if $\mathbf{V}^T(\mathbf{w} - c\mathbf{n}) = \boldsymbol{\eta}$ and
$\mathbf{w} - c\mathbf{n} > \mathbf{0}$. -/
theorem csp_interior_pos_iff {K N : ℕ} (V : Matrix (Fin K) (Fin N) ℝ)
    {w n : Fin K → ℝ} {η : Fin N → ℝ} (hw : ∀ m, 0 < w m) (hV : Vᵀ *ᵥ w = η) (hn : Vᵀ *ᵥ n = 0)
    (hpos : (posKernelIndices n).Nonempty) (hneg : (negKernelIndices n).Nonempty) (c : ℝ) :
    c ∈ Set.Ioo (cspStepNeg w n hneg) (cspStepPos w n hpos) ↔
      Vᵀ *ᵥ (w - c • n) = η ∧ ∀ m, 0 < (w - c • n) m := by
  rw [Set.mem_Ioo, ← csp_interior_pos_general_iff V hw hV hn c]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun _ ↦ h₁, fun _ ↦ h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁ hneg, h₂ hpos⟩⟩

/-- Positive boundary equivalence (`contents.tex:116`): $c = c_+$ if and only if
$\mathbf{V}^T(\mathbf{w} - c\mathbf{n}) = \boldsymbol{\eta}$, $\mathbf{w} - c\mathbf{n} \geq 0$,
and $\mathbf{w} - c\mathbf{n}$ vanishes at some index in $S_+$. -/
theorem csp_boundary_pos_iff {K N : ℕ} (V : Matrix (Fin K) (Fin N) ℝ)
    {w n : Fin K → ℝ} {η : Fin N → ℝ} (hw : ∀ m, 0 ≤ w m) (hV : Vᵀ *ᵥ w = η) (hn : Vᵀ *ᵥ n = 0)
    (hpos : (posKernelIndices n).Nonempty) (c : ℝ) :
    c = cspStepPos w n hpos ↔
      Vᵀ *ᵥ (w - c • n) = η ∧ (∀ m, 0 ≤ (w - c • n) m) ∧
        ∃ m ∈ posKernelIndices n, (w - c • n) m = 0 := by
  have hmom : Vᵀ *ᵥ (w - c • n) = η := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hV, hn, smul_zero, sub_zero]
  constructor
  · rintro rfl
    refine ⟨hmom, fun m ↦ sub_nonneg.mpr ?_, ?_⟩
    · rcases lt_trichotomy 0 (n m) with hm | hm | hm
      · exact (le_div_iff₀ hm).mp (cspStepPos_le w n hpos (mem_posKernelIndices.mpr hm))
      · simpa [← hm] using hw m
      · exact (mul_nonpos_of_nonneg_of_nonpos (cspStepPos_nonneg hw n hpos) hm.le).trans (hw m)
    · obtain ⟨m, hm, hm_eq⟩ := exists_mem_posKernelIndices_eq_cspStepPos w n hpos
      exact ⟨m, hm, by simp [hm_eq, div_mul_cancel₀ _ (mem_posKernelIndices.mp hm).ne']⟩
  · rintro ⟨_, hnn, m, hm, hm_zero⟩
    change w m - c * n m = 0 at hm_zero
    have hc_eq : c = w m / n m := by
      rw [sub_eq_zero.mp hm_zero, mul_div_cancel_right₀ c (mem_posKernelIndices.mp hm).ne']
    refine le_antisymm ?_ (hc_eq ▸ cspStepPos_le w n hpos hm)
    rw [cspStepPos_def, Finset.le_inf'_iff]
    exact fun k hk ↦ (le_div_iff₀ (mem_posKernelIndices.mp hk)).mpr (sub_nonneg.mp (hnn k))

/-- Negative boundary equivalence (`contents.tex:116`): $c = c_-$ if and only if
$\mathbf{V}^T(\mathbf{w} - c\mathbf{n}) = \boldsymbol{\eta}$, $\mathbf{w} - c\mathbf{n} \geq 0$,
and $\mathbf{w} - c\mathbf{n}$ vanishes at some index in $S_-$. -/
theorem csp_boundary_neg_iff {K N : ℕ} (V : Matrix (Fin K) (Fin N) ℝ)
    {w n : Fin K → ℝ} {η : Fin N → ℝ} (hw : ∀ m, 0 ≤ w m) (hV : Vᵀ *ᵥ w = η) (hn : Vᵀ *ᵥ n = 0)
    (hneg : (negKernelIndices n).Nonempty) (c : ℝ) :
    c = cspStepNeg w n hneg ↔
      Vᵀ *ᵥ (w - c • n) = η ∧ (∀ m, 0 ≤ (w - c • n) m) ∧
        ∃ m ∈ negKernelIndices n, (w - c • n) m = 0 := by
  have hmom : Vᵀ *ᵥ (w - c • n) = η := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hV, hn, smul_zero, sub_zero]
  constructor
  · rintro rfl
    refine ⟨hmom, fun m ↦ sub_nonneg.mpr ?_, ?_⟩
    · rcases lt_trichotomy 0 (n m) with hm | hm | hm
      · exact (mul_nonpos_of_nonpos_of_nonneg (cspStepNeg_nonpos hw n hneg) hm.le).trans (hw m)
      · simpa [← hm] using hw m
      · exact (div_le_iff_of_neg hm).mp (le_cspStepNeg w n hneg (mem_negKernelIndices.mpr hm))
    · obtain ⟨m, hm, hm_eq⟩ := exists_mem_negKernelIndices_eq_cspStepNeg w n hneg
      exact ⟨m, hm, by simp [hm_eq, div_mul_cancel₀ _ (mem_negKernelIndices.mp hm).ne]⟩
  · rintro ⟨_, hnn, m, hm, hm_zero⟩
    change w m - c * n m = 0 at hm_zero
    have hc_eq : c = w m / n m := by
      rw [sub_eq_zero.mp hm_zero, mul_div_cancel_right₀ c (mem_negKernelIndices.mp hm).ne]
    exact le_antisymm (hc_eq ▸ le_cspStepNeg w n hneg hm)
      ((Finset.sup'_le_iff hneg _).mpr fun k hk ↦
        (div_le_iff_of_neg (mem_negKernelIndices.mp hk)).mpr (sub_nonneg.mp (hnn k)))

/-- Select the pruning step constant $c_\sigma$ according to `\eqref{eq:sigma}`, returning $c_+$
when $S_- = \emptyset$, $c_-$ when $S_+ = \emptyset$, and otherwise dispatching on
`sigSelect V w n`. -/
noncomputable def selectPruneStep {K N : ℕ}
    (sigSelect : Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (V : Matrix (Fin K) (Fin N) ℝ) (w n : Fin K → ℝ) (hn : n ≠ 0) : ℝ := by
  classical
  exact if hneg : (negKernelIndices n).Nonempty then
    if hpos : (posKernelIndices n).Nonempty then
      match sigSelect V w n with
      | .pos => cspStepPos w n hpos
      | .neg => cspStepNeg w n hneg
    else cspStepNeg w n hneg
  else cspStepPos w n (by
    rcases posKernelIndices_union_negKernelIndices_nonempty_iff.mpr hn with ⟨m, hm⟩
    exact ⟨m, (Finset.mem_union.mp hm).resolve_right (fun h ↦ hneg ⟨m, h⟩)⟩)

/-- Every `selectPruneStep` output equals either $c_+$ or $c_-$. -/
theorem selectPruneStep_eq_pos_or_neg {K N : ℕ}
    (sigSelect : Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (V : Matrix (Fin K) (Fin N) ℝ) (w n : Fin K → ℝ) (hn : n ≠ 0) :
    (∃ hpos : (posKernelIndices n).Nonempty,
      selectPruneStep sigSelect V w n hn = cspStepPos w n hpos) ∨
    (∃ hneg : (negKernelIndices n).Nonempty,
      selectPruneStep sigSelect V w n hn = cspStepNeg w n hneg) := by
  classical
  by_cases hneg : (negKernelIndices n).Nonempty
  · by_cases hpos : (posKernelIndices n).Nonempty
    · have h_eq : selectPruneStep sigSelect V w n hn =
          match sigSelect V w n with
          | .pos => cspStepPos w n hpos
          | .neg => cspStepNeg w n hneg := by simp [selectPruneStep, hneg, hpos]
      cases hsig : sigSelect V w n <;> simp only [hsig] at h_eq
      · exact Or.inl ⟨hpos, h_eq⟩
      · exact Or.inr ⟨hneg, h_eq⟩
    · exact Or.inr ⟨hneg, by simp [selectPruneStep, hneg, hpos]⟩
  · have hpos' : (posKernelIndices n).Nonempty := by
      rcases posKernelIndices_union_negKernelIndices_nonempty_iff.mpr hn with ⟨m, hm⟩
      exact ⟨m, (Finset.mem_union.mp hm).resolve_right (fun h ↦ hneg ⟨m, h⟩)⟩
    exact Or.inl ⟨hpos', by simp [selectPruneStep, hneg]⟩

/-- Correctness of single-step pruning (`contents.tex:118`, `\eqref{eq:sigma}`): for nonnegative
weights $\mathbf{w}$ and nonzero $\mathbf{n} \in \ker(\mathbf{V}^T)$, updating by
$c = \mathrm{selectPruneStep}$ preserves moments, maintains nonnegativity, and zeros out at least
one entry where $n_m \neq 0$. -/
theorem selectPruneStep_spec {K N : ℕ}
    (sigSelect : Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (V : Matrix (Fin K) (Fin N) ℝ) {w n : Fin K → ℝ}
    (hw : ∀ m, 0 ≤ w m) (hn_ker : Vᵀ *ᵥ n = 0) (hn : n ≠ 0) :
    Vᵀ *ᵥ (w - selectPruneStep sigSelect V w n hn • n) = Vᵀ *ᵥ w ∧
      (∀ m, 0 ≤ (w - selectPruneStep sigSelect V w n hn • n) m) ∧
      ∃ m, n m ≠ 0 ∧ (w - selectPruneStep sigSelect V w n hn • n) m = 0 := by
  rcases selectPruneStep_eq_pos_or_neg sigSelect V w n hn with ⟨hpos, heq⟩ | ⟨hneg, heq⟩
  · obtain ⟨hmom, hnn, m, hm, hm0⟩ := (csp_boundary_pos_iff V hw rfl hn_ker hpos _).mp heq
    exact ⟨hmom, hnn, m, (mem_posKernelIndices.mp hm).ne', hm0⟩
  · obtain ⟨hmom, hnn, m, hm, hm0⟩ := (csp_boundary_neg_iff V hw rfl hn_ker hneg _).mp heq
    exact ⟨hmom, hnn, m, (mem_negKernelIndices.mp hm).ne, hm0⟩

/-- Minimum-norm sign selector `\eqref{eq:sigselect-example}`, choosing `PruneSign.pos` when
$\lvert c_+ \rvert \leq \lvert c_- \rvert$ and `PruneSign.neg` otherwise. -/
noncomputable def minNormSigSelect {K N : ℕ} :
    Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign :=
  fun _ w n ↦ by
    classical
    exact if h : (posKernelIndices n).Nonempty ∧ (negKernelIndices n).Nonempty then
      if |cspStepPos w n h.1| ≤ |cspStepNeg w n h.2| then .pos else .neg
    else .pos

/-- Definitional characterization of `minNormSigSelect` when both $S_+$ and $S_-$ are nonempty. -/
theorem minNormSigSelect_of_both_nonempty {K N : ℕ} (V : Matrix (Fin K) (Fin N) ℝ)
    (w n : Fin K → ℝ) (hpos : (posKernelIndices n).Nonempty)
    (hneg : (negKernelIndices n).Nonempty) :
    minNormSigSelect V w n =
      if |cspStepPos w n hpos| ≤ |cspStepNeg w n hneg| then .pos else .neg := by
  classical simp [minNormSigSelect, hpos, hneg]

/-- Global minimum-ratio characterization of `selectPruneStep` with `minNormSigSelect`
(`\eqref{eq:sigselect-example}`, `contents.tex:129-131`): $c = w_m / n_m$ at an index
$m \in S_+ \cup S_-$ minimizing $w_k / \lvert n_k \rvert$ over $S_+ \cup S_-$. -/
theorem selectPruneStep_minNormSigSelect_spec {K N : ℕ} (V : Matrix (Fin K) (Fin N) ℝ)
    {w n : Fin K → ℝ} (hw : ∀ m, 0 ≤ w m) (hn : n ≠ 0) :
    ∃ m ∈ posKernelIndices n ∪ negKernelIndices n,
      selectPruneStep minNormSigSelect V w n hn = w m / n m ∧
      ∀ k ∈ posKernelIndices n ∪ negKernelIndices n, w m / |n m| ≤ w k / |n k| := by
  classical
  have hpos_r : ∀ {k : Fin K}, k ∈ posKernelIndices n → w k / |n k| = w k / n k :=
    fun hk ↦ by rw [abs_of_pos (mem_posKernelIndices.mp hk)]
  have hneg_r : ∀ {k : Fin K}, k ∈ negKernelIndices n → w k / |n k| = -(w k / n k) :=
    fun hk ↦ by rw [abs_of_neg (mem_negKernelIndices.mp hk), div_neg]
  by_cases hneg : (negKernelIndices n).Nonempty
  · by_cases hpos : (posKernelIndices n).Nonempty
    · simp only [selectPruneStep, hneg, hpos, ↓reduceDIte,
        minNormSigSelect_of_both_nonempty V w n hpos hneg]
      have habs_p := abs_of_nonneg (cspStepPos_nonneg hw n hpos)
      have habs_n := abs_of_nonpos (cspStepNeg_nonpos hw n hneg)
      split_ifs with hle
      · obtain ⟨m, hm, hm_eq⟩ := exists_mem_posKernelIndices_eq_cspStepPos w n hpos
        refine ⟨m, Finset.mem_union_left _ hm, hm_eq, fun k hk ↦ ?_⟩
        rw [hpos_r hm, ← hm_eq]
        rcases Finset.mem_union.mp hk with hkp | hkn
        · rw [hpos_r hkp]; exact cspStepPos_le w n hpos hkp
        · rw [hneg_r hkn]; linarith [hle, habs_p, habs_n, le_cspStepNeg w n hneg hkn]
      · obtain ⟨m, hm, hm_eq⟩ := exists_mem_negKernelIndices_eq_cspStepNeg w n hneg
        refine ⟨m, Finset.mem_union_right _ hm, hm_eq, fun k hk ↦ ?_⟩
        rw [hneg_r hm, ← hm_eq]
        rcases Finset.mem_union.mp hk with hkp | hkn
        · rw [hpos_r hkp]; linarith [not_le.mp hle, habs_p, habs_n, cspStepPos_le w n hpos hkp]
        · rw [hneg_r hkn]; linarith [le_cspStepNeg w n hneg hkn]
    · simp only [selectPruneStep, hneg, hpos, ↓reduceDIte]
      obtain ⟨m, hm, hm_eq⟩ := exists_mem_negKernelIndices_eq_cspStepNeg w n hneg
      refine ⟨m, Finset.mem_union_right _ hm, hm_eq, fun k hk ↦ ?_⟩
      have hkn := (Finset.mem_union.mp hk).resolve_left (fun h ↦ hpos ⟨k, h⟩)
      rw [hneg_r hm, hneg_r hkn, ← hm_eq]
      linarith [le_cspStepNeg w n hneg hkn]
  · simp only [selectPruneStep, hneg, ↓reduceDIte]
    have hpos' : (posKernelIndices n).Nonempty := by
      rcases posKernelIndices_union_negKernelIndices_nonempty_iff.mpr hn with ⟨m, hm⟩
      exact ⟨m, (Finset.mem_union.mp hm).resolve_right (fun h ↦ hneg ⟨m, h⟩)⟩
    obtain ⟨m, hm, hm_eq⟩ := exists_mem_posKernelIndices_eq_cspStepPos w n hpos'
    refine ⟨m, Finset.mem_union_left _ hm, hm_eq, fun k hk ↦ ?_⟩
    have hkp := (Finset.mem_union.mp hk).resolve_right (fun h ↦ hneg ⟨k, h⟩)
    rw [hpos_r hm, hpos_r hkp, ← hm_eq]
    exact cspStepPos_le w n hpos' hkp

/-- Unique-minimizer formula for `selectPruneStep minNormSigSelect` (`\eqref{eq:sigselect-example}`,
`appendix.tex:16-17`): if $m_0 \in S_+ \cup S_-$ strictly minimizes $w_k / \lvert n_k \rvert$ over
all $k \in (S_+ \cup S_-) \setminus \{m_0\}$, then the selected step constant is $w_{m_0} / n_{m_0}$
and $m_0$ is the unique index zeroed out whenever $w_k > 0$ for all $k \neq m_0$. -/
theorem selectPruneStep_minNormSigSelect_eq_of_lt {K N : ℕ} (V : Matrix (Fin K) (Fin N) ℝ)
    {w n : Fin K → ℝ} (hw : ∀ m, 0 ≤ w m) (hn : n ≠ 0) {m₀ : Fin K}
    (hm₀ : m₀ ∈ posKernelIndices n ∪ negKernelIndices n)
    (hlt : ∀ k ∈ posKernelIndices n ∪ negKernelIndices n, k ≠ m₀ →
      w m₀ / |n m₀| < w k / |n k|) :
    selectPruneStep minNormSigSelect V w n hn = w m₀ / n m₀ ∧
      (w - selectPruneStep minNormSigSelect V w n hn • n) m₀ = 0 ∧
      ∀ k : Fin K, k ≠ m₀ → 0 < w k →
        0 < (w - selectPruneStep minNormSigSelect V w n hn • n) k := by
  obtain ⟨m, hm, hc_eq, hmin⟩ := selectPruneStep_minNormSigSelect_spec V hw hn
  obtain rfl : m = m₀ := by by_contra hne; exact (hlt m hm hne).not_ge (hmin m₀ hm₀)
  refine ⟨hc_eq, by simp [hc_eq, div_mul_cancel₀ _
    (mem_posKernelIndices_union_negKernelIndices.mp hm)], fun k hk hwk ↦ ?_⟩
  simp only [hc_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_pos]
  by_cases hnk : n k = 0
  · simpa [hnk] using hwk
  · have hstrict := (lt_div_iff₀ (abs_pos.mpr hnk)).mp
      (hlt k (mem_posKernelIndices_union_negKernelIndices.mpr hnk) hk)
    calc (w m / n m) * n k ≤ |(w m / n m) * n k| := le_abs_self _
      _ = (w m / |n m|) * |n k| := by rw [abs_mul, abs_div, abs_of_nonneg (hw m)]
      _ < w k := hstrict

end SingleStepPruning

section ConstructiveCSP

/-- Any matrix $\mathbf{V} \in \mathbb{R}^{K \times N}$ with $K > N$ admits a nonzero cokernel
vector $\mathbf{n} \in \ker(\mathbf{V}^T)$ (`contents.tex:98`). -/
theorem exists_ker_transpose_ne_zero {K N : ℕ} (V : Matrix (Fin K) (Fin N) ℝ) (hNK : N < K) :
    ∃ n : Fin K → ℝ, n ≠ 0 ∧ Vᵀ *ᵥ n = 0 := by
  have hdim : Module.finrank ℝ (Fin N → ℝ) < Module.finrank ℝ (Fin K → ℝ) := by
    simpa [Module.finrank_fin_fun] using hNK
  obtain ⟨n, hn_mem, hn_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Vᵀ.mulVecLin) hdim)
  refine ⟨n, hn_ne, ?_⟩
  exact (Matrix.mulVecLin_apply Vᵀ n).symm.trans (LinearMap.mem_ker.mp hn_mem)

private noncomputable def embedFinsetVec {M : ℕ} (S : Finset (Fin M))
    (u : Fin S.card → ℝ) : Fin M → ℝ :=
  fun m ↦ ∑ i : Fin S.card, if S.orderEmbOfFin rfl i = m then u i else 0

private lemma embedFinsetVec_orderEmbOfFin {M : ℕ} (S : Finset (Fin M))
    (u : Fin S.card → ℝ) (j : Fin S.card) :
    embedFinsetVec S u (S.orderEmbOfFin rfl j) = u j := by
  simp [embedFinsetVec, (S.orderEmbOfFin rfl).injective.eq_iff]

private lemma embedFinsetVec_of_notMem {M : ℕ} (S : Finset (Fin M))
    (u : Fin S.card → ℝ) {m : Fin M} (hm : m ∉ S) :
    embedFinsetVec S u m = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [ite_eq_right_iff]
  intro h
  exact False.elim (hm (by rw [← h]; exact S.orderEmbOfFin_mem rfl i))

private lemma transpose_mulVec_embedFinsetVec {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (S : Finset (Fin M)) (u : Fin S.card → ℝ) :
    Vᵀ *ᵥ embedFinsetVec S u = (V.submatrix (S.orderEmbOfFin rfl) id)ᵀ *ᵥ u := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    embedFinsetVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private noncomputable def cspSingleStep {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (S : Finset (Fin M)) (w : Fin M → ℝ)
    (hex : ∃ n : Fin S.card → ℝ,
      n ≠ 0 ∧ (V.submatrix (S.orderEmbOfFin rfl) id)ᵀ *ᵥ n = 0) :
    Finset (Fin M) × (Fin M → ℝ) := by
  classical
  let c := selectPruneStep sigSelect (V.submatrix (S.orderEmbOfFin rfl) id)
    (fun i ↦ w (S.orderEmbOfFin rfl i)) hex.choose hex.choose_spec.1
  let w' : Fin M → ℝ := w - c • embedFinsetVec S hex.choose
  exact (S.filter (fun s ↦ w' s ≠ 0), w')

private lemma cspSingleStep_card_lt {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (S : Finset (Fin M)) (w : Fin M → ℝ)
    (hex : ∃ n : Fin S.card → ℝ,
      n ≠ 0 ∧ (V.submatrix (S.orderEmbOfFin rfl) id)ᵀ *ᵥ n = 0) :
    (cspSingleStep V sigSelect S w hex).1.card < S.card := by
  classical
  dsimp only [cspSingleStep]
  have hzero : ∃ i : Fin S.card,
      w (S.orderEmbOfFin rfl i) -
        selectPruneStep sigSelect (V.submatrix (S.orderEmbOfFin rfl) id)
          (fun j ↦ w (S.orderEmbOfFin rfl j)) hex.choose hex.choose_spec.1 * hex.choose i = 0 := by
    rcases selectPruneStep_eq_pos_or_neg sigSelect (V.submatrix (S.orderEmbOfFin rfl) id)
        (fun j ↦ w (S.orderEmbOfFin rfl j)) hex.choose hex.choose_spec.1 with
        ⟨hpos, hc⟩ | ⟨hneg, hc⟩
    · obtain ⟨i, hi, hi_eq⟩ := exists_mem_posKernelIndices_eq_cspStepPos
        (fun j ↦ w (S.orderEmbOfFin rfl j)) hex.choose hpos
      exact ⟨i, by rw [hc, hi_eq, div_mul_cancel₀ _ (mem_posKernelIndices.mp hi).ne', sub_self]⟩
    · obtain ⟨i, hi, hi_eq⟩ := exists_mem_negKernelIndices_eq_cspStepNeg
        (fun j ↦ w (S.orderEmbOfFin rfl j)) hex.choose hneg
      exact ⟨i, by rw [hc, hi_eq, div_mul_cancel₀ _ (mem_negKernelIndices.mp hi).ne, sub_self]⟩
  obtain ⟨i, hi0⟩ := hzero
  refine Finset.card_lt_card ⟨Finset.filter_subset _ S, fun hsub ↦ ?_⟩
  have hmem := (Finset.mem_filter.mp (hsub (S.orderEmbOfFin_mem rfl i))).2
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, embedFinsetVec_orderEmbOfFin] at hmem
  exact hmem hi0

private lemma cspSingleStep_spec {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {S : Finset (Fin M)} {w : Fin M → ℝ}
    (hw_pos : ∀ s ∈ S, 0 < w s) (hw_zero : ∀ s ∉ S, w s = 0)
    (hex : ∃ n : Fin S.card → ℝ,
      n ≠ 0 ∧ (V.submatrix (S.orderEmbOfFin rfl) id)ᵀ *ᵥ n = 0) :
    let res := cspSingleStep V sigSelect S w hex
    res.1 ⊆ S ∧ (∀ s ∈ res.1, 0 < res.2 s) ∧ (∀ s ∉ res.1, res.2 s = 0) ∧
      Vᵀ *ᵥ res.2 = Vᵀ *ᵥ w := by
  classical
  dsimp only [cspSingleStep]
  have hw_S : ∀ i : Fin S.card, 0 ≤ w (S.orderEmbOfFin rfl i) :=
    fun i ↦ (hw_pos _ (S.orderEmbOfFin_mem rfl i)).le
  obtain ⟨_, hnn_S, _⟩ := selectPruneStep_spec sigSelect (V.submatrix (S.orderEmbOfFin rfl) id)
    hw_S hex.choose_spec.2 hex.choose_spec.1
  refine ⟨Finset.filter_subset _ S, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨hsS, hne⟩ := Finset.mem_filter.mp hs
    have hr : s ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hsS
    rcases hr with ⟨i, rfl⟩
    have hnn_i := hnn_S i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      embedFinsetVec_orderEmbOfFin] at hne hnn_i ⊢
    exact lt_of_le_of_ne hnn_i (Ne.symm hne)
  · intro s hs
    by_cases hsS : s ∈ S
    · exact not_not.mp fun hne ↦ hs (Finset.mem_filter.mpr ⟨hsS, hne⟩)
    · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw_zero s hsS,
        embedFinsetVec_of_notMem S hex.choose hsS, mul_zero, sub_zero]
  · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, transpose_mulVec_embedFinsetVec,
      hex.choose_spec.2, smul_zero, sub_zero]

private noncomputable def cspLoop {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (S : Finset (Fin M)) (w : Fin M → ℝ) : (Finset (Fin M) × (Fin M → ℝ)) × ℕ :=
  if h : N < S.card then
    let hex := exists_ker_transpose_ne_zero (V.submatrix (S.orderEmbOfFin rfl) id) h
    let next := cspSingleStep V sigSelect S w hex
    have hcard_lt : next.1.card < S.card := cspSingleStep_card_lt V sigSelect S w hex
    let recRes := cspLoop V sigSelect next.1 next.2
    (recRes.1, recRes.2 + 1)
  else ((S, w), 0)
termination_by S.card

/-- Constructive Carathéodory-Steinitz pruning algorithm (`\label{alg:csp}`,
`contents.tex:134-149`), iteratively removing zeroed support indices while $\lvert S \rvert > N$. -/
noncomputable def cspAlgorithm {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (w : Fin M → ℝ) : Finset (Fin M) × (Fin M → ℝ) :=
  (cspLoop V sigSelect Finset.univ w).1

/-- Number of while-loop iterations executed by `cspAlgorithm` (`contents.tex:141, 156`). -/
noncomputable def cspAlgorithmSteps {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (w : Fin M → ℝ) : ℕ :=
  (cspLoop V sigSelect Finset.univ w).2

private lemma cspLoop_spec {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign) :
    ∀ (S : Finset (Fin M)) (w : Fin M → ℝ),
      (∀ s ∈ S, 0 < w s) → (∀ s ∉ S, w s = 0) →
      let out := cspLoop V sigSelect S w
      out.1.1 ⊆ S ∧ out.1.1.card ≤ N ∧ (∀ s ∈ out.1.1, 0 < out.1.2 s) ∧
        (∀ s ∉ out.1.1, out.1.2 s = 0) ∧ Vᵀ *ᵥ out.1.2 = Vᵀ *ᵥ w ∧ out.2 ≤ S.card - N := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    intro w hw_pos hw_zero
    rw [cspLoop.eq_def]
    split_ifs with hN
    · set hex := exists_ker_transpose_ne_zero (V.submatrix (S.orderEmbOfFin rfl) id) hN
      set next := cspSingleStep V sigSelect S w hex
      have hcard_lt : next.1.card < S.card := cspSingleStep_card_lt V sigSelect S w hex
      have hlt : next.1.card < k := hcard ▸ hcard_lt
      obtain ⟨hsub1, hpos1, hzero1, hmom1⟩ := cspSingleStep_spec V sigSelect hw_pos hw_zero hex
      obtain ⟨hsub2, hcard2, hpos2, hzero2, hmom2, hsteps2⟩ :=
        ih next.1.card hlt next.1 rfl next.2 hpos1 hzero1
      have hle_step : (cspLoop V sigSelect next.1 next.2).2 + 1 ≤ k - N := by omega
      exact ⟨hsub2.trans hsub1, hcard2, hpos2, hzero2, hmom2.trans hmom1, hle_step⟩
    · exact ⟨Finset.Subset.rfl, not_lt.mp hN, hw_pos, hw_zero, rfl, Nat.zero_le _⟩

/-- Correctness and $M - N$ iteration bound of `cspAlgorithm` (`\label{alg:csp}`,
`contents.tex:137-156`): for $\mathbf{w} > \mathbf{0}$, `cspAlgorithm` terminates in at most
$M - N$ iterations and outputs $(S, \mathbf{w}_{\mathrm{out}})$ with $\lvert S \rvert \leq N$,
strict positivity on $S$, zeros off $S$, and $\mathbf{V}^T \mathbf{w}_{\mathrm{out}} =
\mathbf{V}^T \mathbf{w}$. -/
theorem cspAlgorithm_spec {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    let res := cspAlgorithm V sigSelect w
    res.1.card ≤ N ∧ (∀ s ∈ res.1, 0 < res.2 s) ∧ (∀ s ∉ res.1, res.2 s = 0) ∧
      Vᵀ *ᵥ res.2 = Vᵀ *ᵥ w ∧ cspAlgorithmSteps V sigSelect w ≤ M - N := by
  have h := cspLoop_spec V sigSelect Finset.univ w (fun s _ ↦ hw s)
    (fun s hs ↦ False.elim (hs (Finset.mem_univ s)))
  have hle : (cspLoop V sigSelect Finset.univ w).2 ≤ M - N := by
    simpa [Finset.card_fin] using h.2.2.2.2.2
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hle⟩

private noncomputable def cspFullRankLoop {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (S : Finset (Fin M)) (w : Fin M → ℝ) : Finset (Fin M) × (Fin M → ℝ) := by
  classical
  exact if hex : ∃ n : Fin S.card → ℝ,
      n ≠ 0 ∧ (V.submatrix (S.orderEmbOfFin rfl) id)ᵀ *ᵥ n = 0 then
    let next := cspSingleStep V sigSelect S w hex
    have hcard_lt : next.1.card < S.card := cspSingleStep_card_lt V sigSelect S w hex
    cspFullRankLoop V sigSelect next.1 next.2
  else (S, w)
termination_by S.card

/-- Full-rank continuation of CSP (`contents.tex:152-153`), continuing the pruning loop so long as
$\mathbf{V}_{S\ast}^T$ has a nontrivial kernel even when $\lvert S \rvert \leq N$. -/
noncomputable def cspFullRankAlgorithm {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (w : Fin M → ℝ) : Finset (Fin M) × (Fin M → ℝ) :=
  cspFullRankLoop V sigSelect Finset.univ w

private lemma cspFullRankLoop_spec {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign) :
    ∀ (S : Finset (Fin M)) (w : Fin M → ℝ),
      (∀ s ∈ S, 0 < w s) → (∀ s ∉ S, w s = 0) →
      let res := cspFullRankLoop V sigSelect S w
      LinearIndependent ℝ (V.submatrix (res.1.orderEmbOfFin rfl) id).row ∧
        res.1.card ≤ V.rank ∧ V.rank ≤ N ∧
        (∀ s ∈ res.1, 0 < res.2 s) ∧ (∀ s ∉ res.1, res.2 s = 0) ∧
        Vᵀ *ᵥ res.2 = Vᵀ *ᵥ w := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    intro w hw_pos hw_zero
    classical
    rw [cspFullRankLoop.eq_def]
    split_ifs with hex
    · set next := cspSingleStep V sigSelect S w hex
      have hlt : next.1.card < k := hcard ▸ cspSingleStep_card_lt V sigSelect S w hex
      obtain ⟨_, hpos1, hzero1, hmom1⟩ := cspSingleStep_spec V sigSelect hw_pos hw_zero hex
      obtain ⟨hli, hrk, hVN, hpos2, hzero2, hmom2⟩ :=
        ih next.1.card hlt next.1 rfl next.2 hpos1 hzero1
      have hcard_lt : next.1.card < S.card := hcard ▸ hlt
      exact ⟨hli, hrk, hVN, hpos2, hzero2, hmom2.trans hmom1⟩
    · have hinj : Function.Injective (V.submatrix (S.orderEmbOfFin rfl) id).vecMul := by
        intro u₁ u₂ hu
        by_contra hne
        have hu' : u₁ ᵥ* V.submatrix (S.orderEmbOfFin rfl) id =
            u₂ ᵥ* V.submatrix (S.orderEmbOfFin rfl) id := hu
        exact hex ⟨u₁ - u₂, sub_ne_zero.mpr hne, by
          rw [Matrix.mulVec_transpose, Matrix.sub_vecMul, hu', sub_self]⟩
      have hli := Matrix.vecMul_injective_iff.mp hinj
      have hcard_le : S.card ≤ V.rank := by
        have hr_eq : (V.submatrix (S.orderEmbOfFin rfl) id).rank = S.card := by
          simpa using hli.rank_matrix
        exact hr_eq ▸ Matrix.rank_submatrix_le V (S.orderEmbOfFin rfl) id
      exact ⟨hli, hcard_le, V.rank_le_width, hw_pos, hw_zero, rfl⟩

/-- Correctness of `cspFullRankAlgorithm` (`contents.tex:152-153`): continuing CSP while
$\ker(\mathbf{V}_{S\ast}^T) \neq \{0\}$ yields linearly independent rows in $\mathbf{V}$ and
$\lvert S \rvert \leq \mathrm{rank}(\mathbf{V}) \leq N$. -/
theorem cspFullRankAlgorithm_spec {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    let res := cspFullRankAlgorithm V sigSelect w
    LinearIndependent ℝ (V.submatrix (res.1.orderEmbOfFin rfl) id).row ∧
      res.1.card ≤ V.rank ∧ V.rank ≤ N ∧ (∀ s ∈ res.1, 0 < res.2 s) ∧
      (∀ s ∉ res.1, res.2 s = 0) ∧ Vᵀ *ᵥ res.2 = Vᵀ *ᵥ w := by
  exact cspFullRankLoop_spec V sigSelect Finset.univ w (fun s _ ↦ hw s)
    (fun s hs ↦ False.elim (hs (Finset.mem_univ s)))

private lemma sum_fin_eq_three {k : ℕ} (hk : k = 3) (g : Fin k → ℝ) :
    ∑ i : Fin k, g i = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2, by omega⟩ := by
  subst hk; exact Fin.sum_univ_three g

private lemma sum_fin_eq_two {k : ℕ} (hk : k = 2) (g : Fin k → ℝ) :
    ∑ i : Fin k, g i = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ := by
  subst hk; exact Fin.sum_univ_two g

private lemma forall_fin_three {k : ℕ} (hk : k = 3) {P : Fin k → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩) : ∀ i : Fin k, P i := by
  subst hk; intro i; fin_cases i <;> assumption

private lemma forall_fin_two {k : ℕ} (hk : k = 2) {P : Fin k → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) : ∀ i : Fin k, P i := by
  subst hk; intro i; fin_cases i <;> assumption

private lemma fin3_mk0 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := by rfl
private lemma fin3_mk1 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := by rfl
private lemma fin3_mk2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := by rfl

/-- Concrete $N = 2, M = 3$ witness demonstrating non-minimality of CSP (`contents.tex:153-154`):
there exists a 3-point discrete measure on $\mathbb{R}$ and a 2-dimensional function subspace $V$
for which a 1-node positive quadrature rule ($1 < N = 2$) exists on a subset of the nodes, yet both
`cspAlgorithm` and `cspFullRankAlgorithm` (with `minNormSigSelect`) prune the interior node first
and terminate at $\lvert S \rvert = 2 = N$ with trivial cokernel. -/
theorem exists_csp_terminates_gt_minimal_quadrature :
    ∃ (v : Fin 2 → ℝ → ℝ) (x : Fin 3 → ℝ) (w : Fin 3 → ℝ),
      (∀ m : Fin 3, 0 < w m) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = 2 ∧
      (∃ (idx : Fin 1 ↪ Fin 3) (u : Fin 1 → ℝ),
        IsPositiveQuadrature (x ∘ idx) u (discreteMeasure x w)
          (Submodule.span ℝ (Set.range v))) ∧
      (cspAlgorithm (vandermondeMatrix v x) minNormSigSelect w).1.card = 2 ∧
      (cspFullRankAlgorithm (vandermondeMatrix v x) minNormSigSelect w).1.card = 2 ∧
      ∀ n : Fin (cspAlgorithm (vandermondeMatrix v x) minNormSigSelect w).1.card → ℝ,
        ((vandermondeMatrix v x).submatrix
          ((cspAlgorithm (vandermondeMatrix v x) minNormSigSelect w).1.orderEmbOfFin rfl) id)ᵀ *ᵥ
            n = 0 → n = 0 := by
  let v : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun z ↦ z]
  let x : Fin 3 → ℝ := ![-1, 1, 0]
  let w : Fin 3 → ℝ := ![2, 2, 1]
  have hw : ∀ m : Fin 3, 0 < w m := fun m ↦ by fin_cases m <;> norm_num [w]
  have hli_v : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : c 0 = 0 := by simpa [Fin.sum_univ_two, v] using congr_fun hc 0
    have h1 : c 0 + c 1 = 0 := by simpa [Fin.sum_univ_two, v] using congr_fun hc 1
    fin_cases i
    · exact h0
    · change c 1 = 0; linarith
  have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = 2 := by
    rw [finrank_span_eq_card hli_v, Fintype.card_fin]
  have hx0 : x 0 = -1 := rfl
  have hx1 : x 1 = 1 := rfl
  have hx2 : x 2 = 0 := rfl
  have hw0 : w 0 = 2 := rfl
  have hw1 : w 1 = 2 := rfl
  have hw2 : w 2 = 1 := rfl
  have hquad1 : ∃ (idx : Fin 1 ↪ Fin 3) (u : Fin 1 → ℝ),
      IsPositiveQuadrature (x ∘ idx) u (discreteMeasure x w)
        (Submodule.span ℝ (Set.range v)) := by
    refine ⟨⟨fun _ ↦ (2 : Fin 3), fun a b _ ↦ Subsingleton.elim a b⟩, fun _ ↦ 5, ?_⟩
    rw [isPositiveQuadrature_def]
    refine ⟨fun _ ↦ by norm_num, fun f hf ↦ ?_⟩
    rw [integral_discreteMeasure x (fun m ↦ (hw m).le) f]
    rcases Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hf with ⟨c, rfl⟩
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Function.comp_apply, hx0, hx1, hx2, hw0, hw1, hw2, v,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hidx0 : (({ toFun := fun _ ↦ (2 : Fin 3), inj' := fun a b _ ↦ Subsingleton.elim a b } :
        Fin 1 ↪ Fin 3) 0) = 2 := rfl
    rw [hidx0, hx2]
    ring
  set V := vandermondeMatrix v x
  let U : Finset (Fin 3) := Finset.univ
  have hU : U.card = 3 := by decide
  have heU : ∀ i : Fin U.card, U.orderEmbOfFin rfl i = ⟨i.val, i.isLt.trans_eq hU⟩ := by
    have hu := U.orderEmbOfFin_unique rfl
      (f := fun i : Fin U.card ↦ (⟨i.val, i.isLt.trans_eq hU⟩ : Fin 3))
      (fun _ ↦ Finset.mem_univ _) (fun _ _ h ↦ h)
    exact fun i ↦ congr_fun hu.symm i
  have hstep1 : ∀ (hex : ∃ n : Fin U.card → ℝ,
      n ≠ 0 ∧ (V.submatrix (U.orderEmbOfFin rfl) id)ᵀ *ᵥ n = 0),
      (cspSingleStep V minNormSigSelect U w hex).1 = ({0, 1} : Finset (Fin 3)) := by
    intro hex
    dsimp only [cspSingleStep]
    set n := hex.choose
    have hn_ne : n ≠ 0 := hex.choose_spec.1
    let i0 : Fin U.card := ⟨0, by omega⟩
    let i1 : Fin U.card := ⟨1, by omega⟩
    let i2 : Fin U.card := ⟨2, by omega⟩
    have hk0 := congr_fun hex.choose_spec.2 0
    have hk1 := congr_fun hex.choose_spec.2 1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Pi.zero_apply, sum_fin_eq_three hU, heU, fin3_mk0, fin3_mk1, fin3_mk2, V,
      vandermondeMatrix_apply, hx0, hx1, hx2, v, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hk0 hk1
    have hn0_ne : n i0 ≠ 0 := fun h0 ↦
      hn_ne (funext (forall_fin_three hU h0 (by change n i1 = 0; linarith)
        (by change n i2 = 0; linarith)))
    have hi2_mem : i2 ∈ posKernelIndices n ∪ negKernelIndices n :=
      mem_posKernelIndices_union_negKernelIndices.mpr (by intro h2; apply hn0_ne; linarith)
    have hlt2 : ∀ k ∈ posKernelIndices n ∪ negKernelIndices n, k ≠ i2 →
        w (U.orderEmbOfFin rfl i2) / |n i2| < w (U.orderEmbOfFin rfl k) / |n k| := by
      have habs0 : 0 < |n i0| := abs_pos.mpr hn0_ne
      have habs1 : |n i1| = |n i0| := by congr 1; linarith
      have habs2 : |n i2| = 2 * |n i0| := by
        have : n i2 = -(2 * n i0) := by linarith
        rw [this, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine forall_fin_three hU ?_ ?_ (fun _ hne ↦ False.elim (hne rfl))
      · intro _ _
        change w (U.orderEmbOfFin rfl i2) / |n i2| < w (U.orderEmbOfFin rfl i0) / |n i0|
        simp only [heU, i0, i2, fin3_mk0, fin3_mk2, hw0, hw2, habs2]
        rw [div_lt_div_iff₀ (by positivity) habs0]; linarith
      · intro _ _
        change w (U.orderEmbOfFin rfl i2) / |n i2| < w (U.orderEmbOfFin rfl i1) / |n i1|
        simp only [heU, i1, i2, fin3_mk1, fin3_mk2, hw1, hw2, habs1, habs2]
        rw [div_lt_div_iff₀ (by positivity) habs0]; linarith
    obtain ⟨_, hi2_zero, hk_pos⟩ := selectPruneStep_minNormSigSelect_eq_of_lt
      (V.submatrix (U.orderEmbOfFin rfl) id) (fun i ↦ (hw _).le) hn_ne hi2_mem hlt2
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, U]
    have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp
    rcases hs_cases with rfl | rfl | rfl
    · have hs : U.orderEmbOfFin rfl i0 = 0 := heU i0
      have hne0 : i0 ≠ i2 := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [i0, i2] at hv; omega
      have hp := (hk_pos i0 hne0 (by rw [hs]; exact hw 0)).ne'
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
      conv_lhs => rw [← hs, embedFinsetVec_orderEmbOfFin]
      exact iff_of_true hp (Or.inl trivial)
    · have hs : U.orderEmbOfFin rfl i1 = 1 := heU i1
      have hne1 : i1 ≠ i2 := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [i1, i2] at hv; omega
      have hp := (hk_pos i1 hne1 (by rw [hs]; exact hw 1)).ne'
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
      conv_lhs => rw [← hs, embedFinsetVec_orderEmbOfFin]
      exact iff_of_true hp (Or.inr trivial)
    · have hs : U.orderEmbOfFin rfl i2 = 2 := heU i2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi2_zero ⊢
      conv_lhs => rw [← hs, embedFinsetVec_orderEmbOfFin]
      exact iff_of_false (not_not.mpr hi2_zero) (by decide)
  let S01 : Finset (Fin 3) := {0, 1}
  have hS01 : S01.card = 2 := by decide
  have heS01 : ∀ i : Fin S01.card, S01.orderEmbOfFin rfl i = ⟨i.val, by omega⟩ := by
    have hu := S01.orderEmbOfFin_unique rfl
      (f := fun i : Fin S01.card ↦ (⟨i.val, by omega⟩ : Fin 3))
      (forall_fin_two hS01 (by rw [fin3_mk0]; simp [S01]) (by rw [fin3_mk1]; simp [S01]))
      (fun _ _ h ↦ h)
    exact fun i ↦ congr_fun hu.symm i
  have hker_01 : ∀ n : Fin S01.card → ℝ,
      (V.submatrix (S01.orderEmbOfFin rfl) id)ᵀ *ᵥ n = 0 → n = 0 := by
    intro n hn
    have h0 := congr_fun hn 0
    have h1 := congr_fun hn 1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Pi.zero_apply, sum_fin_eq_two hS01, heS01, fin3_mk0, fin3_mk1, V, vandermondeMatrix_apply,
      v, hx0, hx1, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact funext (forall_fin_two hS01 (by change n ⟨0, _⟩ = 0; linarith)
      (by change n ⟨1, _⟩ = 0; linarith))
  have hgt : 2 < U.card := by decide
  have hcsp_eq : (cspAlgorithm V minNormSigSelect w).1 = S01 := by
    change (cspLoop V minNormSigSelect U w).1.1 = S01
    rw [cspLoop.eq_def]
    simp only [hgt, ↓reduceDIte]
    set hex := exists_ker_transpose_ne_zero (V.submatrix (U.orderEmbOfFin rfl) id) hgt
    have hs1 := hstep1 hex
    change (cspLoop V minNormSigSelect (cspSingleStep V minNormSigSelect U w hex).1
      (cspSingleStep V minNormSigSelect U w hex).2).1.1 = S01
    rw [cspLoop.eq_def]
    split_ifs with h2
    · exfalso; rw [hs1] at h2; revert h2; decide
    · exact hs1
  have hfull_eq : (cspFullRankAlgorithm V minNormSigSelect w).1 = S01 := by
    classical
    change (cspFullRankLoop V minNormSigSelect U w).1 = S01
    rw [cspFullRankLoop.eq_def]
    split_ifs with hex0
    · set next := cspSingleStep V minNormSigSelect U w hex0
      have hs1 : next.1 = S01 := hstep1 hex0
      rw [cspFullRankLoop.eq_def]
      split_ifs with hex1
      · exfalso
        rcases hex1 with ⟨n, hn_ne, hn_ker⟩
        revert n
        rw [hs1]
        exact fun n hn_ne hn_ker ↦ hn_ne (hker_01 n hn_ker)
      · exact hs1
    · exact absurd (exists_ker_transpose_ne_zero (V.submatrix (U.orderEmbOfFin rfl) id) hgt) hex0
  refine ⟨v, x, w, hw, hdim, hquad1, by rw [hcsp_eq]; exact hS01,
    by rw [hfull_eq]; exact hS01, ?_⟩
  rw [hcsp_eq]
  exact hker_01

end ConstructiveCSP

section CaratheodoryAndTchakaloff

/-- Constructive conic Carathéodory theorem (`\label{thm:cara-conic}`, `contents.tex:70-72`):
for any finite set $P \subset \mathbb{R}^N$ and $\mathbf{p} \in \mathrm{cone}(P)$, there exists a
subset $S \subseteq P$ with $\lvert S \rvert \leq N$ and $\mathbf{p} \in \mathrm{cone}(S)$,
obtained via `cspAlgorithm`. -/
theorem caratheodory_conic {N : ℕ} (P : Finset (EuclideanSpace ℝ (Fin N)))
    {p : EuclideanSpace ℝ (Fin N)}
    (hp : p ∈ PointedCone.hull ℝ (P : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ S ⊆ P, S.card ≤ N ∧ p ∈ PointedCone.hull ℝ (S : Set (EuclideanSpace ℝ (Fin N))) := by
  classical
  obtain ⟨c, hc_sub, hc_nonneg, hc_sum⟩ := PointedCone.mem_hull_set.mp hp
  let P₀ : Finset (EuclideanSpace ℝ (Fin N)) := c.support
  have hP₀_sub : P₀ ⊆ P := fun y hy ↦ Finset.mem_coe.mp (hc_sub (Finset.mem_coe.mpr hy))
  let M := Fintype.card P₀
  let e : Fin M ≃ P₀ := (Fintype.equivFin P₀).symm
  let V : Matrix (Fin M) (Fin N) ℝ := Matrix.of fun m n ↦ (e m).1.ofLp n
  let w : Fin M → ℝ := fun m ↦ c (e m).1
  have hw_pos : ∀ m : Fin M, 0 < w m := fun m ↦
    lt_of_le_of_ne (hc_nonneg (e m).1) (Finsupp.mem_support_iff.mp (e m).2).symm
  obtain ⟨hcard, hpos_out, hzero_out, hmom_out, _⟩ := cspAlgorithm_spec V minNormSigSelect hw_pos
  set res := cspAlgorithm V minNormSigSelect w
  let S : Finset (EuclideanSpace ℝ (Fin N)) := res.1.image (fun m ↦ (e m).1)
  have hinj : Function.Injective (fun m : Fin M ↦ (e m).1) := Subtype.val_injective.comp e.injective
  refine ⟨S, fun y hy ↦ by rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩; exact hP₀_sub (e m).2,
    (Finset.card_image_of_injective res.1 hinj).trans_le hcard, ?_⟩
  have hp_eq : ∑ m ∈ res.1, res.2 m • (e m).1 = p := by
    apply WithLp.ofLp_injective
    ext n
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hfull : ∑ m ∈ res.1, res.2 m * (e m).1.ofLp n = ∑ m : Fin M, res.2 m * (e m).1.ofLp n :=
      Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ by rw [hzero_out m hm, zero_mul]
    have hvt : ∑ m : Fin M, res.2 m * (e m).1.ofLp n = ∑ m : Fin M, w m * (e m).1.ofLp n := by
      simpa [Matrix.mulVec, dotProduct, V, mul_comm] using congr_fun hmom_out n
    have hsupp_sum : ∑ m : Fin M, w m * (e m).1.ofLp n = p.ofLp n := by
      rw [← hc_sum]
      simp only [Finsupp.sum, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_coe_sort P₀ (fun y ↦ c y * y.ofLp n)]
      exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    exact hfull.trans (hvt.trans hsupp_sum)
  rw [← hp_eq]
  exact Submodule.sum_mem _ fun m hm ↦ PointedCone.smul_mem _ (hpos_out m hm).le
    (PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hm)))

/-- Conic Carathéodory theorem under the explicit hypothesis $\lvert P \rvert > N$
(`\label{thm:cara-conic}`, `contents.tex:70-72`). -/
theorem caratheodory_conic_of_card_gt {N : ℕ} (P : Finset (EuclideanSpace ℝ (Fin N)))
    (hP : N < P.card) {p : EuclideanSpace ℝ (Fin N)}
    (hp : p ∈ PointedCone.hull ℝ (P : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ S ⊆ P, S.card ≤ N ∧ S.card < P.card ∧
      p ∈ PointedCone.hull ℝ (S : Set (EuclideanSpace ℝ (Fin N))) := by
  obtain ⟨S, hSP, hSN, hpS⟩ := caratheodory_conic P hp
  exact ⟨S, hSP, hSN, hSN.trans_lt hP, hpS⟩

/-- Convex Carathéodory theorem (`contents.tex:73-75`): for any finite set $P \subset \mathbb{R}^N$
and $\mathbf{p} \in \mathrm{conv}(P)$, there exists a subset $S \subseteq P$ with
$\lvert S \rvert \leq N + 1$ and $\mathbf{p} \in \mathrm{conv}(S)$, deduced by homogenizing to
$\mathbb{R}^{N+1}$ and applying `caratheodory_conic`. -/
theorem caratheodory_convex {N : ℕ} (P : Finset (EuclideanSpace ℝ (Fin N)))
    {p : EuclideanSpace ℝ (Fin N)}
    (hp : p ∈ convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ S ⊆ P, S.card ≤ N + 1 ∧ p ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin N))) := by
  classical
  obtain ⟨w, hw_nonneg, hw_sum, hw_comb⟩ := Finset.mem_convexHull'.mp hp
  let liftPt : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (N + 1)) :=
    fun y ↦ WithLp.toLp 2 (Fin.snoc y.ofLp 1)
  have hlift_inj : Function.Injective liftPt := by
    intro a b hab
    apply WithLp.ofLp_injective
    ext i
    simpa [liftPt, Fin.snoc_castSucc] using congr_fun (congr_arg WithLp.ofLp hab) i.castSucc
  let P_lift := P.image liftPt
  have hp_lift_eq : ∑ y ∈ P, w y • liftPt y = liftPt p := by
    apply WithLp.ofLp_injective
    ext j
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      liftPt]
    refine Fin.lastCases (by simp [Fin.snoc_last, hw_sum]) (fun i ↦ ?_) j
    simpa [Fin.snoc_castSucc, WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul] using
      congr_fun (congr_arg WithLp.ofLp hw_comb) i
  have hp_cone : liftPt p ∈
      PointedCone.hull ℝ (P_lift : Set (EuclideanSpace ℝ (Fin (N + 1)))) := by
    rw [← hp_lift_eq]
    exact Submodule.sum_mem _ fun y hy ↦ PointedCone.smul_mem _ (hw_nonneg y hy)
      (PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_image_of_mem liftPt hy)))
  obtain ⟨S_lift, hS_lift_sub, hS_lift_card, hp_S_cone⟩ := caratheodory_conic P_lift hp_cone
  let S := P.filter (fun y ↦ liftPt y ∈ S_lift)
  have hS_image : S.image liftPt = S_lift := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, S]
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨y, ⟨_, hyS⟩, rfl⟩; exact hyS
    · rcases Finset.mem_image.mp (hS_lift_sub hz) with ⟨y, hyP, rfl⟩
      exact ⟨y, ⟨hyP, hz⟩, rfl⟩
  have hS_card : S.card ≤ N + 1 := by
    rw [← Finset.card_image_of_injective S hlift_inj, hS_image]; exact hS_lift_card
  obtain ⟨u, hu_sub, hu_nonneg, hu_sum⟩ := PointedCone.mem_hull_set.mp hp_S_cone
  have hsupp_sub : u.support ⊆ S_lift := fun z hz ↦ Finset.mem_coe.mp (hu_sub hz)
  refine ⟨S, Finset.filter_subset _ P, hS_card, Finset.mem_convexHull'.mpr
    ⟨fun y ↦ u (liftPt y), fun y _ ↦ hu_nonneg (liftPt y), ?_, ?_⟩⟩
  · have hlast := congr_fun (congr_arg WithLp.ofLp hu_sum) (Fin.last N)
    simp only [Finsupp.sum, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, liftPt, Fin.snoc_last] at hlast
    have h1 : ∑ y ∈ S, u (liftPt y) = ∑ y ∈ S, u (liftPt y) * (liftPt y).ofLp (Fin.last N) :=
      Finset.sum_congr rfl fun y _ ↦ by simp [liftPt, Fin.snoc_last]
    rw [h1, ← Finset.sum_image (f := fun z ↦ u z * z.ofLp (Fin.last N))
      (fun a _ b _ hab ↦ hlift_inj hab), hS_image, ← hlast]
    symm
    refine (Finset.sum_subset hsupp_sub fun z _ hz ↦ by
      rw [Finsupp.notMem_support_iff.mp hz, zero_mul]).trans (Finset.sum_congr rfl fun z hz ↦ ?_)
    rcases Finset.mem_image.mp (hS_lift_sub hz) with ⟨y, _, rfl⟩
    simp [liftPt, Fin.snoc_last]
  · apply WithLp.ofLp_injective
    ext i
    have hi := congr_fun (congr_arg WithLp.ofLp hu_sum) i.castSucc
    simp only [Finsupp.sum, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, liftPt, Fin.snoc_castSucc] at hi ⊢
    rw [← hi, Finset.sum_subset hsupp_sub fun z _ hz ↦ by
      rw [Finsupp.notMem_support_iff.mp hz, zero_mul], ← hS_image,
      Finset.sum_image (fun a _ b _ hab ↦ hlift_inj hab)]
    exact Finset.sum_congr rfl fun y _ ↦ by simp [liftPt, Fin.snoc_castSucc]

private lemma algebraic_finite_tchakaloff {X : Type*} {M : ℕ} (x : Fin M → X)
    {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) (V : Submodule ℝ (X → ℝ)) [Module.Finite ℝ V] :
    ∃ (Q : ℕ) (idx : Fin Q ↪ Fin M) (u : Fin Q → ℝ),
      Q ≤ Module.finrank ℝ V ∧ (∀ q : Fin Q, 0 < u q) ∧
      ∀ f ∈ V, ∑ m : Fin M, w m * f (x m) = ∑ q : Fin Q, u q * f (x (idx q)) := by
  let b := Module.finBasis ℝ V
  let v : Fin (Module.finrank ℝ V) → X → ℝ := fun n ↦ (b n).1
  let Vmat := vandermondeMatrix v x
  obtain ⟨hcard, hpos_out, hzero_out, hmom_out, _⟩ := cspAlgorithm_spec Vmat minNormSigSelect hw
  set res := cspAlgorithm Vmat minNormSigSelect w
  let idx : Fin res.1.card ↪ Fin M := (res.1.orderEmbOfFin rfl).toEmbedding
  let u : Fin res.1.card → ℝ := fun q ↦ res.2 (idx q)
  refine ⟨res.1.card, idx, u, hcard, fun q ↦ hpos_out (idx q) (res.1.orderEmbOfFin_mem rfl q), ?_⟩
  have hbasis : ∀ n : Fin (Module.finrank ℝ V),
      ∑ m : Fin M, w m * v n (x m) = ∑ q : Fin res.1.card, u q * v n (x (idx q)) := by
    intro n
    have h_eq := congr_fun hmom_out n
    simp only [Vmat, vandermondeMatrix_transpose_mulVec_eq_momentVec, momentVec_apply] at h_eq
    have hsub : ∑ m ∈ res.1, res.2 m * v n (x m) = ∑ m : Fin M, res.2 m * v n (x m) :=
      Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ by rw [hzero_out m hm, zero_mul]
    rw [← h_eq, ← hsub]
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ res.1 rfl]
    rw [Finset.sum_map]
  intro f hf
  have hf_repr : (⟨f, hf⟩ : V) = ∑ n, b.repr ⟨f, hf⟩ n • b n := (b.sum_repr ⟨f, hf⟩).symm
  have hf_val : ∀ z : X, f z = ∑ n, b.repr ⟨f, hf⟩ n * v n z := fun z ↦ by
    change ((⟨f, hf⟩ : V) : X → ℝ) z = _
    rw [hf_repr, Submodule.coe_sum, Finset.sum_apply]
    simp [v]
  simp_rw [hf_val, Finset.mul_sum]
  rw [Finset.sum_comm]
  symm; rw [Finset.sum_comm]; symm
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp_rw [mul_left_comm _ (b.repr ⟨f, hf⟩ n)]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hbasis n]

/-- Tchakaloff's measure compression theorem for finitely supported discrete measures
(`\label{thm:finite-tchakaloff}`, `contents.tex:64-66`): given nodes $x_1, \dots, x_M \in X$,
positive weights $w_1, \dots, w_M > 0$, and a finite-dimensional subspace $V \subset \mathbb{R}^X$,
there exists a positive quadrature rule with $Q \leq \dim(V)$ nodes drawn from
$\mathrm{supp}(\mu_M) = \{x_m\}_{m \in [M]}$ that integrates every $f \in V$ exactly against
$\mu_M = \sum_{m=1}^M w_m \delta_{x_m}$. -/
theorem finite_tchakaloff {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {M : ℕ} (x : Fin M → X) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    (V : Submodule ℝ (X → ℝ)) [Module.Finite ℝ V] :
    ∃ (Q : ℕ) (idx : Fin Q ↪ Fin M) (u : Fin Q → ℝ),
      Q ≤ Module.finrank ℝ V ∧
      IsPositiveQuadrature (x ∘ idx) u (discreteMeasure x w) V ∧
      Set.range (x ∘ idx) ⊆ (discreteSupport (discreteMeasure x w) : Set X) := by
  obtain ⟨Q, idx, u, hQ, hu_pos, hsum⟩ := algebraic_finite_tchakaloff x hw V
  refine ⟨Q, idx, u, hQ, (isPositiveQuadrature_def _ _ _ _).mpr ⟨hu_pos, fun f hf ↦ ?_⟩, ?_⟩
  · rw [integral_discreteMeasure x (fun m ↦ (hw m).le) f]
    exact hsum f hf
  · rintro z ⟨q, rfl⟩
    exact Finset.mem_coe.mpr ((mem_discreteSupport_discreteMeasure_iff x hw _).mpr ⟨idx q, rfl⟩)

/-- Variant of `finite_tchakaloff` over an arbitrary measurable space (without requiring
`MeasurableSingletonClass X`) for finite-dimensional subspaces of measurable functions. -/
theorem finite_tchakaloff_of_measurable {X : Type*} [MeasurableSpace X]
    {M : ℕ} (x : Fin M → X) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    (V : Submodule ℝ (X → ℝ)) [Module.Finite ℝ V] (hV : ∀ f ∈ V, Measurable f) :
    ∃ (Q : ℕ) (idx : Fin Q ↪ Fin M) (u : Fin Q → ℝ),
      Q ≤ Module.finrank ℝ V ∧
      IsPositiveQuadrature (x ∘ idx) u (discreteMeasure x w) V := by
  obtain ⟨Q, idx, u, hQ, hu_pos, hsum⟩ := algebraic_finite_tchakaloff x hw V
  refine ⟨Q, idx, u, hQ, (isPositiveQuadrature_def _ _ _ _).mpr ⟨hu_pos, fun f hf ↦ ?_⟩⟩
  have hsm : StronglyMeasurable f := (hV f hf).stronglyMeasurable
  rw [discreteMeasure_def, integral_finsetSum_measure]
  · refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans (hsum f hf)
    rw [integral_smul_measure, integral_dirac' f (x m) hsm, smul_eq_mul,
      ENNReal.toReal_ofReal (hw m).le]
  · intro m _
    exact (integrable_dirac' hsm (by simp)).smul_measure ENNReal.ofReal_lt_top.ne

end CaratheodoryAndTchakaloff

section MomentWeightPolyhedron

/-- Finite index support $\{m \mid v_m \neq 0\}$ of a weight vector $\mathbf{v}$. -/
noncomputable def weightSupport {M : ℕ} (v : Fin M → ℝ) : Finset (Fin M) := by
  classical exact Finset.univ.filter (fun m ↦ v m ≠ 0)

@[simp, grind =]
theorem mem_weightSupport {M : ℕ} {v : Fin M → ℝ} {m : Fin M} :
    m ∈ weightSupport v ↔ v m ≠ 0 := by classical simp [weightSupport]

/-- Polyhedron of nonnegative moment-matching weight vectors (`\eqref{eq:W1}`):
$W = \{\mathbf{v} \in \mathbb{R}^M_+ \mid \mathbf{V}^T \mathbf{v} = \boldsymbol{\eta}\}$. -/
def momentWeightPolyhedron {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (η : Fin N → ℝ) :
    Set (Fin M → ℝ) :=
  {v : Fin M → ℝ | (∀ m : Fin M, 0 ≤ v m) ∧ Vᵀ *ᵥ v = η}

/-- Definitional unfolding of `momentWeightPolyhedron`. -/
theorem momentWeightPolyhedron_def {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (η : Fin N → ℝ) :
    momentWeightPolyhedron V η = {v : Fin M → ℝ | (∀ m : Fin M, 0 ≤ v m) ∧ Vᵀ *ᵥ v = η} := by rfl

@[simp, grind =]
theorem mem_momentWeightPolyhedron {M N : ℕ} {V : Matrix (Fin M) (Fin N) ℝ} {η : Fin N → ℝ}
    {v : Fin M → ℝ} :
    v ∈ momentWeightPolyhedron V η ↔ (∀ m : Fin M, 0 ≤ v m) ∧ Vᵀ *ᵥ v = η := by rfl

/-- Convexity of the moment-weight polyhedron $W$. -/
theorem convex_momentWeightPolyhedron {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (η : Fin N → ℝ) :
    Convex ℝ (momentWeightPolyhedron V η) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  refine ⟨fun m ↦ add_nonneg (mul_nonneg ha (hv₁.1 m)) (mul_nonneg hb (hv₂.1 m)), ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv₁.2, hv₂.2, ← add_smul,
    hab, one_smul]

/-- Affine cokernel parameterization of the moment-weight polyhedron (`\eqref{eq:W2}`,
`contents.tex:177-180`): for any weight vector $\mathbf{w}$ matching moments
$\mathbf{V}^T \mathbf{w} = \boldsymbol{\eta}$ and any matrix $\mathbf{K}$ whose column space equals
$\ker(\mathbf{V}^T)$,
$W = \{\mathbf{w} + \mathbf{K}\mathbf{z} \in \mathbb{R}^M_+ \mid \mathbf{z}\}$. -/
theorem momentWeightPolyhedron_eq_affineKernel {M N L : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (η : Fin N → ℝ) {w : Fin M → ℝ} (hw : Vᵀ *ᵥ w = η)
    (K : Matrix (Fin M) (Fin L) ℝ) (hK : LinearMap.range K.mulVecLin = LinearMap.ker Vᵀ.mulVecLin) :
    momentWeightPolyhedron V η =
      {v : Fin M → ℝ | (∀ m : Fin M, 0 ≤ v m) ∧ ∃ z : Fin L → ℝ, v = w + K *ᵥ z} := by
  ext v
  simp only [mem_momentWeightPolyhedron, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ?_
  have hker : Vᵀ *ᵥ v = η ↔ v - w ∈ LinearMap.ker Vᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hw, sub_eq_zero]
  rw [hker, ← hK, LinearMap.mem_range]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨z, ?_⟩⟩
  · have hz' : K *ᵥ z = v - w := by simpa [Matrix.mulVecLin_apply] using hz
    exact eq_add_of_sub_eq' hz'.symm
  · rw [Matrix.mulVecLin_apply, hz, add_sub_cancel_left]

/-- Dimension lower bound $\dim(\ker(\mathbf{V}^T)) \geq M - N$ (`contents.tex:181`). -/
theorem sub_le_finrank_ker_transpose {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) :
    M - N ≤ Module.finrank ℝ (LinearMap.ker Vᵀ.mulVecLin) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker Vᵀ.mulVecLin
  have hle : Module.finrank ℝ (LinearMap.range Vᵀ.mulVecLin) ≤ N :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
  rw [Module.finrank_fin_fun] at hrk
  omega

/-- Exact characterization of extreme points of $W$ (`contents.tex:181-182, 314`): a feasible
weight vector $\mathbf{v} \in W$ is an extreme point of $W$ if and only if the rows of
$\mathbf{V}$ corresponding to its nonzero entries are linearly independent. -/
theorem mem_extremePoints_momentWeightPolyhedron_iff {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (η : Fin N → ℝ) (v : Fin M → ℝ) :
    v ∈ (momentWeightPolyhedron V η).extremePoints ℝ ↔
      v ∈ momentWeightPolyhedron V η ∧
        LinearIndependent ℝ (V.submatrix ((weightSupport v).orderEmbOfFin rfl) id).row := by
  set S := weightSupport v
  constructor
  · intro hv
    rcases mem_extremePoints.mp hv with ⟨hvW, hv_ext⟩
    refine ⟨hvW, Matrix.vecMul_injective_iff.mp fun u₁ u₂ hu ↦ ?_⟩
    by_contra hne
    let n : Fin S.card → ℝ := u₁ - u₂
    have hn_ne : n ≠ 0 := sub_ne_zero.mpr hne
    have hn_ker : (V.submatrix (S.orderEmbOfFin rfl) id)ᵀ *ᵥ n = 0 := by
      rw [Matrix.mulVec_transpose, Matrix.sub_vecMul, sub_eq_zero]
      exact hu
    obtain ⟨i₀, hi₀_ne⟩ : ∃ i : Fin S.card, n i ≠ 0 := by
      by_contra hall; push Not at hall; exact hn_ne (funext hall)
    have hS_ne : (Finset.univ : Finset (Fin S.card)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    have hv_pos : ∀ i : Fin S.card, 0 < v (S.orderEmbOfFin rfl i) := fun i ↦
      lt_of_le_of_ne (hvW.1 _) (Ne.symm (mem_weightSupport.mp (S.orderEmbOfFin_mem rfl i)))
    let vmin : ℝ := Finset.univ.inf' hS_ne (fun i : Fin S.card ↦ v (S.orderEmbOfFin rfl i))
    have hvmin_pos : 0 < vmin := (Finset.lt_inf'_iff hS_ne).mpr fun i _ ↦ hv_pos i
    let nsum : ℝ := 1 + ∑ i : Fin S.card, |n i|
    have hnsum_nonneg : 0 ≤ ∑ i : Fin S.card, |n i| :=
      Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ abs_nonneg (n i)
    have hnsum_pos : 0 < nsum := by dsimp [nsum]; linarith
    let ε : ℝ := vmin / (2 * nsum)
    have hε_pos : 0 < ε := div_pos hvmin_pos (by positivity)
    have hε_bound : ∀ i : Fin S.card, ε * |n i| ≤ v (S.orderEmbOfFin rfl i) := fun i ↦ by
      have hni : |n i| ≤ nsum := by
        linarith [Finset.single_le_sum (f := fun j : Fin S.card ↦ |n j|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)]
      have h1 : ε * |n i| ≤ vmin / 2 :=
        (mul_le_mul_of_nonneg_left hni hε_pos.le).trans_eq
          (by dsimp [ε]; field_simp [hnsum_pos.ne'])
      have hle_vi : vmin ≤ v (S.orderEmbOfFin rfl i) :=
        Finset.inf'_le (fun j : Fin S.card ↦ v (S.orderEmbOfFin rfl j)) (Finset.mem_univ i)
      linarith
    let d : Fin M → ℝ := embedFinsetVec S n
    have hd_ker : Vᵀ *ᵥ d = 0 := by rw [transpose_mulVec_embedFinsetVec, hn_ker]
    have hmem_pm : ∀ sgn : ℝ, |sgn| ≤ 1 → v + (sgn * ε) • d ∈ momentWeightPolyhedron V η := by
      intro sgn hsgn
      refine ⟨fun m ↦ ?_, by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hvW.2, hd_ker,
        smul_zero, add_zero]⟩
      by_cases hm : m ∈ S
      · have hm_r : m ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hm
        rcases hm_r with ⟨i, rfl⟩
        simp only [d, Pi.add_apply, Pi.smul_apply, smul_eq_mul, embedFinsetVec_orderEmbOfFin]
        have habs : |sgn * ε * n i| ≤ ε * |n i| := by
          rw [abs_mul, abs_mul, abs_of_pos hε_pos]
          calc |sgn| * ε * |n i| ≤ 1 * ε * |n i| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsgn hε_pos.le) (abs_nonneg _)
            _ = ε * |n i| := by ring
        linarith [neg_abs_le (sgn * ε * n i), hε_bound i]
      · simp [d, embedFinsetVec_of_notMem S n hm, hvW.1 m]
    have hseg : v ∈ openSegment ℝ (v + (1 * ε) • d) (v + (-1 * ε) • d) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext m; simp; ring⟩
    have heq := congr_fun ((hv_ext _ (hmem_pm 1 (by norm_num)) _
      (hmem_pm (-1) (by norm_num)) hseg).1) (S.orderEmbOfFin rfl i₀)
    simp only [d, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul,
      embedFinsetVec_orderEmbOfFin] at heq
    exact hi₀_ne ((mul_eq_zero.mp (by linarith : ε * n i₀ = 0)).resolve_left hε_pos.ne')
  · rintro ⟨hvW, hli⟩
    refine mem_extremePoints_iff_left.mpr ⟨hvW, fun v₁ hv₁ v₂ hv₂ ⟨a, b, ha, hb, _, hcomb⟩ ↦ ?_⟩
    have hoff : ∀ m ∉ S, v₁ m = 0 := fun m hm ↦ by
      have hvm : v m = 0 := not_not.mp (mt mem_weightSupport.mpr hm)
      have hm_eq := congr_fun hcomb m
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvm] at hm_eq
      have hav1 : a * v₁ m = 0 := by
        linarith [mul_nonneg ha.le (hv₁.1 m), mul_nonneg hb.le (hv₂.1 m)]
      exact (mul_eq_zero.mp hav1).resolve_left ha.ne'
    let u : Fin S.card → ℝ := fun i ↦ v₁ (S.orderEmbOfFin rfl i) - v (S.orderEmbOfFin rfl i)
    have hdiff_eq : v₁ - v = embedFinsetVec S u := by
      ext m
      by_cases hm : m ∈ S
      · have hm_r : m ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hm
        rcases hm_r with ⟨i, rfl⟩
        simp [u, embedFinsetVec_orderEmbOfFin]
      · simp [hoff m hm, not_not.mp (mt mem_weightSupport.mpr hm), embedFinsetVec_of_notMem S u hm]
    have hu_ker : (V.submatrix (S.orderEmbOfFin rfl) id).vecMul u =
        (V.submatrix (S.orderEmbOfFin rfl) id).vecMul 0 := by
      rw [Matrix.zero_vecMul, ← Matrix.mulVec_transpose, ← transpose_mulVec_embedFinsetVec,
        ← hdiff_eq, Matrix.mulVec_sub, hv₁.2, hvW.2, sub_self]
    have hu0 : u = 0 := Matrix.vecMul_injective_iff.mpr hli hu_ker
    exact sub_eq_zero.mp (by rw [hdiff_eq, hu0]; ext m; simp [embedFinsetVec])

/-- Extreme-point sparsity of the moment-weight polyhedron (`contents.tex:181-182`): every extreme
point $\mathbf{v} \in \mathrm{ex}(W)$ has linearly independent active rows in $\mathbf{V}$ and at
most $\mathrm{rank}(\mathbf{V}) \leq N$ nonzero entries. -/
theorem card_support_le_of_mem_extremePoints_momentWeightPolyhedron {M N : ℕ}
    {V : Matrix (Fin M) (Fin N) ℝ} {η : Fin N → ℝ} {v : Fin M → ℝ}
    (hv : v ∈ (momentWeightPolyhedron V η).extremePoints ℝ) :
    LinearIndependent ℝ (V.submatrix ((weightSupport v).orderEmbOfFin rfl) id).row ∧
      (weightSupport v).card ≤ V.rank ∧
      (weightSupport v).card ≤ N := by
  have hli := ((mem_extremePoints_momentWeightPolyhedron_iff V η v).mp hv).2
  have hcard_rk : (weightSupport v).card ≤ V.rank := by
    have hr_eq : (V.submatrix ((weightSupport v).orderEmbOfFin rfl) id).rank =
        (weightSupport v).card := by simpa using hli.rank_matrix
    exact hr_eq ▸ Matrix.rank_submatrix_le V ((weightSupport v).orderEmbOfFin rfl) id
  exact ⟨hli, hcard_rk, hcard_rk.trans V.rank_le_width⟩

/-- Linear programming sparsity (`\eqref{eq:lp}`, `contents.tex:182-185`): any unique minimizer
$\mathbf{v} \in W$ of the linear objective $\mathbf{u} \mapsto \mathbf{c}^T \mathbf{u}$ over the
moment-weight polyhedron $W$ is an extreme point of $W$ and therefore has at most $N$ nonzero
entries. -/
theorem card_support_le_of_unique_lp_minimizer {M N : ℕ} {V : Matrix (Fin M) (Fin N) ℝ}
    {η : Fin N → ℝ} (c : Fin M → ℝ) {v : Fin M → ℝ}
    (hv : v ∈ momentWeightPolyhedron V η)
    (hmin : ∀ u ∈ momentWeightPolyhedron V η, u ≠ v → c ⬝ᵥ v < c ⬝ᵥ u) :
    v ∈ (momentWeightPolyhedron V η).extremePoints ℝ ∧ (weightSupport v).card ≤ N := by
  have hext : v ∈ (momentWeightPolyhedron V η).extremePoints ℝ := by
    refine mem_extremePoints_iff_left.mpr ⟨hv, fun v₁ hv₁ v₂ hv₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    by_contra hne₁
    have hne₂ : v₂ ≠ v := by
      rintro rfl
      apply hne₁
      ext m
      have hm := congr_fun hcomb m
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm
      have hsub : b * v₂ m = (1 - a) * v₂ m := by rw [← hab]; ring
      have ha_zero : a * (v₁ m - v₂ m) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp ha_zero).resolve_left ha.ne')
    have hdot : c ⬝ᵥ v = a * (c ⬝ᵥ v₁) + b * (c ⬝ᵥ v₂) := by
      conv_lhs => rw [← hcomb]
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hgt : c ⬝ᵥ v < a * (c ⬝ᵥ v₁) + b * (c ⬝ᵥ v₂) :=
      calc c ⬝ᵥ v = a * (c ⬝ᵥ v) + b * (c ⬝ᵥ v) := by rw [← add_mul, hab, one_mul]
        _ < a * (c ⬝ᵥ v₁) + b * (c ⬝ᵥ v₂) :=
          add_lt_add (mul_lt_mul_of_pos_left (hmin v₁ hv₁ hne₁) ha)
            (mul_lt_mul_of_pos_left (hmin v₂ hv₂ hne₂) hb)
    exact hgt.ne hdot
  exact ⟨hext, (card_support_le_of_mem_extremePoints_momentWeightPolyhedron hext).2.2⟩

end MomentWeightPolyhedron

end Papers.arxiv_2510_14916
