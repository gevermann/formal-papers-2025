module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Polling on a circle with non-uniform batch arrivals", arXiv:2503.04448v1,
   https://arxiv.org/abs/2503.04448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04448.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Numerical Left-Riemann Picard Algorithm and Convergence Analysis

Discrete circular grid arcs, discrete supremum norm, left-Riemann Picard iteration, circular
double-sum identity, full-strength convergence under
$\frac{1}{N}\sum_{m=0}^{N-1}\pi(m/N) \le 1/\rho$, periodic shift averaging, discrete fixed point
$\hat{g}^*$, and a posteriori stopping-error bound for Tim Engels, Ivo Adan, Onno Boxma, and
Jacques Resing, *Polling on a circle with non-uniform batch arrivals* (`arXiv:2503.04448`,
Appendix C). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.04448».gridArc`, `Papers.«arxiv-2503.04448».gridSupNorm`: clockwise
  half-open discrete grid arc and $N \times N$ discrete supremum norm.
* `Papers.«arxiv-2503.04448».sum_gridArc_double_eq`,
  `Papers.«arxiv-2503.04448».sum_gridArc_double_le`: circular double-sum identity and upper bound.
* `Papers.«arxiv-2503.04448».PollingCircle.piRiemannSum`,
  `discPicardKernel`, `discPicardStep`, `discPicardIter`, `IsDiscPicardSolution`: discrete
  left-Riemann Picard operators and fixed-point equation.
* `Papers.«arxiv-2503.04448».PollingCircle.abs_discPicardKernel_le`,
  `abs_discPicardKernel_iter_le`, `exists_discPicardIter_stopping`,
  `tendsto_gridSupNorm_discPicardIter_sub`: iterated contraction bounds and full-strength
  convergence of the numerical algorithm (including the boundary case `= 1 / rho`).
* `Papers.«arxiv-2503.04448».PollingCircle.exists_shift_riemannSum_le_one`: existence of a
  periodic shift `< 1 / N` whose left-Riemann density sum is at most `1 < 1 / rho`.
* `Papers.«arxiv-2503.04448».PollingCircle.discPicardLimit`,
  `tendsto_discPicardIter`, `isDiscPicardSolution_discPicardLimit`,
  `isDiscPicardSolution_unique`, `eq_discPicardLimit_of_isDiscPicardSolution`,
  `abs_discPicardLimit_sub_discPicardIter_le`: discrete fixed point $\hat{g}^*$ and stopping-error
  bound.

## Source correspondence

* Appendix C (`main.tex`, lines 2117–2132): left-Riemann grid
  discretization `discPicardStep` and wrap-around summation convention `gridArc`.
* Lemma 15 (`lemma:convergence`, `main.tex`, lines 2135–2199) and \eqref{eq:doublesumeq}
  (`main.tex`, lines 2180–2186): `sum_gridArc_double_eq`, `sum_gridArc_double_le`,
  `abs_discPicardKernel_iter_le`, `tendsto_gridSupNorm_discPicardIter_sub`, and
  `exists_discPicardIter_stopping`.
* Remark 14 (`main.tex`, lines 2201–2203): `integral_shift_riemannSum` and
  `exists_shift_riemannSum_le_one`.
* Section C.1 (`sec:5errorproof`, `main.tex`, lines 2208–2243), \eqref{eq:intergral_numerical},
  and Lemma 16 (`lemma:errorproof1`): `IsDiscPicardSolution`, `discPicardLimit`,
  `tendsto_discPicardIter`, `isDiscPicardSolution_discPicardLimit`,
  `eq_discPicardLimit_of_isDiscPicardSolution`, and `abs_discPicardLimit_sub_discPicardIter_le`.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory

namespace Papers.arxiv_2503_04448

section GridArcAndSupNorm

/-- Clockwise half-open discrete grid arc on `{0, ..., N - 1}` from `i` to `j`, partitioning the
circular arc `[i / N, j / N)` into left-Riemann subintervals `[m / N, (m + 1) / N)`. -/
def gridArc (N i j : ℕ) : Finset ℕ :=
  if i ≤ j then Finset.Ico i j else Finset.Ico i N ∪ Finset.Ico 0 j

/-- Definitional formula for `gridArc`. -/
theorem gridArc_def (N i j : ℕ) :
    gridArc N i j = if i ≤ j then Finset.Ico i j else Finset.Ico i N ∪ Finset.Ico 0 j := (rfl)

/-- A discrete grid arc from an index to itself is empty. -/
@[simp]
theorem gridArc_self (N i : ℕ) : gridArc N i i = ∅ := by simp [gridArc_def]

/-- Formula for `gridArc N i j` when `i ≤ j`. -/
lemma gridArc_of_le {N i j : ℕ} (hij : i ≤ j) : gridArc N i j = Finset.Ico i j := by
  simp [gridArc_def, hij]

/-- Formula for `gridArc N i j` when `j < i`. -/
lemma gridArc_of_lt {N i j : ℕ} (hji : j < i) :
    gridArc N i j = Finset.Ico i N ∪ Finset.Ico 0 j := by simp [gridArc_def, hji.not_ge]

/-- Sum over `gridArc N i j` in the wrap-around case `j < i`. -/
lemma sum_gridArc_of_lt {β : Type*} [AddCommMonoid β] {N i j : ℕ} (hji : j < i) (f : ℕ → β) :
    ∑ m ∈ gridArc N i j, f m = (∑ m ∈ Finset.Ico i N, f m) + ∑ m ∈ Finset.Ico 0 j, f m := by
  rw [gridArc_of_lt hji, Finset.sum_union]
  rw [Finset.disjoint_left]; intro m hm1 hm2; simp only [Finset.mem_Ico] at hm1 hm2; omega

/-- Membership characterization for `gridArc N i j` when `i < N` and `j < N`. -/
theorem mem_gridArc_iff {N i j m : ℕ} (hi : i < N) (hj : j < N) :
    m ∈ gridArc N i j ↔ m < N ∧ (if i ≤ j then i ≤ m ∧ m < j else i ≤ m ∨ m < j) := by
  rw [gridArc_def]; split_ifs with hij <;> simp only [Finset.mem_Ico, Finset.mem_union] <;> omega

/-- Every `gridArc N i j` with `j ≤ N` is contained in `Finset.range N`. -/
theorem gridArc_subset_range {N i j : ℕ} (hj : j ≤ N) : gridArc N i j ⊆ Finset.range N := by
  intro m hm; rw [gridArc_def] at hm; rw [Finset.mem_range]
  split_ifs at hm <;> simp only [Finset.mem_union, Finset.mem_Ico] at hm <;> omega

/-- The right endpoint `j` never belongs to the half-open arc `gridArc N i j` when `i, j < N`. -/
theorem notMem_gridArc_right {N i j : ℕ} (hi : i < N) (hj : j < N) : j ∉ gridArc N i j := by
  rw [mem_gridArc_iff hi hj]; split_ifs <;> omega

/-- Complementary clockwise arcs `gridArc N l j` and `gridArc N j l` are disjoint. -/
theorem disjoint_gridArc_symm {N l j : ℕ} (hl : l < N) (hj : j < N) :
    Disjoint (gridArc N l j) (gridArc N j l) := by
  rw [Finset.disjoint_left]; intro m hm1 hm2
  rw [mem_gridArc_iff hl hj] at hm1; rw [mem_gridArc_iff hj hl] at hm2
  split_ifs at hm1 hm2 <;> omega

/-- Complementary clockwise arcs between distinct grid points partition `Finset.range N`. -/
theorem gridArc_union_symm {N l j : ℕ} (hl : l < N) (hj : j < N) (hne : l ≠ j) :
    gridArc N l j ∪ gridArc N j l = Finset.range N := by
  ext m
  simp only [Finset.mem_union, mem_gridArc_iff hl hj, mem_gridArc_iff hj hl, Finset.mem_range]
  split_ifs <;> omega

private def cwSteps (N i k : ℕ) : ℕ := (k + N - i) % N

private lemma cwSteps_eq {N i k : ℕ} (hi : i < N) (hk : k < N) :
    cwSteps N i k = if i ≤ k then k - i else k + N - i := by
  dsimp [cwSteps]; split_ifs with hik
  · rw [show k + N - i = (k - i) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma cwSteps_inj {N i k m : ℕ} (hi : i < N) (hk : k < N) (hm : m < N)
    (heq : cwSteps N i k = cwSteps N i m) : k = m := by
  rw [cwSteps_eq hi hk, cwSteps_eq hi hm] at heq; split_ifs at heq <;> omega

private lemma mem_gridArc_iff_cwSteps {N i j m : ℕ} (hi : i < N) (hj : j < N) :
    m ∈ gridArc N i j ↔ m < N ∧ cwSteps N i m < cwSteps N i j := by
  rw [mem_gridArc_iff hi hj]
  refine ⟨fun ⟨hm, h⟩ ↦ ⟨hm, ?_⟩, fun ⟨hm, h⟩ ↦ ⟨hm, ?_⟩⟩
  · rw [cwSteps_eq hi hm, cwSteps_eq hi hj]; split_ifs at h ⊢ <;> omega
  · rw [cwSteps_eq hi hm, cwSteps_eq hi hj] at h; split_ifs at h ⊢ <;> omega

private lemma gridArc_right_decomp {N i j m : ℕ} (hi : i < N) (hj : j < N)
    (hm : m ∈ gridArc N i j) :
    gridArc N j m = gridArc N j i ∪ gridArc N i m ∧
      Disjoint (gridArc N j i) (gridArc N i m) := by
  have hmN : m < N := Finset.mem_range.mp (gridArc_subset_range hj.le hm)
  have hmj := (mem_gridArc_iff_cwSteps hi hj).mp hm
  have hsub : gridArc N i m ⊆ gridArc N i j := fun l hl ↦ by
    obtain ⟨hlN, hlm⟩ := (mem_gridArc_iff_cwSteps hi hmN).mp hl
    exact (mem_gridArc_iff_cwSteps hi hj).mpr ⟨hlN, lt_trans hlm hmj.2⟩
  refine ⟨?_, (disjoint_gridArc_symm hj hi).mono_right hsub⟩
  ext l; rw [mem_gridArc_iff hi hj] at hm
  simp only [Finset.mem_union, mem_gridArc_iff hj hmN, mem_gridArc_iff hj hi,
    mem_gridArc_iff hi hmN]
  split_ifs at hm ⊢ <;> omega

/-- Exact circular double-sum identity on `gridArc`: swapping summation order on clockwise arcs
yields the product of the full-circle sum and the arc sum, minus the diagonal squares. -/
theorem sum_gridArc_double_eq {N i j : ℕ} (hi : i < N) (hj : j < N) (a : ℕ → ℝ) :
    (∑ m ∈ gridArc N i j, a m * ∑ l ∈ gridArc N i m, a l) +
      (∑ m ∈ gridArc N i j, a m * ∑ l ∈ gridArc N j m, a l) +
      (∑ m ∈ gridArc N i j, a m ^ 2) =
      (∑ m ∈ Finset.range N, a m) * (∑ l ∈ gridArc N i j, a l) := by
  by_cases hij : i = j
  · subst hij; simp
  set A := gridArc N i j; set B := gridArc N j i
  have hsecond : ∑ m ∈ A, a m * (∑ l ∈ gridArc N j m, a l) =
      (∑ m ∈ A, a m) * (∑ l ∈ B, a l) + ∑ m ∈ A, a m * (∑ l ∈ gridArc N i m, a l) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨h_eq, h_disj⟩ := gridArc_right_decomp hi hj hm
    rw [h_eq, Finset.sum_union h_disj, mul_add]
  let P_lt := (A ×ˢ A).filter (fun p ↦ cwSteps N i p.2 < cwSteps N i p.1)
  let P_gt := (A ×ˢ A).filter (fun p ↦ cwSteps N i p.1 < cwSteps N i p.2)
  let P_eq := (A ×ˢ A).filter (fun p ↦ p.1 = p.2)
  have hpart : A ×ˢ A = (P_lt ∪ P_gt) ∪ P_eq := by
    ext ⟨m, l⟩
    simp only [P_lt, P_gt, P_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    refine ⟨fun ⟨hm, hl⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hmN : m < N := Finset.mem_range.mp (gridArc_subset_range hj.le hm)
      have hlN : l < N := Finset.mem_range.mp (gridArc_subset_range hj.le hl)
      rcases lt_trichotomy (cwSteps N i l) (cwSteps N i m) with h | h | h
      · exact Or.inl (Or.inl ⟨⟨hm, hl⟩, h⟩)
      · exact Or.inr ⟨⟨hm, hl⟩, (cwSteps_inj hi hlN hmN h).symm⟩
      · exact Or.inl (Or.inr ⟨⟨hm, hl⟩, h⟩)
    · rcases h with (⟨hml, _⟩ | ⟨hml, _⟩) | ⟨hml, _⟩ <;> exact hml
  have hd1 : Disjoint P_lt P_gt := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [P_lt, P_gt, Finset.mem_filter] at hp1 hp2; omega
  have hd2 : Disjoint (P_lt ∪ P_gt) P_eq := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [P_lt, P_gt, P_eq, Finset.mem_union, Finset.mem_filter] at hp1 hp2
    rcases hp1 with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [hp2.2] at h <;> exact lt_irrefl _ h
  have hsum_lt : ∑ p ∈ P_lt, a p.1 * a p.2 = ∑ m ∈ A, a m * ∑ l ∈ gridArc N i m, a l := by
    dsimp only [P_lt]; rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmN : m < N := Finset.mem_range.mp (gridArc_subset_range hj.le hm)
    have hmj := (mem_gridArc_iff_cwSteps hi hj).mp hm
    have hsub_eq : A.filter (fun l ↦ cwSteps N i l < cwSteps N i m) = gridArc N i m := by
      ext l
      simp only [Finset.mem_filter, A, mem_gridArc_iff_cwSteps hi hj,
        mem_gridArc_iff_cwSteps hi hmN]
      exact ⟨fun ⟨⟨hlN, _⟩, hlm⟩ ↦ ⟨hlN, hlm⟩,
        fun ⟨hlN, hlm⟩ ↦ ⟨⟨hlN, lt_trans hlm hmj.2⟩, hlm⟩⟩
    rw [← Finset.sum_filter, hsub_eq, Finset.mul_sum]
  have hsum_gt : ∑ p ∈ P_gt, a p.1 * a p.2 = ∑ p ∈ P_lt, a p.1 * a p.2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ ?_) (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by simpa [Prod.ext_iff, and_comm] using h)
      (fun ⟨m, l⟩ hp ↦ ⟨(l, m), ?_, rfl⟩) (fun p _ ↦ mul_comm (a p.1) (a p.2)) <;>
    · simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  have hsum_eq : ∑ p ∈ P_eq, a p.1 * a p.2 = ∑ m ∈ A, a m ^ 2 := by
    dsimp only [P_eq]; rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [Finset.sum_ite_eq, sq]; simp [hm]
  have hsq : (∑ m ∈ A, a m) * (∑ l ∈ A, a l) =
      2 * (∑ m ∈ A, a m * ∑ l ∈ gridArc N i m, a l) + ∑ m ∈ A, a m ^ 2 := by
    have hprod : (∑ m ∈ A, a m) * (∑ l ∈ A, a l) = ∑ p ∈ A ×ˢ A, a p.1 * a p.2 := by
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_product]
    rw [hprod, hpart, Finset.sum_union hd2, Finset.sum_union hd1, hsum_gt, hsum_lt, hsum_eq]
    ring
  rw [hsecond, ← gridArc_union_symm hi hj hij, Finset.sum_union (disjoint_gridArc_symm hi hj)]
  linarith [hsq]

/-- Circular double-sum upper bound obtained from `sum_gridArc_double_eq` by dropping the
nonnegative diagonal squares `a m ^ 2 ≥ 0`. -/
theorem sum_gridArc_double_le {N i j : ℕ} (hi : i < N) (hj : j < N) (a : ℕ → ℝ) :
    (∑ m ∈ gridArc N i j, a m * ∑ l ∈ gridArc N i m, a l) +
      (∑ m ∈ gridArc N i j, a m * ∑ l ∈ gridArc N j m, a l) ≤
      (∑ m ∈ Finset.range N, a m) * (∑ l ∈ gridArc N i j, a l) := by
  linarith [sum_gridArc_double_eq hi hj a,
    Finset.sum_nonneg (s := gridArc N i j) fun m _ ↦ sq_nonneg (a m)]

/-- Nonemptiness of the discrete product grid `Finset.range N ×ˢ Finset.range N` when `0 < N`. -/
lemma gridProduct_nonempty {N : ℕ} (hN : 0 < N) :
    (Finset.range N ×ˢ Finset.range N).Nonempty :=
  ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hN, Finset.mem_range.mpr hN⟩⟩

/-- Discrete supremum norm $\max_{0 \le i, j < N} |h(i, j)|$ on the $N \times N$ grid (equal to
`0` when `N = 0`). -/
def gridSupNorm (N : ℕ) (h : ℕ → ℕ → ℝ) : ℝ :=
  if hN : 0 < N then
    (Finset.range N ×ˢ Finset.range N).sup' (gridProduct_nonempty hN) (fun p ↦ |h p.1 p.2|)
  else 0

/-- Definitional formula for `gridSupNorm`. -/
theorem gridSupNorm_def (N : ℕ) (h : ℕ → ℕ → ℝ) :
    gridSupNorm N h = if hN : 0 < N then
      (Finset.range N ×ˢ Finset.range N).sup' (gridProduct_nonempty hN) (fun p ↦ |h p.1 p.2|)
    else 0 := (rfl)

/-- On the empty `0 × 0` grid, `gridSupNorm 0 h = 0`. -/
@[simp]
theorem gridSupNorm_zero (h : ℕ → ℕ → ℝ) : gridSupNorm 0 h = 0 := by simp [gridSupNorm_def]

/-- Nonnegativity of the discrete grid supremum norm. -/
theorem gridSupNorm_nonneg (N : ℕ) (h : ℕ → ℕ → ℝ) : 0 ≤ gridSupNorm N h := by
  rw [gridSupNorm_def]; split_ifs with hN
  · exact le_trans (abs_nonneg (h 0 0)) (Finset.le_sup' (f := fun p : ℕ × ℕ ↦ |h p.1 p.2|)
      (b := (0, 0)) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hN, Finset.mem_range.mpr hN⟩))
  · exact le_rfl

/-- Every grid entry `(i, j)` with `i < N` and `j < N` is bounded in absolute value by
`gridSupNorm N h`. -/
theorem abs_le_gridSupNorm {N i j : ℕ} (hi : i < N) (hj : j < N) (h : ℕ → ℕ → ℝ) :
    |h i j| ≤ gridSupNorm N h := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le i) hi
  rw [gridSupNorm_def]; split_ifs
  exact Finset.le_sup' (f := fun p : ℕ × ℕ ↦ |h p.1 p.2|) (b := (i, j))
    (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩)

/-- Upper-bound characterization of `gridSupNorm N h` for `0 < N`. -/
theorem gridSupNorm_le_iff {N : ℕ} (hN : 0 < N) {h : ℕ → ℕ → ℝ} {C : ℝ} :
    gridSupNorm N h ≤ C ↔ ∀ i < N, ∀ j < N, |h i j| ≤ C := by
  rw [gridSupNorm_def]; split_ifs; rw [Finset.sup'_le_iff]
  refine ⟨fun hC i hi j hj ↦ hC (i, j)
    (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩), ?_⟩
  rintro hC ⟨i, j⟩ hp
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  exact hC i hp.1 j hp.2

end GridArcAndSupNorm

namespace PollingCircle

section DiscretePicard

private lemma tendsto_sum_finset {α : Type*} (s : Finset α) {f : α → ℕ → ℝ} {g : α → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (g a))) :
    Tendsto (fun n ↦ ∑ a ∈ s, f a n) atTop (𝓝 (∑ a ∈ s, g a)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma intervalIntegrable_sum_finset {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    simp only [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma intervalIntegral_finset_sum {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    simp only [Finset.sum_cons]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_cons_self i s))
      (intervalIntegrable_sum_finset s fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)),
      ih (fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))]

private lemma gridPoint_mem_Icc {N m : ℕ} (hm : m ≤ N) :
    ((m : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl := Nat.eq_zero_of_le_zero hm; simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    exact ⟨div_nonneg (Nat.cast_nonneg m) hNpos.le, (div_le_one hNpos).mpr (Nat.cast_le.mpr hm)⟩

private lemma pi_gridPoint_nonneg (pc : PollingCircle) {N m : ℕ} (hm : m ≤ N) :
    0 ≤ pc.pi ((m : ℝ) / (N : ℝ)) := pc.hpi_nonneg _ (gridPoint_mem_Icc hm)

/-- Left-Riemann average $\frac{1}{N} \sum_{m=0}^{N-1} \pi(m / N)$ of the arrival density `pi`. -/
def piRiemannSum (pc : PollingCircle) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ m ∈ Finset.range N, pc.pi ((m : ℝ) / (N : ℝ))

/-- Definitional formula for `PollingCircle.piRiemannSum`. -/
theorem piRiemannSum_def (pc : PollingCircle) (N : ℕ) :
    pc.piRiemannSum N = (1 / (N : ℝ)) * ∑ m ∈ Finset.range N, pc.pi ((m : ℝ) / (N : ℝ)) := (rfl)

/-- Nonnegativity of the left-Riemann average `pc.piRiemannSum N`. -/
theorem piRiemannSum_nonneg (pc : PollingCircle) (N : ℕ) : 0 ≤ pc.piRiemannSum N :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ hm ↦ pc.pi_gridPoint_nonneg (Finset.mem_range.mp hm).le)

/-- Any partial arc sum of `pc.pi (m / N)` over `gridArc N i j` (`j ≤ N`) is bounded by
`pc.piRiemannSum N`. -/
lemma sum_gridArc_pi_le_piRiemannSum (pc : PollingCircle) {N i j : ℕ} (hj : j ≤ N) :
    (1 / (N : ℝ)) * (∑ m ∈ gridArc N i j, pc.pi ((m : ℝ) / (N : ℝ))) ≤ pc.piRiemannSum N :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (gridArc_subset_range hj)
    fun _ hm _ ↦ pc.pi_gridPoint_nonneg (Finset.mem_range.mp hm).le) (by positivity)

/-- Homogeneous discrete left-Riemann Picard kernel
$(\mathcal{K}_N g)(i, j) = \frac{\rho}{N} \pi(j / N)
  \sum_{m \in \mathrm{gridArc}(N, i, j)} [g(i, m) + g(j, m)]$. -/
def discPicardKernel (pc : PollingCircle) (N : ℕ) (g : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  (pc.rho / (N : ℝ)) * pc.pi ((j : ℝ) / (N : ℝ)) * ∑ m ∈ gridArc N i j, (g i m + g j m)

/-- Definitional formula for `PollingCircle.discPicardKernel`. -/
theorem discPicardKernel_def (pc : PollingCircle) (N : ℕ) (g : ℕ → ℕ → ℝ) (i j : ℕ) :
    pc.discPicardKernel N g i j = (pc.rho / (N : ℝ)) * pc.pi ((j : ℝ) / (N : ℝ)) *
      ∑ m ∈ gridArc N i j, (g i m + g j m) := (rfl)

/-- Affine discrete left-Riemann Picard step
$(\mathcal{T}_{N, b} g)(i, j) = (\mathcal{K}_N g)(i, j) + b(i / N, j / N)$. -/
def discPicardStep (pc : PollingCircle) (N : ℕ) (b : ℝ → ℝ → ℝ) (g : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  pc.discPicardKernel N g i j + b ((i : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ))

/-- Definitional formula for `PollingCircle.discPicardStep`. -/
theorem discPicardStep_def (pc : PollingCircle) (N : ℕ) (b : ℝ → ℝ → ℝ)
    (g : ℕ → ℕ → ℝ) (i j : ℕ) :
    pc.discPicardStep N b g i j =
      pc.discPicardKernel N g i j + b ((i : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ)) := (rfl)

/-- Successive discrete left-Riemann Picard iterates starting from initial grid function `g₀`. -/
def discPicardIter (pc : PollingCircle) (N : ℕ) (b : ℝ → ℝ → ℝ)
    (g₀ : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => g₀
  | n + 1 => pc.discPicardStep N b (pc.discPicardIter N b g₀ n)

/-- Initial iterate of `PollingCircle.discPicardIter`. -/
@[simp]
theorem discPicardIter_zero (pc : PollingCircle) (N : ℕ) (b : ℝ → ℝ → ℝ) (g₀ : ℕ → ℕ → ℝ) :
    pc.discPicardIter N b g₀ 0 = g₀ := (rfl)

/-- Successor step of `PollingCircle.discPicardIter`. -/
@[simp]
theorem discPicardIter_succ (pc : PollingCircle) (N : ℕ) (b : ℝ → ℝ → ℝ)
    (g₀ : ℕ → ℕ → ℝ) (n : ℕ) :
    pc.discPicardIter N b g₀ (n + 1) = pc.discPicardStep N b (pc.discPicardIter N b g₀ n) := (rfl)

/-- Predicate that a discrete grid function `g` solves the numerical integral equation on
`{0, ..., N - 1} × {0, ..., N - 1}`. -/
def IsDiscPicardSolution (pc : PollingCircle) (N : ℕ) (b : ℝ → ℝ → ℝ) (g : ℕ → ℕ → ℝ) : Prop :=
  ∀ i < N, ∀ j < N, g i j = pc.discPicardStep N b g i j

/-- Unfolding equivalence for `PollingCircle.IsDiscPicardSolution`. -/
theorem isDiscPicardSolution_iff (pc : PollingCircle) (N : ℕ) (b : ℝ → ℝ → ℝ)
    (g : ℕ → ℕ → ℝ) :
    pc.IsDiscPicardSolution N b g ↔ ∀ i < N, ∀ j < N, g i j = pc.discPicardStep N b g i j :=
  Iff.rfl

private lemma discPicardKernel_diag (pc : PollingCircle) (N : ℕ) (g : ℕ → ℕ → ℝ) (i : ℕ) :
    pc.discPicardKernel N g i i = 0 := by simp [discPicardKernel_def]

private lemma discPicardStep_sub_eq_kernel (pc : PollingCircle) (N : ℕ) (b : ℝ → ℝ → ℝ)
    (g₁ g₂ : ℕ → ℕ → ℝ) :
    (fun i j ↦ pc.discPicardStep N b g₁ i j - pc.discPicardStep N b g₂ i j) =
      pc.discPicardKernel N (fun i j ↦ g₁ i j - g₂ i j) := by
  ext i j
  simp only [discPicardStep_def, discPicardKernel_def, add_sub_add_right_eq_sub, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma discPicardIter_sub_eq_iterate (pc : PollingCircle) (N : ℕ) (b : ℝ → ℝ → ℝ)
    (g₁ g₂ : ℕ → ℕ → ℝ) (n : ℕ) :
    (fun i j ↦ pc.discPicardIter N b g₁ n i j - pc.discPicardIter N b g₂ n i j) =
      (pc.discPicardKernel N)^[n] (fun i j ↦ g₁ i j - g₂ i j) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, ← discPicardStep_sub_eq_kernel]; rfl

private lemma discPicardIter_step_diff_eq_iterate (pc : PollingCircle) (N : ℕ) (b : ℝ → ℝ → ℝ)
    (g₀ : ℕ → ℕ → ℝ) (n k : ℕ) :
    (fun i j ↦ pc.discPicardIter N b g₀ (n + k + 1) i j -
        pc.discPicardIter N b g₀ (n + k) i j) =
      (pc.discPicardKernel N)^[k]
        (fun i j ↦ pc.discPicardIter N b g₀ (n + 1) i j - pc.discPicardIter N b g₀ n i j) := by
  have hshift : ∀ a m, pc.discPicardIter N b g₀ (a + m) =
      pc.discPicardIter N b (pc.discPicardIter N b g₀ a) m := by
    intro a m; induction m with
    | zero => simp
    | succ m ih => rw [Nat.add_succ, discPicardIter_succ, ih, discPicardIter_succ]
  rw [show n + k + 1 = (n + 1) + k by omega, hshift (n + 1) k, hshift n k]
  exact pc.discPicardIter_sub_eq_iterate N b
    (pc.discPicardIter N b g₀ (n + 1)) (pc.discPicardIter N b g₀ n) k

/-- Single-step pointwise bound on `pc.discPicardKernel N h i j` in terms of `gridSupNorm N h`. -/
theorem abs_discPicardKernel_le (pc : PollingCircle) {N i j : ℕ} (hi : i < N) (hj : j < N)
    (h : ℕ → ℕ → ℝ) :
    |pc.discPicardKernel N h i j| ≤
      2 * pc.rho * pc.pi ((j : ℝ) / (N : ℝ)) * gridSupNorm N h := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le i) hi)
  have hcoef : 0 ≤ (pc.rho / (N : ℝ)) * pc.pi ((j : ℝ) / (N : ℝ)) :=
    mul_nonneg (div_nonneg pc.rho_pos.le hNpos.le) (pc.pi_gridPoint_nonneg hj.le)
  rw [discPicardKernel_def, abs_mul, abs_of_nonneg hcoef]
  have hcard : ((gridArc N i j).card : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.mpr (by simpa using Finset.card_le_card (gridArc_subset_range hj.le))
  have hsum : |∑ m ∈ gridArc N i j, (h i m + h j m)| ≤ (N : ℝ) * (2 * gridSupNorm N h) :=
    calc |∑ m ∈ gridArc N i j, (h i m + h j m)|
        ≤ ∑ _m ∈ gridArc N i j, (2 * gridSupNorm N h) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m hm ↦ by
            have hmN : m < N := Finset.mem_range.mp (gridArc_subset_range hj.le hm)
            linarith [abs_add_le (h i m) (h j m), abs_le_gridSupNorm hi hmN h,
              abs_le_gridSupNorm hj hmN h])
      _ = ((gridArc N i j).card : ℝ) * (2 * gridSupNorm N h) := by simp
      _ ≤ (N : ℝ) * (2 * gridSupNorm N h) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg zero_le_two (gridSupNorm_nonneg N h))
  calc (pc.rho / (N : ℝ)) * pc.pi ((j : ℝ) / (N : ℝ)) * |∑ m ∈ gridArc N i j, (h i m + h j m)|
      ≤ (pc.rho / (N : ℝ)) * pc.pi ((j : ℝ) / (N : ℝ)) * ((N : ℝ) * (2 * gridSupNorm N h)) :=
        mul_le_mul_of_nonneg_left hsum hcoef
    _ = 2 * pc.rho * pc.pi ((j : ℝ) / (N : ℝ)) * gridSupNorm N h := by field_simp [hNpos.ne']

/-- Arc-refined iterated kernel bound for `k ≥ 2`, proved using `sum_gridArc_double_le`. -/
lemma abs_discPicardKernel_iter_le_arc (pc : PollingCircle) {N k : ℕ} (hk : 2 ≤ k)
    (h : ℕ → ℕ → ℝ) {i j : ℕ} (hi : i < N) (hj : j < N) :
    |(pc.discPicardKernel N)^[k] h i j| ≤
      4 * pc.rho ^ 2 * pc.pi ((j : ℝ) / (N : ℝ)) *
        (pc.rho * pc.piRiemannSum N) ^ (k - 2) * gridSupNorm N h *
        ((1 / (N : ℝ)) * ∑ m ∈ gridArc N i j, pc.pi ((m : ℝ) / (N : ℝ))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction d generalizing i j with
  | zero =>
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le i) hi)
    have hcoef : 0 ≤ (pc.rho / (N : ℝ)) * pc.pi ((j : ℝ) / (N : ℝ)) :=
      mul_nonneg (div_nonneg pc.rho_pos.le hNpos.le) (pc.pi_gridPoint_nonneg hj.le)
    change |pc.discPicardKernel N (pc.discPicardKernel N h) i j| ≤ _
    rw [Nat.add_sub_cancel_left, pow_zero, mul_one, discPicardKernel_def, abs_mul,
      abs_of_nonneg hcoef]
    have hsum : |∑ m ∈ gridArc N i j,
          (pc.discPicardKernel N h i m + pc.discPicardKernel N h j m)| ≤
        4 * pc.rho * gridSupNorm N h * ∑ m ∈ gridArc N i j, pc.pi ((m : ℝ) / (N : ℝ)) := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m hm ↦ ?_)
      have hmN : m < N := Finset.mem_range.mp (gridArc_subset_range hj.le hm)
      linarith [abs_add_le (pc.discPicardKernel N h i m) (pc.discPicardKernel N h j m),
        pc.abs_discPicardKernel_le hi hmN h, pc.abs_discPicardKernel_le hj hmN h]
    exact le_trans (mul_le_mul_of_nonneg_left hsum hcoef) (le_of_eq (by ring))
  | succ d ih =>
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le i) hi)
    have hcoef : 0 ≤ (pc.rho / (N : ℝ)) * pc.pi ((j : ℝ) / (N : ℝ)) :=
      mul_nonneg (div_nonneg pc.rho_pos.le hNpos.le) (pc.pi_gridPoint_nonneg hj.le)
    rw [show 2 + (d + 1) = (2 + d) + 1 by omega, Function.iterate_succ_apply',
      discPicardKernel_def, abs_mul, abs_of_nonneg hcoef]
    let C := 4 * pc.rho ^ 2 * (pc.rho * pc.piRiemannSum N) ^ d * gridSupNorm N h
    have hC : 0 ≤ C := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (pow_nonneg (mul_nonneg pc.rho_pos.le (pc.piRiemannSum_nonneg N)) d))
      (gridSupNorm_nonneg N h)
    let a : ℕ → ℝ := fun m ↦ pc.pi ((m : ℝ) / (N : ℝ))
    have hsum : |∑ m ∈ gridArc N i j,
          ((pc.discPicardKernel N)^[2 + d] h i m + (pc.discPicardKernel N)^[2 + d] h j m)| ≤
        (C / (N : ℝ)) * ((∑ m ∈ gridArc N i j, a m * ∑ l ∈ gridArc N i m, a l) +
          ∑ m ∈ gridArc N i j, a m * ∑ l ∈ gridArc N j m, a l) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m hm ↦ ?_)
      have hmN : m < N := Finset.mem_range.mp (gridArc_subset_range hj.le hm)
      have hi_m := ih hi hmN; have hj_m := ih hj hmN
      rw [Nat.add_sub_cancel_left] at hi_m hj_m
      have h1 : |(pc.discPicardKernel N)^[2 + d] h i m| ≤
          (C / (N : ℝ)) * (a m * ∑ l ∈ gridArc N i m, a l) :=
        le_trans hi_m (le_of_eq (by dsimp only [C, a]; ring))
      have h2 : |(pc.discPicardKernel N)^[2 + d] h j m| ≤
          (C / (N : ℝ)) * (a m * ∑ l ∈ gridArc N j m, a l) :=
        le_trans hj_m (le_of_eq (by dsimp only [C, a]; ring))
      linarith [abs_add_le ((pc.discPicardKernel N)^[2 + d] h i m)
        ((pc.discPicardKernel N)^[2 + d] h j m)]
    have hbound := mul_le_mul_of_nonneg_left
      (le_trans hsum (mul_le_mul_of_nonneg_left (sum_gridArc_double_le hi hj a)
        (div_nonneg hC hNpos.le))) hcoef
    refine le_trans hbound (le_of_eq ?_)
    rw [show (2 + d + 1) - 2 = d + 1 by omega, pow_succ]
    dsimp only [C, a]; rw [piRiemannSum_def]; ring

/-- Uniform iterated kernel bound for all `k ≥ 1`:
`|((pc.discPicardKernel N)^[k] h) i j| ≤ 4 * ρ * π(j/N) * (ρ * piRiemannSum N)^(k - 1) * ‖h‖`. -/
theorem abs_discPicardKernel_iter_le (pc : PollingCircle) {N k : ℕ} (hk : 1 ≤ k)
    (h : ℕ → ℕ → ℝ) {i j : ℕ} (hi : i < N) (hj : j < N) :
    |(pc.discPicardKernel N)^[k] h i j| ≤
      4 * pc.rho * pc.pi ((j : ℝ) / (N : ℝ)) *
        (pc.rho * pc.piRiemannSum N) ^ (k - 1) * gridSupNorm N h := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [Function.iterate_one, Nat.sub_self, pow_zero, mul_one]
    have hnn : 0 ≤ pc.rho * pc.pi ((j : ℝ) / (N : ℝ)) * gridSupNorm N h :=
      mul_nonneg (mul_nonneg pc.rho_pos.le (pc.pi_gridPoint_nonneg hj.le))
        (gridSupNorm_nonneg N h)
    linarith [pc.abs_discPicardKernel_le hi hj h]
  · have hnn : 0 ≤ 4 * pc.rho ^ 2 * pc.pi ((j : ℝ) / (N : ℝ)) *
        (pc.rho * pc.piRiemannSum N) ^ (k - 2) * gridSupNorm N h :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (pc.pi_gridPoint_nonneg hj.le))
        (pow_nonneg (mul_nonneg pc.rho_pos.le (pc.piRiemannSum_nonneg N)) _))
        (gridSupNorm_nonneg N h)
    refine le_trans (le_trans (pc.abs_discPicardKernel_iter_le_arc hk2 h hi hj)
      (mul_le_mul_of_nonneg_left (pc.sum_gridArc_pi_le_piRiemannSum hj.le) hnn)) (le_of_eq ?_)
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; ring

/-- Step-difference bound between arbitrary iterates `l > n ≥ 1` of `discPicardIter`. -/
theorem abs_discPicardIter_sub_le (pc : PollingCircle) {N n l : ℕ} (hn : 1 ≤ n) (hnl : n < l)
    (b : ℝ → ℝ → ℝ) (g₀ : ℕ → ℕ → ℝ) {i j : ℕ} (hi : i < N) (hj : j < N) :
    |pc.discPicardIter N b g₀ l i j - pc.discPicardIter N b g₀ (l - 1) i j| ≤
      4 * pc.rho * pc.pi ((j : ℝ) / (N : ℝ)) *
        (pc.rho * pc.piRiemannSum N) ^ (l - n - 1) *
        gridSupNorm N (fun u v ↦
          pc.discPicardIter N b g₀ n u v - pc.discPicardIter N b g₀ (n - 1) u v) := by
  have hstep := congr_fun₂ (pc.discPicardIter_step_diff_eq_iterate N b g₀ (n - 1) (l - n)) i j
  rw [show (n - 1) + (l - n) + 1 = l by omega, show (n - 1) + (l - n) = l - 1 by omega,
    show (n - 1) + 1 = n by omega] at hstep
  rw [hstep]; exact pc.abs_discPicardKernel_iter_le (by omega) _ hi hj

/-! ### Full-Strength Convergence Including the Boundary `piRiemannSum N = 1 / rho` -/

private lemma discPicardKernel_iter_nonneg (pc : PollingCircle) {N : ℕ} {h : ℕ → ℕ → ℝ}
    (hh : ∀ i < N, ∀ j < N, 0 ≤ h i j) (n : ℕ) {i j : ℕ} (hi : i < N) (hj : j < N) :
    0 ≤ (pc.discPicardKernel N)^[n] h i j := by
  induction n generalizing i j with
  | zero => exact hh i hi j hj
  | succ n ih =>
    rw [Function.iterate_succ_apply', discPicardKernel_def]
    refine mul_nonneg (mul_nonneg (div_nonneg pc.rho_pos.le (Nat.cast_nonneg N))
      (pc.pi_gridPoint_nonneg hj.le)) (Finset.sum_nonneg fun m hm ↦ ?_)
    have hmN : m < N := Finset.mem_range.mp (gridArc_subset_range hj.le hm)
    exact add_nonneg (ih hi hmN) (ih hj hmN)

private lemma abs_discPicardKernel_iter_le_iter_abs (pc : PollingCircle) {N : ℕ}
    (f : ℕ → ℕ → ℝ) (n : ℕ) {i j : ℕ} (hi : i < N) (hj : j < N) :
    |(pc.discPicardKernel N)^[n] f i j| ≤
      (pc.discPicardKernel N)^[n] (fun u v ↦ |f u v|) i j := by
  induction n generalizing i j with
  | zero => exact le_rfl
  | succ n ih =>
    have hcoef : 0 ≤ (pc.rho / (N : ℝ)) * pc.pi ((j : ℝ) / (N : ℝ)) :=
      mul_nonneg (div_nonneg pc.rho_pos.le (Nat.cast_nonneg N)) (pc.pi_gridPoint_nonneg hj.le)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', discPicardKernel_def,
      discPicardKernel_def, abs_mul, abs_of_nonneg hcoef]
    refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _)
      (Finset.sum_le_sum fun m hm ↦ ?_)) hcoef
    have hmN : m < N := Finset.mem_range.mp (gridArc_subset_range hj.le hm)
    exact le_trans (abs_add_le _ _) (add_le_add (ih hi hmN) (ih hj hmN))

private lemma sum_range_arc_swap (N : ℕ) (S : ℕ → Finset ℕ)
    (hS : ∀ j < N, S j ⊆ Finset.range N) (v : ℕ → ℝ) (w : ℕ → ℝ) :
    (∑ j ∈ Finset.range N, ∑ m ∈ S j, v j * w m) =
      ∑ m ∈ Finset.range N, w m * ∑ j ∈ (Finset.range N).filter (fun j ↦ m ∈ S j), v j := by
  calc (∑ j ∈ Finset.range N, ∑ m ∈ S j, v j * w m)
      = ∑ j ∈ Finset.range N, ∑ m ∈ Finset.range N, if m ∈ S j then v j * w m else 0 :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (hS j (Finset.mem_range.mp hj))]
    _ = ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range N, if m ∈ S j then v j * w m else 0 :=
        Finset.sum_comm
    _ = ∑ m ∈ Finset.range N, w m * ∑ j ∈ (Finset.range N).filter (fun j ↦ m ∈ S j), v j :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [← Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma weighted_sum_discPicardKernel_eq (pc : PollingCircle) (N : ℕ) (h : ℕ → ℕ → ℝ)
    (v : ℕ → ℝ) (hv : ∀ i, v i = (pc.rho / (N : ℝ)) * pc.pi ((i : ℝ) / (N : ℝ))) :
    (∑ i ∈ Finset.range N, v i * ∑ j ∈ Finset.range N, pc.discPicardKernel N h i j) =
      ∑ i ∈ Finset.range N, ((∑ k ∈ Finset.range N, v k) - v i) * v i *
        ∑ m ∈ Finset.range N, h i m := by
  have hexpand : (∑ i ∈ Finset.range N, v i * ∑ j ∈ Finset.range N, pc.discPicardKernel N h i j) =
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ m ∈ gridArc N i j, v j * (v i * h i m)) +
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ m ∈ gridArc N j i, v j * (v i * h i m) := by
    trans (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ m ∈ gridArc N i j, v j * (v i * h i m)) +
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ m ∈ gridArc N i j, v i * (v j * h j m)
    · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [discPicardKernel_def, ← hv j, ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · congr 1; rw [Finset.sum_comm]
  rw [hexpand, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi_mem ↦ ?_
  have hi : i < N := Finset.mem_range.mp hi_mem
  rw [sum_range_arc_swap N (gridArc N i) (fun _ hj ↦ gridArc_subset_range hj.le) v
        (fun m ↦ v i * h i m),
      sum_range_arc_swap N (fun j ↦ gridArc N j i) (fun _ _ ↦ gridArc_subset_range hi.le) v
        (fun m ↦ v i * h i m), ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm_mem ↦ ?_
  set S₁ := (Finset.range N).filter (fun j ↦ m ∈ gridArc N i j)
  set S₂ := (Finset.range N).filter (fun j ↦ m ∈ gridArc N j i)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_range] at hj1 hj2
    exact Finset.disjoint_left.mp (disjoint_gridArc_symm hi hj1.1) hj1.2 hj2.2
  have hunion : S₁ ∪ S₂ = (Finset.range N).erase i := by
    ext j
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    refine ⟨?_, fun ⟨hji, hj⟩ ↦ ?_⟩
    · rintro (⟨hj, hmj⟩ | ⟨hj, hmj⟩) <;> refine ⟨?_, hj⟩ <;> rintro rfl <;> simp at hmj
    · have hm_u : m ∈ gridArc N i j ∪ gridArc N j i :=
        (gridArc_union_symm hi hj (Ne.symm hji)).symm ▸ hm_mem
      exact (Finset.mem_union.mp hm_u).imp (fun h ↦ ⟨hj, h⟩) (fun h ↦ ⟨hj, h⟩)
  have hsum_erase : (∑ j ∈ S₁, v j) + (∑ j ∈ S₂, v j) = (∑ k ∈ Finset.range N, v k) - v i := by
    rw [← Finset.sum_union hdisj, hunion, Finset.sum_erase_eq_sub hi_mem]
  calc v i * h i m * (∑ j ∈ S₁, v j) + v i * h i m * (∑ j ∈ S₂, v j)
      = v i * h i m * ((∑ j ∈ S₁, v j) + (∑ j ∈ S₂, v j)) := by ring
    _ = ((∑ k ∈ Finset.range N, v k) - v i) * v i * h i m := by rw [hsum_erase]; ring

private lemma range_nonempty_of_pos {N : ℕ} (hN : 0 < N) : (Finset.range N).Nonempty :=
  ⟨0, Finset.mem_range.mpr hN⟩

/-- Pointwise convergence to zero of `(pc.discPicardKernel N)^[n] h` on `{0, ..., N - 1}^2`
under the full-strength regularity condition `pc.piRiemannSum N ≤ 1 / pc.rho` (including
equality `= 1 / pc.rho`). -/
theorem tendsto_discPicardKernel_iter_zero (pc : PollingCircle) {N : ℕ} (hN : 0 < N)
    (hreg : pc.piRiemannSum N ≤ 1 / pc.rho) (h : ℕ → ℕ → ℝ) {i j : ℕ} (hi : i < N)
    (hj : j < N) :
    Tendsto (fun n ↦ (pc.discPicardKernel N)^[n] h i j) atTop (𝓝 0) := by
  let D : ℕ → ℕ → ℝ := fun u v ↦ |h u v|
  suffices hD : ∀ d, d < N → ∀ u < N, ∀ w < N, cwSteps N u w = d →
      Tendsto (fun n ↦ (pc.discPicardKernel N)^[n] D u w) atTop (𝓝 0) by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (hD (cwSteps N i j) (Nat.mod_lt _ hN) i hi j hj rfl))
    rw [Real.norm_eq_abs]; exact pc.abs_discPicardKernel_iter_le_iter_abs h n hi hj
  let v : ℕ → ℝ := fun u ↦ (pc.rho / (N : ℝ)) * pc.pi ((u : ℝ) / (N : ℝ))
  let V : ℝ := ∑ u ∈ Finset.range N, v u
  have hv_nonneg : ∀ u < N, 0 ≤ v u := fun u hu ↦
    mul_nonneg (div_nonneg pc.rho_pos.le (Nat.cast_nonneg N)) (pc.pi_gridPoint_nonneg hu.le)
  have hV_le : V ≤ 1 := by
    have hV_eq : V = pc.rho * pc.piRiemannSum N := by
      dsimp [V, v]; rw [piRiemannSum_def, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact hV_eq ▸ (le_div_iff₀' pc.rho_pos).mp hreg
  have hv_le_V : ∀ u < N, v u ≤ V := fun u hu ↦
    Finset.single_le_sum (fun k hk ↦ hv_nonneg k (Finset.mem_range.mp hk))
      (Finset.mem_range.mpr hu)
  let c : ℝ := (Finset.range N).sup' (range_nonempty_of_pos hN)
    (fun u ↦ if v u = 0 then 0 else 1 - v u)
  have hc_nonneg : 0 ≤ c := by
    refine le_trans ?_ (Finset.le_sup'
      (f := fun u ↦ if v u = 0 then (0 : ℝ) else 1 - v u) (b := 0) (Finset.mem_range.mpr hN))
    split_ifs <;> linarith [hv_le_V 0 hN]
  have hc_lt_one : c < 1 := by
    dsimp only [c]; rw [Finset.sup'_lt_iff]; intro u hu
    split_ifs with hvu
    · exact zero_lt_one
    · linarith [lt_of_le_of_ne (hv_nonneg u (Finset.mem_range.mp hu)) (Ne.symm hvu)]
  have hvv_le : ∀ u < N, (V - v u) * v u ≤ c * v u := fun u hu ↦ by
    by_cases hvu : v u = 0
    · simp [hvu]
    · have hb : 1 - v u ≤ c := by
        simpa [hvu] using Finset.le_sup' (f := fun k ↦ if v k = 0 then (0 : ℝ) else 1 - v k)
          (b := u) (Finset.mem_range.mpr hu)
      exact mul_le_mul_of_nonneg_right (by linarith) (hv_nonneg u hu)
  let Φ : (ℕ → ℕ → ℝ) → ℝ := fun f ↦ ∑ u ∈ Finset.range N, v u * ∑ m ∈ Finset.range N, f u m
  have hD_nn : ∀ n, ∀ u < N, ∀ w < N, 0 ≤ (pc.discPicardKernel N)^[n] D u w :=
    fun n _ hu _ hw ↦ pc.discPicardKernel_iter_nonneg (fun _ _ _ _ ↦ abs_nonneg _) n hu hw
  have hΦ_nn : ∀ n, 0 ≤ Φ ((pc.discPicardKernel N)^[n] D) := fun n ↦
    Finset.sum_nonneg fun u hu ↦ mul_nonneg (hv_nonneg u (Finset.mem_range.mp hu))
      (Finset.sum_nonneg fun w hw ↦
        hD_nn n u (Finset.mem_range.mp hu) w (Finset.mem_range.mp hw))
  have hΦ_pow : ∀ n, Φ ((pc.discPicardKernel N)^[n] D) ≤ c ^ n * Φ D := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hstep : Φ ((pc.discPicardKernel N)^[n + 1] D) ≤
          c * Φ ((pc.discPicardKernel N)^[n] D) := by
        rw [Function.iterate_succ_apply']; dsimp only [Φ]
        rw [pc.weighted_sum_discPicardKernel_eq N _ v (fun _ ↦ rfl), Finset.mul_sum]
        refine Finset.sum_le_sum fun u hu ↦ ?_
        have huN : u < N := Finset.mem_range.mp hu
        have hs_nn := Finset.sum_nonneg fun m hm ↦
          hD_nn n u huN m (Finset.mem_range.mp hm)
        exact le_trans (mul_le_mul_of_nonneg_right (hvv_le u huN) hs_nn)
          (le_of_eq (mul_assoc _ _ _))
      exact le_trans hstep
        (by rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih hc_nonneg)
  have hΦ_tendsto : Tendsto (fun n ↦ Φ ((pc.discPicardKernel N)^[n] D)) atTop (𝓝 0) :=
    squeeze_zero hΦ_nn hΦ_pow
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nonneg hc_lt_one).mul_const (Φ D))
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hdN u hu w hw hcw
    rcases Nat.eq_zero_or_pos d with rfl | _
    · obtain rfl : u = w := cwSteps_inj hu hu hw (by rw [hcw, cwSteps_eq hu hu]; simp)
      refine (tendsto_add_atTop_iff_nat 1).mp ?_
      have hz : (fun n ↦ (pc.discPicardKernel N)^[n + 1] D u u) = fun _ ↦ 0 := by
        ext n; rw [Function.iterate_succ_apply', pc.discPicardKernel_diag]
      exact hz ▸ tendsto_const_nhds
    · refine (tendsto_add_atTop_iff_nat 1).mp ?_
      have hexpr : (fun n ↦ (pc.discPicardKernel N)^[n + 1] D u w) =
          fun n ↦ ∑ m ∈ gridArc N u w,
            (v w * (pc.discPicardKernel N)^[n] D u m +
              v w * (pc.discPicardKernel N)^[n] D w m) := by
        ext n; rw [Function.iterate_succ_apply', discPicardKernel_def]
        change v w * ∑ m ∈ gridArc N u w, _ = _
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexpr]; simpa using tendsto_sum_finset (gridArc N u w) (g := fun _ ↦ 0) fun m hm ↦ by
        obtain ⟨hmN, hm_cw⟩ := (mem_gridArc_iff_cwSteps hu hw).mp hm
        rw [hcw] at hm_cw
        have ht1 : Tendsto (fun n ↦ v w * (pc.discPicardKernel N)^[n] D u m) atTop (𝓝 0) := by
          simpa using
            (ih (cwSteps N u m) hm_cw (lt_trans hm_cw hdN) u hu m hmN rfl).const_mul (v w)
        have ht2 : Tendsto (fun n ↦ v w * (pc.discPicardKernel N)^[n] D w m) atTop (𝓝 0) :=
          squeeze_zero (fun n ↦ mul_nonneg (hv_nonneg w hw) (hD_nn n w hw m hmN))
            (fun n ↦ le_trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
              (fun k hk ↦ hD_nn n w hw k (Finset.mem_range.mp hk)) (Finset.mem_range.mpr hmN))
              (hv_nonneg w hw)) (Finset.single_le_sum (fun k hk ↦ mul_nonneg
              (hv_nonneg k (Finset.mem_range.mp hk)) (Finset.sum_nonneg fun l hl ↦
                hD_nn n k (Finset.mem_range.mp hk) l (Finset.mem_range.mp hl)))
              (Finset.mem_range.mpr hw))) hΦ_tendsto
        simpa using ht1.add ht2

/-- Full-strength convergence of the discrete step differences in `gridSupNorm` to zero whenever
`pc.piRiemannSum N ≤ 1 / pc.rho` (including the boundary case `pc.piRiemannSum N = 1 / pc.rho`). -/
theorem tendsto_gridSupNorm_discPicardIter_sub (pc : PollingCircle) {N : ℕ} (hN : 0 < N)
    (hreg : pc.piRiemannSum N ≤ 1 / pc.rho) (b : ℝ → ℝ → ℝ) (g₀ : ℕ → ℕ → ℝ) :
    Tendsto (fun n ↦ gridSupNorm N
      (fun i j ↦ pc.discPicardIter N b g₀ (n + 1) i j - pc.discPicardIter N b g₀ n i j))
      atTop (𝓝 0) := by
  let d₀ : ℕ → ℕ → ℝ := fun i j ↦ pc.discPicardIter N b g₀ 1 i j - g₀ i j
  rw [Metric.tendsto_atTop]; intro ε hε
  have hall : ∀ᶠ n in atTop, ∀ p ∈ Finset.range N ×ˢ Finset.range N,
      |(pc.discPicardKernel N)^[n] d₀ p.1 p.2| ≤ ε / 2 :=
    (Filter.eventually_all_finset (Finset.range N ×ˢ Finset.range N)).mpr fun ⟨i, j⟩ hp ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      have ht := (pc.tendsto_discPicardKernel_iter_zero hN hreg d₀ hp.1 hp.2).abs
      rw [abs_zero] at ht
      exact (ht.eventually (gt_mem_nhds (half_pos hε))).mono fun _ hn ↦ hn.le
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hall
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hstep := pc.discPicardIter_step_diff_eq_iterate N b g₀ 0 n
  simp only [Nat.zero_add, discPicardIter_zero] at hstep
  have hle : gridSupNorm N
      (fun i j ↦ pc.discPicardIter N b g₀ (n + 1) i j - pc.discPicardIter N b g₀ n i j) ≤
      ε / 2 := by
    rw [hstep, gridSupNorm_le_iff hN]; intro i hi j hj
    exact hN₀ n hn (i, j)
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gridSupNorm_nonneg N _)]; linarith

/-- Full-strength convergence of the numerical Picard algorithm: whenever `0 < N` and
`pc.piRiemannSum N ≤ 1 / pc.rho` (including equality), for any stopping tolerance `δ > 0`, some
iterate `n ≥ 1` satisfies `gridSupNorm N (g_n - g_{n-1}) ≤ δ`. -/
theorem exists_discPicardIter_stopping (pc : PollingCircle) {N : ℕ} (hN : 0 < N)
    (hreg : pc.piRiemannSum N ≤ 1 / pc.rho) {δ : ℝ} (hδ : 0 < δ)
    (b : ℝ → ℝ → ℝ) (g₀ : ℕ → ℕ → ℝ) :
    ∃ n ≥ 1, gridSupNorm N
      (fun i j ↦ pc.discPicardIter N b g₀ n i j - pc.discPicardIter N b g₀ (n - 1) i j) ≤ δ := by
  obtain ⟨m, hm⟩ :=
    ((pc.tendsto_gridSupNorm_discPicardIter_sub hN hreg b g₀).eventually (gt_mem_nhds hδ)).exists
  exact ⟨m + 1, Nat.le_add_left 1 m, hm.le⟩

/-! ### Periodic Shift Averaging of the Left-Riemann Density Sum -/

private lemma shift_gridPoint_mem_Icc {N m : ℕ} (hm : m < N) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (1 / (N : ℝ))) :
    (m : ℝ) / (N : ℝ) + s ∈ Set.Icc (0 : ℝ) 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le m) hm)
  have hm1 : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hm
  refine ⟨add_nonneg (by positivity) hs.1, ?_⟩
  calc (m : ℝ) / (N : ℝ) + s ≤ ((m : ℝ) + 1) / (N : ℝ) := by
        linarith [hs.2,
          show (m : ℝ) / (N : ℝ) + 1 / (N : ℝ) = ((m : ℝ) + 1) / (N : ℝ) by ring]
    _ ≤ 1 := (div_le_one hNpos).mpr hm1

private lemma pi_intervalIntegrable_subinterval (pc : PollingCircle) {N m : ℕ} (hm : m < N) :
    IntervalIntegrable pc.pi volume ((m : ℝ) / (N : ℝ)) (((m + 1 : ℕ) : ℝ) / (N : ℝ)) :=
  pc.pi_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc
    (by rw [Set.uIcc_of_le zero_le_one]; exact gridPoint_mem_Icc hm.le)
    (by rw [Set.uIcc_of_le zero_le_one]; exact gridPoint_mem_Icc hm))

/-- Integrating the periodically shifted left-Riemann density sum over shifts
`s ∈ [0, 1 / N]` yields `1 / N`, so its average over `[0, 1 / N]` equals `1`. -/
theorem integral_shift_riemannSum (pc : PollingCircle) {N : ℕ} (hN : 0 < N) :
    ∫ s in (0 : ℝ)..(1 / (N : ℝ)),
      ((1 / (N : ℝ)) * ∑ m ∈ Finset.range N,
        pc.pi (if (m : ℝ) / (N : ℝ) + s ≤ 1 then (m : ℝ) / (N : ℝ) + s
          else (m : ℝ) / (N : ℝ) + s - 1)) = 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcongr : EqOn
      (fun s ↦ (1 / (N : ℝ)) * ∑ m ∈ Finset.range N,
        pc.pi (if (m : ℝ) / (N : ℝ) + s ≤ 1 then (m : ℝ) / (N : ℝ) + s
          else (m : ℝ) / (N : ℝ) + s - 1))
      (fun s ↦ (1 / (N : ℝ)) * ∑ m ∈ Finset.range N, pc.pi ((m : ℝ) / (N : ℝ) + s))
      (Set.uIcc (0 : ℝ) (1 / (N : ℝ))) := by
    rw [Set.uIcc_of_le (by positivity)]; intro s hs; simp only; congr 1
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦
        absurd (shift_gridPoint_mem_Icc (Finset.mem_range.mp hm) hs).2 h]
  have hint : ∀ m ∈ Finset.range N,
      IntervalIntegrable (fun s ↦ pc.pi ((m : ℝ) / (N : ℝ) + s)) volume 0 (1 / (N : ℝ)) := by
    intro m hm
    have hc := (pc.pi_intervalIntegrable_subinterval (Finset.mem_range.mp hm)).comp_add_left
      ((m : ℝ) / (N : ℝ))
    rwa [sub_self, show ((m + 1 : ℕ) : ℝ) / (N : ℝ) - (m : ℝ) / (N : ℝ) = 1 / (N : ℝ) by
      push_cast; field_simp [hNpos.ne']; ring] at hc
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral_finset_sum (Finset.range N) hint]
  have hshift : ∀ m ∈ Finset.range N,
      (∫ s in (0 : ℝ)..(1 / (N : ℝ)), pc.pi ((m : ℝ) / (N : ℝ) + s)) =
        ∫ x in ((m : ℝ) / (N : ℝ))..(((m + 1 : ℕ) : ℝ) / (N : ℝ)), pc.pi x := fun m _ ↦ by
    rw [intervalIntegral.integral_comp_add_left, add_zero]; congr 1; push_cast
    field_simp [hNpos.ne']
  have hadj : ∀ m < N,
      IntervalIntegrable pc.pi volume ((m : ℝ) / (N : ℝ)) (((m + 1 : ℕ) : ℝ) / (N : ℝ)) :=
    fun _ hm ↦ pc.pi_intervalIntegrable_subinterval hm
  rw [Finset.sum_congr rfl hshift, intervalIntegral.sum_integral_adjacent_intervals hadj]
  simpa [hNpos.ne'] using congr_arg ((1 / (N : ℝ)) * ·) pc.hpi_int

/-- For every `PollingCircle` and grid size `0 < N`, there exists a periodic shift
`s ∈ [0, 1 / N)` under which the left-Riemann average of `pc.pi` is at most `1 < 1 / pc.rho`,
satisfying the strict regularity condition of the numerical algorithm. -/
theorem exists_shift_riemannSum_le_one (pc : PollingCircle) {N : ℕ} (hN : 0 < N) :
    ∃ s ∈ Set.Ico (0 : ℝ) (1 / (N : ℝ)),
      (1 / (N : ℝ)) * (∑ m ∈ Finset.range N,
          pc.pi (if (m : ℝ) / (N : ℝ) + s ≤ 1 then (m : ℝ) / (N : ℝ) + s
            else (m : ℝ) / (N : ℝ) + s - 1)) ≤ 1 ∧
        1 < 1 / pc.rho := by
  have h1_lt : 1 < 1 / pc.rho := (one_lt_div pc.rho_pos).mpr pc.rho_lt_one
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1N_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hNpos
  let R : ℝ → ℝ := fun s ↦ (1 / (N : ℝ)) * ∑ m ∈ Finset.range N,
    pc.pi (if (m : ℝ) / (N : ℝ) + s ≤ 1 then (m : ℝ) / (N : ℝ) + s
      else (m : ℝ) / (N : ℝ) + s - 1)
  by_contra! hgt
  have hgt_all : ∀ s ∈ Set.Ico (0 : ℝ) (1 / (N : ℝ)), 1 < R s := fun s hs ↦ by
    by_contra! hle; linarith [hgt s hs hle]
  obtain ⟨M, _, hM⟩ := pc.abs_pi_bdd
  have hR_meas : Measurable R := measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
    pc.hpi_meas.comp (Measurable.ite
      (measurableSet_le (measurable_const.add measurable_id) measurable_const)
      (measurable_const.add measurable_id)
      ((measurable_const.add measurable_id).sub measurable_const)))
  have hR_bdd : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / (N : ℝ)), ‖R s‖ ≤ M := fun s hs ↦ by
    have hs_cc : s ∈ Set.Icc (0 : ℝ) (1 / (N : ℝ)) := ⟨hs.1.le, hs.2⟩
    have hR_nn : 0 ≤ R s := mul_nonneg (by positivity) (Finset.sum_nonneg fun m hm ↦ by
      have hmem := shift_gridPoint_mem_Icc (Finset.mem_range.mp hm) hs_cc
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem.2 h]; exact pc.hpi_nonneg _ hmem)
    rw [Real.norm_of_nonneg hR_nn]
    calc R s ≤ (1 / (N : ℝ)) * ∑ _m ∈ Finset.range N, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦ by
            have hmem := shift_gridPoint_mem_Icc (Finset.mem_range.mp hm) hs_cc
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem.2 h]
            exact le_trans (le_abs_self _) (hM _ hmem)) (by positivity)
      _ = M := by simp [hNpos.ne']
  have hR_int : IntervalIntegrable R volume 0 (1 / (N : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h1N_pos.le).mpr ⟨hR_meas.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded ((ae_restrict_mem measurableSet_Ioc).mono hR_bdd)⟩
  have hint_sub : ∫ s in (0 : ℝ)..(1 / (N : ℝ)), (R s - 1) = 0 := by
    rw [intervalIntegral.integral_sub hR_int intervalIntegrable_const,
      pc.integral_shift_riemannSum hN, intervalIntegral.integral_const]; simp
  let μ := volume.restrict (Set.Ioc (0 : ℝ) (1 / (N : ℝ)))
  have hg_int : Integrable (fun s ↦ R s - 1) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h1N_pos.le).mp
      (hR_int.sub intervalIntegrable_const)
  have hg_nn : 0 ≤ᵐ[μ] (fun s ↦ R s - 1) := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    refine (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1 / (N : ℝ))).mp
      (Filter.Eventually.of_forall fun s hs hs_oc ↦ ?_)
    have hs_oo : s ∈ Set.Ioo (0 : ℝ) (1 / (N : ℝ)) := hs.mpr hs_oc
    rw [Pi.zero_apply]; linarith [hgt_all s ⟨hs_oo.1.le, hs_oo.2⟩]
  have hsupp_pos : 0 < μ (Function.support (fun s ↦ R s - 1)) := by
    have hsub : Set.Ioo (0 : ℝ) (1 / (N : ℝ)) ⊆ Function.support (fun s ↦ R s - 1) :=
      fun s hs ↦ Function.mem_support.mpr (by linarith [hgt_all s ⟨hs.1.le, hs.2⟩])
    calc 0 < volume (Set.Ioo (0 : ℝ) (1 / (N : ℝ))) := by
          rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
      _ = μ (Set.Ioo (0 : ℝ) (1 / (N : ℝ))) := by
          rw [Measure.restrict_apply measurableSet_Ioo,
            Set.inter_eq_left.mpr Set.Ioo_subset_Ioc_self]
      _ ≤ μ (Function.support (fun s ↦ R s - 1)) := measure_mono hsub
  have hpos : 0 < ∫ s, (R s - 1) ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae hg_nn hg_int).mpr hsupp_pos
  rw [← intervalIntegral.integral_of_le h1N_pos.le, hint_sub] at hpos
  exact lt_irrefl 0 hpos

/-! ### Discrete Fixed Point `\hat{g}^*` and Stopping-Error Bound -/

/-- Canonical discrete fixed point $\hat{g}^*$ of the numerical Picard iteration, defined via the
telescoping series starting from the zero grid function. -/
def discPicardLimit (pc : PollingCircle) (N : ℕ) (b : ℝ → ℝ → ℝ) (i j : ℕ) : ℝ :=
  ∑' k : ℕ, (pc.discPicardIter N b (fun _ _ ↦ 0) (k + 1) i j -
    pc.discPicardIter N b (fun _ _ ↦ 0) k i j)

/-- Definitional formula for `PollingCircle.discPicardLimit`. -/
theorem discPicardLimit_def (pc : PollingCircle) (N : ℕ) (b : ℝ → ℝ → ℝ) (i j : ℕ) :
    pc.discPicardLimit N b i j = ∑' k : ℕ, (pc.discPicardIter N b (fun _ _ ↦ 0) (k + 1) i j -
      pc.discPicardIter N b (fun _ _ ↦ 0) k i j) := (rfl)

private lemma summable_discPicardIter_diff (pc : PollingCircle) {N : ℕ}
    (hreg : pc.piRiemannSum N < 1 / pc.rho) (b : ℝ → ℝ → ℝ) (g₀ : ℕ → ℕ → ℝ)
    {i j : ℕ} (hi : i < N) (hj : j < N) :
    Summable (fun k : ℕ ↦
      pc.discPicardIter N b g₀ (k + 1) i j - pc.discPicardIter N b g₀ k i j) := by
  let r := pc.rho * pc.piRiemannSum N
  have hr0 : 0 ≤ r := mul_nonneg pc.rho_pos.le (pc.piRiemannSum_nonneg N)
  have hr1 : r < 1 := (lt_div_iff₀' pc.rho_pos).mp hreg
  refine (summable_nat_add_iff 1).mp ?_
  let C := 4 * pc.rho * pc.pi ((j : ℝ) / (N : ℝ)) *
    gridSupNorm N (fun u v ↦ pc.discPicardIter N b g₀ 1 u v - g₀ u v)
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left C) fun m ↦ ?_
  rw [Real.norm_eq_abs]
  have hstep := pc.abs_discPicardIter_sub_le (le_refl 1) (by omega : 1 < m + 1 + 1) b g₀ hi hj
  rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, Nat.sub_self,
    discPicardIter_zero] at hstep
  exact le_trans hstep (le_of_eq (by dsimp only [C, r]; ring))

/-- Under strict regularity `pc.piRiemannSum N < 1 / pc.rho`, for every initial guess `g₀` and
every grid point `(i, j)` with `i < N`, `j < N`, `pc.discPicardIter N b g₀ n i j` converges to
`pc.discPicardLimit N b i j`. -/
theorem tendsto_discPicardIter (pc : PollingCircle) {N : ℕ}
    (hreg : pc.piRiemannSum N < 1 / pc.rho) (b : ℝ → ℝ → ℝ) (g₀ : ℕ → ℕ → ℝ)
    {i j : ℕ} (hi : i < N) (hj : j < N) :
    Tendsto (fun n ↦ pc.discPicardIter N b g₀ n i j) atTop
      (𝓝 (pc.discPicardLimit N b i j)) := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le i) hi
  have ht0 : Tendsto (fun n ↦ pc.discPicardIter N b (fun _ _ ↦ 0) n i j) atTop
      (𝓝 (pc.discPicardLimit N b i j)) := by
    have hsum :=
      (pc.summable_discPicardIter_diff hreg b (fun _ _ ↦ 0) hi hj).hasSum.tendsto_sum_nat
    rw [← discPicardLimit_def] at hsum
    exact hsum.congr fun n ↦ by
      rw [Finset.sum_range_sub (fun k ↦ pc.discPicardIter N b (fun _ _ ↦ 0) k i j)]; simp
  have htdiff : Tendsto (fun n ↦ pc.discPicardIter N b g₀ n i j -
      pc.discPicardIter N b (fun _ _ ↦ 0) n i j) atTop (𝓝 0) := by
    have heq : (fun n ↦ pc.discPicardIter N b g₀ n i j -
        pc.discPicardIter N b (fun _ _ ↦ 0) n i j) =
        fun n ↦ (pc.discPicardKernel N)^[n] g₀ i j :=
      funext fun n ↦ by
        simpa using congr_fun₂ (pc.discPicardIter_sub_eq_iterate N b g₀ (fun _ _ ↦ 0) n) i j
    exact heq ▸ pc.tendsto_discPicardKernel_iter_zero hN hreg.le g₀ hi hj
  simpa using ht0.add htdiff

/-- Under `pc.piRiemannSum N < 1 / pc.rho`, `pc.discPicardLimit N b` solves the discrete integral
equation `IsDiscPicardSolution`. -/
theorem isDiscPicardSolution_discPicardLimit (pc : PollingCircle) {N : ℕ}
    (hreg : pc.piRiemannSum N < 1 / pc.rho) (b : ℝ → ℝ → ℝ) :
    pc.IsDiscPicardSolution N b (pc.discPicardLimit N b) := by
  intro i hi j hj
  let g_iter := pc.discPicardIter N b (fun _ _ ↦ 0)
  have h_lhs : Tendsto (fun n ↦ g_iter (n + 1) i j) atTop (𝓝 (pc.discPicardLimit N b i j)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (pc.tendsto_discPicardIter hreg b (fun _ _ ↦ 0) hi hj)
  have h_rhs : Tendsto (fun n ↦ pc.discPicardStep N b (g_iter n) i j) atTop
      (𝓝 (pc.discPicardStep N b (pc.discPicardLimit N b) i j)) := by
    simp only [discPicardStep_def, discPicardKernel_def]
    refine (Tendsto.const_mul _ (tendsto_sum_finset (gridArc N i j) fun m hm ↦ ?_)).add
      tendsto_const_nhds
    have hmN : m < N := Finset.mem_range.mp (gridArc_subset_range hj.le hm)
    exact (pc.tendsto_discPicardIter hreg b (fun _ _ ↦ 0) hi hmN).add
      (pc.tendsto_discPicardIter hreg b (fun _ _ ↦ 0) hj hmN)
  exact tendsto_nhds_unique h_lhs h_rhs

/-- Uniqueness of solutions to `IsDiscPicardSolution` on `{0, ..., N - 1}^2` under the
full-strength condition `pc.piRiemannSum N ≤ 1 / pc.rho` (including equality). -/
theorem isDiscPicardSolution_unique (pc : PollingCircle) {N : ℕ}
    (hreg : pc.piRiemannSum N ≤ 1 / pc.rho) {b : ℝ → ℝ → ℝ} {g₁ g₂ : ℕ → ℕ → ℝ}
    (hg₁ : pc.IsDiscPicardSolution N b g₁) (hg₂ : pc.IsDiscPicardSolution N b g₂)
    {i j : ℕ} (hi : i < N) (hj : j < N) :
    g₁ i j = g₂ i j := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le i) hi
  let d : ℕ → ℕ → ℝ := fun u v ↦ g₁ u v - g₂ u v
  have hd_fix : ∀ n, ∀ u < N, ∀ w < N, (pc.discPicardKernel N)^[n] d u w = d u w := by
    intro n; induction n with
    | zero => intro _ _ _ _; rfl
    | succ n ih =>
      intro u hu w hw; rw [Function.iterate_succ_apply', discPicardKernel_def]
      have hsum : ∑ m ∈ gridArc N u w,
            ((pc.discPicardKernel N)^[n] d u m + (pc.discPicardKernel N)^[n] d w m) =
          ∑ m ∈ gridArc N u w, (d u m + d w m) :=
        Finset.sum_congr rfl fun m hm ↦ by
          have hmN : m < N := Finset.mem_range.mp (gridArc_subset_range hw.le hm)
          rw [ih u hu m hmN, ih w hw m hmN]
      rw [hsum, ← discPicardKernel_def]
      have hstep := congr_fun₂ (pc.discPicardStep_sub_eq_kernel N b g₁ g₂) u w
      dsimp [d] at hstep ⊢; rw [← hstep, ← hg₁ u hu w hw, ← hg₂ u hu w hw]
  have hconst : Tendsto (fun n ↦ (pc.discPicardKernel N)^[n] d i j) atTop (𝓝 (d i j)) := by
    simp [hd_fix _ i hi j hj]
  exact sub_eq_zero.mp
    (tendsto_nhds_unique hconst (pc.tendsto_discPicardKernel_iter_zero hN hreg d hi hj))

/-- Under strict regularity `pc.piRiemannSum N < 1 / pc.rho`, any discrete fixed-point solution
agrees with `pc.discPicardLimit N b` on `{0, ..., N - 1}^2`. -/
theorem eq_discPicardLimit_of_isDiscPicardSolution (pc : PollingCircle) {N : ℕ}
    (hreg : pc.piRiemannSum N < 1 / pc.rho) {b : ℝ → ℝ → ℝ} {g : ℕ → ℕ → ℝ}
    (hg : pc.IsDiscPicardSolution N b g) {i j : ℕ} (hi : i < N) (hj : j < N) :
    g i j = pc.discPicardLimit N b i j :=
  pc.isDiscPicardSolution_unique hreg.le hg (pc.isDiscPicardSolution_discPicardLimit hreg b) hi hj

/-- A posteriori stopping-error bound between the discrete fixed point `pc.discPicardLimit N b`
and an iterate `g_n` (`n ≥ 1`) satisfying the stopping criterion
`gridSupNorm N (g_n - g_{n-1}) ≤ δ` under strict regularity `pc.piRiemannSum N < 1 / pc.rho`. -/
theorem abs_discPicardLimit_sub_discPicardIter_le (pc : PollingCircle) {N n : ℕ}
    (hreg : pc.piRiemannSum N < 1 / pc.rho) {δ : ℝ} (hδ : 0 ≤ δ) (hn : 1 ≤ n)
    {b : ℝ → ℝ → ℝ} {g₀ : ℕ → ℕ → ℝ}
    (hstop : gridSupNorm N
      (fun u v ↦ pc.discPicardIter N b g₀ n u v - pc.discPicardIter N b g₀ (n - 1) u v) ≤ δ)
    {i j : ℕ} (hi : i < N) (hj : j < N) :
    |pc.discPicardLimit N b i j - pc.discPicardIter N b g₀ n i j| ≤
      4 * pc.rho * pc.pi ((j : ℝ) / (N : ℝ)) * δ / (1 - pc.rho * pc.piRiemannSum N) := by
  let r := pc.rho * pc.piRiemannSum N
  have hr0 : 0 ≤ r := mul_nonneg pc.rho_pos.le (pc.piRiemannSum_nonneg N)
  have h1r : 0 < 1 - r := sub_pos.mpr ((lt_div_iff₀' pc.rho_pos).mp hreg)
  let C := 4 * pc.rho * pc.pi ((j : ℝ) / (N : ℝ)) * δ
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) pc.rho_pos.le)
    (pc.pi_gridPoint_nonneg hj.le)) hδ
  have hfin : ∀ M : ℕ,
      |pc.discPicardIter N b g₀ (M + n) i j - pc.discPicardIter N b g₀ n i j| ≤ C / (1 - r) := by
    intro M
    have htele : pc.discPicardIter N b g₀ (M + n) i j - pc.discPicardIter N b g₀ n i j =
        ∑ k ∈ Finset.range M, (pc.discPicardIter N b g₀ (k + 1 + n) i j -
          pc.discPicardIter N b g₀ (k + n) i j) := by
      simpa using (Finset.sum_range_sub (fun k ↦ pc.discPicardIter N b g₀ (k + n) i j) M).symm
    have hgeom : ∑ k ∈ Finset.range M, r ^ k ≤ 1 / (1 - r) := by
      rw [le_div_iff₀ h1r, geom_sum_mul_neg]; linarith [pow_nonneg hr0 M]
    calc |pc.discPicardIter N b g₀ (M + n) i j - pc.discPicardIter N b g₀ n i j|
        ≤ ∑ k ∈ Finset.range M, C * r ^ k := by
          rw [htele]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ ↦ ?_)
          have hstep := pc.abs_discPicardIter_sub_le hn (by omega : n < k + 1 + n) b g₀ hi hj
          rw [show k + 1 + n - 1 = k + n by omega, show k + 1 + n - n - 1 = k by omega] at hstep
          have hcoef : 0 ≤ 4 * pc.rho * pc.pi ((j : ℝ) / (N : ℝ)) * r ^ k :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) pc.rho_pos.le)
              (pc.pi_gridPoint_nonneg hj.le)) (pow_nonneg hr0 k)
          exact le_trans (le_trans hstep (mul_le_mul_of_nonneg_left hstop hcoef))
            (le_of_eq (by dsimp [C]; ring))
      _ ≤ C / (1 - r) := by
          rw [← Finset.mul_sum, ← mul_one_div]; exact mul_le_mul_of_nonneg_left hgeom hC
  have ht := (((tendsto_add_atTop_iff_nat n).mpr
    (pc.tendsto_discPicardIter hreg b g₀ hi hj)).sub_const
      (pc.discPicardIter N b g₀ n i j)).abs
  exact le_of_tendsto' ht hfin

end DiscretePicard

end PollingCircle

end Papers.arxiv_2503_04448
