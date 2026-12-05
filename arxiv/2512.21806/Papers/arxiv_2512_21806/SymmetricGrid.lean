module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas P. Wiens, "Minimum Variance Designs
   With Constrained Maximum Bias", arXiv:2512.21806 (v6), https://arxiv.org/abs/2512.21806.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21806.FiniteDesignSpace

/-!
# Symmetric Grid in $[-1, 1]$ and Orthonormal Straight-Line Basis

This module formalizes the symmetric $N$-point design space in $[-1, 1]$ and its orthonormalized
straight-line regression basis $\boldsymbol{Q}_{N \times 2}$ from Section 4
(`\label{section: examples}`, lines 489–495) of Douglas P. Wiens, *Minimum Variance Designs With
Constrained Maximum Bias* (`arXiv:2512.21806v6`).

## Main declarations

* `Papers.«arxiv-2512.21806».revFin`: Index reflection $i \mapsto N - 1 - i$ on `Fin N`.
* `Papers.«arxiv-2512.21806».symGridPoint`,
  `Papers.«arxiv-2512.21806».symGridNormSq`: Symmetric grid points
  $x_i = -1 + 2i/(N-1) = -x_{N-1-i}$ ($i = 0, \dots, N-1$) in $[-1, 1]$ and squared Euclidean
  norm $\|\boldsymbol{x}\|^2$.
* `Papers.«arxiv-2512.21806».straightLineQ`,
  `Papers.«arxiv-2512.21806».straightLineF`: Orthonormal basis matrix
  $\boldsymbol{Q}_{N\times 2} = (\boldsymbol{1}_N/\sqrt{N} \mid \boldsymbol{x}/\|\boldsymbol{x}\|)$
  and straight-line regression basis functions.
* `Papers.«arxiv-2512.21806».exists_unitMisspec_straightLine`: Explicit unit-norm quadratic
  misspecification vector orthogonal to the straight-line model for $N \ge 3$.

## Source correspondence

From `boundedloss.tex` (`arXiv:2512.21806v6`):

* `\label{section: examples}` (lines 489–495): `symGridPoint`, `symGridNormSq`,
  `straightLineQ`, `straightLineQ_transpose_mul_self`.
-/

public section

open scoped BigOperators Matrix
open MeasureTheory

namespace Papers.arxiv_2512_21806

section SymmetricGrid

/-- Index reflection $i \mapsto N - 1 - i$ on `Fin N`. -/
@[expose] def revFin {N : ℕ} (i : Fin N) : Fin N :=
  ⟨N - 1 - i.1, by omega⟩

theorem revFin_def {N : ℕ} (i : Fin N) : revFin i = ⟨N - 1 - i.1, by omega⟩ := rfl

theorem revFin_involutive {N : ℕ} (i : Fin N) : revFin (revFin i) = i := by
  ext; dsimp [revFin]; omega

theorem revFin_bijective (N : ℕ) : Function.Bijective (@revFin N) :=
  Function.Involutive.bijective revFin_involutive

/-- The symmetric grid points $x_i = -1 + 2i / (N - 1)$ ($i = 0, \dots, N-1$) in $[-1, 1]$
(`\label{section: examples}`, line 492). -/
@[expose] noncomputable def symGridPoint (N : ℕ) (i : Fin N) : ℝ :=
  -1 + 2 * (i.1 : ℝ) / ((N : ℝ) - 1)

theorem symGridPoint_def (N : ℕ) (i : Fin N) :
    symGridPoint N i = -1 + 2 * (i.1 : ℝ) / ((N : ℝ) - 1) := rfl

/-- The squared Euclidean norm $\|\boldsymbol{x}\|^2 = \sum_{i=0}^{N-1} x_i^2$ of the
symmetric grid vector. -/
@[expose] noncomputable def symGridNormSq (N : ℕ) : ℝ :=
  ∑ i : Fin N, symGridPoint N i ^ 2

theorem symGridNormSq_def (N : ℕ) :
    symGridNormSq N = ∑ i : Fin N, symGridPoint N i ^ 2 := rfl

theorem symGridPoint_rev {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    symGridPoint N (revFin i) = -symGridPoint N i := by
  dsimp [symGridPoint, revFin]
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hcast : ((N - 1 - i.1 : ℕ) : ℝ) = (N : ℝ) - 1 - (i.1 : ℝ) := by
    have hle : i.1 ≤ N - 1 := by omega
    rw [Nat.cast_sub hle, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [hcast]
  field_simp [hN1]
  ring

theorem sum_symGridPoint_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    ∑ i : Fin N, symGridPoint N i = 0 := by
  have hrev : ∑ i : Fin N, symGridPoint N (revFin i) = ∑ i : Fin N, symGridPoint N i :=
    Fintype.sum_bijective revFin (revFin_bijective N) _ _ fun _ ↦ rfl
  have hneg : ∑ i : Fin N, symGridPoint N (revFin i) = -∑ i : Fin N, symGridPoint N i := by
    simp_rw [symGridPoint_rev hN, Finset.sum_neg_distrib]
  linarith

theorem symGridPoint_zero {N : ℕ} (hN : 2 ≤ N) :
    symGridPoint N ⟨0, by omega⟩ = -1 := by
  dsimp [symGridPoint]
  norm_num

theorem symGridPoint_last {N : ℕ} (hN : 2 ≤ N) :
    symGridPoint N ⟨N - 1, by omega⟩ = 1 := by
  dsimp [symGridPoint]
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [hcast]
  field_simp [hN1]
  ring

theorem symGridPoint_mem_Icc {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    -1 ≤ symGridPoint N i ∧ symGridPoint N i ≤ 1 := by
  dsimp [symGridPoint]
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hi_nonneg : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
  have hi_le : (i.1 : ℝ) ≤ (N : ℝ) - 1 := by
    have h1 : (i.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.2
    linarith
  refine ⟨?_, ?_⟩
  · have hdiv : 0 ≤ 2 * (i.1 : ℝ) / ((N : ℝ) - 1) :=
      div_nonneg (mul_nonneg (by norm_num) hi_nonneg) hN1_pos.le
    linarith
  · have hdiv : 2 * (i.1 : ℝ) / ((N : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hN1_pos]
      linarith
    linarith

theorem symGridPoint_sq_le_one {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    symGridPoint N i ^ 2 ≤ 1 := by
  obtain ⟨hlo, hhi⟩ := symGridPoint_mem_Icc hN i
  nlinarith

theorem two_le_symGridNormSq {N : ℕ} (hN : 2 ≤ N) :
    2 ≤ symGridNormSq N := by
  dsimp [symGridNormSq]
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨N - 1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    dsimp [i0, i1] at this
    omega
  have hsub : ({i0, i1} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ ↦ sq_nonneg (symGridPoint N i))
  rw [Finset.sum_pair hne] at hle
  have h0 : symGridPoint N i0 ^ 2 = 1 := by rw [symGridPoint_zero hN]; norm_num
  have h1 : symGridPoint N i1 ^ 2 = 1 := by rw [symGridPoint_last hN]; norm_num
  linarith

theorem symGridNormSq_pos {N : ℕ} (hN : 2 ≤ N) : 0 < symGridNormSq N :=
  lt_of_lt_of_le (by norm_num) (two_le_symGridNormSq hN)

theorem symGridNormSq_le_nat {N : ℕ} (hN : 2 ≤ N) : symGridNormSq N ≤ (N : ℝ) := by
  dsimp [symGridNormSq]
  calc
    ∑ i : Fin N, symGridPoint N i ^ 2 ≤ ∑ _i : Fin N, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ symGridPoint_sq_le_one hN i
    _ = (N : ℝ) := by simp

end SymmetricGrid

section StraightLineMatrices

/-- The $N \times 2$ orthonormal basis matrix
$\boldsymbol{Q}_{N \times 2} = (\boldsymbol{1}_N / \sqrt{N} \mid
\boldsymbol{x} / \|\boldsymbol{x}\|)$
for straight-line regression on the symmetric grid (`\label{section: examples}`, lines 494–495). -/
@[expose] noncomputable def straightLineQ (N : ℕ) : Matrix (Fin N) (Fin 2) ℝ :=
  fun i j ↦ if j = 0 then (Real.sqrt (N : ℝ))⁻¹
    else symGridPoint N i / Real.sqrt (symGridNormSq N)

theorem straightLineQ_def (N : ℕ) :
    straightLineQ N = fun i j ↦ if j = 0 then (Real.sqrt (N : ℝ))⁻¹
      else symGridPoint N i / Real.sqrt (symGridNormSq N) := rfl

@[simp]
theorem straightLineQ_apply (N : ℕ) (i : Fin N) (j : Fin 2) :
    straightLineQ N i j = if j = 0 then (Real.sqrt (N : ℝ))⁻¹
      else symGridPoint N i / Real.sqrt (symGridNormSq N) := rfl

/-- The straight-line regression basis vector $\boldsymbol{f}(x_i) = \boldsymbol{Q}_{i,\cdot}$
(taking $\boldsymbol{C} = \boldsymbol{I}_2$). -/
@[expose] noncomputable def straightLineF (N : ℕ) (i : Fin N) (j : Fin 2) : ℝ :=
  straightLineQ N i j

theorem straightLineF_def (N : ℕ) (i : Fin N) (j : Fin 2) :
    straightLineF N i j = straightLineQ N i j := rfl

@[simp]
theorem straightLineF_apply (N : ℕ) (i : Fin N) (j : Fin 2) :
    straightLineF N i j = straightLineQ N i j := rfl

theorem straightLineQ_transpose_mul_self {N : ℕ} (hN : 2 ≤ N) :
    (straightLineQ N)ᵀ * straightLineQ N = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hx_pos : 0 < symGridNormSq N := symGridNormSq_pos hN
  ext j k
  fin_cases j <;> fin_cases k
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, straightLineQ, Fin.zero_eta,
      ↓reduceIte, Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← mul_inv, Real.mul_self_sqrt hN_pos.le, mul_inv_cancel₀ hN_pos.ne']
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, straightLineQ, Matrix.one_apply,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, ↓reduceIte]
    calc
      ∑ i : Fin N, (Real.sqrt (N : ℝ))⁻¹ * (symGridPoint N i / Real.sqrt (symGridNormSq N)) =
          ((Real.sqrt (N : ℝ))⁻¹ / Real.sqrt (symGridNormSq N)) *
            ∑ i : Fin N, symGridPoint N i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by rw [sum_symGridPoint_eq_zero hN, mul_zero]
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, straightLineQ, Matrix.one_apply,
      Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte]
    calc
      ∑ i : Fin N, (symGridPoint N i / Real.sqrt (symGridNormSq N)) * (Real.sqrt (N : ℝ))⁻¹ =
          ((Real.sqrt (N : ℝ))⁻¹ / Real.sqrt (symGridNormSq N)) *
            ∑ i : Fin N, symGridPoint N i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by rw [sum_symGridPoint_eq_zero hN, mul_zero]
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, straightLineQ, Matrix.one_apply,
      Fin.mk_one, one_ne_zero, ↓reduceIte]
    calc
      ∑ i : Fin N, (symGridPoint N i / Real.sqrt (symGridNormSq N)) *
            (symGridPoint N i / Real.sqrt (symGridNormSq N)) =
          (∑ i : Fin N, symGridPoint N i ^ 2) /
            (Real.sqrt (symGridNormSq N) * Real.sqrt (symGridNormSq N)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = symGridNormSq N / symGridNormSq N := by
        rw [Real.mul_self_sqrt hx_pos.le, symGridNormSq]
      _ = 1 := div_self hx_pos.ne'

/-- For $N \ge 3$, the quadratic trend residual $x_i^2 - \|\boldsymbol{x}\|^2 / N$ normalized by
its Euclidean norm gives an explicit unit-norm misspecification vector orthogonal to the linear
model (`IsUnitMisspec`). -/
theorem exists_unitMisspec_straightLine {N : ℕ} (hN : 3 ≤ N) :
    ∃ ψ₀ : Fin N → ℝ, IsUnitMisspec Measure.count (straightLineF N) ψ₀ := by
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  let c : ℝ := symGridNormSq N / (N : ℝ)
  let r : Fin N → ℝ := fun i ↦ symGridPoint N i ^ 2 - c
  have hr_sum : ∑ i : Fin N, r i = 0 := by
    simp only [r, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, c, ← symGridNormSq_def]
    field_simp [hN_pos.ne']
    ring
  have hr_x : ∑ i : Fin N, r i * symGridPoint N i = 0 := by
    have hrev : ∑ i : Fin N, r (revFin i) * symGridPoint N (revFin i) =
        ∑ i : Fin N, r i * symGridPoint N i :=
      Fintype.sum_bijective revFin (revFin_bijective N) _ _ fun _ ↦ rfl
    have hneg : ∑ i : Fin N, r (revFin i) * symGridPoint N (revFin i) =
        -∑ i : Fin N, r i * symGridPoint N i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq : r (revFin i) = r i := by
        dsimp [r]
        rw [symGridPoint_rev hN2]
        ring
      rw [hsq, symGridPoint_rev hN2]
      ring
    linarith
  have hx_lt_N : symGridNormSq N < (N : ℝ) := by
    let i1 : Fin N := ⟨1, by omega⟩
    have hx1_lt : symGridPoint N i1 ^ 2 < 1 := by
      dsimp [symGridPoint, i1]
      have hN1_gt : (2 : ℝ) ≤ (N : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      have hpos : (0 : ℝ) < 2 * (1 : ℝ) / ((N : ℝ) - 1) := by positivity
      have hle1 : 2 * (1 : ℝ) / ((N : ℝ) - 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      nlinarith
    dsimp [symGridNormSq]
    calc
      ∑ i : Fin N, symGridPoint N i ^ 2 < ∑ _i : Fin N, (1 : ℝ) := by
        refine Finset.sum_lt_sum (fun i _ ↦ symGridPoint_sq_le_one hN2 i)
          ⟨i1, Finset.mem_univ i1, hx1_lt⟩
      _ = (N : ℝ) := by simp
  have hr0_ne : r ⟨0, by omega⟩ ≠ 0 := by
    dsimp [r, c]
    rw [symGridPoint_zero hN2]
    intro h
    have h1 : symGridNormSq N = (N : ℝ) := by
      have : (1 : ℝ) = symGridNormSq N / (N : ℝ) := by linarith
      rw [eq_div_iff hN_pos.ne'] at this
      linarith
    linarith
  have hr_norm_pos : 0 < ∑ i : Fin N, r i ^ 2 := by
    have hle := Finset.single_le_sum (fun i _ ↦ sq_nonneg (r i))
      (Finset.mem_univ (⟨0, by omega⟩ : Fin N))
    have hpos0 : 0 < r ⟨0, by omega⟩ ^ 2 := sq_pos_of_ne_zero hr0_ne
    linarith
  let α : ℝ := (Real.sqrt (∑ i : Fin N, r i ^ 2))⁻¹
  refine ⟨fun i ↦ α * r i, ?_⟩
  rw [isUnitMisspec_def]
  refine ⟨?_, ?_⟩
  · intro j
    rw [integral_count_fin]
    fin_cases j
    · simp only [straightLineF, straightLineQ, Fin.zero_eta, ↓reduceIte]
      calc
        ∑ i : Fin N, (Real.sqrt (N : ℝ))⁻¹ * (α * r i) =
            ((Real.sqrt (N : ℝ))⁻¹ * α) * ∑ i : Fin N, r i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by rw [hr_sum, mul_zero]
    · simp only [straightLineF, straightLineQ, Fin.mk_one, one_ne_zero, ↓reduceIte]
      calc
        ∑ i : Fin N, (symGridPoint N i / Real.sqrt (symGridNormSq N)) * (α * r i) =
            (α / Real.sqrt (symGridNormSq N)) * ∑ i : Fin N, r i * symGridPoint N i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by rw [hr_x, mul_zero]
  · rw [integral_count_fin]
    calc
      ∑ i : Fin N, (α * r i) ^ 2 = α ^ 2 * ∑ i : Fin N, r i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ((∑ i : Fin N, r i ^ 2)⁻¹) * ∑ i : Fin N, r i ^ 2 := by
        dsimp [α]
        rw [inv_pow, Real.sq_sqrt hr_norm_pos.le]
      _ = 1 := inv_mul_cancel₀ hr_norm_pos.ne'

end StraightLineMatrices

end Papers.arxiv_2512_21806
