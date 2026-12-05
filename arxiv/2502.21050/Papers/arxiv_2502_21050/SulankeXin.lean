module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Yingrui Zhang, "Hankel
   determinants for convolution powers of Motzkin numbers", arXiv:2502.21050,
   https://arxiv.org/abs/2502.21050. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_21050.Defs
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Sulanke–Xin's Quadratic Transformation $\tau$ (Section 2, Proposition 10)

This module formalizes Section 2 (`main.tex:344-377`) of Ying Wang and Yingrui Zhang,
*"Hankel determinants for convolution powers of Motzkin numbers"* (`arXiv:2502.21050v1`),
establishing Sulanke and Xin's quadratic transformation $\tau$ (Proposition 10,
`\label{xinu(0,i,ii)}`, `main.tex:359-377`, summarizing Propositions 4.1 and 4.2 of Sulanke–Xin,
*Adv. Appl. Math.* 40 (2008), 149–167) and the reusable $\tau$-chain reduction lemmas used in
Section 1 and Section 3.

## Proof architecture

Given $F(x) = x^d F_0(x)$ and $B(x) = u_L(x) - x^{d+2} G(x)$ satisfying $B(x) F_0(x) = 1$ with
$B(0) = F_0(0) = 1$ and $\deg(u_L) \le d + 1$, left-multiplying the $(d + 1 + m) \times (d + 1 + m)$
Hankel matrix of $F$ by the lower-triangular unipotent Toeplitz matrix $L_{d+1+m}(B)$ yields a
block-upper-triangular matrix on $\mathrm{Fin}(d + 1) \oplus \mathrm{Fin}(m)$:
* the top-left $(d + 1) \times (d + 1)$ block is the anti-diagonal reversal matrix $J_{d+1}$ of
  determinant $(-1)^{\binom{d+1}{2}}$;
* the bottom-left $m \times (d + 1)$ block is $0$;
* the bottom-right $m \times m$ block is $\mathrm{Hankel}_m(G) \cdot L_m(F_0)^T$.

Taking determinants yields $H_m(G) = (-1)^{\binom{d+1}{2}} H_{d+1+m}(F)$.

## Main declarations

* `Papers.«arxiv-2502.21050».antiDiagMatrix` and `Papers.«arxiv-2502.21050».det_antiDiagMatrix`
* `Papers.«arxiv-2502.21050».lowerToeplitzMatrix` and
  `Papers.«arxiv-2502.21050».det_lowerToeplitzMatrix`
* `Papers.«arxiv-2502.21050».hankelDet_tau_core`
* `Papers.«arxiv-2502.21050».prop10_part_i`
* `Papers.«arxiv-2502.21050».prop10_part_ii`
* `Papers.«arxiv-2502.21050».prop10_part_iii`
* `Papers.«arxiv-2502.21050».hankelDet_tau_step`
-/

public section

noncomputable section

namespace Papers.arxiv_2502_21050

open Matrix PowerSeries
open scoped BigOperators

/-! ### 1. Anti-Diagonal Reversal Matrix $J_k$ and Its Determinant -/

/-- The $k \times k$ anti-diagonal matrix $J_k$ with $(J_k)_{i, j} = 1$ when $i + j + 1 = k$
and $0$ otherwise. -/
def antiDiagMatrix (R : Type*) [CommRing R] (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j ↦ if i.1 + j.1 + 1 = k then 1 else 0

@[simp]
theorem antiDiagMatrix_apply (R : Type*) [CommRing R] (k : ℕ) (i j : Fin k) :
    antiDiagMatrix R k i j = if i.1 + j.1 + 1 = k then 1 else 0 := by
  rfl

private theorem submatrix_antiDiagMatrix_succ (R : Type*) [CommRing R] (k : ℕ) :
    (antiDiagMatrix R (k + 1)).submatrix Fin.succ (Fin.last k).succAbove =
      antiDiagMatrix R k := by
  ext i j
  simp only [Matrix.submatrix_apply, antiDiagMatrix_apply, Fin.val_succ,
    Fin.succAbove_last, Fin.val_castSucc]
  have h : (i.1 + 1 + j.1 + 1 = k + 1) ↔ (i.1 + j.1 + 1 = k) := by omega
  rw [if_congr h rfl rfl]

/-- The determinant of the $k \times k$ anti-diagonal matrix $J_k$ is $(-1)^{\binom{k}{2}}$. -/
theorem det_antiDiagMatrix (R : Type*) [CommRing R] :
    ∀ k : ℕ, (antiDiagMatrix R k).det = (-1 : R) ^ (k.choose 2)
  | 0 => by
    simp
  | k + 1 => by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last k)]
    · rw [submatrix_antiDiagMatrix_succ, det_antiDiagMatrix R k]
      simp only [antiDiagMatrix_apply, Fin.val_zero, zero_add, Fin.val_last, ↓reduceIte, mul_one]
      have hchoose : (k + 1).choose 2 = k + k.choose 2 := by
        simpa [add_comm] using Nat.choose_succ_succ' k 1
      rw [hchoose, pow_add, mul_comm]
    · intro j _ hj
      have hne : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
      simp [antiDiagMatrix_apply, hne]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim

/-! ### 2. Lower-Triangular Unipotent Toeplitz Matrices -/

/-- The $n \times n$ lower-triangular Toeplitz matrix associated with $B \in R⟦X⟧$, with $(i, k)$
entry $[x^{i-k}] B$ for $k \le i$ and $0$ for $k > i$. -/
def lowerToeplitzMatrix {R : Type*} [CommRing R] (n : ℕ) (B : R⟦X⟧) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k ↦ if k.1 ≤ i.1 then PowerSeries.coeff (i.1 - k.1) B else 0

@[simp]
theorem lowerToeplitzMatrix_apply {R : Type*} [CommRing R] (n : ℕ) (B : R⟦X⟧) (i k : Fin n) :
    lowerToeplitzMatrix n B i k =
      if k.1 ≤ i.1 then PowerSeries.coeff (i.1 - k.1) B else 0 := by
  rfl

private theorem blockTriangular_lowerToeplitzMatrix {R : Type*} [CommRing R] (n : ℕ) (B : R⟦X⟧) :
    Matrix.BlockTriangular (lowerToeplitzMatrix n B) OrderDual.toDual := by
  intro i k hik
  have hlt : i.1 < k.1 := hik
  have hnot : ¬ k.1 ≤ i.1 := not_le_of_gt hlt
  simp [hnot]

/-- If $B(0) = 1$, then $\det(L_n(B)) = 1$. -/
theorem det_lowerToeplitzMatrix {R : Type*} [CommRing R] (n : ℕ) {B : R⟦X⟧}
    (hB0 : PowerSeries.constantCoeff B = 1) :
    (lowerToeplitzMatrix n B).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (lowerToeplitzMatrix n B)
    (blockTriangular_lowerToeplitzMatrix n B)]
  refine Finset.prod_eq_one (fun i _ ↦ ?_)
  simp [PowerSeries.coeff_zero_eq_constantCoeff, hB0]

/-- If $B(0) = 1$, then $\det(L_n(B)^T) = 1$. -/
theorem det_transpose_lowerToeplitzMatrix {R : Type*} [CommRing R] (n : ℕ) {B : R⟦X⟧}
    (hB0 : PowerSeries.constantCoeff B = 1) :
    (lowerToeplitzMatrix n B)ᵀ.det = 1 := by
  rw [Matrix.det_transpose, det_lowerToeplitzMatrix n hB0]

/-! ### 3. Block-Triangular Reduction of `L * seriesHankelMatrix` -/

private theorem coeff_X_pow_add_mul {R : Type*} [CommRing R] (d k : ℕ) (f : R⟦X⟧) :
    PowerSeries.coeff (d + k) (PowerSeries.X ^ d * f) = PowerSeries.coeff k f := by
  rw [add_comm d k, PowerSeries.coeff_X_pow_mul]

private theorem lowerToeplitz_mul_hankel_eq_sum_range {R : Type*} [CommRing R]
    (N : ℕ) (B F : R⟦X⟧) (i l : Fin N) :
    (lowerToeplitzMatrix N B * seriesHankelMatrix N F) i l =
      ∑ r ∈ Finset.range (i.1 + 1),
        PowerSeries.coeff r B * PowerSeries.coeff (i.1 + l.1 - r) F := by
  rw [Matrix.mul_apply]
  let g : ℕ → R := fun k ↦
    if k ≤ i.1 then PowerSeries.coeff (i.1 - k) B * PowerSeries.coeff (k + l.1) F else 0
  have hfg :
      (∑ k : Fin N, lowerToeplitzMatrix N B i k * seriesHankelMatrix N F k l) =
        ∑ k : Fin N, g k.1 := by
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    dsimp [g]
    simp only [lowerToeplitzMatrix_apply, seriesHankelMatrix_apply]
    split_ifs <;> ring
  have hsplit :
      (∑ k : Fin N, g k.1) =
        ∑ k ∈ Finset.range (i.1 + 1),
          PowerSeries.coeff (i.1 - k) B * PowerSeries.coeff (k + l.1) F := by
    rw [Fin.sum_univ_eq_sum_range g N]
    have hle : i.1 + 1 ≤ N := i.2
    rw [← Finset.sum_range_add_sum_Ico _ hle]
    have hzero : ∑ k ∈ Finset.Ico (i.1 + 1) N, g k = 0 := by
      refine Finset.sum_eq_zero (fun k hk ↦ ?_)
      have hk' : i.1 + 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hnot : ¬ k ≤ i.1 := by omega
      dsimp [g]
      simp [hnot]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    have hk' : k ≤ i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp [g]
    simp [hk']
  rw [hfg, hsplit, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun r hr ↦ ?_)
  have hr' : r ≤ i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have h1 : i.1 + 1 - 1 - r = i.1 - r := by omega
  have h2 : i.1 - (i.1 - r) = r := by omega
  have h3 : (i.1 - r) + l.1 = i.1 + l.1 - r := by omega
  rw [h1, h2, h3]

private theorem coeff_mul_eq_sum_range_add {R : Type*} [CommRing R]
    (B F : R⟦X⟧) (a b : ℕ) :
    PowerSeries.coeff (a + b) (B * F) =
      (∑ r ∈ Finset.range (a + 1),
        PowerSeries.coeff r B * PowerSeries.coeff (a + b - r) F) +
      (∑ u ∈ Finset.range b,
        PowerSeries.coeff (a + 1 + u) B * PowerSeries.coeff (b - 1 - u) F) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun r s ↦ PowerSeries.coeff r B * PowerSeries.coeff s F) (a + b)]
  have heq : (a + b).succ = (a + 1) + b := by omega
  rw [heq, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl (fun u hu ↦ ?_)
  have hu' : u < b := Finset.mem_range.mp hu
  have hsub : a + b - (a + 1 + u) = b - 1 - u := by omega
  rw [hsub]

private theorem lowerToeplitz_mul_hankel_left_col {R : Type*} [CommRing R]
    {d m : ℕ} {B F F₀ : R⟦X⟧}
    (hBF : B * F = PowerSeries.X ^ d) (hF : F = PowerSeries.X ^ d * F₀)
    (i : Fin (d + 1 + m)) (l : Fin (d + 1)) :
    (lowerToeplitzMatrix (d + 1 + m) B * seriesHankelMatrix (d + 1 + m) F)
        i (Fin.castAdd m l) =
      if i.1 + l.1 + 1 = d + 1 then 1 else 0 := by
  rw [lowerToeplitz_mul_hankel_eq_sum_range]
  simp only [Fin.val_castAdd]
  have hsum := coeff_mul_eq_sum_range_add B F i.1 l.1
  have htail :
      ∑ u ∈ Finset.range l.1,
        PowerSeries.coeff (i.1 + 1 + u) B * PowerSeries.coeff (l.1 - 1 - u) F = 0 := by
    refine Finset.sum_eq_zero (fun u hu ↦ ?_)
    have hu' : u < l.1 := Finset.mem_range.mp hu
    have hlt : l.1 - 1 - u < d := by omega
    have hnot : ¬ d ≤ l.1 - 1 - u := not_le_of_gt hlt
    have hFcoeff : PowerSeries.coeff (l.1 - 1 - u) F = 0 := by
      rw [hF, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
    rw [hFcoeff, mul_zero]
  rw [htail, add_zero] at hsum
  rw [← hsum, hBF, PowerSeries.coeff_X_pow]
  have hiff : (i.1 + l.1 = d) ↔ (i.1 + l.1 + 1 = d + 1) := by omega
  exact if_congr hiff rfl rfl

private theorem lowerToeplitz_mul_hankel_bottom_right {R : Type*} [CommRing R]
    {d m : ℕ} {B F F₀ G : R⟦X⟧}
    (hBF : B * F = PowerSeries.X ^ d) (hF : F = PowerSeries.X ^ d * F₀)
    (hBG : ∀ k : ℕ, PowerSeries.coeff k G = -PowerSeries.coeff (d + 2 + k) B)
    (i' l' : Fin m) :
    (lowerToeplitzMatrix (d + 1 + m) B * seriesHankelMatrix (d + 1 + m) F)
        (Fin.natAdd (d + 1) i') (Fin.natAdd (d + 1) l') =
      (seriesHankelMatrix m G * (lowerToeplitzMatrix m F₀)ᵀ) i' l' := by
  rw [lowerToeplitz_mul_hankel_eq_sum_range]
  simp only [Fin.val_natAdd]
  have hsum := coeff_mul_eq_sum_range_add B F (d + 1 + i'.1) (d + 1 + l'.1)
  have hBF_zero : PowerSeries.coeff ((d + 1 + i'.1) + (d + 1 + l'.1)) (B * F) = 0 := by
    rw [hBF, PowerSeries.coeff_X_pow]
    have hne : (d + 1 + i'.1) + (d + 1 + l'.1) ≠ d := by omega
    simp [hne]
  rw [hBF_zero] at hsum
  have htail_split :
      (∑ u ∈ Finset.range (d + 1 + l'.1),
        PowerSeries.coeff (d + 1 + i'.1 + 1 + u) B *
          PowerSeries.coeff (d + 1 + l'.1 - 1 - u) F) =
      ∑ u ∈ Finset.range (l'.1 + 1),
        (-PowerSeries.coeff (i'.1 + u) G) * PowerSeries.coeff (l'.1 - u) F₀ := by
    have heq : d + 1 + l'.1 = (l'.1 + 1) + d := by omega
    rw [heq, Finset.sum_range_add]
    have hzero :
        ∑ v ∈ Finset.range d,
          PowerSeries.coeff (d + 1 + i'.1 + 1 + (l'.1 + 1 + v)) B *
            PowerSeries.coeff ((l'.1 + 1 + d) - 1 - (l'.1 + 1 + v)) F = 0 := by
      refine Finset.sum_eq_zero (fun v hv ↦ ?_)
      have hv' : v < d := Finset.mem_range.mp hv
      have hlt : (l'.1 + 1 + d) - 1 - (l'.1 + 1 + v) < d := by omega
      have hnot : ¬ d ≤ (l'.1 + 1 + d) - 1 - (l'.1 + 1 + v) := not_le_of_gt hlt
      have hF0 : PowerSeries.coeff ((l'.1 + 1 + d) - 1 - (l'.1 + 1 + v)) F = 0 := by
        rw [hF, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
      rw [hF0, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl (fun u hu ↦ ?_)
    have hu' : u ≤ l'.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    have hB_idx : d + 1 + i'.1 + 1 + u = d + 2 + (i'.1 + u) := by omega
    have hF_idx : (l'.1 + 1 + d) - 1 - u = d + (l'.1 - u) := by omega
    rw [hB_idx, hF_idx, hBG (i'.1 + u), neg_neg, hF, coeff_X_pow_add_mul]
  let g : ℕ → R := fun u ↦
    if u ≤ l'.1 then PowerSeries.coeff (i'.1 + u) G * PowerSeries.coeff (l'.1 - u) F₀ else 0
  have hRHS :
      (seriesHankelMatrix m G * (lowerToeplitzMatrix m F₀)ᵀ) i' l' =
        ∑ u ∈ Finset.range (l'.1 + 1),
          PowerSeries.coeff (i'.1 + u) G * PowerSeries.coeff (l'.1 - u) F₀ := by
    rw [Matrix.mul_apply]
    have hfg :
        (∑ u : Fin m, seriesHankelMatrix m G i' u * (lowerToeplitzMatrix m F₀)ᵀ u l') =
          ∑ u : Fin m, g u.1 := by
      refine Finset.sum_congr rfl (fun u _ ↦ ?_)
      dsimp [g]
      simp only [seriesHankelMatrix_apply, lowerToeplitzMatrix_apply]
      split_ifs <;> ring
    rw [hfg, Fin.sum_univ_eq_sum_range g m]
    have hle : l'.1 + 1 ≤ m := l'.2
    rw [← Finset.sum_range_add_sum_Ico _ hle]
    have hzero : ∑ u ∈ Finset.Ico (l'.1 + 1) m, g u = 0 := by
      refine Finset.sum_eq_zero (fun u hu ↦ ?_)
      have hu' : l'.1 + 1 ≤ u := (Finset.mem_Ico.mp hu).1
      have hnot : ¬ u ≤ l'.1 := by omega
      dsimp [g]
      simp [hnot]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl (fun u hu ↦ ?_)
    have hu' : u ≤ l'.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    dsimp [g]
    simp [hu']
  rw [hRHS]
  rw [htail_split] at hsum
  have hsum_neg :
      (∑ u ∈ Finset.range (l'.1 + 1),
        (-PowerSeries.coeff (i'.1 + u) G) * PowerSeries.coeff (l'.1 - u) F₀) =
      -(∑ u ∈ Finset.range (l'.1 + 1),
        PowerSeries.coeff (i'.1 + u) G * PowerSeries.coeff (l'.1 - u) F₀) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun u _ ↦ ?_)
    ring
  rw [hsum_neg] at hsum
  linear_combination -hsum

/-- Core block-determinant identity of Sulanke–Xin's quadratic transformation $\tau$:
if $F = X^d F_0$ and $B F_0 = 1$ with $B(0) = F_0(0) = 1$ and
$[x^k] G = -[x^{d+2+k}] B$ for all $k \ge 0$, then for every $m \in \mathbb{N}$,
$H_m(G) = (-1)^{\binom{d+1}{2}} H_{d+1+m}(F)$. -/
theorem hankelDet_tau_core {R : Type*} [CommRing R] {d : ℕ} (m : ℕ)
    {F F₀ B G : R⟦X⟧}
    (hF : F = PowerSeries.X ^ d * F₀)
    (hBF₀ : B * F₀ = 1)
    (hB0 : PowerSeries.constantCoeff B = 1)
    (hF₀0 : PowerSeries.constantCoeff F₀ = 1)
    (hBG : ∀ k : ℕ, PowerSeries.coeff k G = -PowerSeries.coeff (d + 2 + k) B) :
    hankelDet m G = (-1 : R) ^ ((d + 1).choose 2) * hankelDet (d + 1 + m) F := by
  have hBF : B * F = PowerSeries.X ^ d := by
    rw [hF]
    linear_combination PowerSeries.X ^ d * hBF₀
  have hdetA :
      (lowerToeplitzMatrix (d + 1 + m) B * seriesHankelMatrix (d + 1 + m) F).det =
        hankelDet (d + 1 + m) F := by
    rw [Matrix.det_mul, det_lowerToeplitzMatrix (d + 1 + m) hB0, one_mul, ← hankelDet_def]
  let A₁₂ : Matrix (Fin (d + 1)) (Fin m) R :=
    Matrix.of fun i j ↦
      (lowerToeplitzMatrix (d + 1 + m) B * seriesHankelMatrix (d + 1 + m) F)
        (Fin.castAdd m i) (Fin.natAdd (d + 1) j)
  have hblock :
      (lowerToeplitzMatrix (d + 1 + m) B * seriesHankelMatrix (d + 1 + m) F).submatrix
          finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks (antiDiagMatrix R (d + 1)) A₁₂ 0
          (seriesHankelMatrix m G * (lowerToeplitzMatrix m F₀)ᵀ) := by
    ext (i | i') (l | l')
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, Matrix.fromBlocks_apply₁₁,
        antiDiagMatrix_apply]
      exact lowerToeplitz_mul_hankel_left_col hBF hF (Fin.castAdd m i) l
    · simp [A₁₂]
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      rw [lowerToeplitz_mul_hankel_left_col hBF hF (Fin.natAdd (d + 1) i') l]
      simp only [Fin.val_natAdd]
      have hne : d + 1 + i'.1 + l.1 ≠ d := by omega
      simp [hne]
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₂]
      exact lowerToeplitz_mul_hankel_bottom_right hBF hF hBG i' l'
  have hdet_sub :
      ((lowerToeplitzMatrix (d + 1 + m) B * seriesHankelMatrix (d + 1 + m) F).submatrix
        finSumFinEquiv finSumFinEquiv).det =
      (lowerToeplitzMatrix (d + 1 + m) B * seriesHankelMatrix (d + 1 + m) F).det :=
    Matrix.det_submatrix_equiv_self finSumFinEquiv _
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, det_antiDiagMatrix, Matrix.det_mul,
    det_transpose_lowerToeplitzMatrix m hF₀0, mul_one, ← hankelDet_def, hdetA] at hdet_sub
  have hsign_sq : ((-1 : R) ^ ((d + 1).choose 2)) * ((-1 : R) ^ ((d + 1).choose 2)) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination (-1 : R) ^ ((d + 1).choose 2) * hdet_sub - hankelDet m G * hsign_sq

/-- Scaled $\tau$-step Hankel determinant reduction: if $F = C(c) X^d F_0$ and
$B = u_L - X^{d+2} G$ satisfy $B F_0 = 1$ with $B(0) = F_0(0) = 1$ and
$[x^k] u_L = 0$ for all $k \ge d + 2$, then for every $m \in \mathbb{N}$,
$H_{d+1+m}(F) = (-1)^{\binom{d+1}{2}} c^{d+1+m} H_m(G)$. -/
theorem hankelDet_tau_step {R : Type*} [CommRing R] {d : ℕ} (m : ℕ) (c : R)
    {F F₀ B uL G : R⟦X⟧}
    (hF : F = PowerSeries.C c * (PowerSeries.X ^ d * F₀))
    (hBF₀ : B * F₀ = 1)
    (hB : B = uL - PowerSeries.X ^ (d + 2) * G)
    (hB0 : PowerSeries.constantCoeff B = 1)
    (hF₀0 : PowerSeries.constantCoeff F₀ = 1)
    (huL : ∀ k : ℕ, PowerSeries.coeff (d + 2 + k) uL = 0) :
    hankelDet (d + 1 + m) F =
      (-1 : R) ^ ((d + 1).choose 2) * c ^ (d + 1 + m) * hankelDet m G := by
  have hBG : ∀ k : ℕ, PowerSeries.coeff k G = -PowerSeries.coeff (d + 2 + k) B := by
    intro k
    rw [hB, map_sub, huL k, zero_sub, coeff_X_pow_add_mul, neg_neg]
  have hcore := hankelDet_tau_core m rfl hBF₀ hB0 hF₀0 hBG
  rw [hF, hankelDet_C_mul]
  have hsign_sq : ((-1 : R) ^ ((d + 1).choose 2)) * ((-1 : R) ^ ((d + 1).choose 2)) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination
    -((-1 : R) ^ ((d + 1).choose 2) * c ^ (d + 1 + m)) * hcore -
      c ^ (d + 1 + m) * hankelDet (d + 1 + m) (PowerSeries.X ^ d * F₀) * hsign_sq

/-! ### 4. Section 2, Proposition 10 (`\label{xinu(0,i,ii)}`, `main.tex:359-377`) -/

/-- Unique decomposition of $u(x) \in R⟦X⟧$ with respect to $d \in \mathbb{N}$ (`main.tex:357`):
$u(x) = u_L(x) + x^{d+2} u_H(x)$ where $u_L(x)$ has degree at most $d + 1$. -/
def lowPart {R : Type*} [CommRing R] (d : ℕ) (u : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n < d + 2 then PowerSeries.coeff n u else 0

/-- The high-degree tail $u_H(x)$ in $u(x) = u_L(x) + x^{d+2} u_H(x)$ (`main.tex:357`). -/
def highPart {R : Type*} [CommRing R] (d : ℕ) (u : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff (d + 2 + n) u

@[simp]
theorem coeff_lowPart_of_ge {R : Type*} [CommRing R] (d : ℕ) (u : R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff (d + 2 + k) (lowPart d u) = 0 := by
  simp [lowPart]

@[simp]
theorem constantCoeff_lowPart {R : Type*} [CommRing R] (d : ℕ) (u : R⟦X⟧) :
    PowerSeries.constantCoeff (lowPart d u) = PowerSeries.constantCoeff u := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, lowPart, PowerSeries.coeff_mk]
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

/-- Every $u \in R⟦X⟧$ decomposes as $u = \mathrm{lowPart}(d, u) + X^{d+2} \mathrm{highPart}(d, u)$
(`main.tex:357`). -/
theorem lowPart_add_X_pow_mul_highPart {R : Type*} [CommRing R] (d : ℕ) (u : R⟦X⟧) :
    lowPart d u + PowerSeries.X ^ (d + 2) * highPart d u = u := by
  ext n
  rw [map_add, lowPart, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
  by_cases hn : n < d + 2
  · have hnot : ¬ d + 2 ≤ n := not_le_of_gt hn
    simp [hn, hnot]
  · have hle : d + 2 ≤ n := not_lt.mp hn
    simp only [hn, ↓reduceIte, hle, zero_add, highPart, PowerSeries.coeff_mk]
    have hidx : d + 2 + (n - (d + 2)) = n := Nat.add_sub_of_le hle
    rw [hidx]

/-- **Proposition 10(i)** (`\label{xinu(0,i,ii)}`, `main.tex:363`):
if $F(x)$ satisfies $F(x)(u(x) + x^k v(x) F(x)) = x^d$ (`\eqref{xinF(x)}`, `main.tex:354`) with
invertible constant term $u_0 = u(0)$ and $G = \tau(F) = u_0 F$, then $G$ satisfies the normalized
quadratic functional equation
$G(x)\bigl(u_0^{-1} u(x) + x^k u_0^{-2} v(x) G(x)\bigr) = x^d$ and
$H_n(G) = u_0^n H_n(F)$ for all $n \in \mathbb{N}$. -/
theorem prop10_part_i {R : Type*} [CommRing R] {d k : ℕ} {F u v : R⟦X⟧} (u₀ : Rˣ)
    (hF : F * (u + PowerSeries.X ^ k * v * F) = PowerSeries.X ^ d) :
    let G : R⟦X⟧ := (u₀ : R) • F
    G * (PowerSeries.C (↑u₀⁻¹ : R) * u +
        PowerSeries.X ^ k * PowerSeries.C ((↑u₀⁻¹ : R) ^ 2) * v * G) =
      PowerSeries.X ^ d ∧
    ∀ n : ℕ, hankelDet n G = (u₀ : R) ^ n * hankelDet n F := by
  dsimp only
  refine ⟨?_, fun n ↦ hankelDet_smul n (u₀ : R) F⟩
  rw [PowerSeries.smul_eq_C_mul]
  have hunit : PowerSeries.C (u₀ : R) * PowerSeries.C (↑u₀⁻¹ : R) = (1 : R⟦X⟧) := by
    rw [← map_mul, Units.mul_inv, map_one]
  calc
    PowerSeries.C (u₀ : R) * F *
        (PowerSeries.C (↑u₀⁻¹ : R) * u +
          PowerSeries.X ^ k * PowerSeries.C ((↑u₀⁻¹ : R) ^ 2) * v *
            (PowerSeries.C (u₀ : R) * F))
      = (PowerSeries.C (u₀ : R) * PowerSeries.C (↑u₀⁻¹ : R)) *
          (F * (u + PowerSeries.X ^ k *
            (PowerSeries.C (u₀ : R) * PowerSeries.C (↑u₀⁻¹ : R)) * v * F)) := by
        rw [sq, map_mul]
        ring
    _ = PowerSeries.X ^ d := by
        rw [hunit, one_mul, mul_one, hF]

/-- **Proposition 10(ii)** (`\label{xinu(0,i,ii)}`, `main.tex:365-368`):
Suppose $u(0) = 1$, $k = 1$, and $u(x) = u_L(x) + x^{d+2} u_H(x)$ with $\deg(u_L) \le d + 1$.
Let $F(x) = x^d F_0(x)$ solve $F(x)(u(x) + x v(x) F(x)) = x^d$ via
$F_0(x)(u(x) + x^{d+1} v(x) F_0(x)) = 1$ with $F_0(0) = 1$.
Define $G(x) = -x u_H(x) - v(x) F_0(x)$ and $\tau(F)(x)$ by $G(x) - G(0) = x \tau(F)(x)$
(i.e. $\tau(F)(x) = -u_H(x) - x^{-1}(v(x) F_0(x) - v(0))$). Then:
1. $G(x)$ satisfies the quadratic equation
   $G(x)\bigl(u_L(x) - x^{d+2} u_H(x) - x^{d+1} G(x)\bigr) = -v(x) - x u_L(x) u_H(x)$;
2. for all $n \ge d + 1$, $H_{n - d - 1}(\tau(F)) = (-1)^{\binom{d+1}{2}} H_n(F)$. -/
theorem prop10_part_ii {R : Type*} [CommRing R] {d : ℕ} {F F₀ u v uL uH G tauF : R⟦X⟧}
    (hu0 : PowerSeries.constantCoeff u = 1)
    (hu : u = uL + PowerSeries.X ^ (d + 2) * uH)
    (huL : ∀ m : ℕ, PowerSeries.coeff (d + 2 + m) uL = 0)
    (hF : F = PowerSeries.X ^ d * F₀)
    (hF₀0 : PowerSeries.constantCoeff F₀ = 1)
    (hF₀ : F₀ * (u + PowerSeries.X ^ (d + 1) * v * F₀) = 1)
    (hG : G = -PowerSeries.X * uH - v * F₀)
    (htau : PowerSeries.X * tauF = G - PowerSeries.C (PowerSeries.constantCoeff G)) :
    G * (uL - PowerSeries.X ^ (d + 2) * uH - PowerSeries.X ^ (d + 1) * G) =
      -v - PowerSeries.X * uL * uH ∧
    ∀ n : ℕ, d + 1 ≤ n →
      hankelDet (n - d - 1) tauF = (-1 : R) ^ ((d + 1).choose 2) * hankelDet n F := by
  let B : R⟦X⟧ := u + PowerSeries.X ^ (d + 1) * v * F₀
  have hB_eq : B = uL - PowerSeries.X ^ (d + 1) * G := by
    dsimp [B]
    rw [hu, hG]
    ring
  have hBF₀ : F₀ * B = 1 := hF₀
  have hG_eq :
      G * (uL - PowerSeries.X ^ (d + 2) * uH - PowerSeries.X ^ (d + 1) * G) =
        -v - PowerSeries.X * uL * uH := by
    have hfactor :
        G * (uL - PowerSeries.X ^ (d + 2) * uH - PowerSeries.X ^ (d + 1) * G) +
          PowerSeries.X * uL * uH =
        (G + PowerSeries.X * uH) * (uL - PowerSeries.X ^ (d + 1) * G) := by
      ring
    have hGuH : G + PowerSeries.X * uH = -v * F₀ := by
      rw [hG]
      ring
    linear_combination hfactor + hGuH * (uL - PowerSeries.X ^ (d + 1) * G) +
      v * F₀ * hB_eq - v * hBF₀
  refine ⟨hG_eq, fun n hn ↦ ?_⟩
  have hB_tau : B =
      (uL - PowerSeries.X ^ (d + 1) * PowerSeries.C (PowerSeries.constantCoeff G)) -
        PowerSeries.X ^ (d + 2) * tauF := by
    have hX : PowerSeries.X ^ (d + 2) * tauF =
        PowerSeries.X ^ (d + 1) * (PowerSeries.X * tauF) := by
      rw [pow_succ]
      ring
    rw [hB_eq, hX, htau]
    ring
  have hB0 : PowerSeries.constantCoeff B = 1 := by
    dsimp [B]
    simp [hu0]
  have hBG : ∀ m : ℕ, PowerSeries.coeff m tauF = -PowerSeries.coeff (d + 2 + m) B := by
    intro m
    rw [hB_tau, map_sub, map_sub]
    have h1 : PowerSeries.coeff (d + 2 + m) uL = 0 := huL m
    have h2 :
        PowerSeries.coeff (d + 2 + m)
          (PowerSeries.X ^ (d + 1) * PowerSeries.C (PowerSeries.constantCoeff G)) = 0 := by
      have hidx : d + 2 + m = (d + 1) + (m + 1) := by omega
      rw [hidx, coeff_X_pow_add_mul, PowerSeries.coeff_C]
      simp
    rw [h1, h2, sub_zero, zero_sub, coeff_X_pow_add_mul, neg_neg]
  have hcore := hankelDet_tau_core (n - d - 1) hF (by rw [mul_comm]; exact hBF₀) hB0 hF₀0 hBG
  have hn_eq : d + 1 + (n - d - 1) = n := by omega
  rw [hn_eq] at hcore
  exact hcore

/-- **Proposition 10(iii)** (`\label{xinu(0,i,ii)}`, `\label{xinu(0)(ii)}`, `main.tex:370-374`):
Suppose $u(0) = 1$, $k \ge 2$, and $u(x) = u_L(x) + x^{d+2} u_H(x)$ with $\deg(u_L) \le d + 1$.
Let $F(x) = x^d F_0(x)$ solve $F(x)(u(x) + x^k v(x) F(x)) = x^d$ via
$F_0(x)(u(x) + x^{d+k} v(x) F_0(x)) = 1$ with $F_0(0) = 1$.
Define $G(x) = \tau(F)(x) = -u_H(x) - x^{k-2} v(x) F_0(x)$. Then:
1. $G(x)$ satisfies the quadratic equation
   $G(x)\bigl(u_L(x) - x^{d+2} u_H(x) - x^{d+2} G(x)\bigr) = -x^{k-2} v(x) - u_L(x) u_H(x)$;
2. for all $n \ge d + 1$, $H_{n - d - 1}(G) = (-1)^{\binom{d+1}{2}} H_n(F)$. -/
theorem prop10_part_iii {R : Type*} [CommRing R] {d k : ℕ} (hk : 2 ≤ k)
    {F F₀ u v uL uH G : R⟦X⟧}
    (hu0 : PowerSeries.constantCoeff u = 1)
    (hu : u = uL + PowerSeries.X ^ (d + 2) * uH)
    (huL : ∀ m : ℕ, PowerSeries.coeff (d + 2 + m) uL = 0)
    (hF : F = PowerSeries.X ^ d * F₀)
    (hF₀0 : PowerSeries.constantCoeff F₀ = 1)
    (hF₀ : F₀ * (u + PowerSeries.X ^ (d + k) * v * F₀) = 1)
    (hG : G = -uH - PowerSeries.X ^ (k - 2) * v * F₀) :
    G * (uL - PowerSeries.X ^ (d + 2) * uH - PowerSeries.X ^ (d + 2) * G) =
      -PowerSeries.X ^ (k - 2) * v - uL * uH ∧
    ∀ n : ℕ, d + 1 ≤ n →
      hankelDet (n - d - 1) G = (-1 : R) ^ ((d + 1).choose 2) * hankelDet n F := by
  let B : R⟦X⟧ := u + PowerSeries.X ^ (d + k) * v * F₀
  have hpow : (PowerSeries.X : R⟦X⟧) ^ (d + k) =
      PowerSeries.X ^ (d + 2) * PowerSeries.X ^ (k - 2) := by
    rw [← pow_add]
    congr 1
    omega
  have hB_eq : B = uL - PowerSeries.X ^ (d + 2) * G := by
    dsimp [B]
    rw [hu, hpow, hG]
    ring
  have hBF₀ : F₀ * B = 1 := hF₀
  have hG_eq :
      G * (uL - PowerSeries.X ^ (d + 2) * uH - PowerSeries.X ^ (d + 2) * G) =
        -PowerSeries.X ^ (k - 2) * v - uL * uH := by
    have hfactor :
        G * (uL - PowerSeries.X ^ (d + 2) * uH - PowerSeries.X ^ (d + 2) * G) + uL * uH =
        (G + uH) * (uL - PowerSeries.X ^ (d + 2) * G) := by
      ring
    have hGuH : G + uH = -PowerSeries.X ^ (k - 2) * v * F₀ := by
      rw [hG]
      ring
    linear_combination hfactor + hGuH * (uL - PowerSeries.X ^ (d + 2) * G) +
      PowerSeries.X ^ (k - 2) * v * F₀ * hB_eq - PowerSeries.X ^ (k - 2) * v * hBF₀
  refine ⟨hG_eq, fun n hn ↦ ?_⟩
  have hB0 : PowerSeries.constantCoeff B = 1 := by
    rw [hB_eq]
    have h0 : PowerSeries.constantCoeff uL = 1 := by
      have hu0' : PowerSeries.constantCoeff (uL + PowerSeries.X ^ (d + 2) * uH) = 1 := by
        rw [← hu, hu0]
      simpa using hu0'
    simp [h0]
  have hBG : ∀ m : ℕ, PowerSeries.coeff m G = -PowerSeries.coeff (d + 2 + m) B := by
    intro m
    rw [hB_eq, map_sub, huL m, zero_sub, coeff_X_pow_add_mul, neg_neg]
  have hcore := hankelDet_tau_core (n - d - 1) hF (by rw [mul_comm]; exact hBF₀) hB0 hF₀0 hBG
  have hn_eq : d + 1 + (n - d - 1) = n := by omega
  rw [hn_eq] at hcore
  exact hcore

/-! ### 5. Backward $\tau$-Chain Step Constructors and Fraction Propagators -/

/-- Low-degree coefficient vanishings for degree-$\le 1$ polynomial $1 + a_1 X$. -/
theorem coeff_add_two_one_add_C_mul_X {R : Type*} [CommRing R] (a₁ : R) (k : ℕ) :
    PowerSeries.coeff (0 + 2 + k) (1 + PowerSeries.C a₁ * PowerSeries.X) = 0 := by
  have h1 : 2 + k ≠ 1 := by omega
  rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  simp [h1]

/-- Low-degree coefficient vanishings for constant $1$ with $d = 1$. -/
theorem coeff_add_three_one {R : Type*} [CommRing R] (k : ℕ) :
    PowerSeries.coeff (1 + 2 + k) (1 : R⟦X⟧) = 0 := by
  rw [PowerSeries.coeff_one]
  simp

/-- Low-degree coefficient vanishings for degree-$\le 3$ polynomial $1 + a_1 X + a_2 X^2 + a_3 X^3$
with $d = 2$. -/
theorem coeff_add_four_cubic {R : Type*} [CommRing R] (a₁ a₂ a₃ : R) (k : ℕ) :
    PowerSeries.coeff (2 + 2 + k)
      (1 + PowerSeries.C a₁ * PowerSeries.X + PowerSeries.C a₂ * PowerSeries.X ^ 2 +
        PowerSeries.C a₃ * PowerSeries.X ^ 3) = 0 := by
  have h1 : 4 + k ≠ 1 := by omega
  have h2 : 4 + k ≠ 2 := by omega
  have h3 : 4 + k ≠ 3 := by omega
  rw [map_add, map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  simp [h1, h2, h3]

/-- Given the next series $G$ in a $\tau$-chain, construct the previous series
$F = C(c) X^d (u_L - X^{d+2} G)^{-1}$ when $u_L(0) = 1$. -/
def tauPrev {R : Type*} [CommRing R] (d : ℕ) (c : R) (uL G : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.C c * (PowerSeries.X ^ d * (uL - PowerSeries.X ^ (d + 2) * G).invOfUnit 1)

/-- Hankel determinant reduction for `tauPrev d c uL G` at index $d + 1 + m$. -/
theorem hankelDet_tauPrev {R : Type*} [CommRing R] (d m : ℕ) (c : R) {uL : R⟦X⟧} (G : R⟦X⟧)
    (huL0 : PowerSeries.constantCoeff uL = 1)
    (huL : ∀ k : ℕ, PowerSeries.coeff (d + 2 + k) uL = 0) :
    hankelDet (d + 1 + m) (tauPrev d c uL G) =
      (-1 : R) ^ ((d + 1).choose 2) * c ^ (d + 1 + m) * hankelDet m G := by
  let B := uL - PowerSeries.X ^ (d + 2) * G
  have hB0 : PowerSeries.constantCoeff B = 1 := by
    dsimp [B]
    simp [huL0]
  have hB0_unit : PowerSeries.constantCoeff B = ↑(1 : Rˣ) := hB0
  have hBF₀ : B * B.invOfUnit 1 = 1 := PowerSeries.mul_invOfUnit B 1 hB0_unit
  have hF₀0 : PowerSeries.constantCoeff (B.invOfUnit 1) = 1 := by
    simp [PowerSeries.constantCoeff_invOfUnit]
  exact hankelDet_tau_step m c rfl hBF₀ rfl hB0 hF₀0 huL

/-- Special case $d = 0$ of `hankelDet_tauPrev` with $u_L(x) = 1 + a_1 x$:
$H_{m+1}(\mathrm{tauPrev}\;0\;c\;(1 + a_1 x)\;G) = c^{m+1} H_m(G)$. -/
theorem hankelDet_tauPrev_d0 {R : Type*} [CommRing R] (m : ℕ) (c a₁ : R) (G : R⟦X⟧) :
    hankelDet (m + 1) (tauPrev 0 c (1 + PowerSeries.C a₁ * PowerSeries.X) G) =
      c ^ (m + 1) * hankelDet m G := by
  have h := hankelDet_tauPrev 0 m c G (by simp) (coeff_add_two_one_add_C_mul_X a₁)
  have hm : 0 + 1 + m = m + 1 := by omega
  rw [hm] at h
  simpa using h

/-- Special case $d = 2$ of `hankelDet_tauPrev` with $u_L(x) = 1 + a_1 x + a_2 x^2 + a_3 x^3$:
$H_{m+3}(\mathrm{tauPrev}\;2\;c\;u_L\;G) = -c^{m+3} H_m(G)$, and $H_1 = H_2 = 0$. -/
theorem hankelDet_tauPrev_d2 {R : Type*} [CommRing R] (m : ℕ) (c a₁ a₂ a₃ : R) (G : R⟦X⟧) :
    hankelDet (m + 3)
      (tauPrev 2 c
        (1 + PowerSeries.C a₁ * PowerSeries.X + PowerSeries.C a₂ * PowerSeries.X ^ 2 +
          PowerSeries.C a₃ * PowerSeries.X ^ 3) G) =
      -c ^ (m + 3) * hankelDet m G := by
  have h := hankelDet_tauPrev 2 m c G (by simp) (coeff_add_four_cubic a₁ a₂ a₃)
  have hm : 2 + 1 + m = m + 3 := by omega
  rw [hm] at h
  have hchoose : (2 + 1).choose 2 = 3 := by decide
  rw [hchoose] at h
  linear_combination h

/-- Vanishing of $H_1$ and $H_2$ for `tauPrev 2 c uL G`. -/
theorem hankelDet_tauPrev_d2_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ 2) (c : R) (uL G : R⟦X⟧) :
    hankelDet n (tauPrev 2 c uL G) = 0 :=
  hankelDet_C_mul_X_pow_mul_eq_zero c _ hn1 hn2

/-- Fraction-propagation lemma for `tauPrev`: if $G \cdot D_{next} = N_{next}$ and $u_L(0) = 1$,
then $\mathrm{tauPrev}(d, c, u_L, G) \cdot (u_L D_{next} - X^{d+2} N_{next}) =
C(c) X^d D_{next}$. -/
theorem tauPrev_mul_denom {R : Type*} [CommRing R] (d : ℕ) (c : R) {uL G D_next N_next : R⟦X⟧}
    (huL0 : PowerSeries.constantCoeff uL = 1)
    (hG : G * D_next = N_next) :
    tauPrev d c uL G * (uL * D_next - PowerSeries.X ^ (d + 2) * N_next) =
      PowerSeries.C c * PowerSeries.X ^ d * D_next := by
  let B := uL - PowerSeries.X ^ (d + 2) * G
  have hB0 : PowerSeries.constantCoeff B = ↑(1 : Rˣ) := by
    dsimp [B]
    simp [huL0]
  have hinv : B.invOfUnit 1 * B = 1 := PowerSeries.invOfUnit_mul B 1 hB0
  dsimp [tauPrev]
  change PowerSeries.C c * (PowerSeries.X ^ d * B.invOfUnit 1) *
      (uL * D_next - PowerSeries.X ^ (d + 2) * N_next) =
    PowerSeries.C c * PowerSeries.X ^ d * D_next
  have hB_D : B * D_next = uL * D_next - PowerSeries.X ^ (d + 2) * N_next := by
    dsimp [B]
    linear_combination -PowerSeries.X ^ (d + 2) * hG
  linear_combination
    -PowerSeries.C c * PowerSeries.X ^ d * B.invOfUnit 1 * hB_D +
      PowerSeries.C c * PowerSeries.X ^ d * D_next * hinv

/-- If $F \cdot D = N$ and $F' \cdot D = N$ in $R⟦X⟧$ where $D(0) = 1$, then $F = F'$. -/
theorem eq_of_mul_eq_of_constantCoeff_eq_one {R : Type*} [CommRing R] {F F' D N : R⟦X⟧}
    (hD0 : PowerSeries.constantCoeff D = 1)
    (hF : F * D = N) (hF' : F' * D = N) :
    F = F' := by
  have hD0_unit : PowerSeries.constantCoeff D = ↑(1 : Rˣ) := hD0
  have hinv : D * D.invOfUnit 1 = 1 := PowerSeries.mul_invOfUnit D 1 hD0_unit
  linear_combination (hF - hF') * D.invOfUnit 1 - (F - F') * hinv

end Papers.arxiv_2502_21050

end
