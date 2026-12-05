module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Pechan, John Golden, Daniel
   O'Malley, "Block encoding the 3D heterogeneous Poisson equation with application to fracture
   flow", arXiv:2508.07125, https://arxiv.org/abs/2508.07125, DOI:
   https://doi.org/10.1103/mx5c-8vqk. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discretized 3D Heterogeneous Poisson Matrix, Gershgorin Bound, and Distinct-Entry Scaling

Formalizes the finite-difference discretization of the 3D heterogeneous Poisson equation
`∇ · (k(r) ∇ h(r)) = f(r)` on an `n × n × n` cubic grid (`N = n³`, `Δx = L / n`) with
homogeneous Dirichlet boundary conditions, corresponding to Sections 2 and 4 of `arXiv:2508.07125`
(`main.tex`).

## Main definitions

* `Papers.arxiv_2508_07125.gridEquiv`: row-by-row 3D-to-1D bijection
  `(i, j, k) ↦ k + j · n + i · n²` (`eq:vec-encoding`, `main.tex:129-161`).
* `Papers.arxiv_2508_07125.Poisson3DParams`: physical and permeability parameters of the 3D
  heterogeneous Poisson system, with `geometricMean` and `harmonicMean` interface rules.
* `Papers.arxiv_2508_07125.poissonMatrix`: the `n³ × n³` symmetric discretization matrix `G`
  (`eq:G-def`, `main.tex:188-203`).
* `Papers.arxiv_2508_07125.normalizedPoissonMatrix`: the rescaled matrix
  `G' = G / (a_max · n²)` where `a_max = 12 L⁻² k_max` (`eq:bound_on_G'_norm`).
* `Papers.arxiv_2508_07125.laplacian3D`: the 3D discrete Dirichlet Laplacian (`eq:def-laplacian`).
* `Papers.arxiv_2508_07125.distinctNonzeroEntries`: the finite set of distinct nonzero entries
  of a matrix.

## Main results

* `Papers.arxiv_2508_07125.poissonMatrix_unit_eq_laplacian3D`: constant permeability `k ≡ 1`,
  `Δx = 1` reduces `G` to `laplacian3D` (`eq:def-laplacian`, `main.tex:268-275`).
* `Papers.arxiv_2508_07125.poissonMatrix_isHermitian`: symmetry (Hermiticity) of `G`.
* `Papers.arxiv_2508_07125.poissonMatrix_mulVec_interior`: 7-point interior finite-difference
  stencil matching `eq:pde-discrete-3d` (`main.tex:114-125, 201`).
* `Papers.arxiv_2508_07125.poissonMatrix_row_sparsity_le_seven` and
  `poissonMatrix_col_sparsity_le_seven`: row and column sparsity at most 7 (`main.tex:203, 591`).
* `Papers.arxiv_2508_07125.poissonMatrix_l2_opNorm_le`: Gershgorin spectral norm bound
  `‖G‖ ≤ 12 k_max n² / L²` (`eq:||G||_bound`, `main.tex:249`).
* `Papers.arxiv_2508_07125.normalizedPoissonMatrix_l2_opNorm_le_one` and
  `normalizedPoissonMatrix_entry_abs_le_one`: `‖G'‖ ≤ 1` and `|G'_{ij}| ≤ 1`
  (`eq:bound_on_G'_norm`, `main.tex:262, 744`).
* `Papers.arxiv_2508_07125.distinct_nonzero_entries_le` and
  `distinct_nonzero_entries_isBigO`: `D ≤ F¹² + F²` and `D = O(F¹²)`
  (`eq:distinct_elements_vs_F`, `main.tex:297`).
-/

public section

namespace Papers.arxiv_2508_07125

open Matrix Finset
open scoped Matrix.Norms.L2Operator

/-! ### 1. 3D-to-1D Row-by-Row Grid Encoding (`eq:vec-encoding`) -/

/-- Row-by-row 3D-to-1D encoding `(i, j, k) ↦ k + j * n + i * n²` (`eq:vec-encoding`). -/
def gridIndex (n : ℕ) (p : Fin n × Fin n × Fin n) : Fin (n ^ 3) :=
  ⟨p.2.2.val + p.2.1.val * n + p.1.val * n ^ 2, by
    have hi := p.1.isLt
    have hj := p.2.1.isLt
    have hk := p.2.2.isLt
    have h1 : p.2.2.val + p.2.1.val * n < n ^ 2 := by
      calc
        p.2.2.val + p.2.1.val * n < n + p.2.1.val * n := by omega
        _ = (p.2.1.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hj
        _ = n ^ 2 := by ring
    calc
      p.2.2.val + p.2.1.val * n + p.1.val * n ^ 2
        < n ^ 2 + p.1.val * n ^ 2 := by omega
      _ = (p.1.val + 1) * n ^ 2 := by ring
      _ ≤ n * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hi
      _ = n ^ 3 := by ring⟩

/-- Inverse decoding of a 1D index `a ∈ Fin (n³)` into 3D coordinates `(i, j, k)`. -/
def gridCoords (n : ℕ) (a : Fin (n ^ 3)) : Fin n × Fin n × Fin n :=
  have hn : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    exact Fin.elim0 a
  (⟨a.val / n ^ 2, by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ'] using a.isLt⟩,
   ⟨(a.val / n) % n, Nat.mod_lt _ hn⟩,
   ⟨a.val % n, Nat.mod_lt _ hn⟩)

private lemma gridCoords_gridIndex (n : ℕ) (p : Fin n × Fin n × Fin n) :
    gridCoords n (gridIndex n p) = p := by
  rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
  have hsq : 0 < n ^ 2 := by positivity
  have hkj : k + j * n < n ^ 2 := by
    calc
      k + j * n < n + j * n := by omega
      _ = (j + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hj
      _ = n ^ 2 := by ring
  ext
  · change (k + j * n + i * n ^ 2) / n ^ 2 = i
    rw [Nat.add_mul_div_right _ _ hsq, Nat.div_eq_of_lt hkj, zero_add]
  · change ((k + j * n + i * n ^ 2) / n) % n = j
    have hrew : k + j * n + i * n ^ 2 = k + (j + i * n) * n := by ring
    rw [hrew, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hk, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  · change (k + j * n + i * n ^ 2) % n = k
    have hrew : k + j * n + i * n ^ 2 = k + (j + i * n) * n := by ring
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

private lemma gridIndex_gridCoords (n : ℕ) (a : Fin (n ^ 3)) :
    gridIndex n (gridCoords n a) = a := by
  ext
  change a.val % n + ((a.val / n) % n) * n + (a.val / n ^ 2) * n ^ 2 = a.val
  have h1 : a.val / n = (a.val / n) % n + (a.val / n) / n * n := by
    have := Nat.mod_add_div (a.val / n) n
    linarith
  have h2 : (a.val / n) / n = a.val / n ^ 2 := by
    rw [Nat.div_div_eq_div_mul, sq]
  have h3 : a.val = a.val % n + (a.val / n) * n := by
    have := Nat.mod_add_div a.val n
    linarith
  rw [h2] at h1
  calc
    a.val % n + ((a.val / n) % n) * n + (a.val / n ^ 2) * n ^ 2
      = a.val % n + ((a.val / n) % n + a.val / n ^ 2 * n) * n := by ring
    _ = a.val % n + (a.val / n) * n := by rw [← h1]
    _ = a.val := h3.symm

/-- Bijection between 3D cubic grid coordinates `(i, j, k)` and 1D vector indices `Fin (n³)`
(`eq:vec-encoding`, `main.tex:129-161`). -/
def gridEquiv (n : ℕ) : Fin n × Fin n × Fin n ≃ Fin (n ^ 3) where
  toFun := gridIndex n
  invFun := gridCoords n
  left_inv := gridCoords_gridIndex n
  right_inv := gridIndex_gridCoords n

@[simp]
theorem gridEquiv_apply_val (n : ℕ) (p : Fin n × Fin n × Fin n) :
    (gridEquiv n p).val = p.2.2.val + p.2.1.val * n + p.1.val * n ^ 2 := by
  rfl

@[simp]
theorem gridEquiv_symm_apply_fst_val (n : ℕ) (a : Fin (n ^ 3)) :
    ((gridEquiv n).symm a).1.val = a.val / n ^ 2 := by
  rfl

@[simp]
theorem gridEquiv_symm_apply_snd_fst_val (n : ℕ) (a : Fin (n ^ 3)) :
    ((gridEquiv n).symm a).2.1.val = (a.val / n) % n := by
  rfl

@[simp]
theorem gridEquiv_symm_apply_snd_snd_val (n : ℕ) (a : Fin (n ^ 3)) :
    ((gridEquiv n).symm a).2.2.val = a.val % n := by
  rfl

/-! ### 2. Physical Parameters and Interface Permeability Rules -/

/-- Geometric mean interface rule `√(x * y)` (`main.tex:113`). -/
noncomputable def geometricMean (x y : ℝ) : ℝ :=
  Real.sqrt (x * y)

/-- Harmonic mean interface rule `2 x y / (x + y)` (`main.tex:113`). -/
noncomputable def harmonicMean (x y : ℝ) : ℝ :=
  2 * x * y / (x + y)

theorem geometricMean_symm (x y : ℝ) : geometricMean x y = geometricMean y x := by
  simp only [geometricMean, mul_comm]

theorem geometricMean_ge {c x y : ℝ} (hc : 0 ≤ c) (hx : c ≤ x) (hy : c ≤ y) :
    c ≤ geometricMean x y := by
  unfold geometricMean
  rw [← Real.sqrt_sq hc]
  exact Real.sqrt_le_sqrt (by nlinarith)

theorem geometricMean_le {C x y : ℝ} (hC : 0 ≤ C) (hx : x ≤ C) (hy : y ≤ C) (hy0 : 0 ≤ y) :
    geometricMean x y ≤ C := by
  unfold geometricMean
  rw [← Real.sqrt_sq hC]
  exact Real.sqrt_le_sqrt (by nlinarith)

theorem geometricMean_self {x : ℝ} (hx : 0 ≤ x) : geometricMean x x = x := by
  unfold geometricMean
  rw [← sq, Real.sqrt_sq hx]

theorem harmonicMean_symm (x y : ℝ) : harmonicMean x y = harmonicMean y x := by
  unfold harmonicMean
  ring

theorem harmonicMean_ge {c x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    c ≤ harmonicMean x y := by
  unfold harmonicMean
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem harmonicMean_le {C x y : ℝ} (hx0 : 0 < x) (hy0 : 0 < y) (hx : x ≤ C) (hy : y ≤ C) :
    harmonicMean x y ≤ C := by
  unfold harmonicMean
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem harmonicMean_self {x : ℝ} (hx : 0 < x) : harmonicMean x x = x := by
  unfold harmonicMean
  field_simp
  ring

/-- Parameters of the 3D heterogeneous Poisson problem on an `n × n × n` cubic domain of physical
side length `L`, with positive cell permeabilities `k ∈ [kMin, kMax]` and a symmetric,
bound-preserving interface mean `iface` (`main.tex:109-203`). -/
@[ext]
structure Poisson3DParams (n : ℕ) where
  /-- Physical side length `L` of the cubic domain. -/
  L : ℝ
  /-- Positivity of the domain side length `L > 0`. -/
  hL : 0 < L
  /-- Spatially varying cell permeability `k_{i,j,k}`. -/
  k : Fin n × Fin n × Fin n → ℝ
  /-- Positive uniform lower bound `k_min > 0` on cell permeabilities. -/
  kMin : ℝ
  /-- Uniform upper bound `k_max` on cell permeabilities. -/
  kMax : ℝ
  /-- Positivity of `k_min`. -/
  hkMin_pos : 0 < kMin
  /-- Every cell permeability is at least `k_min`. -/
  hk_ge : ∀ p, kMin ≤ k p
  /-- Every cell permeability is at most `k_max`. -/
  hk_le : ∀ p, k p ≤ kMax
  /-- Symmetric interface permeability rule (e.g. geometric or harmonic mean). -/
  iface : ℝ → ℝ → ℝ
  /-- Symmetry of interface permeability across shared faces. -/
  iface_symm : ∀ x y, iface x y = iface y x
  /-- Lower bound preservation of the interface rule on `[kMin, kMax]`. -/
  iface_ge : ∀ x y, kMin ≤ x → x ≤ kMax → kMin ≤ y → y ≤ kMax → kMin ≤ iface x y
  /-- Upper bound preservation of the interface rule on `[kMin, kMax]`. -/
  iface_le : ∀ x y, kMin ≤ x → x ≤ kMax → kMin ≤ y → y ≤ kMax → iface x y ≤ kMax
  /-- Idempotence of the interface rule on `[kMin, kMax]`. -/
  iface_self : ∀ x, kMin ≤ x → x ≤ kMax → iface x x = x

/-- Grid spacing `Δx = L / n` (`main.tex:109`). -/
noncomputable def Poisson3DParams.dx {n : ℕ} (P : Poisson3DParams n) : ℝ :=
  P.L / n

/-- Inverse squared grid spacing `(Δx)⁻² = n² / L²`. -/
noncomputable def Poisson3DParams.invDxSq {n : ℕ} (P : Poisson3DParams n) : ℝ :=
  (n : ℝ) ^ 2 / P.L ^ 2

/-- Explicit formula for `P.invDxSq` in terms of `n` and `P.L`. -/
theorem Poisson3DParams.invDxSq_eq {n : ℕ} (P : Poisson3DParams n) :
    P.invDxSq = (n : ℝ) ^ 2 / P.L ^ 2 := by
  rfl

theorem Poisson3DParams.invDxSq_eq_inv_dx_sq {n : ℕ} (P : Poisson3DParams n) (hn : 0 < n) :
    P.invDxSq = (P.dx)⁻¹ ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL' : P.L ≠ 0 := ne_of_gt P.hL
  unfold Poisson3DParams.invDxSq Poisson3DParams.dx
  field_simp

theorem Poisson3DParams.invDxSq_nonneg {n : ℕ} (P : Poisson3DParams n) : 0 ≤ P.invDxSq := by
  unfold Poisson3DParams.invDxSq
  positivity

theorem Poisson3DParams.invDxSq_pos {n : ℕ} (P : Poisson3DParams n) (hn : 0 < n) :
    0 < P.invDxSq := by
  unfold Poisson3DParams.invDxSq
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL := P.hL
  positivity

theorem Poisson3DParams.kMin_le_kMax {n : ℕ} (P : Poisson3DParams n) (hn : 0 < n) :
    P.kMin ≤ P.kMax := by
  let p0 : Fin n × Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩, ⟨0, hn⟩)
  exact (P.hk_ge p0).trans (P.hk_le p0)

theorem Poisson3DParams.kMax_pos {n : ℕ} (P : Poisson3DParams n) (hn : 0 < n) :
    0 < P.kMax :=
  lt_of_lt_of_le P.hkMin_pos (P.kMin_le_kMax hn)

/-- Normalization constant `a_max = 12 L⁻² k_max` (`main.tex:260`). -/
noncomputable def Poisson3DParams.aMax {n : ℕ} (P : Poisson3DParams n) : ℝ :=
  12 * P.kMax / P.L ^ 2

/-- Explicit formula for `P.aMax` in terms of `P.kMax` and `P.L`. -/
theorem Poisson3DParams.aMax_eq {n : ℕ} (P : Poisson3DParams n) :
    P.aMax = 12 * P.kMax / P.L ^ 2 := by
  rfl

theorem Poisson3DParams.aMax_pos {n : ℕ} (P : Poisson3DParams n) (hn : 0 < n) :
    0 < P.aMax := by
  unfold Poisson3DParams.aMax
  have h1 := P.kMax_pos hn
  have h2 := P.hL
  positivity

/-- Interface permeability between two cells `p` and `q`. -/
noncomputable def Poisson3DParams.kFace {n : ℕ} (P : Poisson3DParams n)
    (p q : Fin n × Fin n × Fin n) : ℝ :=
  P.iface (P.k p) (P.k q)

theorem Poisson3DParams.kFace_symm {n : ℕ} (P : Poisson3DParams n)
    (p q : Fin n × Fin n × Fin n) : P.kFace p q = P.kFace q p :=
  P.iface_symm _ _

theorem Poisson3DParams.kFace_ge {n : ℕ} (P : Poisson3DParams n)
    (p q : Fin n × Fin n × Fin n) : P.kMin ≤ P.kFace p q :=
  P.iface_ge _ _ (P.hk_ge p) (P.hk_le p) (P.hk_ge q) (P.hk_le q)

theorem Poisson3DParams.kFace_le {n : ℕ} (P : Poisson3DParams n)
    (p q : Fin n × Fin n × Fin n) : P.kFace p q ≤ P.kMax :=
  P.iface_le _ _ (P.hk_ge p) (P.hk_le p) (P.hk_ge q) (P.hk_le q)

theorem Poisson3DParams.kFace_self {n : ℕ} (P : Poisson3DParams n)
    (p : Fin n × Fin n × Fin n) : P.kFace p p = P.k p :=
  P.iface_self _ (P.hk_ge p) (P.hk_le p)

/-- Backward `x`-face permeability of cell `p` (equals `k(p)` on the `i = 0` Dirichlet face). -/
noncomputable def Poisson3DParams.kXMinus {n : ℕ} (P : Poisson3DParams n)
    (p : Fin n × Fin n × Fin n) : ℝ :=
  if h : 0 < p.1.val then P.kFace (⟨p.1.val - 1, by omega⟩, p.2.1, p.2.2) p else P.k p

/-- Forward `x`-face permeability of cell `p`. -/
noncomputable def Poisson3DParams.kXPlus {n : ℕ} (P : Poisson3DParams n)
    (p : Fin n × Fin n × Fin n) : ℝ :=
  if h : p.1.val + 1 < n then P.kFace p (⟨p.1.val + 1, h⟩, p.2.1, p.2.2) else P.k p

/-- Backward `y`-face permeability of cell `p`. -/
noncomputable def Poisson3DParams.kYMinus {n : ℕ} (P : Poisson3DParams n)
    (p : Fin n × Fin n × Fin n) : ℝ :=
  if h : 0 < p.2.1.val then P.kFace (p.1, ⟨p.2.1.val - 1, by omega⟩, p.2.2) p else P.k p

/-- Forward `y`-face permeability of cell `p`. -/
noncomputable def Poisson3DParams.kYPlus {n : ℕ} (P : Poisson3DParams n)
    (p : Fin n × Fin n × Fin n) : ℝ :=
  if h : p.2.1.val + 1 < n then P.kFace p (p.1, ⟨p.2.1.val + 1, h⟩, p.2.2) else P.k p

/-- Backward `z`-face permeability of cell `p`. -/
noncomputable def Poisson3DParams.kZMinus {n : ℕ} (P : Poisson3DParams n)
    (p : Fin n × Fin n × Fin n) : ℝ :=
  if h : 0 < p.2.2.val then P.kFace (p.1, p.2.1, ⟨p.2.2.val - 1, by omega⟩) p else P.k p

/-- Forward `z`-face permeability of cell `p`. -/
noncomputable def Poisson3DParams.kZPlus {n : ℕ} (P : Poisson3DParams n)
    (p : Fin n × Fin n × Fin n) : ℝ :=
  if h : p.2.2.val + 1 < n then P.kFace p (p.1, p.2.1, ⟨p.2.2.val + 1, h⟩) else P.k p

/-- Shared interior `x`-face permeability matches between adjacent cells `(i, j, k)` and
`(i + 1, j, k)`. -/
theorem Poisson3DParams.kXPlus_eq_kXMinus_succ {n : ℕ} (P : Poisson3DParams n)
    (i j k : Fin n) (h : i.val + 1 < n) :
    P.kXPlus (i, j, k) = P.kXMinus (⟨i.val + 1, h⟩, j, k) := by
  simp only [Poisson3DParams.kXPlus, Poisson3DParams.kXMinus, h, ↓reduceDIte]
  have hpos : 0 < i.val + 1 := Nat.succ_pos _
  simp only [hpos, ↓reduceDIte]
  congr 1

/-- Shared interior `y`-face permeability matches between adjacent cells `(i, j, k)` and
`(i, j + 1, k)`. -/
theorem Poisson3DParams.kYPlus_eq_kYMinus_succ {n : ℕ} (P : Poisson3DParams n)
    (i j k : Fin n) (h : j.val + 1 < n) :
    P.kYPlus (i, j, k) = P.kYMinus (i, ⟨j.val + 1, h⟩, k) := by
  simp only [Poisson3DParams.kYPlus, Poisson3DParams.kYMinus, h, ↓reduceDIte]
  have hpos : 0 < j.val + 1 := Nat.succ_pos _
  simp only [hpos, ↓reduceDIte]
  congr 1

/-- Shared interior `z`-face permeability matches between adjacent cells `(i, j, k)` and
`(i, j, k + 1)`. -/
theorem Poisson3DParams.kZPlus_eq_kZMinus_succ {n : ℕ} (P : Poisson3DParams n)
    (i j k : Fin n) (h : k.val + 1 < n) :
    P.kZPlus (i, j, k) = P.kZMinus (i, j, ⟨k.val + 1, h⟩) := by
  simp only [Poisson3DParams.kZPlus, Poisson3DParams.kZMinus, h, ↓reduceDIte]
  have hpos : 0 < k.val + 1 := Nat.succ_pos _
  simp only [hpos, ↓reduceDIte]
  congr 1

theorem Poisson3DParams.kFace_le_kMax_all {n : ℕ} (P : Poisson3DParams n)
    (p : Fin n × Fin n × Fin n) :
    P.kXMinus p ≤ P.kMax ∧ P.kXPlus p ≤ P.kMax ∧ P.kYMinus p ≤ P.kMax ∧
    P.kYPlus p ≤ P.kMax ∧ P.kZMinus p ≤ P.kMax ∧ P.kZPlus p ≤ P.kMax := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Poisson3DParams.kXMinus
    split_ifs
    · exact P.kFace_le _ _
    · exact P.hk_le p
  · unfold Poisson3DParams.kXPlus
    split_ifs
    · exact P.kFace_le _ _
    · exact P.hk_le p
  · unfold Poisson3DParams.kYMinus
    split_ifs
    · exact P.kFace_le _ _
    · exact P.hk_le p
  · unfold Poisson3DParams.kYPlus
    split_ifs
    · exact P.kFace_le _ _
    · exact P.hk_le p
  · unfold Poisson3DParams.kZMinus
    split_ifs
    · exact P.kFace_le _ _
    · exact P.hk_le p
  · unfold Poisson3DParams.kZPlus
    split_ifs
    · exact P.kFace_le _ _
    · exact P.hk_le p

theorem Poisson3DParams.kFace_ge_kMin_all {n : ℕ} (P : Poisson3DParams n)
    (p : Fin n × Fin n × Fin n) :
    P.kMin ≤ P.kXMinus p ∧ P.kMin ≤ P.kXPlus p ∧ P.kMin ≤ P.kYMinus p ∧
    P.kMin ≤ P.kYPlus p ∧ P.kMin ≤ P.kZMinus p ∧ P.kMin ≤ P.kZPlus p := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Poisson3DParams.kXMinus
    split_ifs
    · exact P.kFace_ge _ _
    · exact P.hk_ge p
  · unfold Poisson3DParams.kXPlus
    split_ifs
    · exact P.kFace_ge _ _
    · exact P.hk_ge p
  · unfold Poisson3DParams.kYMinus
    split_ifs
    · exact P.kFace_ge _ _
    · exact P.hk_ge p
  · unfold Poisson3DParams.kYPlus
    split_ifs
    · exact P.kFace_ge _ _
    · exact P.hk_ge p
  · unfold Poisson3DParams.kZMinus
    split_ifs
    · exact P.kFace_ge _ _
    · exact P.hk_ge p
  · unfold Poisson3DParams.kZPlus
    split_ifs
    · exact P.kFace_ge _ _
    · exact P.hk_ge p

/-! ### 3. The 3D Heterogeneous Poisson Matrix `G` (`eq:G-def`) -/

/-- Face-adjacency relation on the 3D grid `Fin n × Fin n × Fin n`. -/
@[expose] def GridAdj {n : ℕ} (p q : Fin n × Fin n × Fin n) : Prop :=
  ((p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val) ∧ p.2.1 = q.2.1 ∧ p.2.2 = q.2.2) ∨
  (p.1 = q.1 ∧ (p.2.1.val + 1 = q.2.1.val ∨ q.2.1.val + 1 = p.2.1.val) ∧ p.2.2 = q.2.2) ∨
  (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ (p.2.2.val + 1 = q.2.2.val ∨ q.2.2.val + 1 = p.2.2.val))

instance instDecidableGridAdj {n : ℕ} (p q : Fin n × Fin n × Fin n) :
    Decidable (GridAdj p q) := by
  unfold GridAdj
  infer_instance

theorem gridAdj_symm {n : ℕ} {p q : Fin n × Fin n × Fin n} (h : GridAdj p q) :
    GridAdj q p := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1.symm, h2.symm, h3.symm⟩
  · exact Or.inr (Or.inl ⟨h1.symm, h2.symm, h3.symm⟩)
  · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, h3.symm⟩)

theorem gridAdj_irrefl {n : ℕ} (p : Fin n × Fin n × Fin n) : ¬GridAdj p p := by
  intro h
  rcases h with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩ <;> omega

/-- The discretized 3D heterogeneous Poisson matrix `G` (`eq:G-def`, `main.tex:188-203`),
with homogeneous Dirichlet boundary conditions on the six exterior faces of the cube. -/
noncomputable def poissonMatrix {n : ℕ} (P : Poisson3DParams n) :
    Matrix (Fin (n ^ 3)) (Fin (n ^ 3)) ℝ :=
  Matrix.of fun a b ↦
    let p := (gridEquiv n).symm a
    let q := (gridEquiv n).symm b
    if a = b then
      (P.kXMinus p + P.kXPlus p + P.kYMinus p + P.kYPlus p + P.kZMinus p + P.kZPlus p) *
        P.invDxSq
    else if GridAdj p q then
      -(P.kFace p q) * P.invDxSq
    else 0

/-- The rescaled 3D heterogeneous Poisson matrix `G' = G / (a_max · n²)`
(`eq:bound_on_G'_norm`, `main.tex:260-263`). -/
noncomputable def normalizedPoissonMatrix {n : ℕ} (P : Poisson3DParams n) :
    Matrix (Fin (n ^ 3)) (Fin (n ^ 3)) ℝ :=
  (P.aMax * (n : ℝ) ^ 2)⁻¹ • poissonMatrix P

/-- Scalar-multiple identity for `normalizedPoissonMatrix`. -/
theorem normalizedPoissonMatrix_eq {n : ℕ} (P : Poisson3DParams n) :
    normalizedPoissonMatrix P = (P.aMax * (n : ℝ) ^ 2)⁻¹ • poissonMatrix P := by
  rfl

/-- Entrywise scaling identity for `normalizedPoissonMatrix`. -/
theorem normalizedPoissonMatrix_apply {n : ℕ} (P : Poisson3DParams n)
    (a b : Fin (n ^ 3)) :
    normalizedPoissonMatrix P a b = (P.aMax * (n : ℝ) ^ 2)⁻¹ * poissonMatrix P a b := by
  rfl

/-- The 3D discrete Dirichlet Laplacian `Δ` (`eq:def-laplacian`, `main.tex:269-275`),
with `6` on the diagonal and `-1` on face-adjacent interior neighbors. -/
def laplacian3D (n : ℕ) : Matrix (Fin (n ^ 3)) (Fin (n ^ 3)) ℝ :=
  Matrix.of fun a b ↦
    if a = b then 6
    else if GridAdj ((gridEquiv n).symm a) ((gridEquiv n).symm b) then -1
    else 0

/-- Entrywise formula for `laplacian3D`. -/
theorem laplacian3D_apply (n : ℕ) (a b : Fin (n ^ 3)) :
    laplacian3D n a b =
      if a = b then 6
      else if GridAdj ((gridEquiv n).symm a) ((gridEquiv n).symm b) then -1
      else 0 := by
  rfl

/-- Unit-permeability `Poisson3DParams` with `k ≡ 1` and `L = n` (`Δx = 1`). -/
noncomputable def unitPoissonParams (n : ℕ) (hn : 0 < n) : Poisson3DParams n where
  L := n
  hL := Nat.cast_pos.mpr hn
  k := fun _ ↦ 1
  kMin := 1
  kMax := 1
  hkMin_pos := zero_lt_one
  hk_ge := fun _ ↦ le_rfl
  hk_le := fun _ ↦ le_rfl
  iface := geometricMean
  iface_symm := geometricMean_symm
  iface_ge := fun _ _ hx _ hy _ ↦ geometricMean_ge zero_le_one hx hy
  iface_le := fun _ _ _ hx' hy hy' ↦ geometricMean_le zero_le_one hx' hy' (by linarith)
  iface_self := fun _ hx _ ↦ geometricMean_self (by linarith)

/-- Constant unit permeability with `Δx = 1` reduces `G` exactly to the 3D discrete Laplacian
`Δ` (`eq:def-laplacian`, `main.tex:268-275`). -/
theorem poissonMatrix_unit_eq_laplacian3D (n : ℕ) (hn : 0 < n) :
    poissonMatrix (unitPoissonParams n hn) = laplacian3D n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdx : (unitPoissonParams n hn).invDxSq = 1 := by
    simp only [Poisson3DParams.invDxSq, unitPoissonParams]
    exact div_self (pow_ne_zero 2 hn')
  ext a b
  simp only [poissonMatrix, laplacian3D, Matrix.of_apply, hdx, mul_one]
  split_ifs with hab hadj
  · simp only [Poisson3DParams.kXMinus, Poisson3DParams.kXPlus, Poisson3DParams.kYMinus,
      Poisson3DParams.kYPlus, Poisson3DParams.kZMinus, Poisson3DParams.kZPlus,
      Poisson3DParams.kFace, unitPoissonParams, geometricMean, mul_one, Real.sqrt_one]
    split_ifs <;> norm_num
  · simp only [Poisson3DParams.kFace, unitPoissonParams, geometricMean, mul_one, Real.sqrt_one]
  · rfl

/-- Symmetry (Hermiticity) of the 3D heterogeneous Poisson matrix `G` (`main.tex:203`). -/
theorem poissonMatrix_isHermitian {n : ℕ} (P : Poisson3DParams n) :
    (poissonMatrix P).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext a b
  simp only [Matrix.transpose_apply, poissonMatrix, Matrix.of_apply]
  by_cases hab : b = a
  · subst hab
    simp
  · have hba : a ≠ b := Ne.symm hab
    simp only [hab, hba, ↓reduceIte]
    by_cases hadj : GridAdj ((gridEquiv n).symm b) ((gridEquiv n).symm a)
    · have hadj' : GridAdj ((gridEquiv n).symm a) ((gridEquiv n).symm b) := gridAdj_symm hadj
      simp only [hadj, hadj', ↓reduceIte, P.kFace_symm]
    · have hadj' : ¬GridAdj ((gridEquiv n).symm a) ((gridEquiv n).symm b) :=
        fun h ↦ hadj (gridAdj_symm h)
      simp only [hadj, hadj', ↓reduceIte]

/-- Symmetry of the rescaled 3D heterogeneous Poisson matrix `G'`. -/
theorem normalizedPoissonMatrix_symm {n : ℕ} (P : Poisson3DParams n) (a b : Fin (n ^ 3)) :
    normalizedPoissonMatrix P a b = normalizedPoissonMatrix P b a := by
  have h := congrFun (congrFun (poissonMatrix_isHermitian P).eq a) b
  simp only [Matrix.conjTranspose_apply, star_trivial] at h
  rw [normalizedPoissonMatrix_apply, normalizedPoissonMatrix_apply, h]

/-- Entrywise formula of `G` on the diagonal (`eq:G-def`, `main.tex:193-194`). -/
theorem poissonMatrix_diag {n : ℕ} (P : Poisson3DParams n) (a : Fin (n ^ 3)) :
    poissonMatrix P a a =
      (P.kXMinus ((gridEquiv n).symm a) + P.kXPlus ((gridEquiv n).symm a) +
       P.kYMinus ((gridEquiv n).symm a) + P.kYPlus ((gridEquiv n).symm a) +
       P.kZMinus ((gridEquiv n).symm a) + P.kZPlus ((gridEquiv n).symm a)) * P.invDxSq := by
  simp [poissonMatrix]

/-- Entrywise formula of `G` on off-diagonal face-adjacent pairs (`eq:G-def`). -/
theorem poissonMatrix_offDiag_of_adj {n : ℕ} (P : Poisson3DParams n) {a b : Fin (n ^ 3)}
    (hadj : GridAdj ((gridEquiv n).symm a) ((gridEquiv n).symm b)) :
    poissonMatrix P a b = -(P.kFace ((gridEquiv n).symm a) ((gridEquiv n).symm b)) * P.invDxSq := by
  have hne : a ≠ b := fun h ↦ by subst h; exact gridAdj_irrefl _ hadj
  simp [poissonMatrix, hne, hadj]

/-- Entrywise vanishing of `G` off the 7-point stencil (`eq:G-def`, `main.tex:198`). -/
theorem poissonMatrix_eq_zero_of_not_adj {n : ℕ} (P : Poisson3DParams n) {a b : Fin (n ^ 3)}
    (hne : a ≠ b) (hnadj : ¬GridAdj ((gridEquiv n).symm a) ((gridEquiv n).symm b)) :
    poissonMatrix P a b = 0 := by
  simp [poissonMatrix, hne, hnadj]

/-! ### 4. Stencil Expansion, Sparsity, and Gershgorin Spectral Norm Bound (`eq:||G||_bound`) -/

/-- The finite set of at most 6 face-adjacent neighbors of coordinate `p` in the 3D grid. -/
private def stencilNeighborsCoords {n : ℕ} (p : Fin n × Fin n × Fin n) : Finset (Fin (n ^ 3)) :=
  (if h : 0 < p.1.val then {gridEquiv n (⟨p.1.val - 1, by omega⟩, p.2.1, p.2.2)} else ∅) ∪
  (if h : p.1.val + 1 < n then {gridEquiv n (⟨p.1.val + 1, h⟩, p.2.1, p.2.2)} else ∅) ∪
  (if h : 0 < p.2.1.val then {gridEquiv n (p.1, ⟨p.2.1.val - 1, by omega⟩, p.2.2)} else ∅) ∪
  (if h : p.2.1.val + 1 < n then {gridEquiv n (p.1, ⟨p.2.1.val + 1, h⟩, p.2.2)} else ∅) ∪
  (if h : 0 < p.2.2.val then {gridEquiv n (p.1, p.2.1, ⟨p.2.2.val - 1, by omega⟩)} else ∅) ∪
  (if h : p.2.2.val + 1 < n then {gridEquiv n (p.1, p.2.1, ⟨p.2.2.val + 1, h⟩)} else ∅)

/-- The finite set of at most 6 face-adjacent neighbors of `a` in the 3D grid. -/
def stencilNeighbors {n : ℕ} (a : Fin (n ^ 3)) : Finset (Fin (n ^ 3)) :=
  stencilNeighborsCoords ((gridEquiv n).symm a)

theorem mem_stencilNeighbors_iff {n : ℕ} (a b : Fin (n ^ 3)) :
    b ∈ stencilNeighbors a ↔ GridAdj ((gridEquiv n).symm a) ((gridEquiv n).symm b) := by
  set p := (gridEquiv n).symm a with hp_def
  set q := (gridEquiv n).symm b with hq_def
  have hb : b = gridEquiv n q := ((gridEquiv n).apply_symm_apply b).symm
  constructor
  · intro hmem
    unfold stencilNeighbors at hmem
    rw [← hp_def] at hmem
    unfold stencilNeighborsCoords at hmem
    simp only [Finset.mem_union] at hmem
    rcases hmem with (((((h | h) | h) | h) | h) | h)
    · split_ifs at h with hlt
      · rw [Finset.mem_singleton] at h
        have hq : q = (⟨p.1.val - 1, by omega⟩, p.2.1, p.2.2) := by
          rw [hq_def, h, Equiv.symm_apply_apply]
        rw [hq]; exact Or.inl ⟨Or.inr (by dsimp only; omega), rfl, rfl⟩
      · simp at h
    · split_ifs at h with hlt
      · rw [Finset.mem_singleton] at h
        have hq : q = (⟨p.1.val + 1, hlt⟩, p.2.1, p.2.2) := by
          rw [hq_def, h, Equiv.symm_apply_apply]
        rw [hq]; exact Or.inl ⟨Or.inl rfl, rfl, rfl⟩
      · simp at h
    · split_ifs at h with hlt
      · rw [Finset.mem_singleton] at h
        have hq : q = (p.1, ⟨p.2.1.val - 1, by omega⟩, p.2.2) := by
          rw [hq_def, h, Equiv.symm_apply_apply]
        rw [hq]; exact Or.inr (Or.inl ⟨rfl, Or.inr (by dsimp only; omega), rfl⟩)
      · simp at h
    · split_ifs at h with hlt
      · rw [Finset.mem_singleton] at h
        have hq : q = (p.1, ⟨p.2.1.val + 1, hlt⟩, p.2.2) := by
          rw [hq_def, h, Equiv.symm_apply_apply]
        rw [hq]; exact Or.inr (Or.inl ⟨rfl, Or.inl rfl, rfl⟩)
      · simp at h
    · split_ifs at h with hlt
      · rw [Finset.mem_singleton] at h
        have hq : q = (p.1, p.2.1, ⟨p.2.2.val - 1, by omega⟩) := by
          rw [hq_def, h, Equiv.symm_apply_apply]
        rw [hq]; exact Or.inr (Or.inr ⟨rfl, rfl, Or.inr (by dsimp only; omega)⟩)
      · simp at h
    · split_ifs at h with hlt
      · rw [Finset.mem_singleton] at h
        have hq : q = (p.1, p.2.1, ⟨p.2.2.val + 1, hlt⟩) := by
          rw [hq_def, h, Equiv.symm_apply_apply]
        rw [hq]; exact Or.inr (Or.inr ⟨rfl, rfl, Or.inl rfl⟩)
      · simp at h
  · intro hadj
    unfold stencilNeighbors
    rw [← hp_def]
    unfold stencilNeighborsCoords
    simp only [Finset.mem_union]
    rcases hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rcases h1 with h1 | h1
      · left; left; left; left; right
        have hlt : p.1.val + 1 < n := by omega
        simp only [hlt, ↓reduceDIte, Finset.mem_singleton, hb]
        congr 1; apply Prod.ext
        · exact Fin.ext h1.symm
        · exact Prod.ext h2.symm h3.symm
      · left; left; left; left; left
        have hlt : 0 < p.1.val := by omega
        simp only [hlt, ↓reduceDIte, Finset.mem_singleton, hb]
        congr 1; apply Prod.ext
        · exact Fin.ext (by dsimp only; omega)
        · exact Prod.ext h2.symm h3.symm
    · rcases h2 with h2 | h2
      · left; left; right
        have hlt : p.2.1.val + 1 < n := by omega
        simp only [hlt, ↓reduceDIte, Finset.mem_singleton, hb]
        congr 1; exact Prod.ext h1.symm (Prod.ext (Fin.ext h2.symm) h3.symm)
      · left; left; left; right
        have hlt : 0 < p.2.1.val := by omega
        simp only [hlt, ↓reduceDIte, Finset.mem_singleton, hb]
        congr 1; exact Prod.ext h1.symm (Prod.ext (Fin.ext (by dsimp only; omega)) h3.symm)
    · rcases h3 with h3 | h3
      · right
        have hlt : p.2.2.val + 1 < n := by omega
        simp only [hlt, ↓reduceDIte, Finset.mem_singleton, hb]
        congr 1; exact Prod.ext h1.symm (Prod.ext h2.symm (Fin.ext h3.symm))
      · left; right
        have hlt : 0 < p.2.2.val := by omega
        simp only [hlt, ↓reduceDIte, Finset.mem_singleton, hb]
        congr 1; exact Prod.ext h1.symm (Prod.ext h2.symm (Fin.ext (by dsimp only; omega)))

theorem card_stencilNeighbors_le_six {n : ℕ} (a : Fin (n ^ 3)) :
    (stencilNeighbors a).card ≤ 6 := by
  have hdite_card : ∀ (P : Prop) [Decidable P] (f : P → Fin (n ^ 3)),
      (if h : P then ({f h} : Finset (Fin (n ^ 3))) else ∅).card ≤ 1 := by
    intro P _ f
    split_ifs <;> simp
  unfold stencilNeighbors stencilNeighborsCoords
  have h1 := Finset.card_union_le
    ((if h : 0 < ((gridEquiv n).symm a).1.val then
        {gridEquiv n (⟨((gridEquiv n).symm a).1.val - 1, by omega⟩,
          ((gridEquiv n).symm a).2.1, ((gridEquiv n).symm a).2.2)} else ∅) ∪
     (if h : ((gridEquiv n).symm a).1.val + 1 < n then
        {gridEquiv n (⟨((gridEquiv n).symm a).1.val + 1, h⟩,
          ((gridEquiv n).symm a).2.1, ((gridEquiv n).symm a).2.2)} else ∅) ∪
     (if h : 0 < ((gridEquiv n).symm a).2.1.val then
        {gridEquiv n (((gridEquiv n).symm a).1, ⟨((gridEquiv n).symm a).2.1.val - 1, by omega⟩,
          ((gridEquiv n).symm a).2.2)} else ∅) ∪
     (if h : ((gridEquiv n).symm a).2.1.val + 1 < n then
        {gridEquiv n (((gridEquiv n).symm a).1, ⟨((gridEquiv n).symm a).2.1.val + 1, h⟩,
          ((gridEquiv n).symm a).2.2)} else ∅) ∪
     (if h : 0 < ((gridEquiv n).symm a).2.2.val then
        {gridEquiv n (((gridEquiv n).symm a).1, ((gridEquiv n).symm a).2.1,
          ⟨((gridEquiv n).symm a).2.2.val - 1, by omega⟩)} else ∅))
    (if h : ((gridEquiv n).symm a).2.2.val + 1 < n then
      {gridEquiv n (((gridEquiv n).symm a).1, ((gridEquiv n).symm a).2.1,
        ⟨((gridEquiv n).symm a).2.2.val + 1, h⟩)} else ∅)
  have h2 := Finset.card_union_le
    ((if h : 0 < ((gridEquiv n).symm a).1.val then
        {gridEquiv n (⟨((gridEquiv n).symm a).1.val - 1, by omega⟩,
          ((gridEquiv n).symm a).2.1, ((gridEquiv n).symm a).2.2)} else ∅) ∪
     (if h : ((gridEquiv n).symm a).1.val + 1 < n then
        {gridEquiv n (⟨((gridEquiv n).symm a).1.val + 1, h⟩,
          ((gridEquiv n).symm a).2.1, ((gridEquiv n).symm a).2.2)} else ∅) ∪
     (if h : 0 < ((gridEquiv n).symm a).2.1.val then
        {gridEquiv n (((gridEquiv n).symm a).1, ⟨((gridEquiv n).symm a).2.1.val - 1, by omega⟩,
          ((gridEquiv n).symm a).2.2)} else ∅) ∪
     (if h : ((gridEquiv n).symm a).2.1.val + 1 < n then
        {gridEquiv n (((gridEquiv n).symm a).1, ⟨((gridEquiv n).symm a).2.1.val + 1, h⟩,
          ((gridEquiv n).symm a).2.2)} else ∅))
    (if h : 0 < ((gridEquiv n).symm a).2.2.val then
      {gridEquiv n (((gridEquiv n).symm a).1, ((gridEquiv n).symm a).2.1,
        ⟨((gridEquiv n).symm a).2.2.val - 1, by omega⟩)} else ∅)
  have h3 := Finset.card_union_le
    ((if h : 0 < ((gridEquiv n).symm a).1.val then
        {gridEquiv n (⟨((gridEquiv n).symm a).1.val - 1, by omega⟩,
          ((gridEquiv n).symm a).2.1, ((gridEquiv n).symm a).2.2)} else ∅) ∪
     (if h : ((gridEquiv n).symm a).1.val + 1 < n then
        {gridEquiv n (⟨((gridEquiv n).symm a).1.val + 1, h⟩,
          ((gridEquiv n).symm a).2.1, ((gridEquiv n).symm a).2.2)} else ∅) ∪
     (if h : 0 < ((gridEquiv n).symm a).2.1.val then
        {gridEquiv n (((gridEquiv n).symm a).1, ⟨((gridEquiv n).symm a).2.1.val - 1, by omega⟩,
          ((gridEquiv n).symm a).2.2)} else ∅))
    (if h : ((gridEquiv n).symm a).2.1.val + 1 < n then
      {gridEquiv n (((gridEquiv n).symm a).1, ⟨((gridEquiv n).symm a).2.1.val + 1, h⟩,
        ((gridEquiv n).symm a).2.2)} else ∅)
  have h4 := Finset.card_union_le
    ((if h : 0 < ((gridEquiv n).symm a).1.val then
        {gridEquiv n (⟨((gridEquiv n).symm a).1.val - 1, by omega⟩,
          ((gridEquiv n).symm a).2.1, ((gridEquiv n).symm a).2.2)} else ∅) ∪
     (if h : ((gridEquiv n).symm a).1.val + 1 < n then
        {gridEquiv n (⟨((gridEquiv n).symm a).1.val + 1, h⟩,
          ((gridEquiv n).symm a).2.1, ((gridEquiv n).symm a).2.2)} else ∅))
    (if h : 0 < ((gridEquiv n).symm a).2.1.val then
      {gridEquiv n (((gridEquiv n).symm a).1, ⟨((gridEquiv n).symm a).2.1.val - 1, by omega⟩,
        ((gridEquiv n).symm a).2.2)} else ∅)
  have h5 := Finset.card_union_le
    (if h : 0 < ((gridEquiv n).symm a).1.val then
      {gridEquiv n (⟨((gridEquiv n).symm a).1.val - 1, by omega⟩,
        ((gridEquiv n).symm a).2.1, ((gridEquiv n).symm a).2.2)} else ∅)
    (if h : ((gridEquiv n).symm a).1.val + 1 < n then
      {gridEquiv n (⟨((gridEquiv n).symm a).1.val + 1, h⟩,
        ((gridEquiv n).symm a).2.1, ((gridEquiv n).symm a).2.2)} else ∅)
  have c1 := hdite_card (0 < ((gridEquiv n).symm a).1.val)
    (fun h ↦ gridEquiv n (⟨((gridEquiv n).symm a).1.val - 1, by omega⟩,
      ((gridEquiv n).symm a).2.1, ((gridEquiv n).symm a).2.2))
  have c2 := hdite_card (((gridEquiv n).symm a).1.val + 1 < n)
    (fun h ↦ gridEquiv n (⟨((gridEquiv n).symm a).1.val + 1, h⟩,
      ((gridEquiv n).symm a).2.1, ((gridEquiv n).symm a).2.2))
  have c3 := hdite_card (0 < ((gridEquiv n).symm a).2.1.val)
    (fun h ↦ gridEquiv n (((gridEquiv n).symm a).1,
      ⟨((gridEquiv n).symm a).2.1.val - 1, by omega⟩, ((gridEquiv n).symm a).2.2))
  have c4 := hdite_card (((gridEquiv n).symm a).2.1.val + 1 < n)
    (fun h ↦ gridEquiv n (((gridEquiv n).symm a).1,
      ⟨((gridEquiv n).symm a).2.1.val + 1, h⟩, ((gridEquiv n).symm a).2.2))
  have c5 := hdite_card (0 < ((gridEquiv n).symm a).2.2.val)
    (fun h ↦ gridEquiv n (((gridEquiv n).symm a).1,
      ((gridEquiv n).symm a).2.1, ⟨((gridEquiv n).symm a).2.2.val - 1, by omega⟩))
  have c6 := hdite_card (((gridEquiv n).symm a).2.2.val + 1 < n)
    (fun h ↦ gridEquiv n (((gridEquiv n).symm a).1,
      ((gridEquiv n).symm a).2.1, ⟨((gridEquiv n).symm a).2.2.val + 1, h⟩))
  omega

/-- General 7-point stencil expansion of `(G *ᵥ u) (gridEquiv n p)` at any cell `p` (interior or
boundary). -/
theorem poissonMatrix_mulVec_apply {n : ℕ} (P : Poisson3DParams n) (u : Fin (n ^ 3) → ℝ)
    (p : Fin n × Fin n × Fin n) :
    (poissonMatrix P *ᵥ u) (gridEquiv n p) =
      (((P.kXMinus p + P.kXPlus p) * u (gridEquiv n p)
        - (if h : 0 < p.1.val then
            P.kXMinus p * u (gridEquiv n (⟨p.1.val - 1, by omega⟩, p.2.1, p.2.2)) else 0)
        - (if h : p.1.val + 1 < n then
            P.kXPlus p * u (gridEquiv n (⟨p.1.val + 1, h⟩, p.2.1, p.2.2)) else 0)) +
       ((P.kYMinus p + P.kYPlus p) * u (gridEquiv n p)
        - (if h : 0 < p.2.1.val then
            P.kYMinus p * u (gridEquiv n (p.1, ⟨p.2.1.val - 1, by omega⟩, p.2.2)) else 0)
        - (if h : p.2.1.val + 1 < n then
            P.kYPlus p * u (gridEquiv n (p.1, ⟨p.2.1.val + 1, h⟩, p.2.2)) else 0)) +
       ((P.kZMinus p + P.kZPlus p) * u (gridEquiv n p)
        - (if h : 0 < p.2.2.val then
            P.kZMinus p * u (gridEquiv n (p.1, p.2.1, ⟨p.2.2.val - 1, by omega⟩)) else 0)
        - (if h : p.2.2.val + 1 < n then
            P.kZPlus p * u (gridEquiv n (p.1, p.2.1, ⟨p.2.2.val + 1, h⟩))
          else 0))) * P.invDxSq := by
  let a := gridEquiv n p
  have hsub : ∀ b : Fin (n ^ 3),
      b ∉ insert a (stencilNeighbors a) → poissonMatrix P a b * u b = 0 := by
    intro b hb
    rw [Finset.mem_insert, mem_stencilNeighbors_iff] at hb
    push Not at hb
    rw [poissonMatrix_eq_zero_of_not_adj P (Ne.symm hb.1) hb.2, zero_mul]
  rw [Matrix.mulVec, dotProduct,
    ← Finset.sum_subset (Finset.subset_univ (insert a (stencilNeighbors a)))
      (fun b _ hb ↦ hsub b hb)]
  have ha_not : a ∉ stencilNeighbors a := by
    rw [mem_stencilNeighbors_iff]
    exact gridAdj_irrefl _
  rw [Finset.sum_insert ha_not]
  have hdiag : poissonMatrix P a a * u a =
      ((P.kXMinus p + P.kXPlus p) * u a + (P.kYMinus p + P.kYPlus p) * u a +
       (P.kZMinus p + P.kZPlus p) * u a) * P.invDxSq := by
    rw [poissonMatrix_diag, show (gridEquiv n).symm a = p from (gridEquiv n).symm_apply_apply p]
    ring
  let sXM : Finset (Fin (n ^ 3)) :=
    if h : 0 < p.1.val then {gridEquiv n (⟨p.1.val - 1, by omega⟩, p.2.1, p.2.2)} else ∅
  let sXP : Finset (Fin (n ^ 3)) :=
    if h : p.1.val + 1 < n then {gridEquiv n (⟨p.1.val + 1, h⟩, p.2.1, p.2.2)} else ∅
  let sYM : Finset (Fin (n ^ 3)) :=
    if h : 0 < p.2.1.val then {gridEquiv n (p.1, ⟨p.2.1.val - 1, by omega⟩, p.2.2)} else ∅
  let sYP : Finset (Fin (n ^ 3)) :=
    if h : p.2.1.val + 1 < n then {gridEquiv n (p.1, ⟨p.2.1.val + 1, h⟩, p.2.2)} else ∅
  let sZM : Finset (Fin (n ^ 3)) :=
    if h : 0 < p.2.2.val then {gridEquiv n (p.1, p.2.1, ⟨p.2.2.val - 1, by omega⟩)} else ∅
  let sZP : Finset (Fin (n ^ 3)) :=
    if h : p.2.2.val + 1 < n then {gridEquiv n (p.1, p.2.1, ⟨p.2.2.val + 1, h⟩)} else ∅
  have hnb_eq : stencilNeighbors a = ((((sXM ∪ sXP) ∪ sYM) ∪ sYP) ∪ sZM) ∪ sZP := by
    unfold stencilNeighbors
    rw [show (gridEquiv n).symm a = p from (gridEquiv n).symm_apply_apply p]
    rfl
  have hdisj : ∀ (S T : Finset (Fin (n ^ 3))),
      (∀ x ∈ S, ∀ y ∈ T, (gridEquiv n).symm x ≠ (gridEquiv n).symm y) → Disjoint S T := by
    intro S T hST
    rw [Finset.disjoint_left]
    intro x hxS hxT
    exact hST x hxS x hxT rfl
  have hmem_sXM : ∀ x ∈ sXM, ((gridEquiv n).symm x).1.val + 1 = p.1.val ∧
      ((gridEquiv n).symm x).2.1.val = p.2.1.val ∧ ((gridEquiv n).symm x).2.2.val = p.2.2.val := by
    intro x hx; simp only [sXM] at hx; split_ifs at hx with h
    · rw [Finset.mem_singleton] at hx; subst hx; rw [Equiv.symm_apply_apply]; dsimp only; omega
    · simp at hx
  have hmem_sXP : ∀ x ∈ sXP, ((gridEquiv n).symm x).1.val = p.1.val + 1 ∧
      ((gridEquiv n).symm x).2.1.val = p.2.1.val ∧ ((gridEquiv n).symm x).2.2.val = p.2.2.val := by
    intro x hx; simp only [sXP] at hx; split_ifs at hx with h
    · rw [Finset.mem_singleton] at hx; subst hx; rw [Equiv.symm_apply_apply]; exact ⟨rfl, rfl, rfl⟩
    · simp at hx
  have hmem_sYM : ∀ x ∈ sYM, ((gridEquiv n).symm x).1.val = p.1.val ∧
      ((gridEquiv n).symm x).2.1.val + 1 = p.2.1.val ∧
      ((gridEquiv n).symm x).2.2.val = p.2.2.val := by
    intro x hx; simp only [sYM] at hx; split_ifs at hx with h
    · rw [Finset.mem_singleton] at hx; subst hx; rw [Equiv.symm_apply_apply]; dsimp only; omega
    · simp at hx
  have hmem_sYP : ∀ x ∈ sYP, ((gridEquiv n).symm x).1.val = p.1.val ∧
      ((gridEquiv n).symm x).2.1.val = p.2.1.val + 1 ∧
      ((gridEquiv n).symm x).2.2.val = p.2.2.val := by
    intro x hx; simp only [sYP] at hx; split_ifs at hx with h
    · rw [Finset.mem_singleton] at hx; subst hx; rw [Equiv.symm_apply_apply]; exact ⟨rfl, rfl, rfl⟩
    · simp at hx
  have hmem_sZM : ∀ x ∈ sZM, ((gridEquiv n).symm x).1.val = p.1.val ∧
      ((gridEquiv n).symm x).2.1.val = p.2.1.val ∧
      ((gridEquiv n).symm x).2.2.val + 1 = p.2.2.val := by
    intro x hx; simp only [sZM] at hx; split_ifs at hx with h
    · rw [Finset.mem_singleton] at hx; subst hx; rw [Equiv.symm_apply_apply]; dsimp only; omega
    · simp at hx
  have hmem_sZP : ∀ x ∈ sZP, ((gridEquiv n).symm x).1.val = p.1.val ∧
      ((gridEquiv n).symm x).2.1.val = p.2.1.val ∧
      ((gridEquiv n).symm x).2.2.val = p.2.2.val + 1 := by
    intro x hx; simp only [sZP] at hx; split_ifs at hx with h
    · rw [Finset.mem_singleton] at hx; subst hx; rw [Equiv.symm_apply_apply]; exact ⟨rfl, rfl, rfl⟩
    · simp at hx
  have hd1 : Disjoint sXM sXP := hdisj _ _ fun x hx y hy heq ↦ by
    have hx' := hmem_sXM x hx; rw [heq] at hx'; have hy' := hmem_sXP y hy; omega
  have hd2 : Disjoint (sXM ∪ sXP) sYM := hdisj _ _ fun x hx y hy heq ↦ by
    have hy' := hmem_sYM y hy
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · have hx' := hmem_sXM x hx; rw [heq] at hx'; omega
    · have hx' := hmem_sXP x hx; rw [heq] at hx'; omega
  have hd3 : Disjoint ((sXM ∪ sXP) ∪ sYM) sYP := hdisj _ _ fun x hx y hy heq ↦ by
    have hy' := hmem_sYP y hy
    simp only [Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · have hx' := hmem_sXM x hx; rw [heq] at hx'; omega
    · have hx' := hmem_sXP x hx; rw [heq] at hx'; omega
    · have hx' := hmem_sYM x hx; rw [heq] at hx'; omega
  have hd4 : Disjoint (((sXM ∪ sXP) ∪ sYM) ∪ sYP) sZM := hdisj _ _ fun x hx y hy heq ↦ by
    have hy' := hmem_sZM y hy
    simp only [Finset.mem_union] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · have hx' := hmem_sXM x hx; rw [heq] at hx'; omega
    · have hx' := hmem_sXP x hx; rw [heq] at hx'; omega
    · have hx' := hmem_sYM x hx; rw [heq] at hx'; omega
    · have hx' := hmem_sYP x hx; rw [heq] at hx'; omega
  have hd5 : Disjoint ((((sXM ∪ sXP) ∪ sYM) ∪ sYP) ∪ sZM) sZP := hdisj _ _ fun x hx y hy heq ↦ by
    have hy' := hmem_sZP y hy
    simp only [Finset.mem_union] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · have hx' := hmem_sXM x hx; rw [heq] at hx'; omega
    · have hx' := hmem_sXP x hx; rw [heq] at hx'; omega
    · have hx' := hmem_sYM x hx; rw [heq] at hx'; omega
    · have hx' := hmem_sYP x hx; rw [heq] at hx'; omega
    · have hx' := hmem_sZM x hx; rw [heq] at hx'; omega
  rw [hnb_eq, Finset.sum_union hd5, Finset.sum_union hd4, Finset.sum_union hd3,
    Finset.sum_union hd2, Finset.sum_union hd1]
  have hsXM : ∑ b ∈ sXM, poissonMatrix P a b * u b =
      -(if h : 0 < p.1.val then
          P.kXMinus p * u (gridEquiv n (⟨p.1.val - 1, by omega⟩, p.2.1, p.2.2)) else 0) *
        P.invDxSq := by
    simp only [sXM]; split_ifs with h
    · rw [Finset.sum_singleton, poissonMatrix_offDiag_of_adj P]
      · simp only [a, Equiv.symm_apply_apply, Poisson3DParams.kXMinus, h, ↓reduceDIte,
          P.kFace_symm p]
        ring
      · simp only [a, Equiv.symm_apply_apply]
        exact Or.inl ⟨Or.inr (by dsimp only; omega), rfl, rfl⟩
    · simp
  have hsXP : ∑ b ∈ sXP, poissonMatrix P a b * u b =
      -(if h : p.1.val + 1 < n then
          P.kXPlus p * u (gridEquiv n (⟨p.1.val + 1, h⟩, p.2.1, p.2.2)) else 0) * P.invDxSq := by
    simp only [sXP]; split_ifs with h
    · rw [Finset.sum_singleton, poissonMatrix_offDiag_of_adj P]
      · simp only [a, Equiv.symm_apply_apply, Poisson3DParams.kXPlus, h, ↓reduceDIte]
        ring
      · simp only [a, Equiv.symm_apply_apply]
        exact Or.inl ⟨Or.inl rfl, rfl, rfl⟩
    · simp
  have hsYM : ∑ b ∈ sYM, poissonMatrix P a b * u b =
      -(if h : 0 < p.2.1.val then
          P.kYMinus p * u (gridEquiv n (p.1, ⟨p.2.1.val - 1, by omega⟩, p.2.2)) else 0) *
        P.invDxSq := by
    simp only [sYM]; split_ifs with h
    · rw [Finset.sum_singleton, poissonMatrix_offDiag_of_adj P]
      · simp only [a, Equiv.symm_apply_apply, Poisson3DParams.kYMinus, h, ↓reduceDIte,
          P.kFace_symm p]
        ring
      · simp only [a, Equiv.symm_apply_apply]
        exact Or.inr (Or.inl ⟨rfl, Or.inr (by dsimp only; omega), rfl⟩)
    · simp
  have hsYP : ∑ b ∈ sYP, poissonMatrix P a b * u b =
      -(if h : p.2.1.val + 1 < n then
          P.kYPlus p * u (gridEquiv n (p.1, ⟨p.2.1.val + 1, h⟩, p.2.2)) else 0) * P.invDxSq := by
    simp only [sYP]; split_ifs with h
    · rw [Finset.sum_singleton, poissonMatrix_offDiag_of_adj P]
      · simp only [a, Equiv.symm_apply_apply, Poisson3DParams.kYPlus, h, ↓reduceDIte]
        ring
      · simp only [a, Equiv.symm_apply_apply]
        exact Or.inr (Or.inl ⟨rfl, Or.inl rfl, rfl⟩)
    · simp
  have hsZM : ∑ b ∈ sZM, poissonMatrix P a b * u b =
      -(if h : 0 < p.2.2.val then
          P.kZMinus p * u (gridEquiv n (p.1, p.2.1, ⟨p.2.2.val - 1, by omega⟩)) else 0) *
        P.invDxSq := by
    simp only [sZM]; split_ifs with h
    · rw [Finset.sum_singleton, poissonMatrix_offDiag_of_adj P]
      · simp only [a, Equiv.symm_apply_apply, Poisson3DParams.kZMinus, h, ↓reduceDIte,
          P.kFace_symm p]
        ring
      · simp only [a, Equiv.symm_apply_apply]
        exact Or.inr (Or.inr ⟨rfl, rfl, Or.inr (by dsimp only; omega)⟩)
    · simp
  have hsZP : ∑ b ∈ sZP, poissonMatrix P a b * u b =
      -(if h : p.2.2.val + 1 < n then
          P.kZPlus p * u (gridEquiv n (p.1, p.2.1, ⟨p.2.2.val + 1, h⟩)) else 0) * P.invDxSq := by
    simp only [sZP]; split_ifs with h
    · rw [Finset.sum_singleton, poissonMatrix_offDiag_of_adj P]
      · simp only [a, Equiv.symm_apply_apply, Poisson3DParams.kZPlus, h, ↓reduceDIte]
        ring
      · simp only [a, Equiv.symm_apply_apply]
        exact Or.inr (Or.inr ⟨rfl, rfl, Or.inl rfl⟩)
    · simp
  rw [hdiag, hsXM, hsXP, hsYM, hsYP, hsZM, hsZP]
  ring

/-- Explicit 7-point stencil evaluation of `(G *ᵥ h) a` at an interior cell `0 < i, j, k < n - 1`,
matching `eq:pde-discrete-3d` with overall sign flip (`main.tex:114-125, 201`). -/
theorem poissonMatrix_mulVec_interior {n : ℕ} (P : Poisson3DParams n) (h : Fin (n ^ 3) → ℝ)
    (i j k : Fin n) (hi0 : 0 < i.val) (hi1 : i.val + 1 < n)
    (hj0 : 0 < j.val) (hj1 : j.val + 1 < n)
    (hk0 : 0 < k.val) (hk1 : k.val + 1 < n) :
    let p : Fin n × Fin n × Fin n := (i, j, k)
    let xm : Fin n × Fin n × Fin n := (⟨i.val - 1, by omega⟩, j, k)
    let xp : Fin n × Fin n × Fin n := (⟨i.val + 1, hi1⟩, j, k)
    let ym : Fin n × Fin n × Fin n := (i, ⟨j.val - 1, by omega⟩, k)
    let yp : Fin n × Fin n × Fin n := (i, ⟨j.val + 1, hj1⟩, k)
    let zm : Fin n × Fin n × Fin n := (i, j, ⟨k.val - 1, by omega⟩)
    let zp : Fin n × Fin n × Fin n := (i, j, ⟨k.val + 1, hk1⟩)
    (poissonMatrix P *ᵥ h) (gridEquiv n p) =
      (P.kFace xm p * (h (gridEquiv n p) - h (gridEquiv n xm)) +
       P.kFace p xp * (h (gridEquiv n p) - h (gridEquiv n xp)) +
       P.kFace ym p * (h (gridEquiv n p) - h (gridEquiv n ym)) +
       P.kFace p yp * (h (gridEquiv n p) - h (gridEquiv n yp)) +
       P.kFace zm p * (h (gridEquiv n p) - h (gridEquiv n zm)) +
       P.kFace p zp * (h (gridEquiv n p) - h (gridEquiv n zp))) * P.invDxSq := by
  intro p xm xp ym yp zm zp
  rw [poissonMatrix_mulVec_apply P h p]
  simp only [p, xm, xp, ym, yp, zm, zp, Poisson3DParams.kXMinus, Poisson3DParams.kXPlus,
    Poisson3DParams.kYMinus, Poisson3DParams.kYPlus, Poisson3DParams.kZMinus,
    Poisson3DParams.kZPlus, hi0, hi1, hj0, hj1, hk0, hk1, ↓reduceDIte]
  ring

/-- Every row of `G` has at most 7 nonzero entries (`main.tex:203, 591`). -/
theorem poissonMatrix_row_sparsity_le_seven {n : ℕ} (P : Poisson3DParams n) (a : Fin (n ^ 3)) :
    (Finset.univ.filter fun b ↦ poissonMatrix P a b ≠ 0).card ≤ 7 := by
  have hsub : (Finset.univ.filter fun b ↦ poissonMatrix P a b ≠ 0) ⊆
      insert a (stencilNeighbors a) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [Finset.mem_insert, mem_stencilNeighbors_iff]
    by_contra h
    push Not at h
    exact hb (poissonMatrix_eq_zero_of_not_adj P (Ne.symm h.1) h.2)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans (by have := card_stencilNeighbors_le_six a; omega))

/-- Every column of `G` has at most 7 nonzero entries (`main.tex:591`). -/
theorem poissonMatrix_col_sparsity_le_seven {n : ℕ} (P : Poisson3DParams n) (b : Fin (n ^ 3)) :
    (Finset.univ.filter fun a ↦ poissonMatrix P a b ≠ 0).card ≤ 7 := by
  have hsymm : ∀ a, poissonMatrix P a b = poissonMatrix P b a := fun a ↦ by
    have h := congrFun (congrFun (poissonMatrix_isHermitian P).eq a) b
    simpa [Matrix.conjTranspose_apply] using h.symm
  simpa only [hsymm] using poissonMatrix_row_sparsity_le_seven P b

/-- The spectral norm of a Hermitian matrix equals the sup-norm of its eigenvalues. -/
theorem l2_opNorm_eq_norm_eigenvalues {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    ‖A‖ = ‖hA.eigenvalues‖ := by
  have hspec := hA.spectral_theorem
  set U : Matrix ι ι 𝕜 := hA.eigenvectorUnitary.1
  set D : Matrix ι ι 𝕜 := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hUstarU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hU_le : ‖U‖ ≤ 1 := by
    have hmul : ‖Uᴴ * U‖ = ‖U‖ * ‖U‖ := Matrix.l2_opNorm_conjTranspose_mul_self U
    rw [hUstarU] at hmul
    have hle : ‖U‖ * ‖U‖ ≤ 1 := by rw [← hmul]; exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg U]
  have hUstar_le : ‖Uᴴ‖ ≤ 1 := by
    rwa [Matrix.l2_opNorm_conjTranspose]
  have hA_eq : A = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec
  have hD_eq : D = Uᴴ * A * U := by
    simpa [U, D, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using
      hA.conjStarAlgAut_star_eigenvectorUnitary.symm
  have hAD : ‖A‖ ≤ ‖D‖ := by
    calc
      ‖A‖ = ‖U * D * Uᴴ‖ := by rw [hA_eq]
      _ ≤ ‖U * D‖ * ‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U‖ * ‖D‖) * ‖Uᴴ‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * ‖D‖) * 1 := by gcongr
      _ = ‖D‖ := by ring
  have hDA : ‖D‖ ≤ ‖A‖ := by
    calc
      ‖D‖ = ‖Uᴴ * A * U‖ := by rw [hD_eq]
      _ ≤ ‖Uᴴ * A‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Uᴴ‖ * ‖A‖) * ‖U‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * ‖A‖) * 1 := by gcongr
      _ = ‖A‖ := by ring
  have hnorm_eq : ‖A‖ = ‖D‖ := le_antisymm hAD hDA
  rw [hnorm_eq, Matrix.l2_opNorm_diagonal]
  simp only [Pi.norm_def]
  congr 1
  refine Finset.sup_congr rfl fun b _ ↦ ?_
  rw [← NNReal.coe_inj]
  simp

/-- Every eigenvalue of `G` satisfies `|λ| ≤ 12 k_max · n² / L²` by Gershgorin's circle theorem
(`Mathlib.LinearAlgebra.Matrix.Gershgorin`). -/
theorem poissonMatrix_eigenvalue_abs_le {n : ℕ} (P : Poisson3DParams n) (hn : 0 < n)
    (i : Fin (n ^ 3)) :
    |(poissonMatrix_isHermitian P).eigenvalues i| ≤ 12 * P.kMax * (n : ℝ) ^ 2 / P.L ^ 2 := by
  have hA := poissonMatrix_isHermitian P
  set μ := hA.eigenvalues i
  have hv_ne : (⇑(hA.eigenvectorBasis i) : Fin (n ^ 3) → ℝ) ≠ 0 := by
    intro h0
    have hnorm : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    have hzero : hA.eigenvectorBasis i = 0 := by
      ext x
      exact congrFun h0 x
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  have hμ : Module.End.HasEigenvalue (Matrix.toLin' (poissonMatrix P)) μ := by
    rw [Module.End.hasEigenvalue_iff]
    intro hbot
    apply hv_ne
    have hmem : ⇑(hA.eigenvectorBasis i) ∈
        Module.End.eigenspace (Matrix.toLin' (poissonMatrix P)) μ :=
      Module.End.mem_eigenspace_iff.mpr (hA.mulVec_eigenvectorBasis i)
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  obtain ⟨a, ha⟩ := eigenvalue_mem_ball hμ
  rw [Metric.mem_closedBall, dist_eq_norm] at ha
  have hμ_le : ‖μ‖ ≤ ‖poissonMatrix P a a‖ +
      ∑ b ∈ Finset.univ.erase a, ‖poissonMatrix P a b‖ := by
    have htri := norm_add_le (μ - poissonMatrix P a a) (poissonMatrix P a a)
    simp only [sub_add_cancel] at htri
    linarith
  have hdiag_le : ‖poissonMatrix P a a‖ ≤ 6 * P.kMax * P.invDxSq := by
    rw [poissonMatrix_diag]
    have hge := P.kFace_ge_kMin_all ((gridEquiv n).symm a)
    have hle := P.kFace_le_kMax_all ((gridEquiv n).symm a)
    have hkMin := P.hkMin_pos
    have h1 : 0 ≤ P.invDxSq := P.invDxSq_nonneg
    have hnonneg : 0 ≤ (P.kXMinus ((gridEquiv n).symm a) + P.kXPlus ((gridEquiv n).symm a) +
        P.kYMinus ((gridEquiv n).symm a) + P.kYPlus ((gridEquiv n).symm a) +
        P.kZMinus ((gridEquiv n).symm a) + P.kZPlus ((gridEquiv n).symm a)) * P.invDxSq := by
      nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    nlinarith
  have hoff_le : ∑ b ∈ Finset.univ.erase a, ‖poissonMatrix P a b‖ ≤ 6 * P.kMax * P.invDxSq := by
    have hsub : ∀ b ∈ Finset.univ.erase a,
        b ∉ stencilNeighbors a → ‖poissonMatrix P a b‖ = 0 := by
      intro b hb hns
      rw [Finset.mem_erase] at hb
      rw [mem_stencilNeighbors_iff] at hns
      rw [poissonMatrix_eq_zero_of_not_adj P (Ne.symm hb.1) hns, norm_zero]
    have hsum_eq : ∑ b ∈ Finset.univ.erase a, ‖poissonMatrix P a b‖ =
        ∑ b ∈ stencilNeighbors a, ‖poissonMatrix P a b‖ := by
      have hss : stencilNeighbors a ⊆ Finset.univ.erase a := by
        intro b hb
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro hba
        subst hba
        rw [mem_stencilNeighbors_iff] at hb
        exact gridAdj_irrefl _ hb
      exact (Finset.sum_subset hss hsub).symm
    rw [hsum_eq]
    calc
      ∑ b ∈ stencilNeighbors a, ‖poissonMatrix P a b‖
        ≤ ∑ _b ∈ stencilNeighbors a, P.kMax * P.invDxSq := by
          apply Finset.sum_le_sum
          intro b hb
          rw [mem_stencilNeighbors_iff] at hb
          rw [poissonMatrix_offDiag_of_adj P hb, Real.norm_eq_abs, abs_mul, abs_neg]
          have hge := P.kFace_ge ((gridEquiv n).symm a) ((gridEquiv n).symm b)
          have hle := P.kFace_le ((gridEquiv n).symm a) ((gridEquiv n).symm b)
          have hk0 : 0 ≤ P.kFace ((gridEquiv n).symm a) ((gridEquiv n).symm b) :=
            le_trans (le_of_lt P.hkMin_pos) hge
          rw [abs_of_nonneg hk0, abs_of_nonneg P.invDxSq_nonneg]
          exact mul_le_mul_of_nonneg_right hle P.invDxSq_nonneg
      _ = ((stencilNeighbors a).card : ℝ) * (P.kMax * P.invDxSq) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 6 * (P.kMax * P.invDxSq) := by
          have hcard : ((stencilNeighbors a).card : ℝ) ≤ 6 := by
            exact_mod_cast card_stencilNeighbors_le_six a
          have hkmax : 0 ≤ P.kMax * P.invDxSq :=
            mul_nonneg (le_of_lt (P.kMax_pos hn)) P.invDxSq_nonneg
          exact mul_le_mul_of_nonneg_right hcard hkmax
      _ = 6 * P.kMax * P.invDxSq := by ring
  have htot : |μ| ≤ 12 * P.kMax * P.invDxSq := by
    rw [← Real.norm_eq_abs]
    linarith
  calc
    |μ| ≤ 12 * P.kMax * P.invDxSq := htot
    _ = 12 * P.kMax * (n : ℝ) ^ 2 / P.L ^ 2 := by
      unfold Poisson3DParams.invDxSq
      ring

/-- Spectral norm upper bound `‖G‖ ≤ 12 k_max · n² / L²` via Gershgorin's circle theorem
(`eq:||G||_bound`, `main.tex:249`). -/
theorem poissonMatrix_l2_opNorm_le {n : ℕ} (P : Poisson3DParams n) (hn : 0 < n) :
    ‖poissonMatrix P‖ ≤ 12 * P.kMax * (n : ℝ) ^ 2 / P.L ^ 2 := by
  rw [l2_opNorm_eq_norm_eigenvalues (poissonMatrix_isHermitian P)]
  have hnonneg : 0 ≤ 12 * P.kMax * (n : ℝ) ^ 2 / P.L ^ 2 := by
    have h1 := P.kMax_pos hn
    have h2 := P.hL
    positivity
  rw [pi_norm_le_iff_of_nonneg hnonneg]
  intro i
  rw [Real.norm_eq_abs]
  exact poissonMatrix_eigenvalue_abs_le P hn i

/-- Fractional-power form `((n³ : ℝ))^(2/3) = n²`, matching `12 k_max · N^{2/3} / L²`. -/
theorem nat_cube_rpow_two_thirds (n : ℕ) :
    ((n ^ 3 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ 2 := by
  rw [Nat.cast_pow]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul hn]
  norm_num

/-- Rescaled matrix spectral norm bound `‖G'‖ ≤ 1` (`eq:bound_on_G'_norm`, `main.tex:262`). -/
theorem normalizedPoissonMatrix_l2_opNorm_le_one {n : ℕ} (P : Poisson3DParams n) (hn : 0 < n) :
    ‖normalizedPoissonMatrix P‖ ≤ 1 := by
  have hscale_pos : 0 < P.aMax * (n : ℝ) ^ 2 := by
    have h1 := P.aMax_pos hn
    have h2 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  unfold normalizedPoissonMatrix
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hscale_pos)]
  rw [inv_mul_le_iff₀ hscale_pos, mul_one]
  have heq : P.aMax * (n : ℝ) ^ 2 = 12 * P.kMax * (n : ℝ) ^ 2 / P.L ^ 2 := by
    unfold Poisson3DParams.aMax
    ring
  rw [heq]
  exact poissonMatrix_l2_opNorm_le P hn

/-- Entrywise bound `|G'_{ij}| ≤ 1` (`main.tex:744`), via `TauCeti.Analysis.Matrix.L2OpNorm`. -/
theorem normalizedPoissonMatrix_entry_abs_le_one {n : ℕ} (P : Poisson3DParams n) (hn : 0 < n)
    (a b : Fin (n ^ 3)) :
    |normalizedPoissonMatrix P a b| ≤ 1 := by
  have h := Matrix.norm_apply_le_l2_opNorm (normalizedPoissonMatrix P) a b
  rw [Real.norm_eq_abs] at h
  exact h.trans (normalizedPoissonMatrix_l2_opNorm_le_one P hn)

/-! ### 5. Bound on Distinct Nonzero Entries `D = O(F¹²)` (`eq:distinct_elements_vs_F`) -/

/-- The finite set of distinct nonzero entries of a matrix `A`. -/
noncomputable def distinctNonzeroEntries {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    Finset ℝ := by
  classical
  exact ((Finset.univ ×ˢ Finset.univ).image fun p : ι × ι ↦ A p.1 p.2).filter (· ≠ 0)

/-- Membership criterion for `distinctNonzeroEntries`. -/
theorem mem_distinctNonzeroEntries {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {x : ℝ} :
    x ∈ distinctNonzeroEntries A ↔ (∃ a b : ι, A a b = x) ∧ x ≠ 0 := by
  classical
  simp only [distinctNonzeroEntries, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, and_self, true_and, Prod.exists]

/-- **Section 4 Distinct-Entry Bound (`eq:distinct_elements_vs_F`, `main.tex:293-299`)**: if the
cell permeability `k` takes values in a finite set `S` of cardinality `F`, then the number `D` of
distinct nonzero entries of `G` satisfies `D ≤ F¹² + F²` (hence `D ≤ 2 F¹²` for `F ≥ 1`). -/
theorem distinct_nonzero_entries_le {n : ℕ} (P : Poisson3DParams n) (S : Finset ℝ)
    (hS : ∀ p, P.k p ∈ S) :
    (distinctNonzeroEntries (poissonMatrix P)).card ≤ S.card ^ 12 + S.card ^ 2 := by
  classical
  let ifaceVals : Finset ℝ := (S ×ˢ S).image fun xy ↦ P.iface xy.1 xy.2
  have hiface_card : ifaceVals.card ≤ S.card ^ 2 := by
    calc
      ifaceVals.card ≤ (S ×ˢ S).card := Finset.card_image_le
      _ = S.card * S.card := Finset.card_product S S
      _ = S.card ^ 2 := (sq S.card).symm
  have hface_mem : ∀ p q, P.kFace p q ∈ ifaceVals := fun p q ↦
    Finset.mem_image.mpr ⟨(P.k p, P.k q), Finset.mem_product.mpr ⟨hS p, hS q⟩, rfl⟩
  have hk_mem : ∀ p, P.k p ∈ ifaceVals := fun p ↦ by
    rw [← P.kFace_self p]
    exact hface_mem p p
  have hsix_mem : ∀ p, P.kXMinus p ∈ ifaceVals ∧ P.kXPlus p ∈ ifaceVals ∧
      P.kYMinus p ∈ ifaceVals ∧ P.kYPlus p ∈ ifaceVals ∧
      P.kZMinus p ∈ ifaceVals ∧ P.kZPlus p ∈ ifaceVals := by
    intro p
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Poisson3DParams.kXMinus
      split_ifs
      · exact hface_mem _ _
      · exact hk_mem p
    · unfold Poisson3DParams.kXPlus
      split_ifs
      · exact hface_mem _ _
      · exact hk_mem p
    · unfold Poisson3DParams.kYMinus
      split_ifs
      · exact hface_mem _ _
      · exact hk_mem p
    · unfold Poisson3DParams.kYPlus
      split_ifs
      · exact hface_mem _ _
      · exact hk_mem p
    · unfold Poisson3DParams.kZMinus
      split_ifs
      · exact hface_mem _ _
      · exact hk_mem p
    · unfold Poisson3DParams.kZPlus
      split_ifs
      · exact hface_mem _ _
      · exact hk_mem p
  let sixTuples : Finset (Fin 6 → ℝ) := Fintype.piFinset fun _ : Fin 6 ↦ ifaceVals
  let diagSet : Finset ℝ :=
    sixTuples.image fun t ↦ (t 0 + t 1 + t 2 + t 3 + t 4 + t 5) * P.invDxSq
  let offDiagSet : Finset ℝ := ifaceVals.image fun v ↦ -v * P.invDxSq
  have hsub : distinctNonzeroEntries (poissonMatrix P) ⊆ diagSet ∪ offDiagSet := by
    intro x hx
    simp only [distinctNonzeroEntries, Finset.mem_filter, Finset.mem_image,
      Finset.mem_product, Finset.mem_univ, and_self, true_and] at hx
    rcases hx with ⟨⟨⟨a, b⟩, rfl⟩, hne⟩
    rw [Finset.mem_union]
    by_cases hab : a = b
    · left
      subst hab
      rw [poissonMatrix_diag]
      let p := (gridEquiv n).symm a
      let t : Fin 6 → ℝ := ![P.kXMinus p, P.kXPlus p, P.kYMinus p,
        P.kYPlus p, P.kZMinus p, P.kZPlus p]
      have ht : t ∈ sixTuples := by
        rw [Fintype.mem_piFinset]
        intro idx
        have h6 := hsix_mem p
        fin_cases idx <;> simp [t, h6]
      exact Finset.mem_image.mpr ⟨t, ht, by simp [t, p]⟩
    · right
      by_cases hadj : GridAdj ((gridEquiv n).symm a) ((gridEquiv n).symm b)
      · rw [poissonMatrix_offDiag_of_adj P hadj]
        exact Finset.mem_image.mpr ⟨_, hface_mem _ _, rfl⟩
      · exfalso
        exact hne (poissonMatrix_eq_zero_of_not_adj P hab hadj)
  have hdiag_card : diagSet.card ≤ S.card ^ 12 := by
    calc
      diagSet.card ≤ sixTuples.card := Finset.card_image_le
      _ = ifaceVals.card ^ 6 := by
        rw [Fintype.card_piFinset]
        simp
      _ ≤ (S.card ^ 2) ^ 6 := Nat.pow_le_pow_left hiface_card 6
      _ = S.card ^ 12 := by ring
  have hoff_card : offDiagSet.card ≤ S.card ^ 2 :=
    Finset.card_image_le.trans hiface_card
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le diagSet offDiagSet).trans (Nat.add_le_add hdiag_card hoff_card))

/-- Distinct nonzero entries of `G'` satisfy the same `F¹² + F²` bound (`main.tex:297`). -/
theorem distinct_nonzero_entries_normalized_le {n : ℕ} (P : Poisson3DParams n)
    (S : Finset ℝ) (hS : ∀ p, P.k p ∈ S) :
    (distinctNonzeroEntries (normalizedPoissonMatrix P)).card ≤ S.card ^ 12 + S.card ^ 2 := by
  classical
  have hsub : distinctNonzeroEntries (normalizedPoissonMatrix P) ⊆
      (distinctNonzeroEntries (poissonMatrix P)).image
        (fun x ↦ (P.aMax * (n : ℝ) ^ 2)⁻¹ * x) := by
    intro y hy
    simp only [distinctNonzeroEntries, Finset.mem_filter, Finset.mem_image,
      Finset.mem_product, Finset.mem_univ, and_self, true_and] at hy ⊢
    rcases hy with ⟨⟨⟨a, b⟩, rfl⟩, hne⟩
    refine ⟨poissonMatrix P a b, ⟨⟨(a, b), rfl⟩, ?_⟩, rfl⟩
    intro h0
    apply hne
    simp [normalizedPoissonMatrix, h0]
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (distinct_nonzero_entries_le P S hS))

/-- Asymptotic form `D(F) = O(F¹²)` (`eq:distinct_elements_vs_F`, `main.tex:297`). -/
theorem distinct_nonzero_entries_isBigO {D : ℕ → ℕ}
    (hD : ∀ F, D F ≤ F ^ 12 + F ^ 2) :
    Asymptotics.IsBigO Filter.atTop (fun F : ℕ ↦ (D F : ℝ)) (fun F : ℕ ↦ (F : ℝ) ^ 12) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun F hF ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  have hF1 : (1 : ℝ) ≤ F := by exact_mod_cast hF
  have hF2_le : (F : ℝ) ^ 2 ≤ (F : ℝ) ^ 12 := pow_le_pow_right₀ hF1 (by norm_num)
  have hcast : (D F : ℝ) ≤ (F : ℝ) ^ 12 + (F : ℝ) ^ 2 := by exact_mod_cast hD F
  linarith

end Papers.arxiv_2508_07125
