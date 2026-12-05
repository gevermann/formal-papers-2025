module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09661.KasteleynTheorems
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Connected.PathConnected

import Mathlib.Topology.Order.IntermediateValue

/-!
# Kasteleyn Lattice Orientations, Theorems B–C, Parity Helpers, and Arf Sign Table

Formalization of Kasteleyn's rectangular, cylindrical, and toroidal lattice orientations, Theorems
B and C, discrete polygon/cylinder parity helpers, the odd-`N` vertical-cylinder obstruction, and
the toroidal Arf sign table from Sections 3.2 and 3.4 of "Ising 100: review of solutions"
(`arXiv:2504.09661v1`). The full lattice Kasteleyn Theorems D and E (`kasteleyn_theorem_D`,
`kasteleyn_theorem_E`), unconditional lattice matching-sign theorem, and partition-function
identities are formalized in `Papers/arxiv-2504.09661/KasteleynPartition.lean`.

## Main declarations
- Section 3.2: `gridIndexEquiv`, `evenGridEquiv`, `lineSign`, `latticeKasteleynSign`,
  `kasteleynFreeSign`, `elemSquareCycle`, `kasteleyn_theorem_C`, `kasteleyn_theorem_D_step`,
  `kasteleyn_polygon_parity_step`, `gridEmbed`, `IsGridAdj`, `IsGridMatching`,
  `IsGridTransitionCycle`, `cycleTrace`, `planarCycleInterior`, `mem_planarCycleInterior`,
  `segment_gridAdj_disjoint_of_not_mem`, `kasteleyn_theorem_B_grid`, `kasteleyn_theorem_B`,
  `kasteleyn_theorem_B_nonvacuous`, `twoByTwoBoundaryCycle`,
  `planarCycleInterior_twoByTwoBoundaryCycle`, `theoremb_odd_interior_not_transitionCycle`.
- Section 3.4: `kasteleynCylSign`, `vertCylKasteleynSign`, `toroidalKasteleynSign`,
  `latticeSignMatrix`, `latticeWeightMatrix`, `latticeKasteleynMatrix`, `toroidalKasteleynMatrix`,
  `elemClass2Cycle`, `elemClass2Cycle_parity`, `elemWrapSquareCycle`, `elemWrapSquareCycle_parity`,
  `kasteleyn_cylinder_parity_step`, `no_vert_winding_transition_cycle_of_odd`, `horizWrapCount`,
  `vertWrapCount`, `horizWrapParity`, `vertWrapParity`, `arfSign`, `arf_four_sign_sum`,
  `arfSign_table`, `IsLatticeMatching`, `even_vertWrapCount_of_odd`.

## Formalization notes
See `Papers/arxiv-2504.09661/README.md` (`## Formalization Notes`) for compiled-source
discrepancies across `arXiv:2504.09661v1`. In this module, the index typo `(j - 1)M + 1` for
`(j - 1)M + i` in eq. L885 of `arXiv:2504.09661v1` is normalized to the intended bijection
`gridIndexEquiv`.
-/

public section

namespace Papers.arxiv_2504_09661

open scoped Matrix
open TauCeti Equiv

/-! ### 1. Planar Rectangular Lattice `G(M, N)`: Index Equivalences, Theorem C,
  and Theorem D Step -/

/-- Column-major indexing `(i, j) ↦ j * M + i` of the `M × N` rectangular grid (eq. L885). -/
def gridIndexEquiv (M N : ℕ) : Fin M × Fin N ≃ Fin (M * N) where
  toFun p := ⟨p.2.val * M + p.1.val, by
    have _hM : 0 < M := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 p.1
    nlinarith [p.1.isLt, p.2.isLt]⟩
  invFun k := (⟨k.val % M, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by
      have hk := k.isLt; simp [h] at hk)⟩,
    ⟨k.val / M, Nat.div_lt_of_lt_mul k.isLt⟩)
  left_inv p := by
    have hM : 0 < M := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 p.1
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · dsimp; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
    · dsimp; rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt p.1.isLt, add_zero]
  right_inv k := Fin.ext (by dsimp; rw [mul_comm, Nat.div_add_mod])

/-- Column-major indexing of the `(2 * m) × N` grid into `Fin (2 * (m * N))`. -/
def evenGridEquiv (m N : ℕ) : Fin (2 * m) × Fin N ≃ Fin (2 * (m * N)) :=
  (gridIndexEquiv (2 * m) N).trans (finCongr (by ring))

/-- Antisymmetric nearest-neighbor sign on a 1D path/cycle `Fin L` with wrap sign `s` (when
`wrap = true` and `L ≥ 3`). -/
def lineSign (L : ℕ) (wrap : Bool) (s : ℤ) (a b : Fin L) : ℤ :=
  if a.val + 1 = b.val then 1
  else if b.val + 1 = a.val then -1
  else if wrap && decide (3 ≤ L) then
    if a.val + 1 = L ∧ b.val = 0 then s
    else if b.val + 1 = L ∧ a.val = 0 then -s
    else 0
  else 0

/-- Definitional formula for `lineSign`. -/
theorem lineSign_def (L : ℕ) (wrap : Bool) (s : ℤ) (a b : Fin L) :
    lineSign L wrap s a b =
      if a.val + 1 = b.val then 1
      else if b.val + 1 = a.val then -1
      else if wrap && decide (3 ≤ L) then
        if a.val + 1 = L ∧ b.val = 0 then s
        else if b.val + 1 = L ∧ a.val = 0 then -s
        else 0
      else 0 := by rfl

/-- Antisymmetry of `lineSign`. -/
theorem lineSign_symm (L : ℕ) (wrap : Bool) (s : ℤ) (a b : Fin L) :
    lineSign L wrap s b a = -lineSign L wrap s a b := by
  unfold lineSign
  by_cases h1 : b.val + 1 = a.val
  · have h2 : ¬(a.val + 1 = b.val) := by omega
    simp [h1, h2]
  · by_cases h2 : a.val + 1 = b.val
    · simp [h1, h2]
    · by_cases hw : (wrap && decide (3 ≤ L)) = true
      · have hL3 : 3 ≤ L := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hw; exact hw.2
        simp only [h1, h2, hw, ↓reduceIte]; split_ifs <;> omega
      · simp [h1, h2, hw]

/-- Kasteleyn edge sign on `Fin M × Fin N` with optional horizontal/vertical wrap signs `s₁, s₂`
(eqs. 1000–1007, 1605, 1690). -/
def latticeKasteleynSign (M N : ℕ) (hwrap vwrap : Bool) (s₁ s₂ : ℤ)
    (u v : Fin M × Fin N) : ℤ :=
  if u.2 = v.2 then lineSign M hwrap s₁ u.1 v.1
  else if u.1 = v.1 then (-1 : ℤ) ^ (u.1.val + 1) * lineSign N vwrap s₂ u.2 v.2
  else 0
/-- Definitional formula for `latticeKasteleynSign`. -/
theorem latticeKasteleynSign_def (M N : ℕ) (hwrap vwrap : Bool) (s₁ s₂ : ℤ)
    (u v : Fin M × Fin N) :
    latticeKasteleynSign M N hwrap vwrap s₁ s₂ u v =
      if u.2 = v.2 then lineSign M hwrap s₁ u.1 v.1
      else if u.1 = v.1 then (-1 : ℤ) ^ (u.1.val + 1) * lineSign N vwrap s₂ u.2 v.2
      else 0 := by rfl
/-- Antisymmetry of `latticeKasteleynSign`. -/
theorem latticeKasteleynSign_symm (M N : ℕ) (hwrap vwrap : Bool) (s₁ s₂ : ℤ)
    (u v : Fin M × Fin N) :
    latticeKasteleynSign M N hwrap vwrap s₁ s₂ v u =
      -latticeKasteleynSign M N hwrap vwrap s₁ s₂ u v := by
  unfold latticeKasteleynSign
  by_cases h2 : u.2 = v.2
  · simp only [h2, ↓reduceIte]; exact lineSign_symm M hwrap s₁ u.1 v.1
  · by_cases h1 : u.1 = v.1
    · have h2' : v.2 ≠ u.2 := Ne.symm h2
      simp only [h2, h2', h1, ↓reduceIte]; rw [lineSign_symm]; ring
    · have h2' : v.2 ≠ u.2 := Ne.symm h2; have h1' : v.1 ≠ u.1 := Ne.symm h1
      simp only [h2, h2', h1, h1', ↓reduceIte, neg_zero]
/-- Free-BC Kasteleyn orientation on `G(M, N)` (eqs. 1000–1007): horizontal edges `+1` rightwards,
vertical edges `(-1)^(i + 1)` upwards in row `i`. -/
def kasteleynFreeSign (M N : ℕ) (u v : Fin M × Fin N) : ℤ :=
  latticeKasteleynSign M N false false 0 0 u v
/-- Antisymmetry of `kasteleynFreeSign`. -/
theorem kasteleynFreeSign_symm (M N : ℕ) (u v : Fin M × Fin N) :
    kasteleynFreeSign M N v u = -kasteleynFreeSign M N u v :=
  latticeKasteleynSign_symm M N false false 0 0 u v
/-- Clockwise elementary 4-cycle `(i, j) → (i, j+1) → (i+1, j+1) → (i+1, j)` on `G(M, N)`. -/
@[expose] def elemSquareCycle {M N : ℕ} (i : Fin (M - 1)) (j : Fin (N - 1)) :
    Fin 4 → Fin M × Fin N
  | ⟨0, _⟩ => (⟨i.val, by omega⟩, ⟨j.val, by omega⟩)
  | ⟨1, _⟩ => (⟨i.val, by omega⟩, ⟨j.val + 1, by omega⟩)
  | ⟨2, _⟩ => (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩)
  | ⟨3, _⟩ => (⟨i.val + 1, by omega⟩, ⟨j.val, by omega⟩)
/-- **Theorem C (Kasteleyn, L1178)**: every elementary unit square on `G(M, N)` has clockwise
orientation parity `-1` under `latticeKasteleynSign` (for any boundary wrap parameters). -/
theorem kasteleyn_theorem_C {M N : ℕ} (hwrap vwrap : Bool) (s₁ s₂ : ℤ)
    (i : Fin (M - 1)) (j : Fin (N - 1)) :
    cycleOrientationParity (latticeKasteleynSign M N hwrap vwrap s₁ s₂)
      (elemSquareCycle i j) = -1 := by
  rw [cycleOrientationParity_def, Fin.prod_univ_four]
  have hf0 : finNext (0 : Fin 4) = 1 := rfl
  have hf1 : finNext (1 : Fin 4) = 2 := rfl
  have hf2 : finNext (2 : Fin 4) = 3 := rfl
  have hf3 : finNext (3 : Fin 4) = 0 := rfl
  rw [hf0, hf1, hf2, hf3]
  have hs0 : latticeKasteleynSign M N hwrap vwrap s₁ s₂
      (elemSquareCycle i j 0) (elemSquareCycle i j 1) = (-1 : ℤ) ^ (i.val + 1) := by
    simp [elemSquareCycle, latticeKasteleynSign, lineSign, Fin.ext_iff]
  have hs1 : latticeKasteleynSign M N hwrap vwrap s₁ s₂
      (elemSquareCycle i j 1) (elemSquareCycle i j 2) = 1 := by
    simp [elemSquareCycle, latticeKasteleynSign, lineSign]
  have hs2 : latticeKasteleynSign M N hwrap vwrap s₁ s₂
      (elemSquareCycle i j 2) (elemSquareCycle i j 3) = (-1 : ℤ) ^ (i.val + 1) := by
    have hne1 : ¬(j.val + 1 = j.val) := by omega
    have hne2 : ¬(j.val + 1 + 1 = j.val) := by omega
    simp only [elemSquareCycle, latticeKasteleynSign, lineSign, Fin.ext_iff, hne1, hne2, ↓reduceIte]
    rw [pow_succ]; ring
  have hs3 : latticeKasteleynSign M N hwrap vwrap s₁ s₂
      (elemSquareCycle i j 3) (elemSquareCycle i j 0) = -1 := by
    have hne : ¬(i.val + 1 + 1 = i.val) := by omega
    simp [elemSquareCycle, latticeKasteleynSign, lineSign, hne]
  rw [hs0, hs1, hs2, hs3]
  have hsq : ((-1 : ℤ) ^ (i.val + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  linear_combination (-1 : ℤ) * hsq
/-- **Theorem D inductive step (L1200)**: merging two polygons sharing `c` common edges adds `c - 1`
enclosed interior vertices and flips boundary orientation parity by `(-1)^c`. -/
theorem kasteleyn_theorem_D_step (a a' c : ℕ) (p₁ p₂ : ℕ) (hc : 1 ≤ c)
    (h1 : (a : ZMod 2) = (p₁ + 1 : ZMod 2)) (h2 : (a' : ZMod 2) = (p₂ + 1 : ZMod 2)) :
    (((a + a' - c : ℤ) : ZMod 2)) = (((p₁ + p₂ + (c - 1) : ℕ) + 1 : ℕ) : ZMod 2) := by
  have hc' : ((c - 1 : ℕ) : ZMod 2) + 1 = (c : ZMod 2) := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hc]
  have h2z : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> decide
  push_cast; rw [h1, h2]
  linear_combination -hc' - h2z (c : ZMod 2) + h2z (1 : ZMod 2)
/-- **Discrete Green polygon parity step (L1190)**: for any superposition of `F` clockwise-odd
elementary squares with `E_int` shared interior edges satisfying Euler's relation
`E_int + 1 = F + p` (`p` enclosed interior vertices), the boundary orientation parity is
`(-1)^(p + 1)` — hence `-1` (clockwise odd) whenever `Even p`. -/
theorem kasteleyn_polygon_parity_step (F E_int p : ℕ) (bdParity : ℤ)
    (heuler : E_int + 1 = F + p)
    (hsuper : (-1 : ℤ) ^ F = (-1 : ℤ) ^ E_int * bdParity) :
    bdParity = (-1 : ℤ) ^ (p + 1) := by
  have h1 : (-1 : ℤ) ^ E_int * ((-1 : ℤ) ^ E_int * bdParity) =
      (-1 : ℤ) ^ E_int * (-1 : ℤ) ^ F := congrArg ((-1 : ℤ) ^ E_int * ·) hsuper.symm
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, ← pow_add] at h1
  rw [h1]
  by_cases hF : 1 ≤ F
  · rw [show E_int + F = (p + 1) + 2 * (F - 1) by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  · have hF0 : F = 0 := by omega
    subst hF0
    rw [add_zero, show p + 1 = E_int + 2 by omega, pow_add]; norm_num

/-! ### 2. Cylindrical and Toroidal Boundary Conditions, Theorem E, and Arf Sign Table -/

/-- Cylindrical Kasteleyn orientation on `G(M, N)` with horizontal wrap sign `s₁` (eq. 1605;
`s₁ = -1` is choice 2, eq. 1633, and `s₁ = 1` is choice 1, eq. 1627). -/
@[expose] def kasteleynCylSign (M N : ℕ) (s₁ : ℤ) (u v : Fin M × Fin N) : ℤ :=
  latticeKasteleynSign M N true false s₁ 0 u v
/-- Vertical-cylinder Kasteleyn orientation on `G(M, N)` with vertical wrap sign `s₂` (L1538). -/
def vertCylKasteleynSign (M N : ℕ) (s₂ : ℤ) (u v : Fin M × Fin N) : ℤ :=
  latticeKasteleynSign M N false true 0 s₂ u v
/-- Toroidal Kasteleyn orientation on `G(M, N)` with horizontal wrap sign `s₁` and vertical wrap
sign `s₂` (eqs. 1690–1714). -/
def toroidalKasteleynSign (M N : ℕ) (s₁ s₂ : ℤ) (u v : Fin M × Fin N) : ℤ :=
  latticeKasteleynSign M N true true s₁ s₂ u v
/-- Alternating sign matrix of `latticeKasteleynSign` indexed by `Fin (2 * (m * N))`. -/
def latticeSignMatrix (m N : ℕ) (hwrap vwrap : Bool) (s₁ s₂ : ℤ) :
    Matrix (Fin (2 * (m * N))) (Fin (2 * (m * N))) ℤ :=
  Matrix.of fun u v ↦
    latticeKasteleynSign (2 * m) N hwrap vwrap s₁ s₂
      ((evenGridEquiv m N).symm u) ((evenGridEquiv m N).symm v)
/-- Entry formula for `latticeSignMatrix`. -/
theorem latticeSignMatrix_apply (m N : ℕ) (hwrap vwrap : Bool) (s₁ s₂ : ℤ)
    (u v : Fin (2 * (m * N))) :
    latticeSignMatrix m N hwrap vwrap s₁ s₂ u v =
      latticeKasteleynSign (2 * m) N hwrap vwrap s₁ s₂
        ((evenGridEquiv m N).symm u) ((evenGridEquiv m N).symm v) := by rfl
/-- `latticeSignMatrix` is alternating. -/
theorem isAlternating_latticeSignMatrix (m N : ℕ) (hwrap vwrap : Bool) (s₁ s₂ : ℤ) :
    (latticeSignMatrix m N hwrap vwrap s₁ s₂).IsAlternating :=
  Matrix.isAlternating_iff.mpr ⟨by
    ext u v
    simp only [Matrix.transpose_apply, Matrix.neg_apply, latticeSignMatrix, Matrix.of_apply]
    exact latticeKasteleynSign_symm (2 * m) N hwrap vwrap s₁ s₂
      ((evenGridEquiv m N).symm u) ((evenGridEquiv m N).symm v),
    fun u ↦ by
      have h := latticeKasteleynSign_symm (2 * m) N hwrap vwrap s₁ s₂
        ((evenGridEquiv m N).symm u) ((evenGridEquiv m N).symm u)
      simp only [latticeSignMatrix, Matrix.of_apply]; omega⟩
/-- Symmetric nearest-neighbor dimer weight matrix on `G(2m, N)` with horizontal weight `z₁` and
vertical weight `z₂`. -/
def latticeWeightMatrix {R : Type*} [CommRing R] (m N : ℕ) (hwrap vwrap : Bool) (z₁ z₂ : R) :
    Matrix (Fin (2 * (m * N))) (Fin (2 * (m * N))) R :=
  Matrix.of fun u v ↦
    let pu := (evenGridEquiv m N).symm u
    let pv := (evenGridEquiv m N).symm v
    if pu.2 = pv.2 ∧ lineSign (2 * m) hwrap 1 pu.1 pv.1 ≠ 0 then z₁
    else if pu.1 = pv.1 ∧ lineSign N vwrap 1 pu.2 pv.2 ≠ 0 then z₂
    else 0
/-- Entry formula for `latticeWeightMatrix`. -/
theorem latticeWeightMatrix_apply {R : Type*} [CommRing R] (m N : ℕ) (hwrap vwrap : Bool)
    (z₁ z₂ : R) (u v : Fin (2 * (m * N))) :
    latticeWeightMatrix m N hwrap vwrap z₁ z₂ u v =
      let pu := (evenGridEquiv m N).symm u
      let pv := (evenGridEquiv m N).symm v
      if pu.2 = pv.2 ∧ lineSign (2 * m) hwrap 1 pu.1 pv.1 ≠ 0 then z₁
      else if pu.1 = pv.1 ∧ lineSign N vwrap 1 pu.2 pv.2 ≠ 0 then z₂
      else 0 := by rfl
/-- `latticeWeightMatrix` is symmetric. -/
theorem latticeWeightMatrix_transpose {R : Type*} [CommRing R] (m N : ℕ) (hwrap vwrap : Bool)
    (z₁ z₂ : R) : (latticeWeightMatrix m N hwrap vwrap z₁ z₂)ᵀ =
      latticeWeightMatrix m N hwrap vwrap z₁ z₂ := by
  ext u v; simp only [Matrix.transpose_apply, latticeWeightMatrix, Matrix.of_apply]
  have h1 : lineSign (2 * m) hwrap 1 ((evenGridEquiv m N).symm v).1
      ((evenGridEquiv m N).symm u).1 ≠ 0 ↔
      lineSign (2 * m) hwrap 1 ((evenGridEquiv m N).symm u).1
        ((evenGridEquiv m N).symm v).1 ≠ 0 := by
    rw [lineSign_symm]; exact neg_ne_zero
  have h2 : lineSign N vwrap 1 ((evenGridEquiv m N).symm v).2
      ((evenGridEquiv m N).symm u).2 ≠ 0 ↔
      lineSign N vwrap 1 ((evenGridEquiv m N).symm u).2
        ((evenGridEquiv m N).symm v).2 ≠ 0 := by
    rw [lineSign_symm]; exact neg_ne_zero
  simp only [eq_comm, h1, h2]
/-- Weighted alternating Kasteleyn matrix `S ⊙ W` on `G(2m, N)`. -/
def latticeKasteleynMatrix {R : Type*} [CommRing R] (m N : ℕ) (hwrap vwrap : Bool)
    (z₁ z₂ : R) (s₁ s₂ : ℤ) : Matrix (Fin (2 * (m * N))) (Fin (2 * (m * N))) R :=
  Matrix.of fun u v ↦
    (latticeSignMatrix m N hwrap vwrap s₁ s₂ u v : R) *
      latticeWeightMatrix m N hwrap vwrap z₁ z₂ u v
/-- Definitional formula for `latticeKasteleynMatrix`. -/
theorem latticeKasteleynMatrix_def {R : Type*} [CommRing R] (m N : ℕ) (hwrap vwrap : Bool)
    (z₁ z₂ : R) (s₁ s₂ : ℤ) :
    latticeKasteleynMatrix m N hwrap vwrap z₁ z₂ s₁ s₂ =
      Matrix.of fun u v ↦
        (latticeSignMatrix m N hwrap vwrap s₁ s₂ u v : R) *
          latticeWeightMatrix m N hwrap vwrap z₁ z₂ u v := by rfl
/-- `latticeKasteleynMatrix` is alternating. -/
theorem isAlternating_latticeKasteleynMatrix {R : Type*} [CommRing R] (m N : ℕ)
    (hwrap vwrap : Bool) (z₁ z₂ : R) (s₁ s₂ : ℤ) :
    (latticeKasteleynMatrix m N hwrap vwrap z₁ z₂ s₁ s₂).IsAlternating := by
  have hS := isAlternating_latticeSignMatrix m N hwrap vwrap s₁ s₂
  have hW := latticeWeightMatrix_transpose (R := R) m N hwrap vwrap z₁ z₂
  refine Matrix.isAlternating_iff.mpr ⟨by
    ext u v; simp only [Matrix.transpose_apply, Matrix.neg_apply, latticeKasteleynMatrix,
      Matrix.of_apply]
    have hWuv : latticeWeightMatrix m N hwrap vwrap z₁ z₂ v u =
        latticeWeightMatrix m N hwrap vwrap z₁ z₂ u v := congrFun (congrFun hW u) v
    rw [hS.apply_symm, Int.cast_neg, neg_mul, hWuv],
    fun u ↦ by simp [latticeKasteleynMatrix, hS.diag_eq_zero]⟩
/-- Toroidal Kasteleyn matrix `A(s₁, s₂)` on `G(2m, N)` (eqs. 1690–1714). -/
def toroidalKasteleynMatrix {R : Type*} [CommRing R] (m N : ℕ) (z₁ z₂ : R) (s₁ s₂ : ℤ) :
    Matrix (Fin (2 * (m * N))) (Fin (2 * (m * N))) R :=
  latticeKasteleynMatrix m N true true z₁ z₂ s₁ s₂
/-- Elementary class-2 horizontal winding cycle `i ↦ (i, j)` in column `j` of the cylinder. -/
@[expose] def elemClass2Cycle {m N : ℕ} (j : Fin N) : Fin (2 * m) → Fin (2 * m) × Fin N :=
  fun i ↦ (i, j)
/-- Orientation parity of an elementary class-2 cycle equals the horizontal wrap sign `s₁`
(L1636: `-1` for choice 2 `s₁ = -1`, `+1` for choice 1 `s₁ = 1`). -/
theorem elemClass2Cycle_parity {m N : ℕ} (hm : 2 ≤ m) (s₁ : ℤ) (j : Fin N) :
    cycleOrientationParity (kasteleynCylSign (2 * m) N s₁) (elemClass2Cycle j) = s₁ := by
  rw [cycleOrientationParity_def]
  have hlast : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ∈ (Finset.univ : Finset (Fin (2 * m))) :=
    Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ hlast]
  have hterm : kasteleynCylSign (2 * m) N s₁
      (elemClass2Cycle j ⟨2 * m - 1, by omega⟩)
      (elemClass2Cycle j (finNext ⟨2 * m - 1, by omega⟩)) = s₁ := by
    have hfn : (finNext (⟨2 * m - 1, by omega⟩ : Fin (2 * m))).val = 0 := by
      rw [finNext_val, show 2 * m - 1 + 1 = 2 * m by omega, Nat.mod_self]
    have h1 : ¬(2 * m = 0) := by omega
    have h2 : ¬(0 + 1 = 2 * m - 1) := by omega
    have h3 : 3 ≤ 2 * m := by omega
    have h4 : 2 * m - 1 + 1 = 2 * m := by omega
    simp only [kasteleynCylSign, latticeKasteleynSign, elemClass2Cycle, lineSign, hfn, h1, h2, h3,
      h4, decide_true, Bool.and_self, ↓reduceIte, and_self]
  have hrest : ∏ i ∈ Finset.univ.erase ⟨2 * m - 1, by omega⟩,
      kasteleynCylSign (2 * m) N s₁ (elemClass2Cycle j i) (elemClass2Cycle j (finNext i)) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hne : i.val ≠ 2 * m - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have hfn : (finNext i).val = i.val + 1 := by
      rw [finNext_val, Nat.mod_eq_of_lt (by omega)]
    simp only [kasteleynCylSign, latticeKasteleynSign, elemClass2Cycle, lineSign, ↓reduceIte, hfn]
  rw [hterm, hrest, mul_one]
/-- Elementary horizontal-wrap 4-cycle `(2m-1, j) → (0, j) → (0, j+1) → (2m-1, j+1)` on the
cylinder `G(2m, N)`. -/
@[expose] def elemWrapSquareCycle {m N : ℕ} (hm : 1 ≤ m) (j : Fin N) (hj : j.val + 1 < N) :
    Fin 4 → Fin (2 * m) × Fin N
  | ⟨0, _⟩ => (⟨2 * m - 1, by omega⟩, j)
  | ⟨1, _⟩ => (⟨0, by omega⟩, j)
  | ⟨2, _⟩ => (⟨0, by omega⟩, ⟨j.val + 1, hj⟩)
  | ⟨3, _⟩ => (⟨2 * m - 1, by omega⟩, ⟨j.val + 1, hj⟩)
/-- Every horizontal-wrap elementary square on `G(2m, N)` (`m ≥ 2`) has orientation parity `-1`
under `kasteleynCylSign (2 * m) N s₁` whenever `s₁ ^ 2 = 1` (in particular for `s₁ = -1`). -/
theorem elemWrapSquareCycle_parity {m N : ℕ} (hm : 2 ≤ m) {s₁ : ℤ} (hs₁ : s₁ ^ 2 = 1)
    (j : Fin N) (hj : j.val + 1 < N) :
    cycleOrientationParity (kasteleynCylSign (2 * m) N s₁)
      (elemWrapSquareCycle (by omega : 1 ≤ m) j hj) = -1 := by
  rw [cycleOrientationParity_def, Fin.prod_univ_four]
  have hf0 : finNext (0 : Fin 4) = 1 := rfl
  have hf1 : finNext (1 : Fin 4) = 2 := rfl
  have hf2 : finNext (2 : Fin 4) = 3 := rfl
  have hf3 : finNext (3 : Fin 4) = 0 := rfl
  rw [hf0, hf1, hf2, hf3]
  have hs0 : kasteleynCylSign (2 * m) N s₁
      (elemWrapSquareCycle (by omega) j hj 0) (elemWrapSquareCycle (by omega) j hj 1) = s₁ := by
    have hm0 : m ≠ 0 := by omega
    have h2 : ¬(0 + 1 = 2 * m - 1) := by omega
    have h3 : 3 ≤ 2 * m := by omega
    have h4 : 2 * m - 1 + 1 = 2 * m := by omega
    simp [elemWrapSquareCycle, kasteleynCylSign, latticeKasteleynSign, lineSign, hm0, h2, h3, h4]
  have hs1 : kasteleynCylSign (2 * m) N s₁
      (elemWrapSquareCycle (by omega) j hj 1) (elemWrapSquareCycle (by omega) j hj 2) = -1 := by
    have hne : j ≠ ⟨j.val + 1, hj⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [elemWrapSquareCycle, kasteleynCylSign, latticeKasteleynSign, lineSign, hne]
  have hs2 : kasteleynCylSign (2 * m) N s₁
      (elemWrapSquareCycle (by omega) j hj 2) (elemWrapSquareCycle (by omega) j hj 3) = -s₁ := by
    have hm0 : m ≠ 0 := by omega
    have hm1 : ¬(1 = 2 * m) := by omega
    have h1 : ¬(0 + 1 = 2 * m - 1) := by omega
    have h3 : 3 ≤ 2 * m := by omega
    have h4 : 2 * m - 1 + 1 = 2 * m := by omega
    simp [elemWrapSquareCycle, kasteleynCylSign, latticeKasteleynSign, lineSign, hm0, hm1, h1, h3,
      h4]
  have hs3 : kasteleynCylSign (2 * m) N s₁
      (elemWrapSquareCycle (by omega) j hj 3) (elemWrapSquareCycle (by omega) j hj 0) = -1 := by
    have hne : (⟨j.val + 1, hj⟩ : Fin N) ≠ j := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hne2 : ¬(j.val + 1 + 1 = j.val) := by omega
    simp only [elemWrapSquareCycle, kasteleynCylSign, latticeKasteleynSign, lineSign, hne, hne2,
      ↓reduceIte, show 2 * m - 1 + 1 = 2 * m by omega, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hs0, hs1, hs2, hs3]
  linear_combination -hs₁
/-- **Cylinder superposition parity step (L1647)**: superposing an elementary class-2 cycle (parity
`-1` under choice 2) with a planar region of `F` clockwise-odd elementary squares sharing `E_int`
edges (`E_int = F + p` with `p` enclosed interior vertices) gives boundary parity `(-1)^(p + 1)`. -/
theorem kasteleyn_cylinder_parity_step (F E_int p : ℕ) (bdParity : ℤ)
    (heuler : E_int = F + p)
    (hsuper : (-1 : ℤ) * (-1 : ℤ) ^ F = (-1 : ℤ) ^ E_int * bdParity) :
    bdParity = (-1 : ℤ) ^ (p + 1) := by
  have h1 : (-1 : ℤ) ^ E_int * ((-1 : ℤ) ^ E_int * bdParity) =
      (-1 : ℤ) ^ E_int * ((-1 : ℤ) * (-1 : ℤ) ^ F) :=
    congrArg ((-1 : ℤ) ^ E_int * ·) hsuper.symm
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
    show (-1 : ℤ) * (-1 : ℤ) ^ F = (-1 : ℤ) ^ (F + 1) by rw [pow_succ, mul_comm],
    ← pow_add, heuler, show F + p + (F + 1) = (p + 1) + 2 * F by omega,
    pow_add, pow_mul, neg_one_sq, one_pow, mul_one] at h1
  exact h1
/-- **Odd-`N` vertical-cylinder obstruction (L1544)**: on a vertical cylinder with odd `N`, every
even-length nearest-neighbor closed walk has total vertical displacement `w * N` with even winding
number `w` (in particular, cannot wind once around the odd vertical circumference). -/
theorem no_vert_winding_transition_cycle_of_odd {M N k : ℕ} (hN : Odd N)
    (v : Fin (2 * k) → Fin M × Fin N)
    (hstep : ∀ i : Fin (2 * k),
      (v i).2 = (v (finNext i)).2 ∨
      ((v (finNext i)).2 : ZMod N) = ((v i).2 : ZMod N) + 1 ∨
      ((v (finNext i)).2 : ZMod N) = ((v i).2 : ZMod N) - 1)
    (hhor : ∀ i : Fin (2 * k),
      (v i).2 = (v (finNext i)).2 ↔ (v i).1 ≠ (v (finNext i)).1)
    (hhstep : ∀ i : Fin (2 * k),
      (v i).1 = (v (finNext i)).1 ∨
      ((v (finNext i)).1 : ℤ) = ((v i).1 : ℤ) + 1 ∨
      ((v (finNext i)).1 : ℤ) = ((v i).1 : ℤ) - 1) :
    let δv : Fin (2 * k) → ℤ := fun i ↦
      if (v i).2 = (v (finNext i)).2 then 0
      else if ((v (finNext i)).2 : ZMod N) = ((v i).2 : ZMod N) + 1 then 1 else -1
    ∃ w : ℤ, Even w ∧ ∑ i : Fin (2 * k), δv i = w * (N : ℤ) := by
  intro δv
  let δh : Fin (2 * k) → ℤ := fun i ↦
    if (v i).1 = (v (finNext i)).1 then 0
    else if ((v (finNext i)).1 : ℤ) = ((v i).1 : ℤ) + 1 then 1 else -1
  have hsumh : ∑ i : Fin (2 * k), δh i = 0 := by
    have htele : ∀ i : Fin (2 * k),
        δh i = ((v (finNext i)).1 : ℤ) - ((v i).1 : ℤ) := fun i ↦ by
      simp only [δh]; rcases hhstep i with h | h | h
      · simp [h]
      · have hne : (v i).1 ≠ (v (finNext i)).1 := fun heq ↦ by rw [heq] at h; omega
        simp only [hne, h, ↓reduceIte]; omega
      · have hne : (v i).1 ≠ (v (finNext i)).1 := fun heq ↦ by rw [heq] at h; omega
        have hne2 : ((v (finNext i)).1 : ℤ) ≠ ((v i).1 : ℤ) + 1 := by omega
        simp only [hne, hne2, ↓reduceIte]; omega
    simp_rw [htele, Finset.sum_sub_distrib]
    have hshift : ∑ i : Fin (2 * k), ((v (finNext i)).1 : ℤ) =
        ∑ i : Fin (2 * k), ((v i).1 : ℤ) :=
      Equiv.sum_comp (Equiv.ofBijective _ (finNext_bijective (2 * k))) (fun i ↦ ((v i).1 : ℤ))
    rw [hshift, sub_self]
  have hpar : ∀ i : Fin (2 * k), ((δv i : ZMod 2) + (δh i : ZMod 2)) = 1 := fun i ↦ by
    have hneg1 : ((-1 : ℤ) : ZMod 2) = 1 := by decide
    by_cases h2 : (v i).2 = (v (finNext i)).2
    · have h1 : (v i).1 ≠ (v (finNext i)).1 := (hhor i).mp h2
      have hdv : δv i = 0 := by simp [δv, h2]
      have hdh : δh i = 1 ∨ δh i = -1 := by
        simp only [δh, h1, ↓reduceIte]; split_ifs <;> simp
      rw [hdv, Int.cast_zero, zero_add]; rcases hdh with h | h
      · rw [h]; norm_num
      · rw [h, hneg1]
    · have h1 : (v i).1 = (v (finNext i)).1 := not_not.mp fun h ↦ h2 ((hhor i).mpr h)
      have hdh : δh i = 0 := by simp [δh, h1]
      have hdv : δv i = 1 ∨ δv i = -1 := by
        simp only [δv, h2, ↓reduceIte]; split_ifs <;> simp
      rw [hdh, Int.cast_zero, add_zero]; rcases hdv with h | h
      · rw [h]; norm_num
      · rw [h, hneg1]
  have htot : (((∑ i : Fin (2 * k), δv i) : ℤ) : ZMod 2) = 0 := by
    have h1 : (((∑ i : Fin (2 * k), (δv i + δh i)) : ℤ) : ZMod 2) =
        ∑ _i : Fin (2 * k), (1 : ZMod 2) := by
      push_cast; exact Finset.sum_congr rfl fun i _ ↦ hpar i
    rw [Finset.sum_add_distrib, hsumh, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    rw [h1]; push_cast; simp [show (2 : ZMod 2) = 0 by decide]
  have htele_v : ∀ i : Fin (2 * k),
      (δv i : ZMod N) = ((v (finNext i)).2 : ZMod N) - ((v i).2 : ZMod N) := fun i ↦ by
    simp only [δv]
    by_cases h0 : (v i).2 = (v (finNext i)).2
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      split_ifs with h1
      · rw [h1]; push_cast; ring
      · rcases hstep i with h | h | h
        · exact absurd h h0
        · exact absurd h h1
        · rw [h]; push_cast; ring
  have htotN : (((∑ i : Fin (2 * k), δv i) : ℤ) : ZMod N) = 0 := by
    rw [Int.cast_sum]
    simp_rw [htele_v, Finset.sum_sub_distrib]
    have hshift : ∑ i : Fin (2 * k), ((v (finNext i)).2 : ZMod N) =
        ∑ i : Fin (2 * k), ((v i).2 : ZMod N) :=
      Equiv.sum_comp (Equiv.ofBijective _ (finNext_bijective (2 * k)))
        (fun i ↦ ((v i).2 : ZMod N))
    rw [hshift, sub_self]
  obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp htotN
  obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp htot
  obtain ⟨t, ht⟩ := hN
  refine ⟨w, ⟨r - (t : ℤ) * w, ?_⟩, by rw [hw, mul_comm]⟩
  have hEq : (N : ℤ) * w = 2 * r := hw.symm.trans hr
  rw [ht] at hEq; push_cast at hEq; linear_combination hEq
/-- Count of horizontal wrap edges `((0, j), (2m-1, j))` in a matching `M` on `G(2m, N)`. -/
def horizWrapCount {m N : ℕ} (M : PerfectMatching (Fin (2 * (m * N)))) : ℕ :=
  if hm : 3 ≤ 2 * m then
    (Finset.univ.filter fun j : Fin N ↦
      M.val (evenGridEquiv m N (⟨0, by omega⟩, j)) =
        evenGridEquiv m N (⟨2 * m - 1, by omega⟩, j)).card
  else 0
/-- Definitional formula for `horizWrapCount`. -/
theorem horizWrapCount_def {m N : ℕ} (M : PerfectMatching (Fin (2 * (m * N)))) :
    horizWrapCount M =
      if hm : 3 ≤ 2 * m then
        (Finset.univ.filter fun j : Fin N ↦
          M.val (evenGridEquiv m N (⟨0, by omega⟩, j)) =
            evenGridEquiv m N (⟨2 * m - 1, by omega⟩, j)).card
      else 0 := by rfl
/-- Count of vertical wrap edges `((i, 0), (i, N-1))` in a matching `M` on `G(2m, N)`. -/
def vertWrapCount {m N : ℕ} (M : PerfectMatching (Fin (2 * (m * N)))) : ℕ :=
  if hN : 3 ≤ N then
    (Finset.univ.filter fun i : Fin (2 * m) ↦
      M.val (evenGridEquiv m N (i, ⟨0, by omega⟩)) =
        evenGridEquiv m N (i, ⟨N - 1, by omega⟩)).card
  else 0
/-- Definitional formula for `vertWrapCount`. -/
theorem vertWrapCount_def {m N : ℕ} (M : PerfectMatching (Fin (2 * (m * N)))) :
    vertWrapCount M =
      if hN : 3 ≤ N then
        (Finset.univ.filter fun i : Fin (2 * m) ↦
          M.val (evenGridEquiv m N (i, ⟨0, by omega⟩)) =
            evenGridEquiv m N (i, ⟨N - 1, by omega⟩)).card
      else 0 := by rfl
/-- Horizontal winding parity `(horizWrapCount M : ZMod 2)` of a matching on `G(2m, N)`. -/
def horizWrapParity {m N : ℕ} (M : PerfectMatching (Fin (2 * (m * N)))) : ZMod 2 :=
  (horizWrapCount M : ZMod 2)
/-- Definitional formula for `horizWrapParity`. -/
theorem horizWrapParity_def {m N : ℕ} (M : PerfectMatching (Fin (2 * (m * N)))) :
    horizWrapParity M = (horizWrapCount M : ZMod 2) := by rfl
/-- Vertical winding parity `(vertWrapCount M : ZMod 2)` of a matching on `G(2m, N)`. -/
def vertWrapParity {m N : ℕ} (M : PerfectMatching (Fin (2 * (m * N)))) : ZMod 2 :=
  (vertWrapCount M : ZMod 2)
/-- Definitional formula for `vertWrapParity`. -/
theorem vertWrapParity_def {m N : ℕ} (M : PerfectMatching (Fin (2 * (m * N)))) :
    vertWrapParity M = (vertWrapCount M : ZMod 2) := by rfl
/-- Toroidal Arf sign character `χ(s₁, s₂; v, h)` for spin structure `(s₁, s₂) ∈ {±1}²` and
homology class `(v, h) ∈ (ZMod 2)²` (Table L1778–1793). -/
def arfSign (s₁ s₂ : ℤ) (v h : ZMod 2) : ℤ :=
  (-1 : ℤ) ^ (h.val + v.val + h.val * v.val) *
    (if h = 0 then 1 else s₁) * (if v = 0 then 1 else s₂)
/-- Definitional formula for `arfSign`. -/
theorem arfSign_def (s₁ s₂ : ℤ) (v h : ZMod 2) :
    arfSign s₁ s₂ v h =
      (-1 : ℤ) ^ (h.val + v.val + h.val * v.val) *
        (if h = 0 then 1 else s₁) * (if v = 0 then 1 else s₂) := by rfl
/-- **Arf 4-sign identity (Table L1778–1793)**: for every homology parity `(v, h) ∈ (ZMod 2)²`,
`-χ(1,1) + χ(1,-1) + χ(-1,1) + χ(-1,-1) = 2`. -/
theorem arf_four_sign_sum (v h : ZMod 2) :
    -arfSign 1 1 v h + arfSign 1 (-1) v h + arfSign (-1) 1 v h + arfSign (-1) (-1) v h = 2 := by
  fin_cases v <;> fin_cases h <;> decide
/-- Explicit verification of all 16 entries of the toroidal sign table (Table L1778–1793). -/
theorem arfSign_table :
    (arfSign 1 1 0 0 = 1 ∧ arfSign 1 (-1) 0 0 = 1 ∧
      arfSign (-1) 1 0 0 = 1 ∧ arfSign (-1) (-1) 0 0 = 1) ∧
    (arfSign 1 1 1 0 = -1 ∧ arfSign 1 (-1) 1 0 = 1 ∧
      arfSign (-1) 1 1 0 = -1 ∧ arfSign (-1) (-1) 1 0 = 1) ∧
    (arfSign 1 1 0 1 = -1 ∧ arfSign 1 (-1) 0 1 = -1 ∧
      arfSign (-1) 1 0 1 = 1 ∧ arfSign (-1) (-1) 0 1 = 1) ∧
    (arfSign 1 1 1 1 = -1 ∧ arfSign 1 (-1) 1 1 = 1 ∧
      arfSign (-1) 1 1 1 = 1 ∧ arfSign (-1) (-1) 1 1 = -1) := by decide
/-- Predicate asserting that every edge of `M` is a nearest-neighbor edge of the `(hwrap, vwrap)`
lattice `G(2m, N)`. -/
def IsLatticeMatching {m N : ℕ} (hwrap vwrap : Bool)
    (M : PerfectMatching (Fin (2 * (m * N)))) : Prop :=
  ∀ u : Fin (2 * (m * N)),
    let pu := (evenGridEquiv m N).symm u
    let pv := (evenGridEquiv m N).symm (M.val u)
    (pu.2 = pv.2 ∧ lineSign (2 * m) hwrap 1 pu.1 pv.1 ≠ 0) ∨
    (pu.1 = pv.1 ∧ lineSign N vwrap 1 pu.2 pv.2 ≠ 0)
/-- Definitional characterization of `IsLatticeMatching`. -/
theorem isLatticeMatching_iff {m N : ℕ} (hwrap vwrap : Bool)
    (M : PerfectMatching (Fin (2 * (m * N)))) :
    IsLatticeMatching hwrap vwrap M ↔
      ∀ u : Fin (2 * (m * N)),
        let pu := (evenGridEquiv m N).symm u
        let pv := (evenGridEquiv m N).symm (M.val u)
        (pu.2 = pv.2 ∧ lineSign (2 * m) hwrap 1 pu.1 pv.1 ≠ 0) ∨
        (pu.1 = pv.1 ∧ lineSign N vwrap 1 pu.2 pv.2 ≠ 0) := by exact Iff.rfl

/-! ### 3. Grid Ordering, Edge Classification, and Odd-`N` Vertical Wrap Parity -/

/-- Case analysis of nearest-neighbor lattice edges of a lattice perfect matching `M`. -/
theorem lattice_edge_cases {m N : ℕ} {hw vw : Bool}
    {M : PerfectMatching (Fin (2 * (m * N)))} (hM : IsLatticeMatching hw vw M)
    (u : Fin (2 * (m * N))) :
    let pu := (evenGridEquiv m N).symm u
    let pv := (evenGridEquiv m N).symm (M.val u)
    (pu.2 = pv.2 ∧ (pu.1.val + 1 = pv.1.val ∨ pv.1.val + 1 = pu.1.val ∨
      (hw = true ∧ 3 ≤ 2 * m ∧ ((pu.1.val + 1 = 2 * m ∧ pv.1.val = 0) ∨
        (pv.1.val + 1 = 2 * m ∧ pu.1.val = 0))))) ∨
    (pu.1 = pv.1 ∧ (pu.2.val + 1 = pv.2.val ∨ pv.2.val + 1 = pu.2.val ∨
      (vw = true ∧ 3 ≤ N ∧ ((pu.2.val + 1 = N ∧ pv.2.val = 0) ∨
        (pv.2.val + 1 = N ∧ pu.2.val = 0))))) := by
  rcases hM u with ⟨h2, hl⟩ | ⟨h1, hl⟩
  · left; refine ⟨h2, ?_⟩; unfold lineSign at hl; split_ifs at hl <;> simp_all
  · right; refine ⟨h1, ?_⟩; unfold lineSign at hl; split_ifs at hl <;> simp_all

/-- Lexicographic (column-major) order characterization of `evenGridEquiv`. -/
theorem evenGridEquiv_symm_lt_iff {m N : ℕ} (u v : Fin (2 * (m * N))) :
    u < v ↔
      ((evenGridEquiv m N).symm u).2 < ((evenGridEquiv m N).symm v).2 ∨
      (((evenGridEquiv m N).symm u).2 = ((evenGridEquiv m N).symm v).2 ∧
        ((evenGridEquiv m N).symm u).1 < ((evenGridEquiv m N).symm v).1) := by
  have hval : ∀ w : Fin (2 * (m * N)),
      w.val = ((evenGridEquiv m N).symm w).2.val * (2 * m) +
        ((evenGridEquiv m N).symm w).1.val := fun w ↦ by
    have h := congrArg Fin.val ((evenGridEquiv m N).apply_symm_apply w)
    have h' : (((evenGridEquiv m N).symm w).2.val * (2 * m) +
        ((evenGridEquiv m N).symm w).1.val) = w.val := by
      simpa [evenGridEquiv, gridIndexEquiv] using h
    exact h'.symm
  simp only [Fin.lt_def, Fin.ext_iff, hval u, hval v]
  have hu1 := ((evenGridEquiv m N).symm u).1.isLt
  have hv1 := ((evenGridEquiv m N).symm v).1.isLt
  constructor
  · intro h
    by_cases hlt : ((evenGridEquiv m N).symm u).2.val < ((evenGridEquiv m N).symm v).2.val
    · exact Or.inl hlt
    · right
      have heq : ((evenGridEquiv m N).symm u).2.val = ((evenGridEquiv m N).symm v).2.val := by
        nlinarith
      exact ⟨heq, by nlinarith⟩
  · rintro (hlt | ⟨heq, h1⟩)
    · have : ((evenGridEquiv m N).symm u).2.val + 1 ≤ ((evenGridEquiv m N).symm v).2.val := hlt
      nlinarith
    · rw [heq]; omega

/-- Column-major order characterization directly on pairs `(i, j)`. -/
theorem evenGridEquiv_lt_iff {m N : ℕ} (p q : Fin (2 * m) × Fin N) :
    evenGridEquiv m N p < evenGridEquiv m N q ↔
      p.2 < q.2 ∨ (p.2 = q.2 ∧ p.1 < q.1) := by
  simpa using evenGridEquiv_symm_lt_iff (evenGridEquiv m N p) (evenGridEquiv m N q)

/-- Oriented case analysis for an ordered lattice matching edge `u < M.val u`. -/
theorem lattice_edge_lt_cases {m N : ℕ} {hw vw : Bool}
    {M : PerfectMatching (Fin (2 * (m * N)))} (hM : IsLatticeMatching hw vw M)
    {u : Fin (2 * (m * N))} (hlt : u < M.val u) :
    let pu := (evenGridEquiv m N).symm u
    let pv := (evenGridEquiv m N).symm (M.val u)
    (pu.2 = pv.2 ∧ (pu.1.val + 1 = pv.1.val ∨
      (hw = true ∧ 3 ≤ 2 * m ∧ pu.1.val = 0 ∧ pv.1.val + 1 = 2 * m))) ∨
    (pu.1 = pv.1 ∧ (pu.2.val + 1 = pv.2.val ∨
      (vw = true ∧ 3 ≤ N ∧ pu.2.val = 0 ∧ pv.2.val + 1 = N))) := by
  have hord := (evenGridEquiv_symm_lt_iff u (M.val u)).mp hlt
  rcases lattice_edge_cases hM u with ⟨h2, h1⟩ | ⟨h1, h2⟩
  · left; refine ⟨h2, ?_⟩
    have h1lt : ((evenGridEquiv m N).symm u).1.val <
        ((evenGridEquiv m N).symm (M.val u)).1.val := by
      rcases hord with hlt2 | ⟨_, hlt1⟩
      · exact absurd h2 (ne_of_lt hlt2)
      · exact hlt1
    rcases h1 with h | h | ⟨hhw, hm3, ⟨_, _⟩ | ⟨_, _⟩⟩
    · exact Or.inl h
    · omega
    · omega
    · exact Or.inr ⟨hhw, hm3, by omega, by omega⟩
  · right; refine ⟨h1, ?_⟩
    have h2lt : ((evenGridEquiv m N).symm u).2.val <
        ((evenGridEquiv m N).symm (M.val u)).2.val := by
      rcases hord with hlt2 | ⟨_, hlt1⟩
      · exact hlt2
      · exact absurd h1 (ne_of_lt hlt1)
    rcases h2 with h | h | ⟨hvw, hN3, ⟨_, _⟩ | ⟨_, _⟩⟩
    · exact Or.inl h
    · omega
    · omega
    · exact Or.inr ⟨hvw, hN3, by omega, by omega⟩

/-- On a vertical cylinder with odd `N` (and no horizontal wrap), every lattice perfect matching has
even `vertWrapCount` (so vertical wrap sign `+1` works unconditionally, L1544). -/
theorem even_vertWrapCount_of_odd {m N : ℕ} (hN : Odd N)
    {M : PerfectMatching (Fin (2 * (m * N)))} (hM : IsLatticeMatching false true M) :
    Even (vertWrapCount M) := by
  by_cases hN3 : 3 ≤ N
  · let c : Fin (2 * (m * N)) → ℤ := fun u ↦
      (-1 : ℤ) ^ (((evenGridEquiv m N).symm u).1.val + ((evenGridEquiv m N).symm u).2.val)
    have htot : ∑ u : Fin (2 * (m * N)), c u = 0 := by
      rw [← Equiv.sum_comp (evenGridEquiv m N)]
      simp only [c, Equiv.symm_apply_apply, pow_add, Fintype.sum_prod_type, ← Finset.sum_mul,
        ← Finset.mul_sum]
      have hrow : ∑ i : Fin (2 * m), (-1 : ℤ) ^ i.val = 0 := by
        rw [← Equiv.sum_comp (pairEquiv m), Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Fin.sum_univ_two]
        have h0 : (pairEquiv m (j, 0)).val = 2 * j.val := rfl
        have h1 : (pairEquiv m (j, 1)).val = 2 * j.val + 1 := rfl
        rw [h0, h1, pow_succ]; ring
      rw [hrow, zero_mul]
    let L := Finset.univ.filter fun u : Fin (2 * (m * N)) ↦ u < M.val u
    let U := Finset.univ.filter fun u : Fin (2 * (m * N)) ↦ M.val u < u
    have hLU : ∑ u : Fin (2 * (m * N)), c u = ∑ u ∈ L, (c u + c (M.val u)) := by
      have hunion : L ∪ U = Finset.univ := by
        ext u; simp [L, U, lt_or_gt_of_ne (Ne.symm (M.apply_ne u))]
      have hdisj : Disjoint L U := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
      have hU : ∑ u ∈ U, c u = ∑ u ∈ L, c (M.val u) :=
        Finset.sum_bij (fun u _ ↦ M.val u)
          (fun u hu ↦ by
            simp only [L, U, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            rwa [M.apply_apply])
          (fun _ _ _ _ h ↦ M.val.injective h)
          (fun v hv ↦ ⟨M.val v, by
            simp only [L, U, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            rwa [M.apply_apply], M.apply_apply v⟩)
          (fun u _ ↦ by rw [M.apply_apply])
      rw [← hunion, Finset.sum_union hdisj, hU, ← Finset.sum_add_distrib]
    let Vw := Finset.univ.filter fun i : Fin (2 * m) ↦
      M.val (evenGridEquiv m N (i, ⟨0, by omega⟩)) = evenGridEquiv m N (i, ⟨N - 1, by omega⟩)
    have hVsum : ∑ u ∈ L, (c u + c (M.val u)) = ∑ i ∈ Vw, 2 * (-1 : ℤ) ^ i.val := by
      have hsub : ∑ u ∈ L, (c u + c (M.val u)) =
          ∑ u ∈ L.filter (fun u ↦ ((evenGridEquiv m N).symm u).1 =
            ((evenGridEquiv m N).symm (M.val u)).1 ∧
            ((evenGridEquiv m N).symm u).2.val = 0 ∧
            ((evenGridEquiv m N).symm (M.val u)).2.val + 1 = N), (c u + c (M.val u)) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot ↦ ?_
        have hlt : u < M.val u := (Finset.mem_filter.mp hu).2
        rcases lattice_edge_lt_cases hM hlt with ⟨h2, h1 | ⟨hf, _⟩⟩ | ⟨h1, h2 | ⟨_, _, h0, hN1⟩⟩
        · simp only [c, h2, ← h1, show ((evenGridEquiv m N).symm u).1.val + 1 +
            ((evenGridEquiv m N).symm (M.val u)).2.val =
            (((evenGridEquiv m N).symm u).1.val +
              ((evenGridEquiv m N).symm (M.val u)).2.val) + 1 by omega, pow_succ]; ring
        · exact absurd hf (by decide)
        · simp only [c, h1, ← h2, show ((evenGridEquiv m N).symm (M.val u)).1.val +
            (((evenGridEquiv m N).symm u).2.val + 1) =
            (((evenGridEquiv m N).symm (M.val u)).1.val +
              ((evenGridEquiv m N).symm u).2.val) + 1 by omega, pow_succ]; ring
        · exact absurd (Finset.mem_filter.mpr ⟨hu, h1, h0, hN1⟩) hnot
      rw [hsub]
      refine Finset.sum_bij (fun u _ ↦ ((evenGridEquiv m N).symm u).1)
        (fun u hu ↦ by
          obtain ⟨_, h1, h0, hN1⟩ := Finset.mem_filter.mp hu
          simp only [Vw, Finset.mem_filter, Finset.mem_univ, true_and]
          have hu_eq : evenGridEquiv m N (((evenGridEquiv m N).symm u).1, ⟨0, by omega⟩) = u := by
            apply (evenGridEquiv m N).symm.injective
            rw [Equiv.symm_apply_apply]; exact Prod.ext rfl (Fin.ext h0.symm)
          rw [hu_eq]
          apply (evenGridEquiv m N).symm.injective
          rw [Equiv.symm_apply_apply]; exact Prod.ext h1.symm (Fin.ext (by dsimp; omega)))
        (fun u₁ hu₁ u₂ hu₂ heq ↦ by
          obtain ⟨_, _, h0₁, _⟩ := Finset.mem_filter.mp hu₁
          obtain ⟨_, _, h0₂, _⟩ := Finset.mem_filter.mp hu₂
          exact (evenGridEquiv m N).symm.injective (Prod.ext heq (Fin.ext (by omega))))
        (fun i hi ↦ by
          have hMi := (Finset.mem_filter.mp hi).2
          refine ⟨evenGridEquiv m N (i, ⟨0, by omega⟩), ?_, by simp⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_, ?_, ?_⟩
          · rw [hMi]; exact (evenGridEquiv_lt_iff _ _).mpr (Or.inl (Fin.mk_lt_mk.mpr (by omega)))
          · simp [hMi]
          · simp
          · simp only [hMi, Equiv.symm_apply_apply]; omega)
        (fun u hu ↦ by
          obtain ⟨_, h1, h0, hN1⟩ := Finset.mem_filter.mp hu
          obtain ⟨k, hk⟩ := hN
          have hev : ((evenGridEquiv m N).symm (M.val u)).2.val = 2 * k := by omega
          simp only [c, ← h1, h0, hev, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
          ring)
    rw [hLU, hVsum, ← Finset.mul_sum] at htot
    have hsum0 : ∑ i ∈ Vw, (-1 : ℤ) ^ i.val = 0 := by omega
    have hmod : (Vw.card : ZMod 2) = 0 := by
      have h1 : (((∑ i ∈ Vw, (-1 : ℤ) ^ i.val) : ℤ) : ZMod 2) = (Vw.card : ZMod 2) := by
        push_cast
        have hneg : (-1 : ZMod 2) = 1 := by decide
        simp [hneg]
      rw [hsum0] at h1; simpa using h1.symm
    have hev : Even Vw.card := by
      rw [Nat.even_iff]
      by_contra hodd
      have h1 : Vw.card % 2 = 1 := by omega
      have hcast : (Vw.card : ZMod 2) = 1 := by
        rw [← Nat.div_add_mod Vw.card 2, h1]; push_cast
        simp [show (2 : ZMod 2) = 0 by decide]
      rw [hcast] at hmod; exact absurd hmod (by decide)
    simpa [vertWrapCount, hN3, Vw] using hev
  · simp [vertWrapCount, hN3]

/-! ### 4. Planar Lattice Geometry, Transition-Cycle Interiors, and Theorem B -/

/-- Canonical Euclidean embedding `(i, j) ↦ ((i : ℝ), (j : ℝ))` of `Fin M × Fin N` into
`ℝ × ℝ`. -/
def gridEmbed {M N : ℕ} (p : Fin M × Fin N) : ℝ × ℝ :=
  ((p.1.val : ℝ), (p.2.val : ℝ))

/-- First coordinate of `gridEmbed`. -/
@[simp] theorem gridEmbed_fst {M N : ℕ} (p : Fin M × Fin N) : (gridEmbed p).1 = p.1.val := by rfl

/-- Second coordinate of `gridEmbed`. -/
@[simp] theorem gridEmbed_snd {M N : ℕ} (p : Fin M × Fin N) : (gridEmbed p).2 = p.2.val := by rfl

/-- Injectivity of the Euclidean lattice embedding `gridEmbed`. -/
theorem gridEmbed_injective {M N : ℕ} : Function.Injective (gridEmbed (M := M) (N := N)) := by
  intro p q h
  have h1 : (p.1.val : ℝ) = q.1.val := congrArg Prod.fst h
  have h2 : (p.2.val : ℝ) = q.2.val := congrArg Prod.snd h
  exact Prod.ext (Fin.ext (Nat.cast_injective h1)) (Fin.ext (Nat.cast_injective h2))

/-- Nearest-neighbor adjacency predicate on the planar grid `Fin M × Fin N`. -/
def IsGridAdj {M N : ℕ} (u v : Fin M × Fin N) : Prop :=
  (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) ∨
  (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val))

/-- Definitional characterization of `IsGridAdj`. -/
theorem isGridAdj_iff {M N : ℕ} (u v : Fin M × Fin N) :
    IsGridAdj u v ↔
      (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) ∨
      (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) := by exact Iff.rfl

/-- Decidability of planar grid adjacency. -/
instance instDecidableRelIsGridAdj {M N : ℕ} : DecidableRel (@IsGridAdj M N) :=
  fun u v ↦ decidable_of_iff' _ (isGridAdj_iff u v)

/-- Symmetry of planar grid adjacency. -/
theorem IsGridAdj.symm {M N : ℕ} {u v : Fin M × Fin N} (h : IsGridAdj u v) :
    IsGridAdj v u := by
  rcases h with ⟨h2, h1 | h1⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h2.symm, Or.inr h1⟩
  · exact Or.inl ⟨h2.symm, Or.inl h1⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

/-- Planar grid-adjacent vertices are distinct. -/
theorem IsGridAdj.ne {M N : ℕ} {u v : Fin M × Fin N} (h : IsGridAdj u v) : u ≠ v := by
  intro heq
  subst heq
  rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega

/-- Predicate asserting that every matched pair of `P` is a nearest-neighbor edge of the planar
grid `Fin M × Fin N`. -/
def IsGridMatching {M N : ℕ} (P : PerfectMatching (Fin M × Fin N)) : Prop :=
  ∀ u, IsGridAdj u (P.val u)

/-- Definitional characterization of `IsGridMatching`. -/
theorem isGridMatching_iff {M N : ℕ} (P : PerfectMatching (Fin M × Fin N)) :
    IsGridMatching P ↔ ∀ u, IsGridAdj u (P.val u) := by exact Iff.rfl

/-- A transition cycle of length `2 * k` (`k ≥ 2`) between two perfect matchings `M₁, M₂` on
the planar grid `Fin M × Fin N`. -/
def IsGridTransitionCycle {M N k : ℕ} (M₁ M₂ : PerfectMatching (Fin M × Fin N))
    (v : Fin (2 * k) → Fin M × Fin N) : Prop :=
  2 ≤ k ∧ Function.Injective v ∧
    (∀ j : Fin k, M₁.val (v ⟨2 * j.val, by omega⟩) = v ⟨2 * j.val + 1, by omega⟩) ∧
    (∀ j : Fin k, M₂.val (v ⟨2 * j.val + 1, by omega⟩) = v (finNext ⟨2 * j.val + 1, by omega⟩))

/-- Definitional characterization of `IsGridTransitionCycle`. -/
theorem isGridTransitionCycle_iff {M N k : ℕ} (M₁ M₂ : PerfectMatching (Fin M × Fin N))
    (v : Fin (2 * k) → Fin M × Fin N) :
    IsGridTransitionCycle M₁ M₂ v ↔
      2 ≤ k ∧ Function.Injective v ∧
        (∀ j : Fin k, M₁.val (v ⟨2 * j.val, by omega⟩) = v ⟨2 * j.val + 1, by omega⟩) ∧
        (∀ j : Fin k,
          M₂.val (v ⟨2 * j.val + 1, by omega⟩) = v (finNext ⟨2 * j.val + 1, by omega⟩)) := by
  exact Iff.rfl

/-- Euclidean polygonal trace in `ℝ × ℝ` of a closed lattice walk `v : Fin L → Fin M × Fin N`. -/
def cycleTrace {M N L : ℕ} (v : Fin L → Fin M × Fin N) : Set (ℝ × ℝ) :=
  ⋃ t : Fin L, segment ℝ (gridEmbed (v t)) (gridEmbed (v (finNext t)))

/-- Membership characterization of `cycleTrace`. -/
theorem mem_cycleTrace_iff {M N L : ℕ} (v : Fin L → Fin M × Fin N) (z : ℝ × ℝ) :
    z ∈ cycleTrace v ↔
      ∃ t : Fin L, z ∈ segment ℝ (gridEmbed (v t)) (gridEmbed (v (finNext t))) :=
  Set.mem_iUnion

/-- Planar interior sites strictly enclosed by a lattice walk `v`: grid vertices off `v` that
cannot be connected to the exterior reference point `(-1, -1)` in `(cycleTrace v)ᶜ`. -/
noncomputable def planarCycleInterior {M N L : ℕ} (v : Fin L → Fin M × Fin N) :
    Finset (Fin M × Fin N) :=
  @Finset.filter (Fin M × Fin N)
    (fun p ↦ p ∉ Set.range v ∧ ¬ JoinedIn (cycleTrace v)ᶜ (gridEmbed p) ((-1 : ℝ), (-1 : ℝ)))
    (Classical.decPred _) Finset.univ

/-- Membership characterization of `planarCycleInterior`. -/
theorem mem_planarCycleInterior {M N L : ℕ} (v : Fin L → Fin M × Fin N) (p : Fin M × Fin N) :
    p ∈ planarCycleInterior v ↔
      p ∉ Set.range v ∧ ¬ JoinedIn (cycleTrace v)ᶜ (gridEmbed p) ((-1 : ℝ), (-1 : ℝ)) := by
  simp only [planarCycleInterior, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma mem_segment_Icc_of_succ {a b : ℕ} {t : ℝ} (h : a + 1 = b)
    (ht : t ∈ segment ℝ (a : ℝ) (b : ℝ)) : (a : ℝ) ≤ t ∧ t ≤ ((a + 1 : ℕ) : ℝ) := by
  have hle : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (by omega)
  rw [segment_eq_Icc hle, Set.mem_Icc, ← h] at ht
  exact ht

private lemma mem_segment_gridAdj {M N : ℕ} {u v : Fin M × Fin N} (h : IsGridAdj u v)
    {z : ℝ × ℝ} (hz : z ∈ segment ℝ (gridEmbed u) (gridEmbed v)) :
    (u.2 = v.2 ∧ z.2 = (u.2.val : ℝ) ∧
      ∃ a : ℕ, (a = u.1.val ∧ a + 1 = v.1.val ∨ a = v.1.val ∧ a + 1 = u.1.val) ∧
        (a : ℝ) ≤ z.1 ∧ z.1 ≤ ((a + 1 : ℕ) : ℝ)) ∨
    (u.1 = v.1 ∧ z.1 = (u.1.val : ℝ) ∧
      ∃ b : ℕ, (b = u.2.val ∧ b + 1 = v.2.val ∨ b = v.2.val ∧ b + 1 = u.2.val) ∧
        (b : ℝ) ≤ z.2 ∧ z.2 ≤ ((b + 1 : ℕ) : ℝ)) := by
  obtain ⟨hz1, hz2⟩ := Prod.segment_subset (gridEmbed u) (gridEmbed v) hz
  rcases h with ⟨h2, h1 | h1⟩ | ⟨h1, h2 | h2⟩
  · left
    rw [gridEmbed_snd, gridEmbed_snd, ← h2, segment_same ℝ, Set.mem_singleton_iff] at hz2
    exact ⟨h2, hz2, u.1.val, Or.inl ⟨rfl, h1⟩, mem_segment_Icc_of_succ h1 hz1⟩
  · left
    rw [gridEmbed_snd, gridEmbed_snd, ← h2, segment_same ℝ, Set.mem_singleton_iff] at hz2
    rw [segment_symm ℝ] at hz1
    exact ⟨h2, hz2, v.1.val, Or.inr ⟨rfl, h1⟩, mem_segment_Icc_of_succ h1 hz1⟩
  · right
    rw [gridEmbed_fst, gridEmbed_fst, ← h1, segment_same ℝ, Set.mem_singleton_iff] at hz1
    exact ⟨h1, hz1, u.2.val, Or.inl ⟨rfl, h2⟩, mem_segment_Icc_of_succ h2 hz2⟩
  · right
    rw [gridEmbed_fst, gridEmbed_fst, ← h1, segment_same ℝ, Set.mem_singleton_iff] at hz1
    rw [segment_symm ℝ] at hz2
    exact ⟨h1, hz1, v.2.val, Or.inr ⟨rfl, h2⟩, mem_segment_Icc_of_succ h2 hz2⟩

private lemma segment_gridAdj_disjoint_hv {M N : ℕ} {u₁ v₁ u₂ v₂ : Fin M × Fin N}
    (h1y : u₁.2 = v₁.2) (h2x : u₂.1 = v₂.1) {a₁ b₂ : ℕ} {z : ℝ × ℝ}
    (hz1y : z.2 = (u₁.2.val : ℝ)) (hz2x : z.1 = (u₂.1.val : ℝ))
    (ha₁ : a₁ = u₁.1.val ∧ a₁ + 1 = v₁.1.val ∨ a₁ = v₁.1.val ∧ a₁ + 1 = u₁.1.val)
    (hb₂ : b₂ = u₂.2.val ∧ b₂ + 1 = v₂.2.val ∨ b₂ = v₂.2.val ∧ b₂ + 1 = u₂.2.val)
    (hza₁L : (a₁ : ℝ) ≤ z.1) (hza₁R : z.1 ≤ ((a₁ + 1 : ℕ) : ℝ))
    (hzb₂L : (b₂ : ℝ) ≤ z.2) (hzb₂R : z.2 ≤ ((b₂ + 1 : ℕ) : ℝ))
    (hu₁₂ : u₁ ≠ u₂) (hu₁₂' : u₁ ≠ v₂) (hv₁₂ : v₁ ≠ u₂) (hv₁₂' : v₁ ≠ v₂) : False := by
  have _h1y' : u₁.2.val = v₁.2.val := congrArg Fin.val h1y
  have _h2x' : u₂.1.val = v₂.1.val := congrArg Fin.val h2x
  have hxL : a₁ ≤ u₂.1.val := Nat.cast_le.mp (hz2x ▸ hza₁L)
  have hxR : u₂.1.val ≤ a₁ + 1 := Nat.cast_le.mp (hz2x ▸ hza₁R)
  have hyL : b₂ ≤ u₁.2.val := Nat.cast_le.mp (hz1y ▸ hzb₂L)
  have hyR : u₁.2.val ≤ b₂ + 1 := Nat.cast_le.mp (hz1y ▸ hzb₂R)
  have c12 : ¬(u₁.1.val = u₂.1.val ∧ u₁.2.val = u₂.2.val) :=
    fun ⟨hx, hy⟩ ↦ hu₁₂ (Prod.ext (Fin.ext hx) (Fin.ext hy))
  have c12' : ¬(u₁.1.val = v₂.1.val ∧ u₁.2.val = v₂.2.val) :=
    fun ⟨hx, hy⟩ ↦ hu₁₂' (Prod.ext (Fin.ext hx) (Fin.ext hy))
  have c22 : ¬(v₁.1.val = u₂.1.val ∧ v₁.2.val = u₂.2.val) :=
    fun ⟨hx, hy⟩ ↦ hv₁₂ (Prod.ext (Fin.ext hx) (Fin.ext hy))
  have c22' : ¬(v₁.1.val = v₂.1.val ∧ v₁.2.val = v₂.2.val) :=
    fun ⟨hx, hy⟩ ↦ hv₁₂' (Prod.ext (Fin.ext hx) (Fin.ext hy))
  omega

/-- Two nearest-neighbor grid edge segments sharing no endpoint are disjoint in `ℝ × ℝ`. -/
theorem segment_gridAdj_disjoint_of_not_mem {M N : ℕ} {u₁ v₁ u₂ v₂ : Fin M × Fin N}
    (h₁ : IsGridAdj u₁ v₁) (h₂ : IsGridAdj u₂ v₂)
    (hu₁₂ : u₁ ≠ u₂) (hu₁₂' : u₁ ≠ v₂) (hv₁₂ : v₁ ≠ u₂) (hv₁₂' : v₁ ≠ v₂) :
    Disjoint (segment ℝ (gridEmbed u₁) (gridEmbed v₁))
      (segment ℝ (gridEmbed u₂) (gridEmbed v₂)) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rcases mem_segment_gridAdj h₁ hz₁ with
    ⟨h1y, hz1y, a₁, ha₁, hza₁L, hza₁R⟩ | ⟨h1x, hz1x, b₁, hb₁, hzb₁L, hzb₁R⟩ <;>
  rcases mem_segment_gridAdj h₂ hz₂ with
    ⟨h2y, hz2y, a₂, ha₂, hza₂L, hza₂R⟩ | ⟨h2x, hz2x, b₂, hb₂, hzb₂L, hzb₂R⟩
  · have hy : u₁.2.val = u₂.2.val := Nat.cast_injective (hz1y.symm.trans hz2y)
    have h1y' : u₁.2.val = v₁.2.val := congrArg Fin.val h1y
    have h2y' : u₂.2.val = v₂.2.val := congrArg Fin.val h2y
    have ha12 : a₁ ≤ a₂ + 1 := Nat.cast_le.mp (hza₁L.trans hza₂R)
    have ha21 : a₂ ≤ a₁ + 1 := Nat.cast_le.mp (hza₂L.trans hza₁R)
    have n12 : u₁.1.val ≠ u₂.1.val := fun h ↦ hu₁₂ (Prod.ext (Fin.ext h) (Fin.ext hy))
    have n12' : u₁.1.val ≠ v₂.1.val :=
      fun h ↦ hu₁₂' (Prod.ext (Fin.ext h) (Fin.ext (hy.trans h2y')))
    have n22 : v₁.1.val ≠ u₂.1.val :=
      fun h ↦ hv₁₂ (Prod.ext (Fin.ext h) (Fin.ext (h1y'.symm.trans hy)))
    have n22' : v₁.1.val ≠ v₂.1.val :=
      fun h ↦ hv₁₂' (Prod.ext (Fin.ext h) (Fin.ext (h1y'.symm.trans (hy.trans h2y'))))
    omega
  · exact segment_gridAdj_disjoint_hv h1y h2x hz1y hz2x ha₁ hb₂ hza₁L hza₁R hzb₂L hzb₂R
      hu₁₂ hu₁₂' hv₁₂ hv₁₂'
  · exact segment_gridAdj_disjoint_hv h2y h1x hz2y hz1x ha₂ hb₁ hza₂L hza₂R hzb₁L hzb₁R
      hu₁₂.symm hv₁₂.symm hu₁₂'.symm hv₁₂'.symm
  · have hx : u₁.1.val = u₂.1.val := Nat.cast_injective (hz1x.symm.trans hz2x)
    have h1x' : u₁.1.val = v₁.1.val := congrArg Fin.val h1x
    have h2x' : u₂.1.val = v₂.1.val := congrArg Fin.val h2x
    have hb12 : b₁ ≤ b₂ + 1 := Nat.cast_le.mp (hzb₁L.trans hzb₂R)
    have hb21 : b₂ ≤ b₁ + 1 := Nat.cast_le.mp (hzb₂L.trans hzb₁R)
    have n12 : u₁.2.val ≠ u₂.2.val := fun h ↦ hu₁₂ (Prod.ext (Fin.ext hx) (Fin.ext h))
    have n12' : u₁.2.val ≠ v₂.2.val :=
      fun h ↦ hu₁₂' (Prod.ext (Fin.ext (hx.trans h2x')) (Fin.ext h))
    have n22 : v₁.2.val ≠ u₂.2.val :=
      fun h ↦ hv₁₂ (Prod.ext (Fin.ext (h1x'.symm.trans hx)) (Fin.ext h))
    have n22' : v₁.2.val ≠ v₂.2.val :=
      fun h ↦ hv₁₂' (Prod.ext (Fin.ext (h1x'.symm.trans (hx.trans h2x'))) (Fin.ext h))
    omega

private def gridSegmentPath (x y : ℝ × ℝ) : Path x y where
  toFun t := ((1 - (t : ℝ)) * x.1 + (t : ℝ) * y.1, (1 - (t : ℝ)) * x.2 + (t : ℝ) * y.2)
  continuous_toFun := Continuous.prodMk (by fun_prop) (by fun_prop)
  source' := Prod.ext (by simp) (by simp)
  target' := Prod.ext (by simp) (by simp)

private lemma gridSegmentPath_apply (x y : ℝ × ℝ) (t : Set.Icc (0 : ℝ) 1) :
    gridSegmentPath x y t =
      ((1 - (t : ℝ)) * x.1 + (t : ℝ) * y.1, (1 - (t : ℝ)) * x.2 + (t : ℝ) * y.2) := rfl

private lemma gridSegmentPath_mem_segment (x y : ℝ × ℝ) (t : Set.Icc (0 : ℝ) 1) :
    gridSegmentPath x y t ∈ segment ℝ x y := by
  refine ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.mpr t.2.2, t.2.1, sub_add_cancel _ _, Prod.ext ?_ ?_⟩
  · rw [gridSegmentPath_apply]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  · rw [gridSegmentPath_apply]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]

private lemma gridTransitionCycle_step_isGridAdj {M N k : ℕ}
    {M₁ M₂ : PerfectMatching (Fin M × Fin N)}
    (hM₁ : IsGridMatching M₁) (hM₂ : IsGridMatching M₂)
    {v : Fin (2 * k) → Fin M × Fin N} (htc : IsGridTransitionCycle M₁ M₂ v)
    (t : Fin (2 * k)) : IsGridAdj (v t) (v (finNext t)) := by
  rcases htc with ⟨_, _, hM₁_cyc, hM₂_cyc⟩
  by_cases h0 : t.val % 2 = 0
  · let j : Fin k := ⟨t.val / 2, by omega⟩
    have ht : t = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    have hfn : finNext t = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by
      rw [finNext_val, Nat.mod_eq_of_lt (by omega)]; dsimp [j]; omega)
    have hstep : M₁.val (v t) = v (finNext t) := by
      have h1 := hM₁_cyc j; rwa [← ht, ← hfn] at h1
    rw [← hstep]; exact hM₁ (v t)
  · let j : Fin k := ⟨t.val / 2, by omega⟩
    have ht : t = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    have hstep : M₂.val (v t) = v (finNext t) := by
      have h2 := hM₂_cyc j; rwa [← ht] at h2
    rw [← hstep]; exact hM₂ (v t)

private lemma gridTransitionCycle_notMem_range {M N k : ℕ}
    (M₁ M₂ : PerfectMatching (Fin M × Fin N)) (v : Fin (2 * k) → Fin M × Fin N)
    (htc : IsGridTransitionCycle M₁ M₂ v) {p : Fin M × Fin N} (hp : p ∉ Set.range v) :
    M₁.val p ∉ Set.range v := by
  rintro ⟨t, ht⟩
  apply hp
  have hM₁_cyc := htc.2.2.1
  have hp_eq : p = M₁.val (v t) := (M₁.apply_eq_of_apply_eq ht.symm).symm
  rw [hp_eq]
  by_cases h0 : t.val % 2 = 0
  · let j : Fin k := ⟨t.val / 2, by omega⟩
    have ht_eq : (⟨2 * j.val, by omega⟩ : Fin (2 * k)) = t := Fin.ext (by dsimp [j]; omega)
    exact ⟨⟨2 * j.val + 1, by omega⟩, (ht_eq ▸ hM₁_cyc j).symm⟩
  · let j : Fin k := ⟨t.val / 2, by omega⟩
    have ht_eq : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * k)) = t := Fin.ext (by dsimp [j]; omega)
    have h1 := M₁.apply_eq_of_apply_eq (hM₁_cyc j)
    rw [ht_eq] at h1
    exact ⟨⟨2 * j.val, by omega⟩, h1.symm⟩

/-- **Theorem B (Kasteleyn, grid form, L1161)**: every transition cycle `v` between two planar
grid perfect matchings `M₁, M₂` encloses an even number of interior lattice sites in
`planarCycleInterior v`. -/
theorem kasteleyn_theorem_B_grid {M N k : ℕ} {M₁ M₂ : PerfectMatching (Fin M × Fin N)}
    (hM₁ : IsGridMatching M₁) (hM₂ : IsGridMatching M₂)
    (v : Fin (2 * k) → Fin M × Fin N) (htc : IsGridTransitionCycle M₁ M₂ v) :
    Even (planarCycleInterior v).card := by
  refine M₁.prop.even_card_of_mapsTo fun p hp ↦ ?_
  rw [mem_planarCycleInterior] at hp ⊢
  rcases hp with ⟨hp_range, hp_ext⟩
  have hq_range : M₁.val p ∉ Set.range v :=
    gridTransitionCycle_notMem_range M₁ M₂ v htc hp_range
  refine ⟨hq_range, fun hq_ext ↦ hp_ext ?_⟩
  have hseg_sub : segment ℝ (gridEmbed p) (gridEmbed (M₁.val p)) ⊆ (cycleTrace v)ᶜ := by
    intro z hz htrace
    simp only [cycleTrace, Set.mem_iUnion] at htrace
    rcases htrace with ⟨t, ht⟩
    have hdisj := segment_gridAdj_disjoint_of_not_mem (hM₁ p)
      (gridTransitionCycle_step_isGridAdj hM₁ hM₂ htc t)
      (fun h ↦ hp_range ⟨t, h.symm⟩) (fun h ↦ hp_range ⟨finNext t, h.symm⟩)
      (fun h ↦ hq_range ⟨t, h.symm⟩) (fun h ↦ hq_range ⟨finNext t, h.symm⟩)
    exact Set.disjoint_left.mp hdisj hz ht
  have hpq : JoinedIn (cycleTrace v)ᶜ (gridEmbed p) (gridEmbed (M₁.val p)) :=
    ⟨gridSegmentPath (gridEmbed p) (gridEmbed (M₁.val p)),
      fun t ↦ hseg_sub (gridSegmentPath_mem_segment _ _ t)⟩
  exact hpq.trans hq_ext

private lemma lineSign_false_ne_zero_iff {L : ℕ} (a b : Fin L) :
    lineSign L false 1 a b ≠ 0 ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val := by
  unfold lineSign
  by_cases h1 : a.val + 1 = b.val
  · simp [h1]
  · by_cases h2 : b.val + 1 = a.val <;> simp [h1, h2]

private lemma isGridMatching_congr_symm {m N : ℕ} (M : PerfectMatching (Fin (2 * (m * N))))
    (hM : IsLatticeMatching false false M) :
    IsGridMatching (PerfectMatching.congr (evenGridEquiv m N).symm M) := by
  intro p
  obtain ⟨u, rfl⟩ := (evenGridEquiv m N).symm.surjective p
  rw [PerfectMatching.congr_val_apply_apply]
  rcases (isLatticeMatching_iff false false M).mp hM u with ⟨h2, h1⟩ | ⟨h1, h2⟩
  · left; exact ⟨h2, (lineSign_false_ne_zero_iff _ _).mp h1⟩
  · right; exact ⟨h1, (lineSign_false_ne_zero_iff _ _).mp h2⟩

/-- **Theorem B (Kasteleyn, L1161)**: on the planar rectangular lattice `G(2m, N)` (`hw = vw =
false`), every transition cycle `v` between two planar lattice perfect matchings `M₁, M₂`
encloses an even number of interior lattice sites in `planarCycleInterior`. -/
theorem kasteleyn_theorem_B {m N k : ℕ} {M₁ M₂ : PerfectMatching (Fin (2 * (m * N)))}
    (hM₁ : IsLatticeMatching false false M₁) (hM₂ : IsLatticeMatching false false M₂)
    (v : Fin (2 * k) → Fin (2 * (m * N))) (htc : IsTransitionCycle M₁ M₂ v) :
    Even (planarCycleInterior (fun i ↦ (evenGridEquiv m N).symm (v i))).card := by
  let e := (evenGridEquiv m N).symm
  let M₁' := PerfectMatching.congr e M₁
  let M₂' := PerfectMatching.congr e M₂
  have hM₁' : IsGridMatching M₁' := isGridMatching_congr_symm M₁ hM₁
  have hM₂' : IsGridMatching M₂' := isGridMatching_congr_symm M₂ hM₂
  have htc' : IsGridTransitionCycle M₁' M₂' (fun i ↦ e (v i)) := by
    rcases (isTransitionCycle_iff M₁ M₂ v).mp htc with ⟨hk, hinj, h1, h2⟩
    refine ⟨hk, e.injective.comp hinj, fun j ↦ ?_, fun j ↦ ?_⟩
    · simp only [M₁', PerfectMatching.congr_val_apply_apply]; exact congrArg e (h1 j)
    · simp only [M₂', PerfectMatching.congr_val_apply_apply]; exact congrArg e (h2 j)
  exact kasteleyn_theorem_B_grid hM₁' hM₂' (fun i ↦ e (v i)) htc'

/-! ### 5. Non-Vacuity on `G(4, 4)` and `style/theoremb.jpg` Obstruction on `G(4, 3)` -/

private lemma exists_mem_path_linf_eq {p q : ℝ × ℝ} {c r : ℝ} (γ : Path p q)
    (hp : max |p.1 - c| |p.2 - c| ≤ r) (hq : r ≤ max |q.1 - c| |q.2 - c|) :
    ∃ τ : Set.Icc (0 : ℝ) 1, max |(γ τ).1 - c| |(γ τ).2 - c| = r := by
  have hf1 : Continuous fun t ↦ (γ.extend t).1 - c :=
    (continuous_fst.comp γ.continuous_extend).sub continuous_const
  have hf2 : Continuous fun t ↦ (γ.extend t).2 - c :=
    (continuous_snd.comp γ.continuous_extend).sub continuous_const
  let f : ℝ → ℝ := fun t ↦ max |(γ.extend t).1 - c| |(γ.extend t).2 - c|
  have hf : ContinuousOn f (Set.Icc (0 : ℝ) 1) := (hf1.abs.max hf2.abs).continuousOn
  have h0 : f 0 = max |p.1 - c| |p.2 - c| := by simp only [f, Path.extend_zero]
  have h1 : f 1 = max |q.1 - c| |q.2 - c| := by simp only [f, Path.extend_one]
  have hr : r ∈ f '' Set.Icc (0 : ℝ) 1 :=
    intermediate_value_Icc zero_le_one hf ⟨h0 ▸ hp, h1 ▸ hq⟩
  rcases hr with ⟨t, ht, hft⟩
  refine ⟨⟨t, ht⟩, ?_⟩
  rw [← Path.extend_apply γ ht]
  exact hft

private lemma eq_boundary_of_linf_eq {x y c r : ℝ} (h : max |x - c| |y - c| = r) :
    ((x = c - r ∨ x = c + r) ∧ c - r ≤ y ∧ y ≤ c + r) ∨
    ((y = c - r ∨ y = c + r) ∧ c - r ≤ x ∧ x ≤ c + r) := by
  have hxle : |x - c| ≤ r := (le_max_left _ _).trans_eq h
  have hyle : |y - c| ≤ r := (le_max_right _ _).trans_eq h
  obtain ⟨hx1, hx2⟩ := abs_le.mp hxle
  obtain ⟨hy1, hy2⟩ := abs_le.mp hyle
  rcases max_choice |x - c| |y - c| with hmx | hmy
  · left
    have _hxr : |x - c| = r := hmx.symm.trans h
    refine ⟨?_, by linarith, by linarith⟩
    rcases abs_choice (x - c) with _ | _ <;> [right; left] <;> linarith
  · right
    have _hyr : |y - c| = r := hmy.symm.trans h
    refine ⟨?_, by linarith, by linarith⟩
    rcases abs_choice (y - c) with _ | _ <;> [right; left] <;> linarith

private lemma mem_segment_grid_of_uIcc {M N : ℕ} {u w : Fin M × Fin N}
    (h : u.2 = w.2 ∨ u.1 = w.1) {x y : ℝ}
    (hx : x ∈ Set.uIcc (u.1.val : ℝ) (w.1.val : ℝ))
    (hy : y ∈ Set.uIcc (u.2.val : ℝ) (w.2.val : ℝ)) :
    (x, y) ∈ segment ℝ (gridEmbed u) (gridEmbed w) := by
  rcases h with h2 | h1
  · rw [← h2, Set.uIcc_self, Set.mem_singleton_iff] at hy
    subst hy
    have hw : gridEmbed w = ((w.1.val : ℝ), (u.2.val : ℝ)) :=
      Prod.ext rfl (congrArg (fun k : Fin N ↦ (k.val : ℝ)) h2.symm)
    have hu : gridEmbed u = ((u.1.val : ℝ), (u.2.val : ℝ)) := rfl
    rw [hu, hw, ← Prod.image_mk_segment_left, segment_eq_uIcc]
    exact ⟨x, hx, rfl⟩
  · rw [← h1, Set.uIcc_self, Set.mem_singleton_iff] at hx
    subst hx
    have hw : gridEmbed w = ((u.1.val : ℝ), (w.2.val : ℝ)) :=
      Prod.ext (congrArg (fun k : Fin M ↦ (k.val : ℝ)) h1.symm) rfl
    have hu : gridEmbed u = ((u.1.val : ℝ), (u.2.val : ℝ)) := rfl
    rw [hu, hw, ← Prod.image_mk_segment_right, segment_eq_uIcc]
    exact ⟨y, hy, rfl⟩

private lemma mem_cycleTrace_vert_step {M N L : ℕ} (v : Fin L → Fin M × Fin N) (t : Fin L)
    (a b₁ b₂ : ℕ) (h : (v t).1.val = a ∧ (v t).2.val = b₁ ∧
      (v (finNext t)).1.val = a ∧ (v (finNext t)).2.val = b₂)
    {x y : ℝ} (hx : x = (a : ℝ)) (hy : y ∈ Set.uIcc (b₁ : ℝ) (b₂ : ℝ)) :
    (x, y) ∈ cycleTrace v := by
  refine Set.mem_iUnion.mpr ⟨t, mem_segment_grid_of_uIcc
    (Or.inr (Fin.ext (h.1.trans h.2.2.1.symm))) ?_ ?_⟩
  · rw [h.1, h.2.2.1, hx]; exact Set.left_mem_uIcc
  · rw [h.2.1, h.2.2.2]; exact hy

private lemma mem_cycleTrace_horiz_step {M N L : ℕ} (v : Fin L → Fin M × Fin N) (t : Fin L)
    (a₁ a₂ b : ℕ) (h : (v t).1.val = a₁ ∧ (v t).2.val = b ∧
      (v (finNext t)).1.val = a₂ ∧ (v (finNext t)).2.val = b)
    {x y : ℝ} (hx : x ∈ Set.uIcc (a₁ : ℝ) (a₂ : ℝ)) (hy : y = (b : ℝ)) :
    (x, y) ∈ cycleTrace v := by
  refine Set.mem_iUnion.mpr ⟨t, mem_segment_grid_of_uIcc
    (Or.inl (Fin.ext (h.2.1.trans h.2.2.2.symm))) ?_ ?_⟩
  · rw [h.1, h.2.2.1]; exact hx
  · rw [h.2.1, h.2.2.2, hy]; exact Set.left_mem_uIcc

private def nonvacM1Fun (p : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  match p.1.val, p.2.val with
  | 0, 0 => (1, 0) | 1, 0 => (0, 0) | 2, 0 => (3, 0) | 3, 0 => (2, 0)
  | 3, 1 => (3, 2) | 3, 2 => (3, 1) | 3, 3 => (2, 3) | 2, 3 => (3, 3)
  | 1, 3 => (0, 3) | 0, 3 => (1, 3) | 0, 2 => (0, 1) | 0, 1 => (0, 2)
  | 1, 1 => (2, 1) | 2, 1 => (1, 1) | 1, 2 => (2, 2) | 2, 2 => (1, 2)
  | _, _ => p

private def nonvacM2Fun (p : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  match p.1.val, p.2.val with
  | 1, 0 => (2, 0) | 2, 0 => (1, 0) | 3, 0 => (3, 1) | 3, 1 => (3, 0)
  | 3, 2 => (3, 3) | 3, 3 => (3, 2) | 2, 3 => (1, 3) | 1, 3 => (2, 3)
  | 0, 3 => (0, 2) | 0, 2 => (0, 3) | 0, 1 => (0, 0) | 0, 0 => (0, 1)
  | 1, 1 => (2, 1) | 2, 1 => (1, 1) | 1, 2 => (2, 2) | 2, 2 => (1, 2)
  | _, _ => p

private def nonvacCycle4 (t : Fin 12) : Fin 4 × Fin 4 :=
  match t.val with
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (2, 0) | 3 => (3, 0)
  | 4 => (3, 1) | 5 => (3, 2) | 6 => (3, 3) | 7 => (2, 3)
  | 8 => (1, 3) | 9 => (0, 3) | 10 => (0, 2) | _ => (0, 1)

private lemma nonvacM1Fun_involutive : Function.Involutive nonvacM1Fun := by
  intro p; revert p; decide

private lemma nonvacM1Fun_ne (p : Fin 4 × Fin 4) : nonvacM1Fun p ≠ p := by revert p; decide

private lemma nonvacM2Fun_involutive : Function.Involutive nonvacM2Fun := by
  intro p; revert p; decide

private lemma nonvacM2Fun_ne (p : Fin 4 × Fin 4) : nonvacM2Fun p ≠ p := by revert p; decide

private lemma isLatticeMatching_false_congr {m N : ℕ}
    (P : PerfectMatching (Fin (2 * m) × Fin N)) (hP : IsGridMatching P) :
    IsLatticeMatching false false (PerfectMatching.congr (evenGridEquiv m N) P) := by
  rw [isLatticeMatching_iff]
  intro u
  obtain ⟨p, rfl⟩ := (evenGridEquiv m N).surjective u
  simp only [Equiv.symm_apply_apply, PerfectMatching.congr_val_apply_apply]
  rcases hP p with ⟨h2, h1⟩ | ⟨h1, h2⟩
  · left; exact ⟨h2, (lineSign_false_ne_zero_iff _ _).mpr h1⟩
  · right; exact ⟨h1, (lineSign_false_ne_zero_iff _ _).mpr h2⟩

private lemma isGridMatching_nonvacM1 :
    IsGridMatching (PerfectMatching.ofInvolutive (f := nonvacM1Fun)
      nonvacM1Fun_involutive nonvacM1Fun_ne) := by
  intro p
  rw [isGridAdj_iff, PerfectMatching.ofInvolutive_apply]
  revert p; decide

private lemma isGridMatching_nonvacM2 :
    IsGridMatching (PerfectMatching.ofInvolutive (f := nonvacM2Fun)
      nonvacM2Fun_involutive nonvacM2Fun_ne) := by
  intro p
  rw [isGridAdj_iff, PerfectMatching.ofInvolutive_apply]
  revert p; decide

private lemma mem_cycleTrace_nonvacCycle4_of_linf_eq {z : ℝ × ℝ}
    (hz : max |z.1 - 3 / 2| |z.2 - 3 / 2| = 3 / 2) :
    z ∈ cycleTrace nonvacCycle4 := by
  rcases z with ⟨x, y⟩
  rcases eq_boundary_of_linf_eq hz with ⟨hx0 | hx3, hyL, hyR⟩ | ⟨hy0 | hy3, hxL, hxR⟩
  · have hx' : x = 0 := by linarith
    rcases le_total y 1 with hy1 | hy1
    · exact mem_cycleTrace_vert_step nonvacCycle4 11 0 1 0 (by decide) (by rw [hx']; norm_num)
        (Set.mem_uIcc_of_ge (by norm_num; linarith) (by norm_num; linarith))
    · rcases le_total y 2 with hy2 | hy2
      · exact mem_cycleTrace_vert_step nonvacCycle4 10 0 2 1 (by decide) (by rw [hx']; norm_num)
          (Set.mem_uIcc_of_ge (by norm_num; linarith) (by norm_num; linarith))
      · exact mem_cycleTrace_vert_step nonvacCycle4 9 0 3 2 (by decide) (by rw [hx']; norm_num)
          (Set.mem_uIcc_of_ge (by norm_num; linarith) (by norm_num; linarith))
  · have hx' : x = 3 := by linarith
    rcases le_total y 1 with hy1 | hy1
    · exact mem_cycleTrace_vert_step nonvacCycle4 3 3 0 1 (by decide) (by rw [hx']; norm_num)
        (Set.mem_uIcc_of_le (by norm_num; linarith) (by norm_num; linarith))
    · rcases le_total y 2 with hy2 | hy2
      · exact mem_cycleTrace_vert_step nonvacCycle4 4 3 1 2 (by decide) (by rw [hx']; norm_num)
          (Set.mem_uIcc_of_le (by norm_num; linarith) (by norm_num; linarith))
      · exact mem_cycleTrace_vert_step nonvacCycle4 5 3 2 3 (by decide) (by rw [hx']; norm_num)
          (Set.mem_uIcc_of_le (by norm_num; linarith) (by norm_num; linarith))
  · have hy' : y = 0 := by linarith
    rcases le_total x 1 with hx1 | hx1
    · exact mem_cycleTrace_horiz_step nonvacCycle4 0 0 1 0 (by decide)
        (Set.mem_uIcc_of_le (by norm_num; linarith) (by norm_num; linarith)) (by rw [hy']; norm_num)
    · rcases le_total x 2 with hx2 | hx2
      · exact mem_cycleTrace_horiz_step nonvacCycle4 1 1 2 0 (by decide)
          (Set.mem_uIcc_of_le (by norm_num; linarith) (by norm_num; linarith))
          (by rw [hy']; norm_num)
      · exact mem_cycleTrace_horiz_step nonvacCycle4 2 2 3 0 (by decide)
          (Set.mem_uIcc_of_le (by norm_num; linarith) (by norm_num; linarith))
          (by rw [hy']; norm_num)
  · have hy' : y = 3 := by linarith
    rcases le_total x 1 with hx1 | hx1
    · exact mem_cycleTrace_horiz_step nonvacCycle4 8 1 0 3 (by decide)
        (Set.mem_uIcc_of_ge (by norm_num; linarith) (by norm_num; linarith)) (by rw [hy']; norm_num)
    · rcases le_total x 2 with hx2 | hx2
      · exact mem_cycleTrace_horiz_step nonvacCycle4 7 2 1 3 (by decide)
          (Set.mem_uIcc_of_ge (by norm_num; linarith) (by norm_num; linarith))
          (by rw [hy']; norm_num)
      · exact mem_cycleTrace_horiz_step nonvacCycle4 6 3 2 3 (by decide)
          (Set.mem_uIcc_of_ge (by norm_num; linarith) (by norm_num; linarith))
          (by rw [hy']; norm_num)

private lemma nonvacCycle4_cases (p : Fin 4 × Fin 4) :
    p = (1, 1) ∨ p = (1, 2) ∨ p = (2, 1) ∨ p = (2, 2) ∨ ∃ t : Fin 12, nonvacCycle4 t = p := by
  revert p; decide

private lemma planarCycleInterior_nonvacCycle4 :
    planarCycleInterior nonvacCycle4 =
      ({((1 : Fin 4), (1 : Fin 4)), (1, 2), (2, 1), (2, 2)} : Finset (Fin 4 × Fin 4)) := by
  ext p
  rw [mem_planarCycleInterior]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hnr, _⟩
    rcases nonvacCycle4_cases p with h | h | h | h | ⟨t, ht⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact False.elim (hnr ⟨t, ht⟩)
  · intro hp
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht⟩
      rcases hp with rfl | rfl | rfl | rfl <;> exact absurd ht (by revert t; decide)
    · rintro ⟨γ, hγ⟩
      have hp_le : max |(gridEmbed p).1 - 3 / 2| |(gridEmbed p).2 - 3 / 2| ≤ 3 / 2 := by
        rcases hp with rfl | rfl | rfl | rfl
        · change max |((1 : ℕ) : ℝ) - 3 / 2| |((1 : ℕ) : ℝ) - 3 / 2| ≤ 3 / 2; norm_num
        · change max |((1 : ℕ) : ℝ) - 3 / 2| |((2 : ℕ) : ℝ) - 3 / 2| ≤ 3 / 2; norm_num
        · change max |((2 : ℕ) : ℝ) - 3 / 2| |((1 : ℕ) : ℝ) - 3 / 2| ≤ 3 / 2; norm_num
        · change max |((2 : ℕ) : ℝ) - 3 / 2| |((2 : ℕ) : ℝ) - 3 / 2| ≤ 3 / 2; norm_num
      have hq_ge : (3 / 2 : ℝ) ≤ max |(-1 : ℝ) - 3 / 2| |(-1 : ℝ) - 3 / 2| := by norm_num
      obtain ⟨τ, hτ⟩ := exists_mem_path_linf_eq γ hp_le hq_ge
      exact hγ τ (mem_cycleTrace_nonvacCycle4_of_linf_eq hτ)

/-- Joint intended-domain non-vacuity of `kasteleyn_theorem_B`: explicit planar lattice matchings
`M₁, M₂` and a boundary `12`-cycle `v` on `G(4, 4)` enclosing the `4` interior sites
`{(1, 1), (1, 2), (2, 1), (2, 2)}`. -/
theorem kasteleyn_theorem_B_nonvacuous :
    ∃ (M₁ M₂ : PerfectMatching (Fin (2 * (2 * 4))))
      (v : Fin (2 * 6) → Fin (2 * (2 * 4))),
      IsLatticeMatching false false M₁ ∧
      IsLatticeMatching false false M₂ ∧
      IsTransitionCycle M₁ M₂ v ∧
      (planarCycleInterior (fun i ↦ (evenGridEquiv 2 4).symm (v i))).card = 4 := by
  let M₁Grid := PerfectMatching.ofInvolutive (f := nonvacM1Fun)
    nonvacM1Fun_involutive nonvacM1Fun_ne
  let M₂Grid := PerfectMatching.ofInvolutive (f := nonvacM2Fun)
    nonvacM2Fun_involutive nonvacM2Fun_ne
  let M₁ := PerfectMatching.congr (evenGridEquiv 2 4) M₁Grid
  let M₂ := PerfectMatching.congr (evenGridEquiv 2 4) M₂Grid
  let v : Fin (2 * 6) → Fin (2 * (2 * 4)) := fun i ↦ evenGridEquiv 2 4 (nonvacCycle4 i)
  have hM₁ : IsLatticeMatching false false M₁ :=
    isLatticeMatching_false_congr (m := 2) (N := 4) M₁Grid isGridMatching_nonvacM1
  have hM₂ : IsLatticeMatching false false M₂ :=
    isLatticeMatching_false_congr (m := 2) (N := 4) M₂Grid isGridMatching_nonvacM2
  refine ⟨M₁, M₂, v, hM₁, hM₂, ⟨by omega, ?_, ?_, ?_⟩, ?_⟩
  · refine (evenGridEquiv 2 4).injective.comp fun i₁ i₂ h ↦ ?_
    revert i₁ i₂ h; decide
  · intro j
    dsimp only [v, M₁, M₁Grid]
    rw [PerfectMatching.congr_val_apply_apply, PerfectMatching.ofInvolutive_apply]
    exact congrArg (evenGridEquiv 2 4) (by revert j; decide)
  · intro j
    dsimp only [v, M₂, M₂Grid]
    rw [PerfectMatching.congr_val_apply_apply, PerfectMatching.ofInvolutive_apply]
    exact congrArg (evenGridEquiv 2 4) (by revert j; decide)
  · simp only [v, Equiv.symm_apply_apply]
    rw [planarCycleInterior_nonvacCycle4]; decide

/-- The `2 × 2` square boundary `8`-cycle in `G(4, 3)` (`style/theoremb.jpg`), enclosing
the single interior site `(1, 1)`. -/
def twoByTwoBoundaryCycle (t : Fin 8) : Fin 4 × Fin 3 :=
  match t.val with
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (2, 0) | 3 => (2, 1)
  | 4 => (2, 2) | 5 => (1, 2) | 6 => (0, 2) | _ => (0, 1)

private lemma mem_cycleTrace_twoByTwo_of_linf_eq {z : ℝ × ℝ}
    (hz : max |z.1 - 1| |z.2 - 1| = 1) :
    z ∈ cycleTrace twoByTwoBoundaryCycle := by
  rcases z with ⟨x, y⟩
  rcases eq_boundary_of_linf_eq hz with ⟨hx0 | hx2, hyL, hyR⟩ | ⟨hy0 | hy2, hxL, hxR⟩
  · have hx' : x = 0 := by linarith
    rcases le_total y 1 with hy1 | hy1
    · exact mem_cycleTrace_vert_step twoByTwoBoundaryCycle 7 0 1 0 (by decide)
        (by rw [hx']; norm_num) (Set.mem_uIcc_of_ge (by norm_num; linarith) (by norm_num; linarith))
    · exact mem_cycleTrace_vert_step twoByTwoBoundaryCycle 6 0 2 1 (by decide)
        (by rw [hx']; norm_num) (Set.mem_uIcc_of_ge (by norm_num; linarith) (by norm_num; linarith))
  · have hx' : x = 2 := by linarith
    rcases le_total y 1 with hy1 | hy1
    · exact mem_cycleTrace_vert_step twoByTwoBoundaryCycle 2 2 0 1 (by decide)
        (by rw [hx']; norm_num) (Set.mem_uIcc_of_le (by norm_num; linarith) (by norm_num; linarith))
    · exact mem_cycleTrace_vert_step twoByTwoBoundaryCycle 3 2 1 2 (by decide)
        (by rw [hx']; norm_num) (Set.mem_uIcc_of_le (by norm_num; linarith) (by norm_num; linarith))
  · have hy' : y = 0 := by linarith
    rcases le_total x 1 with hx1 | hx1
    · exact mem_cycleTrace_horiz_step twoByTwoBoundaryCycle 0 0 1 0 (by decide)
        (Set.mem_uIcc_of_le (by norm_num; linarith) (by norm_num; linarith)) (by rw [hy']; norm_num)
    · exact mem_cycleTrace_horiz_step twoByTwoBoundaryCycle 1 1 2 0 (by decide)
        (Set.mem_uIcc_of_le (by norm_num; linarith) (by norm_num; linarith)) (by rw [hy']; norm_num)
  · have hy' : y = 2 := by linarith
    rcases le_total x 1 with hx1 | hx1
    · exact mem_cycleTrace_horiz_step twoByTwoBoundaryCycle 5 1 0 2 (by decide)
        (Set.mem_uIcc_of_ge (by norm_num; linarith) (by norm_num; linarith)) (by rw [hy']; norm_num)
    · exact mem_cycleTrace_horiz_step twoByTwoBoundaryCycle 4 2 1 2 (by decide)
        (Set.mem_uIcc_of_ge (by norm_num; linarith) (by norm_num; linarith)) (by rw [hy']; norm_num)

private lemma cycleTrace_twoByTwoBoundaryCycle_bounds {q : ℝ × ℝ}
    (hq : q ∈ cycleTrace twoByTwoBoundaryCycle) :
    0 ≤ q.1 ∧ q.1 ≤ 2 ∧ 0 ≤ q.2 ∧ q.2 ≤ 2 := by
  simp only [cycleTrace, Set.mem_iUnion] at hq
  rcases hq with ⟨t, ht⟩
  have hsub := Prod.segment_subset (gridEmbed (twoByTwoBoundaryCycle t))
    (gridEmbed (twoByTwoBoundaryCycle (finNext t))) ht
  have hbnd : ∀ s : Fin 8,
      (gridEmbed (twoByTwoBoundaryCycle s)).1 ∈ Set.Icc (0 : ℝ) 2 ∧
      (gridEmbed (twoByTwoBoundaryCycle s)).2 ∈ Set.Icc (0 : ℝ) 2 := by
    intro s
    have hval : (twoByTwoBoundaryCycle s).1.val ≤ 2 ∧ (twoByTwoBoundaryCycle s).2.val ≤ 2 := by
      revert s; decide
    exact ⟨⟨by rw [gridEmbed_fst]; exact Nat.cast_nonneg _,
        by rw [gridEmbed_fst]; exact Nat.cast_le_ofNat.mpr hval.1⟩,
      ⟨by rw [gridEmbed_snd]; exact Nat.cast_nonneg _,
        by rw [gridEmbed_snd]; exact Nat.cast_le_ofNat.mpr hval.2⟩⟩
  have hqx := Set.uIcc_subset_Icc (hbnd t).1 (hbnd (finNext t)).1 (segment_subset_uIcc _ _ hsub.1)
  have hqy := Set.uIcc_subset_Icc (hbnd t).2 (hbnd (finNext t)).2 (segment_subset_uIcc _ _ hsub.2)
  exact ⟨hqx.1, hqx.2, hqy.1, hqy.2⟩

private lemma joinedIn_twoByTwo_of_fst_eq_three (y₀ : ℝ) :
    JoinedIn (cycleTrace twoByTwoBoundaryCycle)ᶜ ((3 : ℝ), y₀) ((-1 : ℝ), (-1 : ℝ)) := by
  have h1 : JoinedIn (cycleTrace twoByTwoBoundaryCycle)ᶜ ((3 : ℝ), y₀) ((3 : ℝ), (-1 : ℝ)) := by
    refine ⟨gridSegmentPath (3, y₀) (3, -1), fun t hmem ↦ ?_⟩
    rcases cycleTrace_twoByTwoBoundaryCycle_bounds hmem with ⟨_, hq1, _, _⟩
    have hf : (gridSegmentPath (3, y₀) (3, -1) t).1 = 3 := by
      rw [gridSegmentPath_apply]; dsimp; ring
    linarith
  have h2 :
      JoinedIn (cycleTrace twoByTwoBoundaryCycle)ᶜ ((3 : ℝ), (-1 : ℝ)) ((-1 : ℝ), (-1 : ℝ)) := by
    refine ⟨gridSegmentPath (3, -1) (-1, -1), fun t hmem ↦ ?_⟩
    rcases cycleTrace_twoByTwoBoundaryCycle_bounds hmem with ⟨_, _, hq2, _⟩
    have hs : (gridSegmentPath (3, -1) (-1, -1) t).2 = -1 := by
      rw [gridSegmentPath_apply]; dsimp; ring
    linarith
  exact h1.trans h2

private lemma twoByTwoBoundaryCycle_cases (p : Fin 4 × Fin 3) :
    p = (1, 1) ∨ p.1 = 3 ∨ ∃ t : Fin 8, twoByTwoBoundaryCycle t = p := by
  revert p; decide

/-- The planar interior of the `2 × 2` boundary `8`-cycle on `G(4, 3)` is `{(1, 1)}`. -/
theorem planarCycleInterior_twoByTwoBoundaryCycle :
    planarCycleInterior twoByTwoBoundaryCycle = {((1 : Fin 4), (1 : Fin 3))} := by
  ext p
  rw [mem_planarCycleInterior, Finset.mem_singleton]
  constructor
  · rintro ⟨hnr, hnj⟩
    rcases twoByTwoBoundaryCycle_cases p with rfl | h3 | ⟨t, ht⟩
    · rfl
    · exfalso; apply hnj
      have h3' : p.1.val = 3 := by rw [h3]; rfl
      have hge : (gridEmbed p).1 = 3 := by rw [gridEmbed_fst, h3']; norm_num
      rw [show gridEmbed p = (3, (gridEmbed p).2) from Prod.ext hge rfl]
      exact joinedIn_twoByTwo_of_fst_eq_three _
    · exact False.elim (hnr ⟨t, ht⟩)
  · rintro rfl
    refine ⟨by rintro ⟨t, ht⟩; revert t; decide, fun ⟨γ, hγ⟩ ↦ ?_⟩
    have hp_le : max |(gridEmbed ((1 : Fin 4), (1 : Fin 3))).1 - 1|
        |(gridEmbed ((1 : Fin 4), (1 : Fin 3))).2 - 1| ≤ 1 := by
      change max |((1 : ℕ) : ℝ) - 1| |((1 : ℕ) : ℝ) - 1| ≤ 1; norm_num
    have hq_ge : (1 : ℝ) ≤ max |(-1 : ℝ) - 1| |(-1 : ℝ) - 1| := by norm_num
    obtain ⟨τ, hτ⟩ := exists_mem_path_linf_eq γ hp_le hq_ge
    exact hγ τ (mem_cycleTrace_twoByTwo_of_linf_eq hτ)

/-- **Source Figure `style/theoremb.jpg` obstruction**: the `2 × 2` square boundary `8`-cycle on
`G(4, 3)` encloses exactly `1` (odd) interior site `{(1, 1)}`, and hence cannot be a transition
cycle for any two planar lattice perfect matchings `M₁, M₂`. -/
theorem theoremb_odd_interior_not_transitionCycle :
    planarCycleInterior twoByTwoBoundaryCycle = {((1 : Fin 4), (1 : Fin 3))} ∧
    (planarCycleInterior twoByTwoBoundaryCycle).card = 1 ∧
    ∀ (M₁ M₂ : PerfectMatching (Fin (2 * (2 * 3)))),
      IsLatticeMatching false false M₁ → IsLatticeMatching false false M₂ →
      ¬ IsTransitionCycle M₁ M₂
        (fun i : Fin (2 * 4) ↦ evenGridEquiv 2 3 (twoByTwoBoundaryCycle i)) := by
  refine ⟨planarCycleInterior_twoByTwoBoundaryCycle, ?_, ?_⟩
  · rw [planarCycleInterior_twoByTwoBoundaryCycle, Finset.card_singleton]
  · intro M₁ M₂ hM₁ hM₂ htc
    have hev := kasteleyn_theorem_B hM₁ hM₂ _ htc
    simp only [Equiv.symm_apply_apply] at hev
    rw [planarCycleInterior_twoByTwoBoundaryCycle, Finset.card_singleton] at hev
    exact Nat.not_even_one hev

end Papers.arxiv_2504_09661
