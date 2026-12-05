module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derong Kong, Beibei Sun, Zhiqiang Wang,
   "Open dynamical systems with a moving hole", arXiv:2505.02336,
   https://arxiv.org/abs/2505.02336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2505_02336.MatrixCones

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Primitivity of Matrix Products and Block Spectral Limits for Moving-Hole Shifts

This module proves entrywise nonnegativity and `Matrix.IsPrimitive` for `poMatrix b m` and for
every positive matrix word `(poMatrix b m) ^ p * (tdMatrix b m) ^ q` (`1 ≤ p`, `3 ≤ b`, `2 ≤ m`),
and establishes the asymptotic block-limit formula for
`Real.log (Matrix.perronRoot ((poMatrix b m) ^ (n * p) * (tdMatrix b m) ^ (n * q))) / (n * (p + q))`
(`arXiv:2505.02336`).

## Main declarations

* `MovingHole.isPrimitive_poMatrix`: `poMatrix b m` is primitive for `3 ≤ b` and `2 ≤ m`.
* `MovingHole.pow_mul_pow_nonneg`: `(poMatrix b m) ^ p * (tdMatrix b m) ^ q` is entrywise
  nonnegative whenever `3 ≤ b`, `2 ≤ m`, and `1 ≤ p` (for every `q : ℕ`).
* `MovingHole.isPrimitive_pow_mul_pow`: `(poMatrix b m) ^ p * (tdMatrix b m) ^ q` is primitive
  whenever `3 ≤ b`, `2 ≤ m`, `1 ≤ p`, and `1 ≤ q` (or more generally `1 ≤ p`).
* `MovingHole.tendsto_log_perronRoot_pow_mul_pow`: asymptotic logarithmic Perron-root limit of
  `(poMatrix b m) ^ (n * p) * (tdMatrix b m) ^ (n * q)`.

## Source correspondence

- `Revision-Kong-Sun-Wang-2025.tex`:
  - Lemma `\label{lem:matrix-A-B}`: `MovingHole.pow_mul_pow_nonneg`,
    `MovingHole.isPrimitive_pow_mul_pow`.
  - Theorem `\label{thm:L-p-q}` (block spectral limit):
    `MovingHole.tendsto_log_perronRoot_pow_mul_pow`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix BigOperators Topology
open Filter

namespace MovingHole

section PrimitivityAndBlockLimit

private def HasPosSuffix {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ) (k : ℕ) : Prop :=
  (∀ j : Fin m, 0 ≤ w j) ∧ (∀ j : Fin m, w j ≤ w ⟨m - 1, Nat.sub_lt hm one_pos⟩) ∧
    (∀ j : Fin m, m ≤ (j : ℕ) + k → 0 < w j)

private lemma hasPosSuffix_poMatrix_row {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) (i : Fin m) :
    HasPosSuffix (by omega : 1 ≤ m) (poMatrix b m i) 1 := by
  have hb1 : 1 ≤ b := by omega
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hlast : poMatrix b m i ⟨m - 1, by omega⟩ = (b : ℝ) - 1 := by
    simp [poMatrix_apply, show ¬ (m - 1 + 1 < m) by omega]
  refine ⟨fun j ↦ poMatrix_nonneg hb1 i j, fun j ↦ ?_, fun j hj ↦ ?_⟩
  · rw [hlast, poMatrix_apply]; split_ifs <;> linarith
  · have hj_lt := j.isLt
    rw [show j = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega), hlast]
    linarith

private lemma hasPosSuffix_vecMul_poMatrix {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {w : Fin m → ℝ} {k : ℕ} (hk : 1 ≤ k) (hw : HasPosSuffix (by omega) w k) :
    HasPosSuffix (by omega : 1 ≤ m) (w ᵥ* poMatrix b m) (k + 1) := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hlast_pos : 0 < w ⟨m - 1, by omega⟩ := hw.2.2 ⟨m - 1, by omega⟩ (by dsimp; omega)
  have hlast_ge : w ⟨m - 1, by omega⟩ ≤ (w ᵥ* poMatrix b m) ⟨m - 1, by omega⟩ := by
    rw [vecMul_poMatrix_last (by omega)]
    have hsum_ge : w ⟨m - 1, by omega⟩ ≤ ∑ i : Fin m, w i :=
      Finset.single_le_sum (fun i _ ↦ hw.1 i) (Finset.mem_univ _)
    calc w ⟨m - 1, by omega⟩ = 1 * w ⟨m - 1, by omega⟩ := (one_mul _).symm
      _ ≤ ((b : ℝ) - 1) * w ⟨m - 1, by omega⟩ :=
          mul_le_mul_of_nonneg_right (by linarith) (hw.1 _)
      _ ≤ ((b : ℝ) - 1) * ∑ i : Fin m, w i :=
          mul_le_mul_of_nonneg_left hsum_ge (by linarith)
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hjm : (j : ℕ) + 1 < m
    · rw [vecMul_poMatrix_lt w j hjm]; exact hw.1 _
    · have hj_lt := j.isLt
      rw [show j = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact hlast_pos.le.trans hlast_ge
  · by_cases hjm : (j : ℕ) + 1 < m
    · rw [vecMul_poMatrix_lt w j hjm]; exact (hw.2.1 _).trans hlast_ge
    · have hj_lt := j.isLt
      rw [show j = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
  · by_cases hjm : (j : ℕ) + 1 < m
    · rw [vecMul_poMatrix_lt w j hjm]
      exact hw.2.2 ⟨(j : ℕ) + 1, hjm⟩ (by dsimp; omega)
    · have hj_lt := j.isLt
      rw [show j = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact hlast_pos.trans_le hlast_ge

private lemma hasPosSuffix_vecMul_tdMatrix {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {w : Fin m → ℝ} {k : ℕ} (hk : 1 ≤ k) (hw : HasPosSuffix (by omega) w k) :
    HasPosSuffix (by omega : 1 ≤ m) (w ᵥ* tdMatrix b m) (k + 1) := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hlast_pos : 0 < w ⟨m - 1, by omega⟩ := hw.2.2 ⟨m - 1, by omega⟩ (by dsimp; omega)
  have hlast_ge : w ⟨m - 1, by omega⟩ ≤ (w ᵥ* tdMatrix b m) ⟨m - 1, by omega⟩ := by
    rw [vecMul_tdMatrix_last hm]
    have hw0 := hw.2.1 ⟨0, by omega⟩
    have hbm : (2 : ℝ) * w ⟨m - 1, by omega⟩ ≤ (b : ℝ) * w ⟨m - 1, by omega⟩ :=
      mul_le_mul_of_nonneg_right (by linarith) (hw.1 _)
    linarith
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hjm : (j : ℕ) + 1 < m
    · rw [vecMul_tdMatrix_lt w j hjm]; exact hw.1 _
    · have hj_lt := j.isLt
      rw [show j = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact hlast_pos.le.trans hlast_ge
  · by_cases hjm : (j : ℕ) + 1 < m
    · rw [vecMul_tdMatrix_lt w j hjm]; exact (hw.2.1 _).trans hlast_ge
    · have hj_lt := j.isLt
      rw [show j = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
  · by_cases hjm : (j : ℕ) + 1 < m
    · rw [vecMul_tdMatrix_lt w j hjm]
      exact hw.2.2 ⟨(j : ℕ) + 1, hjm⟩ (by dsimp; omega)
    · have hj_lt := j.isLt
      rw [show j = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact hlast_pos.trans_le hlast_ge

private lemma vecMul_pow_hasPosSuffix {m : ℕ} (hm : 1 ≤ m)
    {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ (w : Fin m → ℝ) (k : ℕ), 1 ≤ k → HasPosSuffix hm w k →
      HasPosSuffix hm (w ᵥ* M) (k + 1))
    {w : Fin m → ℝ} {k : ℕ} (hk : 1 ≤ k) (hw : HasPosSuffix hm w k) (n : ℕ) :
    HasPosSuffix hm (w ᵥ* M ^ n) (k + n) := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ← add_assoc]
    exact hM _ _ (by omega) ih

private lemma row_mul_eq_vecMul {m : ℕ} (M N : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    (M * N) i = M i ᵥ* N := by
  ext j
  rw [Matrix.mul_apply, Matrix.vecMul_eq_sum]
  simp [smul_eq_mul]

private lemma pow_poMatrix_row_hasPosSuffix {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {p : ℕ} (hp : 1 ≤ p) (i : Fin m) :
    HasPosSuffix (by omega : 1 ≤ m) (((poMatrix b m) ^ p) i) p := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hp
  rw [Nat.add_comm p' 1, pow_add, pow_one, row_mul_eq_vecMul]
  have h := vecMul_pow_hasPosSuffix (by omega : 1 ≤ m)
    (fun w k hk hw ↦ hasPosSuffix_vecMul_poMatrix hb hm hk hw) (by omega : 1 ≤ 1)
    (hasPosSuffix_poMatrix_row hb hm i) p'
  simpa [add_comm] using h

private lemma pow_mul_pow_row_hasPosSuffix {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {p q : ℕ} (hp : 1 ≤ p) (i : Fin m) :
    HasPosSuffix (by omega : 1 ≤ m) (((poMatrix b m) ^ p * (tdMatrix b m) ^ q) i) (p + q) := by
  rw [row_mul_eq_vecMul]
  exact vecMul_pow_hasPosSuffix (by omega : 1 ≤ m)
    (fun w k hk hw ↦ hasPosSuffix_vecMul_tdMatrix hb hm hk hw) hp
    (pow_poMatrix_row_hasPosSuffix hb hm hp i) q

/-- `poMatrix b m` is a primitive nonnegative matrix for `3 ≤ b` and `2 ≤ m`. -/
theorem isPrimitive_poMatrix {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    (poMatrix b m).IsPrimitive := by
  refine ⟨poMatrix_nonneg (by omega), m, by omega, fun i j ↦ ?_⟩
  exact (pow_poMatrix_row_hasPosSuffix hb hm (by omega : 1 ≤ m) i).2.2 j (by omega)

/-- For `3 ≤ b`, `2 ≤ m`, `1 ≤ p`, and any `q : ℕ`, the matrix product
`(poMatrix b m) ^ p * (tdMatrix b m) ^ q` is entrywise nonnegative. -/
theorem pow_mul_pow_nonneg {b m p : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) (hp : 1 ≤ p) (q : ℕ)
    (i j : Fin m) :
    0 ≤ ((poMatrix b m) ^ p * (tdMatrix b m) ^ q) i j :=
  (pow_mul_pow_row_hasPosSuffix hb hm hp i).1 j

/-- For `3 ≤ b`, `2 ≤ m`, `1 ≤ p`, and any `q : ℕ`, the matrix product
`(poMatrix b m) ^ p * (tdMatrix b m) ^ q` is primitive. -/
theorem isPrimitive_pow_mul_pow {b m p : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) (hp : 1 ≤ p) (q : ℕ) :
    ((poMatrix b m) ^ p * (tdMatrix b m) ^ q).IsPrimitive := by
  let M : Matrix (Fin m) (Fin m) ℝ := (poMatrix b m) ^ p * (tdMatrix b m) ^ q
  refine ⟨pow_mul_pow_nonneg hb hm hp q, m, by omega, fun i j ↦ ?_⟩
  have hstep : ∀ (w : Fin m → ℝ) (k : ℕ), 1 ≤ k → HasPosSuffix (by omega : 1 ≤ m) w k →
      HasPosSuffix (by omega : 1 ≤ m) (w ᵥ* M) (k + (p + q)) := by
    intro w k hk hw
    change HasPosSuffix (by omega : 1 ≤ m) (w ᵥ* ((poMatrix b m) ^ p * (tdMatrix b m) ^ q)) _
    rw [← Matrix.vecMul_vecMul]
    have h1 := vecMul_pow_hasPosSuffix (by omega : 1 ≤ m)
      (fun u r hr hu ↦ hasPosSuffix_vecMul_poMatrix hb hm hr hu) hk hw p
    have h2 := vecMul_pow_hasPosSuffix (by omega : 1 ≤ m)
      (fun u r hr hu ↦ hasPosSuffix_vecMul_tdMatrix hb hm hr hu) (by omega : 1 ≤ k + p) h1 q
    simpa [add_assoc] using h2
  have hpow : ∀ n : ℕ, 1 ≤ n → HasPosSuffix (by omega : 1 ≤ m) ((M ^ n) i) (n * (p + q)) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
      · simpa using pow_mul_pow_row_hasPosSuffix hb hm hp i
      · rw [pow_succ, row_mul_eq_vecMul]
        simpa [Nat.succ_mul] using hstep ((M ^ n) i) (n * (p + q)) (by nlinarith) (ih hn_pos)
  exact (hpow m (by omega)).2.2 j
    (by
      have hle : m ≤ m * (p + q) := by nlinarith
      omega)

private lemma vecMul_block_pow_bounds {b m p : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    (n q : ℕ) {w : Fin m → ℝ} (hw : w ∈ lowerRatioCone b m) :
    w ᵥ* ((poMatrix b m) ^ (n * p) * (tdMatrix b m) ^ (n * q)) ∈ lowerRatioCone b m ∧
      (1 / 6 : ℝ) * ((poRoot b m) ^ (n * p) * (tdRoot b m) ^ (n * q)) * (∑ i : Fin m, w i) ≤
        ∑ i : Fin m, (w ᵥ* ((poMatrix b m) ^ (n * p) * (tdMatrix b m) ^ (n * q))) i ∧
      ∑ i : Fin m, (w ᵥ* ((poMatrix b m) ^ (n * p) * (tdMatrix b m) ^ (n * q))) i ≤
        6 * ((poRoot b m) ^ (n * p) * (tdRoot b m) ^ (n * q)) * (∑ i : Fin m, w i) := by
  let A := poMatrix b m; let B := tdMatrix b m
  let l₀ := poRoot b m; let r₀ := tdRoot b m
  have hr_nn : 0 ≤ r₀ ^ (n * q) := pow_nonneg (tdRoot_pos hb hm).le _
  rw [← Matrix.vecMul_vecMul]
  have hA_low : w ᵥ* A ^ (n * p) ∈ lowerRatioCone b m := by
    have hind : ∀ t : ℕ, w ᵥ* A ^ t ∈ lowerRatioCone b m := fun t ↦ by
      induction t with
      | zero => simpa using hw
      | succ t ih =>
        rw [pow_succ, ← Matrix.vecMul_vecMul]
        exact vecMul_poMatrix_mem_lowerRatioCone hb hm ih
    exact hind (n * p)
  have hB_low : (w ᵥ* A ^ (n * p)) ᵥ* B ^ (n * q) ∈ lowerRatioCone b m := by
    have hind : ∀ t : ℕ, (w ᵥ* A ^ (n * p)) ᵥ* B ^ t ∈ lowerRatioCone b m := fun t ↦ by
      induction t with
      | zero => simpa using hA_low
      | succ t ih =>
        rw [pow_succ, ← Matrix.vecMul_vecMul]
        exact vecMul_tdMatrix_mem_lowerRatioCone hb hm ih
    exact hind (n * q)
  have hA_bnd := sum_vecMul_poMatrix_pow_bounds hb hm (fun i ↦ (hw.1 i).le) (n * p)
  have hB_bnd := sum_vecMul_tdMatrix_pow_bounds hb hm hA_low (n * q)
  refine ⟨hB_low, ?_, ?_⟩
  · calc (1 / 6 : ℝ) * (l₀ ^ (n * p) * r₀ ^ (n * q)) * (∑ i : Fin m, w i)
        = (1 / 4 : ℝ) * ((2 / 3 : ℝ) * (∑ i : Fin m, w i) * l₀ ^ (n * p)) * r₀ ^ (n * q) := by
            ring
      _ ≤ (1 / 4 : ℝ) * (∑ i : Fin m, (w ᵥ* A ^ (n * p)) i) * r₀ ^ (n * q) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hA_bnd.1 (by norm_num)) hr_nn
      _ ≤ ∑ i : Fin m, ((w ᵥ* A ^ (n * p)) ᵥ* B ^ (n * q)) i := hB_bnd.1
  · calc ∑ i : Fin m, ((w ᵥ* A ^ (n * p)) ᵥ* B ^ (n * q)) i
        ≤ 4 * (∑ i : Fin m, (w ᵥ* A ^ (n * p)) i) * r₀ ^ (n * q) := hB_bnd.2
      _ ≤ 4 * ((3 / 2 : ℝ) * (∑ i : Fin m, w i) * l₀ ^ (n * p)) * r₀ ^ (n * q) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hA_bnd.2 (by norm_num)) hr_nn
      _ = 6 * (l₀ ^ (n * p) * r₀ ^ (n * q)) * (∑ i : Fin m, w i) := by ring

private lemma perronRoot_pow_mul_pow_bounds {b m p n : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    (hp : 1 ≤ p) (hn : 1 ≤ n) (q : ℕ) :
    (1 / 6 : ℝ) * ((poRoot b m) ^ (n * p) * (tdRoot b m) ^ (n * q)) ≤
        Matrix.perronRoot ((poMatrix b m) ^ (n * p) * (tdMatrix b m) ^ (n * q)) ∧
      Matrix.perronRoot ((poMatrix b m) ^ (n * p) * (tdMatrix b m) ^ (n * q)) ≤
        6 * ((poRoot b m) ^ (n * p) * (tdRoot b m) ^ (n * q)) := by
  let A := poMatrix b m; let B := tdMatrix b m
  let l₀ := poRoot b m; let r₀ := tdRoot b m
  let M : Matrix (Fin m) (Fin m) ℝ := A ^ (n * p) * B ^ (n * q)
  have hlpos : 0 < l₀ := poRoot_pos hb hm
  have hrpos : 0 < r₀ := tdRoot_pos hb hm
  let v₀ : Fin m → ℝ :=
    fun i ↦ ((b : ℝ) - 1) ^ (i : ℕ) / ∑ j : Fin m, ((b : ℝ) - 1) ^ (j : ℕ)
  have hv₀_mem : v₀ ∈ simplexCone b m := pow_sub_one_mem_simplexCone hb (by omega : 1 ≤ m)
  have hv₀_sum : ∑ i : Fin m, v₀ i = 1 := hv₀_mem.2.1
  have hv₀_low : v₀ ∈ lowerRatioCone b m :=
    simplexCone_subset_lowerRatioCone (by omega) (by omega) hv₀_mem
  have hM_irr : M.IsIrreducible :=
    (isPrimitive_pow_mul_pow hb hm (by nlinarith) (n * q)).isIrreducible
  have hne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨r, hr_pos, u, hu_pos, hMu⟩ := hM_irr.exists_mulVec_eq_smul
  rw [Matrix.perronRoot_eq_of_isIrreducible_mulVec hM_irr hr_pos.le hu_pos hMu]
  let umin : ℝ := Finset.univ.inf' Finset.univ_nonempty u
  let umax : ℝ := Finset.univ.sup' Finset.univ_nonempty u
  have humin_pos : 0 < umin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hu_pos i
  have humax_pos : 0 < umax := by
    obtain ⟨i₀⟩ := hne
    exact lt_of_lt_of_le (hu_pos i₀) (Finset.le_sup' u (Finset.mem_univ i₀))
  have hv₀_u_pos : 0 < v₀ ⬝ᵥ u :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hv₀_low.1 i) (hu_pos i)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let base : ℝ := l₀ ^ (n * p) * r₀ ^ (n * q)
  have hbase_pos : 0 < base := by positivity
  have hpow_sum : ∀ k : ℕ, v₀ ᵥ* M ^ k ∈ lowerRatioCone b m ∧
      (1 / 6 : ℝ) ^ k * base ^ k ≤ ∑ i : Fin m, (v₀ ᵥ* M ^ k) i ∧
      ∑ i : Fin m, (v₀ ᵥ* M ^ k) i ≤ 6 ^ k * base ^ k := by
    intro k; induction k with
    | zero => simp [hv₀_low, hv₀_sum]
    | succ k ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      have hblk := vecMul_block_pow_bounds hb hm (p := p) n q ih.1
      refine ⟨hblk.1, ?_, ?_⟩
      · calc (1 / 6 : ℝ) ^ (k + 1) * base ^ (k + 1)
            = (1 / 6 : ℝ) * base * ((1 / 6 : ℝ) ^ k * base ^ k) := by
              rw [pow_succ', pow_succ']; ring
          _ ≤ (1 / 6 : ℝ) * base * ∑ i : Fin m, (v₀ ᵥ* M ^ k) i :=
              mul_le_mul_of_nonneg_left ih.2.1 (by positivity)
          _ ≤ ∑ i : Fin m, ((v₀ ᵥ* M ^ k) ᵥ* M) i := hblk.2.1
      · calc ∑ i : Fin m, ((v₀ ᵥ* M ^ k) ᵥ* M) i
            ≤ 6 * base * ∑ i : Fin m, (v₀ ᵥ* M ^ k) i := hblk.2.2
          _ ≤ 6 * base * (6 ^ k * base ^ k) := mul_le_mul_of_nonneg_left ih.2.2 (by positivity)
          _ = 6 ^ (k + 1) * base ^ (k + 1) := by rw [pow_succ', pow_succ']; ring
  have hdot : ∀ K : ℕ, (v₀ ᵥ* M ^ K) ⬝ᵥ u = r ^ K * (v₀ ⬝ᵥ u) := fun K ↦ by
    rw [← Matrix.dotProduct_mulVec, Matrix.pow_mulVec_eq_pow_smul hMu K,
      dotProduct_smul, smul_eq_mul]
  constructor
  · by_contra hlt; push Not at hlt
    have htend : Tendsto (fun k : ℕ ↦ (r / ((1 / 6 : ℝ) * base)) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one (by positivity)).mpr hlt)
    obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds (div_pos humin_pos hv₀_u_pos))).exists
    have hdot_le : umin * (∑ i : Fin m, (v₀ ᵥ* M ^ K) i) ≤ r ^ K * (v₀ ⬝ᵥ u) := by
      rw [Finset.mul_sum, ← hdot K]
      exact Finset.sum_le_sum fun i _ ↦ by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left
          (Finset.inf'_le u (Finset.mem_univ i)) ((hpow_sum K).1.1 i).le
    have hpow_le : umin * ((1 / 6 : ℝ) * base) ^ K ≤ r ^ K * (v₀ ⬝ᵥ u) := by
      rw [mul_pow]; exact (mul_le_mul_of_nonneg_left (hpow_sum K).2.1 humin_pos.le).trans hdot_le
    have hdiv_le : umin / (v₀ ⬝ᵥ u) ≤ (r / ((1 / 6 : ℝ) * base)) ^ K := by
      rw [div_pow, div_le_div_iff₀ hv₀_u_pos (pow_pos (by positivity) K)]; linarith
    linarith
  · by_contra hlt; push Not at hlt
    have htend : Tendsto (fun k : ℕ ↦ ((6 * base) / r) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hr_pos).mpr hlt)
    obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds (div_pos hv₀_u_pos humax_pos))).exists
    have hdot_le : r ^ K * (v₀ ⬝ᵥ u) ≤ umax * (∑ i : Fin m, (v₀ ᵥ* M ^ K) i) := by
      rw [← hdot K, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by
        rw [mul_comm umax]; exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' u (Finset.mem_univ i)) ((hpow_sum K).1.1 i).le
    have hpow_le : r ^ K * (v₀ ⬝ᵥ u) ≤ umax * (6 * base) ^ K := by
      rw [mul_pow]; exact hdot_le.trans (mul_le_mul_of_nonneg_left (hpow_sum K).2.2 humax_pos.le)
    have hdiv_le : (v₀ ⬝ᵥ u) / umax ≤ ((6 * base) / r) ^ K := by
      rw [div_pow, div_le_div_iff₀ humax_pos (pow_pos hr_pos K)]; linarith
    linarith

/-- Block spectral limit: for `3 ≤ b`, `2 ≤ m`, `1 ≤ p`, and any `q : ℕ`, as `n → ∞`,
`Real.log (Matrix.perronRoot ((poMatrix b m) ^ (n * p) * (tdMatrix b m) ^ (n * q))) / (n * (p + q))`
converges to `(p * Real.log (poRoot b m) + q * Real.log (tdRoot b m)) / (p + q)`. -/
theorem tendsto_log_perronRoot_pow_mul_pow {b m p : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    (hp : 1 ≤ p) (q : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        Real.log (Matrix.perronRoot ((poMatrix b m) ^ (n * p) * (tdMatrix b m) ^ (n * q))) /
          ((n : ℝ) * ((p : ℝ) + q)))
      atTop
      (𝓝 (((p : ℝ) * Real.log (poRoot b m) + (q : ℝ) * Real.log (tdRoot b m)) /
        ((p : ℝ) + q))) := by
  let A := poMatrix b m; let B := tdMatrix b m
  let l₀ := poRoot b m; let r₀ := tdRoot b m
  have hlpos : 0 < l₀ := poRoot_pos hb hm
  have hrpos : 0 < r₀ := tdRoot_pos hb hm
  have hpq_pos : (0 : ℝ) < (p : ℝ) + q := by positivity
  have hlog_dist : ∀ n : ℕ, 1 ≤ n →
      |Real.log (Matrix.perronRoot (A ^ (n * p) * B ^ (n * q))) / ((n : ℝ) * ((p : ℝ) + q)) -
        ((p : ℝ) * Real.log l₀ + (q : ℝ) * Real.log r₀) / ((p : ℝ) + q)| ≤
        Real.log 6 / ((n : ℝ) * ((p : ℝ) + q)) := by
    intro n hn
    have hnb := perronRoot_pow_mul_pow_bounds hb hm hp hn q
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hbase_pos : 0 < l₀ ^ (n * p) * r₀ ^ (n * q) := by positivity
    have hρ_pos : 0 < Matrix.perronRoot (A ^ (n * p) * B ^ (n * q)) :=
      lt_of_lt_of_le (by positivity) hnb.1
    have hlog_lo := Real.log_le_log (by positivity) hnb.1
    have hlog_hi := Real.log_le_log hρ_pos hnb.2
    have hlog_prod : Real.log (l₀ ^ (n * p) * r₀ ^ (n * q)) =
        (n : ℝ) * ((p : ℝ) * Real.log l₀ + (q : ℝ) * Real.log r₀) := by
      rw [Real.log_mul (pow_ne_zero _ hlpos.ne') (pow_ne_zero _ hrpos.ne'),
        Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_mul]
      ring
    rw [Real.log_mul (by norm_num) hbase_pos.ne', one_div, Real.log_inv, hlog_prod] at hlog_lo
    rw [Real.log_mul (by norm_num) hbase_pos.ne', hlog_prod] at hlog_hi
    have hden_pos : (0 : ℝ) < (n : ℝ) * ((p : ℝ) + q) := mul_pos hn_pos hpq_pos
    rw [show ((p : ℝ) * Real.log l₀ + (q : ℝ) * Real.log r₀) / ((p : ℝ) + q) =
        ((n : ℝ) * ((p : ℝ) * Real.log l₀ + (q : ℝ) * Real.log r₀)) /
          ((n : ℝ) * ((p : ℝ) + q)) by field_simp, abs_le]
    exact ⟨by rw [← neg_div, ← sub_div, div_le_div_iff_of_pos_right hden_pos]; linarith,
      by rw [← sub_div, div_le_div_iff_of_pos_right hden_pos]; linarith⟩
  have htend_bound : Tendsto (fun n : ℕ ↦ Real.log 6 / ((n : ℝ) * ((p : ℝ) + q))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop
      (Tendsto.atTop_mul_const hpq_pos tendsto_natCast_atTop_atTop)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_bound ε hε
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have h1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hdist : |Real.log 6 / ((n : ℝ) * ((p : ℝ) + q)) - 0| < ε :=
    hN n (le_trans (le_max_left N 1) hn)
  rw [sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (by positivity))] at hdist
  exact (hlog_dist n h1).trans_lt hdist

end PrimitivityAndBlockLimit

end MovingHole
