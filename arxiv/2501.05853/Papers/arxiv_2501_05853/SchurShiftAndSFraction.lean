module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kovalyov, "Multidimensional moment
   problem and diagonal Schur algorithm", arXiv:2501.05853, https://arxiv.org/abs/2501.05853.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2501_05853.OneDimSchurStep

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Schur Determinant Shifts, Toeplitz Identities, and Normal-Index Transitions

This module lifts the one-step Schur reductions of `OneDimSchurStep` to lower-triangular Toeplitz
matrix inverses (`lines 282-290` of `arXiv:2501.05853v1`), Hankel and shifted-Hankel determinant
shift identities under J-step (`schurStepSeq`) and S-step (`sFracNextSeq`), explicit formulas for
`sFracAtomL s ν 0` matching the top branch of `\eqref{eq:l_j0xxx1}`, and exact transitions for
normal indices, `\nu`-indices, `\mu`-indices, regularity, and positive-definite Stieltjes
sequences.

## Source correspondence

* `\eqref{eq:l_j0xxx1}` (top branch `\nu_j = \mu_j`) — `sFracRemainderG_zero_eq`,
  `sFracAtomL_zero_eq`.
* `lines 282-290` Toeplitz equations — `lowerTriToeplitz_cauchyInv_mul`,
  `lowerTriToeplitz_mul_cauchyInv`, `lowerTriToeplitz_sFracAtomM_mul_eq_one`,
  `lowerTriToeplitz_sFracAtomL_mul_eq_one`.
* Normal-index and Stieltjes transitions — `hankelDet_add_of_firstNormal`,
  `shiftedHankelDet_pred_add_of_firstNormal`, `hankelDet_add_of_sStep`,
  `shiftedHankelDet_add_of_sStep`, `isNormalIndex_add_iff_sFracNextSeq`,
  `isNuIndex_add_iff_sFracNextSeq`, `isMuIndex_add_iff_sFracNextSeq`,
  `isPosDefStieltjesSeq_sFracNextSeq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_05853

open Matrix Polynomial

/-! ### 1. Lower-Triangular Toeplitz Inverses and Atom Toeplitz Equations -/

section ToeplitzInverses

variable {K : Type*} [Field K]

/-- Left-inverse Toeplitz identity (`lines 282-290` of `arXiv:2501.05853v1`):
`lowerTriToeplitz (cauchyInv t) n * lowerTriToeplitz t n = 1` whenever `t 0 ≠ 0`. -/
theorem lowerTriToeplitz_cauchyInv_mul {t : ℕ → K} (ht : t 0 ≠ 0) (n : ℕ) :
    lowerTriToeplitz (cauchyInv t) n * lowerTriToeplitz t n = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin n,
      lowerTriToeplitz (cauchyInv t) n r k * lowerTriToeplitz t n k c =
        if c.1 ≤ k.1 ∧ k.1 ≤ r.1 then cauchyInv t (r.1 - k.1) * t (k.1 - c.1) else 0 := by
    intro k
    simp only [lowerTriToeplitz_apply]
    split_ifs with h1 h2 <;> simp_all [and_comm]
  simp_rw [hterm]
  by_cases hcr : c.1 ≤ r.1
  · have hbij :
        (∑ k : Fin n,
            if c.1 ≤ k.1 ∧ k.1 ≤ r.1 then cauchyInv t (r.1 - k.1) * t (k.1 - c.1) else 0) =
          ∑ u ∈ Finset.range (r.1 - c.1 + 1), cauchyInv t u * t (r.1 - c.1 - u) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun k _ ↦ r.1 - k.1) ?_ ?_ ?_ ?_
      · intro k hk
        have hck := (Finset.mem_filter.mp hk).2
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        ext; omega
      · intro u hu
        have hu_lt := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        have hru : r.1 - u < n := by have := r.isLt; omega
        refine ⟨⟨r.1 - u, hru⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
        dsimp; omega
      · intro k hk
        have hck := (Finset.mem_filter.mp hk).2
        congr 2; omega
    rw [hbij, cauchyInv_conv ht (r.1 - c.1)]
    by_cases heq : r = c
    · subst heq; simp
    · have hne : r.1 - c.1 ≠ 0 := by
        have hval : r.1 ≠ c.1 := fun h ↦ heq (Fin.ext h)
        omega
      simp [hne, heq]
  · have hne : r ≠ c := fun h ↦ hcr (by rw [h])
    rw [ite_eq_right hne]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ite_eq_right (by omega)]

/-- Right-inverse Toeplitz identity:
`lowerTriToeplitz t n * lowerTriToeplitz (cauchyInv t) n = 1` whenever `t 0 ≠ 0`. -/
theorem lowerTriToeplitz_mul_cauchyInv {t : ℕ → K} (ht : t 0 ≠ 0) (n : ℕ) :
    lowerTriToeplitz t n * lowerTriToeplitz (cauchyInv t) n = 1 :=
  mul_eq_one_comm.mp (lowerTriToeplitz_cauchyInv_mul ht n)

private lemma sFracAtomM_coeff_eq {s : ℕ → K} {ν : ℕ} (hν : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0) {r : ℕ} (hr : r < ν) :
    (sFracAtomM s ν).coeff (ν - 1 - r) = cauchyInv (fun u ↦ s (ν - 1 + u)) r := by
  rw [sFracAtomM_eq_sum_cauchyInv hν hzero hne, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single r]
  · simp
  · intro k hk hkne
    have hkl : k < ν := Finset.mem_range.mp hk
    rw [ite_eq_right (by omega)]
  · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hr))

private lemma sFracAtomL_coeff_eq {s : ℕ → K} {ν μGap : ℕ}
    (hg0 : ∀ r < μGap, sFracRemainderG s ν r = 0) (hgne : sFracRemainderG s ν μGap ≠ 0)
    {r : ℕ} (hr : r ≤ μGap) :
    (sFracAtomL s ν μGap).coeff (μGap - r) =
      cauchyInv (fun u ↦ sFracRemainderG s ν (μGap + u)) r := by
  rw [sFracAtomL_eq_sum_cauchyInv hg0 hgne, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single r]
  · simp
  · intro k hk hkne
    have hkl : k ≤ μGap := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [ite_eq_right (by omega)]
  · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

/-- Toeplitz matrix equation for `m₁` and `s^{(2)}` (`line 283` of `arXiv:2501.05853v1`):
`T(m_{ν-1}, ..., m_0, -s^{(2)}_{-1}, -s^{(2)}_0, ...) * T(s_{ν-1}, s_ν, ...) = 1`. -/
theorem lowerTriToeplitz_sFracAtomM_mul_eq_one {s : ℕ → K} {ν : ℕ} (hν : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0) (M : ℕ) :
    lowerTriToeplitz (fun r ↦
        if r < ν then (sFracAtomM s ν).coeff (ν - 1 - r) else -sFracRemainderG s ν (r - ν)) M *
      lowerTriToeplitz (fun u ↦ s (ν - 1 + u)) M = 1 := by
  have heq : (fun r ↦ if r < ν then (sFracAtomM s ν).coeff (ν - 1 - r)
      else -sFracRemainderG s ν (r - ν)) = cauchyInv (fun u ↦ s (ν - 1 + u)) := by
    ext r
    by_cases hr : r < ν
    · rw [ite_eq_left hr, sFracAtomM_coeff_eq hν hzero hne hr]
    · rw [ite_eq_right hr, sFracRemainderG_def, neg_neg, show ν + (r - ν) = r by omega]
  rw [heq]
  exact lowerTriToeplitz_cauchyInv_mul (by simpa using hne) M

/-- Toeplitz matrix equation for `l₁` and `s^{(3)}` (`line 288` of `arXiv:2501.05853v1`):
`T(l_{μGap}, ..., l_0, -s^{(3)}_0, -s^{(3)}_1, ...) * T(s^{(2)}_{μGap-1}, ...) = 1`. -/
theorem lowerTriToeplitz_sFracAtomL_mul_eq_one {s : ℕ → K} {ν μGap : ℕ}
    (hg0 : ∀ r < μGap, sFracRemainderG s ν r = 0) (hgne : sFracRemainderG s ν μGap ≠ 0)
    (M : ℕ) :
    lowerTriToeplitz (fun r ↦
        if r ≤ μGap then (sFracAtomL s ν μGap).coeff (μGap - r)
        else -sFracNextSeq s ν μGap (r - (μGap + 1))) M *
      lowerTriToeplitz (fun u ↦ sFracRemainderG s ν (μGap + u)) M = 1 := by
  have heq : (fun r ↦ if r ≤ μGap then (sFracAtomL s ν μGap).coeff (μGap - r)
      else -sFracNextSeq s ν μGap (r - (μGap + 1))) =
      cauchyInv (fun u ↦ sFracRemainderG s ν (μGap + u)) := by
    ext r
    by_cases hr : r ≤ μGap
    · rw [ite_eq_left hr, sFracAtomL_coeff_eq hg0 hgne hr]
    · rw [ite_eq_right hr, sFracNextSeq_def, neg_neg, show μGap + 1 + (r - (μGap + 1)) = r by omega]
  rw [heq]
  exact lowerTriToeplitz_cauchyInv_mul (by simpa using hgne) M

end ToeplitzInverses

/-! ### 2. Hankel and Shifted-Hankel Determinant Shift Identities -/

section DetShifts

variable {K : Type*} [Field K]

/-- Relation `g (j + 1) = (s (ν - 1))⁻¹ * schurStepSeq s ν j`. -/
theorem sFracRemainderG_succ_eq_inv_mul_schurStepSeq {s : ℕ → K} {ν : ℕ}
    (hs : s (ν - 1) ≠ 0) (j : ℕ) :
    sFracRemainderG s ν (j + 1) = (s (ν - 1))⁻¹ * schurStepSeq s ν j := by
  rw [sFracRemainderG_def, schurStepSeq_def, show ν + (j + 1) = ν + 1 + j by omega]
  field_simp [hs]

/-- Exact equality `sFracNextSeq s ν μGap = sFracRemainderG (sFracRemainderG s ν) (μGap + 1)`. -/
theorem sFracNextSeq_eq_sFracRemainderG (s : ℕ → K) (ν μGap r : ℕ) :
    sFracNextSeq s ν μGap r = sFracRemainderG (sFracRemainderG s ν) (μGap + 1) r := by
  simp only [sFracNextSeq_def, sFracRemainderG_def, Nat.add_sub_cancel]

private lemma sum_cauchyInv_double_cancel {t q : ℕ → K}
    (hconv : ∀ m, ∑ k ∈ Finset.range (m + 1), q k * t (m - k) = if m = 0 then 1 else 0)
    (a off : ℕ) :
    ∑ r ∈ Finset.range (a + 1),
        q (a - r) * (-∑ b ∈ Finset.range (r + 1), t b * q (off + r - b)) =
      -q (off + a) := by
  have hsum_neg :
      (∑ r ∈ Finset.range (a + 1),
          q (a - r) * (-∑ b ∈ Finset.range (r + 1), t b * q (off + r - b))) =
        - ∑ v ∈ Finset.range (a + 1), q (off + v) *
            ∑ b ∈ Finset.range (a - v + 1), q (a - v - b) * t b := by
    simp_rw [mul_neg, Finset.sum_neg_distrib]
    congr 1
    let F : ℕ × ℕ → K := fun p ↦ q (a - p.1) * t p.2 * q (off + (p.1 - p.2))
    let P := (Finset.range (a + 1) ×ˢ Finset.range (a + 1)).filter (fun p : ℕ × ℕ ↦ p.2 ≤ p.1)
    have hLHS : (∑ r ∈ Finset.range (a + 1), ∑ b ∈ Finset.range (r + 1),
          q (a - r) * (t b * q (off + r - b))) = ∑ p ∈ P, F p := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : r + 1 ≤ a + 1)]
      have h0 : (∑ b ∈ Finset.Ico (r + 1) (a + 1), if b ≤ r then F (r, b) else 0) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ ite_eq_right (by have := (Finset.mem_Ico.mp hb).1; omega)
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hble := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      rw [ite_eq_left hble]
      dsimp [F]; rw [mul_assoc (q (a - r)), show off + (r - b) = off + r - b by omega]
    have hRHS : (∑ v ∈ Finset.range (a + 1), q (off + v) *
          ∑ b ∈ Finset.range (a - v + 1), q (a - v - b) * t b) = ∑ p ∈ P, F p := by
      rw [Finset.sum_filter, Finset.sum_product_right]
      simp_rw [Finset.mul_sum]
      have hswap : (∑ v ∈ Finset.range (a + 1), ∑ b ∈ Finset.range (a - v + 1),
            q (off + v) * (q (a - v - b) * t b)) =
          ∑ b ∈ Finset.range (a + 1), ∑ v ∈ Finset.range (a - b + 1),
            q (off + v) * (q (a - v - b) * t b) := by
        have hLHS_s : (∑ v ∈ Finset.range (a + 1), ∑ b ∈ Finset.range (a - v + 1),
              q (off + v) * (q (a - v - b) * t b)) =
            ∑ v ∈ Finset.range (a + 1), ∑ b ∈ Finset.range (a + 1),
              if v + b ≤ a then q (off + v) * (q (a - v - b) * t b) else 0 := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hvle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
          rw [← Finset.sum_range_add_sum_Ico _ (by omega : a - v + 1 ≤ a + 1)]
          have h0 : ∑ b ∈ Finset.Ico (a - v + 1) (a + 1),
              (if v + b ≤ a then q (off + v) * (q (a - v - b) * t b) else 0) = 0 :=
            Finset.sum_eq_zero fun b hb ↦
              ite_eq_right (by have := (Finset.mem_Ico.mp hb).1; omega)
          rw [h0, add_zero]
          refine Finset.sum_congr rfl fun b hb ↦
            (ite_eq_left (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb); omega)).symm
        have hRHS_s : (∑ b ∈ Finset.range (a + 1), ∑ v ∈ Finset.range (a - b + 1),
              q (off + v) * (q (a - v - b) * t b)) =
            ∑ b ∈ Finset.range (a + 1), ∑ v ∈ Finset.range (a + 1),
              if v + b ≤ a then q (off + v) * (q (a - v - b) * t b) else 0 := by
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          have hble := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          rw [← Finset.sum_range_add_sum_Ico _ (by omega : a - b + 1 ≤ a + 1)]
          have h0 : ∑ v ∈ Finset.Ico (a - b + 1) (a + 1),
              (if v + b ≤ a then q (off + v) * (q (a - v - b) * t b) else 0) = 0 :=
            Finset.sum_eq_zero fun v hv ↦
              ite_eq_right (by have := (Finset.mem_Ico.mp hv).1; omega)
          rw [h0, add_zero]
          refine Finset.sum_congr rfl fun v hv ↦
            (ite_eq_left (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv); omega)).symm
        rw [hLHS_s, hRHS_s, Finset.sum_comm]
      rw [hswap]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hble := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : b ≤ a + 1)]
      have h0 : (∑ r ∈ Finset.range b, if b ≤ r then F (r, b) else 0) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ ite_eq_right (by have := Finset.mem_range.mp hr; omega)
      rw [h0, zero_add, Finset.sum_Ico_eq_sum_range, show a + 1 - b = a - b + 1 by omega]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
      rw [ite_eq_left (by omega : b ≤ b + v)]
      dsimp [F]
      rw [show b + v - b = v by omega, show a - v - b = a - (b + v) by omega]
      ring
    simp_rw [Finset.mul_sum] at hRHS ⊢
    exact hLHS.trans hRHS.symm
  rw [hsum_neg]
  have hdiag : ∀ v ∈ Finset.range (a + 1),
      q (off + v) * ∑ b ∈ Finset.range (a - v + 1), q (a - v - b) * t b =
        if v = a then q (off + a) else 0 := by
    intro v hv
    have hv_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    have hconv' : ∑ b ∈ Finset.range (a - v + 1), q (a - v - b) * t b =
        ∑ k ∈ Finset.range (a - v + 1), q k * t (a - v - k) := by
      refine Finset.sum_bij (fun b _ ↦ a - v - b)
        (fun b hb ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hb; omega))
        (fun b₁ hb₁ b₂ hb₂ heq ↦ by
          have := Finset.mem_range.mp hb₁; have := Finset.mem_range.mp hb₂; omega)
        (fun k hk ↦ ⟨a - v - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
          by have := Finset.mem_range.mp hk; omega⟩)
        (fun b hb ↦ by
          have hble := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          rw [show a - v - (a - v - b) = b by omega])
    rw [hconv', hconv (a - v)]
    by_cases hva : v = a
    · subst hva; simp
    · have hne' : a - v ≠ 0 := by omega
      simp [hva, hne']
  rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))]

private lemma hankelMatrix_cauchy_mul_block {s : ℕ → K} {ν m : ℕ} (hν : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0) :
    let t : ℕ → K := fun r ↦ s (ν - 1 + r)
    let q := cauchyInv t
    let U : Matrix (Fin (ν + m)) (Fin (ν + m)) K := (lowerTriToeplitz q (ν + m))ᵀ
    let H := hankelMatrix s (ν + m)
    (Uᵀ * H * U).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        ((lowerTriToeplitz q ν) * Matrix.of (fun i c : Fin ν ↦
          if i.1 + c.1 = ν - 1 then (1 : K) else 0))
        0
        ((Uᵀ * H * U).submatrix (Fin.natAdd ν) (Fin.castAdd m))
        (hankelMatrix (fun j ↦ sFracRemainderG s ν (j + 1)) m) := by
  intro t q U H
  have ht : t 0 ≠ 0 := by simpa [t] using hne
  have hHU_top : ∀ (i : Fin (ν + m)) (c : Fin (ν + m)), i.1 < ν →
      (H * U) i c = if i.1 + c.1 = ν - 1 then (1 : K) else 0 := by
    intro i c hi
    rw [Matrix.mul_apply]
    have hterm : ∀ j : Fin (ν + m), H i j * U j c =
        if j.1 ≤ c.1 then s (i.1 + j.1) * q (c.1 - j.1) else 0 := fun j ↦ by
      simp only [H, U, hankelMatrix_apply, Matrix.transpose_apply, lowerTriToeplitz_apply]
      split_ifs <;> ring
    simp_rw [hterm]
    by_cases hlt : i.1 + c.1 < ν - 1
    · rw [ite_eq_right (by omega)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs
      · rw [hzero (i.1 + j.1) (by omega), zero_mul]
      · rfl
    · set d := i.1 + c.1 - (ν - 1)
      have hbij : (∑ j : Fin (ν + m), if j.1 ≤ c.1 then s (i.1 + j.1) * q (c.1 - j.1) else 0) =
          ∑ k ∈ Finset.range (d + 1), q k * t (d - k) := by
        rw [← Finset.sum_filter]
        let S₀ := Finset.univ.filter (fun j : Fin (ν + m) ↦ j.1 ≤ c.1 ∧ ν - 1 ≤ i.1 + j.1)
        have hzero_low : ∀ j ∈ Finset.univ.filter (fun j : Fin (ν + m) ↦ j.1 ≤ c.1),
            j ∉ S₀ → s (i.1 + j.1) * q (c.1 - j.1) = 0 := fun j hj hjS ↦ by
          have hj1 := (Finset.mem_filter.mp hj).2
          have hnot : ¬ (ν - 1 ≤ i.1 + j.1) := fun h ↦
            hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, h⟩)
          rw [hzero (i.1 + j.1) (by omega), zero_mul]
        rw [← Finset.sum_subset (fun j hj ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩) hzero_low]
        refine Finset.sum_bij (fun j _ ↦ c.1 - j.1) ?_ ?_ ?_ ?_
        · intro j hj; have := (Finset.mem_filter.mp hj).2; exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ heq
          have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
          ext; omega
        · intro k hk
          have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hck : c.1 - k < ν + m := by have := c.isLt; omega
          refine ⟨⟨c.1 - k, hck⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
          dsimp; omega
        · intro j hj
          have := (Finset.mem_filter.mp hj).2
          rw [mul_comm]; congr 1; simp only [t]; congr 1; omega
      rw [hbij, cauchyInv_conv ht d]
      by_cases heq : i.1 + c.1 = ν - 1
      · have hd0 : d = 0 := by omega
        simp [heq, hd0]
      · have hd0 : d ≠ 0 := by omega
        simp [heq, hd0]
  have hHU_bot : ∀ (a : Fin m) (c : Fin m),
      (H * U) (Fin.natAdd ν a) (Fin.natAdd ν c) =
        -∑ b ∈ Finset.range (a.1 + 1), t b * q (ν + a.1 + c.1 + 1 - b) := by
    intro a c
    rw [Matrix.mul_apply]
    let M := ν + a.1 + c.1 + 1
    have hM_pos : M ≠ 0 := by omega
    have hterm : ∀ j : Fin (ν + m), H (Fin.natAdd ν a) j * U j (Fin.natAdd ν c) =
        if j.1 ≤ ν + c.1 then t (a.1 + 1 + j.1) * q (ν + c.1 - j.1) else 0 := fun j ↦ by
      simp only [H, U, hankelMatrix_apply, Matrix.transpose_apply, lowerTriToeplitz_apply,
        Fin.val_natAdd]
      split_ifs
      · simp only [t]; congr 2; omega
      · rw [mul_zero]
    simp_rw [hterm]
    have hsum_top :
        (∑ j : Fin (ν + m),
            if j.1 ≤ ν + c.1 then t (a.1 + 1 + j.1) * q (ν + c.1 - j.1) else 0) =
          ∑ b ∈ Finset.Ico (a.1 + 1) (M + 1), t b * q (M - b) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ ↦ a.1 + 1 + j.1) ?_ ?_ ?_ ?_
      · intro j hj; have := (Finset.mem_filter.mp hj).2
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ heq; ext; omega
      · intro b hb
        have hb1 := (Finset.mem_Ico.mp hb).1
        have hb2 := (Finset.mem_Ico.mp hb).2
        have hlt_nm : b - (a.1 + 1) < ν + m := by have := c.isLt; omega
        refine ⟨⟨b - (a.1 + 1), hlt_nm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
      · intro j _; congr 2; omega
    have hconv : (∑ b ∈ Finset.range (M + 1), t b * q (M - b)) = 0 := by
      have hrew : (∑ b ∈ Finset.range (M + 1), t b * q (M - b)) =
          ∑ k ∈ Finset.range (M + 1), q k * t (M - k) := by
        refine Finset.sum_bij (fun b _ ↦ M - b)
          (fun b hb ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hb; omega))
          (fun b₁ hb₁ b₂ hb₂ heq ↦ by
            have := Finset.mem_range.mp hb₁; have := Finset.mem_range.mp hb₂; omega)
          (fun k hk ↦ ⟨M - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
            by have := Finset.mem_range.mp hk; omega⟩)
          (fun b hb ↦ by
            have hble := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
            rw [mul_comm, show M - (M - b) = b by omega])
      rw [hrew, cauchyInv_conv ht M, ite_eq_right hM_pos]
    rw [hsum_top]
    have hsplit : (∑ b ∈ Finset.range (a.1 + 1), t b * q (M - b)) +
        (∑ b ∈ Finset.Ico (a.1 + 1) (M + 1), t b * q (M - b)) = 0 := by
      rw [Finset.sum_range_add_sum_Ico _ (by omega : a.1 + 1 ≤ M + 1), hconv]
    exact eq_neg_of_add_eq_zero_right hsplit
  have hU_mul : ∀ (i c : Fin (ν + m)),
      (Uᵀ * H * U) i c = ∑ r : Fin (ν + m), if r.1 ≤ i.1 then q (i.1 - r.1) * (H * U) r c else 0 :=
    fun i c ↦ by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [U, Matrix.transpose_transpose, lowerTriToeplitz_apply]
      split_ifs <;> ring
  ext x y
  rcases x with i | a <;> rcases y with j | c
  · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, Matrix.fromBlocks_apply₁₁]
    rw [hU_mul (Fin.castAdd m i) (Fin.castAdd m j), Fin.sum_univ_add]
    have hbot0 : (∑ k : Fin m, if (Fin.natAdd ν k).1 ≤ (Fin.castAdd m i).1 then
        q ((Fin.castAdd m i).1 - (Fin.natAdd ν k).1) *
          (H * U) (Fin.natAdd ν k) (Fin.castAdd m j) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hi := i.isLt
        rw [Fin.val_castAdd, Fin.val_natAdd, ite_eq_right (by omega)]
    rw [hbot0, add_zero]
    conv_rhs => rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fin.val_castAdd, Fin.val_castAdd, hHU_top (Fin.castAdd m r) (Fin.castAdd m j) r.isLt]
    simp only [Fin.val_castAdd, lowerTriToeplitz_apply, Matrix.of_apply]
    split_ifs <;> simp
  · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    rw [hU_mul (Fin.castAdd m i) (Fin.natAdd ν c)]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    split_ifs with hri
    · have hi := i.isLt
      rw [Fin.val_castAdd] at hri
      have h0 : (H * U) r (Fin.natAdd ν c) = 0 := by
        rw [hHU_top r (Fin.natAdd ν c) (by omega), Fin.val_natAdd, ite_eq_right (by omega)]
      rw [h0, mul_zero]
    · rfl
  · rfl
  · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₂,
      hankelMatrix_apply]
    rw [hU_mul (Fin.natAdd ν a) (Fin.natAdd ν c), Fin.sum_univ_add]
    have htop0 : (∑ r : Fin ν, if (Fin.castAdd m r).1 ≤ (Fin.natAdd ν a).1 then
        q ((Fin.natAdd ν a).1 - (Fin.castAdd m r).1) *
          (H * U) (Fin.castAdd m r) (Fin.natAdd ν c) else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        have hr := r.isLt
        have h0 : (H * U) (Fin.castAdd m r) (Fin.natAdd ν c) = 0 := by
          rw [hHU_top (Fin.castAdd m r) (Fin.natAdd ν c) hr, Fin.val_castAdd, Fin.val_natAdd,
            ite_eq_right (by omega)]
        rw [h0, mul_zero, ite_self]
    rw [htop0, zero_add]
    have hbot : (∑ r : Fin m, if (Fin.natAdd ν r).1 ≤ (Fin.natAdd ν a).1 then
          q ((Fin.natAdd ν a).1 - (Fin.natAdd ν r).1) *
            (H * U) (Fin.natAdd ν r) (Fin.natAdd ν c) else 0) =
        ∑ r ∈ Finset.range (a.1 + 1), q (a.1 - r) *
          (-∑ b ∈ Finset.range (r + 1), t b * q ((ν + c.1 + 1) + r - b)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun r _ ↦ r.1) ?_ ?_ ?_ ?_
      · intro r hr
        have hle := (Finset.mem_filter.mp hr).2
        simp only [Fin.val_natAdd] at hle
        exact Finset.mem_range.mpr (by omega)
      · intro r₁ _ r₂ _ heq; exact Fin.ext heq
      · intro r hr
        have hr_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        refine ⟨⟨r, hr_le.trans_lt a.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hr_le]⟩, rfl⟩
      · intro r _
        have hsub : (∑ b ∈ Finset.range (r.1 + 1), t b * q (ν + r.1 + c.1 + 1 - b)) =
            ∑ b ∈ Finset.range (r.1 + 1), t b * q ((ν + c.1 + 1) + r.1 - b) :=
          Finset.sum_congr rfl fun b _ ↦ by congr 2; omega
        rw [Fin.val_natAdd, Fin.val_natAdd, hHU_bot r c, hsub]
        congr 2; omega
    rw [hbot, sum_cauchyInv_double_cancel (cauchyInv_conv ht) a.1 (ν + c.1 + 1),
      sFracRemainderG_def]
    congr 2; omega

/-- **Schur Hankel determinant shift formula**: when `1 ≤ ν`, `∀ j < ν - 1, s j = 0`, and
`s (ν - 1) ≠ 0`, then for every `m : ℕ`,
`hankelDet s (ν + m) = hankelDet s ν * s (ν - 1) ^ (2 * m) * hankelDet (fun j ↦ g (j + 1)) m`. -/
theorem hankelDet_add_of_firstNormal {s : ℕ → K} {ν : ℕ} (hν : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0) (m : ℕ) :
    hankelDet s (ν + m) =
      hankelDet s ν * s (ν - 1) ^ (2 * m) *
        hankelDet (fun j ↦ sFracRemainderG s ν (j + 1)) m := by
  let t : ℕ → K := fun r ↦ s (ν - 1 + r)
  let q := cauchyInv t
  let U : Matrix (Fin (ν + m)) (Fin (ν + m)) K := (lowerTriToeplitz q (ν + m))ᵀ
  let H := hankelMatrix s (ν + m)
  have hdetU : U.det = (s (ν - 1))⁻¹ ^ (ν + m) := by
    rw [Matrix.det_transpose, det_lowerTriToeplitz]
    simp [q, t, cauchyInv_zero]
  have hblock := hankelMatrix_cauchy_mul_block hν hzero hne (m := m)
  have hdet_prod : (Uᵀ * H * U).det =
      ((lowerTriToeplitz q ν) * Matrix.of (fun i c : Fin ν ↦
        if i.1 + c.1 = ν - 1 then (1 : K) else 0)).det *
      hankelDet (fun j ↦ sFracRemainderG s ν (j + 1)) m := by
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv (Uᵀ * H * U), hblock,
      Matrix.det_fromBlocks_zero₁₂, hankelDet_def]
  have hdetJ : (Matrix.of (fun i c : Fin ν ↦ if i.1 + c.1 = ν - 1 then (1 : K) else 0)).det =
      (-1 : K) ^ (ν * (ν - 1) / 2) := by
    simpa using det_eq_of_lt_antidiag_zero
      (A := Matrix.of (fun i c : Fin ν ↦ if i.1 + c.1 = ν - 1 then (1 : K) else 0)) (c := (1 : K))
      (fun i j hij ↦ by simp [show i.1 + j.1 ≠ ν - 1 by omega])
      (fun i j hij ↦ by simp [hij])
  have hdet_top : ((lowerTriToeplitz q ν) * Matrix.of (fun i c : Fin ν ↦
      if i.1 + c.1 = ν - 1 then (1 : K) else 0)).det =
      (s (ν - 1))⁻¹ ^ ν * (-1 : K) ^ (ν * (ν - 1) / 2) := by
    rw [Matrix.det_mul, det_lowerTriToeplitz, hdetJ]
    simp [q, t, cauchyInv_zero]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetU, hdet_top, ← hankelDet_def]
    at hdet_prod
  have hDn : hankelDet s ν = (-1 : K) ^ (ν * (ν - 1) / 2) * s (ν - 1) ^ ν :=
    hankelDet_eq_of_forall_lt_eq_zero hzero
  calc
    hankelDet s (ν + m) =
        s (ν - 1) ^ (2 * (ν + m)) *
          ((s (ν - 1))⁻¹ ^ (ν + m) * hankelDet s (ν + m) * (s (ν - 1))⁻¹ ^ (ν + m)) := by
      rw [inv_pow, show 2 * (ν + m) = (ν + m) + (ν + m) by omega, pow_add]
      field_simp [pow_ne_zero (ν + m) hne]
    _ = s (ν - 1) ^ (2 * (ν + m)) *
          ((s (ν - 1))⁻¹ ^ ν * (-1 : K) ^ (ν * (ν - 1) / 2) *
            hankelDet (fun j ↦ sFracRemainderG s ν (j + 1)) m) := by rw [hdet_prod]
    _ = ((-1 : K) ^ (ν * (ν - 1) / 2) * s (ν - 1) ^ ν) * s (ν - 1) ^ (2 * m) *
          hankelDet (fun j ↦ sFracRemainderG s ν (j + 1)) m := by
      rw [inv_pow, show s (ν - 1) ^ (2 * (ν + m)) = s (ν - 1) ^ ν * s (ν - 1) ^ ν *
        s (ν - 1) ^ (2 * m) by rw [← pow_add, ← pow_add]; congr 1; omega]
      field_simp [pow_ne_zero ν hne]
    _ = hankelDet s ν * s (ν - 1) ^ (2 * m) *
          hankelDet (fun j ↦ sFracRemainderG s ν (j + 1)) m := by rw [hDn]

/-- **Schur shifted-Hankel determinant shift formula**: when `1 ≤ ν`, `∀ j < ν - 1, s j = 0`, and
`s (ν - 1) ≠ 0`, then for every `m : ℕ`,
`shiftedHankelDet s (ν - 1 + m) =`
`shiftedHankelDet s (ν - 1) * s (ν - 1) ^ (2 * m) * hankelDet g m`. -/
theorem shiftedHankelDet_pred_add_of_firstNormal {s : ℕ → K} {ν : ℕ} (hν : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0) (m : ℕ) :
    shiftedHankelDet s (ν - 1 + m) =
      shiftedHankelDet s (ν - 1) * s (ν - 1) ^ (2 * m) *
        hankelDet (sFracRemainderG s ν) m := by
  obtain hν1 | hν2 := eq_or_lt_of_le hν
  · subst hν1
    rw [Nat.sub_self, zero_add, shiftedHankelDet_zero, one_mul]
    let t : ℕ → K := fun r ↦ s (0 + r)
    let q := cauchyInv t
    let U : Matrix (Fin m) (Fin m) K := (lowerTriToeplitz q m)ᵀ
    let H := shiftedHankelMatrix s m
    have ht : t 0 ≠ 0 := by simpa [t] using hne
    have hdetU : U.det = (s 0)⁻¹ ^ m := by
      rw [Matrix.det_transpose, det_lowerTriToeplitz]; simp [q, t, cauchyInv_zero]
    have hHU : ∀ a c : Fin m,
        (H * U) a c = -∑ b ∈ Finset.range (a.1 + 1), t b * q (a.1 + c.1 + 1 - b) := by
      intro a c
      rw [Matrix.mul_apply]
      let M := a.1 + c.1 + 1
      have hM0 : M ≠ 0 := by omega
      have hterm : ∀ j : Fin m, H a j * U j c =
          if j.1 ≤ c.1 then t (a.1 + 1 + j.1) * q (c.1 - j.1) else 0 := fun j ↦ by
        simp only [H, U, shiftedHankelMatrix_apply, Matrix.transpose_apply, lowerTriToeplitz_apply]
        split_ifs
        · simp only [t, zero_add, show a.1 + j.1 + 1 = a.1 + 1 + j.1 by omega]
        · rw [mul_zero]
      simp_rw [hterm]
      have hsum_top : (∑ j : Fin m, if j.1 ≤ c.1 then t (a.1 + 1 + j.1) * q (c.1 - j.1) else 0) =
          ∑ b ∈ Finset.Ico (a.1 + 1) (M + 1), t b * q (M - b) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun j _ ↦ a.1 + 1 + j.1)
          (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by
            have := (Finset.mem_filter.mp hj).2; omega⟩)
          (fun j₁ _ j₂ _ heq ↦ by ext; omega)
          (fun b hb ↦ by
            have := (Finset.mem_Ico.mp hb).1; have := (Finset.mem_Ico.mp hb).2; have := c.isLt
            refine ⟨⟨b - (a.1 + 1), by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
          (fun j _ ↦ by congr 2; omega)
      have hconv : (∑ b ∈ Finset.range (M + 1), t b * q (M - b)) = 0 := by
        have hrew : (∑ b ∈ Finset.range (M + 1), t b * q (M - b)) =
            ∑ k ∈ Finset.range (M + 1), q k * t (M - k) := by
          refine Finset.sum_bij (fun b _ ↦ M - b)
            (fun b hb ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hb; omega))
            (fun b₁ hb₁ b₂ hb₂ heq ↦ by
              have := Finset.mem_range.mp hb₁; have := Finset.mem_range.mp hb₂; omega)
            (fun k hk ↦ ⟨M - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
              by have := Finset.mem_range.mp hk; omega⟩)
            (fun b hb ↦ by
              have hble := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
              rw [mul_comm, show M - (M - b) = b by omega])
        rw [hrew, cauchyInv_conv ht M, ite_eq_right hM0]
      rw [hsum_top]
      have hsplit : (∑ b ∈ Finset.range (a.1 + 1), t b * q (M - b)) +
          (∑ b ∈ Finset.Ico (a.1 + 1) (M + 1), t b * q (M - b)) = 0 := by
        rw [Finset.sum_range_add_sum_Ico _ (by omega : a.1 + 1 ≤ M + 1), hconv]
      exact eq_neg_of_add_eq_zero_right hsplit
    have hUHU : Uᵀ * H * U = hankelMatrix (sFracRemainderG s 1) m := by
      ext a c
      rw [Matrix.mul_assoc, Matrix.mul_apply, hankelMatrix_apply]
      have hterm : ∀ r : Fin m, Uᵀ a r * (H * U) r c =
          if r.1 ≤ a.1 then q (a.1 - r.1) *
            (-∑ b ∈ Finset.range (r.1 + 1), t b * q ((c.1 + 1) + r.1 - b)) else 0 := fun r ↦ by
        simp only [U, Matrix.transpose_transpose, lowerTriToeplitz_apply]
        split_ifs
        · have hsub : (∑ b ∈ Finset.range (r.1 + 1), t b * q (r.1 + c.1 + 1 - b)) =
              ∑ b ∈ Finset.range (r.1 + 1), t b * q ((c.1 + 1) + r.1 - b) :=
            Finset.sum_congr rfl fun b _ ↦ by congr 2; omega
          rw [hHU r c, hsub]
        · rw [zero_mul]
      simp_rw [hterm, ← Finset.sum_filter]
      have hbij : (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.1 ≤ a.1),
            q (a.1 - r.1) * (-∑ b ∈ Finset.range (r.1 + 1), t b * q ((c.1 + 1) + r.1 - b))) =
          ∑ r ∈ Finset.range (a.1 + 1),
            q (a.1 - r) * (-∑ b ∈ Finset.range (r + 1), t b * q ((c.1 + 1) + r - b)) :=
        Finset.sum_bij (fun r _ ↦ r.1)
          (fun r hr ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hr).2; omega))
          (fun _ _ _ _ heq ↦ Fin.ext heq)
          (fun r hr ↦ by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have ha := a.isLt
            exact ⟨⟨r, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, sum_cauchyInv_double_cancel (cauchyInv_conv ht) a.1 (c.1 + 1), sFracRemainderG_def]
      congr 2; omega
    have hdet := congr_arg Matrix.det hUHU
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetU, ← shiftedHankelDet_def,
      ← hankelDet_def] at hdet
    calc
      shiftedHankelDet s m =
          s 0 ^ (2 * m) * ((s 0)⁻¹ ^ m * shiftedHankelDet s m * (s 0)⁻¹ ^ m) := by
        rw [inv_pow, show 2 * m = m + m by omega, pow_add]; field_simp [pow_ne_zero m hne]
      _ = s 0 ^ (2 * m) * hankelDet (sFracRemainderG s 1) m := by rw [hdet]
  · let s' : ℕ → K := fun j ↦ s (j + 1)
    have hν' : 1 ≤ ν - 1 := by omega
    have hz' : ∀ j < (ν - 1) - 1, s' j = 0 := fun j hj ↦ hzero (j + 1) (by omega)
    have hne' : s' ((ν - 1) - 1) ≠ 0 := by
      simpa [s', show (ν - 1) - 1 + 1 = ν - 1 by omega] using hne
    have hstep := hankelDet_add_of_firstNormal hν' hz' hne' m
    have hg_eq : (fun j ↦ sFracRemainderG s' (ν - 1) (j + 1)) = sFracRemainderG s ν := by
      ext j
      simp only [sFracRemainderG_def]
      rw [show (fun u ↦ s' ((ν - 1) - 1 + u)) = fun u ↦ s (ν - 1 + u) by
        ext u; simp only [s']; congr 1; omega, show ν - 1 + (j + 1) = ν + j by omega]
    simpa [shiftedHankelDet_eq_hankelDet_shift, s', show (ν - 1) - 1 + 1 = ν - 1 by omega, hg_eq]
      using hstep

/-- Exact formula `\eqref{eq:l_j0xxx1}` (case `\nu_j = \mu_j`) for `sFracRemainderG s ν 0`:
`s^{(2)}_{-1} = (-1)^{ν+1} s_{ν-1}^{-1} D_ν^+ / D_ν`. -/
theorem sFracRemainderG_zero_eq {s : ℕ → K} {ν : ℕ} (hν : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0) :
    sFracRemainderG s ν 0 =
      (-1 : K) ^ (ν + 1) * (s (ν - 1))⁻¹ * (shiftedHankelDet s ν / hankelDet s ν) := by
  have hsh := shiftedHankelDet_pred_add_of_firstNormal hν hzero hne 1
  rw [show ν - 1 + 1 = ν by omega, mul_one, hankelDet_one] at hsh
  have hDn : hankelDet s ν = (-1 : K) ^ (ν * (ν - 1) / 2) * s (ν - 1) ^ ν :=
    hankelDet_eq_of_forall_lt_eq_zero hzero
  have hSpred : shiftedHankelDet s (ν - 1) =
      (-1 : K) ^ ((ν - 1) * (ν - 2) / 2) * s (ν - 1) ^ (ν - 1) := by
    obtain rfl | hν2 := eq_or_lt_of_le hν
    · simp
    · rw [shiftedHankelDet_eq_hankelDet_shift,
        hankelDet_eq_of_forall_lt_eq_zero (fun j hj ↦ hzero (j + 1) (by omega)),
        show ν - 1 - 1 = ν - 2 by omega, show ν - 2 + 1 = ν - 1 by omega]
  have htri : ν * (ν - 1) / 2 = (ν - 1) * (ν - 2) / 2 + (ν - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hν
    cases k with
    | zero => simp
    | succ m =>
      rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 + 1 - 2 = m by omega,
        show (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) by ring,
        Nat.add_mul_div_left _ _ (by omega)]
  have hsign : (-1 : K) ^ ((ν - 1) * (ν - 2) / 2) =
      (-1 : K) ^ (ν + 1) * (-1 : K) ^ (ν * (ν - 1) / 2) := by
    have hodd : (-1 : K) ^ (ν + 1) = (-1 : K) ^ (ν - 1) := by
      rw [show ν + 1 = (ν - 1) + 2 by omega, pow_add]; norm_num
    rw [hodd, htri, pow_add, mul_comm ((-1 : K) ^ ((ν - 1) * (ν - 2) / 2)), ← mul_assoc,
      ← pow_add, show (ν - 1) + (ν - 1) = 2 * (ν - 1) by omega, pow_mul]
    norm_num
  have hpow : s (ν - 1) ^ (ν - 1) * s (ν - 1) ^ 2 = s (ν - 1) * s (ν - 1) ^ ν := by
    rw [← pow_add, ← pow_succ']
    congr 1; omega
  have hDne : hankelDet s ν ≠ 0 := by
    rw [hDn]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hne)
  have hnum : shiftedHankelDet s (ν - 1) * s (ν - 1) ^ 2 =
      (-1 : K) ^ (ν + 1) * s (ν - 1) * hankelDet s ν := by
    rw [hSpred]
    calc
      (-1 : K) ^ ((ν - 1) * (ν - 2) / 2) * s (ν - 1) ^ (ν - 1) * s (ν - 1) ^ 2
        = (-1 : K) ^ (ν + 1) * (-1 : K) ^ (ν * (ν - 1) / 2) * (s (ν - 1) * s (ν - 1) ^ ν) := by
          rw [← hsign, ← hpow]; ring
      _ = (-1 : K) ^ (ν + 1) * s (ν - 1) * hankelDet s ν := by rw [hDn]; ring
  have h1 : ((-1 : K) ^ (ν + 1)) ^ 2 = 1 := by rw [← pow_mul]; norm_num
  rw [hsh, hnum]
  calc
    sFracRemainderG s ν 0 =
        ((-1 : K) ^ (ν + 1) * (-1 : K) ^ (ν + 1)) * sFracRemainderG s ν 0 := by
      rw [← pow_two, h1, one_mul]
    _ = (-1 : K) ^ (ν + 1) * (s (ν - 1))⁻¹ *
          ((-1 : K) ^ (ν + 1) * s (ν - 1) * hankelDet s ν * sFracRemainderG s ν 0 /
            hankelDet s ν) := by
      field_simp [hne, hDne]

/-- Exact formula `\eqref{eq:l_j0xxx1}` (top branch `\nu_j = \mu_j`) for `sFracAtomL s ν 0`:
`l₁ = C ((-1)^{ν+1} s_{ν-1} D_ν / D_ν^+)`. -/
theorem sFracAtomL_zero_eq {s : ℕ → K} {ν : ℕ} (hν : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0) :
    sFracAtomL s ν 0 =
      Polynomial.C ((-1 : K) ^ (ν + 1) * s (ν - 1) * (hankelDet s ν / shiftedHankelDet s ν)) := by
  rw [sFracAtomL_def, ite_eq_left rfl, sFracRemainderG_zero_eq hν hzero hne]
  have hpow : ((-1 : K) ^ (ν + 1)) ^ 2 = 1 := by rw [← pow_mul]; norm_num
  congr 1
  by_cases hS : shiftedHankelDet s ν = 0
  · simp [hS]
  · have hDn : hankelDet s ν ≠ 0 := by
      rw [hankelDet_eq_of_forall_lt_eq_zero hzero]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hne)
    field_simp [hne, hS, hDn]
    exact hpow.symm

/-- J-step Hankel determinant shift:
`hankelDet s (n₁ + m) = hankelDet s n₁ * s (n₁ - 1) ^ m * hankelDet (schurStepSeq s n₁) m`. -/
theorem hankelDet_add_of_jStep {s : ℕ → K} {n₁ : ℕ} (hn₁ : 1 ≤ n₁)
    (hzero : ∀ j < n₁ - 1, s j = 0) (hne : s (n₁ - 1) ≠ 0) (m : ℕ) :
    hankelDet s (n₁ + m) =
      hankelDet s n₁ * s (n₁ - 1) ^ m * hankelDet (schurStepSeq s n₁) m := by
  rw [hankelDet_add_of_firstNormal hn₁ hzero hne m]
  have hmat : hankelMatrix (fun j ↦ sFracRemainderG s n₁ (j + 1)) m =
      (s (n₁ - 1))⁻¹ • hankelMatrix (schurStepSeq s n₁) m := by
    ext i j
    simp [hankelMatrix_apply, sFracRemainderG_succ_eq_inv_mul_schurStepSeq hne]
  have hdet : hankelDet (fun j ↦ sFracRemainderG s n₁ (j + 1)) m =
      (s (n₁ - 1))⁻¹ ^ m * hankelDet (schurStepSeq s n₁) m := by
    rw [hankelDet_def, hmat, Matrix.det_smul, Fintype.card_fin, ← hankelDet_def]
  have hpow : s (n₁ - 1) ^ (2 * m) * (s (n₁ - 1))⁻¹ ^ m = s (n₁ - 1) ^ m := by
    rw [inv_pow, show 2 * m = m + m by omega, pow_add]
    field_simp [pow_ne_zero m hne]
  rw [hdet, mul_assoc _ (s (n₁ - 1) ^ (2 * m)), ← mul_assoc (s (n₁ - 1) ^ (2 * m)), hpow, mul_assoc]

/-- **Two-step S-fraction Hankel determinant shift**:
for `s₃ := sFracNextSeq s ν μGap`, `hankelDet s (ν + μGap + k)` equals
`hankelDet s (ν + μGap) * (s (ν - 1) * g μGap) ^ (2 * k) * hankelDet s₃ k`. -/
theorem hankelDet_add_of_sStep {s : ℕ → K} {ν μGap : ℕ} (hν : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0)
    (hg0 : ∀ r < μGap, sFracRemainderG s ν r = 0) (hgne : sFracRemainderG s ν μGap ≠ 0) (k : ℕ) :
    hankelDet s (ν + μGap + k) =
      hankelDet s (ν + μGap) * (s (ν - 1) * sFracRemainderG s ν μGap) ^ (2 * k) *
        hankelDet (sFracNextSeq s ν μGap) k := by
  let g := sFracRemainderG s ν
  have h1 := hankelDet_add_of_firstNormal hν hzero hne (μGap + k)
  have hbase := hankelDet_add_of_firstNormal hν hzero hne μGap
  rw [← Nat.add_assoc] at h1
  rcases Nat.eq_zero_or_pos μGap with rfl | hμPos
  · have hg_step := shiftedHankelDet_pred_add_of_firstNormal (s := g) (ν := 1) le_rfl
      (fun j hj ↦ by omega) hgne k
    rw [Nat.sub_self, zero_add, shiftedHankelDet_zero, one_mul] at hg_step
    have hshift_eq : hankelDet (fun j ↦ g (j + 1)) (0 + k) = shiftedHankelDet g k := by
      rw [zero_add, shiftedHankelDet_eq_hankelDet_shift]
    have hs3_eq : sFracRemainderG g 1 = sFracNextSeq s ν 0 := by
      ext r; exact (sFracNextSeq_eq_sFracRemainderG s ν 0 r).symm
    rw [hshift_eq, hg_step, hs3_eq, add_zero] at h1
    simp only [add_zero] at hbase ⊢
    rw [h1, hbase, show hankelDet (fun j ↦ g (j + 1)) 0 = 1 from hankelDet_zero _, mul_pow]
    ring
  · let g₁ : ℕ → K := fun j ↦ g (j + 1)
    have hz₁ : ∀ j < μGap - 1, g₁ j = 0 := fun j hj ↦ hg0 (j + 1) (by omega)
    have hne₁ : g₁ (μGap - 1) ≠ 0 := by
      simpa [g₁, show μGap - 1 + 1 = μGap by omega] using hgne
    have h2 := hankelDet_add_of_firstNormal hμPos hz₁ hne₁ k
    have hs3_eq : (fun j ↦ sFracRemainderG g₁ μGap (j + 1)) = sFracNextSeq s ν μGap := by
      ext r
      simp only [sFracRemainderG_def, sFracNextSeq_def, g₁, g]
      rw [show (fun u ↦ -cauchyInv (fun u_1 ↦ s (ν - 1 + u_1)) (ν + (μGap - 1 + u + 1))) =
        fun u ↦ -cauchyInv (fun u_1 ↦ s (ν - 1 + u_1)) (ν + (μGap + u)) by
        ext u; congr 2; omega, show μGap + (r + 1) = μGap + 1 + r by omega]
    rw [show g₁ (μGap - 1) = g μGap by simp [g₁, show μGap - 1 + 1 = μGap by omega], hs3_eq] at h2
    rw [h1, h2, hbase, show 2 * (μGap + k) = 2 * μGap + 2 * k by omega, pow_add, mul_pow]
    ring

/-- **Two-step S-fraction shifted-Hankel determinant shift**:
`shiftedHankelDet s (ν + μGap + k)` equals
`shiftedHankelDet s (ν + μGap) * (s (ν - 1) * g μGap) ^ (2 * k) * shiftedHankelDet s₃ k`. -/
theorem shiftedHankelDet_add_of_sStep {s : ℕ → K} {ν μGap : ℕ} (hν : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0)
    (hg0 : ∀ r < μGap, sFracRemainderG s ν r = 0) (hgne : sFracRemainderG s ν μGap ≠ 0) (k : ℕ) :
    shiftedHankelDet s (ν + μGap + k) =
      shiftedHankelDet s (ν + μGap) * (s (ν - 1) * sFracRemainderG s ν μGap) ^ (2 * k) *
        shiftedHankelDet (sFracNextSeq s ν μGap) k := by
  let g := sFracRemainderG s ν
  have h1 := shiftedHankelDet_pred_add_of_firstNormal hν hzero hne (μGap + 1 + k)
  have hbase := shiftedHankelDet_pred_add_of_firstNormal hν hzero hne (μGap + 1)
  have h2 := hankelDet_add_of_firstNormal (s := g) (ν := μGap + 1) (by omega)
    (by simpa [Nat.add_sub_cancel] using hg0) (by simpa [Nat.add_sub_cancel] using hgne) k
  have hs3_eq : (fun j ↦ sFracRemainderG g (μGap + 1) (j + 1)) =
      fun j ↦ sFracNextSeq s ν μGap (j + 1) := by
    ext j; exact (sFracNextSeq_eq_sFracRemainderG s ν μGap (j + 1)).symm
  rw [hs3_eq, ← shiftedHankelDet_eq_hankelDet_shift, Nat.add_sub_cancel] at h2
  rw [show ν - 1 + (μGap + 1 + k) = ν + μGap + k by omega] at h1
  rw [show ν - 1 + (μGap + 1) = ν + μGap by omega] at hbase
  rw [h1, h2, hbase, show 2 * (μGap + 1 + k) = 2 * (μGap + 1) + 2 * k by omega, pow_add, mul_pow]
  ring

/-- Exact formula for `hankelDet s (ν + μGap)` when `ν, μGap` satisfy the two-step S-step
hypotheses: in particular `hankelDet s (ν + μGap) ≠ 0`. -/
theorem hankelDet_sStep_base_ne_zero {s : ℕ → K} {ν μGap : ℕ} (hν : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0)
    (hg0 : ∀ r < μGap, sFracRemainderG s ν r = 0) (hgne : sFracRemainderG s ν μGap ≠ 0) :
    hankelDet s (ν + μGap) ≠ 0 := by
  have hbase := hankelDet_add_of_firstNormal hν hzero hne μGap
  have hDn : hankelDet s ν ≠ 0 := by
    rw [hankelDet_eq_of_forall_lt_eq_zero hzero]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hne)
  rw [hbase]
  refine mul_ne_zero (mul_ne_zero hDn (pow_ne_zero _ hne)) ?_
  rcases Nat.eq_zero_or_pos μGap with rfl | hμPos
  · simp
  · have hg1 : hankelDet (fun j ↦ sFracRemainderG s ν (j + 1)) μGap =
        (-1 : K) ^ (μGap * (μGap - 1) / 2) * (sFracRemainderG s ν μGap) ^ μGap := by
      rw [hankelDet_eq_of_forall_lt_eq_zero (fun j hj ↦ hg0 (j + 1) (by omega)),
        show μGap - 1 + 1 = μGap by omega]
    rw [hg1]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hgne)

/-- Exact nonvanishing of `shiftedHankelDet s (ν + μGap)`: hence `IsMuIndex s (ν + μGap)`. -/
theorem shiftedHankelDet_sStep_base_ne_zero {s : ℕ → K} {ν μGap : ℕ} (hν : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0)
    (hg0 : ∀ r < μGap, sFracRemainderG s ν r = 0) (hgne : sFracRemainderG s ν μGap ≠ 0) :
    shiftedHankelDet s (ν + μGap) ≠ 0 := by
  have hbase := shiftedHankelDet_pred_add_of_firstNormal hν hzero hne (μGap + 1)
  rw [show ν - 1 + (μGap + 1) = ν + μGap by omega] at hbase
  have hSpred : shiftedHankelDet s (ν - 1) ≠ 0 := by
    rcases eq_or_lt_of_le hν with rfl | hν2
    · simp
    · rw [shiftedHankelDet_eq_hankelDet_shift,
        hankelDet_eq_of_forall_lt_eq_zero (fun j hj ↦ hzero (j + 1) (by omega)),
        show ν - 1 - 1 + 1 = ν - 1 by omega]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hne)
  have hg_det : hankelDet (sFracRemainderG s ν) (μGap + 1) ≠ 0 := by
    rw [hankelDet_eq_of_forall_lt_eq_zero (by simpa [Nat.add_sub_cancel] using hg0),
      Nat.add_sub_cancel]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hgne)
  rw [hbase]
  exact mul_ne_zero (mul_ne_zero hSpred (pow_ne_zero _ hne)) hg_det

end DetShifts

/-! ### 3. Normal-Index, Regularity, and Positive-Definite Transitions -/

section IndexTransitions

variable {K : Type*} [Field K]

/-- J-step normal-index shift (`m ≥ 1`):
`IsNormalIndex s (n₁ + m) ↔ IsNormalIndex (schurStepSeq s n₁) m`. -/
theorem isNormalIndex_add_iff_schurStepSeq {s : ℕ → K} {n₁ m : ℕ} (hn₁ : 1 ≤ n₁)
    (hzero : ∀ j < n₁ - 1, s j = 0) (hne : s (n₁ - 1) ≠ 0) (hm : 1 ≤ m) :
    IsNormalIndex s (n₁ + m) ↔ IsNormalIndex (schurStepSeq s n₁) m := by
  have hDn : hankelDet s n₁ ≠ 0 := by
    rw [hankelDet_eq_of_forall_lt_eq_zero hzero]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hne)
  have hfac : hankelDet s n₁ * s (n₁ - 1) ^ m ≠ 0 := mul_ne_zero hDn (pow_ne_zero _ hne)
  simp only [isNormalIndex_iff, show 1 ≤ n₁ + m by omega, hm, true_and,
    hankelDet_add_of_jStep hn₁ hzero hne m, ne_eq, mul_eq_zero, hfac, false_or]

/-- S-step normal-index shift (`k ≥ 1`): `IsNormalIndex s (ν + μGap + k) ↔ IsNormalIndex s₃ k`. -/
theorem isNormalIndex_add_iff_sFracNextSeq {s : ℕ → K} {ν μGap k : ℕ} (hν : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0)
    (hg0 : ∀ r < μGap, sFracRemainderG s ν r = 0) (hgne : sFracRemainderG s ν μGap ≠ 0)
    (hk : 1 ≤ k) :
    IsNormalIndex s (ν + μGap + k) ↔ IsNormalIndex (sFracNextSeq s ν μGap) k := by
  have hD := hankelDet_sStep_base_ne_zero hν hzero hne hg0 hgne
  have hfac : hankelDet s (ν + μGap) * (s (ν - 1) * sFracRemainderG s ν μGap) ^ (2 * k) ≠ 0 :=
    mul_ne_zero hD (pow_ne_zero _ (mul_ne_zero hne hgne))
  simp only [isNormalIndex_iff, show 1 ≤ ν + μGap + k by omega, hk, true_and,
    hankelDet_add_of_sStep hν hzero hne hg0 hgne k, ne_eq, mul_eq_zero, hfac, false_or]

/-- S-step `\nu`-index shift (`k ≥ 1`): `IsNuIndex s (ν + μGap + k) ↔ IsNuIndex s₃ k`. -/
theorem isNuIndex_add_iff_sFracNextSeq {s : ℕ → K} {ν μGap k : ℕ} (hν : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0)
    (hg0 : ∀ r < μGap, sFracRemainderG s ν r = 0) (hgne : sFracRemainderG s ν μGap ≠ 0)
    (hk : 1 ≤ k) :
    IsNuIndex s (ν + μGap + k) ↔ IsNuIndex (sFracNextSeq s ν μGap) k := by
  have hD := hankelDet_sStep_base_ne_zero hν hzero hne hg0 hgne
  have hS := shiftedHankelDet_sStep_base_ne_zero hν hzero hne hg0 hgne
  have hfac1 : hankelDet s (ν + μGap) * (s (ν - 1) * sFracRemainderG s ν μGap) ^ (2 * k) ≠ 0 :=
    mul_ne_zero hD (pow_ne_zero _ (mul_ne_zero hne hgne))
  have hfac2 : shiftedHankelDet s (ν + μGap) *
      (s (ν - 1) * sFracRemainderG s ν μGap) ^ (2 * (k - 1)) ≠ 0 :=
    mul_ne_zero hS (pow_ne_zero _ (mul_ne_zero hne hgne))
  have hsub : ν + μGap + k - 1 = ν + μGap + (k - 1) := by omega
  simp only [isNuIndex_iff, show 1 ≤ ν + μGap + k by omega, hk, true_and,
    hankelDet_add_of_sStep hν hzero hne hg0 hgne k, hsub,
    shiftedHankelDet_add_of_sStep hν hzero hne hg0 hgne (k - 1),
    ne_eq, mul_eq_zero, hfac1, hfac2, false_or]

/-- S-step `\mu`-index shift (`k ≥ 1`): `IsMuIndex s (ν + μGap + k) ↔ IsMuIndex s₃ k`. -/
theorem isMuIndex_add_iff_sFracNextSeq {s : ℕ → K} {ν μGap k : ℕ} (hν : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0)
    (hg0 : ∀ r < μGap, sFracRemainderG s ν r = 0) (hgne : sFracRemainderG s ν μGap ≠ 0)
    (hk : 1 ≤ k) :
    IsMuIndex s (ν + μGap + k) ↔ IsMuIndex (sFracNextSeq s ν μGap) k := by
  have hD := hankelDet_sStep_base_ne_zero hν hzero hne hg0 hgne
  have hS := shiftedHankelDet_sStep_base_ne_zero hν hzero hne hg0 hgne
  have hfac1 : hankelDet s (ν + μGap) * (s (ν - 1) * sFracRemainderG s ν μGap) ^ (2 * k) ≠ 0 :=
    mul_ne_zero hD (pow_ne_zero _ (mul_ne_zero hne hgne))
  have hfac2 : shiftedHankelDet s (ν + μGap) *
      (s (ν - 1) * sFracRemainderG s ν μGap) ^ (2 * k) ≠ 0 :=
    mul_ne_zero hS (pow_ne_zero _ (mul_ne_zero hne hgne))
  simp only [isMuIndex_iff, show 1 ≤ ν + μGap + k by omega, hk, true_and,
    hankelDet_add_of_sStep hν hzero hne hg0 hgne k,
    shiftedHankelDet_add_of_sStep hν hzero hne hg0 hgne k,
    ne_eq, mul_eq_zero, hfac1, hfac2, false_or]

/-- S-step even regularity inheritance: if `s` is even-regular up to `ν + μGap + M`, then `s₃`
is even-regular up to `M`. -/
theorem isRegularEvenUpTo_sFracNextSeq {s : ℕ → K} {ν μGap M : ℕ} (hν : 1 ≤ ν)
    (hzero : ∀ j < ν - 1, s j = 0) (hne : s (ν - 1) ≠ 0)
    (hg0 : ∀ r < μGap, sFracRemainderG s ν r = 0) (hgne : sFracRemainderG s ν μGap ≠ 0)
    (hreg : IsRegularEvenUpTo s (ν + μGap + M)) :
    IsRegularEvenUpTo (sFracNextSeq s ν μGap) M := by
  rw [isRegularEvenUpTo_iff] at hreg ⊢
  intro k hk
  obtain ⟨hk_norm, hk_le⟩ := mem_normalIndicesUpTo_iff.mp hk
  have hS := shiftedHankelDet_sStep_base_ne_zero hν hzero hne hg0 hgne
  have hfac : shiftedHankelDet s (ν + μGap) *
      (s (ν - 1) * sFracRemainderG s ν μGap) ^ (2 * k) ≠ 0 :=
    mul_ne_zero hS (pow_ne_zero _ (mul_ne_zero hne hgne))
  have hnorm_s : ν + μGap + k ∈ normalIndicesUpTo s (ν + μGap + M) :=
    mem_normalIndicesUpTo_iff.mpr ⟨(isNormalIndex_add_iff_sFracNextSeq hν hzero hne hg0 hgne
      hk_norm.one_le).mpr hk_norm, by omega⟩
  have hsh := hreg (ν + μGap + k) hnorm_s
  rw [shiftedHankelDet_add_of_sStep hν hzero hne hg0 hgne k] at hsh
  exact fun hk0 ↦ hsh (by simp [hk0])

/-- Characterization of the initial `(ν, μ)` S-fraction step data `(hzero, hne, hg0, hgne)` from
normal-index minimality: `ν` is the first normal index of `s`, and `μ = ν + μGap` is the least
`\mu`-index of `s` (equivalently the next normal index after `ν` when `shiftedHankelDet s ν = 0`,
or `μ = ν` when `IsMuIndex s ν`). -/
theorem firstNu_firstMu_step_spec {s : ℕ → K} {ν μ : ℕ} (hν : 1 ≤ ν)
    (hFirstNu : hankelDet s ν ≠ 0 ∧ ∀ k, 1 ≤ k → k < ν → hankelDet s k = 0)
    (hνμ : ν ≤ μ) (hMu : IsMuIndex s μ) (hMinMu : ∀ k, ν ≤ k → k < μ → ¬ IsMuIndex s k) :
    (∀ j < ν - 1, s j = 0) ∧ s (ν - 1) ≠ 0 ∧
      (∀ r < μ - ν, sFracRemainderG s ν r = 0) ∧ sFracRemainderG s ν (μ - ν) ≠ 0 := by
  obtain ⟨hzero, hne⟩ := (firstNormalIndex_iff hν).mp hFirstNu
  refine ⟨hzero, hne, ?_⟩
  rcases eq_or_lt_of_le hνμ with rfl | hlt
  · rw [Nat.sub_self]
    refine ⟨fun r hr ↦ False.elim (Nat.not_lt_zero _ hr), ?_⟩
    rw [sFracRemainderG_zero_eq hν hzero hne]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (inv_ne_zero hne)) (div_ne_zero hMu.shiftedHankelDet_ne_zero hFirstNu.1)
  · classical
    have hμGap : 1 ≤ μ - ν := by omega
    have hnotMu_ν : ¬ IsMuIndex s ν := hMinMu ν le_rfl hlt
    have hSν : shiftedHankelDet s ν = 0 := by_contra fun hS ↦
      hnotMu_ν (isMuIndex_iff.mpr ⟨hν, hFirstNu.1, hS⟩)
    have hg0_zero : sFracRemainderG s ν 0 = 0 := by
      rw [sFracRemainderG_zero_eq hν hzero hne, hSν, zero_div, mul_zero]
    have hmid_zero : ∀ k, ν < k → k < μ → hankelDet s k = 0 := by
      intro k hνk hkμ
      by_contra hk_ne
      let S := (normalIndicesUpTo s μ).filter (fun u ↦ ν < u)
      have hS_ne : S.Nonempty :=
        ⟨k, Finset.mem_filter.mpr ⟨mem_normalIndicesUpTo_iff.mpr
          ⟨isNormalIndex_iff.mpr ⟨by omega, hk_ne⟩, hkμ.le⟩, hνk⟩⟩
      let k₀ := S.min' hS_ne
      obtain ⟨hk₀_mem, hνk₀⟩ := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
      obtain ⟨hk₀_norm, hk₀_le⟩ := mem_normalIndicesUpTo_iff.mp hk₀_mem
      have hk₀_lt : k₀ < μ := lt_of_le_of_lt (Finset.min'_le S k (Finset.mem_filter.mpr
        ⟨mem_normalIndicesUpTo_iff.mpr ⟨isNormalIndex_iff.mpr ⟨by omega, hk_ne⟩, hkμ.le⟩, hνk⟩))
        hkμ
      have hmid_k₀ : ∀ u, ν < u → u < k₀ → hankelDet s u = 0 := fun u hνu huk₀ ↦ by
        by_contra hu0
        have huS : u ∈ S := Finset.mem_filter.mpr ⟨mem_normalIndicesUpTo_iff.mpr
          ⟨isNormalIndex_iff.mpr ⟨by omega, hu0⟩, huk₀.le.trans hk₀_le⟩, hνu⟩
        exact not_le_of_gt huk₀ (Finset.min'_le S u huS)
      have htrans := shiftedHankelDet_ne_zero_iff_shiftedHankelDet_pred_ne_zero hνk₀
        hFirstNu.1 hk₀_norm.hankelDet_ne_zero hmid_k₀
      have hSpred0 : shiftedHankelDet s (k₀ - 1) = 0 :=
        by_contra fun hSp ↦ (htrans.mpr hSp) hSν
      have hSk₀ : shiftedHankelDet s k₀ ≠ 0 := by
        rcases shiftedHankelDet_pred_ne_zero_or_shiftedHankelDet_ne_zero hk₀_norm.one_le
          hk₀_norm.hankelDet_ne_zero with h1 | h2
        · exact False.elim (h1 hSpred0)
        · exact h2
      exact hMinMu k₀ hνk₀.le hk₀_lt
        (isMuIndex_iff.mpr ⟨hk₀_norm.one_le, hk₀_norm.hankelDet_ne_zero, hSk₀⟩)
    have hg0 : ∀ r < μ - ν, sFracRemainderG s ν r = 0 := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro hr
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · exact hg0_zero
        · have hstep := hankelDet_add_of_firstNormal hν hzero hne r
          have h0 : hankelDet s (ν + r) = 0 := hmid_zero (ν + r) (by omega) (by omega)
          rw [h0] at hstep
          have hfac_ne : hankelDet s ν * s (ν - 1) ^ (2 * r) ≠ 0 :=
            mul_ne_zero hFirstNu.1 (pow_ne_zero _ hne)
          have hdet0 : hankelDet (fun j ↦ sFracRemainderG s ν (j + 1)) r = 0 :=
            (mul_eq_zero.mp hstep.symm).resolve_left hfac_ne
          rw [hankelDet_eq_of_forall_lt_eq_zero (fun j hj ↦ ih (j + 1) (by omega) (by omega)),
            show r - 1 + 1 = r by omega] at hdet0
          exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hdet0).resolve_left
            (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
    refine ⟨hg0, ?_⟩
    have hstep := hankelDet_add_of_firstNormal hν hzero hne (μ - ν)
    rw [show ν + (μ - ν) = μ by omega,
      hankelDet_eq_of_forall_lt_eq_zero (fun j hj ↦ hg0 (j + 1) (by omega)),
      show μ - ν - 1 + 1 = μ - ν by omega] at hstep
    intro hzero_end
    apply hMu.hankelDet_ne_zero
    rw [hstep, hzero_end, zero_pow (by omega), mul_zero, mul_zero]

/-- If `s : ℕ → ℝ` is a positive-definite Stieltjes sequence (`IsPosDefStieltjesSeq s`), then
`ν = 1`, `μGap = 0`, `sFracAtomM s 1 = C (s 0)⁻¹` (`0 < (s 0)⁻¹`),
`sFracAtomL s 1 0 = C ((s 0) ^ 2 / s 1)` (`0 < (s 0) ^ 2 / s 1`), and `sFracNextSeq s 1 0` is
again a positive-definite Stieltjes sequence (`IsPosDefStieltjesSeq`). -/
theorem isPosDefStieltjesSeq_sFracNextSeq {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s) :
    0 < s 0 ∧
      0 < s 1 ∧
      0 < sFracRemainderG s 1 0 ∧
      sFracAtomM s 1 = Polynomial.C (s 0)⁻¹ ∧
      sFracAtomL s 1 0 = Polynomial.C (s 0 ^ 2 / s 1) ∧
      IsPosDefStieltjesSeq (sFracNextSeq s 1 0) := by
  have hs0 : 0 < s 0 := by simpa using (isPosDefStieltjesSeq_iff.mp hs 1 le_rfl).1
  have hs1 : 0 < s 1 := by simpa using (isPosDefStieltjesSeq_iff.mp hs 1 le_rfl).2
  have hg0_eq : sFracRemainderG s 1 0 = s 1 / s 0 ^ 2 := by
    rw [sFracRemainderG_zero_eq le_rfl (fun _ h ↦ False.elim (Nat.not_lt_zero _ h)) hs0.ne']
    simp [hankelDet_one, shiftedHankelDet_one]
    field_simp [hs0.ne']
  have hg0_pos : 0 < sFracRemainderG s 1 0 := by rw [hg0_eq]; positivity
  have hm1 : sFracAtomM s 1 = Polynomial.C (s 0)⁻¹ := by
    rw [sFracAtomM_eq_sum_cauchyInv le_rfl (fun _ h ↦ False.elim (Nat.not_lt_zero _ h)) hs0.ne']
    simp [cauchyInv_zero]
  have hl1 : sFracAtomL s 1 0 = Polynomial.C (s 0 ^ 2 / s 1) := by
    rw [sFracAtomL_zero_eq le_rfl (fun _ h ↦ False.elim (Nat.not_lt_zero _ h)) hs0.ne',
      hankelDet_one, shiftedHankelDet_one]
    congr 1; norm_num; ring
  refine ⟨hs0, hs1, hg0_pos, hm1, hl1, ?_⟩
  rw [isPosDefStieltjesSeq_iff]
  intro k hk
  have hD := hankelDet_add_of_sStep (s := s) (ν := 1) (μGap := 0) le_rfl
    (fun _ h ↦ False.elim (Nat.not_lt_zero _ h)) hs0.ne'
    (fun _ h ↦ False.elim (Nat.not_lt_zero _ h)) hg0_pos.ne' k
  have hS := shiftedHankelDet_add_of_sStep (s := s) (ν := 1) (μGap := 0) le_rfl
    (fun _ h ↦ False.elim (Nat.not_lt_zero _ h)) hs0.ne'
    (fun _ h ↦ False.elim (Nat.not_lt_zero _ h)) hg0_pos.ne' k
  simp only [add_zero, hankelDet_one, shiftedHankelDet_one, Nat.sub_self] at hD hS
  have hfac_pos : 0 < (s 0 * sFracRemainderG s 1 0) ^ (2 * k) :=
    pow_pos (mul_pos hs0 hg0_pos) _
  have hD1k : 0 < hankelDet s (1 + k) := (isPosDefStieltjesSeq_iff.mp hs (1 + k) (by omega)).1
  have hS1k : 0 < shiftedHankelDet s (1 + k) :=
    (isPosDefStieltjesSeq_iff.mp hs (1 + k) (by omega)).2
  rw [hD] at hD1k
  rw [hS] at hS1k
  exact ⟨pos_of_mul_pos_right hD1k (mul_pos hs0 hfac_pos).le,
    pos_of_mul_pos_right hS1k (mul_pos hs1 hfac_pos).le⟩

end IndexTransitions

end Papers.arxiv_2501_05853

end
end
