module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghao Liang, Qunying Liao, "Four classes
   of LCD codes from (*)-(L,P)-twisted generalized Reed-Solomon codes", arXiv:2509.14878 (v1),
   https://arxiv.org/abs/2509.14878. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14878.Preliminaries

/-!
# Parity-Check Matrix for $(*)$-$(\mathcal{L},\mathcal{P})$-Twisted GRS Codes

This module establishes the parity-check matrix presentation and Euclidean dual of
$(*)$-$(\mathcal{L},\mathcal{P})$-twisted generalized Reed--Solomon codes over an arbitrary field
`F` (`arXiv:2509.14878`, Section 3), together with explicit twist-length specializations of
`starLPTGRSOmega` and `starLPTGRSParityMatrix`:

1. **Row linear independence and full row rank of `starLPTGRSParityMatrix`**:
   `linearIndependent_row_starLPTGRSParityMatrix` and `rank_starLPTGRSParityMatrix` prove that
   when `α` is injective, every entry of `v` is nonzero, `1 ≤ k`, and `k + ℓ < n`, the `(n - k) × n`
   matrix `starLPTGRSParityMatrix α v η k` has linearly independent rows and rank `n - k` (holding
   uniformly over any field, even when `0` appears among the evaluation nodes `α s`).
2. **Generator / parity-check orthogonality and dual code**:
   `starLPTGRSGenMatrix_mul_transpose_starLPTGRSParityMatrix`,
   `checkedBy_starLPTGRSParityMatrix`, `isParityCheckMatrix_starLPTGRSParityMatrix`,
   `euclideanDual_starLPTGRSCode`, and `isGeneratorMatrix_euclideanDual_starLPTGRSParityMatrix`
   prove `starLPTGRSGenMatrix α v η k * (starLPTGRSParityMatrix α v η k)ᵀ = 0` and deduce that
   `starLPTGRSParityMatrix α v η k` checks `starLPTGRSCode α v η k` and generates its Euclidean
   dual.
3. **Twist-length specializations of `starLPTGRSOmega` and `starLPTGRSParityMatrix` (Remark 3.1)**:
   `starLPTGRSOmega_add_one`, `starLPTGRSOmega_zero_one`, `starLPTGRSOmega_one_one`,
   `starLPTGRSOmega_one_two`, `starLPTGRSOmega_two_one`, `starLPTGRSOmega_two_two`,
   `starLPTGRSOmega_two_three`, `starLPTGRSOmega_two_one_of_apply_one_eq_zero`, and
   `starLPTGRSOmega_two_two_of_apply_one_eq_zero` evaluate `starLPTGRSOmega` explicitly for general
   top index `r = ℓ + 1` and for twist lengths `ℓ = 0, 1, 2`, while
   `starLPTGRSParityMatrix_ell_zero_apply`, `starLPTGRSParityMatrix_ell_one_apply`, and
   `starLPTGRSParityMatrix_ell_two_apply_of_apply_one_eq_zero` specialize the entry formulas of
   `starLPTGRSParityMatrix` accordingly.

## Main declarations

* `Papers.arxiv_2509_14878.linearIndependent_row_starLPTGRSParityMatrix`,
  `Papers.arxiv_2509_14878.rank_starLPTGRSParityMatrix`.
* `Papers.arxiv_2509_14878.starLPTGRSGenMatrix_mul_transpose_starLPTGRSParityMatrix`,
  `Papers.arxiv_2509_14878.checkedBy_starLPTGRSParityMatrix`,
  `Papers.arxiv_2509_14878.isParityCheckMatrix_starLPTGRSParityMatrix`,
  `Papers.arxiv_2509_14878.euclideanDual_starLPTGRSCode`,
  `Papers.arxiv_2509_14878.isGeneratorMatrix_euclideanDual_starLPTGRSParityMatrix`.
* `Papers.arxiv_2509_14878.starLPTGRSOmega_add_one`,
  `Papers.arxiv_2509_14878.starLPTGRSOmega_zero_one`,
  `Papers.arxiv_2509_14878.starLPTGRSOmega_one_one`,
  `Papers.arxiv_2509_14878.starLPTGRSOmega_one_two`,
  `Papers.arxiv_2509_14878.starLPTGRSOmega_two_one`,
  `Papers.arxiv_2509_14878.starLPTGRSOmega_two_two`,
  `Papers.arxiv_2509_14878.starLPTGRSOmega_two_three`,
  `Papers.arxiv_2509_14878.starLPTGRSOmega_two_one_of_apply_one_eq_zero`,
  `Papers.arxiv_2509_14878.starLPTGRSOmega_two_two_of_apply_one_eq_zero`.
* `Papers.arxiv_2509_14878.starLPTGRSParityMatrix_ell_zero_apply`,
  `Papers.arxiv_2509_14878.starLPTGRSParityMatrix_ell_one_apply`,
  `Papers.arxiv_2509_14878.starLPTGRSParityMatrix_ell_two_apply_of_apply_one_eq_zero`.

## Source correspondence

* `LCD__L,P_TGRS.tex`:
  * `\label{*LPTGRSparitymatrix}`, `\label{*LPTGRSparity-checkmatrix}`:
    `Papers.arxiv_2509_14878.linearIndependent_row_starLPTGRSParityMatrix`,
    `Papers.arxiv_2509_14878.rank_starLPTGRSParityMatrix`,
    `Papers.arxiv_2509_14878.starLPTGRSGenMatrix_mul_transpose_starLPTGRSParityMatrix`,
    `Papers.arxiv_2509_14878.checkedBy_starLPTGRSParityMatrix`,
    `Papers.arxiv_2509_14878.isParityCheckMatrix_starLPTGRSParityMatrix`,
    `Papers.arxiv_2509_14878.euclideanDual_starLPTGRSCode`,
    `Papers.arxiv_2509_14878.isGeneratorMatrix_euclideanDual_starLPTGRSParityMatrix`,
    `Papers.arxiv_2509_14878.starLPTGRSOmega_add_one`,
    `Papers.arxiv_2509_14878.starLPTGRSOmega_zero_one`,
    `Papers.arxiv_2509_14878.starLPTGRSOmega_one_one`,
    `Papers.arxiv_2509_14878.starLPTGRSOmega_one_two`,
    `Papers.arxiv_2509_14878.starLPTGRSOmega_two_one`,
    `Papers.arxiv_2509_14878.starLPTGRSOmega_two_two`,
    `Papers.arxiv_2509_14878.starLPTGRSOmega_two_three`,
    `Papers.arxiv_2509_14878.starLPTGRSOmega_two_one_of_apply_one_eq_zero`,
    `Papers.arxiv_2509_14878.starLPTGRSOmega_two_two_of_apply_one_eq_zero`,
    `Papers.arxiv_2509_14878.starLPTGRSParityMatrix_ell_zero_apply`,
    `Papers.arxiv_2509_14878.starLPTGRSParityMatrix_ell_one_apply`,
    `Papers.arxiv_2509_14878.starLPTGRSParityMatrix_ell_two_apply_of_apply_one_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_14878

open Module TauCeti
open scoped BigOperators Matrix

/-! ### 1. Row Linear Independence and Rank of `starLPTGRSParityMatrix` -/

section ParityRank

variable {F : Type*} [Field F]

private lemma isUnit_transpose_vandermonde_mul_diagonal {n : ℕ} {α v : Fin n → F}
    (hα : Function.Injective α) (hv : ∀ s, v s ≠ 0) :
    IsUnit
      ((Matrix.vandermonde α)ᵀ *
        Matrix.diagonal fun s ↦ (∏ m ∈ Finset.univ.erase s, (α s - α m)⁻¹) / v s) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal]
  refine mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hα) ?_
  rw [Finset.prod_ne_zero_iff]
  intro s _
  refine div_ne_zero ?_ (hv s)
  rw [Finset.prod_ne_zero_iff]
  intro m hm
  have hsm : α s ≠ α m := hα.ne (Finset.ne_of_mem_erase hm).symm
  exact inv_ne_zero (sub_ne_zero.mpr hsm)

/-- When `α` is injective, `v` has all nonzero entries, `1 ≤ k`, and `k + ℓ < n`, the rows of
`starLPTGRSParityMatrix α v η k` are linearly independent over `F`. -/
theorem linearIndependent_row_starLPTGRSParityMatrix {n ℓ k : ℕ} {α v : Fin n → F}
    (hα : Function.Injective α) (hv : ∀ s, v s ≠ 0) (η : Fin (ℓ + 1) → F)
    (hk : 1 ≤ k) (hkℓ : k + ℓ < n) :
    LinearIndependent F (starLPTGRSParityMatrix α v η k).row := by
  rw [← Matrix.vecMul_injective_iff, ← Matrix.coe_vecMulLinear, injective_iff_map_eq_zero]
  let d : Fin n → F := fun s ↦ (∏ m ∈ Finset.univ.erase s, (α s - α m)⁻¹) / v s
  let W : Matrix (Fin n) (Fin n) F := (Matrix.vandermonde α)ᵀ * Matrix.diagonal d
  let i₀ : Fin n := ⟨0, Nat.zero_lt_of_lt hkℓ⟩
  let idx : Fin (n - k) → Fin n := fun j ↦
    ⟨(j : ℕ) + 1, Nat.lt_of_le_of_lt (Nat.add_le_add_left hk (j : ℕ)) (Nat.add_lt_of_lt_sub j.2)⟩
  let c : Fin (n - k) → F := fun j ↦
    if (j : ℕ) + (ℓ + 1) < n - k then 0 else starLPTGRSPhi α η (n - k - (j : ℕ))
  let B : Matrix (Fin (n - k)) (Fin n) F := Matrix.of fun j r ↦
    (if r = idx j then (1 : F) else 0) - (if r = i₀ then c j else 0)
  have hfac : starLPTGRSParityMatrix α v η k * Matrix.diagonal α = B * W := by
    ext j s
    have hBW : (B * W) j s = W (idx j) s - c j * W i₀ s := by
      simp only [B, Matrix.mul_apply, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hW_idx : W (idx j) s = d s * (α s ^ (j : ℕ) * α s) := by
      simp only [W, idx, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply,
        pow_succ]
      ring
    have hW_i₀ : W i₀ s = d s := by
      simp [W, i₀, Matrix.mul_diagonal]
    rw [hBW, hW_idx, hW_i₀, Matrix.mul_diagonal, starLPTGRSParityMatrix_apply]
    dsimp only [d, c]
    split_ifs with hj
    · ring
    · calc
        ((∏ m ∈ Finset.univ.erase s, (α s - α m)⁻¹) / v s) *
            (α s ^ (j : ℕ) -
              (-1 : F) ^ (n - 1) * puncturedProd α s *
                starLPTGRSOmega α η (n - k - (j : ℕ))) * α s
            = ((∏ m ∈ Finset.univ.erase s, (α s - α m)⁻¹) / v s) * (α s ^ (j : ℕ) * α s) -
                (α s * ((-1 : F) ^ (n - 1) * puncturedProd α s *
                  starLPTGRSOmega α η (n - k - (j : ℕ)))) *
                    ((∏ m ∈ Finset.univ.erase s, (α s - α m)⁻¹) / v s) := by ring
        _ = ((∏ m ∈ Finset.univ.erase s, (α s - α m)⁻¹) / v s) * (α s ^ (j : ℕ) * α s) -
              starLPTGRSPhi α η (n - k - (j : ℕ)) *
                ((∏ m ∈ Finset.univ.erase s, (α s - α m)⁻¹) / v s) := by
              rw [mul_puncturedProd_starLPTGRSOmega]
  have hW_unit : IsUnit Wᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact isUnit_transpose_vandermonde_mul_diagonal hα hv
  intro a ha
  rw [Matrix.vecMulLinear_apply] at ha
  have haW : (a ᵥ* B) ᵥ* W = 0 := by
    rw [Matrix.vecMul_vecMul, ← hfac, ← Matrix.vecMul_vecMul, ha, Matrix.zero_vecMul]
  have haW' : Wᵀ *ᵥ (a ᵥ* B) = 0 := by
    rw [Matrix.mulVec_transpose, haW]
  have haB : a ᵥ* B = 0 :=
    (Matrix.mulVec_injective_iff_isUnit.mpr hW_unit) (haW'.trans (Matrix.mulVec_zero Wᵀ).symm)
  ext j₀
  have hj₀ := congr_fun haB (idx j₀)
  rw [Pi.zero_apply, Matrix.vecMul_apply, dotProduct] at hj₀
  have hne_zero : idx j₀ ≠ i₀ := by
    intro h0
    have hval : (idx j₀ : ℕ) = (i₀ : ℕ) := congr_arg Fin.val h0
    exact Nat.succ_ne_zero (j₀ : ℕ) hval
  have hsum : ∑ j : Fin (n - k), a j * B.col (idx j₀) j = a j₀ := by
    have hcongr :
        ∑ j : Fin (n - k), a j * B.col (idx j₀) j =
          ∑ j : Fin (n - k), if j = j₀ then a j else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hiff : idx j₀ = idx j ↔ j = j₀ := by
        constructor
        · intro h
          exact Fin.ext (Nat.succ.inj (congr_arg Fin.val h)).symm
        · rintro rfl
          rfl
      simp [B, hne_zero, hiff]
    rw [hcongr, Finset.sum_ite_eq' Finset.univ j₀]
    simp
  rw [hsum] at hj₀
  exact hj₀

/-- When `α` is injective, `v` has all nonzero entries, `1 ≤ k`, and `k + ℓ < n`,
`starLPTGRSParityMatrix α v η k` has full row rank `n - k`. -/
theorem rank_starLPTGRSParityMatrix {n ℓ k : ℕ} {α v : Fin n → F}
    (hα : Function.Injective α) (hv : ∀ s, v s ≠ 0) (η : Fin (ℓ + 1) → F)
    (hk : 1 ≤ k) (hkℓ : k + ℓ < n) :
    (starLPTGRSParityMatrix α v η k).rank = n - k := by
  have hli := linearIndependent_row_starLPTGRSParityMatrix hα hv η hk hkℓ
  rw [Matrix.rank_eq_finrank_span_row, ← Set.finrank,
    ← linearIndependent_iff_card_eq_finrank_span.mp hli, Fintype.card_fin]

end ParityRank

/-! ### 2. Generator / Parity-Check Orthogonality and Dual Presentations -/

section OrthogonalityAndDual

variable {F : Type*} [Field F]

private lemma mul_nodalWeight_div_cancel {n : ℕ} {v : Fin n → F} (hv : ∀ s, v s ≠ 0)
    (u : Fin n → F) (s : Fin n) (x y : F) :
    (v s * x) * ((u s / v s) * y) = u s * (x * y) := by
  calc
    (v s * x) * ((u s / v s) * y) = (v s * (u s / v s)) * (x * y) := by ring
    _ = u s * (x * y) := by rw [mul_div_cancel₀ (u s) (hv s)]

private lemma sum_row_zero_mul_parity_of_le {n ℓ k : ℕ} {α v : Fin n → F}
    (hα : Function.Injective α) (hv : ∀ s, v s ≠ 0) (η : Fin (ℓ + 1) → F)
    (hk : 1 ≤ k) (hkℓ : k + ℓ < n) {j : Fin (n - k)} (hj : n - k ≤ (j : ℕ) + (ℓ + 1)) :
    ∑ s : Fin n,
      (v s * (1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (k + (t : ℕ)))) *
        starLPTGRSParityMatrix α v η k j s = 0 := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt hkℓ)⟩
  let u : Fin n → F := fun s ↦ ∏ m ∈ Finset.univ.erase s, (α s - α m)⁻¹
  let r : ℕ := n - k - (j : ℕ)
  have hexp :
      ∑ s : Fin n,
          (v s * (1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (k + (t : ℕ)))) *
            starLPTGRSParityMatrix α v η k j s =
        (∑ s : Fin n, u s * α s ^ (j : ℕ)) +
          (∑ t : Fin (ℓ + 1), η t * ∑ s : Fin n, u s * α s ^ (k + (t : ℕ) + (j : ℕ))) -
          starLPTGRSOmega α η r * (∑ s : Fin n, vandermondeFirstUnitSol α s) -
          ∑ t : Fin (ℓ + 1),
            η t * (starLPTGRSPhi α η r * ∑ s : Fin n, u s * α s ^ (k + (t : ℕ) - 1)) := by
    have hterm : ∀ s : Fin n,
        (v s * (1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (k + (t : ℕ)))) *
          starLPTGRSParityMatrix α v η k j s =
        u s * α s ^ (j : ℕ) +
          (∑ t : Fin (ℓ + 1), η t * (u s * α s ^ (k + (t : ℕ) + (j : ℕ)))) -
          starLPTGRSOmega α η r * vandermondeFirstUnitSol α s -
          ∑ t : Fin (ℓ + 1),
            η t * (starLPTGRSPhi α η r * (u s * α s ^ (k + (t : ℕ) - 1))) := by
      intro s
      rw [starLPTGRSParityMatrix_apply_of_le α v η hj s,
        mul_nodalWeight_div_cancel hv u s]
      dsimp only [r]
      have htwist_p :
          ∑ t : Fin (ℓ + 1),
              u s * (η t * α s ^ (k + (t : ℕ))) *
                ((-1 : F) ^ (n - 1) * puncturedProd α s * starLPTGRSOmega α η (n - k - (j : ℕ))) =
            ∑ t : Fin (ℓ + 1),
              η t * (starLPTGRSPhi α η (n - k - (j : ℕ)) * (u s * α s ^ (k + (t : ℕ) - 1))) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hkt : k + (t : ℕ) - 1 + 1 = k + (t : ℕ) :=
          Nat.sub_add_cancel (Nat.le_add_right_of_le hk)
        rw [← hkt, pow_succ]
        calc
          u s * (η t * (α s ^ (k + (t : ℕ) - 1) * α s)) *
              ((-1 : F) ^ (n - 1) * puncturedProd α s * starLPTGRSOmega α η (n - k - (j : ℕ)))
              = η t * ((α s * ((-1 : F) ^ (n - 1) * puncturedProd α s *
                  starLPTGRSOmega α η (n - k - (j : ℕ)))) *
                    (u s * α s ^ (k + (t : ℕ) - 1))) := by ring
          _ = η t * (starLPTGRSPhi α η (n - k - (j : ℕ)) * (u s * α s ^ (k + (t : ℕ) - 1))) := by
                rw [mul_puncturedProd_starLPTGRSOmega]
      have hpow_sum :
          ∑ t : Fin (ℓ + 1), u s * (η t * α s ^ (k + (t : ℕ))) * α s ^ (j : ℕ) =
            ∑ t : Fin (ℓ + 1), η t * (u s * α s ^ (k + (t : ℕ) + (j : ℕ))) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [pow_add]
        ring
      rw [vandermondeFirstUnitSol_apply]
      calc
        u s * ((1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (k + (t : ℕ))) *
            (α s ^ (j : ℕ) -
              (-1 : F) ^ (n - 1) * puncturedProd α s * starLPTGRSOmega α η (n - k - (j : ℕ))))
            = u s * α s ^ (j : ℕ) +
                u s * (∑ t : Fin (ℓ + 1), η t * α s ^ (k + (t : ℕ))) * α s ^ (j : ℕ) -
                starLPTGRSOmega α η (n - k - (j : ℕ)) *
                  ((-1 : F) ^ (n - 1) * u s * puncturedProd α s) -
                u s * (∑ t : Fin (ℓ + 1), η t * α s ^ (k + (t : ℕ))) *
                  ((-1 : F) ^ (n - 1) * puncturedProd α s *
                    starLPTGRSOmega α η (n - k - (j : ℕ))) := by ring
        _ = u s * α s ^ (j : ℕ) +
              (∑ t : Fin (ℓ + 1), u s * (η t * α s ^ (k + (t : ℕ))) * α s ^ (j : ℕ)) -
              starLPTGRSOmega α η (n - k - (j : ℕ)) *
                ((-1 : F) ^ (n - 1) * u s * puncturedProd α s) -
              ∑ t : Fin (ℓ + 1),
                u s * (η t * α s ^ (k + (t : ℕ))) *
                  ((-1 : F) ^ (n - 1) * puncturedProd α s *
                    starLPTGRSOmega α η (n - k - (j : ℕ))) := by
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        _ = u s * α s ^ (j : ℕ) +
              (∑ t : Fin (ℓ + 1), η t * (u s * α s ^ (k + (t : ℕ) + (j : ℕ)))) -
              starLPTGRSOmega α η (n - k - (j : ℕ)) *
                ((-1 : F) ^ (n - 1) * u s * puncturedProd α s) -
              ∑ t : Fin (ℓ + 1),
                η t * (starLPTGRSPhi α η (n - k - (j : ℕ)) *
                  (u s * α s ^ (k + (t : ℕ) - 1))) := by
              rw [hpow_sum, htwist_p]
    have hs1 :
        ∑ s : Fin n, ∑ t : Fin (ℓ + 1), η t * (u s * α s ^ (k + (t : ℕ) + (j : ℕ))) =
          ∑ t : Fin (ℓ + 1), η t * ∑ s : Fin n, u s * α s ^ (k + (t : ℕ) + (j : ℕ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.mul_sum]
    have hs2 :
        ∑ s : Fin n,
            ∑ t : Fin (ℓ + 1),
              η t * (starLPTGRSPhi α η r * (u s * α s ^ (k + (t : ℕ) - 1))) =
          ∑ t : Fin (ℓ + 1),
            η t * (starLPTGRSPhi α η r * ∑ s : Fin n, u s * α s ^ (k + (t : ℕ) - 1)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, hs1, hs2]
  rw [hexp]
  have hj2 : (j : ℕ) + 2 ≤ n := by omega
  have h1 : ∑ s : Fin n, u s * α s ^ (j : ℕ) = 0 :=
    sum_nodalWeight_mul_pow_eq_zero hα hj2
  have h2 :
      ∑ t : Fin (ℓ + 1), η t * ∑ s : Fin n, u s * α s ^ (k + (t : ℕ) + (j : ℕ)) =
        starLPTGRSOmega α η r := by
    rw [starLPTGRSOmega_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [sum_nodalWeight_mul_pow hα (k + (t : ℕ) + (j : ℕ))]
    congr 2
    dsimp only [r]
    have hlt := j.2
    omega
  have h3 : ∑ s : Fin n, vandermondeFirstUnitSol α s = 1 :=
    sum_vandermondeFirstUnitSol hα
  have h4 :
      ∑ t : Fin (ℓ + 1),
          η t * (starLPTGRSPhi α η r * ∑ s : Fin n, u s * α s ^ (k + (t : ℕ) - 1)) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have ht_lt := t.2
    have hdeg : (k + (t : ℕ) - 1) + 2 ≤ n := by omega
    rw [sum_nodalWeight_mul_pow_eq_zero hα hdeg, mul_zero, mul_zero]
  rw [h1, h2, h3, h4, mul_one, zero_add, sub_self, sub_zero]

/-- **Generator / parity-check orthogonality**: when `α` is injective, `v` has all nonzero entries,
`1 ≤ k`, and `k + ℓ < n`, `starLPTGRSGenMatrix α v η k` and `starLPTGRSParityMatrix α v η k` satisfy
`starLPTGRSGenMatrix α v η k * (starLPTGRSParityMatrix α v η k)ᵀ = 0`. -/
theorem starLPTGRSGenMatrix_mul_transpose_starLPTGRSParityMatrix {n ℓ k : ℕ}
    {α v : Fin n → F} (hα : Function.Injective α) (hv : ∀ s, v s ≠ 0)
    (η : Fin (ℓ + 1) → F) (hk : 1 ≤ k) (hkℓ : k + ℓ < n) :
    starLPTGRSGenMatrix α v η k * (starLPTGRSParityMatrix α v η k)ᵀ = 0 := by
  let u : Fin n → F := fun s ↦ ∏ m ∈ Finset.univ.erase s, (α s - α m)⁻¹
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [Matrix.transpose_apply]
  by_cases hj : (j : ℕ) + (ℓ + 1) < n - k
  · by_cases hi : (i : ℕ) = 0
    · have hcongr :
          ∑ s : Fin n,
              starLPTGRSGenMatrix α v η k i s * starLPTGRSParityMatrix α v η k j s =
            (∑ s : Fin n, u s * α s ^ (j : ℕ)) +
              ∑ t : Fin (ℓ + 1), η t * ∑ s : Fin n, u s * α s ^ (k + (t : ℕ) + (j : ℕ)) := by
        have hterm : ∀ s : Fin n,
            starLPTGRSGenMatrix α v η k i s * starLPTGRSParityMatrix α v η k j s =
              u s * α s ^ (j : ℕ) +
                ∑ t : Fin (ℓ + 1), η t * (u s * α s ^ (k + (t : ℕ) + (j : ℕ))) := by
          intro s
          rw [starLPTGRSGenMatrix_apply_zero α v η hi s,
            starLPTGRSParityMatrix_apply_of_lt α v η hj s,
            mul_nodalWeight_div_cancel hv u s, add_mul, one_mul, mul_add, Finset.sum_mul,
            Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [pow_add]
          ring
        rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← Finset.mul_sum]
      rw [hcongr, sum_nodalWeight_mul_pow_eq_zero hα (by omega), zero_add]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have ht_lt := t.2
      rw [sum_nodalWeight_mul_pow_eq_zero hα (by omega), mul_zero]
    · have hcongr :
          ∑ s : Fin n,
              starLPTGRSGenMatrix α v η k i s * starLPTGRSParityMatrix α v η k j s =
            ∑ s : Fin n, u s * α s ^ ((i : ℕ) + (j : ℕ)) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [starLPTGRSGenMatrix_apply_ne_zero α v η hi s,
          starLPTGRSParityMatrix_apply_of_lt α v η hj s,
          mul_nodalWeight_div_cancel hv u s, ← pow_add]
      rw [hcongr]
      have hi_lt := i.2
      exact sum_nodalWeight_mul_pow_eq_zero hα (by omega)
  · have hj' : n - k ≤ (j : ℕ) + (ℓ + 1) := Nat.le_of_not_lt hj
    by_cases hi : (i : ℕ) = 0
    · have hcongr :
          ∑ s : Fin n,
              starLPTGRSGenMatrix α v η k i s * starLPTGRSParityMatrix α v η k j s =
            ∑ s : Fin n,
              (v s * (1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (k + (t : ℕ)))) *
                starLPTGRSParityMatrix α v η k j s := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [starLPTGRSGenMatrix_apply_zero α v η hi s]
      rw [hcongr]
      exact sum_row_zero_mul_parity_of_le hα hv η hk hkℓ hj'
    · let r : ℕ := n - k - (j : ℕ)
      have hcongr :
          ∑ s : Fin n,
              starLPTGRSGenMatrix α v η k i s * starLPTGRSParityMatrix α v η k j s =
            (∑ s : Fin n, u s * α s ^ ((i : ℕ) + (j : ℕ))) -
              starLPTGRSPhi α η r * ∑ s : Fin n, u s * α s ^ ((i : ℕ) - 1) := by
        have hterm : ∀ s : Fin n,
            starLPTGRSGenMatrix α v η k i s * starLPTGRSParityMatrix α v η k j s =
              u s * α s ^ ((i : ℕ) + (j : ℕ)) -
                starLPTGRSPhi α η r * (u s * α s ^ ((i : ℕ) - 1)) := by
          intro s
          rw [starLPTGRSGenMatrix_apply_ne_zero α v η hi s,
            starLPTGRSParityMatrix_apply_of_le α v η hj' s,
            mul_nodalWeight_div_cancel hv u s]
          dsimp only [r]
          have hi1 : (i : ℕ) - 1 + 1 = (i : ℕ) :=
            Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)
          have hpow_i : α s ^ (i : ℕ) = α s ^ ((i : ℕ) - 1) * α s := by
            rw [← pow_succ, hi1]
          calc
            u s * (α s ^ (i : ℕ) *
                (α s ^ (j : ℕ) -
                  (-1 : F) ^ (n - 1) * puncturedProd α s *
                    starLPTGRSOmega α η (n - k - (j : ℕ))))
                = u s * (α s ^ (i : ℕ) * α s ^ (j : ℕ)) -
                    u s * (α s ^ (i : ℕ) * ((-1 : F) ^ (n - 1) * puncturedProd α s *
                      starLPTGRSOmega α η (n - k - (j : ℕ)))) := by ring
            _ = u s * α s ^ ((i : ℕ) + (j : ℕ)) -
                  u s * ((α s ^ ((i : ℕ) - 1) * α s) * ((-1 : F) ^ (n - 1) * puncturedProd α s *
                    starLPTGRSOmega α η (n - k - (j : ℕ)))) := by
                  rw [← pow_add, hpow_i]
            _ = u s * α s ^ ((i : ℕ) + (j : ℕ)) -
                  (α s * ((-1 : F) ^ (n - 1) * puncturedProd α s *
                    starLPTGRSOmega α η (n - k - (j : ℕ)))) * (u s * α s ^ ((i : ℕ) - 1)) := by ring
            _ = u s * α s ^ ((i : ℕ) + (j : ℕ)) -
                  starLPTGRSPhi α η (n - k - (j : ℕ)) * (u s * α s ^ ((i : ℕ) - 1)) := by
                  rw [mul_puncturedProd_starLPTGRSOmega]
        rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hcongr]
      have hi_lt := i.2
      have hj_lt := j.2
      rw [sum_nodalWeight_mul_pow_eq_zero hα (by omega),
        sum_nodalWeight_mul_pow_eq_zero hα (by omega), mul_zero, sub_zero]

/-- When `α` is injective, `v` has all nonzero entries, `1 ≤ k`, and `k + ℓ < n`, the kernel code
checked by `starLPTGRSParityMatrix α v η k` equals `starLPTGRSCode α v η k`. -/
theorem checkedBy_starLPTGRSParityMatrix {n ℓ k : ℕ} {α v : Fin n → F}
    (hα : Function.Injective α) (hv : ∀ s, v s ≠ 0) (η : Fin (ℓ + 1) → F)
    (hk : 1 ≤ k) (hkℓ : k + ℓ < n) :
    (starLPTGRSParityMatrix α v η k).checkedBy = starLPTGRSCode α v η k := by
  have hHG : starLPTGRSParityMatrix α v η k * (starLPTGRSGenMatrix α v η k)ᵀ = 0 := by
    have hGH :=
      congr_arg Matrix.transpose
        (starLPTGRSGenMatrix_mul_transpose_starLPTGRSParityMatrix hα hv η hk hkℓ)
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using hGH
  have hle : starLPTGRSCode α v η k ≤ (starLPTGRSParityMatrix α v η k).checkedBy := by
    rw [← generatedBy_starLPTGRSGenMatrix α v η k]
    exact Matrix.generatedBy_le_checkedBy_iff.mpr hHG
  have hdim :
      finrank F (starLPTGRSCode α v η k) =
        finrank F (starLPTGRSParityMatrix α v η k).checkedBy := by
    rw [finrank_starLPTGRSCode hα hv η hkℓ, Matrix.finrank_checkedBy, Fintype.card_fin,
      rank_starLPTGRSParityMatrix hα hv η hk hkℓ]
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm

/-- When `α` is injective, `v` has all nonzero entries, `1 ≤ k`, and `k + ℓ < n`,
`starLPTGRSParityMatrix α v η k` is a parity-check matrix for `starLPTGRSCode α v η k`. -/
theorem isParityCheckMatrix_starLPTGRSParityMatrix {n ℓ k : ℕ} {α v : Fin n → F}
    (hα : Function.Injective α) (hv : ∀ s, v s ≠ 0) (η : Fin (ℓ + 1) → F)
    (hk : 1 ≤ k) (hkℓ : k + ℓ < n) :
    (starLPTGRSCode α v η k).IsParityCheckMatrix (starLPTGRSParityMatrix α v η k) := by
  rw [LinearCode.isParityCheckMatrix_def, checkedBy_starLPTGRSParityMatrix hα hv η hk hkℓ]

/-- When `α` is injective, `v` has all nonzero entries, `1 ≤ k`, and `k + ℓ < n`, the Euclidean dual
of `starLPTGRSCode α v η k` is generated by the rows of `starLPTGRSParityMatrix α v η k`. -/
theorem euclideanDual_starLPTGRSCode {n ℓ k : ℕ} {α v : Fin n → F}
    (hα : Function.Injective α) (hv : ∀ s, v s ≠ 0) (η : Fin (ℓ + 1) → F)
    (hk : 1 ≤ k) (hkℓ : k + ℓ < n) :
    (starLPTGRSCode α v η k).euclideanDual = (starLPTGRSParityMatrix α v η k).generatedBy := by
  rw [← checkedBy_starLPTGRSParityMatrix hα hv η hk hkℓ,
    Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]

/-- When `α` is injective, `v` has all nonzero entries, `1 ≤ k`, and `k + ℓ < n`,
`starLPTGRSParityMatrix α v η k` is a generator matrix for `(starLPTGRSCode α v η k).euclideanDual`.
-/
theorem isGeneratorMatrix_euclideanDual_starLPTGRSParityMatrix {n ℓ k : ℕ} {α v : Fin n → F}
    (hα : Function.Injective α) (hv : ∀ s, v s ≠ 0) (η : Fin (ℓ + 1) → F)
    (hk : 1 ≤ k) (hkℓ : k + ℓ < n) :
    LinearCode.IsGeneratorMatrix (starLPTGRSCode α v η k).euclideanDual
      (starLPTGRSParityMatrix α v η k) :=
  LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual.mp
    (isParityCheckMatrix_starLPTGRSParityMatrix hα hv η hk hkℓ)

end OrthogonalityAndDual

/-! ### 3. Twist-Length Specializations of `starLPTGRSOmega` -/

section OmegaSpecializations

variable {F : Type*} [Field F]

/-- At the top index `r = ℓ + 1`, `starLPTGRSOmega α η (ℓ + 1)` equals the top twist coefficient
`η (Fin.last ℓ)`. -/
theorem starLPTGRSOmega_add_one {n ℓ : ℕ} (α : Fin n → F) (η : Fin (ℓ + 1) → F) :
    starLPTGRSOmega α η (ℓ + 1) = η (Fin.last ℓ) := by
  rw [starLPTGRSOmega_apply, Finset.sum_eq_single (Fin.last ℓ)]
  · simp [Fin.val_last]
  · intro t _ ht
    have hlt : (t : ℕ) < ℓ := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ t.2) (fun h ↦ ht (Fin.ext h))
    have hneg : ((t : ℤ) + 1 - ((ℓ + 1 : ℕ) : ℤ)) < 0 := by omega
    rw [completeSymmPoly_of_neg α hneg, mul_zero]
  · intro h_abs
    exact (h_abs (Finset.mem_univ (Fin.last ℓ))).elim

/-- For twist length `ℓ = 0` (`η : Fin 1 → F`), `starLPTGRSOmega α η 1 = η 0`. -/
theorem starLPTGRSOmega_zero_one {n : ℕ} (α : Fin n → F) (η : Fin 1 → F) :
    starLPTGRSOmega α η 1 = η 0 :=
  starLPTGRSOmega_add_one (ℓ := 0) α η

/-- For twist length `ℓ = 1` (`η : Fin 2 → F`),
`starLPTGRSOmega α η 1 = η 0 + η 1 * ∑ s : Fin n, α s`. -/
theorem starLPTGRSOmega_one_one {n : ℕ} (α : Fin n → F) (η : Fin 2 → F) :
    starLPTGRSOmega α η 1 = η 0 + η 1 * ∑ s : Fin n, α s := by
  rw [starLPTGRSOmega_apply, Fin.sum_univ_two]
  simp

/-- For twist length `ℓ = 1` (`η : Fin 2 → F`), `starLPTGRSOmega α η 2 = η 1`. -/
theorem starLPTGRSOmega_one_two {n : ℕ} (α : Fin n → F) (η : Fin 2 → F) :
    starLPTGRSOmega α η 2 = η 1 :=
  starLPTGRSOmega_add_one (ℓ := 1) α η

/-- For twist length `ℓ = 2` (`η : Fin 3 → F`),
`starLPTGRSOmega α η 1 = η 0 + η 1 * (∑ s : Fin n, α s) + η 2 * completeSymmPoly α 2`. -/
theorem starLPTGRSOmega_two_one {n : ℕ} (α : Fin n → F) (η : Fin 3 → F) :
    starLPTGRSOmega α η 1 = η 0 + η 1 * (∑ s : Fin n, α s) + η 2 * completeSymmPoly α 2 := by
  rw [starLPTGRSOmega_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, Nat.cast_one, sub_self,
    completeSymmPoly_zero, mul_one, Fin.val_one, add_sub_cancel_right, completeSymmPoly_one,
    Fin.val_two]
  norm_num

/-- For twist length `ℓ = 2` (`η : Fin 3 → F`),
`starLPTGRSOmega α η 2 = η 1 + η 2 * ∑ s : Fin n, α s`. -/
theorem starLPTGRSOmega_two_two {n : ℕ} (α : Fin n → F) (η : Fin 3 → F) :
    starLPTGRSOmega α η 2 = η 1 + η 2 * ∑ s : Fin n, α s := by
  rw [starLPTGRSOmega_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, Nat.cast_ofNat, Fin.val_one, Nat.cast_one,
    Fin.val_two]
  have hneg : ((1 : ℤ) - 2) < 0 := by omega
  have h0 : ((1 : ℤ) + 1 - 2) = 0 := by omega
  have h1 : ((2 : ℤ) + 1 - 2) = 1 := by omega
  rw [completeSymmPoly_of_neg α hneg, mul_zero, zero_add, h0, h1, completeSymmPoly_zero, mul_one,
    completeSymmPoly_one]

/-- For twist length `ℓ = 2` (`η : Fin 3 → F`), `starLPTGRSOmega α η 3 = η 2`. -/
theorem starLPTGRSOmega_two_three {n : ℕ} (α : Fin n → F) (η : Fin 3 → F) :
    starLPTGRSOmega α η 3 = η 2 :=
  starLPTGRSOmega_add_one (ℓ := 2) α η

/-- For twist length `ℓ = 2` (`η : Fin 3 → F`) with `η 1 = 0`,
`starLPTGRSOmega α η 1 = η 0 + η 2 * completeSymmPoly α 2`. -/
theorem starLPTGRSOmega_two_one_of_apply_one_eq_zero {n : ℕ} (α : Fin n → F)
    {η : Fin 3 → F} (hη1 : η 1 = 0) :
    starLPTGRSOmega α η 1 = η 0 + η 2 * completeSymmPoly α 2 := by
  rw [starLPTGRSOmega_two_one, hη1, zero_mul, add_zero]

/-- For twist length `ℓ = 2` (`η : Fin 3 → F`) with `η 1 = 0`,
`starLPTGRSOmega α η 2 = η 2 * ∑ s : Fin n, α s`. -/
theorem starLPTGRSOmega_two_two_of_apply_one_eq_zero {n : ℕ} (α : Fin n → F)
    {η : Fin 3 → F} (hη1 : η 1 = 0) :
    starLPTGRSOmega α η 2 = η 2 * ∑ s : Fin n, α s := by
  rw [starLPTGRSOmega_two_two, hη1, zero_add]

/-- Remark 3.1 (`\label{*LPTGRSparitymatrix}` specialization for `ℓ = 0`, `η : Fin 1 → F`):
explicit entry formula for `starLPTGRSParityMatrix α v η k j s`, where the last row
(`j + 1 = n - k`) has twist term `- (-1) ^ (n - 1) * puncturedProd α s * η 0`. -/
theorem starLPTGRSParityMatrix_ell_zero_apply {n : ℕ} (α v : Fin n → F) (η : Fin 1 → F)
    (k : ℕ) (j : Fin (n - k)) (s : Fin n) :
    starLPTGRSParityMatrix α v η k j s =
      ((∏ m ∈ Finset.univ.erase s, (α s - α m)⁻¹) / v s) *
        if (j : ℕ) + 1 < n - k then
          α s ^ (j : ℕ)
        else
          α s ^ (j : ℕ) - (-1 : F) ^ (n - 1) * puncturedProd α s * η 0 := by
  split_ifs with hj
  · rw [starLPTGRSParityMatrix_apply_of_lt α v η hj s]
  · have hj_le : n - k ≤ (j : ℕ) + (0 + 1) := by omega
    have hr : n - k - (j : ℕ) = 1 := by have := j.2; omega
    rw [starLPTGRSParityMatrix_apply_of_le α v η hj_le s, hr, starLPTGRSOmega_zero_one]

/-- Remark 3.1 (`\label{*LPTGRSparitymatrix}` specialization for `ℓ = 1`, `η : Fin 2 → F`):
explicit entry formula for `starLPTGRSParityMatrix α v η k j s`, where row `j + 2 = n - k` uses
`starLPTGRSOmega α η 2 = η 1` and row `j + 1 = n - k` uses
`starLPTGRSOmega α η 1 = η 0 + η 1 * ∑ m, α m`. -/
theorem starLPTGRSParityMatrix_ell_one_apply {n : ℕ} (α v : Fin n → F) (η : Fin 2 → F)
    (k : ℕ) (j : Fin (n - k)) (s : Fin n) :
    starLPTGRSParityMatrix α v η k j s =
      ((∏ m ∈ Finset.univ.erase s, (α s - α m)⁻¹) / v s) *
        if (j : ℕ) + 2 < n - k then
          α s ^ (j : ℕ)
        else if (j : ℕ) + 2 = n - k then
          α s ^ (j : ℕ) - (-1 : F) ^ (n - 1) * puncturedProd α s * η 1
        else
          α s ^ (j : ℕ) -
            (-1 : F) ^ (n - 1) * puncturedProd α s * (η 0 + η 1 * ∑ m : Fin n, α m) := by
  split_ifs with hj2 hj_eq
  · rw [starLPTGRSParityMatrix_apply_of_lt α v η hj2 s]
  · have hj_le : n - k ≤ (j : ℕ) + (1 + 1) := by omega
    have hr : n - k - (j : ℕ) = 2 := by omega
    rw [starLPTGRSParityMatrix_apply_of_le α v η hj_le s, hr, starLPTGRSOmega_one_two]
  · have hj_le : n - k ≤ (j : ℕ) + (1 + 1) := by omega
    have hr : n - k - (j : ℕ) = 1 := by have := j.2; omega
    rw [starLPTGRSParityMatrix_apply_of_le α v η hj_le s, hr, starLPTGRSOmega_one_one]

/-- Remark 3.1 (`\label{*LPTGRSparitymatrix}` specialization for `ℓ = 2`, `η : Fin 3 → F` with
`η 1 = 0`): explicit entry formula for `starLPTGRSParityMatrix α v η k j s` across the untwisted
rows and the final three twist-corrected rows (`r = 3, 2, 1`). -/
theorem starLPTGRSParityMatrix_ell_two_apply_of_apply_one_eq_zero {n : ℕ} (α v : Fin n → F)
    {η : Fin 3 → F} (hη1 : η 1 = 0) (k : ℕ) (j : Fin (n - k)) (s : Fin n) :
    starLPTGRSParityMatrix α v η k j s =
      ((∏ m ∈ Finset.univ.erase s, (α s - α m)⁻¹) / v s) *
        if (j : ℕ) + 3 < n - k then
          α s ^ (j : ℕ)
        else if (j : ℕ) + 3 = n - k then
          α s ^ (j : ℕ) - (-1 : F) ^ (n - 1) * puncturedProd α s * η 2
        else if (j : ℕ) + 2 = n - k then
          α s ^ (j : ℕ) - (-1 : F) ^ (n - 1) * puncturedProd α s * (η 2 * ∑ m : Fin n, α m)
        else
          α s ^ (j : ℕ) -
            (-1 : F) ^ (n - 1) * puncturedProd α s * (η 0 + η 2 * completeSymmPoly α 2) := by
  split_ifs with hj3 hj_eq3 hj_eq2
  · rw [starLPTGRSParityMatrix_apply_of_lt α v η hj3 s]
  · have hj_le : n - k ≤ (j : ℕ) + (2 + 1) := by omega
    have hr : n - k - (j : ℕ) = 3 := by omega
    rw [starLPTGRSParityMatrix_apply_of_le α v η hj_le s, hr, starLPTGRSOmega_two_three]
  · have hj_le : n - k ≤ (j : ℕ) + (2 + 1) := by omega
    have hr : n - k - (j : ℕ) = 2 := by omega
    rw [starLPTGRSParityMatrix_apply_of_le α v η hj_le s, hr,
      starLPTGRSOmega_two_two_of_apply_one_eq_zero α hη1]
  · have hj_le : n - k ≤ (j : ℕ) + (2 + 1) := by omega
    have hr : n - k - (j : ℕ) = 1 := by have := j.2; omega
    rw [starLPTGRSParityMatrix_apply_of_le α v η hj_le s, hr,
      starLPTGRSOmega_two_one_of_apply_one_eq_zero α hη1]

end OmegaSpecializations

end Papers.arxiv_2509_14878
