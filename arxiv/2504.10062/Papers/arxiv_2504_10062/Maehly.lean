module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Jawecki, "Computing the unitary best
   approximant to the exponential function", arXiv:2504.10062, https://arxiv.org/abs/2504.10062.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Papers.arxiv_2504_10062.BrasilNodes

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Section 4.1–4.2: Maehly's Method, Dunham–Schechter Formula, and AAA-Lawson

This module formalizes Subsections 4.1.5–4.1.6 and 4.2 of Tobias Jawecki, *"Computing the unitary
best approximant to the exponential function"* (`arXiv:2504.10062`), including:

* Maehly's second method (`(4.4)`–`(4.5)`): matrix `maehlyMatrix`, logarithmic RHS `maehlyRhsLog`,
  and bilinear-transformed RHS `maehlyRhsBilinear`.
* Dunham–Schechter `O(n²)` direct formula (`(4.7)`–`(4.8)`): exact solution of the augmented
  Maehly linear system, invertibility of `maehlyMatrix`, equivalence between `(4.5a)` and `(4.8a)`,
  and preservation of mirror symmetry around zero (`L792`).
* Recommended hybrid node-correction rule (`subsec:bestalgorithm`) and its symmetry preservation.
* AAA-Lawson a posteriori error sandwich (`subsec:alglawson`, `L808`).

## Source correspondence

`manuscript.tex`:
* Eqs. `\label{eq:Ma63correctionxsym}`–`\label{eq:Ma63correctionbj2x}` (`(4.4)`–`(4.8)`):
  `Papers.arxiv_2504_10062.maehlyMatrix`, `Papers.arxiv_2504_10062.maehlyRhsLog`,
  `Papers.arxiv_2504_10062.maehlyRhsBilinear`,
  `Papers.arxiv_2504_10062.dunhamSchechterDelta`,
  `Papers.arxiv_2504_10062.geomMeanEps`,
  `Papers.arxiv_2504_10062.dunhamSchechterLogB`,
  `Papers.arxiv_2504_10062.dunhamSchechterBilinearB`,
  `Papers.arxiv_2504_10062.dunhamSchechter_solves_augmented`,
  `Papers.arxiv_2504_10062.maehlyMatrix_mulVec_dunhamSchechter`,
  `Papers.arxiv_2504_10062.isUnit_det_maehlyMatrix`,
  `Papers.arxiv_2504_10062.dunhamSchechter_eq_maehly_solve`,
  `Papers.arxiv_2504_10062.dunhamSchechter_sym`,
  `Papers.arxiv_2504_10062.dunhamSchechterB_sym`.
* Subsections `\label{subsec:bestalgorithm}` & `\label{subsec:alglawson}`:
  `Papers.arxiv_2504_10062.recommendedNodeCorrection`,
  `Papers.arxiv_2504_10062.recommendedNodeCorrection_sym`,
  `Papers.arxiv_2504_10062.aaaLawson_interp_errsandwich`.

## Formalization Notes

None in these subsections.
-/

public section

namespace Papers.arxiv_2504_10062

open scoped Polynomial Real Matrix

/-! ### Maehly's Method (`(4.4)`–`(4.5)`) and Dunham–Schechter Formula (`(4.7)`–`(4.8)`) -/

/-- Maehly linear-system matrix `M_{jk} = (η_0 - η_{j+1}) / ((η_{j+1} - x_k)(η_0 - x_k))` from
Equation `(4.4)` (`j, k : Fin (2n + 1)`). -/
noncomputable def maehlyMatrix (n : ℕ) (x : Fin (2 * n + 1) → ℝ)
    (η : Fin (2 * n + 2) → ℝ) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ :=
  fun j k ↦ (η 0 - η j.succ) / ((η j.succ - x k) * (η 0 - x k))

/-- Logarithmic right-hand side `b_j = log (ε_{j+1} / ε_0)` for Maehly's system (`(4.5a)`). -/
noncomputable def maehlyRhsLog (n : ℕ) (ε : Fin (2 * n + 2) → ℝ) (j : Fin (2 * n + 1)) : ℝ :=
  Real.log (ε j.succ / ε 0)

/-- Bilinear-transformed right-hand side `b_j = 2 (ε_{j+1} - ε_0) / (ε_{j+1} + ε_0)` for
Maehly's system (`(4.5b)`). -/
noncomputable def maehlyRhsBilinear (n : ℕ) (ε : Fin (2 * n + 2) → ℝ) (j : Fin (2 * n + 1)) : ℝ :=
  2 * (ε j.succ - ε 0) / (ε j.succ + ε 0)

/-- Dunham–Schechter `O(n²)` direct formula (`(4.7)`) for node correction `δx_j` given arbitrary
`2n + 2` vector `b`. -/
noncomputable def dunhamSchechterDelta (n : ℕ) (x : Fin (2 * n + 1) → ℝ)
    (η : Fin (2 * n + 2) → ℝ) (b : Fin (2 * n + 2) → ℝ) (j : Fin (2 * n + 1)) : ℝ :=
  ((∏ k : Fin (2 * n + 2), (x j - η k)) / (∏ k ∈ Finset.univ.erase j, (x j - x k))) *
    ∑ ℓ : Fin (2 * n + 2), (b ℓ / (x j - η ℓ)) *
      ((∏ k : Fin (2 * n + 1), (η ℓ - x k)) / (∏ k ∈ Finset.univ.erase ℓ, (η ℓ - η k)))

/-- Geometric mean `ε̄ = (∏_{j=0}^{2n+1} ε_j)^{1 / (2n + 2)}` used in `(4.8a)`–`(4.8b)`. -/
noncomputable def geomMeanEps (n : ℕ) (ε : Fin (2 * n + 2) → ℝ) : ℝ :=
  (∏ j : Fin (2 * n + 2), ε j) ^ ((1 : ℝ) / (2 * n + 2 : ℝ))

/-- Right-hand side `b_ℓ = log (ε_ℓ / ε̄)` for `(4.8a)`. -/
noncomputable def dunhamSchechterLogB (n : ℕ) (ε : Fin (2 * n + 2) → ℝ)
    (ℓ : Fin (2 * n + 2)) : ℝ :=
  Real.log (ε ℓ / geomMeanEps n ε)

/-- Bilinear right-hand side `b_ℓ = 2 (ε_ℓ - ε̄) / (ε_ℓ + ε̄)` for `(4.8b)`. -/
noncomputable def dunhamSchechterBilinearB (n : ℕ) (ε : Fin (2 * n + 2) → ℝ)
    (ℓ : Fin (2 * n + 2)) : ℝ :=
  2 * (ε ℓ - geomMeanEps n ε) / (ε ℓ + geomMeanEps n ε)

private lemma eval_lagrange_basis_eq {m : ℕ} {η : Fin (m + 1) → ℝ}
    (hη_inj : Function.Injective η) (ℓ : Fin (m + 1)) {t : ℝ} (ht : t ≠ η ℓ) :
    (Lagrange.basis Finset.univ η ℓ).eval t =
      (∏ k : Fin (m + 1), (t - η k)) / ((t - η ℓ) * ∏ k ∈ Finset.univ.erase ℓ, (η ℓ - η k)) := by
  have hdiv : ∀ k ∈ Finset.univ.erase ℓ,
      (Lagrange.basisDivisor (η ℓ) (η k)).eval t = (t - η k) / (η ℓ - η k) := fun k hk ↦ by
    rw [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, div_eq_inv_mul]
  rw [Lagrange.basis, Polynomial.eval_prod, Finset.prod_congr rfl hdiv, Finset.prod_div_distrib,
    ← Finset.mul_prod_erase (Finset.univ : Finset (Fin (m + 1))) (fun k ↦ t - η k)
      (Finset.mem_univ ℓ)]
  have hden : ∏ k ∈ Finset.univ.erase ℓ, (η ℓ - η k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦
      sub_ne_zero.mpr (hη_inj.ne (Finset.ne_of_mem_erase hk).symm)
  field_simp [ht, hden]

/-- **Augmented Maehly linear system identity**: whenever `x` and `η` are separately injective and
mutually disjoint, `δx = dunhamSchechterDelta n x η b` satisfies
`c + ∑_{k=0}^{2n} δx_k / (η_ℓ - x_k) = b_ℓ` for all `ℓ : Fin (2n + 2)` with a constant `c : ℝ`
independent of `ℓ`. -/
theorem dunhamSchechter_solves_augmented {n : ℕ} {x : Fin (2 * n + 1) → ℝ}
    {η : Fin (2 * n + 2) → ℝ} (hx_inj : Function.Injective x)
    (hη_inj : Function.Injective η) (hdisj : ∀ j ℓ, x j ≠ η ℓ)
    (b : Fin (2 * n + 2) → ℝ) :
    ∃ c : ℝ, ∀ ℓ : Fin (2 * n + 2),
      c + ∑ k : Fin (2 * n + 1), dunhamSchechterDelta n x η b k / (η ℓ - x k) = b ℓ := by
  classical
  let Px : ℝ[X] := ∏ k : Fin (2 * n + 1), (Polynomial.X - Polynomial.C (x k))
  let L : ℝ[X] := Lagrange.interpolate Finset.univ η (fun ℓ ↦ b ℓ * Px.eval (η ℓ))
  have hPx_monic : Px.Monic := Polynomial.monic_prod_X_sub_C x Finset.univ
  have hPx_deg : Px.natDegree = 2 * n + 1 := by
    have hprod :
        Px.natDegree = ∑ k : Fin (2 * n + 1), (Polynomial.X - Polynomial.C (x k)).natDegree :=
      Polynomial.natDegree_prod Finset.univ (fun k ↦ Polynomial.X - Polynomial.C (x k))
        (fun k _ ↦ Polynomial.X_sub_C_ne_zero (x k))
    rw [hprod]
    simp
  have hPx_eval_x : ∀ j : Fin (2 * n + 1), Px.eval (x j) = 0 := fun j ↦ by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hPx_eval_η_ne : ∀ ℓ : Fin (2 * n + 2), Px.eval (η ℓ) ≠ 0 := fun ℓ ↦ by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    exact (hdisj k ℓ).symm
  have hL_deg_lt : L.degree < ((2 * n + 2 : ℕ) : WithBot ℕ) := by
    have hlt := Lagrange.degree_interpolate_lt
      (s := (Finset.univ : Finset (Fin (2 * n + 2))))
      (fun ℓ ↦ b ℓ * Px.eval (η ℓ)) (fun _ _ _ _ h ↦ hη_inj h)
    simpa only [Finset.card_univ, Fintype.card_fin] using hlt
  have hL_natDeg : L.natDegree ≤ 2 * n + 1 := by
    by_cases hL0 : L = 0
    · simp [hL0]
    · rw [Polynomial.degree_eq_natDegree hL0] at hL_deg_lt
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hL_deg_lt)
  let c : ℝ := L.coeff (2 * n + 1)
  let R : ℝ[X] := L - Polynomial.C c * Px
  have hR_deg : R.degree < ((2 * n + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases eq_or_lt_of_le hm with rfl | hgt
    · rw [show Px.coeff (2 * n + 1) = Px.leadingCoeff by rw [← hPx_deg]; rfl,
        hPx_monic.leadingCoeff, mul_one, sub_self]
    · have h1 : L.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hL_natDeg.trans_lt hgt)
      have h2 : Px.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hPx_deg ▸ hgt)
      rw [h1, h2, mul_zero, sub_zero]
  let δx := dunhamSchechterDelta n x η b
  let S : ℝ[X] := ∑ k : Fin (2 * n + 1),
    Polynomial.C (δx k) * ∏ m ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (x m))
  have hS_deg : S.degree < ((2 * n + 1 : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe (2 * n + 1))).mpr fun k _ ↦ by
      have hmul_deg : (Polynomial.C (δx k) *
          ∏ m ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (x m))).degree ≤
          ((2 * n : ℕ) : WithBot ℕ) := by
        refine (Polynomial.degree_mul_le _ _).trans ?_
        have hC : (Polynomial.C (δx k)).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
        have hP : (∏ m ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (x m))).degree ≤
            ((2 * n : ℕ) : WithBot ℕ) := by
          refine (Polynomial.degree_prod_le _ _).trans ?_
          simp only [Polynomial.degree_X_sub_C, Finset.sum_const, Finset.card_erase_of_mem
            (Finset.mem_univ k), Finset.card_fin, nsmul_eq_mul, mul_one]
          norm_cast
        simpa using add_le_add hC hP
      exact hmul_deg.trans_lt
        (show (WithBot.some (2 * n) : WithBot ℕ) < WithBot.some (2 * n + 1) from
          WithBot.coe_lt_coe.mpr (by omega))
  have hL_eval_x : ∀ j : Fin (2 * n + 1),
      L.eval (x j) = δx j * ∏ k ∈ Finset.univ.erase j, (x j - x k) := fun j ↦ by
    dsimp [L]
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    have hterm : ∀ ℓ : Fin (2 * n + 2),
        (Polynomial.C (b ℓ * Px.eval (η ℓ)) * Lagrange.basis Finset.univ η ℓ).eval (x j) =
          (∏ k : Fin (2 * n + 2), (x j - η k)) * ((b ℓ / (x j - η ℓ)) *
            ((∏ k : Fin (2 * n + 1), (η ℓ - x k)) /
              (∏ k ∈ Finset.univ.erase ℓ, (η ℓ - η k)))) := fun ℓ ↦ by
      rw [Polynomial.eval_mul, Polynomial.eval_C,
        eval_lagrange_basis_eq hη_inj ℓ (hdisj j ℓ)]
      have hPx_prod : Px.eval (η ℓ) = ∏ k : Fin (2 * n + 1), (η ℓ - x k) := by
        simp [Px, Polynomial.eval_prod]
      have hxjη : x j - η ℓ ≠ 0 := sub_ne_zero.mpr (hdisj j ℓ)
      have hη_den : ∏ k ∈ Finset.univ.erase ℓ, (η ℓ - η k) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k hk ↦
          sub_ne_zero.mpr (hη_inj.ne (Finset.ne_of_mem_erase hk).symm)
      rw [hPx_prod]
      field_simp [hxjη, hη_den]
    rw [Finset.sum_congr rfl (fun ℓ _ ↦ hterm ℓ), ← Finset.mul_sum]
    have hx_den : ∏ k ∈ Finset.univ.erase j, (x j - x k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk ↦
        sub_ne_zero.mpr (hx_inj.ne (Finset.ne_of_mem_erase hk).symm)
    dsimp [δx, dunhamSchechterDelta]
    field_simp [hx_den]
  have hRS_eval : ∀ j ∈ (Finset.univ : Finset (Fin (2 * n + 1))),
      R.eval (x j) = S.eval (x j) := fun j _ ↦ by
    have hR : R.eval (x j) = L.eval (x j) := by
      simp [R, hPx_eval_x j]
    have hS : S.eval (x j) = δx j * ∏ m ∈ Finset.univ.erase j, (x j - x m) := by
      dsimp [S]
      rw [Polynomial.eval_finsetSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hother : ∑ k ∈ Finset.univ.erase j, (Polynomial.C (δx k) *
          ∏ m ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (x m))).eval (x j) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Polynomial.eval_mul, Polynomial.eval_prod,
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hk).symm,
            Finset.mem_univ j⟩) (by simp), mul_zero]
      rw [hother, add_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      simp
    rw [hR, hS, hL_eval_x j]
  have hRS_eq : R = S := Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ
    (hx_inj.injOn) (by simpa [Fintype.card_fin] using hR_deg)
    (by simpa [Fintype.card_fin] using hS_deg) hRS_eval
  refine ⟨c, fun ℓ ↦ ?_⟩
  have hev := congrArg (Polynomial.eval (η ℓ)) hRS_eq
  have hLη : L.eval (η ℓ) = b ℓ * Px.eval (η ℓ) :=
    Lagrange.eval_interpolate_at_node _ (hη_inj.injOn) (Finset.mem_univ ℓ)
  have hRη : R.eval (η ℓ) = (b ℓ - c) * Px.eval (η ℓ) := by
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hLη]
    ring
  have hSη : S.eval (η ℓ) = Px.eval (η ℓ) * ∑ k : Fin (2 * n + 1), δx k / (η ℓ - x k) := by
    rw [Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsplit : (η ℓ - x k) * ∏ m ∈ Finset.univ.erase k, (η ℓ - x m) = Px.eval (η ℓ) := by
      have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin (2 * n + 1)))
        (fun m ↦ η ℓ - x m) (Finset.mem_univ k)
      simpa [Px, Polynomial.eval_prod] using h1
    have hηx : η ℓ - x k ≠ 0 := sub_ne_zero.mpr (hdisj k ℓ).symm
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [← hsplit]
    field_simp [hηx]
  rw [hRη, hSη] at hev
  have hsum_eq : b ℓ - c = ∑ k : Fin (2 * n + 1), δx k / (η ℓ - x k) :=
    mul_right_cancel₀ (hPx_eval_η_ne ℓ) (by linear_combination hev)
  linarith

/-- **Matrix-vector identity for Maehly's system and Dunham–Schechter formula**: for any injective
`x`, injective `η` disjoint from `x`, and arbitrary `b : Fin (2n + 2) → ℝ`,
`M *ᵥ dunhamSchechterDelta n x η b = fun j ↦ b j.succ - b 0`. -/
theorem maehlyMatrix_mulVec_dunhamSchechter {n : ℕ} {x : Fin (2 * n + 1) → ℝ}
    {η : Fin (2 * n + 2) → ℝ} (hx_inj : Function.Injective x)
    (hη_inj : Function.Injective η) (hdisj : ∀ j ℓ, x j ≠ η ℓ)
    (b : Fin (2 * n + 2) → ℝ) :
    (maehlyMatrix n x η) *ᵥ dunhamSchechterDelta n x η b = fun j ↦ b j.succ - b 0 := by
  obtain ⟨c, hc⟩ := dunhamSchechter_solves_augmented hx_inj hη_inj hdisj b
  ext j
  rw [Matrix.mulVec, dotProduct]
  have hsub : (∑ k : Fin (2 * n + 1), dunhamSchechterDelta n x η b k / (η j.succ - x k)) -
      (∑ k : Fin (2 * n + 1), dunhamSchechterDelta n x η b k / (η 0 - x k)) =
      b j.succ - b 0 := by
    have h1 := hc j.succ
    have h0 := hc 0
    linarith
  rw [← hsub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : η j.succ - x k ≠ 0 := sub_ne_zero.mpr (hdisj k j.succ).symm
  have h0 : η 0 - x k ≠ 0 := sub_ne_zero.mpr (hdisj k 0).symm
  dsimp [maehlyMatrix]
  field_simp [h1, h0]
  ring

/-- **Invertibility of Maehly's matrix `M` (`(4.4)`)**: whenever `x` and `η` are separately
injective and disjoint (in particular, whenever `x` and `η` are strictly interlaced), `M.det` is a
unit (`M.det ≠ 0`). -/
theorem isUnit_det_maehlyMatrix {n : ℕ} {x : Fin (2 * n + 1) → ℝ}
    {η : Fin (2 * n + 2) → ℝ} (hx_inj : Function.Injective x)
    (hη_inj : Function.Injective η) (hdisj : ∀ j ℓ, x j ≠ η ℓ) :
    IsUnit (maehlyMatrix n x η).det := by
  let B : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ := fun k j ↦
    dunhamSchechterDelta n x η (fun ℓ ↦ if ℓ = j.succ then 1 else 0) k
  refine Matrix.isUnit_det_of_right_inverse (A := maehlyMatrix n x η) (B := B) ?_
  ext i j
  have hcol := maehlyMatrix_mulVec_dunhamSchechter hx_inj hη_inj hdisj
    (fun ℓ ↦ if ℓ = j.succ then (1 : ℝ) else 0)
  have hi := congrFun hcol i
  have hmul : ((maehlyMatrix n x η) * B) i j =
      ((maehlyMatrix n x η) *ᵥ fun k ↦ B k j) i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hmul, hi]
  have h0 : (0 : Fin (2 * n + 2)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  simp only [Matrix.one_apply, h0, ↓reduceIte, sub_zero, Fin.succ_inj]

/-- **Equivalence between Maehly `(4.5a)` and Dunham–Schechter `(4.7)`–`(4.8a)`**: for injective
`x`, injective `η` disjoint from `x` (such as any `IsInterpErrorMaxSetting`), and strictly positive
subinterval errors `ε_ℓ > 0`, `δx = dunhamSchechterDelta n x η (dunhamSchechterLogB n ε)` is the
unique solution to `M δx = maehlyRhsLog n ε`. -/
theorem dunhamSchechter_eq_maehly_solve {n : ℕ} {x : Fin (2 * n + 1) → ℝ}
    {η : Fin (2 * n + 2) → ℝ} {ε : Fin (2 * n + 2) → ℝ}
    (hx_inj : Function.Injective x) (hη_inj : Function.Injective η)
    (hdisj : ∀ j ℓ, x j ≠ η ℓ) (hε_pos : ∀ ℓ, 0 < ε ℓ) (δx : Fin (2 * n + 1) → ℝ) :
    (maehlyMatrix n x η) *ᵥ δx = maehlyRhsLog n ε ↔
      δx = dunhamSchechterDelta n x η (dunhamSchechterLogB n ε) := by
  have hmean_pos : 0 < geomMeanEps n ε :=
    Real.rpow_pos_of_pos (Finset.prod_pos fun ℓ _ ↦ hε_pos ℓ) _
  have hrhs : (fun j : Fin (2 * n + 1) ↦
      dunhamSchechterLogB n ε j.succ - dunhamSchechterLogB n ε 0) = maehlyRhsLog n ε := by
    ext j
    rw [dunhamSchechterLogB, dunhamSchechterLogB, maehlyRhsLog,
      Real.log_div (hε_pos j.succ).ne' hmean_pos.ne',
      Real.log_div (hε_pos 0).ne' hmean_pos.ne',
      Real.log_div (hε_pos j.succ).ne' (hε_pos 0).ne']
    ring
  have hsol : (maehlyMatrix n x η) *ᵥ dunhamSchechterDelta n x η (dunhamSchechterLogB n ε) =
      maehlyRhsLog n ε := by
    rw [maehlyMatrix_mulVec_dunhamSchechter hx_inj hη_inj hdisj, hrhs]
  have hdet : IsUnit (maehlyMatrix n x η).det :=
    isUnit_det_maehlyMatrix hx_inj hη_inj hdisj
  constructor
  · intro h
    have hmul := congrArg (fun v ↦ (maehlyMatrix n x η)⁻¹ *ᵥ v) (h.trans hsol.symm)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, Matrix.one_mulVec] at hmul
    exact hmul
  · rintro rfl
    exact hsol

/-- **Mirror symmetry preservation of Dunham–Schechter correction (`L792`)**: when
`x (Fin.rev j) = -x j`, `η (Fin.rev k) = -η k`, and `b (Fin.rev ℓ) = b ℓ`, the Dunham–Schechter
increment satisfies `δx (Fin.rev j) = -δx j` (so `x + δx` remains mirrored around zero). -/
theorem dunhamSchechter_sym {n : ℕ} {x : Fin (2 * n + 1) → ℝ}
    {η : Fin (2 * n + 2) → ℝ} {b : Fin (2 * n + 2) → ℝ}
    (hx_sym : ∀ j : Fin (2 * n + 1), x (Fin.rev j) = -x j)
    (hη_sym : ∀ k : Fin (2 * n + 2), η (Fin.rev k) = -η k)
    (hb_sym : ∀ ℓ : Fin (2 * n + 2), b (Fin.rev ℓ) = b ℓ)
    (j : Fin (2 * n + 1)) :
    dunhamSchechterDelta n x η b (Fin.rev j) = -dunhamSchechterDelta n x η b j := by
  have hnum_prod : ∏ k : Fin (2 * n + 2), (x (Fin.rev j) - η k) =
      ∏ k : Fin (2 * n + 2), (x j - η k) := by
    calc ∏ k : Fin (2 * n + 2), (x (Fin.rev j) - η k)
        = ∏ k : Fin (2 * n + 2), (x (Fin.rev j) - η (Fin.rev k)) :=
          (Equiv.prod_comp Fin.revPerm _).symm
      _ = ∏ k : Fin (2 * n + 2), (-(x j - η k)) :=
          Finset.prod_congr rfl fun k _ ↦ by rw [hx_sym j, hη_sym k]; ring
      _ = (-1 : ℝ) ^ (Finset.univ : Finset (Fin (2 * n + 2))).card *
            ∏ k : Fin (2 * n + 2), (x j - η k) := Finset.prod_neg _
      _ = (-1 : ℝ) ^ (2 * n + 2) * ∏ k : Fin (2 * n + 2), (x j - η k) := by
          rw [Finset.card_univ, Fintype.card_fin]
      _ = ∏ k : Fin (2 * n + 2), (x j - η k) := by
          rw [show (-1 : ℝ) ^ (2 * n + 2) = 1 by
            rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul]; norm_num, one_mul]
  have hden_prod : ∏ k ∈ Finset.univ.erase (Fin.rev j), (x (Fin.rev j) - x k) =
      ∏ k ∈ Finset.univ.erase j, (x j - x k) := by
    have himg : Finset.univ.erase (Fin.rev j) = (Finset.univ.erase j).image Fin.rev := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
      constructor
      · intro hk
        exact ⟨Fin.rev k, fun h ↦ hk (by rw [← h, Fin.rev_rev]), Fin.rev_rev k⟩
      · rintro ⟨m, hm, rfl⟩
        exact fun h ↦ hm (Fin.rev_injective h)
    calc ∏ k ∈ Finset.univ.erase (Fin.rev j), (x (Fin.rev j) - x k)
        = ∏ k ∈ (Finset.univ.erase j).image Fin.rev, (x (Fin.rev j) - x k) := by rw [himg]
      _ = ∏ k ∈ Finset.univ.erase j, (x (Fin.rev j) - x (Fin.rev k)) :=
          Finset.prod_image fun a _ b _ h ↦ Fin.rev_injective h
      _ = ∏ k ∈ Finset.univ.erase j, (-(x j - x k)) :=
          Finset.prod_congr rfl fun k _ ↦ by rw [hx_sym j, hx_sym k]; ring
      _ = (-1 : ℝ) ^ (Finset.univ.erase j).card *
            ∏ k ∈ Finset.univ.erase j, (x j - x k) := Finset.prod_neg _
      _ = (-1 : ℝ) ^ (2 * n) * ∏ k ∈ Finset.univ.erase j, (x j - x k) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
      _ = ∏ k ∈ Finset.univ.erase j, (x j - x k) := by
          rw [pow_mul, neg_one_sq, one_pow, one_mul]
  have hsum_eq :
      ∑ ℓ : Fin (2 * n + 2), (b ℓ / (x (Fin.rev j) - η ℓ)) *
        ((∏ k : Fin (2 * n + 1), (η ℓ - x k)) / (∏ k ∈ Finset.univ.erase ℓ, (η ℓ - η k))) =
      - ∑ ℓ : Fin (2 * n + 2), (b ℓ / (x j - η ℓ)) *
        ((∏ k : Fin (2 * n + 1), (η ℓ - x k)) / (∏ k ∈ Finset.univ.erase ℓ, (η ℓ - η k))) := by
    rw [← Equiv.sum_comp Fin.revPerm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hPη : ∏ k : Fin (2 * n + 1), (η (Fin.rev ℓ) - x k) =
        - ∏ k : Fin (2 * n + 1), (η ℓ - x k) := by
      calc ∏ k : Fin (2 * n + 1), (η (Fin.rev ℓ) - x k)
          = ∏ k : Fin (2 * n + 1), (η (Fin.rev ℓ) - x (Fin.rev k)) :=
            (Equiv.prod_comp Fin.revPerm _).symm
        _ = ∏ k : Fin (2 * n + 1), (-(η ℓ - x k)) :=
            Finset.prod_congr rfl fun k _ ↦ by rw [hη_sym ℓ, hx_sym k]; ring
        _ = (-1 : ℝ) ^ (Finset.univ : Finset (Fin (2 * n + 1))).card *
              ∏ k : Fin (2 * n + 1), (η ℓ - x k) := Finset.prod_neg _
        _ = (-1 : ℝ) ^ (2 * n + 1) * ∏ k : Fin (2 * n + 1), (η ℓ - x k) := by
            rw [Finset.card_univ, Fintype.card_fin]
        _ = - ∏ k : Fin (2 * n + 1), (η ℓ - x k) := by
            rw [show (-1 : ℝ) ^ (2 * n + 1) = -1 by
              rw [pow_succ, pow_mul]; norm_num, neg_one_mul]
    have hQη : ∏ k ∈ Finset.univ.erase (Fin.rev ℓ), (η (Fin.rev ℓ) - η k) =
        - ∏ k ∈ Finset.univ.erase ℓ, (η ℓ - η k) := by
      have himg : Finset.univ.erase (Fin.rev ℓ) = (Finset.univ.erase ℓ).image Fin.rev := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
        constructor
        · intro hk
          exact ⟨Fin.rev k, fun h ↦ hk (by rw [← h, Fin.rev_rev]), Fin.rev_rev k⟩
        · rintro ⟨m, hm, rfl⟩
          exact fun h ↦ hm (Fin.rev_injective h)
      calc ∏ k ∈ Finset.univ.erase (Fin.rev ℓ), (η (Fin.rev ℓ) - η k)
          = ∏ k ∈ (Finset.univ.erase ℓ).image Fin.rev, (η (Fin.rev ℓ) - η k) := by rw [himg]
        _ = ∏ k ∈ Finset.univ.erase ℓ, (η (Fin.rev ℓ) - η (Fin.rev k)) :=
            Finset.prod_image fun a _ b _ h ↦ Fin.rev_injective h
        _ = ∏ k ∈ Finset.univ.erase ℓ, (-(η ℓ - η k)) :=
            Finset.prod_congr rfl fun k _ ↦ by rw [hη_sym ℓ, hη_sym k]; ring
        _ = (-1 : ℝ) ^ (Finset.univ.erase ℓ).card *
              ∏ k ∈ Finset.univ.erase ℓ, (η ℓ - η k) := Finset.prod_neg _
        _ = (-1 : ℝ) ^ (2 * n + 1) * ∏ k ∈ Finset.univ.erase ℓ, (η ℓ - η k) := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ ℓ)]
        _ = - ∏ k ∈ Finset.univ.erase ℓ, (η ℓ - η k) := by
            rw [show (-1 : ℝ) ^ (2 * n + 1) = -1 by
              rw [pow_succ, pow_mul]; norm_num, neg_one_mul]
    have hterm1 : b (Fin.rev ℓ) / (x (Fin.rev j) - η (Fin.rev ℓ)) = -(b ℓ / (x j - η ℓ)) := by
      rw [hb_sym ℓ, hx_sym j, hη_sym ℓ, show -x j - -η ℓ = -(x j - η ℓ) by ring, div_neg]
    dsimp [Fin.revPerm]
    rw [hterm1, hPη, hQη, neg_div_neg_eq, neg_mul]
  rw [dunhamSchechterDelta, dunhamSchechterDelta, hnum_prod, hden_prod, hsum_eq, mul_neg]

/-- When subinterval errors `ε` are mirrored (`ε (Fin.rev k) = ε k`), both `dunhamSchechterLogB`
and `dunhamSchechterBilinearB` are mirrored around zero. -/
theorem dunhamSchechterB_sym {n : ℕ} {ε : Fin (2 * n + 2) → ℝ}
    (hε_sym : ∀ k : Fin (2 * n + 2), ε (Fin.rev k) = ε k) (ℓ : Fin (2 * n + 2)) :
    dunhamSchechterLogB n ε (Fin.rev ℓ) = dunhamSchechterLogB n ε ℓ ∧
    dunhamSchechterBilinearB n ε (Fin.rev ℓ) = dunhamSchechterBilinearB n ε ℓ := by
  simp only [dunhamSchechterLogB, dunhamSchechterBilinearB, hε_sym ℓ, and_self]

/-! ### Recommended Hybrid Strategy (`subsec:bestalgorithm`) and AAA-Lawson (`subsec:alglawson`) -/

/-- Recommended hybrid node-correction step from Subsection `subsec:bestalgorithm` (`L797`–`L800`):
uses Maehly/Dunham–Schechter with logarithmic RHS (`(4.8a)`) when `‖r - exp(ω·)‖ < 2`, the phase
error alternates at `η`, and `δ < 0.1`; uses bilinear RHS (`(4.8b)`) when `‖r - exp(ω·)‖ < 2`,
alternating, and `δ ≥ 0.1`; and falls back to `brasilStep` otherwise (defaulting to `κ = 2.2`). -/
noncomputable def recommendedNodeCorrection (n : ℕ) (ω : ℝ) (r : RatFunc ℂ)
    (x : Fin (2 * n + 1) → ℝ) (η : Fin (2 * n + 2) → ℝ)
    (σ_max : ℝ) (j : Fin (2 * n + 1)) : ℝ := by
  classical
  exact
    let ε := subintervalError n ω r η
    let δ := uniformityError n ω r η
    if RatFunc.imagUniformError ω r < 2 ∧ RatFunc.IsAlternatingPhasePoints n ω r η then
      if δ < (0.1 : ℝ) then
        x j + dunhamSchechterDelta n x η (dunhamSchechterLogB n ε) j
      else
        x j + dunhamSchechterDelta n x η (dunhamSchechterBilinearB n ε) j
    else
      brasilStep n x ε σ_max (2.2 : ℝ) j

/-- The recommended hybrid node-correction rule preserves mirror symmetry around zero whenever `x`
is strictly increasing in `(-1, 1)` and mirrored, `σ_max < 1`, and `η`, `ε` are mirrored. -/
theorem recommendedNodeCorrection_sym {n : ℕ} {ω : ℝ} {r : RatFunc ℂ}
    {x : Fin (2 * n + 1) → ℝ} {η : Fin (2 * n + 2) → ℝ} {σ_max : ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioo (-1 : ℝ) 1) (hσ1 : σ_max < 1)
    (hx_sym : ∀ j : Fin (2 * n + 1), x (Fin.rev j) = -x j)
    (hη_sym : ∀ k : Fin (2 * n + 2), η (Fin.rev k) = -η k)
    (hε_sym : ∀ k : Fin (2 * n + 2),
      subintervalError n ω r η (Fin.rev k) = subintervalError n ω r η k)
    (j : Fin (2 * n + 1)) :
    recommendedNodeCorrection n ω r x η σ_max (Fin.rev j) =
      -recommendedNodeCorrection n ω r x η σ_max j := by
  classical
  unfold recommendedNodeCorrection
  have hlog := fun ℓ ↦ (dunhamSchechterB_sym hε_sym ℓ).1
  have hbil := fun ℓ ↦ (dunhamSchechterB_sym hε_sym ℓ).2
  dsimp only
  split_ifs
  · rw [hx_sym j, dunhamSchechter_sym hx_sym hη_sym hlog j]; ring
  · rw [hx_sym j, dunhamSchechter_sym hx_sym hη_sym hbil j]; ring
  · exact brasilStep_sym hx_mono hx_mem hσ1 hx_sym hε_sym j

/-- **AAA-Lawson a posteriori error sandwich (`subsec:alglawson`, L808)**: if a unitary rational
approximant (such as an AAA-Lawson iterate satisfying the interpolatory error-maximization
conditions with `‖r - exp(ω·)‖ < 2` and alternating phase errors at `η`) satisfies
`IsInterpErrorMaxSetting`, the sandwich `(2.16)` and relative error bound `(2.17)` hold. -/
theorem aaaLawson_interp_errsandwich {n : ℕ} {ω : ℝ} (hω0 : 0 < ω)
    (hω_lt : ω < (n + 1 : ℝ) * Real.pi) {r : RatFunc ℂ}
    {x : Fin (2 * n + 1) → ℝ} {η : Fin (2 * n + 2) → ℝ}
    (hset : IsInterpErrorMaxSetting n ω r x η)
    (hlt : RatFunc.imagUniformError ω r < 2)
    (halt : RatFunc.IsAlternatingPhasePoints n ω r η) :
    (1 - uniformityError n ω r η) * RatFunc.imagUniformError ω r ≤
      RatFunc.imagUniformError ω (RatFunc.unitaryBestApproximant n ω) ∧
    RatFunc.imagUniformError ω (RatFunc.unitaryBestApproximant n ω) ≤
      RatFunc.imagUniformError ω r ∧
    |RatFunc.imagUniformError ω r -
        RatFunc.imagUniformError ω (RatFunc.unitaryBestApproximant n ω)| /
      RatFunc.imagUniformError ω r ≤ uniformityError n ω r η :=
  let h := cor_errsandwich_bounds hω0 hω_lt hset hlt halt
  ⟨h.2.1, h.2.2.1, h.2.2.2⟩

end Papers.arxiv_2504_10062
