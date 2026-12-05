module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Narahari
   Kasagatta Ramesh, Alireza Aghasi, "Delay-Tolerant Augmented-Consensus-based Distributed
   Directed Optimization", arXiv:2510.02889 (v1), https://arxiv.org/abs/2510.02889. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import Papers.arxiv_2510_02889.DistributedObjective

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Three-by-Three Small-Gain Spectral Criterion and Gain Matrix Analysis

General `3 × 3` determinant criterion ensuring `Matrix.perronRoot M < 1` for entrywise
nonnegative matrices with `M 0 1 = 0` and `M 1 2 = 0`, together with the explicit characteristic
polynomial, quadratic stability threshold `gainMatrixAlpha3`, and step-size spectral-radius
bounds for the delay-tolerant distributed optimization gain matrix `gainMatrixG`.

## Main declarations

* `perronRoot_lt_one_of_threeByThree`, `gainMatrixG`, `gainMatrixG_def`, `gainMatrixG_apply`,
  `det_smul_one_sub_gainMatrixG`, `eval_charpoly_gainMatrixG`, `gainMatrixDelta`,
  `gainMatrixDelta_def`, `gainMatrixTheta`, `gainMatrixTheta_def`, `gainMatrixAlpha3`,
  `gainMatrixAlpha3_def`, `gainMatrixAlpha3_pos`, `det_one_sub_gainMatrixG_eq`,
  `perronRoot_gainMatrixG_lt_one_of_pos`, `perronRoot_gainMatrixG_lt_one`,
  `perronRoot_gainMatrixG_max_lt_one`.
-/

namespace Papers.arxiv_2510_02889

@[expose] public section

noncomputable section

open Matrix

/-! ### 4. General `3 × 3` small-gain criterion and gain matrix `G` spectral radius -/

section SmallGainMatrix

/-- **General `3 × 3` small-gain spectral-radius theorem:** for any entrywise nonnegative matrix
`M : Matrix (Fin 3) (Fin 3) ℝ` satisfying `M 0 1 = 0`, `M 1 2 = 0`, `M 0 0 < 1`, `M 1 1 < 1`, and
`0 < (1 - M).det`, we have `Matrix.perronRoot M < 1`. -/
theorem perronRoot_lt_one_of_threeByThree {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.IsEntrywiseNonneg) (h01 : M 0 1 = 0) (h12 : M 1 2 = 0)
    (h00 : M 0 0 < 1) (h11 : M 1 1 < 1) (hdet : 0 < (1 - M).det) :
    Matrix.perronRoot M < 1 := by
  have h00' : 0 < 1 - M 0 0 := sub_pos.2 h00
  have h11' : 0 < 1 - M 1 1 := sub_pos.2 h11
  let C₂ : ℝ := M 2 0 + M 2 1 * (M 1 0 / (1 - M 1 1) + 1)
  have hC₂ : 0 ≤ C₂ :=
    add_nonneg (hM 2 0) (mul_nonneg (hM 2 1) (add_nonneg (div_nonneg (hM 1 0) h11'.le) zero_le_one))
  let η₁ : ℝ := (1 - M).det / (2 * (C₂ + 1))
  have hη₁ : 0 < η₁ := div_pos hdet (by linarith)
  let η₂ : ℝ := M 1 0 * η₁ / (1 - M 1 1) + η₁
  have hη₂ : 0 < η₂ :=
    add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg (hM 1 0) hη₁.le) h11'.le) hη₁
  let w : Fin 3 → ℝ :=
    ![M 0 2 * (1 - M 1 1) + η₁,
      M 1 0 * M 0 2 + η₂,
      (1 - M 0 0) * (1 - M 1 1)]
  have hw_pos : ∀ i : Fin 3, 0 < w i := fun i ↦ by
    fin_cases i
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (hM 0 2) h11'.le) hη₁
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (hM 1 0) (hM 0 2)) hη₂
    · exact mul_pos h00' h11'
  have hdet_eq : (1 - M).det =
      (1 - M 0 0) * (1 - M 1 1) * (1 - M 2 2) -
        M 0 2 * M 1 0 * M 2 1 - M 0 2 * (1 - M 1 1) * M 2 0 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.sub_apply, Matrix.one_apply, Fin.isValue]
    norm_num [h01, h12]
    ring
  have hrow0 : w 0 - (M *ᵥ w) 0 = (1 - M 0 0) * η₁ := by
    simp [mulVec, dotProduct, Fin.sum_univ_three, w, h01]
    ring
  have hrow1 : w 1 - (M *ᵥ w) 1 = (1 - M 1 1) * η₁ := by
    simp [mulVec, dotProduct, Fin.sum_univ_three, w, η₂, h12]
    field_simp [h11'.ne']
    ring
  have hrow2 : w 2 - (M *ᵥ w) 2 = (1 - M).det - C₂ * η₁ := by
    simp [mulVec, dotProduct, Fin.sum_univ_three, w, C₂, η₂, hdet_eq]
    field_simp [h11'.ne']
    ring
  have hMw_lt : ∀ i : Fin 3, (M *ᵥ w) i < 1 * w i := fun i ↦ by
    rw [one_mul, ← sub_pos]
    fin_cases i
    · change 0 < w 0 - (M *ᵥ w) 0
      rw [hrow0]
      exact mul_pos h00' hη₁
    · change 0 < w 1 - (M *ᵥ w) 1
      rw [hrow1]
      exact mul_pos h11' hη₁
    · change 0 < w 2 - (M *ᵥ w) 2
      have hC₂_bound : C₂ * η₁ ≤ (1 - M).det / 2 := by
        dsimp only [η₁]
        have hdiv : C₂ / (2 * (C₂ + 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        calc C₂ * ((1 - M).det / (2 * (C₂ + 1))) = (1 - M).det * (C₂ / (2 * (C₂ + 1))) := by ring
          _ ≤ (1 - M).det * (1 / 2) := mul_le_mul_of_nonneg_left hdiv hdet.le
          _ = (1 - M).det / 2 := by ring
      rw [hrow2]
      linarith
  exact Matrix.perronRoot_lt_of_exists_pos_mulVec_lt hM zero_lt_one hw_pos hMw_lt

/-- Small-gain error-contraction matrix `G` for delay-tolerant augmented-consensus distributed
optimization (`(3, 3)` entry `σ + α * c * d * ε * l * y_`). -/
def gainMatrixG (σ α c d ε l y y_ η κ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![σ, 0, α;
     α * c * l * y_, η, 0;
     c * d * ε * l * y_ * (κ + α * l * y * y_), α * d * ε * l ^ 2 * y * y_,
       σ + α * c * d * ε * l * y_]

/-- Definitional formula for `gainMatrixG`. -/
theorem gainMatrixG_def (σ α c d ε l y y_ η κ : ℝ) :
    gainMatrixG σ α c d ε l y y_ η κ =
      !![σ, 0, α;
         α * c * l * y_, η, 0;
         c * d * ε * l * y_ * (κ + α * l * y * y_), α * d * ε * l ^ 2 * y * y_,
           σ + α * c * d * ε * l * y_] :=
  rfl

/-- Entrywise evaluation of `gainMatrixG`. -/
@[simp, grind =]
theorem gainMatrixG_apply (σ α c d ε l y y_ η κ : ℝ) (i j : Fin 3) :
    gainMatrixG σ α c d ε l y y_ η κ i j =
      !![σ, 0, α;
         α * c * l * y_, η, 0;
         c * d * ε * l * y_ * (κ + α * l * y * y_), α * d * ε * l ^ 2 * y * y_,
           σ + α * c * d * ε * l * y_] i j :=
  rfl

/-- Exact characteristic determinant `(λ • 1 - gainMatrixG ...).det` at contraction factor
`η = 1 - α * Nbar * s`. -/
theorem det_smul_one_sub_gainMatrixG (σ α c d ε l y y_ Nbar s κ lam : ℝ) :
    (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        gainMatrixG σ α c d ε l y y_ (1 - α * Nbar * s) κ).det =
      ((lam - σ) ^ 2 - α * c * d * ε * l * y_ * (lam - σ)) * (lam - 1 + Nbar * α * s) -
        α ^ 3 * c * d * ε * l ^ 3 * y * y_ ^ 2 -
        α * (lam - 1 + Nbar * α * s) *
          (c * d * ε * l * κ * y_ + α * (c * d * ε * l ^ 2 * y * y_ ^ 2)) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    gainMatrixG_apply, Matrix.of_apply]
  norm_num [Fin.isValue]
  ring

/-- Evaluation of the characteristic polynomial of `gainMatrixG` at `lam`. -/
theorem eval_charpoly_gainMatrixG (σ α c d ε l y y_ Nbar s κ lam : ℝ) :
    Polynomial.eval lam
        (gainMatrixG σ α c d ε l y y_ (1 - α * Nbar * s) κ).charpoly =
      ((lam - σ) ^ 2 - α * c * d * ε * l * y_ * (lam - σ)) * (lam - 1 + Nbar * α * s) -
        α ^ 3 * c * d * ε * l ^ 3 * y * y_ ^ 2 -
        α * (lam - 1 + Nbar * α * s) *
          (c * d * ε * l * κ * y_ + α * (c * d * ε * l ^ 2 * y * y_ ^ 2)) := by
  let G := gainMatrixG σ α c d ε l y y_ (1 - α * Nbar * s) κ
  have hev := (Polynomial.evalRingHom lam).map_det (Matrix.charmatrix G)
  have hmap : (Matrix.charmatrix G).map (Polynomial.evalRingHom lam) =
      lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - G := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.charmatrix]
    · simp [Matrix.charmatrix, hij]
  rw [Matrix.charpoly, show Polynomial.eval lam (Matrix.charmatrix G).det =
    Polynomial.evalRingHom lam (Matrix.charmatrix G).det from rfl, hev,
    RingHom.mapMatrix_apply, hmap]
  exact det_smul_one_sub_gainMatrixG σ α c d ε l y y_ Nbar s κ lam

/-- Auxiliary quadratic coefficient `δ` in the characteristic equation of `gainMatrixG` at
`λ = 1`. -/
def gainMatrixDelta (Nbar s c d ε l y_ σ κ : ℝ) : ℝ :=
  Nbar * s * c * d * ε * l * y_ * (1 - σ + κ)

/-- Definitional formula for `gainMatrixDelta`. -/
theorem gainMatrixDelta_def (Nbar s c d ε l y_ σ κ : ℝ) :
    gainMatrixDelta Nbar s c d ε l y_ σ κ = Nbar * s * c * d * ε * l * y_ * (1 - σ + κ) := rfl

/-- Auxiliary quadratic coefficient `θ` in the characteristic equation of `gainMatrixG` at
`λ = 1`. -/
def gainMatrixTheta (Nbar s c d ε l y y_ : ℝ) : ℝ :=
  c * d * ε * l ^ 2 * y * y_ ^ 2 * (l + Nbar * s)

/-- Definitional formula for `gainMatrixTheta`. -/
theorem gainMatrixTheta_def (Nbar s c d ε l y y_ : ℝ) :
    gainMatrixTheta Nbar s c d ε l y y_ = c * d * ε * l ^ 2 * y * y_ ^ 2 * (l + Nbar * s) := rfl

/-- Positive root `α₃` of the stability quadratic `(1 - G(α)).det / α = 0` at `λ = 1`. -/
def gainMatrixAlpha3 (Nbar s c d ε l y y_ σ κ : ℝ) : ℝ :=
  (Real.sqrt (gainMatrixDelta Nbar s c d ε l y_ σ κ ^ 2 +
      4 * Nbar * s * (1 - σ) ^ 2 * gainMatrixTheta Nbar s c d ε l y y_) -
    gainMatrixDelta Nbar s c d ε l y_ σ κ) / (2 * gainMatrixTheta Nbar s c d ε l y y_)

/-- Definitional formula for `gainMatrixAlpha3`. -/
theorem gainMatrixAlpha3_def (Nbar s c d ε l y y_ σ κ : ℝ) :
    gainMatrixAlpha3 Nbar s c d ε l y y_ σ κ =
      (Real.sqrt (gainMatrixDelta Nbar s c d ε l y_ σ κ ^ 2 +
          4 * Nbar * s * (1 - σ) ^ 2 * gainMatrixTheta Nbar s c d ε l y y_) -
        gainMatrixDelta Nbar s c d ε l y_ σ κ) / (2 * gainMatrixTheta Nbar s c d ε l y y_) :=
  rfl

/-- Strict positivity of `gainMatrixAlpha3` under positive problem parameters and `σ < 1`. -/
theorem gainMatrixAlpha3_pos {Nbar s c d ε l y y_ σ κ : ℝ}
    (hNbar : 0 < Nbar) (hs : 0 < s) (hl : 0 < l) (hc : 0 < c) (hd : 0 < d)
    (hε : 0 < ε) (hy : 0 < y) (hy_ : 0 < y_) (hσ : σ < 1) :
    0 < gainMatrixAlpha3 Nbar s c d ε l y y_ σ κ := by
  set δ := gainMatrixDelta Nbar s c d ε l y_ σ κ
  set θ := gainMatrixTheta Nbar s c d ε l y y_
  have hθ : 0 < θ := by dsimp only [θ, gainMatrixTheta_def]; positivity
  have hprod : 0 < 4 * Nbar * s * (1 - σ) ^ 2 * θ := by
    have h1σ : 0 < (1 - σ) ^ 2 := sq_pos_of_pos (sub_pos.2 hσ)
    positivity
  have hsqrt : |δ| < Real.sqrt (δ ^ 2 + 4 * Nbar * s * (1 - σ) ^ 2 * θ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg δ) (by linarith)
  have hnum : 0 < Real.sqrt (δ ^ 2 + 4 * Nbar * s * (1 - σ) ^ 2 * θ) - δ := by
    linarith [le_abs_self δ]
  rw [gainMatrixAlpha3_def]
  exact div_pos hnum (by linarith)

/-- Quadratic factorization of `(1 - gainMatrixG ...).det` at `η = 1 - α * Nbar * s`. -/
theorem det_one_sub_gainMatrixG_eq (σ α c d ε l y y_ Nbar s κ : ℝ) :
    (1 - gainMatrixG σ α c d ε l y y_ (1 - α * Nbar * s) κ).det =
      α * (Nbar * s * (1 - σ) ^ 2 -
        gainMatrixDelta Nbar s c d ε l y_ σ κ * α -
        gainMatrixTheta Nbar s c d ε l y y_ * α ^ 2) := by
  have h := det_smul_one_sub_gainMatrixG σ α c d ε l y y_ Nbar s κ 1
  rw [one_smul] at h
  rw [h, gainMatrixDelta_def, gainMatrixTheta_def]
  ring

/-- For `0 < α < min α₃ (1 / (Nbar * l))` with `0 < Nbar`, `gainMatrixG` is entrywise nonnegative,
`(1 - gainMatrixG).det > 0`, and `Matrix.perronRoot (gainMatrixG ...) < 1`. -/
theorem perronRoot_gainMatrixG_lt_one_of_pos {Nbar σ α c d ε l y y_ s κ : ℝ}
    (hNbar : 0 < Nbar) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hs : 0 < s) (hsl : s ≤ l)
    (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε) (hy : 0 < y) (hy_ : 0 < y_) (hκ : 0 ≤ κ)
    (hα0 : 0 < α)
    (hα : α < min (gainMatrixAlpha3 Nbar s c d ε l y y_ σ κ) (1 / (Nbar * l))) :
    let G := gainMatrixG σ α c d ε l y y_ (1 - α * Nbar * s) κ
    G.IsEntrywiseNonneg ∧ 0 < (1 - G).det ∧ Matrix.perronRoot G < 1 := by
  intro G
  have hl : 0 < l := lt_of_lt_of_le hs hsl
  have hα3 : α < gainMatrixAlpha3 Nbar s c d ε l y y_ σ κ := lt_of_lt_of_le hα (min_le_left _ _)
  have hαl : α < 1 / (Nbar * l) := lt_of_lt_of_le hα (min_le_right _ _)
  have hη0 : 0 ≤ 1 - α * Nbar * s := by
    have h1 : α * (Nbar * l) < 1 := (lt_div_iff₀ (mul_pos hNbar hl)).1 hαl
    have h2 : α * Nbar * s ≤ α * Nbar * l := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsl hNbar.le) hα0.le
    linarith
  have hη1 : 1 - α * Nbar * s < 1 := by
    have hpos : 0 < α * Nbar * s := by positivity
    linarith
  have hGnn : G.IsEntrywiseNonneg := by
    rw [Matrix.isEntrywiseNonneg_iff]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [G, gainMatrixG_apply, Matrix.of_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
    · exact hσ0
    · exact le_rfl
    · exact hα0.le
    · positivity
    · exact hη0
    · exact le_rfl
    · exact mul_nonneg (by positivity) (add_nonneg hκ (by positivity))
    · positivity
    · exact add_nonneg hσ0 (by positivity)
  have hdet : 0 < (1 - G).det := by
    dsimp only [G]
    rw [det_one_sub_gainMatrixG_eq]
    set δ := gainMatrixDelta Nbar s c d ε l y_ σ κ
    set θ := gainMatrixTheta Nbar s c d ε l y y_
    have hθ : 0 < θ := by dsimp only [θ, gainMatrixTheta_def]; positivity
    have hδ : 0 ≤ δ := by
      dsimp only [δ, gainMatrixDelta_def]
      exact mul_nonneg (by positivity) (add_nonneg (sub_nonneg.2 hσ1.le) hκ)
    have hlt : 2 * θ * α + δ < Real.sqrt (δ ^ 2 + 4 * Nbar * s * (1 - σ) ^ 2 * θ) := by
      have hmul := (lt_div_iff₀ (by linarith : 0 < 2 * θ)).1 hα3
      linarith
    have hsq := (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).2 hlt
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hquad : 0 < Nbar * s * (1 - σ) ^ 2 - δ * α - θ * α ^ 2 := by
      have hdiff : (4 * θ) * (Nbar * s * (1 - σ) ^ 2 - δ * α - θ * α ^ 2) =
          (δ ^ 2 + 4 * Nbar * s * (1 - σ) ^ 2 * θ) - (2 * θ * α + δ) ^ 2 := by ring
      have hpos4 : 0 < (4 * θ) * (Nbar * s * (1 - σ) ^ 2 - δ * α - θ * α ^ 2) := by linarith
      exact pos_of_mul_pos_right hpos4 (by positivity)
    exact mul_pos hα0 hquad
  exact ⟨hGnn, hdet, perronRoot_lt_one_of_threeByThree hGnn rfl rfl hσ1 hη1 hdet⟩

/-- Small-gain spectral-radius bound for `gainMatrixG` with `n` agents and delay bound `τbar`
under the step-size condition `0 < α < min α₃ (1 / (n * (τbar + 1) * l))`. -/
theorem perronRoot_gainMatrixG_lt_one {n τbar : ℕ} [NeZero n] {σ α c d ε l y y_ s κ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hs : 0 < s) (hsl : s ≤ l)
    (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε) (hy : 0 < y) (hy_ : 0 < y_) (hκ : 0 ≤ κ)
    (hα0 : 0 < α)
    (hα : α < min (gainMatrixAlpha3 ((n : ℝ) * ((τbar : ℝ) + 1)) s c d ε l y y_ σ κ)
      (1 / ((n : ℝ) * ((τbar : ℝ) + 1) * l))) :
    let Nbar : ℝ := (n : ℝ) * ((τbar : ℝ) + 1)
    let G := gainMatrixG σ α c d ε l y y_ (1 - α * Nbar * s) κ
    G.IsEntrywiseNonneg ∧ 0 < (1 - G).det ∧ Matrix.perronRoot G < 1 := by
  have hNbar : (0 : ℝ) < (n : ℝ) * ((τbar : ℝ) + 1) :=
    mul_pos (Nat.cast_pos.2 (Nat.pos_of_neZero n)) (by positivity)
  simpa only [mul_assoc] using
    perronRoot_gainMatrixG_lt_one_of_pos hNbar hσ0 hσ1 hs hsl hc hd hε hy hy_ hκ hα0
      (by simpa [mul_assoc] using hα)

/-- Identical small-gain spectral-radius conclusion when the `(2, 2)` entry of `gainMatrixG` is
written as `max |1 - α * n * (τbar + 1) * l| |1 - α * n * (τbar + 1) * s|`. -/
theorem perronRoot_gainMatrixG_max_lt_one {n τbar : ℕ} [NeZero n] {σ α c d ε l y y_ s κ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hs : 0 < s) (hsl : s ≤ l)
    (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε) (hy : 0 < y) (hy_ : 0 < y_) (hκ : 0 ≤ κ)
    (hα0 : 0 < α)
    (hα : α < min (gainMatrixAlpha3 ((n : ℝ) * ((τbar : ℝ) + 1)) s c d ε l y y_ σ κ)
      (1 / ((n : ℝ) * ((τbar : ℝ) + 1) * l))) :
    let Nbar : ℝ := (n : ℝ) * ((τbar : ℝ) + 1)
    let η := max |1 - α * (Nbar * l)| |1 - α * (Nbar * s)|
    let G := gainMatrixG σ α c d ε l y y_ η κ
    G.IsEntrywiseNonneg ∧ 0 < (1 - G).det ∧ Matrix.perronRoot G < 1 := by
  have hNbar : (0 : ℝ) < (n : ℝ) * ((τbar : ℝ) + 1) :=
    mul_pos (Nat.cast_pos.2 (Nat.pos_of_neZero n)) (by positivity)
  have hl : 0 < l := lt_of_lt_of_le hs hsl
  have hαl : α < 1 / ((n : ℝ) * ((τbar : ℝ) + 1) * l) := lt_of_lt_of_le hα (min_le_right _ _)
  have hle : α ≤ 2 / ((n : ℝ) * ((τbar : ℝ) + 1) * s + (n : ℝ) * ((τbar : ℝ) + 1) * l) := by
    have hmul : α * ((n : ℝ) * ((τbar : ℝ) + 1) * l) < 1 :=
      (lt_div_iff₀ (mul_pos hNbar hl)).1 hαl
    refine (le_div_iff₀ (add_pos (mul_pos hNbar hs) (mul_pos hNbar hl))).2 ?_
    have hsle : α * ((n : ℝ) * ((τbar : ℝ) + 1) * s) ≤ α * ((n : ℝ) * ((τbar : ℝ) + 1) * l) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsl hNbar.le) hα0.le
    linarith
  have hη : max |1 - α * ((n : ℝ) * ((τbar : ℝ) + 1) * l)|
      |1 - α * ((n : ℝ) * ((τbar : ℝ) + 1) * s)| = 1 - α * ((n : ℝ) * ((τbar : ℝ) + 1)) * s := by
    rw [max_abs_one_sub_mul_eq (mul_pos hNbar hs) (mul_le_mul_of_nonneg_left hsl hNbar.le) hα0.le,
      ite_eq_left_iff.mpr (fun hneg ↦ False.elim (hneg hle))]
    ring
  simpa [hη] using perronRoot_gainMatrixG_lt_one hσ0 hσ1 hs hsl hc hd hε hy hy_ hκ hα0 hα

/-- **Remark 1 (`\label{lem_rhoG}` follow-up):** for fixed positive parameters and `σ < 1`, the
admissible step-size upper bound `min α₃ (1 / (n * (τbar + 1) * l))` is strictly positive for
every `τbar : ℕ` and tends to `0` as `τbar → ∞`. -/
theorem tendsto_min_gainMatrixAlpha3_atTop {n : ℕ} [NeZero n] {σ c d ε l y y_ s κ : ℝ}
    (hσ1 : σ < 1) (hs : 0 < s) (hl : 0 < l) (hc : 0 < c) (hd : 0 < d)
    (hε : 0 < ε) (hy : 0 < y) (hy_ : 0 < y_) :
    (∀ τbar : ℕ, 0 < min (gainMatrixAlpha3 ((n : ℝ) * ((τbar : ℝ) + 1)) s c d ε l y y_ σ κ)
      (1 / ((n : ℝ) * ((τbar : ℝ) + 1) * l))) ∧
    Filter.Tendsto
      (fun τbar : ℕ ↦ min (gainMatrixAlpha3 ((n : ℝ) * ((τbar : ℝ) + 1)) s c d ε l y y_ σ κ)
        (1 / ((n : ℝ) * ((τbar : ℝ) + 1) * l)))
      Filter.atTop (nhds 0) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_neZero n)
  have hpos : ∀ τbar : ℕ,
      0 < min (gainMatrixAlpha3 ((n : ℝ) * ((τbar : ℝ) + 1)) s c d ε l y y_ σ κ)
        (1 / ((n : ℝ) * ((τbar : ℝ) + 1) * l)) := fun τbar ↦
    lt_min (gainMatrixAlpha3_pos (mul_pos hn (by positivity)) hs hl hc hd hε hy hy_ hσ1)
      (one_div_pos.mpr (by positivity))
  refine ⟨hpos, ?_⟩
  have hupper : Filter.Tendsto (fun τbar : ℕ ↦ 1 / ((n : ℝ) * ((τbar : ℝ) + 1) * l))
      Filter.atTop (nhds 0) := by
    have hden : Filter.Tendsto (fun τbar : ℕ ↦ (n : ℝ) * ((τbar : ℝ) + 1) * l)
        Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun τbar : ℕ ↦ (τbar : ℝ) + 1) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (h1.const_mul_atTop hn).atTop_mul_const hl
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hden
  exact squeeze_zero (fun τbar ↦ (hpos τbar).le) (fun τbar ↦ min_le_right _ _) hupper

end SmallGainMatrix

end

end

end Papers.arxiv_2510_02889
