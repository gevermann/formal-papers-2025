module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daoji Huang, June Huh, Daniel Soskin,
   Botong Wang, "Bounded ratios for Lorentzian matrices", arXiv:2510.25030,
   https://arxiv.org/abs/2510.25030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25030.LorentzianMatrix

/-! # Auxiliary Lemmas for the Pentagonal Inequality

This module formalizes the supporting matrix-factorization, `2 × 2` negative-semidefinite
perturbation, and six-variable algebraic inequality lemmas used in the proof of the pentagonal
inequality from Section 2 of *Bounded ratios for Lorentzian matrices* (`arXiv:2510.25030v3`,
`BoundedRatios_revision.tex`).

## Main declarations

- `pentagonalWitness`, `pentagonalWitness_def`, `pentagonalFactorB`, `pentagonalFactorB_def`,
  `pentagonalFactorC`, `pentagonalFactorC_def`, `isLorentzian_pentagonalWitness`,
  `pentagonalWitness_ratio_tendsto`
- `existsUnique_pentagonal_factors`
- `two_by_two_lorentzian_add_negSemidef_prod_le`
- `pentagonal_hard_inequality`, `pentagonal_hard_inequality_counterexample`

## Source correspondence

- Section 2 (`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`, lines 557–573, Lemma 2.1
  `\label{lem:factors}`, Lemma 2.2 `\label{lem:lor_plus_nsd}`, and Lemma 2.3
  `\label{lem:hard_lemma}`):
  `pentagonalWitness`, `isLorentzian_pentagonalWitness`, `pentagonalWitness_ratio_tendsto`,
  `existsUnique_pentagonal_factors`, `two_by_two_lorentzian_add_negSemidef_prod_le`,
  `pentagonal_hard_inequality`, `pentagonal_hard_inequality_counterexample`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_25030

open Matrix Finset Filter

private lemma forall_fin5 {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i, P i := fun i ↦ by
  fin_cases i; exacts [h0, h1, h2, h3, h4]

/-! ### Optimality Witness Matrix `M(t)` and Lower Bound `4` -/

/-- One-parameter family `M(t)` of symmetric `5 × 5` matrices whose pentagonal ratio tends to `4`
as `t → 0⁺`. -/
def pentagonalWitness (t : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![0, 1, 1, t, 2 + t], ![1, 0, 1, 2, 2], ![1, 1, 0, 2 + t, t],
              ![t, 2, 2 + t, 4 * t, 4 + 4 * t], ![2 + t, 2, t, 4 + 4 * t, 4 * t]]

/-- Definitional unfolding of `pentagonalWitness`. -/
theorem pentagonalWitness_def (t : ℝ) :
    pentagonalWitness t = Matrix.of ![![0, 1, 1, t, 2 + t], ![1, 0, 1, 2, 2],
      ![1, 1, 0, 2 + t, t], ![t, 2, 2 + t, 4 * t, 4 + 4 * t],
      ![2 + t, 2, t, 4 + 4 * t, 4 * t]] := by rfl

private lemma pentagonalWitness_nonneg {t : ℝ} (ht : 0 ≤ t) :
    ∀ i j : Fin 5, 0 ≤ pentagonalWitness t i j := by
  refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;>
    simp only [pentagonalWitness, of_apply, cons_val_zero, cons_val_one, Matrix.cons_val] <;>
    linarith

/-- Unit lower-triangular `5 × 5` congruence factor `B` supported on the diagonal and the
bottom-left `2 × 3` block. -/
def pentagonalFactorB (b14 b24 b34 b15 b25 b35 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
              ![b14, b24, b34, 1, 0], ![b15, b25, b35, 0, 1]]

/-- Definitional unfolding of `pentagonalFactorB`. -/
theorem pentagonalFactorB_def (b14 b24 b34 b15 b25 b35 : ℝ) :
    pentagonalFactorB b14 b24 b34 b15 b25 b35 = Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0], ![b14, b24, b34, 1, 0], ![b15, b25, b35, 0, 1]] := by rfl

/-- Block-diagonal symmetric `5 × 5` core matrix `C` with upper-left `3 × 3` hollow all-ones block
and lower-right `2 × 2` symmetric block `[[c44, c45], [c45, c55]]`. -/
def pentagonalFactorC (c44 c45 c55 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![0, 1, 1, 0, 0], ![1, 0, 1, 0, 0], ![1, 1, 0, 0, 0],
              ![0, 0, 0, c44, c45], ![0, 0, 0, c45, c55]]

/-- Definitional unfolding of `pentagonalFactorC`. -/
theorem pentagonalFactorC_def (c44 c45 c55 : ℝ) :
    pentagonalFactorC c44 c45 c55 = Matrix.of ![![0, 1, 1, 0, 0], ![1, 0, 1, 0, 0],
      ![1, 1, 0, 0, 0], ![0, 0, 0, c44, c45], ![0, 0, 0, c45, c55]] := by rfl

private lemma pentagonalFactorC_quad_form (a b c : ℝ) (w : Fin 5 → ℝ) :
    dotProduct w (pentagonalFactorC a b c *ᵥ w) =
      (w 0 + w 1 + w 2) ^ 2 - (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) +
        (a * w 3 ^ 2 + 2 * b * w 3 * w 4 + c * w 4 ^ 2) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_five, pentagonalFactorC, of_apply,
    cons_val_zero, cons_val_one, Matrix.cons_val]; ring

private lemma isLorentzian_pentagonalFactorC_zero : IsLorentzian (pentagonalFactorC 0 0 0) := by
  rw [isLorentzian_iff_exists_linearMap_nonpos (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [pentagonalFactorC])]
  refine ⟨{ toFun := fun x ↦ x 0 + x 1 + x 2
            map_add' := fun x y ↦ by simp only [Pi.add_apply]; ring
            map_smul' := fun c x ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }, fun x hfx ↦ ?_⟩
  rw [pentagonalFactorC_quad_form, show x 0 + x 1 + x 2 = 0 from hfx]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private def pentagonalCongrMat (b14 b24 b34 b15 b25 b35 c44 c45 c55 : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  let m33 := 2 * b14 * b24 + 2 * b14 * b34 + 2 * b24 * b34 + c44
  let m34 := b14 * b25 + b14 * b35 + b24 * b15 + b24 * b35 + b34 * b15 + b34 * b25 + c45
  let m44 := 2 * b15 * b25 + 2 * b15 * b35 + 2 * b25 * b35 + c55
  Matrix.of ![![0, 1, 1, b24 + b34, b25 + b35], ![1, 0, 1, b14 + b34, b15 + b35],
              ![1, 1, 0, b14 + b24, b15 + b25], ![b24 + b34, b14 + b34, b14 + b24, m33, m34],
              ![b25 + b35, b15 + b35, b15 + b25, m34, m44]]

private lemma pentagonalFactor_mul_apply (b14 b24 b34 b15 b25 b35 c44 c45 c55 : ℝ) :
    pentagonalFactorB b14 b24 b34 b15 b25 b35 * pentagonalFactorC c44 c45 c55 *
      (pentagonalFactorB b14 b24 b34 b15 b25 b35)ᵀ =
      pentagonalCongrMat b14 b24 b34 b15 b25 b35 c44 c45 c55 := by
  rw [← Matrix.ext_iff]; refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_five, pentagonalFactorB,
      pentagonalFactorC, pentagonalCongrMat, of_apply, cons_val_zero, cons_val_one,
      Matrix.cons_val] <;> ring

private lemma pentagonalWitness_eq_congr (t : ℝ) :
    pentagonalWitness t =
      pentagonalFactorB 2 t 0 0 t 2 * pentagonalFactorC 0 0 0 *
        (pentagonalFactorB 2 t 0 0 t 2)ᵀ := by
  rw [pentagonalFactor_mul_apply, ← Matrix.ext_iff]
  refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;>
    simp only [pentagonalWitness, pentagonalCongrMat, of_apply, cons_val_zero, cons_val_one,
      Matrix.cons_val] <;> ring

/-- For every `t ≥ 0`, the witness matrix `pentagonalWitness t` is Lorentzian. -/
theorem isLorentzian_pentagonalWitness {t : ℝ} (ht : 0 ≤ t) :
    IsLorentzian (pentagonalWitness t) := by
  rw [pentagonalWitness_eq_congr t]
  exact isLorentzian_pentagonalFactorC_zero.congr fun i j ↦ by
    rw [← pentagonalWitness_eq_congr t]; exact pentagonalWitness_nonneg ht i j

private lemma pentagonalWitness_ratio_val {t : ℝ} (ht : 0 < t) :
    (pentagonalWitness t 0 1 * pentagonalWitness t 0 2 * pentagonalWitness t 1 2 *
      pentagonalWitness t 3 3 * pentagonalWitness t 3 4 * pentagonalWitness t 4 4) /
    (pentagonalWitness t 0 3 * pentagonalWitness t 0 4 * pentagonalWitness t 1 3 *
      pentagonalWitness t 1 4 * pentagonalWitness t 2 3 * pentagonalWitness t 2 4) =
      16 * (1 + t) / (2 + t) ^ 2 := by
  change (1 * 1 * 1 * (4 * t) * (4 + 4 * t) * (4 * t)) /
    (t * (2 + t) * 2 * 2 * (2 + t) * t) = 16 * (1 + t) / (2 + t) ^ 2
  have ht0 : t ≠ 0 := ne_of_gt ht; have ht2 : 2 + t ≠ 0 := by linarith
  field_simp [ht0, ht2]; ring

/-- As `t → 0⁺`, the pentagonal ratio evaluated on `pentagonalWitness t` converges to `4`. -/
theorem pentagonalWitness_ratio_tendsto :
    Tendsto (fun t ↦
      (pentagonalWitness t 0 1 * pentagonalWitness t 0 2 * pentagonalWitness t 1 2 *
        pentagonalWitness t 3 3 * pentagonalWitness t 3 4 * pentagonalWitness t 4 4) /
      (pentagonalWitness t 0 3 * pentagonalWitness t 0 4 * pentagonalWitness t 1 3 *
        pentagonalWitness t 1 4 * pentagonalWitness t 2 3 * pentagonalWitness t 2 4))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 4) := by
  rw [tendsto_congr'
    (eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ pentagonalWitness_ratio_val ht)]
  have hcont : ContinuousAt (fun t : ℝ ↦ 16 * (1 + t) / (2 + t) ^ 2) 0 :=
    (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
      ((continuousAt_const.add continuousAt_id).pow 2) (by norm_num)
  rw [← show (16 : ℝ) * (1 + 0) / (2 + 0) ^ 2 = 4 by norm_num]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-! ### Block Congruence Factorization -/

/-- Every symmetric `5 × 5` matrix `A` whose leading `3 × 3` principal submatrix equals
`[[0, 1, 1], [1, 0, 1], [1, 1, 0]]` admits a unique congruence factorization `A = B * C * Bᵀ`
with `B = pentagonalFactorB …` and `C = pentagonalFactorC …`. -/
theorem existsUnique_pentagonal_factors {A : Matrix (Fin 5) (Fin 5) ℝ}
    (hSymm : A.IsSymm) (h00 : A 0 0 = 0) (h01 : A 0 1 = 1) (h02 : A 0 2 = 1)
    (h11 : A 1 1 = 0) (h12 : A 1 2 = 1) (h22 : A 2 2 = 0) :
    ∃! p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
      A = pentagonalFactorB p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2 *
        pentagonalFactorC p.2.2.1 p.2.2.2.1 p.2.2.2.2 *
        (pentagonalFactorB p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2)ᵀ := by
  let b14 := (-A 0 3 + A 1 3 + A 2 3) / 2; let b24 := (A 0 3 - A 1 3 + A 2 3) / 2
  let b34 := (A 0 3 + A 1 3 - A 2 3) / 2; let b15 := (-A 0 4 + A 1 4 + A 2 4) / 2
  let b25 := (A 0 4 - A 1 4 + A 2 4) / 2; let b35 := (A 0 4 + A 1 4 - A 2 4) / 2
  let c44 := A 3 3 - (2 * b14 * b24 + 2 * b14 * b34 + 2 * b24 * b34)
  let c45 := A 3 4 - (b14 * b25 + b14 * b35 + b24 * b15 + b24 * b35 + b34 * b15 + b34 * b25)
  let c55 := A 4 4 - (2 * b15 * b25 + 2 * b15 * b35 + 2 * b25 * b35)
  refine ⟨((b14, b24, b34), (b15, b25, b35), (c44, c45, c55)), ?_, ?_⟩
  · dsimp only; rw [pentagonalFactor_mul_apply, ← Matrix.ext_iff]
    have hs : ∀ a b, A b a = A a b := fun a b ↦ hSymm.apply a b
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5 ?_ ?_ ?_ ?_ ?_ <;>
      simp only [pentagonalCongrMat, of_apply, cons_val_zero, cons_val_one, Matrix.cons_val,
        b14, b24, b34, b15, b25, b35, c44, c45, c55] <;>
      first
      | exact h00 | exact h01 | exact h02 | exact h11 | exact h12 | exact h22
      | (rw [hs]; first | exact h01 | exact h02 | exact h12 | ring)
  · rintro ⟨⟨x14, x24, x34⟩, ⟨x15, x25, x35⟩, ⟨y44, y45, y55⟩⟩ hA
    dsimp only at hA; rw [pentagonalFactor_mul_apply] at hA
    have hij := fun a b ↦ congrFun (congrFun hA a) b
    have h03 := hij 0 3; have h13 := hij 1 3; have h23 := hij 2 3
    have h04 := hij 0 4; have h14 := hij 1 4; have h24 := hij 2 4
    have h33 := hij 3 3; have h34 := hij 3 4; have h44 := hij 4 4
    simp only [pentagonalCongrMat, of_apply, cons_val_zero, cons_val_one, Matrix.cons_val]
      at h03 h13 h23 h04 h14 h24 h33 h34 h44
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :
        x14 = b14 ∧ x24 = b24 ∧ x34 = b34 ∧ x15 = b15 ∧ x25 = b25 ∧ x35 = b35 :=
      ⟨by dsimp only [b14]; linarith, by dsimp only [b24]; linarith, by dsimp only [b34]; linarith,
       by dsimp only [b15]; linarith, by dsimp only [b25]; linarith, by dsimp only [b35]; linarith⟩
    simp only [show y44 = c44 by dsimp only [c44]; linarith,
      show y45 = c45 by dsimp only [c45]; linarith, show y55 = c55 by dsimp only [c55]; linarith]

/-! ### `2 × 2` Lorentzian Plus Negative Semidefinite Entry-Product Monotonicity -/

private lemma negSemidef_quad_two {M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hM₂ : (-M₂).PosSemidef) (x0 x1 : ℝ) :
    M₂ 0 0 * x0 ^ 2 + 2 * M₂ 0 1 * x0 * x1 + M₂ 1 1 * x1 ^ 2 ≤ 0 := by
  have hsymm : M₂ 1 0 = M₂ 0 1 := by
    have hH := hM₂.1
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, neg_inj] at hH
    exact congrFun (congrFun hH 0) 1
  have h := hM₂.dotProduct_mulVec_nonneg ![x0, x1]
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.neg_apply,
    cons_val_zero, cons_val_one, hsymm] at h; linarith

private lemma negSemidef_two_entries {M₂ : Matrix (Fin 2) (Fin 2) ℝ} (hM₂ : (-M₂).PosSemidef) :
    M₂ 0 0 ≤ 0 ∧ M₂ 1 1 ≤ 0 ∧ (M₂ 0 1) ^ 2 ≤ M₂ 0 0 * M₂ 1 1 := by
  set α := M₂ 0 0; set β := M₂ 0 1; set γ := M₂ 1 1
  have hq : ∀ x0 x1 : ℝ, 0 ≤ -α * x0 ^ 2 - 2 * β * x0 * x1 - γ * x1 ^ 2 := fun x0 x1 ↦ by
    linarith [negSemidef_quad_two hM₂ x0 x1]
  refine ⟨by linarith [hq 1 0], by linarith [hq 0 1], ?_⟩
  by_cases hγ0 : γ = 0
  · have hβ0 : β = 0 := by
      by_contra hne; have h := hq 1 ((-α + 1) / (2 * β)); rw [hγ0] at h
      have hc : -α * 1 ^ 2 - 2 * β * 1 * ((-α + 1) / (2 * β)) -
          0 * ((-α + 1) / (2 * β)) ^ 2 = -1 := by
        rw [zero_mul, sub_zero, one_pow, mul_one, mul_one]; field_simp [hne]; ring
      linarith
    rw [hγ0, hβ0]; norm_num
  · have h := hq (-γ) β
    rw [show -α * (-γ) ^ 2 - 2 * β * (-γ) * β - γ * β ^ 2 = (-γ) * (α * γ - β ^ 2) by ring] at h
    nlinarith [neg_pos.mpr (lt_of_le_of_ne (by linarith [hq 0 1]) hγ0)]

/-- Adding a negative semidefinite `2 × 2` matrix `M₂` to a `2 × 2` Lorentzian matrix `M₁` while
preserving entrywise nonnegativity of `M₁ + M₂` does not increase the product of the
upper-triangular entries:
`(M₁ 0 0 + M₂ 0 0) * (M₁ 0 1 + M₂ 0 1) * (M₁ 1 1 + M₂ 1 1) ≤ M₁ 0 0 * M₁ 0 1 * M₁ 1 1`. -/
theorem two_by_two_lorentzian_add_negSemidef_prod_le {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hM₁ : IsLorentzian M₁) (hM₂ : (-M₂).PosSemidef) (hnn : ∀ i j, 0 ≤ (M₁ + M₂) i j) :
    (M₁ 0 0 + M₂ 0 0) * (M₁ 0 1 + M₂ 0 1) * (M₁ 1 1 + M₂ 1 1) ≤ M₁ 0 0 * M₁ 0 1 * M₁ 1 1 := by
  set μ := M₁ 0 0; set ν := M₁ 0 1; set ξ := M₁ 1 1
  set α := M₂ 0 0; set β := M₂ 0 1; set γ := M₂ 1 1
  have hμ : 0 ≤ μ + α := hnn 0 0; have hν : 0 ≤ ν + β := hnn 0 1; have hξ : 0 ≤ ξ + γ := hnn 1 1
  have hμ0 : 0 ≤ μ := hM₁.nonneg 0 0; have hν0 : 0 ≤ ν := hM₁.nonneg 0 1
  have hξ0 : 0 ≤ ξ := hM₁.nonneg 1 1; have hdet₁ : μ * ξ ≤ ν ^ 2 := hM₁.two_by_two_det_nonpos
  obtain ⟨hα, hγ, hdet₂⟩ := negSemidef_two_entries hM₂
  by_cases hβ : β ≤ 0
  · exact mul_le_mul (mul_le_mul (by linarith) (by linarith) hν (by linarith))
      (by linarith) hξ (mul_nonneg hμ0 hν0)
  · push Not at hβ; set a := -α; set c := -γ
    have ha0 : 0 ≤ a := neg_nonneg.mpr hα; have hc0 : 0 ≤ c := neg_nonneg.mpr hγ
    have hac : β ^ 2 ≤ a * c := by
      linarith only [hdet₂, show a * c = α * γ by dsimp only [a, c]; ring]
    have hμa : 0 ≤ μ - a := by dsimp only [a]; linarith
    have hξc : 0 ≤ ξ - c := by dsimp only [c]; linarith
    have hsqrt_ac : β ≤ Real.sqrt (a * c) :=
      (Real.le_sqrt (le_of_lt hβ) (mul_nonneg ha0 hc0)).mpr hac
    have hsqrt_rem : Real.sqrt ((μ - a) * (ξ - c)) ≤ ν := (Real.sqrt_le_iff).mpr
      ⟨hν0, le_trans (mul_le_mul (sub_le_self μ ha0) (sub_le_self ξ hc0) hξc hμ0) hdet₁⟩
    set p := Real.sqrt (a * (ξ - c)); set q := Real.sqrt (c * (μ - a))
    have hlin_ge : 2 * β * Real.sqrt ((μ - a) * (ξ - c)) ≤ a * ξ + c * μ - a * c := by
      have hpq_eq : p * q = Real.sqrt (a * c) * Real.sqrt ((μ - a) * (ξ - c)) := by
        rw [← Real.sqrt_mul (mul_nonneg ha0 hξc),
          show a * (ξ - c) * (c * (μ - a)) = a * c * ((μ - a) * (ξ - c)) by ring,
          Real.sqrt_mul (mul_nonneg ha0 hc0)]
      have h1 : β * Real.sqrt ((μ - a) * (ξ - c)) ≤ p * q := by
        rw [hpq_eq]; exact mul_le_mul_of_nonneg_right hsqrt_ac (Real.sqrt_nonneg _)
      have h2 : a * ξ + c * μ - a * c = p ^ 2 + q ^ 2 + a * c := by
        rw [Real.sq_sqrt (mul_nonneg ha0 hξc), Real.sq_sqrt (mul_nonneg hc0 hμa)]; ring
      linarith [two_mul_le_add_sq p q, mul_nonneg ha0 hc0]
    have hlin_nn : 0 ≤ a * ξ + c * μ - a * c := by
      rw [show a * ξ + c * μ - a * c = a * (ξ - c) + c * μ by ring]; positivity
    have hrem_nn : 0 ≤ (μ - a) * (ξ - c) := mul_nonneg hμa hξc
    have hstep1 : 2 * β * ((μ - a) * (ξ - c)) =
        (2 * β * Real.sqrt ((μ - a) * (ξ - c))) * Real.sqrt ((μ - a) * (ξ - c)) := by
      conv_rhs => rw [mul_assoc, Real.mul_self_sqrt hrem_nn]
    have hres : (μ - a) * (ν + β) * (ξ - c) ≤ μ * ν * ξ := by
      linarith [mul_le_mul hlin_ge hsqrt_rem (Real.sqrt_nonneg _) hlin_nn,
        mul_nonneg (le_of_lt hβ) hrem_nn,
        show μ * ν * ξ - (μ - a) * (ν + β) * (ξ - c) =
          (a * ξ + c * μ - a * c) * ν - β * ((μ - a) * (ξ - c)) by ring]
    rwa [show μ - a = μ + α by dsimp only [a]; ring,
      show ξ - c = ξ + γ by dsimp only [c]; ring] at hres

/-! ### The Six-Variable Algebraic Inequality -/

private def pentX (x1 x2 x3 : ℝ) : ℝ :=
  2 * x1 * x2 + 2 * x1 * x3 + 2 * x2 * x3 - x1 ^ 2 - x2 ^ 2 - x3 ^ 2
private def pentZ (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ :=
  x1 * (y2 + y3 - y1) + x2 * (y1 + y3 - y2) + x3 * (y1 + y2 - y3)
private def IsTriTriple (a b c : ℝ) : Prop := a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b
private lemma isTriTriple_cyc {a b c : ℝ} (h : IsTriTriple a b c) : IsTriTriple c a b :=
  ⟨by linarith [h.2.2], by linarith [h.1], by linarith [h.2.1]⟩
private lemma isTriTriple_swap12 {a b c : ℝ} (h : IsTriTriple a b c) : IsTriTriple b a c :=
  ⟨by linarith [h.2.1], by linarith [h.1], by linarith [h.2.2]⟩
private lemma isTriTriple_swap23 {a b c : ℝ} (h : IsTriTriple a b c) : IsTriTriple a c b :=
  ⟨by linarith [h.1], by linarith [h.2.2], by linarith [h.2.1]⟩
private lemma pentX_cyc (a b c : ℝ) : pentX c a b = pentX a b c := by dsimp only [pentX]; ring
private lemma pentX_swap12 (a b c : ℝ) : pentX b a c = pentX a b c := by dsimp only [pentX]; ring
private lemma pentX_swap23 (a b c : ℝ) : pentX a c b = pentX a b c := by dsimp only [pentX]; ring
private lemma pentZ_symm (a1 a2 a3 b1 b2 b3 : ℝ) :
    pentZ a1 a2 a3 b1 b2 b3 = pentZ b1 b2 b3 a1 a2 a3 := by dsimp only [pentZ]; ring
private lemma pentZ_cyc (a1 a2 a3 b1 b2 b3 : ℝ) :
    pentZ a3 a1 a2 b3 b1 b2 = pentZ a1 a2 a3 b1 b2 b3 := by dsimp only [pentZ]; ring
private lemma pentZ_swap12 (a1 a2 a3 b1 b2 b3 : ℝ) :
    pentZ a2 a1 a3 b2 b1 b3 = pentZ a1 a2 a3 b1 b2 b3 := by dsimp only [pentZ]; ring
private lemma pentZ_swap23 (a1 a2 a3 b1 b2 b3 : ℝ) :
    pentZ a1 a3 a2 b1 b3 b2 = pentZ a1 a2 a3 b1 b2 b3 := by dsimp only [pentZ]; ring

private lemma pentZ_swap23_le {x1 x2 x3 y1 y2 y3 : ℝ} (hx : x3 ≤ x2) (hy : y3 ≤ y2) :
    pentZ x1 x2 x3 y1 y2 y3 ≤ pentZ x1 x2 x3 y1 y3 y2 := by
  have hid : pentZ x1 x2 x3 y1 y3 y2 - pentZ x1 x2 x3 y1 y2 y3 = 2 * (x2 - x3) * (y2 - y3) := by
    dsimp only [pentZ]; ring
  linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr hx))
    (sub_nonneg.mpr hy)]

private lemma hsos_half_pos {a1 a3 b1 b2 b3 : ℝ}
    (ha1 : 0 < a1) (ha3 : 0 < a3) (hb1 : 0 ≤ b1)
    (hb12 : 0 < b1 + b2) (hb13 : 0 < b1 + b3) (hb23 : 0 < b2 + b3) :
    0 < a1 ^ 2 * a3 * b1 ^ 2 * b2 + a1 ^ 2 * a3 * b1 ^ 2 * b3 +
      a1 * a3 ^ 2 * b2 * b3 ^ 2 + a1 * a3 ^ 2 * b1 * b3 ^ 2 := by
  rw [show a1 ^ 2 * a3 * b1 ^ 2 * b2 + a1 ^ 2 * a3 * b1 ^ 2 * b3 +
      a1 * a3 ^ 2 * b2 * b3 ^ 2 + a1 * a3 ^ 2 * b1 * b3 ^ 2 =
      a1 * a3 * (a1 * b1 ^ 2 * (b2 + b3) + a3 * b3 ^ 2 * (b1 + b2)) by ring]
  refine mul_pos (mul_pos ha1 ha3) ?_
  by_cases hb1_0 : b1 = 0
  · have hb3_pos : 0 < b3 := by linarith
    positivity
  · have hb1_pos : 0 < b1 := lt_of_le_of_ne hb1 (Ne.symm hb1_0)
    positivity

private lemma pentagonal_hard_inequality_of_triangle {x1 x2 x3 y1 y2 y3 : ℝ}
    (htx : IsTriTriple x1 x2 x3) (hty : IsTriTriple y1 y2 y3)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) :
    pentX x1 x2 x3 * pentX y1 y2 y3 * pentZ x1 x2 x3 y1 y2 y3 <
      32 * x1 * x2 * x3 * y1 * y2 * y3 := by
  set u1 := x2 + x3 - x1; set u2 := x1 + x3 - x2; set u3 := x1 + x2 - x3
  set v1 := y2 + y3 - y1; set v2 := y1 + y3 - y2; set v3 := y1 + y2 - y3
  have hu1 : 0 ≤ u1 := sub_nonneg.mpr htx.1; have hu2 : 0 ≤ u2 := sub_nonneg.mpr htx.2.1
  have hu3 : 0 ≤ u3 := sub_nonneg.mpr htx.2.2; have hv1 : 0 ≤ v1 := sub_nonneg.mpr hty.1
  have hv2 : 0 ≤ v2 := sub_nonneg.mpr hty.2.1; have hv3 : 0 ≤ v3 := sub_nonneg.mpr hty.2.2
  have hu12 : 0 < u1 + u2 := by dsimp only [u1, u2]; linarith
  have hu13 : 0 < u1 + u3 := by dsimp only [u1, u3]; linarith
  have hu23 : 0 < u2 + u3 := by dsimp only [u2, u3]; linarith
  have hv12 : 0 < v1 + v2 := by dsimp only [v1, v2]; linarith
  have hv13 : 0 < v1 + v3 := by dsimp only [v1, v3]; linarith
  have hv23 : 0 < v2 + v3 := by dsimp only [v2, v3]; linarith
  have hscale : 64 * (32 * x1 * x2 * x3 * y1 * y2 * y3 -
      pentX x1 x2 x3 * pentX y1 y2 y3 * pentZ x1 x2 x3 y1 y2 y3) =
      32 * (u2 * v2 * (u1 * v1 - u3 * v3) ^ 2 + u1 ^ 2 * u3 * v1 ^ 2 * v2 +
        u1 ^ 2 * u2 * v1 ^ 2 * v3 + u1 ^ 2 * u3 * v1 ^ 2 * v3 + u1 * u2 ^ 2 * v1 * v2 ^ 2 +
        u2 ^ 2 * u3 * v1 * v2 ^ 2 + u1 * u2 ^ 2 * v2 ^ 2 * v3 + u2 ^ 2 * u3 * v2 ^ 2 * v3 +
        u1 * u3 ^ 2 * v2 * v3 ^ 2 + u1 * u3 ^ 2 * v1 * v3 ^ 2 + u2 * u3 ^ 2 * v1 * v3 ^ 2) := by
    dsimp only [u1, u2, u3, v1, v2, v3, pentX, pentZ]; ring
  have hpos : 0 < u2 * v2 * (u1 * v1 - u3 * v3) ^ 2 + u1 ^ 2 * u3 * v1 ^ 2 * v2 +
      u1 ^ 2 * u2 * v1 ^ 2 * v3 + u1 ^ 2 * u3 * v1 ^ 2 * v3 + u1 * u2 ^ 2 * v1 * v2 ^ 2 +
      u2 ^ 2 * u3 * v1 * v2 ^ 2 + u1 * u2 ^ 2 * v2 ^ 2 * v3 + u2 ^ 2 * u3 * v2 ^ 2 * v3 +
      u1 * u3 ^ 2 * v2 * v3 ^ 2 + u1 * u3 ^ 2 * v1 * v3 ^ 2 + u2 * u3 ^ 2 * v1 * v3 ^ 2 := by
    by_cases hu2_0 : u2 = 0
    · rw [hu2_0]
      linarith [hsos_half_pos (show 0 < u1 by linarith) (show 0 < u3 by linarith)
        hv1 hv12 hv13 hv23]
    by_cases hv2_0 : v2 = 0
    · rw [hv2_0]
      linarith [hsos_half_pos (show 0 < v1 by linarith) (show 0 < v3 by linarith)
        hu1 hu12 hu13 hu23]
    have hu2_pos : 0 < u2 := lt_of_le_of_ne hu2 (Ne.symm hu2_0)
    have hv2_pos : 0 < v2 := lt_of_le_of_ne hv2 (Ne.symm hv2_0)
    have hid : (u1 + u3) * u2 ^ 2 * (v1 + v3) * v2 ^ 2 =
        u1 * u2 ^ 2 * v1 * v2 ^ 2 + u2 ^ 2 * u3 * v1 * v2 ^ 2 +
        u1 * u2 ^ 2 * v2 ^ 2 * v3 + u2 ^ 2 * u3 * v2 ^ 2 * v3 := by ring
    have hmid_pos : 0 < (u1 + u3) * u2 ^ 2 * (v1 + v3) * v2 ^ 2 := by positivity
    have hrest_nn : 0 ≤ u2 * v2 * (u1 * v1 - u3 * v3) ^ 2 + u1 ^ 2 * u3 * v1 ^ 2 * v2 +
        u1 ^ 2 * u2 * v1 ^ 2 * v3 + u1 ^ 2 * u3 * v1 ^ 2 * v3 + u1 * u3 ^ 2 * v2 * v3 ^ 2 +
        u1 * u3 ^ 2 * v1 * v3 ^ 2 + u2 * u3 ^ 2 * v1 * v3 ^ 2 := by positivity
    linarith
  linarith [mul_pos (by norm_num : (0 : ℝ) < 32) hpos]

private lemma pentagonal_hard_inequality_clamp_ordered {x1 x2 x3 y1 y2 y3 : ℝ}
    (hx2 : 0 < x2) (hx3 : 0 < x3) (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hgt : x2 + x3 < x1) (hx23 : x3 ≤ x2) (hy23 : y2 ≤ y3)
    (hY : 0 ≤ pentX y1 y2 y3) (hZ : 0 ≤ pentZ x1 x2 x3 y1 y2 y3) :
    pentX x1 x2 x3 * pentX y1 y2 y3 * pentZ x1 x2 x3 y1 y2 y3 ≤
      (x1 / (x2 + x3)) *
        (pentX (x2 + x3) x2 x3 * pentX y1 y2 y3 * pentZ (x2 + x3) x2 x3 y1 y2 y3)
      ∧ 0 ≤ pentX (x2 + x3) x2 x3 ∧ 0 ≤ pentZ (x2 + x3) x2 x3 y1 y2 y3 := by
  have hx1 : 0 < x1 := by linarith
  have hx1' : 0 < x2 + x3 := by linarith
  have hX'_pos : 0 < pentX (x2 + x3) x2 x3 := by
    rw [show pentX (x2 + x3) x2 x3 = 4 * x2 * x3 by dsimp only [pentX]; ring]; positivity
  have hX_le : pentX x1 x2 x3 ≤ pentX (x2 + x3) x2 x3 := by
    linarith [show pentX (x2 + x3) x2 x3 - pentX x1 x2 x3 = (x1 - x2 - x3) ^ 2 by
      dsimp only [pentX]; ring, sq_nonneg (x1 - x2 - x3)]
  have hZ'_pos : 0 < pentZ (x2 + x3) x2 x3 y1 y2 y3 := by
    rw [show pentZ (x2 + x3) x2 x3 y1 y2 y3 = 2 * (x3 * y2 + x2 * y3) by
      dsimp only [pentZ]; ring]; positivity
  have hZ_div : pentZ x1 x2 x3 y1 y2 y3 / x1 ≤ pentZ (x2 + x3) x2 x3 y1 y2 y3 / (x2 + x3) := by
    rw [div_le_div_iff₀ hx1 hx1']
    have hcoeff : 0 < x2 * (y1 + y3 - y2) + x3 * (y1 + y2 - y3) := by
      linarith [show x2 * (y1 + y3 - y2) + x3 * (y1 + y2 - y3) =
          (x2 + x3) * y1 + (x2 - x3) * (y3 - y2) by ring,
        mul_pos hx1' hy1, mul_nonneg (sub_nonneg.mpr hx23) (sub_nonneg.mpr hy23)]
    linarith [show pentZ (x2 + x3) x2 x3 y1 y2 y3 * x1 - pentZ x1 x2 x3 y1 y2 y3 * (x2 + x3) =
        (x1 - (x2 + x3)) * (x2 * (y1 + y3 - y2) + x3 * (y1 + y2 - y3)) by dsimp only [pentZ]; ring,
      mul_pos (sub_pos.mpr hgt) hcoeff]
  refine ⟨?_, le_of_lt hX'_pos, le_of_lt hZ'_pos⟩
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_right hX_le hY) hZ_div (div_nonneg hZ (le_of_lt hx1))
      (mul_nonneg (le_of_lt hX'_pos) hY)) (le_of_lt hx1)
  linarith [show x1 * (pentX x1 x2 x3 * pentX y1 y2 y3 * (pentZ x1 x2 x3 y1 y2 y3 / x1)) =
      pentX x1 x2 x3 * pentX y1 y2 y3 * pentZ x1 x2 x3 y1 y2 y3 by field_simp [ne_of_gt hx1],
    show x1 * (pentX (x2 + x3) x2 x3 * pentX y1 y2 y3 *
        (pentZ (x2 + x3) x2 x3 y1 y2 y3 / (x2 + x3))) =
      (x1 / (x2 + x3)) * (pentX (x2 + x3) x2 x3 * pentX y1 y2 y3 *
        pentZ (x2 + x3) x2 x3 y1 y2 y3) by ring]

private lemma pentagonal_hard_inequality_reduce_first {P : ℝ → ℝ → ℝ → Prop}
    (hP_cyc : ∀ a b c, P a b c → P c a b) (hP_swap12 : ∀ a b c, P a b c → P b a c)
    (hP_swap23 : ∀ a b c, P a b c → P a c b)
    (hbase : ∀ z1 z2 z3 w1 w2 w3 : ℝ, 0 < z1 → 0 < z2 → 0 < z3 →
      0 < w1 → 0 < w2 → 0 < w3 → IsTriTriple z1 z2 z3 → P w1 w2 w3 →
      0 ≤ pentX z1 z2 z3 → 0 ≤ pentX w1 w2 w3 → 0 ≤ pentZ z1 z2 z3 w1 w2 w3 →
      pentX z1 z2 z3 * pentX w1 w2 w3 * pentZ z1 z2 z3 w1 w2 w3 <
        32 * z1 * z2 * z3 * w1 * w2 * w3)
    {x1 x2 x3 y1 y2 y3 : ℝ}
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hPy : P y1 y2 y3)
    (hX : 0 ≤ pentX x1 x2 x3) (hY : 0 ≤ pentX y1 y2 y3) (hZ : 0 ≤ pentZ x1 x2 x3 y1 y2 y3) :
    pentX x1 x2 x3 * pentX y1 y2 y3 * pentZ x1 x2 x3 y1 y2 y3 <
      32 * x1 * x2 * x3 * y1 * y2 * y3 := by
  have clamp_first : ∀ a1 a2 a3 b1 b2 b3 : ℝ,
      0 < a1 → 0 < a2 → 0 < a3 → 0 < b1 → 0 < b2 → 0 < b3 → a2 + a3 < a1 → P b1 b2 b3 →
      0 ≤ pentX a1 a2 a3 → 0 ≤ pentX b1 b2 b3 → 0 ≤ pentZ a1 a2 a3 b1 b2 b3 →
      pentX a1 a2 a3 * pentX b1 b2 b3 * pentZ a1 a2 a3 b1 b2 b3 <
        32 * a1 * a2 * a3 * b1 * b2 * b3 := by
    intro a1 a2 a3 b1 b2 b3 ha1 ha2 ha3 hb1 hb2 hb3 hgt hPb hXa hYb hZab
    have clamp_ord : ∀ u2 u3 v2 v3 : ℝ,
        0 < u2 → 0 < u3 → 0 < v2 → 0 < v3 → u2 + u3 < a1 → u3 ≤ u2 → P b1 v2 v3 →
        0 ≤ pentX a1 u2 u3 → 0 ≤ pentX b1 v2 v3 → 0 ≤ pentZ a1 u2 u3 b1 v2 v3 →
        pentX a1 u2 u3 * pentX b1 v2 v3 * pentZ a1 u2 u3 b1 v2 v3 <
          32 * a1 * u2 * u3 * b1 * v2 * v3 := by
      intro u2 u3 v2 v3 hu2 hu3 hv2 hv3 hgt' hu23 hPv hXu hYv hZuv
      have step_v : ∀ c2 c3 : ℝ, 0 < c2 → 0 < c3 → c2 ≤ c3 → P b1 c2 c3 →
          0 ≤ pentX b1 c2 c3 → 0 ≤ pentZ a1 u2 u3 b1 c2 c3 →
          pentX a1 u2 u3 * pentX b1 c2 c3 * pentZ a1 u2 u3 b1 c2 c3 <
            32 * a1 * u2 * u3 * b1 * c2 * c3 := fun c2 c3 hc2 hc3 hc23 hPc hYc hZuc ↦ by
        obtain ⟨hstep, hX'nn, hZ'nn⟩ :=
          pentagonal_hard_inequality_clamp_ordered hu2 hu3 hb1 hc2 hc3 hgt' hu23 hc23 hYc hZuc
        have hb0 := hbase (u2 + u3) u2 u3 b1 c2 c3 (add_pos hu2 hu3) hu2 hu3 hb1 hc2 hc3
          ⟨le_rfl, by linarith, by linarith⟩ hPc hX'nn hYc hZ'nn
        linarith [mul_lt_mul_of_pos_left hb0 (div_pos ha1 (add_pos hu2 hu3)),
          show (a1 / (u2 + u3)) * (32 * (u2 + u3) * u2 * u3 * b1 * c2 * c3) =
            32 * a1 * u2 * u3 * b1 * c2 * c3 by field_simp [ne_of_gt (add_pos hu2 hu3)]]
      by_cases hv23 : v2 ≤ v3
      · exact step_v v2 v3 hv2 hv3 hv23 hPv hYv hZuv
      · push Not at hv23
        have hZ_le := pentZ_swap23_le (x1 := a1) (y1 := b1) hu23 (le_of_lt hv23)
        have hres := step_v v3 v2 hv3 hv2 (le_of_lt hv23) (hP_swap23 b1 v2 v3 hPv)
          (by rwa [pentX_swap23 b1 v2 v3]) (le_trans hZuv hZ_le)
        have hprod_le : pentX a1 u2 u3 * pentX b1 v2 v3 * pentZ a1 u2 u3 b1 v2 v3 ≤
            pentX a1 u2 u3 * pentX b1 v3 v2 * pentZ a1 u2 u3 b1 v3 v2 := by
          rw [pentX_swap23 b1 v2 v3]; exact mul_le_mul_of_nonneg_left hZ_le (mul_nonneg hXu hYv)
        linarith [show 32 * a1 * u2 * u3 * b1 * v3 * v2 = 32 * a1 * u2 * u3 * b1 * v2 * v3 by ring]
    by_cases ha23 : a3 ≤ a2
    · exact clamp_ord a2 a3 b2 b3 ha2 ha3 hb2 hb3 hgt ha23 hPb hXa hYb hZab
    · push Not at ha23
      have hres := clamp_ord a3 a2 b3 b2 ha3 ha2 hb3 hb2 (by linarith) (le_of_lt ha23)
        (hP_swap23 b1 b2 b3 hPb) (by rwa [pentX_swap23 a1 a2 a3])
        (by rwa [pentX_swap23 b1 b2 b3]) (by rwa [pentZ_swap23 a1 a2 a3 b1 b2 b3])
      rw [pentX_swap23 a1 a2 a3, pentX_swap23 b1 b2 b3, pentZ_swap23 a1 a2 a3 b1 b2 b3] at hres
      linarith [show 32 * a1 * a3 * a2 * b1 * b3 * b2 = 32 * a1 * a2 * a3 * b1 * b2 * b3 by ring]
  by_cases htx1 : x1 ≤ x2 + x3
  · by_cases htx2 : x2 ≤ x1 + x3
    · by_cases htx3 : x3 ≤ x1 + x2
      · exact hbase x1 x2 x3 y1 y2 y3 hx1 hx2 hx3 hy1 hy2 hy3 ⟨htx1, htx2, htx3⟩ hPy hX hY hZ
      · push Not at htx3
        have h := clamp_first x3 x1 x2 y3 y1 y2 hx3 hx1 hx2 hy3 hy1 hy2 htx3
          (hP_cyc y1 y2 y3 hPy) (by rwa [pentX_cyc x1 x2 x3]) (by rwa [pentX_cyc y1 y2 y3])
          (by rwa [pentZ_cyc x1 x2 x3 y1 y2 y3])
        rw [pentX_cyc x1 x2 x3, pentX_cyc y1 y2 y3, pentZ_cyc x1 x2 x3 y1 y2 y3] at h
        linarith [show 32 * x3 * x1 * x2 * y3 * y1 * y2 = 32 * x1 * x2 * x3 * y1 * y2 * y3 by ring]
    · push Not at htx2
      have h := clamp_first x2 x1 x3 y2 y1 y3 hx2 hx1 hx3 hy2 hy1 hy3 htx2
        (hP_swap12 y1 y2 y3 hPy) (by rwa [pentX_swap12 x1 x2 x3]) (by rwa [pentX_swap12 y1 y2 y3])
        (by rwa [pentZ_swap12 x1 x2 x3 y1 y2 y3])
      rw [pentX_swap12 x1 x2 x3, pentX_swap12 y1 y2 y3, pentZ_swap12 x1 x2 x3 y1 y2 y3] at h
      linarith [show 32 * x2 * x1 * x3 * y2 * y1 * y3 = 32 * x1 * x2 * x3 * y1 * y2 * y3 by ring]
  · push Not at htx1
    exact clamp_first x1 x2 x3 y1 y2 y3 hx1 hx2 hx3 hy1 hy2 hy3 htx1 hPy hX hY hZ

/-- For strictly positive real numbers `x₁, x₂, x₃, y₁, y₂, y₃`, if
`X = 2 x₁ x₂ + 2 x₁ x₃ + 2 x₂ x₃ - x₁² - x₂² - x₃²`,
`Y = 2 y₁ y₂ + 2 y₁ y₃ + 2 y₂ y₃ - y₁² - y₂² - y₃²`, and
`Z = x₁ (y₂ + y₃ - y₁) + x₂ (y₁ + y₃ - y₂) + x₃ (y₁ + y₂ - y₃)` are all nonnegative, then
`X Y Z < 32 x₁ x₂ x₃ y₁ y₂ y₃`. -/
theorem pentagonal_hard_inequality {x1 x2 x3 y1 y2 y3 : ℝ}
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hX : 0 ≤ 2 * x1 * x2 + 2 * x1 * x3 + 2 * x2 * x3 - x1 ^ 2 - x2 ^ 2 - x3 ^ 2)
    (hY : 0 ≤ 2 * y1 * y2 + 2 * y1 * y3 + 2 * y2 * y3 - y1 ^ 2 - y2 ^ 2 - y3 ^ 2)
    (hZ : 0 ≤ x1 * (y2 + y3 - y1) + x2 * (y1 + y3 - y2) + x3 * (y1 + y2 - y3)) :
    (2 * x1 * x2 + 2 * x1 * x3 + 2 * x2 * x3 - x1 ^ 2 - x2 ^ 2 - x3 ^ 2) *
      (2 * y1 * y2 + 2 * y1 * y3 + 2 * y2 * y3 - y1 ^ 2 - y2 ^ 2 - y3 ^ 2) *
      (x1 * (y2 + y3 - y1) + x2 * (y1 + y3 - y2) + x3 * (y1 + y2 - y3)) <
      32 * x1 * x2 * x3 * y1 * y2 * y3 := by
  change pentX x1 x2 x3 * pentX y1 y2 y3 * pentZ x1 x2 x3 y1 y2 y3 <
    32 * x1 * x2 * x3 * y1 * y2 * y3
  have hright : ∀ a1 a2 a3 b1 b2 b3 : ℝ, 0 < a1 → 0 < a2 → 0 < a3 →
      0 < b1 → 0 < b2 → 0 < b3 → IsTriTriple b1 b2 b3 →
      0 ≤ pentX a1 a2 a3 → 0 ≤ pentX b1 b2 b3 → 0 ≤ pentZ a1 a2 a3 b1 b2 b3 →
      pentX a1 a2 a3 * pentX b1 b2 b3 * pentZ a1 a2 a3 b1 b2 b3 <
        32 * a1 * a2 * a3 * b1 * b2 * b3 :=
    fun a1 a2 a3 b1 b2 b3 ha1 ha2 ha3 hb1 hb2 hb3 htb hXa hYb hZab ↦
      pentagonal_hard_inequality_reduce_first (P := IsTriTriple)
        (fun _ _ _ ↦ isTriTriple_cyc) (fun _ _ _ ↦ isTriTriple_swap12)
        (fun _ _ _ ↦ isTriTriple_swap23)
        (fun _ _ _ _ _ _ hz1 hz2 hz3 hw1 hw2 hw3 htz htw _ _ _ ↦
          pentagonal_hard_inequality_of_triangle htz htw hz1 hz2 hz3 hw1 hw2 hw3)
        ha1 ha2 ha3 hb1 hb2 hb3 htb hXa hYb hZab
  have h := pentagonal_hard_inequality_reduce_first (P := fun _ _ _ ↦ True)
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (fun z1 z2 z3 w1 w2 w3 hz1 hz2 hz3 hw1 hw2 hw3 htz _ hXz hYw hZzw ↦ by
      have h0 := hright w1 w2 w3 z1 z2 z3 hw1 hw2 hw3 hz1 hz2 hz3 htz hYw hXz
        (by rwa [pentZ_symm w1 w2 w3 z1 z2 z3])
      rw [pentZ_symm w1 w2 w3 z1 z2 z3] at h0
      linarith [show 32 * w1 * w2 * w3 * z1 * z2 * z3 = 32 * z1 * z2 * z3 * w1 * w2 * w3 by ring])
    hy1 hy2 hy3 hx1 hx2 hx3 trivial hY hX (by rwa [pentZ_symm y1 y2 y3 x1 x2 x3])
  rw [pentZ_symm y1 y2 y3 x1 x2 x3] at h
  linarith [show 32 * y1 * y2 * y3 * x1 * x2 * x3 = 32 * x1 * x2 * x3 * y1 * y2 * y3 by ring]

/-- Without the nonnegativity assumptions `X, Y, Z ≥ 0`, the strict bound
`X Y Z < 32 x₁ x₂ x₃ y₁ y₂ y₃` fails at the positive tuple `(6, 1, 1, 1, 1, 6)`. -/
theorem pentagonal_hard_inequality_counterexample :
    let x1 : ℝ := 6; let x2 : ℝ := 1; let x3 : ℝ := 1
    let y1 : ℝ := 1; let y2 : ℝ := 1; let y3 : ℝ := 6
    32 * x1 * x2 * x3 * y1 * y2 * y3 ≤
    (2 * x1 * x2 + 2 * x1 * x3 + 2 * x2 * x3 - x1 ^ 2 - x2 ^ 2 - x3 ^ 2) *
      (2 * y1 * y2 + 2 * y1 * y3 + 2 * y2 * y3 - y1 ^ 2 - y2 ^ 2 - y3 ^ 2) *
      (x1 * (y2 + y3 - y1) + x2 * (y1 + y3 - y2) + x3 * (y1 + y2 - y3)) := by norm_num

end Papers.arxiv_2510_25030
