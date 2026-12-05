module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stefano Di Gregorio, Guido Carnevale,
Giuseppe Notarstefano, "Nonlinear MPC for Feedback-Interconnected Systems: a Suboptimal and
Reduced-Order Model Approach", arXiv:2511.19336 (2026-04-02), https://arxiv.org/abs/2511.19336.
Original paper copyright (c) 2026 Stefano Di Gregorio, Guido Carnevale, Giuseppe Notarstefano,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2511_19336/README.md.
-/

public import Papers.arxiv_2511_19336.BoundaryLayer

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Boundary-Layer Quadratic-Variation Counterexample (`arXiv:2511.19336`)

Concrete finite-dimensional system satisfying Assumptions 1–3 of `arXiv:2511.19336` with
`∇G(0) ≠ 0`, refuting the quadratic-variation estimate `\eqref{eq:cU_3}` in Lemma 1 even when
restricted to error pairs arising from `boundaryLayerSet`.

## Main declarations

- `Papers.arxiv_2511_19336.not_lemma_bl_without_gradG_zero`: disproof of both global and
  `boundaryLayerSet`-restricted quadratic variation bounds for a boundary-layer Lyapunov function
  satisfying `\eqref{eq:cU_1}` and `\eqref{eq:cU_2}` when `gradG 0 ≠ 0`.

## Source correspondence

Corresponds to `final_sbm_arxiv_subopt_mpc_.tex`:
- Section 4.1, Lemma 1, `\eqref{eq:cU}`:
  `Papers.arxiv_2511_19336.not_lemma_bl_without_gradG_zero`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2511_19336

section GradGZeroCounterexample

private noncomputable def ceBLVec (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then a else b

@[simp]
private lemma ceBLVec_zero (a b : ℝ) : ceBLVec a b 0 = a := rfl

@[simp]
private lemma ceBLVec_one (a b : ℝ) : ceBLVec a b 1 = b := rfl

@[simp]
private lemma ceBLVec_zero_zero : ceBLVec 0 0 = 0 := by
  ext i; fin_cases i <;> simp

private lemma norm_sq_fin2_eq_bl (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma norm_fin1_eq_abs_bl (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
  nlinarith [norm_nonneg v, abs_nonneg (v 0)]

private lemma abs_coord0_le_norm_fin2_bl (v : EuclideanSpace ℝ (Fin 2)) : |v 0| ≤ ‖v‖ := by
  have hsq : |v 0| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [sq_abs, norm_sq_fin2_eq_bl]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact le_of_sq_le_sq hsq (norm_nonneg v)

private lemma norm_ceBLVec_le_add (a b : ℝ) : ‖ceBLVec a b‖ ≤ |a| + |b| := by
  have hsq : ‖ceBLVec a b‖ ^ 2 ≤ (|a| + |b|) ^ 2 := by
    rw [norm_sq_fin2_eq_bl, ceBLVec_zero, ceBLVec_one]
    nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]
  exact le_of_sq_le_sq hsq (add_nonneg (abs_nonneg a) (abs_nonneg b))

private noncomputable def ceBLScale (k : ℕ) : ℝ := (1 / 16 : ℝ) ^ k

private noncomputable def ceBLPointA (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  ceBLVec (1 + ceBLScale k) (ceBLScale k ^ 2)

private noncomputable def ceBLPointB (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  ceBLVec (1 + 8 * ceBLScale k) 0

private lemma ceBLScale_pos (k : ℕ) : 0 < ceBLScale k := by
  dsimp [ceBLScale]; positivity

private lemma ceBLScale_le (k : ℕ) (hk : 2 ≤ k) : ceBLScale k ≤ 1 / 256 := by
  have h : ceBLScale k ≤ ceBLScale 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  dsimp [ceBLScale] at h ⊢
  linarith [show (1 / 16 : ℝ) ^ 2 = 1 / 256 by norm_num]

private lemma ceBLScale_succ (k : ℕ) : ceBLScale (k + 1) = ceBLScale k / 16 := by
  dsimp [ceBLScale]
  rw [pow_succ]
  ring

private def ceBLSetX : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 = 0 ∨ x 0 = 1}

private def ceBLSetXi : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ξ | (|ξ 0| ≤ 1 / 4 ∧ ξ 1 = 0) ∨ (ξ 0 = 1 ∧ ξ 1 = 0) ∨
    ∃ k : ℕ, 2 ≤ k ∧ (ξ = ceBLPointA k ∨ ξ = ceBLPointB k)}

private noncomputable def ceBLSlow
    (x : EuclideanSpace ℝ (Fin 1)) (_ : EuclideanSpace ℝ (Fin 2))
    (_ : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) : EuclideanSpace ℝ (Fin 1) := x

private noncomputable def ceBLFast
    (ξ : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 1))
    (_ : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  @ite _ (x 0 = 0) (Classical.propDecidable _)
    (@ite _ (|ξ 0| ≤ 1 / 4) (Classical.propDecidable _) (ceBLVec (ξ 0 / 2) 0) 0)
    (@ite _ (ξ 0 ≤ 1) (Classical.propDecidable _) (ceBLVec 1 0)
      (@ite _ (0 < ξ 1) (Classical.propDecidable _) (ceBLVec (1 + 8 * (ξ 0 - 1)) 0)
        (ceBLVec (1 + (ξ 0 - 1) / 128) (((ξ 0 - 1) / 128) ^ 2))))

private noncomputable def ceBLXiEq
    (x : EuclideanSpace ℝ (Fin 1)) (_ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  @ite _ (x 0 = 0) (Classical.propDecidable _) 0 (ceBLVec 1 0)

private noncomputable def ceBLCostG (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖ξ‖ ^ 2 + 1000 * ξ 1

private noncomputable def ceBLGradG (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • ξ + ceBLVec 0 1000

private noncomputable def ceBLOpt
    (z : EuclideanSpace ℝ (Fin (1 * 1))) (_ : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin (1 * 1)) :=
  (1 / 2 : ℝ) • z

private lemma ceBLSetXi_zero_ge_one_of_not_le {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ ceBLSetXi) (hnot : ¬ |ξ 0| ≤ 1 / 4) : 1 ≤ ξ 0 := by
  rcases hξ with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨k, _, rfl | rfl⟩
  · exact absurd h0 hnot
  · linarith
  · have hk := ceBLScale_pos k
    simp [ceBLPointA, hk.le]
  · have hk := ceBLScale_pos k
    simp only [ceBLPointB, ceBLVec_zero]
    linarith

private lemma ceBLSetXi_eq_A_or_B_of_one_lt {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ ceBLSetXi) (hlt : 1 < ξ 0) :
    ∃ k : ℕ, 2 ≤ k ∧ (ξ = ceBLPointA k ∨ ξ = ceBLPointB k) := by
  rcases hξ with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨k, hk, hAB⟩
  · exfalso
    have hle : ξ 0 ≤ 1 / 4 := (le_abs_self (ξ 0)).trans h0
    linarith
  · exfalso; linarith
  · exact ⟨k, hk, hAB⟩

private lemma ceBLFast_zero_of_le {ξ : EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x 0 = 0) (hle : |ξ 0| ≤ 1 / 4) (u : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) :
    ceBLFast ξ x u δ = ceBLVec (ξ 0 / 2) 0 := by
  dsimp only [ceBLFast]
  simp only [hx, hle, ↓reduceIte]

private lemma ceBLFast_zero_of_gt {ξ : EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x 0 = 0) (hgt : ¬ |ξ 0| ≤ 1 / 4) (u : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) :
    ceBLFast ξ x u δ = 0 := by
  dsimp only [ceBLFast]
  simp only [hx, hgt, ↓reduceIte]

private lemma ceBLFast_one_of_le {ξ : EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x 0 ≠ 0) (hle : ξ 0 ≤ 1) (u : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) :
    ceBLFast ξ x u δ = ceBLVec 1 0 := by
  dsimp only [ceBLFast]
  simp only [hx, hle, ↓reduceIte]

private lemma ceBLFast_pointA {k : ℕ} {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x 0 ≠ 0) (u : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) :
    ceBLFast (ceBLPointA k) x u δ = ceBLPointB k := by
  have hk := ceBLScale_pos k
  have h1 : ¬ ceBLPointA k 0 ≤ 1 := by simp [ceBLPointA, hk]
  have h2 : 0 < ceBLPointA k 1 := by simp [ceBLPointA, hk]
  dsimp only [ceBLFast]
  simp only [hx, h1, h2, ↓reduceIte]
  ext i
  fin_cases i <;> simp [ceBLPointA, ceBLPointB]

private lemma ceBLFast_pointB {k : ℕ} {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x 0 ≠ 0) (u : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) :
    ceBLFast (ceBLPointB k) x u δ = ceBLPointA (k + 1) := by
  have hk := ceBLScale_pos k
  have h1 : ¬ ceBLPointB k 0 ≤ 1 := by
    simp only [ceBLPointB, ceBLVec_zero, not_le]
    linarith
  have h2 : ¬ (0 < ceBLPointB k 1) := by simp [ceBLPointB]
  dsimp only [ceBLFast]
  simp only [hx, h1, h2, ↓reduceIte]
  ext i
  fin_cases i <;> simp [ceBLPointA, ceBLPointB, ceBLScale_succ] <;> ring

private lemma ceBLFast_mem_Xi {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ ceBLSetXi)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ ceBLSetX)
    (u : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) :
    ceBLFast ξ x u δ ∈ ceBLSetXi := by
  rcases hx with hx0 | hx1
  · by_cases hle : |ξ 0| ≤ 1 / 4
    · rw [ceBLFast_zero_of_le hx0 hle]
      left
      refine ⟨?_, ceBLVec_one _ _⟩
      rw [ceBLVec_zero, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · rw [ceBLFast_zero_of_gt hx0 hle]
      left
      simp
  · have hxne : x 0 ≠ 0 := by rw [hx1]; norm_num
    by_cases hle : ξ 0 ≤ 1
    · rw [ceBLFast_one_of_le hxne hle]
      right; left; simp
    · obtain ⟨k, hk, rfl | rfl⟩ := ceBLSetXi_eq_A_or_B_of_one_lt hξ (lt_of_not_ge hle)
      · rw [ceBLFast_pointA hxne]
        exact Or.inr (Or.inr ⟨k, hk, Or.inr rfl⟩)
      · rw [ceBLFast_pointB hxne]
        exact Or.inr (Or.inr ⟨k + 1, by omega, Or.inl rfl⟩)

private lemma ceBL_scale_separation (k j : ℕ) :
    ceBLScale k + ceBLScale j ≤ 4 * |ceBLScale k - 8 * ceBLScale j| := by
  have hk0 := ceBLScale_pos k
  have hj0 := ceBLScale_pos j
  by_cases hkj : k < j
  · have hle : ceBLScale j ≤ ceBLScale (k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [ceBLScale_succ] at hle
    have hpos : 0 ≤ ceBLScale k - 8 * ceBLScale j := by linarith
    rw [abs_of_nonneg hpos]
    linarith
  · have hle : ceBLScale k ≤ ceBLScale j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hneg : ceBLScale k - 8 * ceBLScale j ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    linarith

private lemma ceBLFast_x1_sub_vec1_le {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ ceBLSetXi)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ≠ 0) (u : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) :
    ‖ceBLFast ξ x u δ - ceBLVec 1 0‖ ≤ 8 * ‖ξ - ceBLVec 1 0‖ ∧
      ‖ceBLFast ξ x u δ - ceBLVec 1 0‖ ≤ 1 / 4 := by
  by_cases hle : ξ 0 ≤ 1
  · rw [ceBLFast_one_of_le hx hle, sub_self, norm_zero]
    exact ⟨mul_nonneg (by norm_num) (norm_nonneg _), by norm_num⟩
  · obtain ⟨k, hk, rfl | rfl⟩ := ceBLSetXi_eq_A_or_B_of_one_lt hξ (lt_of_not_ge hle)
    · rw [ceBLFast_pointA hx]
      have hk0 := ceBLScale_pos k
      have hk_le := ceBLScale_le k hk
      have hdiff1 : ceBLPointB k - ceBLVec 1 0 = ceBLVec (8 * ceBLScale k) 0 := by
        ext i; fin_cases i <;> simp [ceBLPointB]
      have hlhs : ‖ceBLPointB k - ceBLVec 1 0‖ ≤ 8 * ceBLScale k := by
        rw [hdiff1]
        exact (norm_ceBLVec_le_add _ _).trans_eq (by
          rw [abs_of_nonneg (by positivity), abs_zero, add_zero])
      have hrhs : ceBLScale k ≤ ‖ceBLPointA k - ceBLVec 1 0‖ := by
        have h0 := abs_coord0_le_norm_fin2_bl (ceBLPointA k - ceBLVec 1 0)
        simpa [ceBLPointA, abs_of_nonneg hk0.le] using h0
      exact ⟨hlhs.trans (by linarith), hlhs.trans (by linarith)⟩
    · rw [ceBLFast_pointB hx]
      have hk0 := ceBLScale_pos k
      have hk_le := ceBLScale_le k hk
      have hk10 := ceBLScale_pos (k + 1)
      have hk1_le : ceBLScale (k + 1) ≤ 1 / 4096 := by
        rw [ceBLScale_succ]; linarith
      have hdiff1 : ceBLPointA (k + 1) - ceBLVec 1 0 =
          ceBLVec (ceBLScale (k + 1)) (ceBLScale (k + 1) ^ 2) := by
        ext i; fin_cases i <;> simp [ceBLPointA]
      have hlhs : ‖ceBLPointA (k + 1) - ceBLVec 1 0‖ ≤ 2 * ceBLScale (k + 1) := by
        rw [hdiff1]
        refine (norm_ceBLVec_le_add _ _).trans ?_
        rw [abs_of_nonneg hk10.le, abs_of_nonneg (sq_nonneg _)]
        nlinarith [hk1_le]
      have hrhs : 8 * ceBLScale k ≤ ‖ceBLPointB k - ceBLVec 1 0‖ := by
        have h0 := abs_coord0_le_norm_fin2_bl (ceBLPointB k - ceBLVec 1 0)
        simpa [ceBLPointB, abs_of_nonneg (by positivity : 0 ≤ 8 * ceBLScale k)] using h0
      have hcmp : 2 * ceBLScale (k + 1) ≤ 8 * (8 * ceBLScale k) := by
        rw [ceBLScale_succ]; linarith
      exact ⟨hlhs.trans (hcmp.trans (mul_le_mul_of_nonneg_left hrhs (by norm_num))),
        hlhs.trans (by linarith)⟩

private lemma ceBLFast_x1_AB_lipschitz {k j : ℕ} (hk : 2 ≤ k) (hj : 2 ≤ j)
    {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 2)}
    (h1 : ξ₁ = ceBLPointA k ∨ ξ₁ = ceBLPointB k)
    (h2 : ξ₂ = ceBLPointA j ∨ ξ₂ = ceBLPointB j)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ≠ 0) (u₁ u₂ : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) :
    ‖ceBLFast ξ₁ x u₁ δ - ceBLFast ξ₂ x u₂ δ‖ ≤ 32 * ‖ξ₁ - ξ₂‖ := by
  have hk0 := ceBLScale_pos k
  have hj0 := ceBLScale_pos j
  have hk_le := ceBLScale_le k hk
  have hj_le := ceBLScale_le j hj
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · rw [ceBLFast_pointA hx, ceBLFast_pointA hx]
    have hdiff : ceBLPointB k - ceBLPointB j = ceBLVec (8 * (ceBLScale k - ceBLScale j)) 0 := by
      ext i; fin_cases i <;> simp [ceBLPointB]; ring
    have hlhs : ‖ceBLPointB k - ceBLPointB j‖ ≤ 8 * |ceBLScale k - ceBLScale j| := by
      rw [hdiff]
      exact (norm_ceBLVec_le_add _ _).trans_eq (by rw [abs_mul, abs_zero, add_zero]; norm_num)
    have hrhs : |ceBLScale k - ceBLScale j| ≤ ‖ceBLPointA k - ceBLPointA j‖ := by
      have h0 := abs_coord0_le_norm_fin2_bl (ceBLPointA k - ceBLPointA j)
      simpa [ceBLPointA] using h0
    linarith [mul_le_mul_of_nonneg_left hrhs (show (0 : ℝ) ≤ 8 by norm_num),
      abs_nonneg (ceBLScale k - ceBLScale j)]
  · rw [ceBLFast_pointA hx, ceBLFast_pointB hx]
    have hdiff : ceBLPointB k - ceBLPointA (j + 1) =
        ceBLVec (8 * ceBLScale k - ceBLScale (j + 1)) (-(ceBLScale (j + 1) ^ 2)) := by
      ext i; fin_cases i <;> simp [ceBLPointB, ceBLPointA]
    have hlhs : ‖ceBLPointB k - ceBLPointA (j + 1)‖ ≤ 8 * (ceBLScale k + ceBLScale j) := by
      rw [hdiff]
      refine (norm_ceBLVec_le_add _ _).trans ?_
      have htri : |8 * ceBLScale k - ceBLScale (j + 1)| ≤
          8 * ceBLScale k + ceBLScale (j + 1) :=
        (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg (by positivity : 0 ≤ 8 * ceBLScale k),
            abs_of_nonneg (ceBLScale_pos (j + 1)).le])
      have hj1 : ceBLScale (j + 1) ≤ ceBLScale j / 16 := by rw [ceBLScale_succ]
      have hj1_sq : ceBLScale (j + 1) ^ 2 ≤ ceBLScale j / 16 := by
        have hpos := ceBLScale_pos (j + 1)
        have h1 : ceBLScale (j + 1) ≤ 1 := by linarith
        nlinarith
      rw [abs_neg, abs_of_nonneg (sq_nonneg (ceBLScale (j + 1)))]
      linarith
    have hsep := ceBL_scale_separation k j
    have hrhs : |ceBLScale k - 8 * ceBLScale j| ≤ ‖ceBLPointA k - ceBLPointB j‖ := by
      have h0 := abs_coord0_le_norm_fin2_bl (ceBLPointA k - ceBLPointB j)
      have hid : (ceBLPointA k - ceBLPointB j) 0 = ceBLScale k - 8 * ceBLScale j := by
        simp [ceBLPointA, ceBLPointB]
      rwa [hid] at h0
    linarith
  · rw [ceBLFast_pointB hx, ceBLFast_pointA hx]
    have hdiff : ceBLPointA (k + 1) - ceBLPointB j =
        ceBLVec (ceBLScale (k + 1) - 8 * ceBLScale j) (ceBLScale (k + 1) ^ 2) := by
      ext i; fin_cases i <;> simp [ceBLPointA, ceBLPointB]
    have hlhs : ‖ceBLPointA (k + 1) - ceBLPointB j‖ ≤ 8 * (ceBLScale j + ceBLScale k) := by
      rw [hdiff]
      refine (norm_ceBLVec_le_add _ _).trans ?_
      have htri : |ceBLScale (k + 1) - 8 * ceBLScale j| ≤
          ceBLScale (k + 1) + 8 * ceBLScale j :=
        (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg (ceBLScale_pos (k + 1)).le,
            abs_of_nonneg (by positivity : 0 ≤ 8 * ceBLScale j)])
      have hk1 : ceBLScale (k + 1) ≤ ceBLScale k / 16 := by rw [ceBLScale_succ]
      have hk1_sq : ceBLScale (k + 1) ^ 2 ≤ ceBLScale k / 16 := by
        have hpos := ceBLScale_pos (k + 1)
        have h1 : ceBLScale (k + 1) ≤ 1 := by linarith
        nlinarith
      rw [abs_of_nonneg (sq_nonneg (ceBLScale (k + 1)))]
      linarith
    have hsep := ceBL_scale_separation j k
    have hrhs : |ceBLScale j - 8 * ceBLScale k| ≤ ‖ceBLPointB k - ceBLPointA j‖ := by
      have h0 := abs_coord0_le_norm_fin2_bl (ceBLPointB k - ceBLPointA j)
      have hid : |(ceBLPointB k - ceBLPointA j) 0| = |ceBLScale j - 8 * ceBLScale k| := by
        have hsub : (ceBLPointB k - ceBLPointA j) 0 = -(ceBLScale j - 8 * ceBLScale k) := by
          simp [ceBLPointB, ceBLPointA]
        rw [hsub, abs_neg]
      rwa [hid] at h0
    linarith
  · rw [ceBLFast_pointB hx, ceBLFast_pointB hx]
    have hdiff : ceBLPointA (k + 1) - ceBLPointA (j + 1) =
        ceBLVec (ceBLScale (k + 1) - ceBLScale (j + 1))
          (ceBLScale (k + 1) ^ 2 - ceBLScale (j + 1) ^ 2) := by
      ext i; fin_cases i <;> simp [ceBLPointA]
    have hk1_le : ceBLScale (k + 1) ≤ 1 / 16 := by rw [ceBLScale_succ]; linarith
    have hj1_le : ceBLScale (j + 1) ≤ 1 / 16 := by rw [ceBLScale_succ]; linarith
    have hk10 := ceBLScale_pos (k + 1)
    have hj10 := ceBLScale_pos (j + 1)
    have hlhs : ‖ceBLPointA (k + 1) - ceBLPointA (j + 1)‖ ≤
        (1 + 1 / 8) * |ceBLScale (k + 1) - ceBLScale (j + 1)| := by
      rw [hdiff]
      refine (norm_ceBLVec_le_add _ _).trans ?_
      have hfac : ceBLScale (k + 1) ^ 2 - ceBLScale (j + 1) ^ 2 =
          (ceBLScale (k + 1) - ceBLScale (j + 1)) * (ceBLScale (k + 1) + ceBLScale (j + 1)) := by
        ring
      rw [hfac, abs_mul, abs_of_nonneg (by linarith : 0 ≤ ceBLScale (k + 1) + ceBLScale (j + 1))]
      nlinarith [abs_nonneg (ceBLScale (k + 1) - ceBLScale (j + 1))]
    have h16 :
        |ceBLScale (k + 1) - ceBLScale (j + 1)| = (1 / 16 : ℝ) * |ceBLScale k - ceBLScale j| := by
      rw [ceBLScale_succ, ceBLScale_succ, ← sub_div, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      ring
    have hrhs : 8 * |ceBLScale k - ceBLScale j| ≤ ‖ceBLPointB k - ceBLPointB j‖ := by
      have h0 := abs_coord0_le_norm_fin2_bl (ceBLPointB k - ceBLPointB j)
      have hid : (ceBLPointB k - ceBLPointB j) 0 = 8 * (ceBLScale k - ceBLScale j) := by
        simp [ceBLPointB]; ring
      rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h0
      exact h0
    linarith [norm_nonneg (ceBLPointB k - ceBLPointB j)]

private lemma ceBLFast_lipschitz {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 2)}
    (hξ₁ : ξ₁ ∈ ceBLSetXi) (hξ₂ : ξ₂ ∈ ceBLSetXi)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ ceBLSetX)
    (u₁ u₂ : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) :
    ‖ceBLFast ξ₁ x u₁ δ - ceBLFast ξ₂ x u₂ δ‖ ≤ 32 * ‖ξ₁ - ξ₂‖ := by
  rcases hx with hx0 | hx1
  · by_cases h1 : |ξ₁ 0| ≤ 1 / 4 <;> by_cases h2 : |ξ₂ 0| ≤ 1 / 4
    · rw [ceBLFast_zero_of_le hx0 h1, ceBLFast_zero_of_le hx0 h2]
      have hdiff : ceBLVec (ξ₁ 0 / 2) 0 - ceBLVec (ξ₂ 0 / 2) 0 =
          ceBLVec ((ξ₁ 0 - ξ₂ 0) / 2) 0 := by
        ext i; fin_cases i <;> simp; ring
      rw [hdiff]
      refine (norm_ceBLVec_le_add _ _).trans ?_
      rw [abs_zero, add_zero, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h0 := abs_coord0_le_norm_fin2_bl (ξ₁ - ξ₂)
      change |ξ₁ 0 - ξ₂ 0| ≤ ‖ξ₁ - ξ₂‖ at h0
      linarith [abs_nonneg (ξ₁ 0 - ξ₂ 0)]
    · rw [ceBLFast_zero_of_le hx0 h1, ceBLFast_zero_of_gt hx0 h2, sub_zero]
      have hge := ceBLSetXi_zero_ge_one_of_not_le hξ₂ h2
      have hlhs : ‖ceBLVec (ξ₁ 0 / 2) 0‖ ≤ 1 / 8 := by
        refine (norm_ceBLVec_le_add _ _).trans ?_
        rw [abs_zero, add_zero, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hxi1 : ξ₁ 0 ≤ 1 / 4 := (le_abs_self _).trans h1
      have h0 := abs_coord0_le_norm_fin2_bl (ξ₁ - ξ₂)
      have hrhs : 3 / 4 ≤ ‖ξ₁ - ξ₂‖ := by
        have hsub : 3 / 4 ≤ |ξ₁ 0 - ξ₂ 0| := by
          rw [abs_of_nonpos (by linarith)]
          linarith
        exact hsub.trans h0
      linarith
    · rw [ceBLFast_zero_of_gt hx0 h1, ceBLFast_zero_of_le hx0 h2, zero_sub, norm_neg]
      have hge := ceBLSetXi_zero_ge_one_of_not_le hξ₁ h1
      have hlhs : ‖ceBLVec (ξ₂ 0 / 2) 0‖ ≤ 1 / 8 := by
        refine (norm_ceBLVec_le_add _ _).trans ?_
        rw [abs_zero, add_zero, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hxi2 : ξ₂ 0 ≤ 1 / 4 := (le_abs_self _).trans h2
      have h0 := abs_coord0_le_norm_fin2_bl (ξ₁ - ξ₂)
      have hrhs : 3 / 4 ≤ ‖ξ₁ - ξ₂‖ := by
        have hsub : 3 / 4 ≤ |ξ₁ 0 - ξ₂ 0| := by
          rw [abs_of_nonneg (by linarith)]
          linarith
        exact hsub.trans h0
      linarith
    · rw [ceBLFast_zero_of_gt hx0 h1, ceBLFast_zero_of_gt hx0 h2, sub_self, norm_zero]
      exact mul_nonneg (by norm_num) (norm_nonneg _)
  · have hxne : x 0 ≠ 0 := by rw [hx1]; norm_num
    by_cases h1 : ξ₁ 0 ≤ 1 <;> by_cases h2 : ξ₂ 0 ≤ 1
    · rw [ceBLFast_one_of_le hxne h1, ceBLFast_one_of_le hxne h2, sub_self, norm_zero]
      exact mul_nonneg (by norm_num) (norm_nonneg _)
    · rw [ceBLFast_one_of_le hxne h1]
      have hbd := ceBLFast_x1_sub_vec1_le hξ₂ hxne u₂ δ
      rw [norm_sub_rev (ceBLVec 1 0) _]
      rcases hξ₁ with ⟨habs, _⟩ | ⟨h0, h1'⟩ | ⟨k, _, rfl | rfl⟩
      · have hgt : 1 < ξ₂ 0 := lt_of_not_ge h2
        have hxi1 : ξ₁ 0 ≤ 1 / 4 := (le_abs_self _).trans habs
        have h0 := abs_coord0_le_norm_fin2_bl (ξ₁ - ξ₂)
        have hrhs : 3 / 4 ≤ ‖ξ₁ - ξ₂‖ := by
          have hsub : 3 / 4 ≤ |ξ₁ 0 - ξ₂ 0| := by rw [abs_of_nonpos (by linarith)]; linarith
          exact hsub.trans h0
        linarith [hbd.2]
      · have hξeq : ξ₁ = ceBLVec 1 0 := by ext i; fin_cases i <;> simp [h0, h1']
        rw [hξeq, norm_sub_rev (ceBLVec 1 0) ξ₂]
        exact hbd.1.trans (by linarith [norm_nonneg (ξ₂ - ceBLVec 1 0)])
      · exfalso; linarith [ceBLScale_pos k, show ceBLPointA k 0 = 1 + ceBLScale k from rfl]
      · exfalso; linarith [ceBLScale_pos k, show ceBLPointB k 0 = 1 + 8 * ceBLScale k from rfl]
    · rw [ceBLFast_one_of_le hxne h2]
      have hbd := ceBLFast_x1_sub_vec1_le hξ₁ hxne u₁ δ
      rcases hξ₂ with ⟨habs, _⟩ | ⟨h0, h1'⟩ | ⟨k, _, rfl | rfl⟩
      · have hgt : 1 < ξ₁ 0 := lt_of_not_ge h1
        have hxi2 : ξ₂ 0 ≤ 1 / 4 := (le_abs_self _).trans habs
        have h0 := abs_coord0_le_norm_fin2_bl (ξ₁ - ξ₂)
        have hrhs : 3 / 4 ≤ ‖ξ₁ - ξ₂‖ := by
          have hsub : 3 / 4 ≤ |ξ₁ 0 - ξ₂ 0| := by rw [abs_of_nonneg (by linarith)]; linarith
          exact hsub.trans h0
        linarith [hbd.2]
      · have hξeq : ξ₂ = ceBLVec 1 0 := by ext i; fin_cases i <;> simp [h0, h1']
        rw [hξeq]
        exact hbd.1.trans (by linarith [norm_nonneg (ξ₁ - ceBLVec 1 0)])
      · exfalso; linarith [ceBLScale_pos k, show ceBLPointA k 0 = 1 + ceBLScale k from rfl]
      · exfalso; linarith [ceBLScale_pos k, show ceBLPointB k 0 = 1 + 8 * ceBLScale k from rfl]
    · obtain ⟨k, hk, hk_eq⟩ := ceBLSetXi_eq_A_or_B_of_one_lt hξ₁ (lt_of_not_ge h1)
      obtain ⟨j, hj, hj_eq⟩ := ceBLSetXi_eq_A_or_B_of_one_lt hξ₂ (lt_of_not_ge h2)
      exact ceBLFast_x1_AB_lipschitz hk hj hk_eq hj_eq hxne u₁ u₂ δ

private lemma ceBL_isSlowFastPlant :
    IsSlowFastPlant ceBLSlow ceBLFast ceBLSetX ceBLSetXi Set.univ 1 1 32 := by
  refine ⟨zero_lt_one, zero_lt_one, by norm_num, fun x hx _ _ _ _ _ _ ↦ hx,
    fun ξ hξ x hx u _ δ _ ↦ ceBLFast_mem_Xi hξ hx u δ,
    fun δ hδ x _ _ _ _ _ _ _ _ _ ↦ ?_,
    fun δ _ ξ₁ hξ₁ ξ₂ hξ₂ x hx u₁ _ u₂ _ ↦ ?_⟩
  · simp only [ceBLSlow, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hδ.1.le zero_le_one)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  · exact (ceBLFast_lipschitz hξ₁ hξ₂ hx u₁ u₂ δ).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (norm_nonneg _)))

private lemma ceBL_fast_lyap_decrease {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ ceBLSetXi)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ ceBLSetX)
    (u : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) :
    ceBLCostG (ceBLFast ξ x u δ - ceBLXiEq x u) - ceBLCostG (ξ - ceBLXiEq x u) ≤
      -(1 / 2 : ℝ) * ‖ξ - ceBLXiEq x u‖ ^ 2 := by
  rcases hx with hx0 | hx1
  · have hxeq : ceBLXiEq x u = 0 := by simp [ceBLXiEq, hx0]
    rw [hxeq, sub_zero, sub_zero]
    by_cases hle : |ξ 0| ≤ 1 / 4
    · rw [ceBLFast_zero_of_le hx0 hle]
      have hξ1 : ξ 1 = 0 := by
        rcases hξ with ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨k, _, rfl | rfl⟩
        · exact h1
        · exfalso; norm_num [h0] at hle
        · exfalso
          have hlt : 1 / 4 < |ceBLPointA k 0| := by
            have hk0 := ceBLScale_pos k
            simp only [ceBLPointA, ceBLVec_zero, abs_of_pos (by linarith : 0 < 1 + ceBLScale k)]
            linarith
          exact absurd hle (not_le_of_gt hlt)
        · exfalso
          have hlt : 1 / 4 < |ceBLPointB k 0| := by
            have hk0 := ceBLScale_pos k
            simp only [ceBLPointB, ceBLVec_zero,
              abs_of_pos (by linarith : 0 < 1 + 8 * ceBLScale k)]
            linarith
          exact absurd hle (not_le_of_gt hlt)
      rw [ceBLCostG, ceBLCostG, norm_sq_fin2_eq_bl, norm_sq_fin2_eq_bl, hξ1]
      simp only [ceBLVec_zero, ceBLVec_one, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      nlinarith [sq_nonneg (ξ 0)]
    · rw [ceBLFast_zero_of_gt hx0 hle]
      have hc0 : ceBLCostG 0 = 0 := by simp [ceBLCostG]
      have hξ1_nonneg : 0 ≤ ξ 1 := by
        rcases hξ with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨k, _, hAB⟩
        · exact h1.ge
        · exact h1.ge
        · rcases hAB with rfl | rfl <;> simp [ceBLPointA, ceBLPointB, sq_nonneg]
      rw [hc0, zero_sub, ceBLCostG]
      nlinarith [sq_nonneg ‖ξ‖]
  · have hxne : x 0 ≠ 0 := by rw [hx1]; norm_num
    have hxeq : ceBLXiEq x u = ceBLVec 1 0 := by simp [ceBLXiEq, hxne]
    rw [hxeq]
    by_cases hle : ξ 0 ≤ 1
    · rw [ceBLFast_one_of_le hxne hle, sub_self]
      have hc0 : ceBLCostG 0 = 0 := by simp [ceBLCostG]
      have hy1 : (ξ - ceBLVec 1 0) 1 = 0 := by
        rcases hξ with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨k, _, hAB⟩
        · simp [h1]
        · simp [h1]
        · rcases hAB with rfl | rfl
          · exfalso; linarith [ceBLScale_pos k, show ceBLPointA k 0 = 1 + ceBLScale k from rfl]
          · exfalso; linarith [ceBLScale_pos k, show ceBLPointB k 0 = 1 + 8 * ceBLScale k from rfl]
      rw [hc0, zero_sub, ceBLCostG, hy1]
      nlinarith [sq_nonneg ‖ξ - ceBLVec 1 0‖]
    · obtain ⟨k, hk, rfl | rfl⟩ := ceBLSetXi_eq_A_or_B_of_one_lt hξ (lt_of_not_ge hle)
      · rw [ceBLFast_pointA hxne]
        have hk_le := ceBLScale_le k hk
        have hcB : ceBLCostG (ceBLPointB k - ceBLVec 1 0) = 64 * ceBLScale k ^ 2 := by
          rw [ceBLCostG, norm_sq_fin2_eq_bl]; simp [ceBLPointB]; ring
        have hcA : ceBLCostG (ceBLPointA k - ceBLVec 1 0) =
            1001 * ceBLScale k ^ 2 + ceBLScale k ^ 4 := by
          rw [ceBLCostG, norm_sq_fin2_eq_bl]; simp [ceBLPointA]; ring
        have hnormA : ‖ceBLPointA k - ceBLVec 1 0‖ ^ 2 = ceBLScale k ^ 2 + ceBLScale k ^ 4 := by
          rw [norm_sq_fin2_eq_bl]; simp [ceBLPointA]; ring
        rw [hcB, hcA, hnormA]
        nlinarith [sq_nonneg (ceBLScale k), sq_nonneg (ceBLScale k ^ 2)]
      · rw [ceBLFast_pointB hxne]
        have hk_le := ceBLScale_le k hk
        have hk10 := ceBLScale_pos (k + 1)
        have hk1_le : ceBLScale (k + 1) ≤ 1 / 4096 := by rw [ceBLScale_succ]; linarith
        have hcA1 : ceBLCostG (ceBLPointA (k + 1) - ceBLVec 1 0) =
            1001 * ceBLScale (k + 1) ^ 2 + ceBLScale (k + 1) ^ 4 := by
          rw [ceBLCostG, norm_sq_fin2_eq_bl]; simp [ceBLPointA]; ring
        have hcB : ceBLCostG (ceBLPointB k - ceBLVec 1 0) = 64 * ceBLScale k ^ 2 := by
          rw [ceBLCostG, norm_sq_fin2_eq_bl]; simp [ceBLPointB]; ring
        have hnormB : ‖ceBLPointB k - ceBLVec 1 0‖ ^ 2 = 64 * ceBLScale k ^ 2 := by
          rw [norm_sq_fin2_eq_bl]; simp [ceBLPointB]; ring
        have hsq1 : ceBLScale (k + 1) ^ 2 = ceBLScale k ^ 2 / 256 := by
          rw [ceBLScale_succ]; ring
        have hpow4 : ceBLScale (k + 1) ^ 4 ≤ ceBLScale k ^ 2 / 256 := by
          have h1 : ceBLScale (k + 1) ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg (ceBLScale (k + 1))]
        rw [hcA1, hcB, hnormB, hsq1]
        linarith [sq_nonneg (ceBLScale k)]

private lemma ceBL_hasExpStableFastManifold :
    HasExpStableFastManifold ceBLFast ceBLXiEq ceBLCostG ceBLGradG
      ceBLSetX ceBLSetXi Set.univ 1 1 1 1001 (1 / 2) 2 := by
  have hsmoothG : TauCeti.HasLipschitzGrad 2 ceBLCostG ceBLGradG := by
    refine ⟨by norm_num, fun y ↦ ?_, fun y₁ y₂ ↦ ?_⟩
    · have hc : ceBLCostG = fun v : EuclideanSpace ℝ (Fin 2) ↦
          ‖v‖ ^ 2 + ⟪ceBLVec 0 1000, v⟫ := by
        ext v
        rw [ceBLCostG, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp [ceBLVec]
        ring
      rw [hc]
      have hf := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.add
        (innerSL ℝ (ceBLVec 0 1000)).hasFDerivAt
      have hlin : (2 : ℕ) • innerSL ℝ y + innerSL ℝ (ceBLVec 0 1000) =
          innerSL ℝ (ceBLGradG y) := by
        ext v
        simp [ceBLGradG, two_smul]
      exact hf.congr_fderiv hlin
    · have hsub : ceBLGradG y₁ - ceBLGradG y₂ = (2 : ℝ) • (y₁ - y₂) := by
        dsimp [ceBLGradG]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  refine ⟨zero_le_one, zero_lt_one, zero_lt_one, by norm_num, by norm_num, by norm_num,
    fun x hx u _ ↦ ?_, fun x₁ hx₁ x₂ hx₂ u₁ _ u₂ _ ↦ ?_,
    fun x hx u _ δ _ ↦ ?_, hsmoothG, fun ξ hξ x hx u _ ↦ ?_,
    fun δ _ ξ hξ x hx u _ ↦ ceBL_fast_lyap_decrease hξ hx u δ⟩
  · rcases hx with hx0 | hx1
    · simp [ceBLXiEq, hx0, ceBLSetXi]
    · have hxne : x 0 ≠ 0 := by rw [hx1]; norm_num
      simp [ceBLXiEq, hxne, ceBLSetXi]
  · by_cases h1 : x₁ 0 = 0 <;> by_cases h2 : x₂ 0 = 0
    · simp [ceBLXiEq, h1, h2]
    · have hx2 : x₂ 0 = 1 := hx₂.resolve_left h2
      have hnorm1 : ‖x₁ - x₂‖ = 1 := by rw [norm_fin1_eq_abs_bl]; simp [h1, hx2]
      have hlhs : ‖ceBLXiEq x₁ u₁ - ceBLXiEq x₂ u₂‖ = 1 := by
        have hsub : ceBLXiEq x₁ u₁ - ceBLXiEq x₂ u₂ = ceBLVec (-1) 0 := by
          ext i; fin_cases i <;> simp [ceBLXiEq, h1, h2]
        have hsq : ‖ceBLVec (-1 : ℝ) 0‖ ^ 2 = 1 := by rw [norm_sq_fin2_eq_bl]; simp
        rw [hsub]; nlinarith [norm_nonneg (ceBLVec (-1 : ℝ) 0)]
      have hrhs : 1 ≤ ‖WithLp.toLp 2 (x₁ - x₂, u₁ - u₂)‖ := by
        have hsq : 1 ≤ ‖WithLp.toLp 2 (x₁ - x₂, u₁ - u₂)‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          change ‖x₁ - x₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 ≥ 1
          rw [hnorm1]; linarith [sq_nonneg ‖u₁ - u₂‖]
        rw [← one_pow 2] at hsq
        exact le_of_sq_le_sq hsq (norm_nonneg _)
      rw [hlhs, one_mul]; exact hrhs
    · have hx1 : x₁ 0 = 1 := hx₁.resolve_left h1
      have hnorm1 : ‖x₁ - x₂‖ = 1 := by rw [norm_fin1_eq_abs_bl]; simp [hx1, h2]
      have hlhs : ‖ceBLXiEq x₁ u₁ - ceBLXiEq x₂ u₂‖ = 1 := by
        have hsub : ceBLXiEq x₁ u₁ - ceBLXiEq x₂ u₂ = ceBLVec 1 0 := by
          ext i; fin_cases i <;> simp [ceBLXiEq, h1, h2]
        have hsq : ‖ceBLVec (1 : ℝ) 0‖ ^ 2 = 1 := by rw [norm_sq_fin2_eq_bl]; simp
        rw [hsub]; nlinarith [norm_nonneg (ceBLVec (1 : ℝ) 0)]
      have hrhs : 1 ≤ ‖WithLp.toLp 2 (x₁ - x₂, u₁ - u₂)‖ := by
        have hsq : 1 ≤ ‖WithLp.toLp 2 (x₁ - x₂, u₁ - u₂)‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          change ‖x₁ - x₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 ≥ 1
          rw [hnorm1]; linarith [sq_nonneg ‖u₁ - u₂‖]
        rw [← one_pow 2] at hsq
        exact le_of_sq_le_sq hsq (norm_nonneg _)
      rw [hlhs, one_mul]; exact hrhs
    · simp [ceBLXiEq, h1, h2]
  · rcases hx with hx0 | hx1
    · simp [ceBLXiEq, hx0, ceBLFast]
    · have hxne : x 0 ≠ 0 := by rw [hx1]; norm_num
      simp [ceBLXiEq, hxne, ceBLFast]
  · set y := ξ - ceBLXiEq x u
    have hy1_nonneg : 0 ≤ y 1 := by
      rcases hx with hx0 | hx1
      · rcases hξ with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨k, _, hAB⟩
        · simp [y, ceBLXiEq, hx0, h1]
        · simp [y, ceBLXiEq, hx0, h1]
        · rcases hAB with rfl | rfl <;>
            simp [y, ceBLXiEq, hx0, ceBLPointA, ceBLPointB, sq_nonneg]
      · have hxne : x 0 ≠ 0 := by rw [hx1]; norm_num
        rcases hξ with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨k, _, hAB⟩
        · simp [y, ceBLXiEq, hxne, h1]
        · simp [y, ceBLXiEq, hxne, h1]
        · rcases hAB with rfl | rfl <;>
            simp [y, ceBLXiEq, hxne, ceBLPointA, ceBLPointB, sq_nonneg]
    have hy1_le : y 1 ≤ (y 0) ^ 2 := by
      rcases hx with hx0 | hx1
      · rcases hξ with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨k, _, hAB⟩
        · simp [y, ceBLXiEq, hx0, h1, sq_nonneg]
        · simp [y, ceBLXiEq, hx0, h1, sq_nonneg]
        · rcases hAB with rfl | rfl
          · simp only [y, ceBLXiEq, hx0, ↓reduceIte, sub_zero, ceBLPointA, ceBLVec_one,
              ceBLVec_zero]
            nlinarith [ceBLScale_pos k]
          · simp [y, ceBLXiEq, hx0, ceBLPointB, sq_nonneg]
      · have hxne : x 0 ≠ 0 := by rw [hx1]; norm_num
        rcases hξ with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨k, _, hAB⟩
        · simp [y, ceBLXiEq, hxne, h1, sq_nonneg]
        · simp [y, ceBLXiEq, hxne, h1, sq_nonneg]
        · rcases hAB with rfl | rfl <;>
            simp [y, ceBLXiEq, hxne, ceBLPointA, ceBLPointB, sq_nonneg]
    have hysq : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := norm_sq_fin2_eq_bl y
    rw [ceBLCostG, hysq]
    constructor <;> nlinarith

private lemma ceBL_hasExpStableSuboptimalOptimizer :
    HasExpStableSuboptimalOptimizer ceBLOpt (fun _ ↦ 0)
      (fun z ↦ ‖z‖ ^ 2) (fun z ↦ (2 : ℝ) • z)
      ceBLSetX Set.univ Set.univ 1 1 (3 / 4) 2 := by
  have hsmoothL : TauCeti.HasLipschitzGrad 2
      (fun z : EuclideanSpace ℝ (Fin (1 * 1)) ↦ ‖z‖ ^ 2) (fun z ↦ (2 : ℝ) • z) := by
    refine ⟨by norm_num, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
    · simpa [two_smul] using (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  refine ⟨zero_lt_one, zero_lt_one, by norm_num, by norm_num,
    fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial,
    fun _ _ ↦ by simp [ceBLOpt], fun z ↦ sq_nonneg _, hsmoothL,
    fun _ _ _ _ ↦ ⟨by simp, by simp⟩, fun z _ x _ ↦ ?_⟩
  simp only [ceBLOpt, sub_zero, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
  nlinarith [sq_nonneg ‖z‖]

private lemma ceBL_chain_drop {U : BoundaryLayerError 2 1 1 → ℝ} {d₃ : ℝ} (hd₃ : 0 ≤ d₃)
    (hUbl : ∀ δ ∈ Ioo (0 : ℝ) (min 1 1), ∀ ξt x zt,
      (ξt, x, zt) ∈ boundaryLayerSet ceBLXiEq (fun _ ↦ 0) ceBLSetX ceBLSetXi Set.univ →
        (∃ d₁ > (0 : ℝ), ∃ d₂ > (0 : ℝ),
          d₁ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2) ≤ U (mkBoundaryLayerError ξt zt) ∧
            U (mkBoundaryLayerError ξt zt) ≤ d₂ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2)) ∧
        U (mkBoundaryLayerError (boundaryLayerNextXi ceBLFast ceBLXiEq ceBLOpt (fun _ ↦ 0)
            ξt x zt δ) (tildeMPC ceBLOpt (fun _ ↦ 0) zt x)) -
          U (mkBoundaryLayerError ξt zt) ≤ -d₃ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2))
    {m : ℕ} (hm2 : 2 ≤ m) :
    let t := ceBLScale m
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let z₀ : EuclideanSpace ℝ (Fin (1 * 1)) := 0
    let qA := ceBLVec t (t ^ 2)
    let q1 := ceBLVec t 0
    (q1, x₀, z₀) ∈ boundaryLayerSet ceBLXiEq (fun _ : EuclideanSpace ℝ (Fin 1) ↦ z₀)
        ceBLSetX ceBLSetXi Set.univ ∧
      (qA, x₁, z₀) ∈ boundaryLayerSet ceBLXiEq (fun _ : EuclideanSpace ℝ (Fin 1) ↦ z₀)
        ceBLSetX ceBLSetXi Set.univ ∧
      85 * d₃ * t ^ 2 ≤ |U (mkBoundaryLayerError q1 z₀) - U (mkBoundaryLayerError qA z₀)| := by
  intro t x₀ x₁ z₀ qA q1
  have hδ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) (min 1 1) := by norm_num
  have ht0 : 0 < t := ceBLScale_pos m
  have ht_le : t ≤ 1 / 256 := ceBLScale_le m hm2
  have hx₀ : x₀ ∈ ceBLSetX := Or.inl rfl
  have hx₁ : x₁ ∈ ceBLSetX := Or.inr rfl
  have hx₀0 : x₀ 0 = 0 := rfl
  have hx₁0 : x₁ 0 = 1 := rfl
  have hx₁ne : x₁ 0 ≠ 0 := by rw [hx₁0]; norm_num
  let qB := ceBLVec (8 * t) 0
  let q4 := ceBLVec (4 * t) 0
  let q2 := ceBLVec (2 * t) 0
  have hmemA : (qA, x₁, z₀) ∈ boundaryLayerSet ceBLXiEq
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ z₀) ceBLSetX ceBLSetXi Set.univ := by
    refine ⟨hx₁, Or.inr (Or.inr ⟨m, hm2, Or.inl ?_⟩), trivial⟩
    ext i; fin_cases i <;> simp [qA, ceBLXiEq, hx₁ne, ceBLPointA, t]; ring
  have hmemB : (qB, x₀, z₀) ∈ boundaryLayerSet ceBLXiEq
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ z₀) ceBLSetX ceBLSetXi Set.univ := by
    refine ⟨hx₀, Or.inl ⟨?_, by simp [qB, ceBLXiEq, hx₀0]⟩, trivial⟩
    simp only [qB, ceBLXiEq, hx₀0, ↓reduceIte, add_zero, ceBLVec_zero,
      abs_of_nonneg (by positivity : 0 ≤ 8 * t)]
    linarith
  have hmem4 : (q4, x₀, z₀) ∈ boundaryLayerSet ceBLXiEq
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ z₀) ceBLSetX ceBLSetXi Set.univ := by
    refine ⟨hx₀, Or.inl ⟨?_, by simp [q4, ceBLXiEq, hx₀0]⟩, trivial⟩
    simp only [q4, ceBLXiEq, hx₀0, ↓reduceIte, add_zero, ceBLVec_zero,
      abs_of_nonneg (by positivity : 0 ≤ 4 * t)]
    linarith
  have hmem2 : (q2, x₀, z₀) ∈ boundaryLayerSet ceBLXiEq
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ z₀) ceBLSetX ceBLSetXi Set.univ := by
    refine ⟨hx₀, Or.inl ⟨?_, by simp [q2, ceBLXiEq, hx₀0]⟩, trivial⟩
    simp only [q2, ceBLXiEq, hx₀0, ↓reduceIte, add_zero, ceBLVec_zero,
      abs_of_nonneg (by positivity : 0 ≤ 2 * t)]
    linarith
  have hmem1 : (q1, x₀, z₀) ∈ boundaryLayerSet ceBLXiEq
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ z₀) ceBLSetX ceBLSetXi Set.univ := by
    refine ⟨hx₀, Or.inl ⟨?_, by simp [q1, ceBLXiEq, hx₀0]⟩, trivial⟩
    simp only [q1, ceBLXiEq, hx₀0, ↓reduceIte, add_zero, ceBLVec_zero, abs_of_nonneg ht0.le]
    linarith
  have hz_step : tildeMPC ceBLOpt (fun _ ↦ z₀) z₀ x₀ = z₀ ∧
      tildeMPC ceBLOpt (fun _ ↦ z₀) z₀ x₁ = z₀ := by
    constructor <;> simp [ceBLOpt, z₀]
  have hstepA :
      boundaryLayerNextXi ceBLFast ceBLXiEq ceBLOpt (fun _ ↦ z₀) qA x₁ z₀ (1 / 2) = qB := by
    rw [← boundaryLayerNextXiRaw_eq_boundaryLayerNextXi, boundaryLayerNextXiRaw_def]
    have harg : qA + ceBLXiEq x₁ (horizonProj (z₀ + z₀)) = ceBLPointA m := by
      ext i; fin_cases i <;> simp [qA, ceBLXiEq, hx₁ne, ceBLPointA, t]; ring
    have hopt0 : ceBLOpt (z₀ + z₀) x₁ = z₀ := by simp [ceBLOpt, z₀]
    rw [harg, hopt0, ceBLFast_pointA hx₁ne]
    ext i; fin_cases i <;> simp [ceBLPointB, ceBLXiEq, hx₁ne, qB, t]
  have hstepB :
      boundaryLayerNextXi ceBLFast ceBLXiEq ceBLOpt (fun _ ↦ z₀) qB x₀ z₀ (1 / 2) = q4 := by
    rw [← boundaryLayerNextXiRaw_eq_boundaryLayerNextXi, boundaryLayerNextXiRaw_def]
    have harg : qB + ceBLXiEq x₀ (horizonProj (z₀ + z₀)) = qB := by simp [ceBLXiEq, hx₀0]
    have hle : |qB 0| ≤ 1 / 4 := by
      simp only [qB, ceBLVec_zero, abs_of_nonneg (by positivity : 0 ≤ 8 * t)]; linarith
    have hopt0 : ceBLOpt (z₀ + z₀) x₀ = z₀ := by simp [ceBLOpt, z₀]
    rw [harg, hopt0, ceBLFast_zero_of_le hx₀0 hle]
    ext i; fin_cases i
    · simp [qB, q4, ceBLXiEq, hx₀0]; ring
    · simp [q4, ceBLXiEq, hx₀0]
  have hstep4 :
      boundaryLayerNextXi ceBLFast ceBLXiEq ceBLOpt (fun _ ↦ z₀) q4 x₀ z₀ (1 / 2) = q2 := by
    rw [← boundaryLayerNextXiRaw_eq_boundaryLayerNextXi, boundaryLayerNextXiRaw_def]
    have harg : q4 + ceBLXiEq x₀ (horizonProj (z₀ + z₀)) = q4 := by simp [ceBLXiEq, hx₀0]
    have hle : |q4 0| ≤ 1 / 4 := by
      simp only [q4, ceBLVec_zero, abs_of_nonneg (by positivity : 0 ≤ 4 * t)]; linarith
    have hopt0 : ceBLOpt (z₀ + z₀) x₀ = z₀ := by simp [ceBLOpt, z₀]
    rw [harg, hopt0, ceBLFast_zero_of_le hx₀0 hle]
    ext i; fin_cases i
    · simp [q4, q2, ceBLXiEq, hx₀0]; ring
    · simp [q2, ceBLXiEq, hx₀0]
  have hstep2 :
      boundaryLayerNextXi ceBLFast ceBLXiEq ceBLOpt (fun _ ↦ z₀) q2 x₀ z₀ (1 / 2) = q1 := by
    rw [← boundaryLayerNextXiRaw_eq_boundaryLayerNextXi, boundaryLayerNextXiRaw_def]
    have harg : q2 + ceBLXiEq x₀ (horizonProj (z₀ + z₀)) = q2 := by simp [ceBLXiEq, hx₀0]
    have hle : |q2 0| ≤ 1 / 4 := by
      simp only [q2, ceBLVec_zero, abs_of_nonneg (by positivity : 0 ≤ 2 * t)]; linarith
    have hopt0 : ceBLOpt (z₀ + z₀) x₀ = z₀ := by simp [ceBLOpt, z₀]
    rw [harg, hopt0, ceBLFast_zero_of_le hx₀0 hle]
    ext i; fin_cases i <;> simp [q2, q1, ceBLXiEq, hx₀0]
  have hdecA := (hUbl (1 / 2) hδ qA x₁ z₀ hmemA).2
  have hdecB := (hUbl (1 / 2) hδ qB x₀ z₀ hmemB).2
  have hdec4 := (hUbl (1 / 2) hδ q4 x₀ z₀ hmem4).2
  have hdec2 := (hUbl (1 / 2) hδ q2 x₀ z₀ hmem2).2
  rw [hstepA, hz_step.2] at hdecA
  rw [hstepB, hz_step.1] at hdecB
  rw [hstep4, hz_step.1] at hdec4
  rw [hstep2, hz_step.1] at hdec2
  have hnormA : ‖qA‖ ^ 2 = t ^ 2 + t ^ 4 := by rw [norm_sq_fin2_eq_bl]; simp [qA]; ring
  have hnormB : ‖qB‖ ^ 2 = 64 * t ^ 2 := by rw [norm_sq_fin2_eq_bl]; simp [qB]; ring
  have hnorm4 : ‖q4‖ ^ 2 = 16 * t ^ 2 := by rw [norm_sq_fin2_eq_bl]; simp [q4]; ring
  have hnorm2 : ‖q2‖ ^ 2 = 4 * t ^ 2 := by rw [norm_sq_fin2_eq_bl]; simp [q2]; ring
  rw [hnormA] at hdecA
  rw [hnormB] at hdecB
  rw [hnorm4] at hdec4
  rw [hnorm2] at hdec2
  simp only [z₀, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at hdecA hdecB hdec4 hdec2
  refine ⟨hmem1, hmemA, ?_⟩
  have hposA : -d₃ * (t ^ 2 + t ^ 4) ≤ -d₃ * t ^ 2 := by nlinarith [sq_nonneg (t ^ 2), hd₃]
  have hsub : U (mkBoundaryLayerError q1 z₀) - U (mkBoundaryLayerError qA z₀) ≤
      -85 * d₃ * t ^ 2 := by linarith
  exact (show 85 * d₃ * t ^ 2 ≤ -(U (mkBoundaryLayerError q1 z₀) -
    U (mkBoundaryLayerError qA z₀)) by linarith).trans (neg_le_abs _)

private lemma ceBL_refute_restricted :
    ¬ (∃ U : BoundaryLayerError 2 1 1 → ℝ, Continuous U ∧
        ∃ d₁ > (0 : ℝ), ∃ d₂ > (0 : ℝ), ∃ d₃ > (0 : ℝ), ∃ d₄ > (0 : ℝ),
          (∀ ξt₁ x₁ zt₁, (ξt₁, x₁, zt₁) ∈ boundaryLayerSet ceBLXiEq (fun _ ↦ 0)
              ceBLSetX ceBLSetXi Set.univ →
            ∀ ξt₂ x₂ zt₂, (ξt₂, x₂, zt₂) ∈ boundaryLayerSet ceBLXiEq (fun _ ↦ 0)
              ceBLSetX ceBLSetXi Set.univ →
            |U (mkBoundaryLayerError ξt₁ zt₁) - U (mkBoundaryLayerError ξt₂ zt₂)| ≤
              d₄ * ‖mkBoundaryLayerError ξt₁ zt₁ - mkBoundaryLayerError ξt₂ zt₂‖ *
                (‖mkBoundaryLayerError ξt₁ zt₁‖ + ‖mkBoundaryLayerError ξt₂ zt₂‖)) ∧
          ∀ δ ∈ Ioo (0 : ℝ) (min 1 1), ∀ ξt x zt,
            (ξt, x, zt) ∈ boundaryLayerSet ceBLXiEq (fun _ ↦ 0) ceBLSetX ceBLSetXi Set.univ →
              (d₁ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2) ≤ U (mkBoundaryLayerError ξt zt) ∧
                U (mkBoundaryLayerError ξt zt) ≤ d₂ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2)) ∧
              U (mkBoundaryLayerError (boundaryLayerNextXi ceBLFast ceBLXiEq ceBLOpt (fun _ ↦ 0)
                  ξt x zt δ) (tildeMPC ceBLOpt (fun _ ↦ 0) zt x)) -
                U (mkBoundaryLayerError ξt zt) ≤ -d₃ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2)) := by
  rintro ⟨U, _, d₁, hd₁, d₂, hd₂, d₃, hd₃, d₄, hd₄, hUvar, hUbl⟩
  obtain ⟨k, hk_pow⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < (85 * d₃) / (3 * d₄ + 1) by positivity) (by norm_num : (1 / 16 : ℝ) < 1)
  let m : ℕ := max k 2
  have hm2 : 2 ≤ m := le_max_right k 2
  have hpow_le : (1 / 16 : ℝ) ^ m ≤ (1 / 16 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left k 2)
  have ht_lt : ceBLScale m < (85 * d₃) / (3 * d₄ + 1) := hpow_le.trans_lt hk_pow
  let t := ceBLScale m
  have ht0 : 0 < t := ceBLScale_pos m
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let z₀ : EuclideanSpace ℝ (Fin (1 * 1)) := 0
  let qA := ceBLVec t (t ^ 2)
  let q1 := ceBLVec t 0
  obtain ⟨hmem1, hmemA, hdrop⟩ := ceBL_chain_drop hd₃.le
    (fun δ hδ ξt x zt hmem ↦ ⟨⟨d₁, hd₁, d₂, hd₂, (hUbl δ hδ ξt x zt hmem).1⟩,
      (hUbl δ hδ ξt x zt hmem).2⟩) hm2
  have hvar := hUvar q1 x₀ z₀ hmem1 qA x₁ z₀ hmemA
  have hdiff_norm : ‖mkBoundaryLayerError q1 z₀ - mkBoundaryLayerError qA z₀‖ = t ^ 2 := by
    have hsq : ‖mkBoundaryLayerError q1 z₀ - mkBoundaryLayerError qA z₀‖ ^ 2 = (t ^ 2) ^ 2 := by
      rw [norm_sq_sub_mkBoundaryLayerError, sub_self, norm_zero, zero_pow two_ne_zero, add_zero,
        norm_sq_fin2_eq_bl]
      simp [q1, qA]
    exact le_antisymm (le_of_sq_le_sq hsq.le (sq_nonneg t))
      (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
  have hnorm1_bd : ‖mkBoundaryLayerError q1 z₀‖ = t := by
    have hsq : ‖mkBoundaryLayerError q1 z₀‖ ^ 2 = t ^ 2 := by
      rw [norm_sq_mkBoundaryLayerError, norm_zero, zero_pow two_ne_zero, add_zero,
        norm_sq_fin2_eq_bl]
      simp [q1]
    exact le_antisymm (le_of_sq_le_sq hsq.le ht0.le) (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
  have hnormA_bd : ‖mkBoundaryLayerError qA z₀‖ ≤ 2 * t := by
    have hsq : ‖mkBoundaryLayerError qA z₀‖ ^ 2 ≤ (2 * t) ^ 2 := by
      rw [norm_sq_mkBoundaryLayerError, norm_zero, zero_pow two_ne_zero, add_zero,
        norm_sq_fin2_eq_bl]
      simp only [qA, ceBLVec_zero, ceBLVec_one]
      have htle : t ≤ 1 / 256 := ceBLScale_le m hm2
      have ht1 : t ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
    exact le_of_sq_le_sq hsq (by positivity)
  rw [hdiff_norm, hnorm1_bd] at hvar
  have hmul_bd : d₄ * t ^ 2 * (t + ‖mkBoundaryLayerError qA z₀‖) ≤ 3 * d₄ * t ^ 3 := by
    have h1 : d₄ * t ^ 2 * (t + ‖mkBoundaryLayerError qA z₀‖) ≤ d₄ * t ^ 2 * (t + 2 * t) := by
      gcongr
    linarith
  have hcomb : 85 * d₃ * t ^ 2 ≤ 3 * d₄ * t ^ 3 := hdrop.trans (hvar.trans hmul_bd)
  have hdiv : 85 * d₃ ≤ 3 * d₄ * t := by
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht0
    have hid1 : 85 * d₃ * t ^ 2 = t ^ 2 * (85 * d₃) := by ring
    have hid2 : 3 * d₄ * t ^ 3 = t ^ 2 * (3 * d₄ * t) := by ring
    rw [hid1, hid2] at hcomb
    exact le_of_mul_le_mul_left hcomb ht2
  have hmul_strict : t * (3 * d₄ + 1) < 85 * d₃ :=
    (lt_div_iff₀ (show (0 : ℝ) < 3 * d₄ + 1 by positivity)).mp ht_lt
  linarith

/-- Concrete finite-dimensional system satisfying `IsSlowFastPlant`, `HasExpStableFastManifold`,
and `HasExpStableSuboptimalOptimizer` with `gradG 0 ≠ 0`, demonstrating that neither global
quadratic variation of `U` nor quadratic variation restricted to `boundaryLayerSet` can hold in
general without an additional stationarity or boundary condition such as `gradG 0 = 0`. -/
theorem not_lemma_bl_without_gradG_zero :
    let v2 : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun a b ↦
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then a else b
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 = 0 ∨ x 0 = 1}
    let Xi : Set (EuclideanSpace ℝ (Fin 2)) :=
      {ξ | (|ξ 0| ≤ 1 / 4 ∧ ξ 1 = 0) ∨ (ξ 0 = 1 ∧ ξ 1 = 0) ∨
        ∃ k : ℕ, 2 ≤ k ∧ (ξ = v2 (1 + (1 / 16 : ℝ) ^ k) (((1 / 16 : ℝ) ^ k) ^ 2) ∨
          ξ = v2 (1 + 8 * (1 / 16 : ℝ) ^ k) 0)}
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun x _ _ _ ↦ x
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun ξ x _ _ ↦
        @ite _ (x 0 = 0) (Classical.propDecidable _)
          (@ite _ (|ξ 0| ≤ 1 / 4) (Classical.propDecidable _) (v2 (ξ 0 / 2) 0) 0)
          (@ite _ (ξ 0 ≤ 1) (Classical.propDecidable _) (v2 1 0)
            (@ite _ (0 < ξ 1) (Classical.propDecidable _) (v2 (1 + 8 * (ξ 0 - 1)) 0)
              (v2 (1 + (ξ 0 - 1) / 128) (((ξ 0 - 1) / 128) ^ 2))))
    let xiEq : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 2) := fun x _ ↦
      @ite _ (x 0 = 0) (Classical.propDecidable _) 0 (v2 1 0)
    let cG : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ ‖ξ‖ ^ 2 + 1000 * ξ 1
    let gradG : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun ξ ↦ (2 : ℝ) • ξ + v2 0 1000
    let A : EuclideanSpace ℝ (Fin (1 * 1)) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin (1 * 1)) := fun z _ ↦ (1 / 2 : ℝ) • z
    let zStar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (1 * 1)) := fun _ ↦ 0
    let cL : EuclideanSpace ℝ (Fin (1 * 1)) → ℝ := fun z ↦ ‖z‖ ^ 2
    let gradL : EuclideanSpace ℝ (Fin (1 * 1)) → EuclideanSpace ℝ (Fin (1 * 1)) :=
      fun z ↦ (2 : ℝ) • z
    gradG 0 ≠ 0 ∧
      IsSlowFastPlant f g X Xi Set.univ 1 1 32 ∧
      HasExpStableFastManifold g xiEq cG gradG X Xi Set.univ 1 1 1 1001 (1 / 2) 2 ∧
      HasExpStableSuboptimalOptimizer A zStar cL gradL X Set.univ Set.univ 1 1 (3 / 4) 2 ∧
      ¬ (∃ U : BoundaryLayerError 2 1 1 → ℝ, Continuous U ∧
          ∃ d₁ > (0 : ℝ), ∃ d₂ > (0 : ℝ), ∃ d₃ > (0 : ℝ), ∃ d₄ > (0 : ℝ),
            (∀ ξt₁ x₁ zt₁, (ξt₁, x₁, zt₁) ∈ boundaryLayerSet xiEq zStar X Xi Set.univ →
              ∀ ξt₂ x₂ zt₂, (ξt₂, x₂, zt₂) ∈ boundaryLayerSet xiEq zStar X Xi Set.univ →
              |U (mkBoundaryLayerError ξt₁ zt₁) - U (mkBoundaryLayerError ξt₂ zt₂)| ≤
                d₄ * ‖mkBoundaryLayerError ξt₁ zt₁ - mkBoundaryLayerError ξt₂ zt₂‖ *
                  (‖mkBoundaryLayerError ξt₁ zt₁‖ + ‖mkBoundaryLayerError ξt₂ zt₂‖)) ∧
            ∀ δ ∈ Ioo (0 : ℝ) (min 1 1), ∀ ξt x zt,
              (ξt, x, zt) ∈ boundaryLayerSet xiEq zStar X Xi Set.univ →
                (d₁ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2) ≤ U (mkBoundaryLayerError ξt zt) ∧
                  U (mkBoundaryLayerError ξt zt) ≤ d₂ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2)) ∧
                U (mkBoundaryLayerError (boundaryLayerNextXi g xiEq A zStar ξt x zt δ)
                    (tildeMPC A zStar zt x)) -
                  U (mkBoundaryLayerError ξt zt) ≤ -d₃ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2)) ∧
      ¬ (∃ U : BoundaryLayerError 2 1 1 → ℝ, Continuous U ∧
          ∃ d₁ > (0 : ℝ), ∃ d₂ > (0 : ℝ), ∃ d₃ > (0 : ℝ), ∃ d₄ > (0 : ℝ),
            (∀ e₁ e₂ : BoundaryLayerError 2 1 1,
              |U e₁ - U e₂| ≤ d₄ * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖)) ∧
            ∀ δ ∈ Ioo (0 : ℝ) (min 1 1), ∀ ξt x zt,
              (ξt, x, zt) ∈ boundaryLayerSet xiEq zStar X Xi Set.univ →
                (d₁ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2) ≤ U (mkBoundaryLayerError ξt zt) ∧
                  U (mkBoundaryLayerError ξt zt) ≤ d₂ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2)) ∧
                U (mkBoundaryLayerError (boundaryLayerNextXi g xiEq A zStar ξt x zt δ)
                    (tildeMPC A zStar zt x)) -
                  U (mkBoundaryLayerError ξt zt) ≤ -d₃ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2)) := by
  intro v2 X Xi f g xiEq cG gradG A zStar cL gradL
  have hgrad0 : ceBLGradG 0 ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [ceBLGradG] at h1
  refine ⟨hgrad0, ceBL_isSlowFastPlant, ceBL_hasExpStableFastManifold,
    ceBL_hasExpStableSuboptimalOptimizer, ceBL_refute_restricted, ?_⟩
  rintro ⟨U, hU, d₁, hd₁, d₂, hd₂, d₃, hd₃, d₄, hd₄, hUvar, hUbl⟩
  exact ceBL_refute_restricted ⟨U, hU, d₁, hd₁, d₂, hd₂, d₃, hd₃, d₄, hd₄,
    fun ξt₁ _ zt₁ _ ξt₂ _ zt₂ _ ↦ hUvar _ _, hUbl⟩

end GradGZeroCounterexample

end Papers.arxiv_2511_19336
