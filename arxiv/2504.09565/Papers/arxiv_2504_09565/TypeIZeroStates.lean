module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borui Miao, Yi Zhu, "Zero-energy Edge
   States of Tight-Binding Models for Generalized Honeycomb-Structured Materials",
   arXiv:2504.09565 (v2), https://arxiv.org/abs/2504.09565. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09565.TypeIAsymptotics
public import Papers.arxiv_2504_09565.EdgeCoercivity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Type-I Zero-Energy Matching Condition, Matrix Elements at $k = 0$, and Zero-Mode Basis

Necessary and sufficient matching condition for a two-fold zero eigenvalue at arbitrary
$k \in [-\pi, \pi)$ (`thm:ZeroEigenvalueI`), monotonicity and trace minimum of the $k = 0$
propagation matrix entries (`lem:MatElementForm`), explicit $k = 0$ eigenvalues and eigenvectors
(`thm:PMatrixEigV`), explicit matching condition, unique interface coupling $c_{\mathrm{I}}^*$,
and identical-bulk example (`thm:MatchingZero`, `rmk:TypeI`), spectral isolation /
invertibility, and normalized real zero-mode basis `uA`, `uB` for Borui Miao and Yi Zhu,
*Zero-energy Edge States of Tight-Binding Models for Generalized Honeycomb-Structured Materials*
(`arXiv:2504.09565v2`, `Manuscript_rev2.tex`, Subsections
3.1–3.3, `L645–769`).

## Source correspondence

Corresponds to `Manuscript_rev2.tex`, `L645–769`:
- `thm:ZeroEigenvalueI` (`L649–670`): `matA1_inv_mul_matA1Tilde`, `matA6_inv_mul_matA6Tilde`,
  `thm_ZeroEigenvalueI`, `ker_hamI_dichotomy`.
- `lem:MatElementForm` (`L674–682`): `alphaI0`, `betaI0`, `gammaI0`, `lem_MatElementForm`.
- `thm:PMatrixEigV` (`L684–738`): `f1I`, `lam1I`, `lam2I`, `thm_PMatrixEigV`, `f1I_add_inv`.
- `thm:MatchingZero` (`L744–750`), `rmk:TypeI` (`L751–757`), zero-mode basis (`L758–767`):
  `cStarI`, `thm_MatchingZero`, `existsUnique_cStarI`, `rmk_TypeI_identical_bulks_example`,
  `isolated_zero_spectrum_hamI_zero_of_matching`, `isUnit_hamI_zero_of_not_matching`,
  `exists_real_orthonormal_ker_hamI_zero`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Matrix Metric Topology
open scoped ENNReal InnerProduct InnerProductSpace lp

namespace Papers.arxiv_2504_09565

/-! ### 1. Interface matrices, decoupled reconstruction, and `thm:ZeroEigenvalueI` -/

private lemma inv_mul_eq_of_mul_eq {A X Y : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsUnit A.det)
    (h : A * Y = X) : A⁻¹ * X = Y := by
  rw [← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.one_mul]

/-- Explicit interface ratio matrix $A_1(b_+, \delta_+, k)^{-1} \widetilde{A}_1(k)$. -/
theorem matA1_inv_mul_matA1Tilde {bPlus δPlus c : ℝ} (hb : bPlus ≠ 0) (hbe : bPlus + δPlus ≠ 0)
    (k : ℂ) :
    (matA1 bPlus δPlus k)⁻¹ * matA1Tilde bPlus c k =
      Matrix.diagonal ![1, (c : ℂ) / ((bPlus + δPlus : ℝ) : ℂ)] := by
  refine inv_mul_eq_of_mul_eq (isUnit_det_matA1 hb hbe k) ?_
  have hbeC : ((bPlus + δPlus : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbe
  ext i j
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, matA1_def, matA1Tilde_def, Matrix.of_apply,
      Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hbeC]; ring

/-- Explicit interface ratio matrix $A_6(b_-, \delta_-, k)^{-1} \widetilde{A}_6$. -/
theorem matA6_inv_mul_matA6Tilde {bMinus δMinus c : ℝ} (hb : bMinus ≠ 0)
    (hbe : bMinus + δMinus ≠ 0) (k : ℂ) :
    (matA6 bMinus δMinus k)⁻¹ * matA6Tilde bMinus c =
      Matrix.diagonal ![(c : ℂ) / ((bMinus + δMinus : ℝ) : ℂ), 1] := by
  refine inv_mul_eq_of_mul_eq (isUnit_det_matA6 hb hbe k) ?_
  have hbeC : ((bMinus + δMinus : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbe
  ext i j
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, matA6_def, matA6Tilde_def, Matrix.of_apply,
      Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hbeC]; ring

private lemma propMatI_inv_eq {b ε : ℝ} (hb : b ≠ 0) (hbe : b + ε ≠ 0) (k : ℂ) :
    (propMatI b ε k)⁻¹ = -((matA1 b ε k)⁻¹ * matA2 b ε k * (matA3 b ε k)⁻¹ *
      matA4 b ε k * (matA5 b ε k)⁻¹ * matA6 b ε k) := by
  have hmul : propMatI b ε k * -((matA1 b ε k)⁻¹ * matA2 b ε k * (matA3 b ε k)⁻¹ *
      matA4 b ε k * (matA5 b ε k)⁻¹ * matA6 b ε k) = 1 := by
    rw [propMatI_def, neg_mul_neg]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (matA1 b ε k), Matrix.mul_nonsing_inv _ (isUnit_det_matA1 hb hbe k),
      Matrix.one_mul, ← Matrix.mul_assoc (matA2 b ε k)⁻¹,
      Matrix.nonsing_inv_mul _ (isUnit_det_matA2 hb ε k), Matrix.one_mul,
      ← Matrix.mul_assoc (matA3 b ε k), Matrix.mul_nonsing_inv _ (isUnit_det_matA3 hb hbe k),
      Matrix.one_mul, ← Matrix.mul_assoc (matA4 b ε k)⁻¹,
      Matrix.nonsing_inv_mul _ (isUnit_det_matA4 hb hbe k), Matrix.one_mul,
      ← Matrix.mul_assoc (matA5 b ε k), Matrix.mul_nonsing_inv _ (isUnit_det_matA5 hb ε k),
      Matrix.one_mul, Matrix.nonsing_inv_mul _ (isUnit_det_matA6 hb hbe k)]
  simpa [Matrix.mul_one] using inv_mul_eq_of_mul_eq (isUnit_det_propMatI hb hbe k) hmul

private lemma fin2_norm_sq_le (x : Fin 2 → ℂ) : ‖x‖ ^ 2 ≤ ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  have hle : ‖x‖ ≤ Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖x 1‖])
      · exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖x 0‖])
  calc ‖x‖ ^ 2 ≤ Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := Real.sq_sqrt (by positivity)

private lemma summable_mulVec_sq (M : Matrix (Fin 2) (Fin 2) ℂ) {f : ℕ → Fin 2 → ℂ}
    (hf : Summable fun m ↦ ‖f m‖ ^ 2) : Summable fun m ↦ ‖M *ᵥ f m‖ ^ 2 := by
  set C : ℝ := max (‖M 0 0‖ + ‖M 0 1‖) (‖M 1 0‖ + ‖M 1 1‖)
  have hC : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  refine (hf.mul_left (C ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun m ↦ ?_
  have hle : ‖M *ᵥ f m‖ ≤ C * ‖f m‖ :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))).mpr fun i ↦ by
      have hi : ‖(M *ᵥ f m) i‖ ≤ (‖M i 0‖ + ‖M i 1‖) * ‖f m‖ := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have h0 := norm_le_pi_norm (f m) 0; have h1 := norm_le_pi_norm (f m) 1
        calc ‖M i 0 * f m 0 + M i 1 * f m 1‖
            ≤ ‖M i 0‖ * ‖f m 0‖ + ‖M i 1‖ * ‖f m 1‖ := by
              simpa only [norm_mul] using norm_add_le (M i 0 * f m 0) (M i 1 * f m 1)
          _ ≤ ‖M i 0‖ * ‖f m‖ + ‖M i 1‖ * ‖f m‖ := by gcongr
          _ = (‖M i 0‖ + ‖M i 1‖) * ‖f m‖ := by ring
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      · exact hi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2

private def intFourEquiv : (Fin 4 × ℕ) ≃ ℤ where
  toFun p := match p.1 with
    | 0 => 2 * (p.2 : ℤ) | 1 => 2 * (p.2 : ℤ) + 1
    | 2 => -2 * (p.2 : ℤ) - 1 | 3 => -2 * (p.2 : ℤ) - 2
  invFun n :=
    if 0 ≤ n then if n.toNat % 2 = 0 then (0, n.toNat / 2) else (1, n.toNat / 2)
    else if (-n - 1).toNat % 2 = 0 then (2, (-n - 1).toNat / 2) else (3, (-n - 1).toNat / 2)
  left_inv p := by
    rcases p with ⟨i, m⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    · dsimp only; split_ifs <;> try omega
      congr 1; omega
  right_inv n := by dsimp only; split_ifs <;> dsimp only <;> omega

private def reconXPos (bPlus δPlus c : ℝ) (k : ℂ) (v₀ : Fin 2 → ℂ) (m : ℕ) : Fin 2 → ℂ :=
  (propMatI bPlus δPlus k) ^ m *ᵥ ((matA1 bPlus δPlus k)⁻¹ *ᵥ (matA1Tilde bPlus c k *ᵥ v₀))
private def reconYPos (bPlus δPlus c : ℝ) (k : ℂ) (v₀ : Fin 2 → ℂ) (m : ℕ) : Fin 2 → ℂ :=
  -((matA2 bPlus δPlus k)⁻¹ *ᵥ (matA1 bPlus δPlus k *ᵥ reconXPos bPlus δPlus c k v₀ m))
private def reconZPos (bPlus δPlus c : ℝ) (k : ℂ) (v₀ : Fin 2 → ℂ) (m : ℕ) : Fin 2 → ℂ :=
  -((matA4 bPlus δPlus k)⁻¹ *ᵥ (matA3 bPlus δPlus k *ᵥ reconYPos bPlus δPlus c k v₀ m))
private def reconXNeg (bMinus δMinus c : ℝ) (k : ℂ) (v₀ : Fin 2 → ℂ) (m : ℕ) : Fin 2 → ℂ :=
  ((propMatI bMinus δMinus k)⁻¹) ^ m *ᵥ ((matA6 bMinus δMinus k)⁻¹ *ᵥ (matA6Tilde bMinus c *ᵥ v₀))
private def reconYNeg (bMinus δMinus c : ℝ) (k : ℂ) (v₀ : Fin 2 → ℂ) (m : ℕ) : Fin 2 → ℂ :=
  -((matA5 bMinus δMinus k)⁻¹ *ᵥ (matA6 bMinus δMinus k *ᵥ reconXNeg bMinus δMinus c k v₀ m))
private def reconZNeg (bMinus δMinus c : ℝ) (k : ℂ) (v₀ : Fin 2 → ℂ) (m : ℕ) : Fin 2 → ℂ :=
  -((matA3 bMinus δMinus k)⁻¹ *ᵥ (matA4 bMinus δMinus k *ᵥ reconYNeg bMinus δMinus c k v₀ m))

private def reconSite (a3 a4 a5 : ℂ) : Fin 6 → ℂ
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => a3 | 4 => a4 | 5 => a5

private def reconSeq (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (v₀ : Fin 2 → ℂ) (n : ℤ) :
    Fin 6 → ℂ :=
  match intFourEquiv.symm n with
  | (0, m) => reconSite (reconXPos bPlus δPlus c k v₀ m 0)
      (reconYPos bPlus δPlus c k v₀ m 1) (reconYPos bPlus δPlus c k v₀ m 0)
  | (1, m) => reconSite (reconZPos bPlus δPlus c k v₀ m 1)
      (reconZPos bPlus δPlus c k v₀ m 0) (reconXPos bPlus δPlus c k v₀ (m + 1) 1)
  | (2, m) => reconSite (reconYNeg bMinus δMinus c k v₀ m 1)
      (reconYNeg bMinus δMinus c k v₀ m 0) (reconXNeg bMinus δMinus c k v₀ m 1)
  | (3, m) => reconSite (reconXNeg bMinus δMinus c k v₀ (m + 1) 0)
      (reconZNeg bMinus δMinus c k v₀ m 1) (reconZNeg bMinus δMinus c k v₀ m 0)

private lemma reconSeq_four (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (v₀ : Fin 2 → ℂ) (m : ℕ) :
    reconSeq bPlus δPlus bMinus δMinus c k v₀ (2 * (m : ℤ)) =
      reconSite (reconXPos bPlus δPlus c k v₀ m 0)
        (reconYPos bPlus δPlus c k v₀ m 1) (reconYPos bPlus δPlus c k v₀ m 0) ∧
    reconSeq bPlus δPlus bMinus δMinus c k v₀ (2 * (m : ℤ) + 1) =
      reconSite (reconZPos bPlus δPlus c k v₀ m 1)
        (reconZPos bPlus δPlus c k v₀ m 0) (reconXPos bPlus δPlus c k v₀ (m + 1) 1) ∧
    reconSeq bPlus δPlus bMinus δMinus c k v₀ (-2 * (m : ℤ) - 1) =
      reconSite (reconYNeg bMinus δMinus c k v₀ m 1)
        (reconYNeg bMinus δMinus c k v₀ m 0) (reconXNeg bMinus δMinus c k v₀ m 1) ∧
    reconSeq bPlus δPlus bMinus δMinus c k v₀ (-2 * (m : ℤ) - 2) =
      reconSite (reconXNeg bMinus δMinus c k v₀ (m + 1) 0)
        (reconZNeg bMinus δMinus c k v₀ m 1) (reconZNeg bMinus δMinus c k v₀ m 0) :=
  ⟨by change reconSeq _ _ _ _ _ _ _ (intFourEquiv (0, m)) = _
      simp only [reconSeq, Equiv.symm_apply_apply],
   by change reconSeq _ _ _ _ _ _ _ (intFourEquiv (1, m)) = _
      simp only [reconSeq, Equiv.symm_apply_apply],
   by change reconSeq _ _ _ _ _ _ _ (intFourEquiv (2, m)) = _
      simp only [reconSeq, Equiv.symm_apply_apply],
   by change reconSeq _ _ _ _ _ _ _ (intFourEquiv (3, m)) = _
      simp only [reconSeq, Equiv.symm_apply_apply]⟩

private lemma reconSeq_zero_init {bPlus δPlus bMinus δMinus c : ℝ} (hbP : bPlus ≠ 0)
    (hbdP : bPlus + δPlus ≠ 0) (hbM : bMinus ≠ 0) (hbdM : bMinus + δMinus ≠ 0)
    (k : ℂ) (v₀ : Fin 2 → ℂ) :
    reconSeq bPlus δPlus bMinus δMinus c k v₀ 0 3 = v₀ 0 ∧
      reconSeq bPlus δPlus bMinus δMinus c k v₀ (-1) 5 = v₀ 1 := by
  have h := reconSeq_four bPlus δPlus bMinus δMinus c k v₀ 0
  have h0 := h.1
  have hm := h.2.2.1
  simp only [Nat.cast_zero, mul_zero, zero_sub] at h0 hm
  rw [h0, hm]; dsimp only [reconSite, reconXPos, reconXNeg]
  rw [pow_zero, pow_zero, Matrix.one_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, matA1_inv_mul_matA1Tilde hbP hbdP k,
    matA6_inv_mul_matA6Tilde hbM hbdM k]
  simp [Matrix.mulVec_diagonal]

private lemma reconSeq_zero_012 (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (v₀ : Fin 2 → ℂ)
    (n : ℤ) : reconSeq bPlus δPlus bMinus δMinus c k v₀ n 0 = 0 ∧
      reconSeq bPlus δPlus bMinus δMinus c k v₀ n 1 = 0 ∧
      reconSeq bPlus δPlus bMinus δMinus c k v₀ n 2 = 0 := by
  obtain ⟨⟨i, m⟩, rfl⟩ := intFourEquiv.surjective n
  dsimp only [reconSeq]; rw [Equiv.symm_apply_apply]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, rfl⟩

private lemma mulVec_neg_inv_add_eq_zero {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsUnit M.det)
    (x : Fin 2 → ℂ) : M *ᵥ (-(M⁻¹ *ᵥ x)) + x = 0 := by
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec,
    neg_add_cancel]

private lemma reconSeq_isDecoupled {bPlus δPlus bMinus δMinus c : ℝ} (hbP : bPlus ≠ 0)
    (hbdP : bPlus + δPlus ≠ 0) (hbM : bMinus ≠ 0) (hbdM : bMinus + δMinus ≠ 0)
    (k : ℂ) (v₀ : Fin 2 → ℂ) :
    IsDecoupledZeroModeI bPlus δPlus bMinus δMinus c k
      (reconSeq bPlus δPlus bMinus δMinus c k v₀) := by
  have h21 : ∀ m, matA2 bPlus δPlus k *ᵥ reconYPos bPlus δPlus c k v₀ m +
      matA1 bPlus δPlus k *ᵥ reconXPos bPlus δPlus c k v₀ m = 0 := fun m ↦
    mulVec_neg_inv_add_eq_zero (isUnit_det_matA2 hbP δPlus k) _
  have h43 : ∀ m, matA4 bPlus δPlus k *ᵥ reconZPos bPlus δPlus c k v₀ m +
      matA3 bPlus δPlus k *ᵥ reconYPos bPlus δPlus c k v₀ m = 0 := fun m ↦
    mulVec_neg_inv_add_eq_zero (isUnit_det_matA4 hbP hbdP k) _
  have h65 : ∀ m, matA6 bPlus δPlus k *ᵥ reconXPos bPlus δPlus c k v₀ (m + 1) +
      matA5 bPlus δPlus k *ᵥ reconZPos bPlus δPlus c k v₀ m = 0 := fun m ↦ by
    have hr : reconXPos bPlus δPlus c k v₀ (m + 1) =
        -((matA6 bPlus δPlus k)⁻¹ *ᵥ (matA5 bPlus δPlus k *ᵥ reconZPos bPlus δPlus c k v₀ m)) := by
      dsimp only [reconXPos, reconZPos, reconYPos]
      rw [pow_succ', ← Matrix.mulVec_mulVec, propMatI_def, Matrix.neg_mulVec]
      simp only [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hr]; exact mulVec_neg_inv_add_eq_zero (isUnit_det_matA6 hbP hbdP k) _
  have h56 : ∀ m, matA5 bMinus δMinus k *ᵥ reconYNeg bMinus δMinus c k v₀ m +
      matA6 bMinus δMinus k *ᵥ reconXNeg bMinus δMinus c k v₀ m = 0 := fun m ↦
    mulVec_neg_inv_add_eq_zero (isUnit_det_matA5 hbM δMinus k) _
  have h34 : ∀ m, matA3 bMinus δMinus k *ᵥ reconZNeg bMinus δMinus c k v₀ m +
      matA4 bMinus δMinus k *ᵥ reconYNeg bMinus δMinus c k v₀ m = 0 := fun m ↦
    mulVec_neg_inv_add_eq_zero (isUnit_det_matA3 hbM hbdM k) _
  have h12 : ∀ m, matA1 bMinus δMinus k *ᵥ reconXNeg bMinus δMinus c k v₀ (m + 1) +
      matA2 bMinus δMinus k *ᵥ reconZNeg bMinus δMinus c k v₀ m = 0 := fun m ↦ by
    have hr : reconXNeg bMinus δMinus c k v₀ (m + 1) =
        -((matA1 bMinus δMinus k)⁻¹ *ᵥ (matA2 bMinus δMinus k *ᵥ reconZNeg bMinus δMinus c k v₀ m))
          := by
      dsimp only [reconXNeg, reconZNeg, reconYNeg]
      rw [pow_succ', ← Matrix.mulVec_mulVec, propMatI_inv_eq hbM hbdM k, Matrix.neg_mulVec]
      simp only [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hr]; exact mulVec_neg_inv_add_eq_zero (isUnit_det_matA1 hbM hbdM k) _
  rw [isDecoupledZeroModeI_iff]; intro n
  obtain ⟨⟨i, m⟩, rfl⟩ := intFourEquiv.surjective n
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    dsimp only [intFourEquiv, Equiv.coe_fn_mk]
  · have hpre : (cI bPlus δPlus bMinus δMinus c (2 * (m : ℤ) - 1) : ℂ) *
        reconSeq bPlus δPlus bMinus δMinus c k v₀ (2 * (m : ℤ) - 1) 5 =
        ((bPlus + δPlus : ℝ) : ℂ) * reconXPos bPlus δPlus c k v₀ m 1 := by
      rcases m with _ | m
      · simp only [Nat.cast_zero, mul_zero, zero_sub, cI_neg_one]
        rw [(reconSeq_zero_init hbP hbdP hbM hbdM k v₀).2]; dsimp only [reconXPos]
        rw [pow_zero, Matrix.one_mulVec, Matrix.mulVec_mulVec, matA1_inv_mul_matA1Tilde hbP hbdP k]
        simp only [Matrix.mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hbdPC : ((bPlus + δPlus : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbdP
        rw [← mul_assoc, mul_div_cancel₀ _ hbdPC]
      · rw [show 2 * ((m + 1 : ℕ) : ℤ) - 1 = 2 * (m : ℤ) + 1 by push_cast; ring,
          cI_of_nonneg _ _ _ _ _ (by omega), (reconSeq_four _ _ _ _ _ _ _ m).2.1]; rfl
    have e0 := congrFun (h21 m) 0; have e1 := congrFun (h21 m) 1; have e2 := congrFun (h43 m) 1
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      matA1_def, matA2_def, matA3_def, matA4_def, Matrix.of_apply] at e0 e1 e2
    rw [bI_of_nonneg _ _ (by omega), dI_of_nonneg _ _ _ _ (by omega),
      cI_of_nonneg _ _ _ _ _ (show (0 : ℤ) ≤ 2 * (m : ℤ) by omega),
      (reconSeq_four _ _ _ _ _ _ _ m).1,
      (reconSeq_four _ _ _ _ _ _ _ m).2.1]; dsimp only [reconSite]
    exact ⟨by linear_combination e1 - Complex.exp (-Complex.I * k) * hpre,
      by linear_combination e0, by linear_combination e2⟩
  · have e0 := congrFun (h43 m) 0; have e1 := congrFun (h65 m) 0; have e2 := congrFun (h65 m) 1
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      matA3_def, matA4_def, matA5_def, matA6_def, Matrix.of_apply] at e0 e1 e2
    rw [bI_of_nonneg _ _ (by omega), dI_of_nonneg _ _ _ _ (by omega),
      cI_of_nonneg _ _ _ _ _ (by omega), show 2 * (m : ℤ) + 1 - 1 = 2 * (m : ℤ) by ring,
      show 2 * (m : ℤ) + 1 + 1 = 2 * ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      cI_of_nonneg _ _ _ _ _ (by omega), (reconSeq_four _ _ _ _ _ _ _ m).2.1,
      (reconSeq_four _ _ _ _ _ _ _ m).1, (reconSeq_four _ _ _ _ _ _ _ (m + 1)).1]
    dsimp only [reconSite]
    exact ⟨by linear_combination e0, by linear_combination e2, by linear_combination e1⟩
  · have hnxt : (cI bPlus δPlus bMinus δMinus c (-2 * (m : ℤ) - 1) : ℂ) *
        reconSeq bPlus δPlus bMinus δMinus c k v₀ (-2 * (m : ℤ) - 1 + 1) 3 =
        ((bMinus + δMinus : ℝ) : ℂ) * reconXNeg bMinus δMinus c k v₀ m 0 := by
      rcases m with _ | m
      · simp only [Nat.cast_zero, mul_zero, zero_sub, neg_add_cancel, cI_neg_one]
        rw [(reconSeq_zero_init hbP hbdP hbM hbdM k v₀).1]; dsimp only [reconXNeg]
        rw [pow_zero, Matrix.one_mulVec, Matrix.mulVec_mulVec, matA6_inv_mul_matA6Tilde hbM hbdM k]
        simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero]
        have hbdMC : ((bMinus + δMinus : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbdM
        rw [← mul_assoc, mul_div_cancel₀ _ hbdMC]
      · rw [show -2 * ((m + 1 : ℕ) : ℤ) - 1 + 1 = -2 * (m : ℤ) - 2 by push_cast; ring,
          cI_of_le_neg_two _ _ _ _ _ (by omega), (reconSeq_four _ _ _ _ _ _ _ m).2.2.2]; rfl
    have e0 := congrFun (h34 m) 0; have e1 := congrFun (h56 m) 0; have e2 := congrFun (h56 m) 1
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      matA3_def, matA4_def, matA5_def, matA6_def, Matrix.of_apply] at e0 e1 e2
    rw [bI_of_neg _ _ (by omega), dI_of_neg _ _ _ _ (by omega),
      show -2 * (m : ℤ) - 1 - 1 = -2 * (m : ℤ) - 2 by ring,
      cI_of_le_neg_two _ _ _ _ _ (by omega), (reconSeq_four _ _ _ _ _ _ _ m).2.2.1,
      (reconSeq_four _ _ _ _ _ _ _ m).2.2.2]; dsimp only [reconSite]
    exact ⟨by linear_combination e0, by linear_combination e2, by linear_combination e1 - hnxt⟩
  · have e0 := congrFun (h34 m) 1; have e1 := congrFun (h12 m) 0; have e2 := congrFun (h12 m) 1
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      matA1_def, matA2_def, matA3_def, matA4_def, Matrix.of_apply] at e0 e1 e2
    rw [bI_of_neg _ _ (by omega), dI_of_neg _ _ _ _ (by omega),
      cI_of_le_neg_two _ _ _ _ _ (by omega),
      show -2 * (m : ℤ) - 2 - 1 = -2 * ((m + 1 : ℕ) : ℤ) - 1 by push_cast; ring,
      show -2 * (m : ℤ) - 2 + 1 = -2 * (m : ℤ) - 1 by ring,
      cI_of_le_neg_two _ _ _ _ _ (by omega), (reconSeq_four _ _ _ _ _ _ _ m).2.2.2,
      (reconSeq_four _ _ _ _ _ _ _ (m + 1)).2.2.1, (reconSeq_four _ _ _ _ _ _ _ m).2.2.1]
    dsimp only [reconSite]
    exact ⟨by linear_combination e2, by linear_combination e1, by linear_combination e0⟩

private lemma reconSeq_memℓp {bPlus δPlus bMinus δMinus c : ℝ} (k : ℂ) (v₀ : Fin 2 → ℂ)
    (hPos : Summable fun m : ℕ ↦ ‖reconXPos bPlus δPlus c k v₀ m‖ ^ 2)
    (hNeg : Summable fun m : ℕ ↦ ‖reconXNeg bMinus δMinus c k v₀ m‖ ^ 2) :
    Memℓp (fun n : ℤ ↦ WithLp.toLp 2 (reconSeq bPlus δPlus bMinus δMinus c k v₀ n)) 2 := by
  have hYP : Summable fun m ↦ ‖reconYPos bPlus δPlus c k v₀ m‖ ^ 2 := by
    simpa only [reconYPos, norm_neg, Matrix.mulVec_mulVec] using summable_mulVec_sq _ hPos
  have hZP : Summable fun m ↦ ‖reconZPos bPlus δPlus c k v₀ m‖ ^ 2 := by
    simpa only [reconZPos, norm_neg, Matrix.mulVec_mulVec] using summable_mulVec_sq _ hYP
  have hYN : Summable fun m ↦ ‖reconYNeg bMinus δMinus c k v₀ m‖ ^ 2 := by
    simpa only [reconYNeg, norm_neg, Matrix.mulVec_mulVec] using summable_mulVec_sq _ hNeg
  have hZN : Summable fun m ↦ ‖reconZNeg bMinus δMinus c k v₀ m‖ ^ 2 := by
    simpa only [reconZNeg, norm_neg, Matrix.mulVec_mulVec] using summable_mulVec_sq _ hYN
  have hsite : ∀ a b d : ℂ, ‖WithLp.toLp 2 (reconSite a b d)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖d‖ ^ 2 :=
    fun a b d ↦ by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_six]; simp [reconSite]
  have hc : ∀ (x : Fin 2 → ℂ) (i : Fin 2), ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x i ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two]
  rw [← Equiv.summable_iff intFourEquiv]
  refine (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mpr ⟨fun i ↦ ?_,
    (hasSum_fintype _).summable⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · refine (hPos.add (hYP.add hYP)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun m ↦ ?_
    change ‖WithLp.toLp 2 (reconSeq _ _ _ _ _ _ _ (2 * (m : ℤ)))‖ ^ 2 ≤ _
    rw [(reconSeq_four _ _ _ _ _ _ _ m).1, hsite]
    linarith [hc (reconXPos bPlus δPlus c k v₀ m) 0,
      hc (reconYPos bPlus δPlus c k v₀ m) 1, hc (reconYPos bPlus δPlus c k v₀ m) 0]
  · refine (hZP.add (hZP.add ((summable_nat_add_iff 1).mpr hPos))).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) fun m ↦ ?_
    change ‖WithLp.toLp 2 (reconSeq _ _ _ _ _ _ _ (2 * (m : ℤ) + 1))‖ ^ 2 ≤ _
    rw [(reconSeq_four _ _ _ _ _ _ _ m).2.1, hsite]
    linarith [hc (reconZPos bPlus δPlus c k v₀ m) 1,
      hc (reconZPos bPlus δPlus c k v₀ m) 0, hc (reconXPos bPlus δPlus c k v₀ (m + 1)) 1]
  · refine (hYN.add (hYN.add hNeg)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun m ↦ ?_
    change ‖WithLp.toLp 2 (reconSeq _ _ _ _ _ _ _ (-2 * (m : ℤ) - 1))‖ ^ 2 ≤ _
    rw [(reconSeq_four _ _ _ _ _ _ _ m).2.2.1, hsite]
    linarith [hc (reconYNeg bMinus δMinus c k v₀ m) 1,
      hc (reconYNeg bMinus δMinus c k v₀ m) 0, hc (reconXNeg bMinus δMinus c k v₀ m) 1]
  · refine (((summable_nat_add_iff 1).mpr hNeg).add (hZN.add hZN)).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) fun m ↦ ?_
    change ‖WithLp.toLp 2 (reconSeq _ _ _ _ _ _ _ (-2 * (m : ℤ) - 2))‖ ^ 2 ≤ _
    rw [(reconSeq_four _ _ _ _ _ _ _ m).2.2.2, hsite]
    linarith [hc (reconXNeg bMinus δMinus c k v₀ (m + 1)) 0,
      hc (reconZNeg bMinus δMinus c k v₀ m) 1, hc (reconZNeg bMinus δMinus c k v₀ m) 0]

private lemma eigvec_collinear_of_eigenbasis {P : Matrix (Fin 2) (Fin 2) ℂ}
    {μ₁ μ₂ lam : ℂ} {w₁ w₂ v : Fin 2 → ℂ} (h1 : ‖μ₁‖ < 1) (h2 : 1 < ‖μ₂‖)
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (he1 : P *ᵥ w₁ = μ₁ • w₁) (he2 : P *ᵥ w₂ = μ₂ • w₂)
    (hv : v ≠ 0) (hev : P *ᵥ v = lam • v) :
    (‖lam‖ < 1 → ∃ a : ℂ, a ≠ 0 ∧ v = a • w₁) ∧ (1 < ‖lam‖ → ∃ a : ℂ, a ≠ 0 ∧ v = a • w₂) := by
  have htr : ∀ a b : ℂ, a • w₁ + b • w₂ = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
    have hP0 : a • (μ₁ • w₁) + b • (μ₂ • w₂) = 0 := by
      have := congrArg (P *ᵥ ·) hab
      simpa only [Matrix.mulVec_add, Matrix.mulVec_smul, he1, he2, Matrix.mulVec_zero] using this
    have hsub : (b * (μ₂ - μ₁)) • w₂ = 0 := by
      calc (b * (μ₂ - μ₁)) • w₂ = (a • (μ₁ • w₁) + b • (μ₂ • w₂)) - μ₁ • (a • w₁ + b • w₂) := by
            ext i; simp; ring
        _ = 0 := by rw [hP0, hab, smul_zero, sub_zero]
    have hb0 : b = 0 := (mul_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw₂)).resolve_right
      (sub_ne_zero.mpr fun h ↦ by linarith [congrArg norm h])
    rw [hb0, zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.mp hab).resolve_right hw₁, hb0⟩
  have hdet : w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0 ≠ 0 := fun hd ↦ hw₂ (funext fun i ↦ by
    have hr : ∀ j : Fin 2, w₂ j • w₁ + (-w₁ j) • w₂ = 0 := fun j ↦ by
      ext k; rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
        rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl <;>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      · ring
      · linear_combination -hd
      · linear_combination hd
      · ring
    exact (htr _ _ (hr i)).1)
  let c₁ : ℂ := (v 0 * w₂ 1 - v 1 * w₂ 0) / (w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0)
  let c₂ : ℂ := (w₁ 0 * v 1 - w₁ 1 * v 0) / (w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0)
  have hexp : v = c₁ • w₁ + c₂ • w₂ := by
    ext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    · simp only [c₁, c₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]; ring
  have ⟨hc1, hc2⟩ := htr (c₁ * (μ₁ - lam)) (c₂ * (μ₂ - lam)) (by
    have h1' : P *ᵥ (c₁ • w₁ + c₂ • w₂) = lam • (c₁ • w₁ + c₂ • w₂) := by rw [← hexp, hev]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, he1, he2] at h1'
    ext i; have := congrFun h1' i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    linear_combination this)
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hc20 : c₂ = 0 := (mul_eq_zero.mp hc2).resolve_right
      (sub_ne_zero.mpr fun h ↦ by linarith [congrArg norm h])
    rw [hc20, zero_smul, add_zero] at hexp
    exact ⟨c₁, fun h0 ↦ hv (by rw [hexp, h0, zero_smul]), hexp⟩
  · have hc10 : c₁ = 0 := (mul_eq_zero.mp hc1).resolve_right
      (sub_ne_zero.mpr fun h ↦ by linarith [congrArg norm h])
    rw [hc10, zero_smul, zero_add] at hexp
    exact ⟨c₂, fun h0 ↦ hv (by rw [hexp, h0, zero_smul]), hexp⟩

private lemma kerISubA_decay_iff {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbM : 0 < bMinus) (hbdP : 0 < bPlus + δPlus) (hbdM : 0 < bMinus + δMinus)
    {k : ℝ} (hk : k ∈ Set.Ico (-Real.pi) Real.pi)
    (hP : k ≠ 0 ∨ δPlus ≠ 0) (hM : k ≠ 0 ∨ δMinus ≠ 0)
    {lam₁ lam₂ : ℂ} {v₁ v₂ : Fin 2 → ℂ} (h1lt : ‖lam₁‖ < 1) (hv₁ : v₁ ≠ 0)
    (he₁ : propMatI bPlus δPlus (k : ℂ) *ᵥ v₁ = lam₁ • v₁) (h2gt : 1 < ‖lam₂‖) (hv₂ : v₂ ≠ 0)
    (he₂ : propMatI bMinus δMinus (k : ℂ) *ᵥ v₂ = lam₂ • v₂)
    {u : EdgeState} (hu : u ∈ kerISubA bPlus δPlus bMinus δMinus c (k : ℂ)) :
    (∃ g₁ : ℂ, (matA1 bPlus δPlus (k : ℂ))⁻¹ *ᵥ
      (matA1Tilde bPlus c (k : ℂ) *ᵥ ![u 0 3, u (-1) 5]) = g₁ • v₁) ∧
    (∃ g₂ : ℂ, (matA6 bMinus δMinus (k : ℂ))⁻¹ *ᵥ
      (matA6Tilde bMinus c *ᵥ ![u 0 3, u (-1) 5]) = g₂ • v₂) := by
  obtain ⟨hdec, _⟩ := (mem_kerISubA_iff_decoupled _ _ _ _ _ _ _).mp hu
  have hu_sum : Summable fun n : ℤ ↦ ‖u n‖ ^ 2 := by
    simpa using (lp.memℓp u).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hsumP : Summable fun m : ℕ ↦ ‖(propMatI bPlus δPlus (k : ℂ)) ^ m *ᵥ
      ((matA1 bPlus δPlus (k : ℂ))⁻¹ *ᵥ
        (matA1Tilde bPlus c (k : ℂ) *ᵥ ![u 0 3, u (-1) 5]))‖ ^ 2 := by
    rw [← summable_nat_add_iff 1]
    refine ((hu_sum.comp_injective (show Function.Injective (fun m : ℕ ↦ 2 * ((m + 1 : ℕ) : ℤ))
      from fun _ _ h ↦ by dsimp only at h; omega)).add (hu_sum.comp_injective
      (show Function.Injective (fun m : ℕ ↦ 2 * ((m + 1 : ℕ) : ℤ) - 1) from fun _ _ h ↦ by
        dsimp only at h; omega))).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) fun m ↦ ?_
    rw [← decoupled_prop_pos hbP.ne' hbdP.ne' hdec (by omega : 1 ≤ m + 1)]
    exact (fin2_norm_sq_le _).trans (add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ _) 2))
  have hsumM : Summable fun m : ℕ ↦ ‖((propMatI bMinus δMinus (k : ℂ))⁻¹) ^ m *ᵥ
      ((matA6 bMinus δMinus (k : ℂ))⁻¹ *ᵥ (matA6Tilde bMinus c *ᵥ ![u 0 3, u (-1) 5]))‖ ^ 2 := by
    rw [← summable_nat_add_iff 1]
    refine ((hu_sum.comp_injective (show Function.Injective (fun m : ℕ ↦ -2 * ((m + 1 : ℕ) : ℤ))
      from fun _ _ h ↦ by dsimp only at h; omega)).add (hu_sum.comp_injective
      (show Function.Injective (fun m : ℕ ↦ -2 * ((m + 1 : ℕ) : ℤ) - 1) from fun _ _ h ↦ by
        dsimp only at h; omega))).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) fun m ↦ ?_
    rw [← decoupled_prop_neg hbM.ne' hbdM.ne' hdec (by omega : 1 ≤ m + 1)]
    exact (fin2_norm_sq_le _).trans (add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ _) 2))
  obtain ⟨μ₁, μ₂, w₁, w₂, _, hμ1p, hμ1lt, hμ2gt, _, hw₁, hw₂, hwe1, hwe2⟩ :=
    propMatI_eigenvalues hbP hbdP hk hP
  obtain ⟨ν₁, ν₂, z₁, z₂, _, hν1p, hν1lt, hν2gt, _, hz₁, hz₂, hze1, hze2⟩ :=
    propMatI_eigenvalues hbM hbdM hk hM
  obtain ⟨a₁, ha₁, hv1_eq⟩ :=
    (eigvec_collinear_of_eigenbasis hμ1lt hμ2gt hw₁ hw₂ hwe1 hwe2 hv₁ he₁).1 h1lt
  obtain ⟨a₂, ha₂, hv2_eq⟩ :=
    (eigvec_collinear_of_eigenbasis hν1lt hν2gt hz₁ hz₂ hze1 hze2 hv₂ he₂).2 h2gt
  obtain ⟨c₁, hc₁⟩ := (propMatI_l2_decay_iff _ hμ1p hμ1lt hμ2gt hw₁ hw₂ hwe1 hwe2 _).1.1.mp hsumP
  obtain ⟨c₂, hc₂⟩ := (propMatI_l2_decay_iff _ hν1p hν1lt hν2gt hz₁ hz₂ hze1 hze2 _).2.1.mp hsumM
  exact ⟨⟨c₁ / a₁, by rw [hc₁, hv1_eq, smul_smul, div_mul_cancel₀ _ ha₁]⟩,
    ⟨c₂ / a₂, by rw [hc₂, hv2_eq, smul_smul, div_mul_cancel₀ _ ha₂]⟩⟩

private lemma finrank_ker_hamI_eq_two_mul_kerISubA {bPlus δPlus bMinus δMinus : ℝ} (c : ℝ)
    (hbP : bPlus ≠ 0) (hbdP : bPlus + δPlus ≠ 0) (hbM : bMinus ≠ 0) (hbdM : bMinus + δMinus ≠ 0)
    (k : ℝ) :
    Module.finrank ℂ (LinearMap.ker (hamI bPlus δPlus bMinus δMinus c (k : ℂ)).toLinearMap) =
      2 * Module.finrank ℂ (kerISubA bPlus δPlus bMinus δMinus c (k : ℂ)) := by
  have : FiniteDimensional ℂ (kerISubA bPlus δPlus bMinus δMinus c (k : ℂ)) :=
    finiteDimensional_kerISubA hbP hbdP hbM hbdM (k : ℂ)
  let e := kerITimeRevEquiv bPlus δPlus bMinus δMinus c k
  let bA := Module.finBasis ℂ (kerISubA bPlus δPlus bMinus δMinus c (k : ℂ))
  have hli : LinearIndependent ℂ (e ∘ bA) := by
    rw [linearIndependent_iff']; intro s g hg i hi
    have hg0 : ∑ j ∈ s, star (g j) • bA j = 0 := by
      have h := congrArg e.symm hg
      simp only [map_zero, map_sum, map_smulₛₗ, Function.comp_apply, e.symm_apply_apply] at h
      exact h
    exact star_eq_zero.mp ((linearIndependent_iff'.mp bA.linearIndependent) s _ hg0 i hi)
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range (e ∘ bA)) := fun y _ ↦ by
    have hy : e.symm y ∈ Submodule.span ℂ (Set.range bA) := bA.span_eq ▸ Submodule.mem_top
    have hmap := Submodule.apply_mem_span_image_of_mem_span e.toLinearMap hy
    rw [LinearEquiv.coe_toLinearMap, ← Set.range_comp, e.apply_symm_apply] at hmap; exact hmap
  let bB := Module.Basis.mk hli hspan
  have : FiniteDimensional ℂ (kerISubB bPlus δPlus bMinus δMinus c (k : ℂ)) :=
    Module.Finite.of_basis bB
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (kerISubA bPlus δPlus bMinus δMinus c (k : ℂ)) (kerISubB bPlus δPlus bMinus δMinus c (k : ℂ))
  rw [← ker_hamI_eq_sup,
    disjoint_iff.mp (disjoint_kerISubA_kerISubB bPlus δPlus bMinus δMinus c (k : ℂ)),
    finrank_bot, add_zero, Module.finrank_eq_card_basis bB, Fintype.card_fin] at hsup
  omega

private lemma finrank_kerISubA_le_one {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbM : 0 < bMinus) (hc : 0 < c)
    (hbdP : 0 < bPlus + δPlus) (hbdM : 0 < bMinus + δMinus)
    {k : ℝ} (hk : k ∈ Set.Ico (-Real.pi) Real.pi)
    (hP : k ≠ 0 ∨ δPlus ≠ 0) (hM : k ≠ 0 ∨ δMinus ≠ 0)
    {lam₁ lam₂ : ℂ} {v₁ v₂ : Fin 2 → ℂ} (h1lt : ‖lam₁‖ < 1) (hv₁ : v₁ ≠ 0)
    (he₁ : propMatI bPlus δPlus (k : ℂ) *ᵥ v₁ = lam₁ • v₁) (h2gt : 1 < ‖lam₂‖) (hv₂ : v₂ ≠ 0)
    (he₂ : propMatI bMinus δMinus (k : ℂ) *ᵥ v₂ = lam₂ • v₂) :
    Module.finrank ℂ (kerISubA bPlus δPlus bMinus δMinus c (k : ℂ)) ≤ 1 := by
  obtain ⟨i₀, hv₁i₀⟩ : ∃ i₀ : Fin 2, v₁ i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hv₁ (funext h)
  let L : kerISubA bPlus δPlus bMinus δMinus c (k : ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun u ↦ ((matA1 bPlus δPlus (k : ℂ))⁻¹ *ᵥ
        (matA1Tilde bPlus c (k : ℂ) *ᵥ ![u.1 0 3, u.1 (-1) 5])) i₀
      map_add' := fun u v ↦ by
        have hv : ![(u.1 + v.1 : EdgeState) 0 3, (u.1 + v.1 : EdgeState) (-1) 5] =
            ![u.1 0 3, u.1 (-1) 5] + ![v.1 0 3, v.1 (-1) 5] := by
          ext i; fin_cases i <;> rfl
        change (((matA1 bPlus δPlus (k : ℂ))⁻¹ *ᵥ (matA1Tilde bPlus c (k : ℂ) *ᵥ
          ![(u.1 + v.1 : EdgeState) 0 3, (u.1 + v.1 : EdgeState) (-1) 5])) i₀) = _
        rw [hv, Matrix.mulVec_add, Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun a u ↦ by
        have hv : ![(a • u.1 : EdgeState) 0 3, (a • u.1 : EdgeState) (-1) 5] =
            a • ![u.1 0 3, u.1 (-1) 5] := by
          ext i; fin_cases i <;> rfl
        change (((matA1 bPlus δPlus (k : ℂ))⁻¹ *ᵥ (matA1Tilde bPlus c (k : ℂ) *ᵥ
          ![(a • u.1 : EdgeState) 0 3, (a • u.1 : EdgeState) (-1) 5])) i₀) = _
        rw [hv, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply]; rfl }
  have hinj : Function.Injective L := fun u v huv ↦ Subtype.ext (sub_eq_zero.mp (by
    have hdiff := Submodule.sub_mem (kerISubA bPlus δPlus bMinus δMinus c (k : ℂ)) u.2 v.2
    obtain ⟨g₁, hg₁⟩ := (kerISubA_decay_iff hbP hbM hbdP hbdM hk hP hM h1lt hv₁ he₁ h2gt hv₂ he₂
      hdiff).1
    have hg10 : g₁ = 0 := (mul_eq_zero.mp (show g₁ * v₁ i₀ = 0 by
      have : L (u - v) = 0 := by rw [map_sub, huv, sub_self]
      rw [← this]; exact (congrFun hg₁ i₀).symm)).resolve_right hv₁i₀
    rw [hg10, zero_smul, Matrix.mulVec_mulVec, matA1_inv_mul_matA1Tilde hbP.ne' hbdP.ne'] at hg₁
    have h0 := congrFun hg₁ 0; have h1 := congrFun hg₁ 1
    simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, Pi.zero_apply] at h0 h1
    exact kerISubA_eq_zero_of_init_zero hbP.ne' hbdP.ne' hbM.ne' hbdM.ne' (k : ℂ) hdiff h0
      ((mul_eq_zero.mp h1).resolve_left (div_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne')
        (Complex.ofReal_ne_zero.mpr hbdP.ne')))))
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

private lemma reconEdgeState {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbM : 0 < bMinus) (hc : 0 < c)
    (hbdP : 0 < bPlus + δPlus) (hbdM : 0 < bMinus + δMinus)
    {k : ℝ} (hk : k ∈ Set.Ico (-Real.pi) Real.pi)
    (hP : k ≠ 0 ∨ δPlus ≠ 0) (hM : k ≠ 0 ∨ δMinus ≠ 0)
    {lam₁ lam₂ : ℂ} {v₁ v₂ : Fin 2 → ℂ} (h1lt : ‖lam₁‖ < 1) (hv₁ : v₁ ≠ 0)
    (he₁ : propMatI bPlus δPlus (k : ℂ) *ᵥ v₁ = lam₁ • v₁) (h2gt : 1 < ‖lam₂‖) (hv₂ : v₂ ≠ 0)
    (he₂ : propMatI bMinus δMinus (k : ℂ) *ᵥ v₂ = lam₂ • v₂)
    {g₅ : ℂ}
    (hmatch : Matrix.diagonal ![1, (((bPlus + δPlus) * (bMinus + δMinus) / c ^ 2 : ℝ) : ℂ)] *ᵥ
      v₁ = g₅ • v₂) :
    ∃ u : EdgeState, u ∈ kerISubA bPlus δPlus bMinus δMinus c (k : ℂ) ∧ u ≠ 0 ∧
      u 0 3 = v₁ 0 ∧ u (-1) 5 = (((bPlus + δPlus) / c : ℝ) : ℂ) * v₁ 1 ∧
      ∀ n j, u n j = reconSeq bPlus δPlus bMinus δMinus c (k : ℂ)
        ![v₁ 0, (((bPlus + δPlus) / c : ℝ) : ℂ) * v₁ 1] n j := by
  let v₀ : Fin 2 → ℂ := ![v₁ 0, (((bPlus + δPlus) / c : ℝ) : ℂ) * v₁ 1]
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hbdPC : (bPlus : ℂ) + (δPlus : ℂ) ≠ 0 := by exact_mod_cast hbdP.ne'
  have hbdMC : (bMinus : ℂ) + (δMinus : ℂ) ≠ 0 := by exact_mod_cast hbdM.ne'
  have hwP : (matA1 bPlus δPlus (k : ℂ))⁻¹ *ᵥ (matA1Tilde bPlus c (k : ℂ) *ᵥ v₀) = v₁ := by
    rw [Matrix.mulVec_mulVec, matA1_inv_mul_matA1Tilde hbP.ne' hbdP.ne']
    ext i; rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · simp [v₀, Matrix.mulVec_diagonal]
    · simp only [v₀, Matrix.mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast; field_simp [hcC, hbdPC]
  have hwM : (matA6 bMinus δMinus (k : ℂ))⁻¹ *ᵥ (matA6Tilde bMinus c *ᵥ v₀) =
      (((c / (bMinus + δMinus) : ℝ) : ℂ) * g₅) • v₂ := by
    rw [Matrix.mulVec_mulVec, matA6_inv_mul_matA6Tilde hbM.ne' hbdM.ne', mul_smul, ← hmatch]
    ext i; rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · simp [v₀, Matrix.mulVec_diagonal]
    · simp only [v₀, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      push_cast; field_simp [hcC, hbdMC]
  obtain ⟨μ₁, μ₂, w₁, w₂, _, hμ1p, hμ1lt, hμ2gt, _, hw₁, hw₂, hwe1, hwe2⟩ :=
    propMatI_eigenvalues hbP hbdP hk hP
  obtain ⟨ν₁, ν₂, z₁, z₂, _, hν1p, hν1lt, hν2gt, _, hz₁, hz₂, hze1, hze2⟩ :=
    propMatI_eigenvalues hbM hbdM hk hM
  obtain ⟨a₁, _, hv1_eq⟩ :=
    (eigvec_collinear_of_eigenbasis hμ1lt hμ2gt hw₁ hw₂ hwe1 hwe2 hv₁ he₁).1 h1lt
  obtain ⟨a₂, _, hv2_eq⟩ :=
    (eigvec_collinear_of_eigenbasis hν1lt hν2gt hz₁ hz₂ hze1 hze2 hv₂ he₂).2 h2gt
  let u : EdgeState :=
    ⟨fun n ↦ WithLp.toLp 2 (reconSeq bPlus δPlus bMinus δMinus c (k : ℂ) v₀ n),
      reconSeq_memℓp (k : ℂ) v₀
        ((propMatI_l2_decay_iff _ hμ1p hμ1lt hμ2gt hw₁ hw₂ hwe1 hwe2 _).1.1.mpr
          ⟨a₁, by rw [hwP, hv1_eq]⟩)
        ((propMatI_l2_decay_iff _ hν1p hν1lt hν2gt hz₁ hz₂ hze1 hze2 _).2.1.mpr
          ⟨(((c / (bMinus + δMinus) : ℝ) : ℂ) * g₅) * a₂, by rw [hwM, hv2_eq, smul_smul]⟩)⟩
  have hinit := reconSeq_zero_init (c := c) hbP.ne' hbdP.ne' hbM.ne' hbdM.ne' (k : ℂ) v₀
  exact ⟨u, (mem_kerISubA_iff_decoupled _ _ _ _ _ _ _).mpr
      ⟨reconSeq_isDecoupled hbP.ne' hbdP.ne' hbM.ne' hbdM.ne' (k : ℂ) v₀,
        reconSeq_zero_012 bPlus δPlus bMinus δMinus c (k : ℂ) v₀⟩,
    fun h0 ↦ hv₁ (funext fun i ↦ by
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
      · exact hinit.1.symm.trans (by change u 0 3 = 0; rw [h0]; rfl)
      · exact (mul_eq_zero.mp (hinit.2.symm.trans (by
          change u (-1) 5 = 0; rw [h0]; rfl))).resolve_left
          (Complex.ofReal_ne_zero.mpr (div_ne_zero hbdP.ne' hc.ne'))),
    hinit.1, hinit.2, fun _ _ ↦ rfl⟩

/-- Necessary and sufficient matching condition for a two-fold zero eigenvalue of
$\widehat{H}_{\mathrm{I}}(k)$ at arbitrary $k \in [-\pi, \pi)$. -/
theorem thm_ZeroEigenvalueI {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbM : 0 < bMinus) (hc : 0 < c)
    (hbdP : 0 < bPlus + δPlus) (hbdM : 0 < bMinus + δMinus)
    {k : ℝ} (hk : k ∈ Set.Ico (-Real.pi) Real.pi)
    (hP : k ≠ 0 ∨ δPlus ≠ 0) (hM : k ≠ 0 ∨ δMinus ≠ 0)
    {lam₁ lam₂ : ℂ} {v₁ v₂ : Fin 2 → ℂ} (h1lt : ‖lam₁‖ < 1) (hv₁ : v₁ ≠ 0)
    (he₁ : propMatI bPlus δPlus (k : ℂ) *ᵥ v₁ = lam₁ • v₁) (h2gt : 1 < ‖lam₂‖) (hv₂ : v₂ ≠ 0)
    (he₂ : propMatI bMinus δMinus (k : ℂ) *ᵥ v₂ = lam₂ • v₂) :
    (Module.finrank ℂ (LinearMap.ker (hamI bPlus δPlus bMinus δMinus c (k : ℂ)).toLinearMap) = 2) ↔
      ∃ g₅ : ℂ, g₅ ≠ 0 ∧
        Matrix.diagonal ![1, (((bPlus + δPlus) * (bMinus + δMinus) / c ^ 2 : ℝ) : ℂ)] *ᵥ v₁ =
          g₅ • v₂ := by
  have h2 := finrank_ker_hamI_eq_two_mul_kerISubA c hbP.ne' hbdP.ne' hbM.ne' hbdM.ne' k
  have hle := finrank_kerISubA_le_one hbP hbM hc hbdP hbdM hk hP hM h1lt hv₁ he₁ h2gt hv₂ he₂
  have : FiniteDimensional ℂ (kerISubA bPlus δPlus bMinus δMinus c (k : ℂ)) :=
    finiteDimensional_kerISubA hbP.ne' hbdP.ne' hbM.ne' hbdM.ne' (k : ℂ)
  constructor
  · intro hfr
    have hA_ne : kerISubA bPlus δPlus bMinus δMinus c (k : ℂ) ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot, mul_zero] at h2; omega
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA_ne
    obtain ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ :=
      kerISubA_decay_iff hbP hbM hbdP hbdM hk hP hM h1lt hv₁ he₁ h2gt hv₂ he₂ hu_mem
    rw [Matrix.mulVec_mulVec, matA1_inv_mul_matA1Tilde hbP.ne' hbdP.ne'] at hg₁
    rw [Matrix.mulVec_mulVec, matA6_inv_mul_matA6Tilde hbM.ne' hbdM.ne'] at hg₂
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hbdPC : (bPlus : ℂ) + (δPlus : ℂ) ≠ 0 := by exact_mod_cast hbdP.ne'
    have hbdMC : (bMinus : ℂ) + (δMinus : ℂ) ≠ 0 := by exact_mod_cast hbdM.ne'
    have h0a := congrFun hg₁ 0; have h1a := congrFun hg₁ 1
    have h0b := congrFun hg₂ 0; have h1b := congrFun hg₂ 1
    simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, Pi.smul_apply, smul_eq_mul] at h0a h1a h0b h1b
    have hg₁_ne : g₁ ≠ 0 := fun h0 ↦ hu_ne (kerISubA_eq_zero_of_init_zero hbP.ne' hbdP.ne' hbM.ne'
      hbdM.ne' (k : ℂ) hu_mem (by simpa [h0] using h0a)
      ((mul_eq_zero.mp (by simpa [h0] using h1a)).resolve_left
        (div_ne_zero hcC (Complex.ofReal_ne_zero.mpr hbdP.ne'))))
    have hg₂_ne : g₂ ≠ 0 := fun h0 ↦ hu_ne (kerISubA_eq_zero_of_init_zero hbP.ne' hbdP.ne' hbM.ne'
      hbdM.ne' (k : ℂ) hu_mem
      ((mul_eq_zero.mp (by simpa [h0] using h0b)).resolve_left
        (div_ne_zero hcC (Complex.ofReal_ne_zero.mpr hbdM.ne'))) (by simpa [h0] using h1b))
    refine ⟨g₂ * (((bMinus + δMinus) / c : ℝ) : ℂ) / g₁,
      div_ne_zero (mul_ne_zero hg₂_ne (Complex.ofReal_ne_zero.mpr (div_ne_zero hbdM.ne' hc.ne')))
        hg₁_ne, ?_⟩
    ext i; rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero, one_mul, Pi.smul_apply, smul_eq_mul]
      push_cast at h0b ⊢; field_simp [hcC, hbdMC, hg₁_ne] at h0b ⊢
      linear_combination h0b - (c : ℂ) * h0a
    · simp only [Matrix.mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.smul_apply, smul_eq_mul]
      push_cast at h1a ⊢; field_simp [hcC, hbdPC, hbdMC, hg₁_ne] at h1a ⊢
      rw [h1b] at h1a
      linear_combination -h1a
  · rintro ⟨g₅, _, hmatch⟩
    obtain ⟨u, hu_mem, hu_ne, _⟩ :=
      reconEdgeState hbP hbM hc hbdP hbdM hk hP hM h1lt hv₁ he₁ h2gt hv₂ he₂ hmatch
    have hpos : 0 < Module.finrank ℂ (kerISubA bPlus δPlus bMinus δMinus c (k : ℂ)) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨u, hu_mem⟩, Subtype.coe_ne_coe.mp hu_ne⟩
    omega

/-- Equivalence between `finrank (ker hamI) = 2`, `kerISubA ≠ ⊥`, and `finrank kerISubA = 1`,
and vanishing of `ker hamI` when the matching condition fails. -/
theorem ker_hamI_dichotomy {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbM : 0 < bMinus) (hc : 0 < c)
    (hbdP : 0 < bPlus + δPlus) (hbdM : 0 < bMinus + δMinus)
    {k : ℝ} (hk : k ∈ Set.Ico (-Real.pi) Real.pi)
    (hP : k ≠ 0 ∨ δPlus ≠ 0) (hM : k ≠ 0 ∨ δMinus ≠ 0) :
    (Module.finrank ℂ (LinearMap.ker (hamI bPlus δPlus bMinus δMinus c (k : ℂ)).toLinearMap) = 2 ↔
      kerISubA bPlus δPlus bMinus δMinus c (k : ℂ) ≠ ⊥) ∧
    (kerISubA bPlus δPlus bMinus δMinus c (k : ℂ) ≠ ⊥ ↔
      Module.finrank ℂ (kerISubA bPlus δPlus bMinus δMinus c (k : ℂ)) = 1) ∧
    (Module.finrank ℂ (LinearMap.ker (hamI bPlus δPlus bMinus δMinus c (k : ℂ)).toLinearMap) ≠ 2 →
      LinearMap.ker (hamI bPlus δPlus bMinus δMinus c (k : ℂ)).toLinearMap = ⊥) := by
  obtain ⟨lam₁, _, v₁, _, _, _, h1lt, _, _, hv₁, _, he₁, _⟩ := propMatI_eigenvalues hbP hbdP hk hP
  obtain ⟨_, lam₂, _, v₂, _, _, _, h2gt, _, _, hv₂, _, he₂⟩ := propMatI_eigenvalues hbM hbdM hk hM
  have h2 := finrank_ker_hamI_eq_two_mul_kerISubA c hbP.ne' hbdP.ne' hbM.ne' hbdM.ne' k
  have hle := finrank_kerISubA_le_one hbP hbM hc hbdP hbdM hk hP hM h1lt hv₁ he₁ h2gt hv₂ he₂
  have : FiniteDimensional ℂ (kerISubA bPlus δPlus bMinus δMinus c (k : ℂ)) :=
    finiteDimensional_kerISubA hbP.ne' hbdP.ne' hbM.ne' hbdM.ne' (k : ℂ)
  have : FiniteDimensional ℂ
      (LinearMap.ker (hamI bPlus δPlus bMinus δMinus c (k : ℂ)).toLinearMap) :=
    finiteDimensional_ker_hamI hbP.ne' hbdP.ne' hbM.ne' hbdM.ne' k
  have hiff : kerISubA bPlus δPlus bMinus δMinus c (k : ℂ) ≠ ⊥ ↔
      Module.finrank ℂ (kerISubA bPlus δPlus bMinus δMinus c (k : ℂ)) = 1 := by
    rw [ne_eq, ← Submodule.finrank_eq_zero]; omega
  refine ⟨by rw [hiff]; omega, hiff, fun hne ↦ by rw [← Submodule.finrank_eq_zero]; omega⟩

/-! ### 2. Real $k = 0$ matrix elements and `lem:MatElementForm` -/

/-- Real entry $\alpha(b, \varepsilon, 0)$ of $P(b, \varepsilon, 0)$. -/
def alphaI0 (b ε : ℝ) : ℝ :=
  let r := (b + ε) / b; -r ^ 2 + 2 * r - 4 / r + 4 / r ^ 2

/-- Real entry $\beta(b, \varepsilon, 0)$ of $P(b, \varepsilon, 0)$. -/
def betaI0 (b ε : ℝ) : ℝ :=
  let r := (b + ε) / b; -r ^ 3 + r ^ 2 + r - 3 + 2 / r

/-- Real entry $\gamma(b, \varepsilon, 0)$ of $P(b, \varepsilon, 0)$. -/
def gammaI0 (b ε : ℝ) : ℝ :=
  let r := (b + ε) / b; r ^ 4 - r ^ 2 + 2 * r - 1

/-- Unfolded formula for `alphaI0`. -/
theorem alphaI0_def (b ε : ℝ) : alphaI0 b ε =
    -((b + ε) / b) ^ 2 + 2 * ((b + ε) / b) - 4 / ((b + ε) / b) + 4 / ((b + ε) / b) ^ 2 := by
  rw [alphaI0]

/-- Unfolded formula for `betaI0`. -/
theorem betaI0_def (b ε : ℝ) : betaI0 b ε =
    -((b + ε) / b) ^ 3 + ((b + ε) / b) ^ 2 + (b + ε) / b - 3 + 2 / ((b + ε) / b) := by
  rw [betaI0]

/-- Unfolded formula for `gammaI0`. -/
theorem gammaI0_def (b ε : ℝ) : gammaI0 b ε =
    ((b + ε) / b) ^ 4 - ((b + ε) / b) ^ 2 + 2 * ((b + ε) / b) - 1 := by
  rw [gammaI0]

/-- Coercion of `alphaI0` to `ℂ` agrees with `alphaI b ε 0`. -/
theorem ofReal_alphaI0 {b ε : ℝ} (hb : b ≠ 0) (hbe : b + ε ≠ 0) :
    (alphaI0 b ε : ℂ) = alphaI b ε 0 := by
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hbeC : (b : ℂ) + (ε : ℂ) ≠ 0 := by exact_mod_cast hbe
  rw [alphaI0_def, alphaI_def]; simp only [mul_zero, Complex.exp_zero]; push_cast
  field_simp [hbC, hbeC]; ring

/-- Coercion of `betaI0` to `ℂ` agrees with `betaI b ε 0`. -/
theorem ofReal_betaI0 {b ε : ℝ} (hb : b ≠ 0) (hbe : b + ε ≠ 0) :
    (betaI0 b ε : ℂ) = betaI b ε 0 := by
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hbeC : (b : ℂ) + (ε : ℂ) ≠ 0 := by exact_mod_cast hbe
  rw [betaI0_def, betaI_def]; simp only [mul_zero, Complex.exp_zero]; push_cast
  field_simp [hbC, hbeC]

/-- Coercion of `gammaI0` to `ℂ` agrees with `gammaI b ε 0`. -/
theorem ofReal_gammaI0 {b ε : ℝ} (hb : b ≠ 0) (hbe : b + ε ≠ 0) :
    (gammaI0 b ε : ℂ) = gammaI b ε 0 := by
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hbeC : (b : ℂ) + (ε : ℂ) ≠ 0 := by exact_mod_cast hbe
  rw [gammaI0_def, gammaI_def]; simp only [mul_zero, Complex.exp_zero]; push_cast
  field_simp [hbC, hbeC]

/-- Matrix entry form of $P(b, \varepsilon, 0)$ in terms of `alphaI0`, `betaI0`, and
`gammaI0`. -/
theorem propMatI_zero_eq {b ε : ℝ} (hb : b ≠ 0) (hbe : b + ε ≠ 0) :
    propMatI b ε 0 = Matrix.of
      ![![(alphaI0 b ε : ℂ), (betaI0 b ε : ℂ)], ![-(betaI0 b ε : ℂ), (gammaI0 b ε : ℂ)]] := by
  rw [propMatI_eq hb hbe 0, ← ofReal_alphaI0 hb hbe, ← ofReal_betaI0 hb hbe,
    ← ofReal_gammaI0 hb hbe]
  ext i j
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp

private lemma hasDerivAt_laurent (c4 c3 c2 c1 c0 cm1 cm2 : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ ↦
        c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 + cm1 / x + cm2 / x ^ 2)
      (4 * c4 * r ^ 3 + 3 * c3 * r ^ 2 + 2 * c2 * r + c1 - cm1 / r ^ 2 - 2 * cm2 / r ^ 3) r := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ cm1 / x) (-cm1 / r ^ 2) r := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hr).const_mul cm1
  have hd2 : HasDerivAt (fun x : ℝ ↦ cm2 / x ^ 2) (-2 * cm2 / r ^ 3) r := by
    convert ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul cm2 using 1
    · ext x; simp [div_eq_mul_inv]
    · field_simp [hr]; ring
  have h := (((((((hasDerivAt_pow 4 r).const_mul c4).add ((hasDerivAt_pow 3 r).const_mul c3)).add
    ((hasDerivAt_pow 2 r).const_mul c2)).add ((hasDerivAt_id r).const_mul c1)).add
    (hasDerivAt_const r c0)).add hd1).add hd2
  convert h using 1
  · ext x; simp [div_eq_mul_inv]
  · push_cast; ring

/-- Monotonicity, unique trace minimum at $\varepsilon = 0$, and boundary values of the real
$k = 0$ propagation matrix entries $\alpha$, $\beta$, $\gamma$. -/
theorem lem_MatElementForm {b : ℝ} (hb : 0 < b) :
    StrictAntiOn (alphaI0 b) (Set.Ioi (-b)) ∧
    StrictAntiOn (betaI0 b) (Set.Ioi (-b)) ∧
    StrictMonoOn (gammaI0 b) (Set.Ioi (-b)) ∧
    StrictMonoOn (fun ε ↦ gammaI0 b ε - alphaI0 b ε - 2 * betaI0 b ε) (Set.Ioi (-b)) ∧
    StrictMonoOn (fun ε ↦ gammaI0 b ε - alphaI0 b ε + 2 * betaI0 b ε) (Set.Ioi (-b)) ∧
    StrictMonoOn (fun ε ↦ gammaI0 b ε - alphaI0 b ε) (Set.Ioi (-b)) ∧
    (alphaI0 b 0 + gammaI0 b 0 = 2 ∧ ∀ ε > -b, ε ≠ 0 → 2 < alphaI0 b ε + gammaI0 b ε) ∧
    (alphaI0 b 0 = 1 ∧ gammaI0 b 0 = 1 ∧ betaI0 b 0 = 0) := by
  have hmono : ∀ {f f' : ℝ → ℝ}, (∀ r > 0, HasDerivAt f (f' r) r) → (∀ r > 0, 0 < f' r) →
      StrictMonoOn (fun ε ↦ f ((b + ε) / b)) (Set.Ioi (-b)) := fun hd hp _ h₁ _ h₂ hlt ↦
    strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun r hr ↦ (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ by rw [interior_Ioi] at hr; rw [(hd r hr).deriv]; exact hp r hr)
      (div_pos (by linarith [Set.mem_Ioi.mp h₁]) hb)
      (div_pos (by linarith [Set.mem_Ioi.mp h₂]) hb) (div_lt_div_of_pos_right (by linarith) hb)
  have hanti : ∀ {f f' : ℝ → ℝ}, (∀ r > 0, HasDerivAt f (f' r) r) → (∀ r > 0, f' r < 0) →
      StrictAntiOn (fun ε ↦ f ((b + ε) / b)) (Set.Ioi (-b)) := fun hd hn _ h₁ _ h₂ hlt ↦
    strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun r hr ↦ (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ by rw [interior_Ioi] at hr; rw [(hd r hr).deriv]; exact hn r hr)
      (div_pos (by linarith [Set.mem_Ioi.mp h₁]) hb)
      (div_pos (by linarith [Set.mem_Ioi.mp h₂]) hb) (div_lt_div_of_pos_right (by linarith) hb)
  have ha0 : StrictAntiOn (alphaI0 b) (Set.Ioi (-b)) := by
    convert hanti (fun r hr ↦ hasDerivAt_laurent 0 0 (-1) 2 0 (-4) 4 hr.ne') (fun r hr ↦ by
      rw [show 4 * 0 * r ^ 3 + 3 * 0 * r ^ 2 + 2 * -1 * r + 2 - -4 / r ^ 2 - 2 * 4 / r ^ 3 =
          -2 * ((r ^ 2 + r) * (r - 1) ^ 2 + (r - 3 / 2) ^ 2 + 7 / 4) / r ^ 3 by
        field_simp [hr.ne']; ring]
      exact div_neg_of_neg_of_pos
        (by nlinarith [sq_nonneg (r - 1), sq_nonneg (r - 3 / 2)]) (pow_pos hr 3)) using 1
    ext ε; rw [alphaI0_def]; ring
  have hb0 : StrictAntiOn (betaI0 b) (Set.Ioi (-b)) := by
    convert hanti (fun r hr ↦ hasDerivAt_laurent 0 (-1) 1 1 (-3) 2 0 hr.ne') (fun r hr ↦ by
      rw [show 4 * 0 * r ^ 3 + 3 * -1 * r ^ 2 + 2 * 1 * r + 1 - 2 / r ^ 2 - 2 * 0 / r ^ 3 =
          -((r - 1) ^ 2 * (3 * r ^ 2 + 4 * r + 2) + 2 * r ^ 2) / r ^ 2 by
        field_simp [hr.ne']; ring]
      exact div_neg_of_neg_of_pos
        (by nlinarith [sq_nonneg (r - 1), sq_pos_of_pos hr]) (sq_pos_of_pos hr)) using 1
    ext ε; rw [betaI0_def]; ring
  have hg0 : StrictMonoOn (gammaI0 b) (Set.Ioi (-b)) := by
    convert hmono (fun r hr ↦ hasDerivAt_laurent 1 0 (-1) 2 (-1) 0 0 hr.ne') (fun r hr ↦ by
      rw [show 4 * 1 * r ^ 3 + 3 * 0 * r ^ 2 + 2 * -1 * r + 2 - 0 / r ^ 2 - 2 * 0 / r ^ 3 =
          2 * (2 * (r - 1 / 2) ^ 2 * (r + 1) + r / 2 + 1 / 2) by ring]; positivity) using 1
    ext ε; rw [gammaI0_def]; ring
  have hga : StrictMonoOn (fun ε ↦ gammaI0 b ε - alphaI0 b ε) (Set.Ioi (-b)) :=
    fun _ h₁ _ h₂ hlt ↦ sub_lt_sub (hg0 h₁ h₂ hlt) (ha0 h₁ h₂ hlt)
  have hgm : StrictMonoOn (fun ε ↦ gammaI0 b ε - alphaI0 b ε - 2 * betaI0 b ε) (Set.Ioi (-b)) :=
    fun _ h₁ _ h₂ hlt ↦ by linarith [hga h₁ h₂ hlt, hb0 h₁ h₂ hlt]
  have hgp : StrictMonoOn (fun ε ↦ gammaI0 b ε - alphaI0 b ε + 2 * betaI0 b ε) (Set.Ioi (-b)) := by
    convert hmono (fun r hr ↦ hasDerivAt_laurent 1 (-2) 2 2 (-7) 8 (-4) hr.ne') (fun r hr ↦ by
      rw [show 4 * 1 * r ^ 3 + 3 * -2 * r ^ 2 + 2 * 2 * r + 2 - 8 / r ^ 2 - 2 * -4 / r ^ 3 =
          2 * (r ^ 4 * (2 * (r - 3 / 4) ^ 2 + 7 / 8) + (r - 6 / 5) ^ 2 * (r + 12 / 5) +
            8 * r / 25 + 68 / 125) / r ^ 3 by field_simp [hr.ne']; ring]
      positivity) using 1
    ext ε; rw [alphaI0_def, betaI0_def, gammaI0_def]; ring
  have hv0 : alphaI0 b 0 = 1 ∧ gammaI0 b 0 = 1 ∧ betaI0 b 0 = 0 := by
    rw [alphaI0_def, betaI0_def, gammaI0_def,
      show (b + 0) / b = 1 by rw [add_zero, div_self hb.ne']]
    norm_num
  refine ⟨ha0, hb0, hg0, hgm, hgp, hga, ⟨by linarith [hv0.1, hv0.2.1], fun ε hε hε0 ↦ ?_⟩, hv0⟩
  set r : ℝ := (b + ε) / b
  have hrp : 0 < r := div_pos (by linarith) hb
  have hr1 : r ≠ 1 := fun h ↦ hε0 (by linarith [(div_eq_one_iff_eq hb.ne').mp h])
  have htr : alphaI0 b ε + gammaI0 b ε - 2 = (r - 1) ^ 2 * (r + 2) / r * (2 / r + r ^ 2 + 1) := by
    rw [alphaI0_def, gammaI0_def]; dsimp only [r]
    field_simp [hb.ne', (show b + ε ≠ 0 by linarith)]; ring
  have hpos : 0 < (r - 1) ^ 2 * (r + 2) / r * (2 / r + r ^ 2 + 1) :=
    mul_pos (div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hr1)) (by linarith)) hrp)
      (by positivity)
  linarith

/-! ### 3. Explicit $k = 0$ eigenpairs and `thm:PMatrixEigV` -/

/-- Second component $f_1(b, \varepsilon, 0)$ of the decaying eigenvector $v_1 = (1, f_1)^T$. -/
def f1I (b ε : ℝ) : ℝ :=
  (-alphaI0 b ε + gammaI0 b ε -
    Real.sqrt ((alphaI0 b ε - gammaI0 b ε) ^ 2 - 4 * betaI0 b ε ^ 2)) / (2 * betaI0 b ε)

/-- Decaying eigenvalue $\lambda_1(b, \varepsilon, 0) \in (0, 1)$ of $P(b, \varepsilon, 0)$. -/
def lam1I (b ε : ℝ) : ℝ :=
  (alphaI0 b ε + gammaI0 b ε -
    Real.sqrt ((alphaI0 b ε - gammaI0 b ε) ^ 2 - 4 * betaI0 b ε ^ 2)) / 2

/-- Growing eigenvalue $\lambda_2(b, \varepsilon, 0) > 1$ of $P(b, \varepsilon, 0)$. -/
def lam2I (b ε : ℝ) : ℝ :=
  (alphaI0 b ε + gammaI0 b ε +
    Real.sqrt ((alphaI0 b ε - gammaI0 b ε) ^ 2 - 4 * betaI0 b ε ^ 2)) / 2

/-- Unfolded formula for `f1I`. -/
theorem f1I_def (b ε : ℝ) : f1I b ε = (-alphaI0 b ε + gammaI0 b ε -
    Real.sqrt ((alphaI0 b ε - gammaI0 b ε) ^ 2 - 4 * betaI0 b ε ^ 2)) / (2 * betaI0 b ε) := by
  rw [f1I]

/-- Unfolded formula for `lam1I`. -/
theorem lam1I_def (b ε : ℝ) : lam1I b ε = (alphaI0 b ε + gammaI0 b ε -
    Real.sqrt ((alphaI0 b ε - gammaI0 b ε) ^ 2 - 4 * betaI0 b ε ^ 2)) / 2 := by
  rw [lam1I]

/-- Unfolded formula for `lam2I`. -/
theorem lam2I_def (b ε : ℝ) : lam2I b ε = (alphaI0 b ε + gammaI0 b ε +
    Real.sqrt ((alphaI0 b ε - gammaI0 b ε) ^ 2 - 4 * betaI0 b ε ^ 2)) / 2 := by
  rw [lam2I]

private lemma alphaI0_mul_gammaI0_add_betaI0_sq {b ε : ℝ} (hb : b ≠ 0) (hbe : b + ε ≠ 0) :
    alphaI0 b ε * gammaI0 b ε + betaI0 b ε ^ 2 = 1 := by
  have hdet := det_propMatI hb hbe 0
  rw [propMatI_zero_eq hb hbe, Matrix.det_fin_two] at hdet
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_zero, Complex.exp_zero, mul_neg, sub_neg_eq_add] at hdet
  exact Complex.ofReal_injective (by push_cast; linear_combination hdet)

private lemma f1I_quad_aux {b ε : ℝ} (hb : 0 < b) (hbe : 0 < b + ε) (hε : ε ≠ 0) :
    betaI0 b ε ≠ 0 ∧ 0 < (alphaI0 b ε - gammaI0 b ε) ^ 2 - 4 * betaI0 b ε ^ 2 ∧
    betaI0 b ε * f1I b ε ^ 2 + (alphaI0 b ε - gammaI0 b ε) * f1I b ε + betaI0 b ε = 0 := by
  have hlem := lem_MatElementForm hb
  have hdet := alphaI0_mul_gammaI0_add_betaI0_sq hb.ne' hbe.ne'
  have hT : 2 < alphaI0 b ε + gammaI0 b ε := hlem.2.2.2.2.2.2.1.2 ε (by linarith) hε
  have hdisc_pos : 0 < (alphaI0 b ε - gammaI0 b ε) ^ 2 - 4 * betaI0 b ε ^ 2 := by nlinarith
  have hβ : betaI0 b ε ≠ 0 := by
    have h0m : (0 : ℝ) ∈ Set.Ioi (-b) := by simp [hb]
    have hεm : ε ∈ Set.Ioi (-b) := by simp; linarith
    rcases lt_or_gt_of_ne hε with hneg | hpos
    · exact ne_of_gt (hlem.2.2.2.2.2.2.2.2.2 ▸ hlem.2.1 hεm h0m hneg)
    · exact ne_of_lt (hlem.2.2.2.2.2.2.2.2.2 ▸ hlem.2.1 h0m hεm hpos)
  set a := alphaI0 b ε; set β := betaI0 b ε; set g := gammaI0 b ε
  set s := Real.sqrt ((a - g) ^ 2 - 4 * β ^ 2)
  have hs_sq : s ^ 2 = (a - g) ^ 2 - 4 * β ^ 2 := Real.sq_sqrt hdisc_pos.le
  refine ⟨hβ, hdisc_pos, ?_⟩
  rw [f1I_def]; change β * ((-a + g - s) / (2 * β)) ^ 2 + (a - g) * ((-a + g - s) / (2 * β)) + β = 0
  field_simp [hβ]; linear_combination hs_sq

/-- Explicit eigenvalues $0 < \lambda_1 < 1 < \lambda_2 = \lambda_1^{-1}$, eigenvectors
$v_1 = (1, f_1)^T$, $v_2 = (1, f_1^{-1})^T$, and sign bounds on $f_1(b, \varepsilon, 0)$ for
$P(b, \varepsilon, 0)$. -/
theorem thm_PMatrixEigV {b ε : ℝ} (hb : 0 < b) (hbe : 0 < b + ε) (hε : ε ≠ 0) :
    0 < lam1I b ε ∧ lam1I b ε < 1 ∧ lam2I b ε = (lam1I b ε)⁻¹ ∧ 1 < lam2I b ε ∧
    propMatI b ε 0 *ᵥ ![1, (f1I b ε : ℂ)] = (lam1I b ε : ℂ) • ![1, (f1I b ε : ℂ)] ∧
    propMatI b ε 0 *ᵥ ![1, ((f1I b ε)⁻¹ : ℂ)] = (lam2I b ε : ℂ) • ![1, ((f1I b ε)⁻¹ : ℂ)] ∧
    (ε < 0 → f1I b ε < -1) ∧ (0 < ε → -1 < f1I b ε ∧ f1I b ε < 0) := by
  have hlem := lem_MatElementForm hb
  have hdet := alphaI0_mul_gammaI0_add_betaI0_sq hb.ne' hbe.ne'
  obtain ⟨hβ, hdisc_pos, hquad⟩ := f1I_quad_aux hb hbe hε
  have hT : 2 < alphaI0 b ε + gammaI0 b ε := hlem.2.2.2.2.2.2.1.2 ε (by linarith) hε
  set a := alphaI0 b ε; set β := betaI0 b ε; set g := gammaI0 b ε
  set s := Real.sqrt ((a - g) ^ 2 - 4 * β ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
  have hs_sq : s ^ 2 = (a - g) ^ 2 - 4 * β ^ 2 := Real.sq_sqrt hdisc_pos.le
  have hs_sqT : s ^ 2 = (a + g) ^ 2 - 4 := by linear_combination hs_sq - 4 * hdet
  have hl1 : lam1I b ε = (a + g - s) / 2 := lam1I_def b ε
  have hl2 : lam2I b ε = (a + g + s) / 2 := lam2I_def b ε
  have hlam1_pos : 0 < lam1I b ε := by rw [hl1]; nlinarith
  have hlam1_lt : lam1I b ε < 1 := by rw [hl1]; nlinarith
  have hlam2_gt : 1 < lam2I b ε := by rw [hl2]; linarith
  have hlam2_inv : lam2I b ε = (lam1I b ε)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [hl1, hl2]; linear_combination -hs_sqT / 4)
  have hf1_ne : f1I b ε ≠ 0 := fun h0 ↦ hβ (by rw [h0] at hquad; linarith)
  have heq1a : a + β * f1I b ε = lam1I b ε := by
    rw [f1I_def, hl1]; change a + β * ((-a + g - s) / (2 * β)) = (a + g - s) / 2
    field_simp [hβ]; ring
  have heq1b : -β + g * f1I b ε = lam1I b ε * f1I b ε := by
    linear_combination -hquad + f1I b ε * heq1a
  have heq2a : a + β * (f1I b ε)⁻¹ = lam2I b ε := by
    have hsum : β * f1I b ε + β * (f1I b ε)⁻¹ = g - a := by
      field_simp [hf1_ne]; linear_combination hquad
    linarith
  have heq2b : -β + g * (f1I b ε)⁻¹ = lam2I b ε * (f1I b ε)⁻¹ := by
    have hq2 : β * (f1I b ε)⁻¹ ^ 2 + (a - g) * (f1I b ε)⁻¹ + β = 0 := by
      field_simp [hf1_ne]; linear_combination hquad
    linear_combination -hq2 + (f1I b ε)⁻¹ * heq2a
  have hmul : ∀ (f l : ℝ), a + β * f = l → -β + g * f = l * f →
      propMatI b ε 0 *ᵥ ![1, (f : ℂ)] = (l : ℂ) • ![1, (f : ℂ)] := fun f l h1 h2 ↦ by
    rw [propMatI_zero_eq hb.ne' hbe.ne']
    ext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply,
        smul_eq_mul, mul_one]
      exact_mod_cast (by first | exact h1 | exact h2)
  have h0m : (0 : ℝ) ∈ Set.Ioi (-b) := by simp [hb]
  have hεm : ε ∈ Set.Ioi (-b) := by simp; linarith
  have hneg : ε < 0 → f1I b ε < -1 := fun hlt ↦ by
    have hβp : 0 < β := hlem.2.2.2.2.2.2.2.2.2 ▸ hlem.2.1 hεm h0m hlt
    have hgp : g - a + 2 * β < 0 := by
      have := hlem.2.2.2.2.1 hεm h0m hlt
      linarith [hlem.2.2.2.2.2.2.2.1, hlem.2.2.2.2.2.2.2.2.1, hlem.2.2.2.2.2.2.2.2.2]
    rw [f1I_def, div_lt_iff₀ (by linarith : 0 < 2 * β)]; linarith
  have hpos : 0 < ε → -1 < f1I b ε ∧ f1I b ε < 0 := fun hgt ↦ by
    have hβn : β < 0 := hlem.2.2.2.2.2.2.2.2.2 ▸ hlem.2.1 h0m hεm hgt
    have hga : 0 < g - a := by
      have := hlem.2.2.2.2.2.1 h0m hεm hgt
      linarith [hlem.2.2.2.2.2.2.2.1, hlem.2.2.2.2.2.2.2.2.1]
    have hgp : 0 < g - a + 2 * β := by
      have := hlem.2.2.2.2.1 h0m hεm hgt
      linarith [hlem.2.2.2.2.2.2.2.1, hlem.2.2.2.2.2.2.2.2.1, hlem.2.2.2.2.2.2.2.2.2]
    have hs_lt : s < g - a := by nlinarith [sq_pos_of_neg hβn]
    have hlt_s : g - a + 2 * β < s := by nlinarith
    rw [f1I_def]
    exact ⟨(lt_div_iff_of_neg (by linarith : 2 * β < 0)).mpr (by linarith),
      div_neg_of_pos_of_neg (by linarith) (by linarith)⟩
  exact ⟨hlam1_pos, hlam1_lt, hlam2_inv, hlam2_gt, hmul _ _ heq1a heq1b,
    by simpa using hmul _ _ heq2a heq2b, hneg, hpos⟩

/-- Strict negativity $f_1(b, \varepsilon, 0) < 0$ for $b > 0$, $b + \varepsilon > 0$, and
$\varepsilon \ne 0$. -/
theorem f1I_neg {b ε : ℝ} (hb : 0 < b) (hbe : 0 < b + ε) (hε : ε ≠ 0) : f1I b ε < 0 := by
  have h := thm_PMatrixEigV hb hbe hε
  rcases lt_or_gt_of_ne hε with hlt | hgt
  · linarith [h.2.2.2.2.2.2.1 hlt]
  · exact (h.2.2.2.2.2.2.2 hgt).2

/-- Nonvanishing $f_1(b, \varepsilon, 0) \ne 0$ for $b > 0$, $b + \varepsilon > 0$, and
$\varepsilon \ne 0$. -/
theorem f1I_ne_zero {b ε : ℝ} (hb : 0 < b) (hbe : 0 < b + ε) (hε : ε ≠ 0) : f1I b ε ≠ 0 :=
  (f1I_neg hb hbe hε).ne

/-- Algebraic sum identity $f_1(b, \varepsilon, 0) + f_1(b, \varepsilon, 0)^{-1} =
-(r^2 + r + 2) / r$ for $r = (b + \varepsilon) / b$. -/
theorem f1I_add_inv {b ε : ℝ} (hb : 0 < b) (hbe : 0 < b + ε) (hε : ε ≠ 0) :
    let r : ℝ := (b + ε) / b
    f1I b ε + (f1I b ε)⁻¹ = -((r ^ 2 + r + 2) / r) := by
  intro r
  obtain ⟨hβ, _, hquad⟩ := f1I_quad_aux hb hbe hε
  have hf1_ne := f1I_ne_zero hb hbe hε
  have hsum : f1I b ε + (f1I b ε)⁻¹ = (gammaI0 b ε - alphaI0 b ε) / betaI0 b ε := by
    field_simp [hf1_ne, hβ]; linear_combination hquad
  rw [hsum, div_eq_iff hβ, alphaI0_def, betaI0_def, gammaI0_def]; dsimp only [r]
  field_simp [hb.ne', hbe.ne']; ring

/-! ### 4. `thm:MatchingZero`, unique $c_{\mathrm{I}}^*$, and real zero-mode basis -/

/-- Critical interface hopping $c_{\mathrm{I}}^*$ achieving a two-fold zero mode at $k = 0$. -/
def cStarI (bPlus δPlus bMinus δMinus : ℝ) : ℝ :=
  Real.sqrt ((bPlus + δPlus) * (bMinus + δMinus) * f1I bPlus δPlus * f1I bMinus δMinus)

/-- Unfolded formula for `cStarI`. -/
theorem cStarI_def (bPlus δPlus bMinus δMinus : ℝ) : cStarI bPlus δPlus bMinus δMinus =
    Real.sqrt ((bPlus + δPlus) * (bMinus + δMinus) * f1I bPlus δPlus * f1I bMinus δMinus) := by
  rw [cStarI]

/-- Positivity $c_{\mathrm{I}}^* > 0$ for nonzero bulk perturbations. -/
theorem cStarI_pos {bPlus δPlus bMinus δMinus : ℝ} (hbP : 0 < bPlus) (hbM : 0 < bMinus)
    (hbdP : 0 < bPlus + δPlus) (hbdM : 0 < bMinus + δMinus)
    (hδP : δPlus ≠ 0) (hδM : δMinus ≠ 0) : 0 < cStarI bPlus δPlus bMinus δMinus := by
  rw [cStarI_def]; exact Real.sqrt_pos.mpr (by
    nlinarith [mul_pos hbdP hbdM,
      mul_pos_of_neg_of_neg (f1I_neg hbP hbdP hδP) (f1I_neg hbM hbdM hδM)])

/-- Square of the critical coupling $(c_{\mathrm{I}}^*)^2$ equals the matching product. -/
theorem cStarI_sq {bPlus δPlus bMinus δMinus : ℝ} (hbP : 0 < bPlus) (hbM : 0 < bMinus)
    (hbdP : 0 < bPlus + δPlus) (hbdM : 0 < bMinus + δMinus)
    (hδP : δPlus ≠ 0) (hδM : δMinus ≠ 0) :
    cStarI bPlus δPlus bMinus δMinus ^ 2 =
      (bPlus + δPlus) * (bMinus + δMinus) * f1I bPlus δPlus * f1I bMinus δMinus := by
  rw [cStarI_def]; exact Real.sq_sqrt (by
    nlinarith [mul_pos hbdP hbdM,
      mul_pos_of_neg_of_neg (f1I_neg hbP hbdP hδP) (f1I_neg hbM hbdM hδM)])

private lemma diag_match_at_zero {bPlus δPlus bMinus δMinus c : ℝ} (hc : 0 < c)
    (hfM : f1I bMinus δMinus ≠ 0)
    (hmatch : (bPlus + δPlus) * (bMinus + δMinus) * f1I bPlus δPlus * f1I bMinus δMinus = c ^ 2) :
    Matrix.diagonal ![1, (((bPlus + δPlus) * (bMinus + δMinus) / c ^ 2 : ℝ) : ℂ)] *ᵥ
      ![1, (f1I bPlus δPlus : ℂ)] = (1 : ℂ) • ![1, ((f1I bMinus δMinus)⁻¹ : ℂ)] := by
  ext i; rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · simp [Matrix.mulVec_diagonal]
  · simp only [Matrix.mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.smul_apply, smul_eq_mul, one_mul]
    have hR : (bPlus + δPlus) * (bMinus + δMinus) / c ^ 2 * f1I bPlus δPlus =
        (f1I bMinus δMinus)⁻¹ := by field_simp [hc.ne', hfM]; linarith
    exact_mod_cast hR

private lemma zero_eig_setup {bPlus δPlus bMinus δMinus : ℝ}
    (hbP : 0 < bPlus) (hbM : 0 < bMinus) (hbdP : 0 < bPlus + δPlus) (hbdM : 0 < bMinus + δMinus)
    (hδP : δPlus ≠ 0) (hδM : δMinus ≠ 0) :
    ‖(lam1I bPlus δPlus : ℂ)‖ < 1 ∧ 1 < ‖(lam2I bMinus δMinus : ℂ)‖ ∧
    (![1, (f1I bPlus δPlus : ℂ)] : Fin 2 → ℂ) ≠ 0 ∧
    (![1, ((f1I bMinus δMinus)⁻¹ : ℂ)] : Fin 2 → ℂ) ≠ 0 ∧
    propMatI bPlus δPlus ((0 : ℝ) : ℂ) *ᵥ ![1, (f1I bPlus δPlus : ℂ)] =
      (lam1I bPlus δPlus : ℂ) • ![1, (f1I bPlus δPlus : ℂ)] ∧
    propMatI bMinus δMinus ((0 : ℝ) : ℂ) *ᵥ ![1, ((f1I bMinus δMinus)⁻¹ : ℂ)] =
      (lam2I bMinus δMinus : ℂ) • ![1, ((f1I bMinus δMinus)⁻¹ : ℂ)] := by
  have heP := thm_PMatrixEigV hbP hbdP hδP; have heM := thm_PMatrixEigV hbM hbdM hδM
  refine ⟨by rw [Complex.norm_real, Real.norm_of_nonneg heP.1.le]; exact heP.2.1,
    by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [heM.2.2.2.1])]; exact heM.2.2.2.1,
    fun h ↦ by simpa using congrFun h 0, fun h ↦ by simpa using congrFun h 0,
    by simpa using heP.2.2.2.2.1, by simpa using heM.2.2.2.2.2.1⟩

/-- Necessary and sufficient matching condition for a two-fold zero eigenvalue of
$\widehat{H}_{\mathrm{I}}(0)$. -/
theorem thm_MatchingZero {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbM : 0 < bMinus) (hc : 0 < c)
    (hbdP : 0 < bPlus + δPlus) (hbdM : 0 < bMinus + δMinus)
    (hδP : δPlus ≠ 0) (hδM : δMinus ≠ 0) :
    (Module.finrank ℂ (LinearMap.ker (hamI bPlus δPlus bMinus δMinus c 0).toLinearMap) = 2) ↔
      (bPlus + δPlus) * (bMinus + δMinus) * f1I bPlus δPlus * f1I bMinus δMinus = c ^ 2 := by
  obtain ⟨h1lt, h2gt, hv₁, hv₂, he₁, he₂⟩ := zero_eig_setup hbP hbM hbdP hbdM hδP hδM
  have hfM_ne := f1I_ne_zero hbM hbdM hδM
  have hZ := thm_ZeroEigenvalueI hbP hbM hc hbdP hbdM
    (⟨by linarith [Real.pi_pos], Real.pi_pos⟩ : (0 : ℝ) ∈ Set.Ico (-Real.pi) Real.pi)
    (Or.inr hδP) (Or.inr hδM) h1lt hv₁ he₁ h2gt hv₂ he₂
  rw [Complex.ofReal_zero] at hZ; rw [hZ]
  refine ⟨fun ⟨g₅, _, hm⟩ ↦ ?_, fun hmatch ↦ ⟨1, one_ne_zero, diag_match_at_zero hc hfM_ne hmatch⟩⟩
  have h0 := congrFun hm 0; have h1 := congrFun hm 1
  simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, mul_one] at h0 h1
  rw [← h0, one_mul] at h1
  have hR : (bPlus + δPlus) * (bMinus + δMinus) / c ^ 2 * f1I bPlus δPlus =
      (f1I bMinus δMinus)⁻¹ := Complex.ofReal_injective (by simpa using h1)
  field_simp [hc.ne', hfM_ne] at hR; linarith

/-- When the matching condition holds at $k = 0$, $0$ is an isolated point of
$\mathrm{spec}(\widehat{H}_{\mathrm{I}}(0))$. -/
theorem isolated_zero_spectrum_hamI_zero_of_matching {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbM : 0 < bMinus) (hc : 0 < c)
    (hbdP : 0 < bPlus + δPlus) (hbdM : 0 < bMinus + δMinus)
    (hδP : δPlus ≠ 0) (hδM : δMinus ≠ 0)
    (hmatch : (bPlus + δPlus) * (bMinus + δMinus) * f1I bPlus δPlus * f1I bMinus δMinus = c ^ 2) :
    ∃ r > 0, Metric.ball (0 : ℂ) r ∩ spectrum ℂ (hamI bPlus δPlus bMinus δMinus c 0) = {0} := by
  have hfr := (thm_MatchingZero hbP hbM hc hbdP hbdM hδP hδM).mpr hmatch
  exact exists_pos_ball_inter_spectrum_eq_zero_hamI_zero bPlus δPlus bMinus δMinus c
    hbP.le hbdP.le hbM.le hbdM.le hδP hδM fun hbot ↦ by rw [hbot, finrank_bot] at hfr; omega

/-- When the matching condition fails at $k = 0$, $\widehat{H}_{\mathrm{I}}(0)$ is invertible. -/
theorem isUnit_hamI_zero_of_not_matching {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbM : 0 < bMinus) (hc : 0 < c)
    (hbdP : 0 < bPlus + δPlus) (hbdM : 0 < bMinus + δMinus)
    (hδP : δPlus ≠ 0) (hδM : δMinus ≠ 0)
    (hno : (bPlus + δPlus) * (bMinus + δMinus) * f1I bPlus δPlus * f1I bMinus δMinus ≠ c ^ 2) :
    IsUnit (hamI bPlus δPlus bMinus δMinus c 0) := by
  have hne : Module.finrank ℂ (LinearMap.ker
      (hamI bPlus δPlus bMinus δMinus c 0).toLinearMap) ≠ 2 :=
    fun h ↦ hno ((thm_MatchingZero hbP hbM hc hbdP hbdM hδP hδM).mp h)
  have hdich := ker_hamI_dichotomy hbP hbM hc hbdP hbdM
    (⟨by linarith [Real.pi_pos], Real.pi_pos⟩ : (0 : ℝ) ∈ Set.Ico (-Real.pi) Real.pi)
    (Or.inr hδP) (Or.inr hδM)
  rw [Complex.ofReal_zero] at hdich
  exact isUnit_hamI_zero_of_ker_eq_bot bPlus δPlus bMinus δMinus c
    hbP.le hbdP.le hbM.le hbdM.le hδP hδM (hdich.2.2 hne)

/-- Unique positive interface hopping $c = c_{\mathrm{I}}^* > 0$ producing a two-fold zero mode
at $k = 0$. -/
theorem existsUnique_cStarI {bPlus δPlus bMinus δMinus : ℝ}
    (hbP : 0 < bPlus) (hbM : 0 < bMinus)
    (hbdP : 0 < bPlus + δPlus) (hbdM : 0 < bMinus + δMinus)
    (hδP : δPlus ≠ 0) (hδM : δMinus ≠ 0) :
    ∃! c : ℝ, 0 < c ∧
      Module.finrank ℂ (LinearMap.ker (hamI bPlus δPlus bMinus δMinus c 0).toLinearMap) = 2 := by
  have hcp := cStarI_pos hbP hbM hbdP hbdM hδP hδM
  refine ⟨cStarI bPlus δPlus bMinus δMinus,
    ⟨hcp, (thm_MatchingZero hbP hbM hcp hbdP hbdM hδP hδM).mpr
      (cStarI_sq hbP hbM hbdP hbdM hδP hδM).symm⟩, ?_⟩
  rintro c ⟨hc, hfr⟩
  have hsq : c ^ 2 = cStarI bPlus δPlus bMinus δMinus ^ 2 := by
    rw [cStarI_sq hbP hbM hbdP hbdM hδP hδM,
      (thm_MatchingZero hbP hbM hc hbdP hbdM hδP hδM).mp hfr]
  nlinarith

/-- Concrete identical-bulk example from `rmk:TypeI` ($b_+ = b_- = 60$, $\delta_+ = \delta_- =
30$): the critical coupling is $c_{\mathrm{I}}^* = \frac{15(23 - \sqrt{385})}{2} > 0$,
yielding a two-fold zero mode at $k = 0$. -/
theorem rmk_TypeI_identical_bulks_example :
    cStarI 60 30 60 30 = 15 * (23 - Real.sqrt 385) / 2 ∧
    0 < 15 * (23 - Real.sqrt 385) / 2 ∧
    Module.finrank ℂ
      (LinearMap.ker (hamI 60 30 60 30 (15 * (23 - Real.sqrt 385) / 2) 0).toLinearMap) = 2 := by
  have ha : alphaI0 60 30 = -5 / 36 := by rw [alphaI0_def]; norm_num
  have hb : betaI0 60 30 = -31 / 24 := by rw [betaI0_def]; norm_num
  have hg : gammaI0 60 30 = 77 / 16 := by rw [gammaI0_def]; norm_num
  have hsqrt : Real.sqrt ((alphaI0 60 30 - gammaI0 60 30) ^ 2 - 4 * betaI0 60 30 ^ 2) =
      31 / 144 * Real.sqrt 385 := by
    rw [show (alphaI0 60 30 - gammaI0 60 30) ^ 2 - 4 * betaI0 60 30 ^ 2 =
        (31 / 144) ^ 2 * 385 by rw [ha, hb, hg]; norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hf1 : f1I 60 30 = -(23 - Real.sqrt 385) / 12 := by
    rw [f1I_def, hsqrt, ha, hb, hg]; ring
  have hsqrt_lt : Real.sqrt 385 < 23 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hc_pos : 0 < 15 * (23 - Real.sqrt 385) / 2 := by linarith
  have hc_eq : cStarI 60 30 60 30 = 15 * (23 - Real.sqrt 385) / 2 := by
    rw [cStarI_def, hf1,
      show (60 + 30 : ℝ) * (60 + 30) * (-(23 - Real.sqrt 385) / 12) *
          (-(23 - Real.sqrt 385) / 12) = (15 * (23 - Real.sqrt 385) / 2) ^ 2 by ring,
      Real.sqrt_sq hc_pos.le]
  have hfr : Module.finrank ℂ
      (LinearMap.ker (hamI 60 30 60 30 (cStarI 60 30 60 30) 0).toLinearMap) = 2 :=
    (thm_MatchingZero (by norm_num) (by norm_num) (hc_eq ▸ hc_pos) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr
      (cStarI_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).symm
  rw [hc_eq] at hfr
  exact ⟨hc_eq, hc_pos, hfr⟩

private lemma isRealMat_ops :
    (∀ A B : Matrix (Fin 2) (Fin 2) ℂ, (∀ i j, (A i j).im = 0) → (∀ i j, (B i j).im = 0) →
      ∀ i j, ((A * B) i j).im = 0) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℂ, (∀ i j, (A i j).im = 0) →
      ∀ m : ℕ, ∀ i j, ((A ^ m) i j).im = 0) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℂ, (∀ i j, (A i j).im = 0) →
      ∀ i j, (A⁻¹ i j).im = 0) ∧
    (∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ), (∀ i j, (A i j).im = 0) →
      (∀ i, (v i).im = 0) → ∀ i, ((A *ᵥ v) i).im = 0) := by
  have hm : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, (∀ i j, (A i j).im = 0) → (∀ i j, (B i j).im = 0) →
      ∀ i j, ((A * B) i j).im = 0 := fun A B hA hB i j ↦ by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
  refine ⟨hm, fun A hA m ↦ ?_, fun A hA i j ↦ ?_, fun A v hA hv i ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA, hv]⟩
  · induction m with
    | zero =>
      intro i j; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp
    | succ m ih => rw [pow_succ]; exact hm _ _ ih hA
  · rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    have hdet : A.det.im = 0 := by rw [Matrix.det_fin_two]; simp [hA]
    have hadj : (A.adjugate i j).im = 0 := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
        simp [Matrix.adjugate_fin_two, hA]
    simp [Complex.inv_im, hdet, hadj]

private lemma reconSeq_real_at_zero {bPlus δPlus bMinus δMinus c : ℝ} {v₀ : Fin 2 → ℂ}
    (hv₀ : ∀ i, (v₀ i).im = 0) :
    ∀ n j, (reconSeq bPlus δPlus bMinus δMinus c 0 v₀ n j).im = 0 := by
  obtain ⟨hm, hp, hi, hmv⟩ := isRealMat_ops
  have hA : ∀ b ε, (∀ i j, (matA1 b ε 0 i j).im = 0) ∧ (∀ i j, (matA2 b ε 0 i j).im = 0) ∧
      (∀ i j, (matA3 b ε 0 i j).im = 0) ∧ (∀ i j, (matA4 b ε 0 i j).im = 0) ∧
      (∀ i j, (matA5 b ε 0 i j).im = 0) ∧ (∀ i j, (matA6 b ε 0 i j).im = 0) := fun b ε ↦ by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i j <;>
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      simp [matA1_def, matA2_def, matA3_def, matA4_def, matA5_def, matA6_def]
  have hA1T : ∀ i j, (matA1Tilde bPlus c 0 i j).im = 0 := fun i j ↦ by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [matA1Tilde_def]
  have hA6T : ∀ i j, (matA6Tilde bMinus c i j).im = 0 := fun i j ↦ by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [matA6Tilde_def]
  have hP : ∀ b ε i j, (propMatI b ε 0 i j).im = 0 := fun b ε i j ↦ by
    have ⟨a1, a2, a3, a4, a5, a6⟩ := hA b ε; rw [propMatI_def]
    simpa using
      hm _ _ (hm _ _ (hm _ _ (hm _ _ (hm _ _ (hi _ a6) a5) (hi _ a4)) a3) (hi _ a2)) a1 i j
  have hXP : ∀ m i, (reconXPos bPlus δPlus c 0 v₀ m i).im = 0 := fun m ↦
    hmv _ _ (hp _ (hP _ _) m) (hmv _ _ (hi _ (hA _ _).1) (hmv _ _ hA1T hv₀))
  have hYP : ∀ m i, (reconYPos bPlus δPlus c 0 v₀ m i).im = 0 := fun m i ↦ by
    simpa [reconYPos] using hmv _ _ (hi _ (hA _ _).2.1) (hmv _ _ (hA _ _).1 (hXP m)) i
  have hZP : ∀ m i, (reconZPos bPlus δPlus c 0 v₀ m i).im = 0 := fun m i ↦ by
    simpa [reconZPos] using hmv _ _ (hi _ (hA _ _).2.2.2.1) (hmv _ _ (hA _ _).2.2.1 (hYP m)) i
  have hXN : ∀ m i, (reconXNeg bMinus δMinus c 0 v₀ m i).im = 0 := fun m ↦
    hmv _ _ (hp _ (hi _ (hP _ _)) m) (hmv _ _ (hi _ (hA _ _).2.2.2.2.2) (hmv _ _ hA6T hv₀))
  have hYN : ∀ m i, (reconYNeg bMinus δMinus c 0 v₀ m i).im = 0 := fun m i ↦ by
    simpa [reconYNeg] using hmv _ _ (hi _ (hA _ _).2.2.2.2.1) (hmv _ _ (hA _ _).2.2.2.2.2 (hXN m)) i
  have hZN : ∀ m i, (reconZNeg bMinus δMinus c 0 v₀ m i).im = 0 := fun m i ↦ by
    simpa [reconZNeg] using hmv _ _ (hi _ (hA _ _).2.2.1) (hmv _ _ (hA _ _).2.2.2.1 (hYN m)) i
  intro n j; obtain ⟨⟨i, m⟩, rfl⟩ := intFourEquiv.surjective n
  dsimp only [reconSeq]; rw [Equiv.symm_apply_apply]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [reconSite, hXP, hYP, hZP, hXN, hYN, hZN]

/-- Exported normalized real orthonormal zero-mode basis `uA`, `uB` of
$\ker \widehat{H}_{\mathrm{I}}(0)$ under the matching condition. -/
theorem exists_real_orthonormal_ker_hamI_zero {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbM : 0 < bMinus) (hc : 0 < c)
    (hbdP : 0 < bPlus + δPlus) (hbdM : 0 < bMinus + δMinus)
    (hδP : δPlus ≠ 0) (hδM : δMinus ≠ 0)
    (hmatch : (bPlus + δPlus) * (bMinus + δMinus) * f1I bPlus δPlus * f1I bMinus δMinus = c ^ 2) :
    ∃ uA uB : EdgeState,
      uA ∈ kerISubA bPlus δPlus bMinus δMinus c 0 ∧
      uB = typeITimeRev 0 uA ∧
      uB ∈ kerISubB bPlus δPlus bMinus δMinus c 0 ∧
      ‖uA‖ = 1 ∧ ‖uB‖ = 1 ∧ ⟪uA, uB⟫_ℂ = 0 ∧
      LinearMap.ker (hamI bPlus δPlus bMinus δMinus c 0).toLinearMap =
        Submodule.span ℂ {uA, uB} ∧
      (∀ n j, (uA n j).im = 0) ∧
      ∃ g₆ : ℝ, 0 < g₆ ∧ uA 0 3 = (g₆ : ℂ) ∧
        uA (-1) 5 = ((g₆ * ((bPlus + δPlus) / c) * f1I bPlus δPlus : ℝ) : ℂ) := by
  obtain ⟨h1lt, h2gt, hv₁, hv₂, he₁, he₂⟩ := zero_eig_setup hbP hbM hbdP hbdM hδP hδM
  have h0Ico : (0 : ℝ) ∈ Set.Ico (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  obtain ⟨u₀, hu₀_mem, hu₀_ne, hu₀_3, hu₀_5, hu₀_eq⟩ := reconEdgeState hbP hbM hc hbdP hbdM
    h0Ico (Or.inr hδP) (Or.inr hδM) h1lt hv₁ he₁ h2gt hv₂ he₂
    (diag_match_at_zero hc (f1I_ne_zero hbM hbdM hδM) hmatch)
  rw [Complex.ofReal_zero] at hu₀_mem hu₀_eq
  have hn_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  let g₆ : ℝ := ‖u₀‖⁻¹; have hg₆_pos : 0 < g₆ := inv_pos.mpr hn_pos
  let uA : EdgeState := (g₆ : ℂ) • u₀; let uB : EdgeState := typeITimeRev 0 uA
  have huA_mem : uA ∈ kerISubA bPlus δPlus bMinus δMinus c 0 := Submodule.smul_mem _ _ hu₀_mem
  have huB_mem : uB ∈ kerISubB bPlus δPlus bMinus δMinus c 0 := by
    simpa only [Complex.ofReal_zero] using typeITimeRev_mem_kerISubB bPlus δPlus bMinus δMinus c 0
      (by simpa only [Complex.ofReal_zero] using huA_mem)
  have huA_norm : ‖uA‖ = 1 := by
    rw [show uA = (g₆ : ℂ) • u₀ from rfl, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hg₆_pos.le]; exact inv_mul_cancel₀ hn_pos.ne'
  have huA_ne : uA ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at huA_norm; norm_num at huA_norm
  have huA_span : kerISubA bPlus δPlus bMinus δMinus c 0 = Submodule.span ℂ {uA} := by
    have : FiniteDimensional ℂ (kerISubA bPlus δPlus bMinus δMinus c 0) :=
      finiteDimensional_kerISubA hbP.ne' hbdP.ne' hbM.ne' hbdM.ne' 0
    have hdich := ker_hamI_dichotomy hbP hbM hc hbdP hbdM h0Ico (Or.inr hδP) (Or.inr hδM)
    rw [Complex.ofReal_zero] at hdich
    have hfrA :=
      hdich.2.1.mp (hdich.1.mp ((thm_MatchingZero hbP hbM hc hbdP hbdM hδP hδM).mpr hmatch))
    exact (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr huA_mem)
      (by rw [finrank_span_singleton huA_ne, hfrA])).symm
  have huB_span : kerISubB bPlus δPlus bMinus δMinus c 0 = Submodule.span ℂ {uB} := by
    refine le_antisymm (fun w hw ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr huB_mem)
    have hTw : typeITimeRev 0 w ∈ Submodule.span ℂ {uA} := by
      rw [← huA_span]; simpa only [Complex.ofReal_zero] using
        typeITimeRev_mem_kerISubA bPlus δPlus bMinus δMinus c 0
          (by simpa only [Complex.ofReal_zero] using hw)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hTw
    exact Submodule.mem_span_singleton.mpr ⟨star a, by
      calc star a • uB = typeITimeRev 0 (a • uA) := (typeITimeRev_smul 0 a uA).symm
        _ = w := by rw [ha, typeITimeRev_involutive]⟩
  have huA_real : ∀ n j, (uA n j).im = 0 := fun n j ↦ by
    have hv₀_real : ∀ i : Fin 2,
        ((![(1 : ℂ), (((bPlus + δPlus) / c : ℝ) : ℂ) * (f1I bPlus δPlus : ℂ)] : Fin 2 → ℂ) i).im =
          0 := fun i ↦ by fin_cases i <;> simp
    have hu₀_im : (u₀ n j).im = 0 := by rw [hu₀_eq]; exact reconSeq_real_at_zero hv₀_real n j
    change ((g₆ : ℂ) * u₀ n j).im = 0; simp [hu₀_im]
  refine ⟨uA, uB, huA_mem, rfl, huB_mem, huA_norm, by rw [norm_typeITimeRev, huA_norm],
    inner_kerISubA_kerISubB _ _ _ _ _ _ huA_mem huB_mem,
    by rw [ker_hamI_eq_sup, huA_span, huB_span, ← Submodule.span_union, Set.singleton_union],
    huA_real, g₆, hg₆_pos,
    by change (g₆ : ℂ) * u₀ 0 3 = (g₆ : ℂ); rw [hu₀_3]; simp,
    by change (g₆ : ℂ) * u₀ (-1) 5 = _; rw [hu₀_5]; push_cast; ring⟩

end Papers.arxiv_2504_09565

end
