module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva Mikušová and Iveta Hnětynková,
   "Fast Flexible LSQR with a Hybrid Variant for Efficient Large-Scale Regularization",
   arXiv:2506.19666 (2025-06-24), https://arxiv.org/abs/2506.19666. Original paper
   copyright (c) 2025 Eva Mikušová and Iveta Hnětynková, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19666.ComparisonFLSQR
public import Papers.arxiv_2506_19666.FastFlexibleLSQRUpdate
public import Papers.arxiv_2506_19666.FlexibleCGLSOrthogonality

import Papers.arxiv_2506_19666.FastFlexibleGKOrthogonality

/-!
# Mathematical Equivalence of Fast Flexible LSQR and Flexible CGLS

Formalization of Section 4.2 (`\label{SectionEquivalency}`) and the update-direction
collinearity consequence from Section 5.1 of Eva Mikušová and Iveta Hnětynková, "Fast Flexible LSQR
with a Hybrid Variant for Efficient Large-Scale Regularization" (`arXiv:2506.19666v1`):

1. **FFGK span recurrence (`\eqref{equationSpanvksk}`)**: exact membership of `ffgkV (k + 1)` in
   $\mathrm{span}\{v_0, \dots, v_k\} \sqcup \mathbb{R} \cdot A^T A M_k^{-1} v_k$.
2. **Non-breakdown transfer and basis proportionality (`\label{TheoremBasisEquality}`, Remark)**:
   `FFGKNoBreakdown` together with positive definiteness of $M_0, \dots, M_{k-1}$ implies
   `FCGLSNoBreakdown`, and the explicit nonzero sequence `ffgkFcglsEta` satisfies
   $v_j = \eta_j s_j$ and $z_j = \eta_j \hat{s}_j$ with alternating signs $(-1)^j \eta_j > 0$.
3. **Iterate and update-direction equivalence**: equality of search subspaces, direct iterate
   equality `fcglsX = faflsqrIterate = faflsqrIterUpdate`, nonvanishing of the diagonal update
   scalar `faflsqrQRf (k + 1) (Fin.last k) ≠ 0`, collinearity of `faflsqrD ... k` with
   `fcglsP ... k`, and the two-step iff comparison with FLSQR.

## Main declarations

* `Papers.«arxiv-2506.19666».ffgkFcglsEta`,
  `Papers.«arxiv-2506.19666».ffgkV_succ_sub_smul_ata_mem_span`,
  `Papers.«arxiv-2506.19666».ffgkV_succ_mem_span_ata`,
  `Papers.«arxiv-2506.19666».fcglsNoBreakdown_of_ffgkNoBreakdown`,
  `Papers.«arxiv-2506.19666».ffgkFcglsEta_sign_pos`,
  `Papers.«arxiv-2506.19666».ffgkFcglsEta_ne_zero`,
  `Papers.«arxiv-2506.19666».ffgkV_eq_eta_smul_fcglsS`,
  `Papers.«arxiv-2506.19666».ffgkZ_eq_eta_smul_fcglsSHat`.
* `Papers.«arxiv-2506.19666».ffgk_span_v_eq_fcgls_span_s`,
  `Papers.«arxiv-2506.19666».ffgk_span_z_eq_fcgls_span_sHat`,
  `Papers.«arxiv-2506.19666».fcglsX_isLeast_norm_residual_ffgk`,
  `Papers.«arxiv-2506.19666».fcglsX_unique_minimizer_ffgk`,
  `Papers.«arxiv-2506.19666».fcglsX_eq_faflsqrIterate`,
  `Papers.«arxiv-2506.19666».fcglsX_eq_faflsqrIterUpdate`.
* `Papers.«arxiv-2506.19666».faflsqrQRf_last_mul_D_eq_fcglsGamma_mul_P`,
  `Papers.«arxiv-2506.19666».faflsqrQRf_last_ne_zero`,
  `Papers.«arxiv-2506.19666».faflsqrD_ne_zero`,
  `Papers.«arxiv-2506.19666».faflsqrD_eq_smul_fcglsP`,
  `Papers.«arxiv-2506.19666».faflsqrD_collinear_fcglsP`,
  `Papers.«arxiv-2506.19666».ffgkZ_span_two_eq_fgkZ_span_two_iff_fcglsX_eq_flsqrIterate`,
  `Papers.«arxiv-2506.19666».ffgkZ_span_two_eq_fgkZ_span_two_iff_faflsqrIterate_eq_flsqrIterate`,
  `Papers.«arxiv-2506.19666».faflsqrIterate_two_ne_flsqrIterate_two_of_not_cond`.

## Source correspondence

Corresponds to `arxivSubmission.tex` (`arXiv:2506.19666v1`),
Section 4.2 (`\label{SectionEquivalency}`, `\label{TheoremBasisEquality}`,
`\eqref{equationSpanvksk}`, and Remark for $\eta_k$) and Section 5.1 (collinearity of $d_k$ and
$p_{k-1}$).

-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2506_19666

section Helpers

private lemma toEuclideanLin_mul_apply {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma ffgk_trans_u_mem_span_v {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) {k : ℕ}
    (hα : ∀ j < k, 0 < ffgkAlpha A b x₀ M j) (j : Fin k) :
    Aᵀ.toEuclideanLin (ffgkU A b x₀ M j) ∈
      Submodule.span ℝ (Set.range fun i : Fin k ↦ ffgkV A b x₀ M i) := by
  have hαj := (hα j j.isLt).ne'
  rcases j with ⟨jval, hj⟩
  cases jval with
  | zero =>
    have h0 : Aᵀ.toEuclideanLin (ffgkU A b x₀ M 0) =
        ffgkAlpha A b x₀ M 0 • ffgkV A b x₀ M 0 := by
      rw [ffgk_alpha_smul_v A b x₀ M hαj, ffgkVRaw_zero]
    rw [h0]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, hj⟩, rfl⟩)
  | succ p =>
    have hp : Aᵀ.toEuclideanLin (ffgkU A b x₀ M (p + 1)) =
        ffgkAlpha A b x₀ M (p + 1) • ffgkV A b x₀ M (p + 1) +
          ffgkBeta A b x₀ M (p + 1) • ffgkV A b x₀ M p := by
      rw [ffgk_alpha_smul_v A b x₀ M hαj, ffgkVRaw_succ, sub_add_cancel]
    rw [hp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨p + 1, hj⟩, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨p, by omega⟩, rfl⟩))

end Helpers

section EquivalenceFCGLS

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
  (M : ℕ → Matrix (Fin n) (Fin n) ℝ)

/-- Explicit proportionality scalar `η_k` relating the `k`-th FFGK vector `v_k` (`z_k`) to the
`k`-th FCGLS normal residual `s_k` (`ŝ_k`) via `v_k = η_k • s_k` (`z_k = η_k • ŝ_k`), with
0-based indexing:
`η_k = (-1)^k * (α_0 * β_0)⁻¹ * ∏ i < k, (α_{i+1} * β_{i+1} * γ_i)⁻¹`. -/
noncomputable def ffgkFcglsEta (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (ffgkAlpha A b x₀ M 0 * ffgkBeta A b x₀ M 0)⁻¹ *
    ∏ i : Fin k,
      (ffgkAlpha A b x₀ M ((i : ℕ) + 1) * ffgkBeta A b x₀ M ((i : ℕ) + 1) *
        fcglsGamma A b x₀ M i)⁻¹

/-- Definitional expansion of `ffgkFcglsEta`. -/
theorem ffgkFcglsEta_def (k : ℕ) :
    ffgkFcglsEta A b x₀ M k =
      (-1 : ℝ) ^ k * (ffgkAlpha A b x₀ M 0 * ffgkBeta A b x₀ M 0)⁻¹ *
        ∏ i : Fin k,
          (ffgkAlpha A b x₀ M ((i : ℕ) + 1) * ffgkBeta A b x₀ M ((i : ℕ) + 1) *
            fcglsGamma A b x₀ M i)⁻¹ := by
  rfl

/-- Base value of `ffgkFcglsEta` at `k = 0`: `(α_0 * β_0)⁻¹`. -/
@[simp, grind =] theorem ffgkFcglsEta_zero :
    ffgkFcglsEta A b x₀ M 0 = (ffgkAlpha A b x₀ M 0 * ffgkBeta A b x₀ M 0)⁻¹ := by
  simp [ffgkFcglsEta]

/-- Inductive recurrence of `ffgkFcglsEta`:
`η_{k+1} = -(η_k / (α_{k+1} * β_{k+1} * γ_k))`. -/
@[simp, grind =] theorem ffgkFcglsEta_succ (k : ℕ) :
    ffgkFcglsEta A b x₀ M (k + 1) =
      -(ffgkFcglsEta A b x₀ M k /
        (ffgkAlpha A b x₀ M (k + 1) * ffgkBeta A b x₀ M (k + 1) *
          fcglsGamma A b x₀ M k)) := by
  rw [ffgkFcglsEta_def, ffgkFcglsEta_def, Fin.prod_univ_castSucc, pow_succ]
  simp only [Fin.val_castSucc, Fin.val_last, div_eq_mul_inv]
  ring

/-- Span recurrence difference for FFGK vectors: when $\alpha_j > 0$ for all $j \le k$ and
$\beta_{k+1} \neq 0$, `v_{k+1} - (α_{k+1} * β_{k+1})⁻¹ • (Aᵀ * A) ((M k)⁻¹ v_k)` lies in
`span {v_0, ..., v_k}`. -/
theorem ffgkV_succ_sub_smul_ata_mem_span {k : ℕ}
    (hα : ∀ j ≤ k, 0 < ffgkAlpha A b x₀ M j) :
    ffgkV A b x₀ M (k + 1) -
        (ffgkAlpha A b x₀ M (k + 1) * ffgkBeta A b x₀ M (k + 1))⁻¹ •
          (Aᵀ * A).toEuclideanLin ((M k)⁻¹.toEuclideanLin (ffgkV A b x₀ M k)) ∈
      Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ ffgkV A b x₀ M j) := by
  have hv_exp :
      ffgkV A b x₀ M (k + 1) -
          (ffgkAlpha A b x₀ M (k + 1) * ffgkBeta A b x₀ M (k + 1))⁻¹ •
            (Aᵀ * A).toEuclideanLin ((M k)⁻¹.toEuclideanLin (ffgkV A b x₀ M k)) =
        -((ffgkAlpha A b x₀ M (k + 1) * ffgkBeta A b x₀ M (k + 1))⁻¹ •
            ∑ j : Fin (k + 1),
              ffgkNCoeff A b x₀ M j k • Aᵀ.toEuclideanLin (ffgkU A b x₀ M j) +
          (ffgkAlpha A b x₀ M (k + 1))⁻¹ •
            (ffgkBeta A b x₀ M (k + 1) • ffgkV A b x₀ M k)) := by
    rw [ffgkV_eq, ffgkVRaw_succ, ffgkU_succ, ffgkURaw_succ, map_smul, map_sub, ffgkZ_eq,
      ← toEuclideanLin_mul_apply, smul_sub, smul_sub, smul_smul]
    have hsum_map :
        Aᵀ.toEuclideanLin
            (∑ j : Fin (k + 1), ffgkNCoeff A b x₀ M j k • ffgkU A b x₀ M j) =
          ∑ j : Fin (k + 1),
            ffgkNCoeff A b x₀ M j k • Aᵀ.toEuclideanLin (ffgkU A b x₀ M j) := by
      simp only [map_sum, map_smul]
    rw [hsum_map, smul_sub, smul_smul, smul_smul, mul_inv]
    abel
  rw [hv_exp]
  refine Submodule.neg_mem _ (Submodule.add_mem _ ?_ ?_)
  · refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ ?_)
    exact Submodule.smul_mem _ _
      (ffgk_trans_u_mem_span_v A b x₀ M (fun i hi ↦ hα i (Nat.lt_succ_iff.mp hi)) j)
  · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last k, rfl⟩))

/-- Span membership of `v_{k+1}` in FFGK: when $\alpha_j > 0$ for all $j \le k$, `v_{k+1}` lies in
`span {v_0, ..., v_k} ⊔ ℝ ∙ (Aᵀ * A) ((M k)⁻¹ v_k)`. -/
theorem ffgkV_succ_mem_span_ata {k : ℕ}
    (hα : ∀ j ≤ k, 0 < ffgkAlpha A b x₀ M j) :
    ffgkV A b x₀ M (k + 1) ∈
      Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ ffgkV A b x₀ M j) ⊔
        ℝ ∙ (Aᵀ * A).toEuclideanLin ((M k)⁻¹.toEuclideanLin (ffgkV A b x₀ M k)) := by
  have hsub := ffgkV_succ_sub_smul_ata_mem_span A b x₀ M hα
  have heq : ffgkV A b x₀ M (k + 1) =
      (ffgkV A b x₀ M (k + 1) -
        (ffgkAlpha A b x₀ M (k + 1) * ffgkBeta A b x₀ M (k + 1))⁻¹ •
          (Aᵀ * A).toEuclideanLin ((M k)⁻¹.toEuclideanLin (ffgkV A b x₀ M k))) +
      (ffgkAlpha A b x₀ M (k + 1) * ffgkBeta A b x₀ M (k + 1))⁻¹ •
        (Aᵀ * A).toEuclideanLin ((M k)⁻¹.toEuclideanLin (ffgkV A b x₀ M k)) := by
    abel
  rw [heq]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hsub)
    (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))

private lemma ffgk_fcgls_equiv_aux :
    ∀ k : ℕ,
      (∀ j < k, (M j).PosDef) →
      (∀ j < k, 0 < ffgkBeta A b x₀ M j) →
      (∀ j < k, 0 < ffgkAlpha A b x₀ M j) →
      FCGLSNoBreakdown A b x₀ M k ∧
        ∀ j < k,
          ffgkV A b x₀ M j = ffgkFcglsEta A b x₀ M j • fcglsS A b x₀ M j ∧
            0 < (-1 : ℝ) ^ j * ffgkFcglsEta A b x₀ M j
  | 0, _, _, _ => ⟨fcglsNoBreakdown_zero A b x₀ M, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
  | k + 1, hM, hβ, hα => by
    obtain ⟨hfcgls_k, hprev⟩ := ffgk_fcgls_equiv_aux k
      (fun j hj ↦ hM j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hβ j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hα j (Nat.lt_succ_of_lt hj))
    have hcur :
        ffgkV A b x₀ M k = ffgkFcglsEta A b x₀ M k • fcglsS A b x₀ M k ∧
          0 < (-1 : ℝ) ^ k * ffgkFcglsEta A b x₀ M k := by
      cases k with
      | zero =>
        refine ⟨?_, ?_⟩
        · rw [ffgkFcglsEta_zero, ffgkV_eq, ffgkVRaw_zero, ffgkU_zero, map_smul, smul_smul,
            ← fcglsR_zero A b x₀ M, ← fcglsS_eq, mul_inv]
        · rw [pow_zero, one_mul, ffgkFcglsEta_zero]
          have hα0 := hα 0 Nat.zero_lt_one
          have hβ0 := hβ 0 Nat.zero_lt_one
          positivity
      | succ p =>
        have hγp : 0 < fcglsGamma A b x₀ M p :=
          fcglsGamma_pos hfcgls_k (hM p (by omega))
        have hα_succ := hα (p + 1) (Nat.lt_succ_self (p + 1))
        have hβ_succ := hβ (p + 1) (Nat.lt_succ_self (p + 1))
        have hsign_p : 0 < (-1 : ℝ) ^ p * ffgkFcglsEta A b x₀ M p :=
          (hprev p (Nat.lt_succ_self p)).2
        have hsign_succ : 0 < (-1 : ℝ) ^ (p + 1) * ffgkFcglsEta A b x₀ M (p + 1) := by
          rw [ffgkFcglsEta_succ, pow_succ]
          have heq :
              (-1 : ℝ) ^ p * (-1) *
                  -(ffgkFcglsEta A b x₀ M p /
                    (ffgkAlpha A b x₀ M (p + 1) * ffgkBeta A b x₀ M (p + 1) *
                      fcglsGamma A b x₀ M p)) =
                ((-1 : ℝ) ^ p * ffgkFcglsEta A b x₀ M p) /
                  (ffgkAlpha A b x₀ M (p + 1) * ffgkBeta A b x₀ M (p + 1) *
                    fcglsGamma A b x₀ M p) := by ring
          rw [heq]
          positivity
        have hη_ne : ∀ j < p + 1, ffgkFcglsEta A b x₀ M j ≠ 0 := fun j hj ↦ by
          have hpos := (hprev j hj).2
          intro hz
          rw [hz, mul_zero] at hpos
          exact lt_irrefl 0 hpos
        have hspan_eq :
            Submodule.span ℝ (Set.range fun j : Fin (p + 1) ↦ fcglsS A b x₀ M j) =
              Submodule.span ℝ (Set.range fun j : Fin (p + 1) ↦ ffgkV A b x₀ M j) := by
          apply le_antisymm
          · rw [Submodule.span_le]
            rintro _ ⟨j, rfl⟩
            have hvj := (hprev j j.isLt).1
            have hηj := hη_ne j j.isLt
            have hsj : fcglsS A b x₀ M j = (ffgkFcglsEta A b x₀ M j)⁻¹ • ffgkV A b x₀ M j := by
              rw [hvj, inv_smul_smul₀ hηj]
            dsimp only
            rw [hsj]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
          · rw [Submodule.span_le]
            rintro _ ⟨j, rfl⟩
            dsimp only
            rw [(hprev j j.isLt).1]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have hvp : ffgkV A b x₀ M p = ffgkFcglsEta A b x₀ M p • fcglsS A b x₀ M p :=
          (hprev p (Nat.lt_succ_self p)).1
        have hv_span :
            ffgkV A b x₀ M (p + 1) -
                (ffgkFcglsEta A b x₀ M p /
                  (ffgkAlpha A b x₀ M (p + 1) * ffgkBeta A b x₀ M (p + 1))) •
                  (Aᵀ * A).toEuclideanLin (fcglsSHat A b x₀ M p) ∈
              Submodule.span ℝ (Set.range fun j : Fin (p + 1) ↦ ffgkV A b x₀ M j) := by
          have hsub := ffgkV_succ_sub_smul_ata_mem_span A b x₀ M (k := p)
            (fun j hj ↦ hα j (by omega))
          rw [hvp, map_smul, map_smul, ← fcglsSHat_eq, smul_smul,
            ← div_eq_inv_mul] at hsub
          exact hsub
        have hs_span :
            ffgkFcglsEta A b x₀ M (p + 1) • fcglsS A b x₀ M (p + 1) -
                (ffgkFcglsEta A b x₀ M p /
                  (ffgkAlpha A b x₀ M (p + 1) * ffgkBeta A b x₀ M (p + 1))) •
                  (Aᵀ * A).toEuclideanLin (fcglsSHat A b x₀ M p) ∈
              Submodule.span ℝ (Set.range fun j : Fin (p + 1) ↦ ffgkV A b x₀ M j) := by
          have hs_mem := fcglsS_succ_sub_neg_gamma_mul_ata_mem_span
            hfcgls_k (fun j hj ↦ hM j (by omega))
          rw [hspan_eq] at hs_mem
          have hsmul := Submodule.smul_mem _ (ffgkFcglsEta A b x₀ M (p + 1)) hs_mem
          rw [smul_sub, smul_smul] at hsmul
          have hcoef :
              ffgkFcglsEta A b x₀ M (p + 1) * (-fcglsGamma A b x₀ M p) =
                ffgkFcglsEta A b x₀ M p /
                  (ffgkAlpha A b x₀ M (p + 1) * ffgkBeta A b x₀ M (p + 1)) := by
            rw [ffgkFcglsEta_succ]
            have hγne := hγp.ne'
            have hαne := hα_succ.ne'
            have hβne := hβ_succ.ne'
            field_simp
          rwa [hcoef] at hsmul
        let w := ffgkV A b x₀ M (p + 1) - ffgkFcglsEta A b x₀ M (p + 1) • fcglsS A b x₀ M (p + 1)
        have hw_mem : w ∈ Submodule.span ℝ (Set.range fun j : Fin (p + 1) ↦ ffgkV A b x₀ M j) := by
          have hsub := Submodule.sub_mem _ hv_span hs_span
          have hweq :
              w =
                (ffgkV A b x₀ M (p + 1) -
                    (ffgkFcglsEta A b x₀ M p /
                      (ffgkAlpha A b x₀ M (p + 1) * ffgkBeta A b x₀ M (p + 1))) •
                      (Aᵀ * A).toEuclideanLin (fcglsSHat A b x₀ M p)) -
                  (ffgkFcglsEta A b x₀ M (p + 1) • fcglsS A b x₀ M (p + 1) -
                    (ffgkFcglsEta A b x₀ M p /
                      (ffgkAlpha A b x₀ M (p + 1) * ffgkBeta A b x₀ M (p + 1))) •
                      (Aᵀ * A).toEuclideanLin (fcglsSHat A b x₀ M p)) := by
            dsimp [w]
            abel
          rwa [hweq]
        have hw_orth : ∀ i : Fin (p + 1), ⟪w, ffgkZ A b x₀ M i⟫_ℝ = 0 := by
          intro i
          dsimp [w]
          rw [inner_sub_left, real_inner_smul_left]
          have hvz : ⟪ffgkV A b x₀ M (p + 1), ffgkZ A b x₀ M i⟫_ℝ = 0 :=
            ffgk_orthogonality_v A b x₀ M hM hβ hα i.isLt (Nat.lt_succ_self (p + 1))
          have hzi : ffgkZ A b x₀ M i = ffgkFcglsEta A b x₀ M i • fcglsSHat A b x₀ M i := by
            rw [ffgkZ_eq, (hprev i i.isLt).1, map_smul, ← fcglsSHat_eq]
          have hsz : ⟪fcglsS A b x₀ M (p + 1), ffgkZ A b x₀ M i⟫_ℝ = 0 := by
            rw [hzi, real_inner_smul_right, fcglsS_orthog_precond hfcgls_k i.isLt, mul_zero]
          rw [hvz, hsz, mul_zero, sub_zero]
        have hw0 : w = 0 :=
          ffgk_span_v_orthog_z_eq_zero A b x₀ M
            (fun j hj ↦ hM j (Nat.lt_succ_of_lt hj))
            (fun j hj ↦ hβ j (Nat.lt_succ_of_lt hj))
            (fun j hj ↦ hα j (Nat.lt_succ_of_lt hj))
            hw_mem hw_orth
        exact ⟨sub_eq_zero.mp hw0, hsign_succ⟩
    have hvk_ne : ffgkV A b x₀ M k ≠ 0 := by
      have h1 := ffgk_inner_v_z_self A b x₀ M (hM k (Nat.lt_succ_self k))
        (hα k (Nat.lt_succ_self k))
      intro h0
      rw [h0, inner_zero_left] at h1
      exact zero_ne_one h1
    have hsk_ne : fcglsS A b x₀ M k ≠ 0 := by
      intro h0
      apply hvk_ne
      rw [hcur.1, h0, smul_zero]
    have hqk_ne : fcglsQ A b x₀ M k ≠ 0 :=
      (fcglsQ_ne_zero_iff_fcglsS_ne_zero hfcgls_k (hM k (Nat.lt_succ_self k))).mpr hsk_ne
    have hfcgls_succ : FCGLSNoBreakdown A b x₀ M (k + 1) := by
      rw [fcglsNoBreakdown_iff]
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hfcgls_k.ne_zero hlt
      · exact hqk_ne
    refine ⟨hfcgls_succ, fun j hj ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact hprev j hlt
    · exact hcur

/-- Under `FFGKNoBreakdown A b x₀ M k` and positive definiteness of `M 0, ..., M (k - 1)`,
no breakdown occurs in `k` steps of Flexible CGLS (`FCGLSNoBreakdown A b x₀ M k`). -/
theorem fcglsNoBreakdown_of_ffgkNoBreakdown {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) (hM : ∀ j < k, (M j).PosDef) :
    FCGLSNoBreakdown A b x₀ M k :=
  (ffgk_fcgls_equiv_aux A b x₀ M k hM (fun _ hj ↦ hnb.beta_pos hj.le)
    (fun _ hj ↦ hnb.alpha_pos hj)).1

/-- Under `FFGKNoBreakdown A b x₀ M k` and positive definiteness of `M 0, ..., M (k - 1)`,
the sign-adjusted proportionality factor `(-1)^j * η_j` is strictly positive for every `j < k`. -/
theorem ffgkFcglsEta_sign_pos {j k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) (hM : ∀ i < k, (M i).PosDef) (hj : j < k) :
    0 < (-1 : ℝ) ^ j * ffgkFcglsEta A b x₀ M j :=
  ((ffgk_fcgls_equiv_aux A b x₀ M k hM (fun _ hi ↦ hnb.beta_pos hi.le)
    (fun _ hi ↦ hnb.alpha_pos hi)).2 j hj).2

/-- Under `FFGKNoBreakdown A b x₀ M k` and positive definiteness of `M 0, ..., M (k - 1)`,
the proportionality factor `η_j` is nonzero for every `j < k`. -/
theorem ffgkFcglsEta_ne_zero {j k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) (hM : ∀ i < k, (M i).PosDef) (hj : j < k) :
    ffgkFcglsEta A b x₀ M j ≠ 0 := by
  have hpos := ffgkFcglsEta_sign_pos A b x₀ M hnb hM hj
  intro h0
  rw [h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- For every `j < k`, under `FFGKNoBreakdown A b x₀ M k` and positive definiteness of
`M 0, ..., M (k - 1)`, the FFGK vector `v_j` equals `ffgkFcglsEta ... j • fcglsS ... j`. -/
theorem ffgkV_eq_eta_smul_fcglsS {j k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) (hM : ∀ i < k, (M i).PosDef) (hj : j < k) :
    ffgkV A b x₀ M j = ffgkFcglsEta A b x₀ M j • fcglsS A b x₀ M j :=
  ((ffgk_fcgls_equiv_aux A b x₀ M k hM (fun _ hi ↦ hnb.beta_pos hi.le)
    (fun _ hi ↦ hnb.alpha_pos hi)).2 j hj).1

/-- For every `j < k`, under `FFGKNoBreakdown A b x₀ M k` and positive definiteness of
`M 0, ..., M (k - 1)`, the FFGK search direction `z_j` equals
`ffgkFcglsEta ... j • fcglsSHat ... j`. -/
theorem ffgkZ_eq_eta_smul_fcglsSHat {j k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) (hM : ∀ i < k, (M i).PosDef) (hj : j < k) :
    ffgkZ A b x₀ M j = ffgkFcglsEta A b x₀ M j • fcglsSHat A b x₀ M j := by
  rw [ffgkZ_eq, ffgkV_eq_eta_smul_fcglsS A b x₀ M hnb hM hj, map_smul, ← fcglsSHat_eq]

/-- Under `FFGKNoBreakdown A b x₀ M k` and positive definiteness of `M 0, ..., M (k - 1)`,
the FFGK vectors `v_0, ..., v_{k-1}` and the FCGLS normal residuals `s_0, ..., s_{k-1}` span
the same subspace. -/
theorem ffgk_span_v_eq_fcgls_span_s {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) (hM : ∀ j < k, (M j).PosDef) :
    Submodule.span ℝ (Set.range fun j : Fin k ↦ ffgkV A b x₀ M j) =
      Submodule.span ℝ (Set.range fun j : Fin k ↦ fcglsS A b x₀ M j) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [ffgkV_eq_eta_smul_fcglsS A b x₀ M hnb hM j.isLt]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hη := ffgkFcglsEta_ne_zero A b x₀ M hnb hM j.isLt
    have hs : fcglsS A b x₀ M j = (ffgkFcglsEta A b x₀ M j)⁻¹ • ffgkV A b x₀ M j := by
      rw [ffgkV_eq_eta_smul_fcglsS A b x₀ M hnb hM j.isLt, inv_smul_smul₀ hη]
    dsimp only
    rw [hs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Under `FFGKNoBreakdown A b x₀ M k` and positive definiteness of `M 0, ..., M (k - 1)`,
the FFGK search directions `z_0, ..., z_{k-1}` and the FCGLS preconditioned normal residuals
`ŝ_0, ..., ŝ_{k-1}` span the same subspace. -/
theorem ffgk_span_z_eq_fcgls_span_sHat {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) (hM : ∀ j < k, (M j).PosDef) :
    Submodule.span ℝ (Set.range fun j : Fin k ↦ ffgkZ A b x₀ M j) =
      Submodule.span ℝ (Set.range fun j : Fin k ↦ fcglsSHat A b x₀ M j) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [ffgkZ_eq_eta_smul_fcglsSHat A b x₀ M hnb hM j.isLt]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hη := ffgkFcglsEta_ne_zero A b x₀ M hnb hM j.isLt
    have hs : fcglsSHat A b x₀ M j = (ffgkFcglsEta A b x₀ M j)⁻¹ • ffgkZ A b x₀ M j := by
      rw [ffgkZ_eq_eta_smul_fcglsSHat A b x₀ M hnb hM j.isLt, inv_smul_smul₀ hη]
    dsimp only
    rw [hs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Under `FFGKNoBreakdown A b x₀ M k` and positive definiteness of `M 0, ..., M (k - 1)`,
the `k`-th FCGLS iterate `fcglsX A b x₀ M k` attains the minimum residual norm `‖b - A x‖` over
the FFGK affine search space `x₀ + span {z_0, ..., z_{k-1}}`. -/
theorem fcglsX_isLeast_norm_residual_ffgk {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) (hM : ∀ j < k, (M j).PosDef) :
    IsLeast
      ((fun x ↦ ‖b - A.toEuclideanLin x‖) ''
        {x | x - x₀ ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ ffgkZ A b x₀ M j)})
      ‖b - A.toEuclideanLin (fcglsX A b x₀ M k)‖ := by
  have hfcgls := fcglsNoBreakdown_of_ffgkNoBreakdown A b x₀ M hnb hM
  have hspan := ffgk_span_z_eq_fcgls_span_sHat A b x₀ M hnb hM
  refine ⟨⟨fcglsX A b x₀ M k, ?_, rfl⟩, ?_⟩
  · rw [hspan]
    exact fcglsX_sub_x₀_mem_span_sHat A b x₀ M k
  · rintro _ ⟨x, hx, rfl⟩
    rw [hspan] at hx
    have hx_eq : x = x₀ + (x - x₀) := by abel
    rw [hx_eq]
    exact fcglsX_isLeast_norm_residual hfcgls hx

/-- Under `FFGKNoBreakdown A b x₀ M k` and positive definiteness of `M 0, ..., M (k - 1)`,
any minimizer of `‖b - A x‖` over `x₀ + span {z_0, ..., z_{k-1}}` equals `fcglsX A b x₀ M k`. -/
theorem fcglsX_unique_minimizer_ffgk {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) (hM : ∀ j < k, (M j).PosDef)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x - x₀ ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ ffgkZ A b x₀ M j))
    (hmin : ∀ z : EuclideanSpace ℝ (Fin n),
      z - x₀ ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ ffgkZ A b x₀ M j) →
        ‖b - A.toEuclideanLin x‖ ≤ ‖b - A.toEuclideanLin z‖) :
    x = fcglsX A b x₀ M k := by
  have hfcgls := fcglsNoBreakdown_of_ffgkNoBreakdown A b x₀ M hnb hM
  have hspan := ffgk_span_z_eq_fcgls_span_sHat A b x₀ M hnb hM
  have hx_sHat : x - x₀ ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ fcglsSHat A b x₀ M j) := by
    rwa [← hspan]
  have hx_eq : x = x₀ + (x - x₀) := by abel
  have hle1 : ‖b - A.toEuclideanLin x‖ ≤ ‖b - A.toEuclideanLin (fcglsX A b x₀ M k)‖ := by
    refine hmin (fcglsX A b x₀ M k) ?_
    rw [hspan]
    exact fcglsX_sub_x₀_mem_span_sHat A b x₀ M k
  have hle2 : ‖b - A.toEuclideanLin (fcglsX A b x₀ M k)‖ ≤ ‖b - A.toEuclideanLin x‖ := by
    rw [hx_eq]
    exact fcglsX_isLeast_norm_residual hfcgls hx_sHat
  have heq_norm : ‖b - A.toEuclideanLin (x₀ + (x - x₀))‖ =
      ‖b - A.toEuclideanLin (fcglsX A b x₀ M k)‖ := by
    rw [← hx_eq]
    exact le_antisymm hle1 hle2
  rw [hx_eq]
  exact (fcglsX_unique_minimizer hfcgls hx_sHat).mp heq_norm

/-- Mathematical equivalence of FCGLS and FaFLSQR iterates: under `FFGKNoBreakdown A b x₀ M k`
and positive definiteness of `M 0, ..., M (k - 1)`,
`fcglsX A b x₀ M k = faflsqrIterate A b x₀ M k`. -/
theorem fcglsX_eq_faflsqrIterate {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) (hM : ∀ j < k, (M j).PosDef) :
    fcglsX A b x₀ M k = faflsqrIterate A b x₀ M k := by
  refine (fcglsX_unique_minimizer_ffgk A b x₀ M hnb hM
    (faflsqrIterate_sub_mem_span A b x₀ M k) fun _ hz ↦ ?_).symm
  exact norm_residual_faflsqrIterate_le (fun j hj ↦ hnb.beta_pos hj) hz

/-- Mathematical equivalence of FCGLS and the iterative FaFLSQR update: under
`FFGKNoBreakdown A b x₀ M k` and positive definiteness of `M 0, ..., M (k - 1)`,
`fcglsX A b x₀ M k = faflsqrIterUpdate A b x₀ M k`. -/
theorem fcglsX_eq_faflsqrIterUpdate {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) (hM : ∀ j < k, (M j).PosDef) :
    fcglsX A b x₀ M k = faflsqrIterUpdate A b x₀ M k :=
  (fcglsX_eq_faflsqrIterate A b x₀ M hnb hM).trans (faflsqrIterUpdate_eq_faflsqrIterate hnb).symm

/-- Matching consecutive iterate differences between FaFLSQR and FCGLS:
`f_{k+1}(k) • d_k = γ_k • p_k`. -/
theorem faflsqrQRf_last_mul_D_eq_fcglsGamma_mul_P {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M (k + 1)) (hM : ∀ j ≤ k, (M j).PosDef) :
    faflsqrQRf A b x₀ M (k + 1) (Fin.last k) • faflsqrD A b x₀ M k =
      fcglsGamma A b x₀ M k • fcglsP A b x₀ M k := by
  have hM_lt : ∀ j < k + 1, (M j).PosDef := fun j hj ↦ hM j (Nat.lt_succ_iff.mp hj)
  have heq1 := fcglsX_eq_faflsqrIterUpdate A b x₀ M (hnb.mono (Nat.le_succ k))
    (fun j hj ↦ hM j hj.le)
  have heq2 := fcglsX_eq_faflsqrIterUpdate A b x₀ M hnb hM_lt
  have hdiff :
      faflsqrIterUpdate A b x₀ M (k + 1) - faflsqrIterUpdate A b x₀ M k =
        fcglsX A b x₀ M (k + 1) - fcglsX A b x₀ M k := by
    rw [heq1, heq2]
  rwa [faflsqrIterUpdate_succ, add_sub_cancel_left, fcglsX_succ, add_sub_cancel_left] at hdiff

/-- Under `FFGKNoBreakdown A b x₀ M (k + 1)` and positive definiteness of `M 0, ..., M k`, the
diagonal update scalar `faflsqrQRf A b x₀ M (k + 1) (Fin.last k)` is nonzero. -/
theorem faflsqrQRf_last_ne_zero {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M (k + 1)) (hM : ∀ j ≤ k, (M j).PosDef) :
    faflsqrQRf A b x₀ M (k + 1) (Fin.last k) ≠ 0 := by
  have hM_lt : ∀ j < k + 1, (M j).PosDef := fun j hj ↦ hM j (Nat.lt_succ_iff.mp hj)
  have hfcgls := fcglsNoBreakdown_of_ffgkNoBreakdown A b x₀ M hnb hM_lt
  have hγ : fcglsGamma A b x₀ M k ≠ 0 := (fcglsGamma_pos hfcgls (hM k le_rfl)).ne'
  have hP : fcglsP A b x₀ M k ≠ 0 := by
    intro hP0
    apply hfcgls.ne_zero (Nat.lt_succ_self k)
    rw [fcglsQ_eq_toEuclideanLin_fcglsP, hP0, map_zero]
  have hrhs : fcglsGamma A b x₀ M k • fcglsP A b x₀ M k ≠ 0 := smul_ne_zero hγ hP
  rw [← faflsqrQRf_last_mul_D_eq_fcglsGamma_mul_P A b x₀ M hnb hM] at hrhs
  intro h0
  apply hrhs
  simp [h0]

/-- Under `FFGKNoBreakdown A b x₀ M (k + 1)` and positive definiteness of `M 0, ..., M k`, the
FaFLSQR update vector `faflsqrD A b x₀ M k` is nonzero. -/
theorem faflsqrD_ne_zero {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M (k + 1)) (hM : ∀ j ≤ k, (M j).PosDef) :
    faflsqrD A b x₀ M k ≠ 0 := by
  have hM_lt : ∀ j < k + 1, (M j).PosDef := fun j hj ↦ hM j (Nat.lt_succ_iff.mp hj)
  have hfcgls := fcglsNoBreakdown_of_ffgkNoBreakdown A b x₀ M hnb hM_lt
  have hγ : fcglsGamma A b x₀ M k ≠ 0 := (fcglsGamma_pos hfcgls (hM k le_rfl)).ne'
  have hP : fcglsP A b x₀ M k ≠ 0 := by
    intro hP0
    apply hfcgls.ne_zero (Nat.lt_succ_self k)
    rw [fcglsQ_eq_toEuclideanLin_fcglsP, hP0, map_zero]
  have hrhs : fcglsGamma A b x₀ M k • fcglsP A b x₀ M k ≠ 0 := smul_ne_zero hγ hP
  rw [← faflsqrQRf_last_mul_D_eq_fcglsGamma_mul_P A b x₀ M hnb hM] at hrhs
  intro h0
  apply hrhs
  simp [h0]

/-- Exact proportionality of the update directions `d_k` and `p_k`:
`d_k = (γ_k / f_{k+1}(k)) • p_k`. -/
theorem faflsqrD_eq_smul_fcglsP {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M (k + 1)) (hM : ∀ j ≤ k, (M j).PosDef) :
    faflsqrD A b x₀ M k =
      (fcglsGamma A b x₀ M k / faflsqrQRf A b x₀ M (k + 1) (Fin.last k)) •
        fcglsP A b x₀ M k := by
  have hf := faflsqrQRf_last_ne_zero A b x₀ M hnb hM
  calc faflsqrD A b x₀ M k
      = (faflsqrQRf A b x₀ M (k + 1) (Fin.last k))⁻¹ •
          (faflsqrQRf A b x₀ M (k + 1) (Fin.last k) • faflsqrD A b x₀ M k) := by
          rw [inv_smul_smul₀ hf]
    _ = (faflsqrQRf A b x₀ M (k + 1) (Fin.last k))⁻¹ •
          (fcglsGamma A b x₀ M k • fcglsP A b x₀ M k) := by
          rw [faflsqrQRf_last_mul_D_eq_fcglsGamma_mul_P A b x₀ M hnb hM]
    _ = (fcglsGamma A b x₀ M k / faflsqrQRf A b x₀ M (k + 1) (Fin.last k)) •
          fcglsP A b x₀ M k := by
          rw [smul_smul, div_eq_inv_mul]

/-- Collinearity of the FaFLSQR update vector `d_k` and the FCGLS search direction `p_k`:
there exists a nonzero scalar `c` with `d_k = c • p_k`. -/
theorem faflsqrD_collinear_fcglsP {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M (k + 1)) (hM : ∀ j ≤ k, (M j).PosDef) :
    ∃ c : ℝ, c ≠ 0 ∧ faflsqrD A b x₀ M k = c • fcglsP A b x₀ M k := by
  have hM_lt : ∀ j < k + 1, (M j).PosDef := fun j hj ↦ hM j (Nat.lt_succ_iff.mp hj)
  have hfcgls := fcglsNoBreakdown_of_ffgkNoBreakdown A b x₀ M hnb hM_lt
  have hγ : fcglsGamma A b x₀ M k ≠ 0 := (fcglsGamma_pos hfcgls (hM k le_rfl)).ne'
  have hf := faflsqrQRf_last_ne_zero A b x₀ M hnb hM
  exact ⟨fcglsGamma A b x₀ M k / faflsqrQRf A b x₀ M (k + 1) (Fin.last k),
    div_ne_zero hγ hf, faflsqrD_eq_smul_fcglsP A b x₀ M hnb hM⟩

private lemma span_fin_two_eq_pair' {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ℕ → V) :
    Submodule.span ℝ (Set.range fun j : Fin 2 ↦ f j) = Submodule.span ℝ {f 0, f 1} := by
  congr 1
  ext x
  simp [Fin.exists_fin_two, eq_comm]

/-- At step `2`, under non-breakdown and positive-definite preconditioners, the 2-step search
subspaces of FaFLSQR and FLSQR coincide if and only if
`fcglsX A b x₀ M 2 = flsqrIterate A b x₀ M 2`. -/
theorem ffgkZ_span_two_eq_fgkZ_span_two_iff_fcglsX_eq_flsqrIterate
    (hffgk : FFGKNoBreakdown A b x₀ M 2) (hfgk : FGKNoBreakdown A b x₀ M 2)
    (hM : ∀ j < 2, (M j).PosDef) :
    Submodule.span ℝ (Set.range fun j : Fin 2 ↦ ffgkZ A b x₀ M j) =
        Submodule.span ℝ (Set.range fun j : Fin 2 ↦ fgkZ A b x₀ M j) ↔
      fcglsX A b x₀ M 2 = flsqrIterate A b x₀ M 2 := by
  constructor
  · intro hspan
    rw [fcglsX_eq_faflsqrIterate A b x₀ M hffgk hM]
    exact faflsqrIterate_eq_flsqrIterate_of_span_eq A b x₀ M hffgk hfgk hspan
  · intro heq
    have hfcgls := fcglsNoBreakdown_of_ffgkNoBreakdown A b x₀ M hffgk hM
    have hγ1 : fcglsGamma A b x₀ M 1 ≠ 0 :=
      (fcglsGamma_pos hfcgls (hM 1 (by omega))).ne'
    have hη0 : ffgkFcglsEta A b x₀ M 0 ≠ 0 := ffgkFcglsEta_ne_zero A b x₀ M hffgk hM (by omega)
    have hη1 : ffgkFcglsEta A b x₀ M 1 ≠ 0 := ffgkFcglsEta_ne_zero A b x₀ M hffgk hM (by omega)
    have hx2_sub :
        fcglsX A b x₀ M 2 - x₀ =
          (fcglsGamma A b x₀ M 0 + fcglsGamma A b x₀ M 1 * fcglsTheta A b x₀ M 0 0) •
              fcglsSHat A b x₀ M 0 +
            fcglsGamma A b x₀ M 1 • fcglsSHat A b x₀ M 1 := by
      rw [fcglsX_succ, fcglsX_succ, fcglsX_zero, fcglsP_zero, fcglsP_succ, Fin.sum_univ_one,
        Fin.val_zero, fcglsP_zero]
      simp only [smul_add, smul_smul, add_smul]
      abel
    have hsHat0 : fcglsSHat A b x₀ M 0 = (ffgkFcglsEta A b x₀ M 0)⁻¹ • ffgkZ A b x₀ M 0 := by
      rw [ffgkZ_eq_eta_smul_fcglsSHat A b x₀ M hffgk hM (by omega), inv_smul_smul₀ hη0]
    have hsHat1 : fcglsSHat A b x₀ M 1 = (ffgkFcglsEta A b x₀ M 1)⁻¹ • ffgkZ A b x₀ M 1 := by
      rw [ffgkZ_eq_eta_smul_fcglsSHat A b x₀ M hffgk hM (by omega), inv_smul_smul₀ hη1]
    have hz1_expr :
        ffgkZ A b x₀ M 1 =
          (ffgkFcglsEta A b x₀ M 1 / fcglsGamma A b x₀ M 1) •
            ((flsqrIterate A b x₀ M 2 - x₀) -
              ((fcglsGamma A b x₀ M 0 + fcglsGamma A b x₀ M 1 * fcglsTheta A b x₀ M 0 0) *
                (ffgkFcglsEta A b x₀ M 0)⁻¹) • ffgkZ A b x₀ M 0) := by
      rw [← heq, hx2_sub, hsHat0, hsHat1, smul_smul, add_sub_cancel_left, smul_smul, smul_smul,
        mul_assoc]
      have hcoef :
          (ffgkFcglsEta A b x₀ M 1 / fcglsGamma A b x₀ M 1) *
              (fcglsGamma A b x₀ M 1 * (ffgkFcglsEta A b x₀ M 1)⁻¹) = 1 := by
        field_simp [hγ1, hη1]
      rw [hcoef, one_smul]
    have hz0_mem :
        ffgkZ A b x₀ M 0 ∈ Submodule.span ℝ (Set.range fun j : Fin 2 ↦ fgkZ A b x₀ M j) := by
      have h0 : ffgkZ A b x₀ M 0 ∈ Submodule.span ℝ {fgkZ A b x₀ M 0} := by
        rw [← ffgkZ_zero_span_eq_fgkZ_zero_span A b x₀ M (hM 0 (by omega))]
        exact Submodule.subset_span rfl
      rw [span_fin_two_eq_pair']
      exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) h0
    have hz1_mem :
        ffgkZ A b x₀ M 1 ∈ Submodule.span ℝ (Set.range fun j : Fin 2 ↦ fgkZ A b x₀ M j) := by
      rw [hz1_expr]
      exact Submodule.smul_mem _ _
        (Submodule.sub_mem _ (flsqrIterate_sub_mem_span A b x₀ M 2)
          (Submodule.smul_mem _ _ hz0_mem))
    have hle :
        Submodule.span ℝ (Set.range fun j : Fin 2 ↦ ffgkZ A b x₀ M j) ≤
          Submodule.span ℝ (Set.range fun j : Fin 2 ↦ fgkZ A b x₀ M j) := by
      rw [span_fin_two_eq_pair', Submodule.span_le]
      rintro x (rfl | rfl) <;> assumption
    have hdim_ffgk :
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : Fin 2 ↦ ffgkZ A b x₀ M j)) = 2 := by
      simpa using finrank_span_eq_card
        (ffgkZ_linearIndependent A b x₀ M hM (fun j hj ↦ hffgk.beta_pos hj.le)
          (fun j hj ↦ hffgk.alpha_pos hj))
    have hdim_fgk :
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : Fin 2 ↦ fgkZ A b x₀ M j)) = 2 := by
      simpa using finrank_span_eq_card (fgkZ_linearIndependent hfgk)
    exact Submodule.eq_of_le_of_finrank_eq hle (hdim_ffgk.trans hdim_fgk.symm)

/-- At step `2`, under non-breakdown and positive-definite preconditioners, the 2-step search
subspaces of FaFLSQR and FLSQR coincide if and only if
`faflsqrIterate A b x₀ M 2 = flsqrIterate A b x₀ M 2`. -/
theorem ffgkZ_span_two_eq_fgkZ_span_two_iff_faflsqrIterate_eq_flsqrIterate
    (hffgk : FFGKNoBreakdown A b x₀ M 2) (hfgk : FGKNoBreakdown A b x₀ M 2)
    (hM : ∀ j < 2, (M j).PosDef) :
    Submodule.span ℝ (Set.range fun j : Fin 2 ↦ ffgkZ A b x₀ M j) =
        Submodule.span ℝ (Set.range fun j : Fin 2 ↦ fgkZ A b x₀ M j) ↔
      faflsqrIterate A b x₀ M 2 = flsqrIterate A b x₀ M 2 := by
  rw [← fcglsX_eq_faflsqrIterate A b x₀ M hffgk hM]
  exact ffgkZ_span_two_eq_fgkZ_span_two_iff_fcglsX_eq_flsqrIterate A b x₀ M hffgk hfgk hM

/-- **Repaired two-step iterate separation corollary.** Under
positive-definite preconditioners `M 0`, `M 1` and 2-step non-breakdown for FFGK and FGK, when
`M_1⁻¹ A^T u_1 ∉ span {z_0, M_1⁻¹ v_0}` and neither `β_1 • v_0 = t̃_{0,1} • ṽ_0` nor
`M_1⁻¹ v_0 ∈ span {z_0}` holds, both `faflsqrIterate A b x₀ M 2` and `fcglsX A b x₀ M 2` differ
from `flsqrIterate A b x₀ M 2`. -/
theorem faflsqrIterate_two_ne_flsqrIterate_two_of_not_cond
    (hM : ∀ j < 2, (M j).PosDef)
    (hffgk : FFGKNoBreakdown A b x₀ M 2) (hfgk : FGKNoBreakdown A b x₀ M 2)
    (h1 : ffgkBeta A b x₀ M 1 • ffgkV A b x₀ M 0 ≠ fgkTCoeff A b x₀ M 0 1 • fgkV A b x₀ M 0)
    (h2 : (M 1)⁻¹.toEuclideanLin (ffgkV A b x₀ M 0) ∉ Submodule.span ℝ {ffgkZ A b x₀ M 0})
    (h3 : (M 1)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin (ffgkU A b x₀ M 1)) ∉
      Submodule.span ℝ {ffgkZ A b x₀ M 0, (M 1)⁻¹.toEuclideanLin (ffgkV A b x₀ M 0)}) :
    faflsqrIterate A b x₀ M 2 ≠ flsqrIterate A b x₀ M 2 ∧
      fcglsX A b x₀ M 2 ≠ flsqrIterate A b x₀ M 2 := by
  have hspan_ne :
      Submodule.span ℝ (Set.range fun j : Fin 2 ↦ ffgkZ A b x₀ M j) ≠
        Submodule.span ℝ (Set.range fun j : Fin 2 ↦ fgkZ A b x₀ M j) := by
    rw [span_fin_two_eq_pair', span_fin_two_eq_pair']
    exact ffgkZ_span_two_ne_fgkZ_span_two_of_not_cond A b x₀ M hM hffgk hfgk h1 h2 h3
  exact ⟨mt (ffgkZ_span_two_eq_fgkZ_span_two_iff_faflsqrIterate_eq_flsqrIterate
      A b x₀ M hffgk hfgk hM).mpr hspan_ne,
    mt (ffgkZ_span_two_eq_fgkZ_span_two_iff_fcglsX_eq_flsqrIterate
      A b x₀ M hffgk hfgk hM).mpr hspan_ne⟩

end EquivalenceFCGLS

end Papers.arxiv_2506_19666
