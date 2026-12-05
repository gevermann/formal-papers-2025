module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kengo Suzuki and Takeshi Iwashita, "A Nested Krylov Method Using Half-Precision Arithmetic",
arXiv:2505.20719 (2025-05-27), https://arxiv.org/abs/2505.20719v1. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no endorsement
by the original authors is implied. See README.md. -/

public import Papers.arxiv_2505_20719.FlexibleArnoldi
public import Papers.arxiv_2505_20719.StencilMatrices

/-!
# Four-Level F3R Nested Krylov Solver and Convergence Analysis

Formalization of the four-level nested Krylov solver F3R $(F_{m_1}, F_{m_2}, F_{m_3}, R_{m_4}, M)$,
its outer restart loop, unconditional residual monotonicity, multi-level geometric contraction,
and $10^{-8}$ stopping-criterion guarantees from Suzuki and Iwashita, *A Nested Krylov Method
Using Half-Precision Arithmetic* (`arXiv:2505.20719v1`).

## Main declarations

- `Papers.arxiv_2505_20719.f3rInnerF3Op`, `Papers.arxiv_2505_20719.f3rInnerF2Op`,
  `Papers.arxiv_2505_20719.f3rCycleApproxInv`, `Papers.arxiv_2505_20719.f3rRestartedSeq`,
  `Papers.arxiv_2505_20719.richardsonPerturbedOp`,
  `Papers.arxiv_2505_20719.f3r_residual_antitone`,
  `Papers.arxiv_2505_20719.f3rRestartedSeq_residual_antitone`,
  `Papers.arxiv_2505_20719.f3r_multiLevel_contraction`,
  `Papers.arxiv_2505_20719.f3r_reaches_stopping_criterion`,
  `Papers.arxiv_2505_20719.exists_f3r_reaches_stopping_criterion`.

## Source correspondence

- `fxr.tex` (`arXiv:2505.20719v1`): `\label{subsec:fxr}`
  (`217–252`) and `\label{sec:numerical}` (`405–410, 529`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2505_20719

/-! ### 3. Four-Level F3R Residual Monotonicity and Multi-Level Convergence -/
section F3RSolverConvergence
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

omit [DecidableEq I] in
private lemma norm_unit_smul_inv {v : EuclideanSpace 𝕜 I} (hv : v ≠ 0) :
    ‖((‖v‖ : 𝕜)⁻¹) • v‖ = 1 := by
  have hpos := norm_pos_iff.mpr hv
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

private lemma norm_toEuclideanLin_le_l2_opNorm (M : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  have h := M.l2_opNorm_mulVec v
  have heq : (EuclideanSpace.equiv I 𝕜).symm (M *ᵥ v.ofLp) = M.toEuclideanLin v := rfl
  rwa [heq] at h
/-- Level-3 inner CGS-FGMRES operator `F_{m₃}` wrapping innermost variable solver family `R₃`. -/
noncomputable def f3rInnerF3Op (A : Matrix I I 𝕜) (m₃ : ℕ) (R₃ : Fin m₃ → EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I := fgmresStageOp A m₃ R₃
theorem f3rInnerF3Op_def (A : Matrix I I 𝕜) (m₃ : ℕ) (R₃ : Fin m₃ → EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) : f3rInnerF3Op A m₃ R₃ = fgmresStageOp A m₃ R₃ := rfl
/-- Level-2 middle CGS-FGMRES operator `(F_{m₂}, F_{m₃}, R)`. -/
noncomputable def f3rInnerF2Op (A : Matrix I I 𝕜) (m₂ m₃ : ℕ) (R₂₃ : Fin m₂ → Fin m₃ →
    EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I :=
  fgmresStageOp A m₂ (fun j₂ ↦ f3rInnerF3Op A m₃ (R₂₃ j₂))
theorem f3rInnerF2Op_def (A : Matrix I I 𝕜) (m₂ m₃ : ℕ) (R₂₃ : Fin m₂ → Fin m₃ → EuclideanSpace 𝕜 I
    → EuclideanSpace 𝕜 I) : f3rInnerF2Op A m₂ m₃ R₂₃ = fgmresStageOp A m₂ (fun j₂ ↦ f3rInnerF3Op A
    m₃ (R₂₃ j₂)) := rfl
/-- Full one-cycle F3R approximate inverse operator `(F_{m₁}, F_{m₂}, F_{m₃}, R)`. -/
noncomputable def f3rCycleApproxInv (A : Matrix I I 𝕜) (m₁ m₂ m₃ : ℕ) (R₁₂₃ : Fin m₁ → Fin m₂ → Fin
    m₃ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I :=
  fgmresStageOp A m₁ (fun j₁ ↦ f3rInnerF2Op A m₂ m₃ (R₁₂₃ j₁))
theorem f3rCycleApproxInv_def (A : Matrix I I 𝕜) (m₁ m₂ m₃ : ℕ) (R₁₂₃ : Fin m₁ → Fin m₂ → Fin m₃ →
    EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) : f3rCycleApproxInv A m₁ m₂ m₃ R₁₂₃ = fgmresStageOp A
    m₁ (fun j₁ ↦ f3rInnerF2Op A m₂ m₃ (R₁₂₃ j₁)) := rfl
/-- Stationary `f3rCycleApproxInv` equals `nestedSolverApply [fgmresStage ...] R`. -/
theorem f3rCycleApproxInv_const_eq_nestedSolverApply (A : Matrix I I 𝕜) (m₁ m₂ m₃ : ℕ) (R :
    EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) : f3rCycleApproxInv A m₁ m₂ m₃ (fun _ _ _ ↦ R) =
    nestedSolverApply [fgmresStage A m₁, fgmresStage A m₂, fgmresStage A m₃] R := rfl
/-- Outer restarted F3R iterate sequence (`fxr.tex:232-234`). -/
noncomputable def f3rRestartedSeq (A : Matrix I I 𝕜) (m₁ m₂ m₃ : ℕ) (R_seq : ℕ → Fin m₁ → Fin m₂ →
    Fin m₃ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (b x₀ : EuclideanSpace 𝕜 I) : ℕ →
    EuclideanSpace 𝕜 I
  | 0 => x₀
  | q + 1 => let xq := f3rRestartedSeq A m₁ m₂ m₃ R_seq b x₀ q
    xq + f3rCycleApproxInv A m₁ m₂ m₃ (R_seq q) (A.linearResidual b xq)
@[simp, grind =] theorem f3rRestartedSeq_zero (A : Matrix I I 𝕜) (m₁ m₂ m₃ : ℕ) (R_seq : ℕ → Fin m₁
    → Fin m₂ → Fin m₃ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (b x₀ : EuclideanSpace 𝕜 I) :
    f3rRestartedSeq A m₁ m₂ m₃ R_seq b x₀ 0 = x₀ := rfl
@[simp, grind =] theorem f3rRestartedSeq_succ (A : Matrix I I 𝕜) (m₁ m₂ m₃ : ℕ) (R_seq : ℕ → Fin m₁
    → Fin m₂ → Fin m₃ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (b x₀ : EuclideanSpace 𝕜 I) (q :
    ℕ) : f3rRestartedSeq A m₁ m₂ m₃ R_seq b x₀ (q + 1) =
      let xq := f3rRestartedSeq A m₁ m₂ m₃ R_seq b x₀ q
      xq + f3rCycleApproxInv A m₁ m₂ m₃ (R_seq q) (A.linearResidual b xq) := rfl
/-- Perturbed preconditioned Richardson solver `(R_{m₄}, M)` with additive perturbation `pert`. -/
noncomputable def richardsonPerturbedOp (A M : Matrix I I 𝕜) (m₄ : ℕ) (ω : ℕ → 𝕜) (pert :
    EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (v : EuclideanSpace 𝕜 I) : EuclideanSpace 𝕜 I :=
  precondRichardsonLinSeq A M ω v 0 m₄ + pert v
theorem richardsonPerturbedOp_def (A M : Matrix I I 𝕜) (m₄ : ℕ) (ω : ℕ → 𝕜) (pert :
    EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (v : EuclideanSpace 𝕜 I) :
    richardsonPerturbedOp A M m₄ ω pert v = precondRichardsonLinSeq A M ω v 0 m₄ + pert v := rfl
/-- **Residual monotonicity for arbitrary flexible Arnoldi restarts (`fxr.tex:529`)**. -/
theorem f3r_residual_antitone {A : Matrix I I 𝕜} {b : EuclideanSpace 𝕜 I} {x : ℕ → EuclideanSpace 𝕜
    I} {m : ℕ → ℕ} {Z : ∀ q, Matrix I (Fin (m q)) 𝕜} {V : ∀ q, Matrix I (Fin (m q + 1)) 𝕜} {H : ∀
    q, Matrix (Fin (m q + 1)) (Fin (m q)) 𝕜} {β : ℕ → 𝕜} (hflex : ∀ q, A.IsFlexibleArnoldi (Z q) (V
    q) (H q)) (hres : ∀ q, b - A.toEuclideanLin (x q) = β q • (V q).toEuclideanLin
    (EuclideanSpace.single 0 1)) (hstep : ∀ q, x (q + 1) = Matrix.fgmresUpdate (x q) (Z q) (H q) (β
    q)) : Antitone (fun q ↦ ‖A.linearResidual b (x q)‖) ∧ ∀ q k : ℕ, ∀ hkm : k ≤ m q,
    ‖A.linearResidual b (x (q + 1))‖ ≤ ‖A.linearResidual b (Matrix.fgmresUpdate (x q) ((Z
    q).submatrix id (Fin.castLE hkm)) ((H q).submatrix (Fin.castLE (Nat.succ_le_succ hkm))
    (Fin.castLE hkm)) (β q))‖ := by
  refine ⟨Matrix.antitone_norm_linearResidual_of_fgmresUpdate_step hflex hres hstep, fun q k hkm ↦
    hstep q ▸ (hflex q).norm_linearResidual_fgmresUpdate_le_prefix hkm (hres q)⟩
/-- Unconditional outer residual monotonicity for `f3rRestartedSeq`. -/
theorem f3rRestartedSeq_residual_antitone (A : Matrix I I 𝕜) (m₁ m₂ m₃ : ℕ) (R_seq : ℕ → Fin m₁ →
    Fin m₂ → Fin m₃ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (b x₀ : EuclideanSpace 𝕜 I) :
    Antitone (fun q ↦ ‖A.linearResidual b (f3rRestartedSeq A m₁ m₂ m₃ R_seq b x₀ q)‖) :=
  antitone_nat_of_succ_le fun q ↦ by
    rw [f3rRestartedSeq_succ]; dsimp only
    set xq := f3rRestartedSeq A m₁ m₂ m₃ R_seq b x₀ q; set r := A.linearResidual b xq
    rw [show A.linearResidual b (xq + f3rCycleApproxInv A m₁ m₂ m₃ (R_seq q) r) =
        A.linearResidual r (f3rCycleApproxInv A m₁ m₂ m₃ (R_seq q) r) by
      rw [Matrix.linearResidual_def, map_add, sub_add_eq_sub_sub, ← Matrix.linearResidual_def, ←
        Matrix.linearResidual_def], f3rCycleApproxInv_def]
    exact norm_linearResidual_fgmresStageOp_le_self A m₁ _ r
/-- Residual contraction bound for stationary `richardsonPerturbedOp`. -/
theorem norm_sub_toEuclideanLin_richardsonPerturbedOp_const_le (A M : Matrix I I 𝕜) (m₄ : ℕ) (ω :
    𝕜) (pert : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) {ε₁₆ : ℝ} (v : EuclideanSpace 𝕜 I) (hpert :
    ‖A.toEuclideanLin (pert v)‖ ≤ ε₁₆ * ‖v‖) : ‖v - A.toEuclideanLin (richardsonPerturbedOp A M m₄
    (fun _ ↦ ω) pert v)‖ ≤ (‖(1 - ω • (A * M)) ^ m₄‖ + ε₁₆) * ‖v‖ := by
  rw [richardsonPerturbedOp_def, map_add, show v - (A.toEuclideanLin (precondRichardsonLinSeq A M
    (fun _ ↦ ω) v 0 m₄) + A.toEuclideanLin (pert v)) = A.linearResidual v (precondRichardsonLinSeq
    A M (fun _ ↦ ω) v 0 m₄) - A.toEuclideanLin (pert v) by rw [Matrix.linearResidual_def]; abel,
    linearResidual_precondRichardsonLinSeq_const, Matrix.linearResidual_zero_right]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_toEuclideanLin_le_l2_opNorm _ v) hpert).trans_eq
    (by ring))
/-- Residual contraction bound for non-stationary `richardsonPerturbedOp`. -/
theorem norm_sub_toEuclideanLin_richardsonPerturbedOp_le (A M : Matrix I I 𝕜) (m₄ : ℕ) (ω : ℕ → 𝕜)
    (pert : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) {ρ ε₁₆ : ℝ} (hρ : 0 ≤ ρ) (hstep : ∀ k : ℕ, k <
    m₄ → ‖1 - ω k • (A * M)‖ ≤ ρ) (v : EuclideanSpace 𝕜 I) (hpert : ‖A.toEuclideanLin (pert v)‖ ≤
    ε₁₆ * ‖v‖) : ‖v - A.toEuclideanLin (richardsonPerturbedOp A M m₄ ω pert v)‖ ≤ (ρ ^ m₄ + ε₁₆) *
    ‖v‖ := by
  have hexact : ∀ k ≤ m₄,
      ‖A.linearResidual v (precondRichardsonLinSeq A M ω v 0 k)‖ ≤ ρ ^ k * ‖v‖ := fun k hk ↦ by
    induction k with
    | zero => simp [Matrix.linearResidual_zero_right]
    | succ k ih =>
      rw [show A.linearResidual v (precondRichardsonLinSeq A M ω v 0 (k + 1)) =
          (1 - ω k • (A * M)).toEuclideanLin
            (A.linearResidual v (precondRichardsonLinSeq A M ω v 0 k)) by
        rw [linearResidual_precondRichardsonLinSeq_succ]; apply WithLp.ofLp_injective 2
        simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]]
      exact (norm_toEuclideanLin_le_l2_opNorm _ _).trans
        ((mul_le_mul (hstep k hk) (ih (Nat.le_of_succ_le hk)) (norm_nonneg _) hρ).trans_eq
          (by rw [pow_succ', mul_assoc]))
  rw [richardsonPerturbedOp_def, map_add, show v -
      (A.toEuclideanLin (precondRichardsonLinSeq A M ω v 0 m₄) + A.toEuclideanLin (pert v)) =
      A.linearResidual v (precondRichardsonLinSeq A M ω v 0 m₄) - A.toEuclideanLin (pert v) by
    rw [Matrix.linearResidual_def]; abel]
  exact (norm_sub_le _ _).trans ((add_le_add (hexact m₄ le_rfl) hpert).trans_eq (by ring))
/-- **Multi-level F3R contraction theorem (`fxr.tex:218-234`)**. -/
theorem f3r_multiLevel_contraction (A : Matrix I I 𝕜) {m₁ m₂ m₃ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hm₃ : 1 ≤ m₃) (R_seq : ℕ → Fin m₁ → Fin m₂ → Fin m₃ → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I)
    {η : ℝ} (hη : 0 ≤ η) (hinner : ∀ q (j₁ : Fin m₁) (j₂ : Fin m₂) (j₃ : Fin m₃) (v :
    EuclideanSpace 𝕜 I), ‖v‖ = 1 → ‖v - A.toEuclideanLin (R_seq q j₁ j₂ j₃ v)‖ ≤ η) : (∀ q j₁ j₂ (v
    : EuclideanSpace 𝕜 I), ‖v - A.toEuclideanLin (f3rInnerF3Op A m₃ (R_seq q j₁ j₂) v)‖ ≤ η * ‖v‖)
    ∧ (∀ q j₁ (v : EuclideanSpace 𝕜 I), ‖v - A.toEuclideanLin (f3rInnerF2Op A m₂ m₃ (R_seq q j₁)
    v)‖ ≤ η * ‖v‖) ∧ (∀ q (r : EuclideanSpace 𝕜 I), ‖A.linearResidual r (f3rCycleApproxInv A m₁ m₂
    m₃ (R_seq q) r)‖ ≤ η * ‖r‖) ∧ (∀ b x₀ q, ‖A.linearResidual b (f3rRestartedSeq A m₁ m₂ m₃ R_seq
    b x₀ q)‖ ≤ η ^ q * ‖A.linearResidual b x₀‖) := by
  have hF3 : ∀ q j₁ j₂ (v : EuclideanSpace 𝕜 I), ‖v - A.toEuclideanLin (f3rInnerF3Op A m₃ (R_seq q
    j₁ j₂) v)‖ ≤ η * ‖v‖ := fun q j₁ j₂ v ↦ by
    rw [f3rInnerF3Op_def, ← Matrix.linearResidual_def]
    exact norm_linearResidual_fgmresStageOp_le A hm₃ (R_seq q j₁ j₂) v hη fun hv ↦ hinner q j₁ j₂
      ⟨0, hm₃⟩ (((‖v‖ : 𝕜)⁻¹) • v) (norm_unit_smul_inv hv)
  have hF2 : ∀ q j₁ (v : EuclideanSpace 𝕜 I), ‖v - A.toEuclideanLin (f3rInnerF2Op A m₂ m₃ (R_seq q
    j₁) v)‖ ≤ η * ‖v‖ := fun q j₁ v ↦ by
    rw [f3rInnerF2Op_def, ← Matrix.linearResidual_def]
    exact norm_linearResidual_fgmresStageOp_le A hm₂ _ v hη fun hv ↦ by
      simpa only [norm_unit_smul_inv hv, mul_one] using hF3 q j₁ ⟨0, hm₂⟩ (((‖v‖ : 𝕜)⁻¹) • v)
  have hF1 : ∀ q (r : EuclideanSpace 𝕜 I), ‖A.linearResidual r (f3rCycleApproxInv A m₁ m₂ m₃ (R_seq
    q) r)‖ ≤ η * ‖r‖ := fun q r ↦ by
    rw [f3rCycleApproxInv_def]
    exact norm_linearResidual_fgmresStageOp_le A hm₁ _ r hη fun hr ↦ by
      simpa only [norm_unit_smul_inv hr, mul_one] using hF2 q ⟨0, hm₁⟩ (((‖r‖ : 𝕜)⁻¹) • r)
  refine ⟨hF3, hF2, hF1, fun b x₀ q ↦ ?_⟩; induction q with
  | zero => simp
  | succ q ih =>
    rw [f3rRestartedSeq_succ]; dsimp only
    set xq := f3rRestartedSeq A m₁ m₂ m₃ R_seq b x₀ q; set r := A.linearResidual b xq
    rw [show A.linearResidual b (xq + f3rCycleApproxInv A m₁ m₂ m₃ (R_seq q) r) =
        A.linearResidual r (f3rCycleApproxInv A m₁ m₂ m₃ (R_seq q) r) by
      rw [Matrix.linearResidual_def, map_add, sub_add_eq_sub_sub, ← Matrix.linearResidual_def, ←
        Matrix.linearResidual_def]]
    exact (hF1 q r).trans ((mul_le_mul_of_nonneg_left ih hη).trans_eq
      (by rw [pow_succ', mul_assoc]))
/-- **Explicit stopping-criterion theorem (`fxr.tex:405-408`)**. -/
theorem f3r_reaches_stopping_criterion {A : Matrix I I 𝕜} (hA : IsUnit A) {m₁ m₂ m₃ : ℕ} (hm₁ : 1 ≤
    m₁) (hm₂ : 1 ≤ m₂) (hm₃ : 1 ≤ m₃) (R_seq : ℕ → Fin m₁ → Fin m₂ → Fin m₃ → EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (hinner : ∀ q (j₁ : Fin m₁) (j₂ : Fin
    m₂) (j₃ : Fin m₃) (v : EuclideanSpace 𝕜 I), ‖v‖ = 1 → ‖v - A.toEuclideanLin (R_seq q j₁ j₂ j₃
    v)‖ ≤ η) {b : EuclideanSpace 𝕜 I} (hb : b ≠ 0) {q : ℕ} (hq0 : η = 0 → 1 ≤ q) (hq_log : 0 < η →
    8 * Real.log 10 / (-Real.log η) < (q : ℝ)) :
    let xq := f3rRestartedSeq A m₁ m₂ m₃ R_seq b 0 q;
    ‖b - A.toEuclideanLin xq‖ / ‖b‖ < (10 : ℝ) ^ (-8 : ℤ) ∧ ‖xq - A⁻¹.toEuclideanLin b‖ ≤
      A.l2CondNumber * (10 : ℝ) ^ (-8 : ℤ) * ‖A⁻¹.toEuclideanLin b‖ := by
  dsimp only; set xq := f3rRestartedSeq A m₁ m₂ m₃ R_seq b 0 q
  have hgeom := (f3r_multiLevel_contraction A hm₁ hm₂ hm₃ R_seq hη0 hinner).2.2.2 b 0 q
  rw [Matrix.linearResidual_zero_right, Matrix.linearResidual_def] at hgeom
  have hdiv : ‖b - A.toEuclideanLin xq‖ / ‖b‖ ≤ η ^ q := (div_le_iff₀ (norm_pos_iff.mpr hb)).mpr
    hgeom
  have hpow_lt : η ^ q < (10 : ℝ) ^ (-8 : ℤ) := by
    rcases eq_or_lt_of_le hη0 with rfl | hη_pos
    · have hq1 := hq0 rfl; rw [zero_pow (by omega : q ≠ 0)]; norm_num
    · have hden_pos : 0 < -Real.log η := neg_pos.mpr (Real.log_neg hη_pos hη1)
      have hmul := (div_lt_iff₀ hden_pos).mp (hq_log hη_pos)
      have hlog_lt : Real.log (η ^ q) < Real.log ((10 : ℝ) ^ (-8 : ℤ)) := by
        rw [Real.log_pow, Real.log_zpow]; push_cast; linarith
      exact (Real.log_lt_log_iff (pow_pos hη_pos q) (by positivity)).mp hlog_lt
  have hrel := lt_of_le_of_lt hdiv hpow_lt
  exact ⟨hrel, norm_sub_inv_mulVec_le_of_rel_residual_lt_ten_neg_eight hA hb hrel⟩
/-- Existential stopping-criterion guarantee for F3R whenever `0 ≤ η < 1`. -/
theorem exists_f3r_reaches_stopping_criterion {A : Matrix I I 𝕜} (hA : IsUnit A) {m₁ m₂ m₃ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hm₃ : 1 ≤ m₃) (R_seq : ℕ → Fin m₁ → Fin m₂ → Fin m₃ →
    EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (hinner : ∀ q (j₁
    : Fin m₁) (j₂ : Fin m₂) (j₃ : Fin m₃) (v : EuclideanSpace 𝕜 I), ‖v‖ = 1 → ‖v - A.toEuclideanLin
    (R_seq q j₁ j₂ j₃ v)‖ ≤ η) {b : EuclideanSpace 𝕜 I} (hb : b ≠ 0) :
    ∃ q : ℕ, let xq := f3rRestartedSeq A m₁ m₂ m₃ R_seq b 0 q
      ‖b - A.toEuclideanLin xq‖ / ‖b‖ < (10 : ℝ) ^ (-8 : ℤ) ∧
        ‖xq - A⁻¹.toEuclideanLin b‖ ≤
          A.l2CondNumber * (10 : ℝ) ^ (-8 : ℤ) * ‖A⁻¹.toEuclideanLin b‖ := by
  by_cases h0 : η = 0
  · exact ⟨1, f3r_reaches_stopping_criterion hA hm₁ hm₂ hm₃ R_seq hη0 hη1 hinner hb
      (fun _ ↦ le_rfl) (fun hpos ↦ absurd h0 hpos.ne')⟩
  · refine ⟨⌊8 * Real.log 10 / (-Real.log η)⌋₊ + 1,
      f3r_reaches_stopping_criterion hA hm₁ hm₂ hm₃ R_seq hη0 hη1 hinner hb (fun h ↦ absurd h h0)
        (fun _ ↦ ?_)⟩
    exact_mod_cast Nat.lt_floor_add_one (8 * Real.log 10 / (-Real.log η))
end F3RSolverConvergence

end Papers.arxiv_2505_20719
