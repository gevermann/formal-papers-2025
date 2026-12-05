module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius Herb, Felix Fritzen, "Accelerating
   Conjugate Gradient Solvers for Homogenization Problems with Unitary Neural Operators",
   arXiv:2508.02681, https://arxiv.org/abs/2508.02681v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02681.FastTraining

/-!
# Three-Component Condensed Training, Second-Order Chain Rule, and Newton–Raphson Updates

Formalization of the three-component ($c = 3$) condensed UNO training loss, gradient, and
$6 \times 6$ block-diagonal Hessian (Appendix B.2), first- and second-order Fréchet chain rules,
exact Fréchet derivatives of the local Cholesky-like parametrizations `localParam1`/`2`/`3`,
condensed feature memory compression ratio, and the Algorithm 4 Newton–Raphson training step
(together with the sign discrepancy and its quadratic and weight-space counterexamples) from
Section 4.4 and Appendix B.2 of Julius Herb and Felix Fritzen, *Accelerating Conjugate Gradient
Solvers for Homogenization Problems with Unitary Neural Operators* (`arXiv:2508.02681v2`,
2026-02-04), under standard Lean axioms.

## Main declarations

* **Condensed features, loss, gradient, and Hessian ($c = 3$, Appendix B.2)**:
  `condensedAlpha3`, `condensedBeta3`, `condensedLoss3`, `condensedGrad3`, `condensedHess3`,
  `isSymm_condensedHess3`, `condensedGrad3_eq_hess_mulVec_sub`, `unoTrainLoss_c3_eq_condensedLoss3`,
  `unoTrainLoss_of_map_eq_condensedLoss3`, `unoTrainLoss_dft2D_eq_condensedLoss3`,
  `hasFDerivAt_condensedLoss3`, `hasFDerivAt_condensedGrad3`.
* **Chain rules, local parametrization derivatives, and memory compression**:
  `hasFDerivAt_comp_grad`, `hasFDerivAt_comp_hess`, `localParam1Deriv`, `localParam2Deriv`,
  `localParam3Deriv`, `hasFDerivAt_localParam1`, `hasFDerivAt_localParam2`,
  `hasFDerivAt_localParam3`, `condensedMemoryRatio`, `condensedMemoryRatio_eq`.
* **Algorithm 4 Newton–Raphson updates and sign discrepancy**:
  `newtonStepRepaired`, `newtonRunRepaired`, `newtonStepPaper`,
  `newtonStepRepaired_quadratic_exact`, `exists_alg4_newton_sign_counterexample`,
  `exists_alg4_unoTrainLoss_weight_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2508.02681v2`, 2026-02-04):
  * Section 4.4 (, lines 1757–1785,
    ): `hasFDerivAt_comp_grad` through
    `exists_alg4_unoTrainLoss_weight_counterexample`.
  * Appendix B.2: `condensedAlpha3` through
    `hasFDerivAt_condensedGrad3`.

## Formalization Notes

* **Newton–Raphson step sign in Algorithm 4 (`arXiv:2508.02681v2`, 2026-02-04,
  Section 4.4, , lines 1780–1781)**:
  Lines 6–7 of Algorithm 4 compute $\Delta\theta = H^{-1} g$ and update $\theta \gets \theta +
  \Delta\theta$ instead of $\Delta\theta = -H^{-1} g$ (equivalently $\theta \gets \theta -
  H^{-1} g$). Both on a strictly convex scalar quadratic (`exists_alg4_newton_sign_counterexample`)
  and on the nonlinear Cholesky-like UNO weight-space loss `unoTrainLoss` for SPD training data
  (`exists_alg4_unoTrainLoss_weight_counterexample`), the repaired Newton step strictly decreases
  the objective whereas Algorithm 4's update strictly increases it.
-/

public section

namespace Papers.arxiv_2508_02681

open scoped BigOperators InnerProductSpace Matrix

section LocalFDerivHelpers

private noncomputable def blockProjCLM {k : ℕ} {I : Type*} [Fintype I] (b : Fin k) :
    (Fin k × I → ℝ) →L[ℝ] (I → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i ↦ v (b, i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma blockProjCLM_apply {k : ℕ} {I : Type*} [Fintype I] (b : Fin k)
    (v : Fin k × I → ℝ) (i : I) : blockProjCLM b v i = v (b, i) := rfl

private lemma hasFDerivAt_dot_hadamardProd {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (a : ι → ℝ) {f g : E → ι → ℝ} {f' g' : ι → E →L[ℝ] ℝ} (x : E)
    (hf : ∀ i : ι, HasFDerivAt (fun z ↦ f z i) (f' i) x)
    (hg : ∀ i : ι, HasFDerivAt (fun z ↦ g z i) (g' i) x) :
    HasFDerivAt (fun z ↦ a ⬝ᵥ hadamardProd (f z) (g z))
      (∑ i : ι, (a i) • ((f x i) • g' i + (g x i) • f' i)) x := by
  refine (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
    ((hf i).mul (hg i)).const_mul (a i)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [dotProduct, hadamardProd_apply, Finset.sum_apply]

private lemma hasFDerivAt_blockCoord {k : ℕ} {I : Type*} (b : Fin k) (i : I)
    (v : Fin k × I → ℝ) :
    HasFDerivAt (fun z : Fin k × I → ℝ ↦ z (b, i))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k × I ↦ ℝ) (b, i)) v :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k × I ↦ ℝ) (b, i)).hasFDerivAt

private lemma hasFDerivAt_affine_mulVec_sub {m : Type*} [Fintype m]
    (H : Matrix m m ℝ) (b v : m → ℝ) :
    HasFDerivAt (fun z : m → ℝ ↦ H *ᵥ z - b) (mulVecCLM H) v :=
  ((mulVecCLM H).hasFDerivAt.sub_const b).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp)

private lemma hasFDerivAt_matrix_of_entries {E : Type*} (c : ℕ) [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → Matrix (Fin c) (Fin c) ℝ}
    {f' : E →L[ℝ] Matrix (Fin c) (Fin c) ℝ} {x : E}
    (h : ∀ a b : Fin c, HasFDerivAt (fun z ↦ f z a b)
      ((ContinuousLinearMap.proj b).comp ((ContinuousLinearMap.proj a).comp f')) x) :
    HasFDerivAt f f' x :=
  hasFDerivAt_pi.mpr fun a ↦ hasFDerivAt_pi.mpr fun b ↦ h a b

private lemma avg_sum_comm {N_s : ℕ} {I : Type*} [Fintype I] (f : Fin N_s → I → ℝ) :
    (N_s : ℝ)⁻¹ * ∑ j : Fin N_s, ∑ i : I, f j i =
      ∑ i : I, (N_s : ℝ)⁻¹ * ∑ j : Fin N_s, f j i := by
  rw [Finset.sum_comm, Finset.mul_sum]

end LocalFDerivHelpers

/-! ### Appendix B.2: Condensed Loss, Exact Gradient, and Exact Hessian ($c = 3$) -/

section SpecialCaseC3

/-- Precomputed features $(\alpha_1, \dots, \alpha_6)$ for $c = 3$. -/
noncomputable def condensedAlpha3 {N_s : ℕ} {I : Type*} (rHat : Fin N_s → Fin 3 × I → ℂ) :
    Fin 6 → I → ℝ :=
  ![fun i ↦ (N_s : ℝ)⁻¹ * ∑ j : Fin N_s, (star (rHat j (0, i)) * rHat j (0, i)).re,
    fun i ↦ (N_s : ℝ)⁻¹ * ∑ j : Fin N_s, (star (rHat j (1, i)) * rHat j (1, i)).re,
    fun i ↦ (N_s : ℝ)⁻¹ * ∑ j : Fin N_s,
      (star (rHat j (0, i)) * rHat j (1, i) + star (rHat j (1, i)) * rHat j (0, i)).re,
    fun i ↦ (N_s : ℝ)⁻¹ * ∑ j : Fin N_s, (star (rHat j (2, i)) * rHat j (2, i)).re,
    fun i ↦ (N_s : ℝ)⁻¹ * ∑ j : Fin N_s,
      (star (rHat j (1, i)) * rHat j (2, i) + star (rHat j (2, i)) * rHat j (1, i)).re,
    fun i ↦ (N_s : ℝ)⁻¹ * ∑ j : Fin N_s,
      (star (rHat j (0, i)) * rHat j (2, i) + star (rHat j (2, i)) * rHat j (0, i)).re]

/-- Precomputed features $(\beta_1, \dots, \beta_6)$ for $c = 3$. -/
noncomputable def condensedBeta3 {N_s : ℕ} {I : Type*}
    (rHat sHat : Fin N_s → Fin 3 × I → ℂ) : Fin 6 → I → ℝ :=
  ![fun i ↦ (2 / (N_s : ℝ)) * ∑ j : Fin N_s, (star (rHat j (0, i)) * sHat j (0, i)).re,
    fun i ↦ (2 / (N_s : ℝ)) * ∑ j : Fin N_s, (star (rHat j (1, i)) * sHat j (1, i)).re,
    fun i ↦ (2 / (N_s : ℝ)) * ∑ j : Fin N_s,
      (star (rHat j (0, i)) * sHat j (1, i) + star (rHat j (1, i)) * sHat j (0, i)).re,
    fun i ↦ (2 / (N_s : ℝ)) * ∑ j : Fin N_s, (star (rHat j (2, i)) * sHat j (2, i)).re,
    fun i ↦ (2 / (N_s : ℝ)) * ∑ j : Fin N_s,
      (star (rHat j (1, i)) * sHat j (2, i) + star (rHat j (2, i)) * sHat j (1, i)).re,
    fun i ↦ (2 / (N_s : ℝ)) * ∑ j : Fin N_s,
      (star (rHat j (0, i)) * sHat j (2, i) + star (rHat j (2, i)) * sHat j (0, i)).re]

/-- Condensed linear-complexity training loss for $c = 3$ on $v = (v_1, \dots, v_6) \in
\mathbb{R}^{6I}$. -/
noncomputable def condensedLoss3 {I : Type*} [Fintype I]
    (α₁ α₂ α₃ α₄ α₅ α₆ β₁ β₂ β₃ β₄ β₅ β₆ : I → ℝ) (δ : ℝ) (v : Fin 6 × I → ℝ) : ℝ :=
  let v₁ : I → ℝ := fun i ↦ v (0, i)
  let v₂ : I → ℝ := fun i ↦ v (1, i)
  let v₃ : I → ℝ := fun i ↦ v (2, i)
  let v₄ : I → ℝ := fun i ↦ v (3, i)
  let v₅ : I → ℝ := fun i ↦ v (4, i)
  let v₆ : I → ℝ := fun i ↦ v (5, i)
  α₁ ⬝ᵥ (hadamardProd v₁ v₁ + hadamardProd v₃ v₃ + hadamardProd v₆ v₆) +
    α₂ ⬝ᵥ (hadamardProd v₂ v₂ + hadamardProd v₃ v₃ + hadamardProd v₅ v₅) +
    α₃ ⬝ᵥ (hadamardProd v₁ v₃ + hadamardProd v₂ v₃ + hadamardProd v₅ v₆) +
    α₄ ⬝ᵥ (hadamardProd v₄ v₄ + hadamardProd v₅ v₅ + hadamardProd v₆ v₆) +
    α₅ ⬝ᵥ (hadamardProd v₂ v₅ + hadamardProd v₃ v₆ + hadamardProd v₄ v₅) +
    α₆ ⬝ᵥ (hadamardProd v₁ v₆ + hadamardProd v₃ v₅ + hadamardProd v₄ v₆) -
    β₁ ⬝ᵥ v₁ - β₂ ⬝ᵥ v₂ - β₃ ⬝ᵥ v₃ - β₄ ⬝ᵥ v₄ - β₅ ⬝ᵥ v₅ - β₆ ⬝ᵥ v₆ + δ

/-- Six-block condensed gradient $\nabla_v \mathcal{L} \in \mathbb{R}^{6I}$ for $c = 3$. -/
def condensedGrad3 {I : Type*}
    (α₁ α₂ α₃ α₄ α₅ α₆ β₁ β₂ β₃ β₄ β₅ β₆ : I → ℝ) (v : Fin 6 × I → ℝ) : Fin 6 × I → ℝ :=
  fun ⟨b, i⟩ ↦
    let v₁ : I → ℝ := fun k ↦ v (0, k)
    let v₂ : I → ℝ := fun k ↦ v (1, k)
    let v₃ : I → ℝ := fun k ↦ v (2, k)
    let v₄ : I → ℝ := fun k ↦ v (3, k)
    let v₅ : I → ℝ := fun k ↦ v (4, k)
    let v₆ : I → ℝ := fun k ↦ v (5, k)
    ![(2 : ℝ) • hadamardProd α₁ v₁ + hadamardProd α₃ v₃ + hadamardProd α₆ v₆ - β₁,
      (2 : ℝ) • hadamardProd α₂ v₂ + hadamardProd α₃ v₃ + hadamardProd α₅ v₅ - β₂,
      (2 : ℝ) • hadamardProd α₁ v₃ + (2 : ℝ) • hadamardProd α₂ v₃ +
        hadamardProd α₃ (v₁ + v₂) + hadamardProd α₅ v₆ + hadamardProd α₆ v₅ - β₃,
      (2 : ℝ) • hadamardProd α₄ v₄ + hadamardProd α₅ v₅ + hadamardProd α₆ v₆ - β₄,
      (2 : ℝ) • hadamardProd α₂ v₅ + hadamardProd α₃ v₆ + (2 : ℝ) • hadamardProd α₄ v₅ +
        hadamardProd α₅ (v₂ + v₄) + hadamardProd α₆ v₃ - β₅,
      (2 : ℝ) • hadamardProd α₁ v₆ + hadamardProd α₃ v₅ + (2 : ℝ) • hadamardProd α₄ v₆ +
        hadamardProd α₅ v₃ + hadamardProd α₆ (v₁ + v₄) - β₆] b i

/-- $6 \times 6$ block-diagonal condensed Hessian $\nabla_v^2 \mathcal{L} \in
\mathbb{R}^{6I \times 6I}$ for $c = 3$. -/
def condensedHess3 {I : Type*} [DecidableEq I] (α₁ α₂ α₃ α₄ α₅ α₆ : I → ℝ) :
    Matrix (Fin 6 × I) (Fin 6 × I) ℝ :=
  unoSparseMatrix fun i ↦
    Matrix.of ![
      ![2 * α₁ i, 0, α₃ i, 0, 0, α₆ i],
      ![0, 2 * α₂ i, α₃ i, 0, α₅ i, 0],
      ![α₃ i, α₃ i, 2 * (α₁ i + α₂ i), 0, α₆ i, α₅ i],
      ![0, 0, 0, 2 * α₄ i, α₅ i, α₆ i],
      ![0, α₅ i, α₆ i, α₅ i, 2 * (α₂ i + α₄ i), α₃ i],
      ![α₆ i, 0, α₅ i, α₆ i, α₃ i, 2 * (α₁ i + α₄ i)]]

/-- Symmetry of `condensedHess3`. -/
theorem isSymm_condensedHess3 {I : Type*} [DecidableEq I] (α₁ α₂ α₃ α₄ α₅ α₆ : I → ℝ) :
    (condensedHess3 α₁ α₂ α₃ α₄ α₅ α₆).IsSymm := by
  rw [condensedHess3, isSymm_unoSparseMatrix_iff]
  intro i; ext a b; fin_cases a <;> fin_cases b <;> rfl

/-- Affine representation of `condensedGrad3` via `condensedHess3`. -/
theorem condensedGrad3_eq_hess_mulVec_sub {I : Type*} [Fintype I] [DecidableEq I]
    (α₁ α₂ α₃ α₄ α₅ α₆ β₁ β₂ β₃ β₄ β₅ β₆ : I → ℝ) (v : Fin 6 × I → ℝ) :
    condensedGrad3 α₁ α₂ α₃ α₄ α₅ α₆ β₁ β₂ β₃ β₄ β₅ β₆ v =
      condensedHess3 α₁ α₂ α₃ α₄ α₅ α₆ *ᵥ v - fun ⟨b, i⟩ ↦ ![β₁, β₂, β₃, β₄, β₅, β₆] b i := by
  ext ⟨b, i⟩
  simp only [condensedHess3, condensedGrad3, Pi.sub_apply, Matrix.mulVec, dotProduct,
    unoSparseMatrix_apply, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Fin.sum_univ_six, Matrix.of_apply]
  fin_cases b <;> simp <;> ring

/-- Exact equivalence between unitary $c = 3$ UNO training loss and `condensedLoss3`. -/
theorem unoTrainLoss_c3_eq_condensedLoss3 {N_s : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {T : Matrix (Fin 3 × I) (Fin 3 × I) ℂ} (hT : T ∈ Matrix.unitaryGroup (Fin 3 × I) ℂ)
    (r s : Fin N_s → Fin 3 × I → ℝ) (v : Fin 6 × I → ℝ) :
    let rHat : Fin N_s → Fin 3 × I → ℂ := fun j ↦ T *ᵥ (fun p ↦ (r j p : ℂ))
    let sHat : Fin N_s → Fin 3 × I → ℂ := fun j ↦ T *ᵥ (fun p ↦ (s j p : ℂ))
    let Q := unoSparseMatrix3 (fun i ↦ v (0, i)) (fun i ↦ v (1, i)) (fun i ↦ v (2, i))
      (fun i ↦ v (3, i)) (fun i ↦ v (4, i)) (fun i ↦ v (5, i))
    let Qℂ : Matrix (Fin 3 × I) (Fin 3 × I) ℂ := Q.map Complex.ofReal
    (N_s : ℝ)⁻¹ * ∑ j : Fin N_s,
      ‖WithLp.toLp 2 ((Tᴴ * Qℂ * T) *ᵥ (fun p ↦ (r j p : ℂ)) - fun p ↦ (s j p : ℂ))‖ ^ 2 =
      condensedLoss3 (condensedAlpha3 rHat 0) (condensedAlpha3 rHat 1) (condensedAlpha3 rHat 2)
        (condensedAlpha3 rHat 3) (condensedAlpha3 rHat 4) (condensedAlpha3 rHat 5)
        (condensedBeta3 rHat sHat 0) (condensedBeta3 rHat sHat 1) (condensedBeta3 rHat sHat 2)
        (condensedBeta3 rHat sHat 3) (condensedBeta3 rHat sHat 4) (condensedBeta3 rHat sHat 5)
        (condensedDelta s) v := by
  intro rHat sHat Q Qℂ
  let Φ₃ : I → Matrix (Fin 3) (Fin 3) ℝ := fun k ↦
    Matrix.of ![![v (0, k), v (2, k), v (5, k)],
      ![v (2, k), v (1, k), v (4, k)], ![v (5, k), v (4, k), v (3, k)]]
  have hQ : Q = unoSparseMatrix Φ₃ := unoSparseMatrix3_def _ _ _ _ _ _
  have hQsymm : Q.IsSymm := by
    rw [hQ, isSymm_unoSparseMatrix_iff]
    intro i; ext a b; fin_cases a <;> fin_cases b <;> rfl
  have hQ0 : ∀ (z : Fin 3 × I → ℂ) (i : I), (Qℂ *ᵥ z) (0, i) =
      (v (0, i) : ℂ) * z (0, i) + (v (2, i) : ℂ) * z (1, i) + (v (5, i) : ℂ) * z (2, i) :=
    fun z i ↦ by
      simpa [Qℂ, hQ, Φ₃, Fin.sum_univ_three] using unoSparseMatrix_complex_mulVec Φ₃ z 0 i
  have hQ1 : ∀ (z : Fin 3 × I → ℂ) (i : I), (Qℂ *ᵥ z) (1, i) =
      (v (2, i) : ℂ) * z (0, i) + (v (1, i) : ℂ) * z (1, i) + (v (4, i) : ℂ) * z (2, i) :=
    fun z i ↦ by
      simpa [Qℂ, hQ, Φ₃, Fin.sum_univ_three] using unoSparseMatrix_complex_mulVec Φ₃ z 1 i
  have hQ2 : ∀ (z : Fin 3 × I → ℂ) (i : I), (Qℂ *ᵥ z) (2, i) =
      (v (5, i) : ℂ) * z (0, i) + (v (4, i) : ℂ) * z (1, i) + (v (3, i) : ℂ) * z (2, i) :=
    fun z i ↦ by
      simpa [Qℂ, hQ, Φ₃, Fin.sum_univ_three] using unoSparseMatrix_complex_mulVec Φ₃ z 2 i
  have hsample : ∀ j : Fin N_s,
      ‖WithLp.toLp 2 ((Tᴴ * Qℂ * T) *ᵥ (fun p ↦ (r j p : ℂ)) - fun p ↦ (s j p : ℂ))‖ ^ 2 =
        ∑ i : I, ((star (rHat j (0, i)) * rHat j (0, i)).re *
            (v (0, i) * v (0, i) + v (2, i) * v (2, i) + v (5, i) * v (5, i)) +
          (star (rHat j (1, i)) * rHat j (1, i)).re *
            (v (1, i) * v (1, i) + v (2, i) * v (2, i) + v (4, i) * v (4, i)) +
          (star (rHat j (0, i)) * rHat j (1, i) + star (rHat j (1, i)) * rHat j (0, i)).re *
            (v (0, i) * v (2, i) + v (1, i) * v (2, i) + v (4, i) * v (5, i)) +
          (star (rHat j (2, i)) * rHat j (2, i)).re *
            (v (3, i) * v (3, i) + v (4, i) * v (4, i) + v (5, i) * v (5, i)) +
          (star (rHat j (1, i)) * rHat j (2, i) + star (rHat j (2, i)) * rHat j (1, i)).re *
            (v (1, i) * v (4, i) + v (2, i) * v (5, i) + v (3, i) * v (4, i)) +
          (star (rHat j (0, i)) * rHat j (2, i) + star (rHat j (2, i)) * rHat j (0, i)).re *
            (v (0, i) * v (5, i) + v (2, i) * v (4, i) + v (3, i) * v (5, i)) -
          2 * (star (rHat j (0, i)) * sHat j (0, i)).re * v (0, i) -
          2 * (star (rHat j (1, i)) * sHat j (1, i)).re * v (1, i) -
          2 * (star (rHat j (0, i)) * sHat j (1, i) +
            star (rHat j (1, i)) * sHat j (0, i)).re * v (2, i) -
          2 * (star (rHat j (2, i)) * sHat j (2, i)).re * v (3, i) -
          2 * (star (rHat j (1, i)) * sHat j (2, i) +
            star (rHat j (2, i)) * sHat j (1, i)).re * v (4, i) -
          2 * (star (rHat j (0, i)) * sHat j (2, i) +
            star (rHat j (2, i)) * sHat j (0, i)).re * v (5, i)) +
          ‖WithLp.toLp 2 (s j)‖ ^ 2 := by
    intro j
    have ht1 : (star (rHat j) ⬝ᵥ (Qℂ *ᵥ (Qℂ *ᵥ rHat j))).re =
        ∑ i : I, ((star (rHat j (0, i)) * rHat j (0, i)).re *
            (v (0, i) * v (0, i) + v (2, i) * v (2, i) + v (5, i) * v (5, i)) +
          (star (rHat j (1, i)) * rHat j (1, i)).re *
            (v (1, i) * v (1, i) + v (2, i) * v (2, i) + v (4, i) * v (4, i)) +
          (star (rHat j (0, i)) * rHat j (1, i) + star (rHat j (1, i)) * rHat j (0, i)).re *
            (v (0, i) * v (2, i) + v (1, i) * v (2, i) + v (4, i) * v (5, i)) +
          (star (rHat j (2, i)) * rHat j (2, i)).re *
            (v (3, i) * v (3, i) + v (4, i) * v (4, i) + v (5, i) * v (5, i)) +
          (star (rHat j (1, i)) * rHat j (2, i) + star (rHat j (2, i)) * rHat j (1, i)).re *
            (v (1, i) * v (4, i) + v (2, i) * v (5, i) + v (3, i) * v (4, i)) +
          (star (rHat j (0, i)) * rHat j (2, i) + star (rHat j (2, i)) * rHat j (0, i)).re *
            (v (0, i) * v (5, i) + v (2, i) * v (4, i) + v (3, i) * v (5, i))) := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Pi.star_apply,
        hQ0, hQ1, hQ2]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrew :
          star (rHat j (0, i)) * ((v (0, i) : ℂ) * ((v (0, i) : ℂ) * rHat j (0, i) +
            (v (2, i) : ℂ) * rHat j (1, i) + (v (5, i) : ℂ) * rHat j (2, i)) +
            (v (2, i) : ℂ) * ((v (2, i) : ℂ) * rHat j (0, i) +
            (v (1, i) : ℂ) * rHat j (1, i) + (v (4, i) : ℂ) * rHat j (2, i)) +
            (v (5, i) : ℂ) * ((v (5, i) : ℂ) * rHat j (0, i) +
            (v (4, i) : ℂ) * rHat j (1, i) + (v (3, i) : ℂ) * rHat j (2, i))) +
          star (rHat j (1, i)) * ((v (2, i) : ℂ) * ((v (0, i) : ℂ) * rHat j (0, i) +
            (v (2, i) : ℂ) * rHat j (1, i) + (v (5, i) : ℂ) * rHat j (2, i)) +
            (v (1, i) : ℂ) * ((v (2, i) : ℂ) * rHat j (0, i) +
            (v (1, i) : ℂ) * rHat j (1, i) + (v (4, i) : ℂ) * rHat j (2, i)) +
            (v (4, i) : ℂ) * ((v (5, i) : ℂ) * rHat j (0, i) +
            (v (4, i) : ℂ) * rHat j (1, i) + (v (3, i) : ℂ) * rHat j (2, i))) +
          star (rHat j (2, i)) * ((v (5, i) : ℂ) * ((v (0, i) : ℂ) * rHat j (0, i) +
            (v (2, i) : ℂ) * rHat j (1, i) + (v (5, i) : ℂ) * rHat j (2, i)) +
            (v (4, i) : ℂ) * ((v (2, i) : ℂ) * rHat j (0, i) +
            (v (1, i) : ℂ) * rHat j (1, i) + (v (4, i) : ℂ) * rHat j (2, i)) +
            (v (3, i) : ℂ) * ((v (5, i) : ℂ) * rHat j (0, i) +
            (v (4, i) : ℂ) * rHat j (1, i) + (v (3, i) : ℂ) * rHat j (2, i))) =
          (star (rHat j (0, i)) * rHat j (0, i)) *
            ((v (0, i) * v (0, i) + v (2, i) * v (2, i) + v (5, i) * v (5, i) : ℝ) : ℂ) +
          (star (rHat j (1, i)) * rHat j (1, i)) *
            ((v (1, i) * v (1, i) + v (2, i) * v (2, i) + v (4, i) * v (4, i) : ℝ) : ℂ) +
          (star (rHat j (0, i)) * rHat j (1, i) + star (rHat j (1, i)) * rHat j (0, i)) *
            ((v (0, i) * v (2, i) + v (1, i) * v (2, i) + v (4, i) * v (5, i) : ℝ) : ℂ) +
          (star (rHat j (2, i)) * rHat j (2, i)) *
            ((v (3, i) * v (3, i) + v (4, i) * v (4, i) + v (5, i) * v (5, i) : ℝ) : ℂ) +
          (star (rHat j (1, i)) * rHat j (2, i) + star (rHat j (2, i)) * rHat j (1, i)) *
            ((v (1, i) * v (4, i) + v (2, i) * v (5, i) + v (3, i) * v (4, i) : ℝ) : ℂ) +
          (star (rHat j (0, i)) * rHat j (2, i) + star (rHat j (2, i)) * rHat j (0, i)) *
            ((v (0, i) * v (5, i) + v (2, i) * v (4, i) + v (3, i) * v (5, i) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hrew]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have ht2 : (star (rHat j) ⬝ᵥ (Qℂ *ᵥ sHat j)).re =
        ∑ i : I, ((star (rHat j (0, i)) * sHat j (0, i)).re * v (0, i) +
          (star (rHat j (1, i)) * sHat j (1, i)).re * v (1, i) +
          (star (rHat j (0, i)) * sHat j (1, i) +
            star (rHat j (1, i)) * sHat j (0, i)).re * v (2, i) +
          (star (rHat j (2, i)) * sHat j (2, i)).re * v (3, i) +
          (star (rHat j (1, i)) * sHat j (2, i) +
            star (rHat j (2, i)) * sHat j (1, i)).re * v (4, i) +
          (star (rHat j (0, i)) * sHat j (2, i) +
            star (rHat j (2, i)) * sHat j (0, i)).re * v (5, i)) := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Pi.star_apply,
        hQ0, hQ1, hQ2]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrew :
          star (rHat j (0, i)) * ((v (0, i) : ℂ) * sHat j (0, i) +
            (v (2, i) : ℂ) * sHat j (1, i) + (v (5, i) : ℂ) * sHat j (2, i)) +
          star (rHat j (1, i)) * ((v (2, i) : ℂ) * sHat j (0, i) +
            (v (1, i) : ℂ) * sHat j (1, i) + (v (4, i) : ℂ) * sHat j (2, i)) +
          star (rHat j (2, i)) * ((v (5, i) : ℂ) * sHat j (0, i) +
            (v (4, i) : ℂ) * sHat j (1, i) + (v (3, i) : ℂ) * sHat j (2, i)) =
          (star (rHat j (0, i)) * sHat j (0, i)) * (v (0, i) : ℂ) +
          (star (rHat j (1, i)) * sHat j (1, i)) * (v (1, i) : ℂ) +
          (star (rHat j (0, i)) * sHat j (1, i) + star (rHat j (1, i)) * sHat j (0, i)) *
            (v (2, i) : ℂ) +
          (star (rHat j (2, i)) * sHat j (2, i)) * (v (3, i) : ℂ) +
          (star (rHat j (1, i)) * sHat j (2, i) + star (rHat j (2, i)) * sHat j (1, i)) *
            (v (4, i) : ℂ) +
          (star (rHat j (0, i)) * sHat j (2, i) + star (rHat j (2, i)) * sHat j (0, i)) *
            (v (5, i) : ℂ) := by ring
      rw [hrew]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hmse := mseSampleLoss_unoPrecond_re hT hQsymm (r j) (s j)
    dsimp only at hmse
    rw [hmse, ht1, ht2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hA : condensedAlpha3 rHat 0 =
      (fun i ↦ (N_s : ℝ)⁻¹ * ∑ j, (star (rHat j (0, i)) * rHat j (0, i)).re) ∧
      condensedAlpha3 rHat 1 =
      (fun i ↦ (N_s : ℝ)⁻¹ * ∑ j, (star (rHat j (1, i)) * rHat j (1, i)).re) ∧
      condensedAlpha3 rHat 2 = (fun i ↦ (N_s : ℝ)⁻¹ * ∑ j,
        (star (rHat j (0, i)) * rHat j (1, i) + star (rHat j (1, i)) * rHat j (0, i)).re) ∧
      condensedAlpha3 rHat 3 =
      (fun i ↦ (N_s : ℝ)⁻¹ * ∑ j, (star (rHat j (2, i)) * rHat j (2, i)).re) ∧
      condensedAlpha3 rHat 4 = (fun i ↦ (N_s : ℝ)⁻¹ * ∑ j,
        (star (rHat j (1, i)) * rHat j (2, i) + star (rHat j (2, i)) * rHat j (1, i)).re) ∧
      condensedAlpha3 rHat 5 = (fun i ↦ (N_s : ℝ)⁻¹ * ∑ j,
        (star (rHat j (0, i)) * rHat j (2, i) + star (rHat j (2, i)) * rHat j (0, i)).re) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hB : condensedBeta3 rHat sHat 0 =
      (fun i ↦ (2 / (N_s : ℝ)) * ∑ j, (star (rHat j (0, i)) * sHat j (0, i)).re) ∧
      condensedBeta3 rHat sHat 1 =
      (fun i ↦ (2 / (N_s : ℝ)) * ∑ j, (star (rHat j (1, i)) * sHat j (1, i)).re) ∧
      condensedBeta3 rHat sHat 2 = (fun i ↦ (2 / (N_s : ℝ)) * ∑ j,
        (star (rHat j (0, i)) * sHat j (1, i) + star (rHat j (1, i)) * sHat j (0, i)).re) ∧
      condensedBeta3 rHat sHat 3 =
      (fun i ↦ (2 / (N_s : ℝ)) * ∑ j, (star (rHat j (2, i)) * sHat j (2, i)).re) ∧
      condensedBeta3 rHat sHat 4 = (fun i ↦ (2 / (N_s : ℝ)) * ∑ j,
        (star (rHat j (1, i)) * sHat j (2, i) + star (rHat j (2, i)) * sHat j (1, i)).re) ∧
      condensedBeta3 rHat sHat 5 = (fun i ↦ (2 / (N_s : ℝ)) * ∑ j,
        (star (rHat j (0, i)) * sHat j (2, i) + star (rHat j (2, i)) * sHat j (0, i)).re) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2,
    hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2]
  simp_rw [hsample, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
  simp_rw [avg_sum_comm]
  simp only [condensedLoss3, condensedDelta_apply, dotProduct, hadamardProd_apply, Pi.add_apply,
    div_eq_mul_inv, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_add, mul_assoc, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Direct bridge from real `unoTrainLoss P r s` ($c = 3$) to `condensedLoss3` whenever `P`
realizes $T^{\mathrm{H}} Q T$ on real vectors. -/
theorem unoTrainLoss_of_map_eq_condensedLoss3 {N_s : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {T : Matrix (Fin 3 × I) (Fin 3 × I) ℂ} (hT : T ∈ Matrix.unitaryGroup (Fin 3 × I) ℂ)
    {P : Matrix (Fin 3 × I) (Fin 3 × I) ℝ} (v : Fin 6 × I → ℝ)
    (hP : P.map Complex.ofReal = Tᴴ * (unoSparseMatrix3 (fun i ↦ v (0, i)) (fun i ↦ v (1, i))
      (fun i ↦ v (2, i)) (fun i ↦ v (3, i)) (fun i ↦ v (4, i))
      (fun i ↦ v (5, i))).map Complex.ofReal * T)
    (r s : Fin N_s → Fin 3 × I → ℝ) :
    let rHat : Fin N_s → Fin 3 × I → ℂ := fun j ↦ T *ᵥ (fun p ↦ (r j p : ℂ))
    let sHat : Fin N_s → Fin 3 × I → ℂ := fun j ↦ T *ᵥ (fun p ↦ (s j p : ℂ))
    unoTrainLoss P r s =
      condensedLoss3 (condensedAlpha3 rHat 0) (condensedAlpha3 rHat 1) (condensedAlpha3 rHat 2)
        (condensedAlpha3 rHat 3) (condensedAlpha3 rHat 4) (condensedAlpha3 rHat 5)
        (condensedBeta3 rHat sHat 0) (condensedBeta3 rHat sHat 1) (condensedBeta3 rHat sHat 2)
        (condensedBeta3 rHat sHat 3) (condensedBeta3 rHat sHat 4) (condensedBeta3 rHat sHat 5)
        (condensedDelta s) v :=
  (unoTrainLoss_eq_complex_avg_of_map_eq hP r s).trans (unoTrainLoss_c3_eq_condensedLoss3 hT r s v)

/-- Periodic 2D DFT specialization of `unoTrainLoss_of_map_eq_condensedLoss3` ($c = 3$): under
negation symmetry $v(b, (-\xi_1, -\xi_2)) = v(b, (\xi_1, \xi_2))$, `unoTrainLoss` on
`unoPrecondFromComplex (unoTransformDFT2D 3 nr nc)` equals `condensedLoss3`. -/
theorem unoTrainLoss_dft2D_eq_condensedLoss3 {N_s nr nc : ℕ} [NeZero nr] [NeZero nc]
    {v : Fin 6 × (Fin nr × Fin nc) → ℝ}
    (hv : ∀ (b : Fin 6) (ξ : Fin nr × Fin nc), v (b, (-ξ.1, -ξ.2)) = v (b, ξ))
    (r s : Fin N_s → Fin 3 × (Fin nr × Fin nc) → ℝ) :
    let T := unoTransformDFT2D 3 nr nc
    let Φ : Fin nr × Fin nc → Matrix (Fin 3) (Fin 3) ℝ := fun ξ ↦ Matrix.of
      ![![v (0, ξ), v (2, ξ), v (5, ξ)],
        ![v (2, ξ), v (1, ξ), v (4, ξ)],
        ![v (5, ξ), v (4, ξ), v (3, ξ)]]
    let rHat : Fin N_s → Fin 3 × (Fin nr × Fin nc) → ℂ := fun j ↦ T *ᵥ fun p ↦ (r j p : ℂ)
    let sHat : Fin N_s → Fin 3 × (Fin nr × Fin nc) → ℂ := fun j ↦ T *ᵥ fun p ↦ (s j p : ℂ)
    unoTrainLoss (unoPrecondFromComplex T Φ) r s =
      condensedLoss3 (condensedAlpha3 rHat 0) (condensedAlpha3 rHat 1) (condensedAlpha3 rHat 2)
        (condensedAlpha3 rHat 3) (condensedAlpha3 rHat 4) (condensedAlpha3 rHat 5)
        (condensedBeta3 rHat sHat 0) (condensedBeta3 rHat sHat 1) (condensedBeta3 rHat sHat 2)
        (condensedBeta3 rHat sHat 3) (condensedBeta3 rHat sHat 4) (condensedBeta3 rHat sHat 5)
        (condensedDelta s) v := by
  refine unoTrainLoss_of_map_eq_condensedLoss3 (unoTransformDFT2D_mem_unitaryGroup 3 nr nc) v ?_ r s
  rw [unoSparseMatrix3_def, ← unoPrecondComplex_def]
  exact map_ofReal_unoPrecondFromComplex_dft2D fun ξ ↦ by
    ext a b; fin_cases a <;> fin_cases b <;> simp [hv _ ξ]

/-- Exact first-order Fréchet derivative of `condensedLoss3` with gradient `condensedGrad3`. -/
theorem hasFDerivAt_condensedLoss3 {I : Type*} [Fintype I]
    (α₁ α₂ α₃ α₄ α₅ α₆ β₁ β₂ β₃ β₄ β₅ β₆ : I → ℝ) (δ : ℝ) (v : Fin 6 × I → ℝ) :
    HasFDerivAt (condensedLoss3 α₁ α₂ α₃ α₄ α₅ α₆ β₁ β₂ β₃ β₄ β₅ β₆ δ)
      (dotCLM (condensedGrad3 α₁ α₂ α₃ α₄ α₅ α₆ β₁ β₂ β₃ β₄ β₅ β₆ v)) v := by
  have hc (b : Fin 6) (i : I) := hasFDerivAt_blockCoord b i v
  have hb (b : Fin 6) (β : I → ℝ) :
      HasFDerivAt (fun z : Fin 6 × I → ℝ ↦ β ⬝ᵥ fun i ↦ z (b, i))
        (dotCLM β ∘L blockProjCLM b) v :=
    ((dotCLM β).hasFDerivAt.comp v (blockProjCLM b).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Function.comp_apply, dotCLM_apply]; rfl)
  have htot := ((((((((((hasFDerivAt_dot_hadamardProd α₁ v (hc 0) (hc 0)).add
    (hasFDerivAt_dot_hadamardProd α₁ v (hc 2) (hc 2))).add
    (hasFDerivAt_dot_hadamardProd α₁ v (hc 5) (hc 5))).add
    (((hasFDerivAt_dot_hadamardProd α₂ v (hc 1) (hc 1)).add
      (hasFDerivAt_dot_hadamardProd α₂ v (hc 2) (hc 2))).add
      (hasFDerivAt_dot_hadamardProd α₂ v (hc 4) (hc 4)))).add
    (((hasFDerivAt_dot_hadamardProd α₃ v (hc 0) (hc 2)).add
      (hasFDerivAt_dot_hadamardProd α₃ v (hc 1) (hc 2))).add
      (hasFDerivAt_dot_hadamardProd α₃ v (hc 4) (hc 5)))).add
    (((hasFDerivAt_dot_hadamardProd α₄ v (hc 3) (hc 3)).add
      (hasFDerivAt_dot_hadamardProd α₄ v (hc 4) (hc 4))).add
      (hasFDerivAt_dot_hadamardProd α₄ v (hc 5) (hc 5)))).add
    (((hasFDerivAt_dot_hadamardProd α₅ v (hc 1) (hc 4)).add
      (hasFDerivAt_dot_hadamardProd α₅ v (hc 2) (hc 5))).add
      (hasFDerivAt_dot_hadamardProd α₅ v (hc 3) (hc 4)))).add
    (((hasFDerivAt_dot_hadamardProd α₆ v (hc 0) (hc 5)).add
      (hasFDerivAt_dot_hadamardProd α₆ v (hc 2) (hc 4))).add
      (hasFDerivAt_dot_hadamardProd α₆ v (hc 3) (hc 5)))).sub
    (hb 0 β₁)).sub (hb 1 β₂)).sub (hb 2 β₃)
  have htot' := (((htot.sub (hb 3 β₄)).sub (hb 4 β₅)).sub (hb 5 β₆)).add_const δ
  have hg : ∀ i : I,
      condensedGrad3 α₁ α₂ α₃ α₄ α₅ α₆ β₁ β₂ β₃ β₄ β₅ β₆ v (0, i) =
        2 * α₁ i * v (0, i) + α₃ i * v (2, i) + α₆ i * v (5, i) - β₁ i ∧
      condensedGrad3 α₁ α₂ α₃ α₄ α₅ α₆ β₁ β₂ β₃ β₄ β₅ β₆ v (1, i) =
        2 * α₂ i * v (1, i) + α₃ i * v (2, i) + α₅ i * v (4, i) - β₂ i ∧
      condensedGrad3 α₁ α₂ α₃ α₄ α₅ α₆ β₁ β₂ β₃ β₄ β₅ β₆ v (2, i) =
        2 * α₁ i * v (2, i) + 2 * α₂ i * v (2, i) + α₃ i * (v (0, i) + v (1, i)) +
          α₅ i * v (5, i) + α₆ i * v (4, i) - β₃ i ∧
      condensedGrad3 α₁ α₂ α₃ α₄ α₅ α₆ β₁ β₂ β₃ β₄ β₅ β₆ v (3, i) =
        2 * α₄ i * v (3, i) + α₅ i * v (4, i) + α₆ i * v (5, i) - β₄ i ∧
      condensedGrad3 α₁ α₂ α₃ α₄ α₅ α₆ β₁ β₂ β₃ β₄ β₅ β₆ v (4, i) =
        2 * α₂ i * v (4, i) + α₃ i * v (5, i) + 2 * α₄ i * v (4, i) +
          α₅ i * (v (1, i) + v (3, i)) + α₆ i * v (2, i) - β₅ i ∧
      condensedGrad3 α₁ α₂ α₃ α₄ α₅ α₆ β₁ β₂ β₃ β₄ β₅ β₆ v (5, i) =
        2 * α₁ i * v (5, i) + α₃ i * v (4, i) + 2 * α₄ i * v (5, i) +
          α₅ i * v (2, i) + α₆ i * (v (0, i) + v (3, i)) - β₆ i := fun i ↦ by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [condensedGrad3] <;> ring
  convert htot' using 1
  · ext z; simp only [condensedLoss3, dotProduct_add, Pi.add_apply, Pi.sub_apply]
  · ext dv; simp only [add_apply, sub_apply, sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, dotCLM_apply,
      blockProjCLM_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_six, (hg _).1,
      (hg _).2.1, (hg _).2.2.1, (hg _).2.2.2.1, (hg _).2.2.2.2.1, (hg _).2.2.2.2.2,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [smul_eq_mul]; ring

/-- Exact second-order Fréchet derivative of `condensedLoss3` (`HasFDerivAt` of `condensedGrad3`)
with $6 \times 6$ block-diagonal Hessian `condensedHess3`. -/
theorem hasFDerivAt_condensedGrad3 {I : Type*} [Fintype I] [DecidableEq I]
    (α₁ α₂ α₃ α₄ α₅ α₆ β₁ β₂ β₃ β₄ β₅ β₆ : I → ℝ) (v : Fin 6 × I → ℝ) :
    HasFDerivAt (condensedGrad3 α₁ α₂ α₃ α₄ α₅ α₆ β₁ β₂ β₃ β₄ β₅ β₆)
      (mulVecCLM (condensedHess3 α₁ α₂ α₃ α₄ α₅ α₆)) v := by
  rw [show condensedGrad3 α₁ α₂ α₃ α₄ α₅ α₆ β₁ β₂ β₃ β₄ β₅ β₆ =
      fun z ↦ condensedHess3 α₁ α₂ α₃ α₄ α₅ α₆ *ᵥ z -
        fun ⟨b, i⟩ ↦ ![β₁, β₂, β₃, β₄, β₅, β₆] b i from
    funext (condensedGrad3_eq_hess_mulVec_sub α₁ α₂ α₃ α₄ α₅ α₆ β₁ β₂ β₃ β₄ β₅ β₆)]
  exact hasFDerivAt_affine_mulVec_sub (condensedHess3 α₁ α₂ α₃ α₄ α₅ α₆) _ v

end SpecialCaseC3

/-! ### Second-Order Chain Rule, Local Parametrization Derivatives, and Memory Compression -/

section ChainRuleAndCompression

private lemma hasFDerivAt_congr_entry {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {f' g' : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f f' x) (hfg : ∀ z, g z = f z) (hf' : f' = g') : HasFDerivAt g g' x :=
  (h.congr_of_eventuallyEq (Filter.Eventually.of_forall hfg)).congr_fderiv hf'

private lemma proj_proj_comp_apply {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →L[ℝ] Matrix m n ℝ) (a : m) (b : n) (dθ : E) :
    ((ContinuousLinearMap.proj b).comp ((ContinuousLinearMap.proj a).comp f)) dθ =
      f dθ a b := rfl

/-- First-order Fréchet chain rule for the composite loss $\mathcal{L}(\Psi(\theta))$. -/
theorem hasFDerivAt_comp_grad {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {L : V → ℝ} {Ψ : W → V}
    {L' : V →L[ℝ] ℝ} {Ψ' : W →L[ℝ] V} {θ : W}
    (hL : HasFDerivAt L L' (Ψ θ)) (hΨ : HasFDerivAt Ψ Ψ' θ) :
    HasFDerivAt (L ∘ Ψ) (L'.comp Ψ') θ := hL.comp θ hΨ

/-- Second-order Fréchet chain rule for $\theta \mapsto \mathrm{D}\mathcal{L}(\Psi(\theta)) \circ
\mathrm{D}\Psi(\theta)$. -/
theorem hasFDerivAt_comp_hess {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L' : V → (V →L[ℝ] ℝ)} {L'' : V →L[ℝ] (V →L[ℝ] ℝ)}
    {Ψ : W → V} {Ψ' : W → (W →L[ℝ] V)} {Ψ'' : W →L[ℝ] (W →L[ℝ] V)} {θ : W}
    (hL' : HasFDerivAt L' L'' (Ψ θ)) (hΨ : HasFDerivAt Ψ (Ψ' θ) θ)
    (hΨ' : HasFDerivAt Ψ' Ψ'' θ) :
    HasFDerivAt (fun w ↦ (L' (Ψ w)).comp (Ψ' w))
      ((ContinuousLinearMap.compL ℝ W V ℝ (L' (Ψ θ))).comp Ψ'' +
        ((ContinuousLinearMap.compL ℝ W V ℝ).flip (Ψ' θ)).comp (L''.comp (Ψ' θ))) θ :=
  (hL'.comp θ hΨ).clm_comp hΨ'

/-- Exact Fréchet derivative of `localParam1` at $\theta \in \mathbb{R}^1$. -/
noncomputable def localParam1Deriv (θ : Fin 1 → ℝ) :
    (Fin 1 → ℝ) →L[ℝ] Matrix (Fin 1) (Fin 1) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dθ ↦ Matrix.of fun _ _ ↦ 2 * θ 0 * dθ 0
      map_add' := fun _ _ ↦ by ext a b; simp; ring
      map_smul' := fun _ _ ↦ by ext a b; simp; ring }

private lemma localParam1Deriv_apply (θ dθ : Fin 1 → ℝ) (a b : Fin 1) :
    localParam1Deriv θ dθ a b = 2 * θ 0 * dθ 0 := rfl

/-- Fréchet differentiability of `localParam1` with derivative `localParam1Deriv`. -/
theorem hasFDerivAt_localParam1 (θ : Fin 1 → ℝ) :
    HasFDerivAt localParam1 (localParam1Deriv θ) θ := by
  have h0 : HasFDerivAt (fun z : Fin 1 → ℝ ↦ z 0) (ContinuousLinearMap.proj 0) θ :=
    (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ).hasFDerivAt
  refine hasFDerivAt_matrix_of_entries 1 fun a b ↦ ?_
  exact hasFDerivAt_congr_entry (h0.mul h0) (fun z ↦ localParam1_apply z a b) (by
    ext dθ; simp only [proj_proj_comp_apply, ContinuousLinearMap.proj_apply, add_apply,
      smul_apply, localParam1Deriv_apply, smul_eq_mul]; ring)

/-- Exact Fréchet derivative of `localParam2` at $\theta \in \mathbb{R}^3$. -/
noncomputable def localParam2Deriv (θ : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dθ ↦ Matrix.of
        ![![2 * θ 0 * dθ 0, θ 0 * dθ 2 + dθ 0 * θ 2],
          ![θ 0 * dθ 2 + dθ 0 * θ 2, 2 * θ 1 * dθ 1 + 2 * θ 2 * dθ 2]]
      map_add' := fun _ _ ↦ by ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring }

/-- Fréchet differentiability of `localParam2` with derivative `localParam2Deriv`. -/
theorem hasFDerivAt_localParam2 (θ : Fin 3 → ℝ) :
    HasFDerivAt localParam2 (localParam2Deriv θ) θ := by
  have hc (k : Fin 3) : HasFDerivAt (fun z : Fin 3 → ℝ ↦ z k) (ContinuousLinearMap.proj k) θ :=
    (ContinuousLinearMap.proj k : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt
  refine hasFDerivAt_matrix_of_entries 2 fun a b ↦ ?_
  fin_cases a <;> fin_cases b
  · exact hasFDerivAt_congr_entry ((hc 0).mul (hc 0)) localParam2_apply_00 (by
      ext dθ; simp only [proj_proj_comp_apply, ContinuousLinearMap.proj_apply, add_apply,
        smul_apply, Fin.zero_eta, smul_eq_mul]
      rw [show localParam2Deriv θ dθ 0 0 = 2 * θ 0 * dθ 0 from rfl]; ring)
  · exact hasFDerivAt_congr_entry ((hc 0).mul (hc 2)) localParam2_apply_01 (by
      ext dθ; simp only [proj_proj_comp_apply, ContinuousLinearMap.proj_apply, add_apply,
        smul_apply, Fin.zero_eta, Fin.mk_one, smul_eq_mul]
      rw [show localParam2Deriv θ dθ 0 1 = θ 0 * dθ 2 + dθ 0 * θ 2 from rfl]; ring)
  · exact hasFDerivAt_congr_entry ((hc 0).mul (hc 2)) localParam2_apply_10 (by
      ext dθ; simp only [proj_proj_comp_apply, ContinuousLinearMap.proj_apply, add_apply,
        smul_apply, Fin.zero_eta, Fin.mk_one, smul_eq_mul]
      rw [show localParam2Deriv θ dθ 1 0 = θ 0 * dθ 2 + dθ 0 * θ 2 from rfl]; ring)
  · exact hasFDerivAt_congr_entry (((hc 1).mul (hc 1)).add ((hc 2).mul (hc 2)))
      localParam2_apply_11 (by
        ext dθ; simp only [proj_proj_comp_apply, ContinuousLinearMap.proj_apply, add_apply,
          smul_apply, Fin.mk_one, smul_eq_mul]
        rw [show localParam2Deriv θ dθ 1 1 = 2 * θ 1 * dθ 1 + 2 * θ 2 * dθ 2 from rfl]; ring)

/-- Exact Fréchet derivative of `localParam3` at $\theta \in \mathbb{R}^6$. -/
noncomputable def localParam3Deriv (θ : Fin 6 → ℝ) :
    (Fin 6 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dθ ↦ Matrix.of
        ![![2 * θ 0 * dθ 0, θ 0 * dθ 2 + dθ 0 * θ 2, θ 0 * dθ 5 + dθ 0 * θ 5],
          ![θ 0 * dθ 2 + dθ 0 * θ 2, 2 * θ 1 * dθ 1 + 2 * θ 2 * dθ 2,
            θ 1 * dθ 4 + dθ 1 * θ 4 + θ 2 * dθ 5 + dθ 2 * θ 5],
          ![θ 0 * dθ 5 + dθ 0 * θ 5, θ 1 * dθ 4 + dθ 1 * θ 4 + θ 2 * dθ 5 + dθ 2 * θ 5,
            2 * θ 3 * dθ 3 + 2 * θ 4 * dθ 4 + 2 * θ 5 * dθ 5]]
      map_add' := fun _ _ ↦ by ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring }

/-- Fréchet differentiability of `localParam3` with derivative `localParam3Deriv`. -/
theorem hasFDerivAt_localParam3 (θ : Fin 6 → ℝ) :
    HasFDerivAt localParam3 (localParam3Deriv θ) θ := by
  have hc (k : Fin 6) : HasFDerivAt (fun z : Fin 6 → ℝ ↦ z k) (ContinuousLinearMap.proj k) θ :=
    (ContinuousLinearMap.proj k : (Fin 6 → ℝ) →L[ℝ] ℝ).hasFDerivAt
  refine hasFDerivAt_matrix_of_entries 3 fun a b ↦ ?_
  fin_cases a <;> fin_cases b
  · exact hasFDerivAt_congr_entry ((hc 0).mul (hc 0)) localParam3_apply_00 (by
      ext dθ; simp only [proj_proj_comp_apply, ContinuousLinearMap.proj_apply, add_apply,
        smul_apply, Fin.zero_eta, smul_eq_mul]
      rw [show localParam3Deriv θ dθ 0 0 = 2 * θ 0 * dθ 0 from rfl]; ring)
  · exact hasFDerivAt_congr_entry ((hc 0).mul (hc 2)) localParam3_apply_01 (by
      ext dθ; simp only [proj_proj_comp_apply, ContinuousLinearMap.proj_apply, add_apply,
        smul_apply, Fin.zero_eta, Fin.mk_one, smul_eq_mul]
      rw [show localParam3Deriv θ dθ 0 1 = θ 0 * dθ 2 + dθ 0 * θ 2 from rfl]; ring)
  · exact hasFDerivAt_congr_entry ((hc 0).mul (hc 5)) localParam3_apply_02 (by
      ext dθ; simp only [proj_proj_comp_apply, ContinuousLinearMap.proj_apply, add_apply,
        smul_apply, Fin.zero_eta, Fin.reduceFinMk, smul_eq_mul]
      rw [show localParam3Deriv θ dθ 0 2 = θ 0 * dθ 5 + dθ 0 * θ 5 from rfl]; ring)
  · exact hasFDerivAt_congr_entry ((hc 0).mul (hc 2)) localParam3_apply_10 (by
      ext dθ; simp only [proj_proj_comp_apply, ContinuousLinearMap.proj_apply, add_apply,
        smul_apply, Fin.zero_eta, Fin.mk_one, smul_eq_mul]
      rw [show localParam3Deriv θ dθ 1 0 = θ 0 * dθ 2 + dθ 0 * θ 2 from rfl]; ring)
  · exact hasFDerivAt_congr_entry (((hc 1).mul (hc 1)).add ((hc 2).mul (hc 2)))
      localParam3_apply_11 (by
        ext dθ; simp only [proj_proj_comp_apply, ContinuousLinearMap.proj_apply, add_apply,
          smul_apply, Fin.mk_one, smul_eq_mul]
        rw [show localParam3Deriv θ dθ 1 1 = 2 * θ 1 * dθ 1 + 2 * θ 2 * dθ 2 from rfl]; ring)
  · exact hasFDerivAt_congr_entry (((hc 1).mul (hc 4)).add ((hc 2).mul (hc 5)))
      localParam3_apply_12 (by
        ext dθ; simp only [proj_proj_comp_apply, ContinuousLinearMap.proj_apply, add_apply,
          smul_apply, Fin.mk_one, Fin.reduceFinMk, smul_eq_mul]
        rw [show localParam3Deriv θ dθ 1 2 =
          θ 1 * dθ 4 + dθ 1 * θ 4 + θ 2 * dθ 5 + dθ 2 * θ 5 from rfl]; ring)
  · exact hasFDerivAt_congr_entry ((hc 0).mul (hc 5)) localParam3_apply_20 (by
      ext dθ; simp only [proj_proj_comp_apply, ContinuousLinearMap.proj_apply, add_apply,
        smul_apply, Fin.zero_eta, Fin.reduceFinMk, smul_eq_mul]
      rw [show localParam3Deriv θ dθ 2 0 = θ 0 * dθ 5 + dθ 0 * θ 5 from rfl]; ring)
  · exact hasFDerivAt_congr_entry (((hc 1).mul (hc 4)).add ((hc 2).mul (hc 5)))
      localParam3_apply_21 (by
        ext dθ; simp only [proj_proj_comp_apply, ContinuousLinearMap.proj_apply, add_apply,
          smul_apply, Fin.mk_one, Fin.reduceFinMk, smul_eq_mul]
        rw [show localParam3Deriv θ dθ 2 1 =
          θ 1 * dθ 4 + dθ 1 * θ 4 + θ 2 * dθ 5 + dθ 2 * θ 5 from rfl]; ring)
  · exact hasFDerivAt_congr_entry
      ((((hc 3).mul (hc 3)).add ((hc 4).mul (hc 4))).add ((hc 5).mul (hc 5)))
      localParam3_apply_22 (by
        ext dθ; simp only [proj_proj_comp_apply, ContinuousLinearMap.proj_apply, add_apply,
          smul_apply, Fin.reduceFinMk, smul_eq_mul]
        rw [show localParam3Deriv θ dθ 2 2 =
          2 * θ 3 * dθ 3 + 2 * θ 4 * dθ 4 + 2 * θ 5 * dθ 5 from rfl]; ring)

/-- Memory compression ratio $(N_s c n) / (\tilde{c} n)$ of condensed training features. -/
noncomputable def condensedMemoryRatio (N_s c n : ℕ) : ℝ :=
  ((N_s * c * n : ℕ) : ℝ) / ((symPackedDim c * n : ℕ) : ℝ)

/-- Exact compression factor $(N_s c n) / (\tilde{c} n) = \frac{2 N_s}{c + 1}$ for
$c \ge 1, n \ge 1$. -/
theorem condensedMemoryRatio_eq {N_s c n : ℕ} (hc : 1 ≤ c) (hn : 1 ≤ n) :
    condensedMemoryRatio N_s c n = (2 * (N_s : ℝ)) / ((c : ℝ) + 1) := by
  have heven : 2 * symPackedDim c = c * (c + 1) := by
    rw [symPackedDim_def]
    have h2 : 2 ∣ c * (c + 1) := by
      rcases Nat.even_or_odd c with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    exact Nat.mul_div_cancel' h2
  have hevenR : (2 : ℝ) * (symPackedDim c : ℝ) = (c : ℝ) * ((c : ℝ) + 1) := by exact_mod_cast heven
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc1 : (c : ℝ) + 1 ≠ 0 := by positivity
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsym0 : (symPackedDim c : ℝ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hevenR; exact mul_ne_zero hc0 hc1 hevenR.symm
  rw [condensedMemoryRatio, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    div_eq_div_iff (mul_ne_zero hsym0 hn0) hc1]
  calc (N_s : ℝ) * (c : ℝ) * (n : ℝ) * ((c : ℝ) + 1)
      = (N_s : ℝ) * (n : ℝ) * ((c : ℝ) * ((c : ℝ) + 1)) := by ring
    _ = (N_s : ℝ) * (n : ℝ) * ((2 : ℝ) * (symPackedDim c : ℝ)) := by rw [← hevenR]
    _ = 2 * (N_s : ℝ) * ((symPackedDim c : ℝ) * (n : ℝ)) := by ring

end ChainRuleAndCompression

/-! ### Section 4.4, Algorithm 4: Repaired Newton–Raphson Update and Sign Counterexamples -/

section NewtonRaphsonAndErratum

/-- Repaired Newton–Raphson descent step $\theta \gets \theta - H(\theta)^{-1} g(\theta)$. -/
noncomputable def newtonStepRepaired {m : Type*} [Fintype m] [DecidableEq m]
    (grad : (m → ℝ) → (m → ℝ)) (hess : (m → ℝ) → Matrix m m ℝ) (θ : m → ℝ) : m → ℝ :=
  θ - (hess θ)⁻¹ *ᵥ grad θ

theorem newtonStepRepaired_def {m : Type*} [Fintype m] [DecidableEq m]
    (grad : (m → ℝ) → (m → ℝ)) (hess : (m → ℝ) → Matrix m m ℝ) (θ : m → ℝ) :
    newtonStepRepaired grad hess θ = θ - (hess θ)⁻¹ *ᵥ grad θ := by rfl

/-- Multi-epoch repaired Newton–Raphson iterate (`nEpochs` steps of `newtonStepRepaired`). -/
noncomputable def newtonRunRepaired {m : Type*} [Fintype m] [DecidableEq m]
    (grad : (m → ℝ) → (m → ℝ)) (hess : (m → ℝ) → Matrix m m ℝ) (nEpochs : ℕ) (θ₀ : m → ℝ) :
    m → ℝ :=
  Nat.iterate (newtonStepRepaired grad hess) nEpochs θ₀

@[simp] theorem newtonRunRepaired_zero {m : Type*} [Fintype m] [DecidableEq m]
    (grad : (m → ℝ) → (m → ℝ)) (hess : (m → ℝ) → Matrix m m ℝ) (θ₀ : m → ℝ) :
    newtonRunRepaired grad hess 0 θ₀ = θ₀ := by rfl

@[simp] theorem newtonRunRepaired_succ {m : Type*} [Fintype m] [DecidableEq m]
    (grad : (m → ℝ) → (m → ℝ)) (hess : (m → ℝ) → Matrix m m ℝ) (nEpochs : ℕ) (θ₀ : m → ℝ) :
    newtonRunRepaired grad hess (nEpochs + 1) θ₀ =
      newtonStepRepaired grad hess (newtonRunRepaired grad hess nEpochs θ₀) :=
  Function.iterate_succ_apply' (newtonStepRepaired grad hess) nEpochs θ₀

/-- Ascent Newton update $\theta \gets \theta + H(\theta)^{-1} g(\theta)$ with positive step
sign. -/
noncomputable def newtonStepPaper {m : Type*} [Fintype m] [DecidableEq m]
    (grad : (m → ℝ) → (m → ℝ)) (hess : (m → ℝ) → Matrix m m ℝ) (θ : m → ℝ) : m → ℝ :=
  θ + (hess θ)⁻¹ *ᵥ grad θ

theorem newtonStepPaper_def {m : Type*} [Fintype m] [DecidableEq m]
    (grad : (m → ℝ) → (m → ℝ)) (hess : (m → ℝ) → Matrix m m ℝ) (θ : m → ℝ) :
    newtonStepPaper grad hess θ = θ + (hess θ)⁻¹ *ᵥ grad θ := by rfl

/-- One step of `newtonStepRepaired` on a strictly convex quadratic
$\mathcal{L}(\theta) = \frac{1}{2} \theta \cdot (H \theta) - b \cdot \theta + d$ ($H \succ 0$)
lands on the exact global minimizer $\theta^* = H^{-1} b$ with zero gradient. -/
theorem newtonStepRepaired_quadratic_exact {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℝ} (hH : H.PosDef) (b : m → ℝ) (d : ℝ) (θ : m → ℝ) :
    let L : (m → ℝ) → ℝ := fun x ↦ (2 : ℝ)⁻¹ * (x ⬝ᵥ (H *ᵥ x)) - (b ⬝ᵥ x) + d
    let grad : (m → ℝ) → (m → ℝ) := fun x ↦ H *ᵥ x - b
    let hess : (m → ℝ) → Matrix m m ℝ := fun _ ↦ H
    let θStar : m → ℝ := newtonStepRepaired grad hess θ
    θStar = H⁻¹ *ᵥ b ∧ grad θStar = 0 ∧ ∀ θ' : m → ℝ, L θStar ≤ L θ' := by
  intro L grad hess θStar
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have hsymm : H.IsSymm := Matrix.isHermitian_iff_isSymm.mp hH.1
  have hinv_mul : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hdet
  have hmul_inv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hdet
  have hstar : θStar = H⁻¹ *ᵥ b := by
    simp only [θStar, newtonStepRepaired, grad, hess, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      hinv_mul, Matrix.one_mulVec]; abel
  have hgrad : grad θStar = 0 := by
    simp only [grad, hstar, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec, sub_self]
  refine ⟨hstar, hgrad, fun θ' ↦ ?_⟩
  have hcross' : ∀ z : m → ℝ, θStar ⬝ᵥ (H *ᵥ z) = (H *ᵥ θStar) ⬝ᵥ z := fun z ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm.eq]
  have hHstar : H *ᵥ θStar = b := by
    rw [hstar, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
  have hquad : L θ' - L θStar = (2 : ℝ)⁻¹ * ((θ' - θStar) ⬝ᵥ (H *ᵥ (θ' - θStar))) := by
    have hsplit : θ' ⬝ᵥ (H *ᵥ θ') - θStar ⬝ᵥ (H *ᵥ θStar) =
        (θ' - θStar) ⬝ᵥ (H *ᵥ (θ' - θStar)) + 2 * ((H *ᵥ θStar) ⬝ᵥ (θ' - θStar)) := by
      rw [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, dotProduct_sub, dotProduct_sub,
        hcross' θ', hcross' θStar, dotProduct_comm (H *ᵥ θStar) θ']; ring
    simp only [L]
    rw [show (2 : ℝ)⁻¹ * (θ' ⬝ᵥ (H *ᵥ θ')) - b ⬝ᵥ θ' + d -
        ((2 : ℝ)⁻¹ * (θStar ⬝ᵥ (H *ᵥ θStar)) - b ⬝ᵥ θStar + d) =
        (2 : ℝ)⁻¹ * (θ' ⬝ᵥ (H *ᵥ θ') - θStar ⬝ᵥ (H *ᵥ θStar)) - b ⬝ᵥ (θ' - θStar) by
      rw [dotProduct_sub]; ring, hsplit, hHstar]; ring
  have hnonneg : 0 ≤ (2 : ℝ)⁻¹ * ((θ' - θStar) ⬝ᵥ (H *ᵥ (θ' - θStar))) := by
    refine mul_nonneg (by positivity) ?_
    simpa only [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg (θ' - θStar)
  linarith

/-- Strictly convex condensed-loss counterexample: on $\mathcal{L}(\theta) = \theta^2 - 2\theta + 1$
($H = [2] \succ 0$) at $\theta_0 = 0$, `newtonStepRepaired` finds the global minimizer
$\theta_1 = 1$ with $\mathcal{L}(1) = 0$, whereas `newtonStepPaper` steps to $\theta_1 = -1$ with
strictly larger loss $\mathcal{L}(-1) = 4 > 1 = \mathcal{L}(0)$ and gradient $g(-1) = -4$. -/
theorem exists_alg4_newton_sign_counterexample :
    let α₁ : Fin 1 → ℝ := ![1]
    let β₁ : Fin 1 → ℝ := ![2]
    let δ : ℝ := 1
    let θ₀ : Fin 1 → ℝ := ![0]
    let L := condensedLoss1 α₁ β₁ δ
    let grad := condensedGrad1 α₁ β₁
    let hess : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ condensedHess1 α₁
    (condensedHess1 α₁).PosDef ∧
      L θ₀ = 1 ∧
      newtonStepRepaired grad hess θ₀ = ![1] ∧
      L (newtonStepRepaired grad hess θ₀) = 0 ∧
      grad (newtonStepRepaired grad hess θ₀) = 0 ∧
      newtonStepPaper grad hess θ₀ = ![-1] ∧
      L (newtonStepPaper grad hess θ₀) = 4 ∧
      L θ₀ < L (newtonStepPaper grad hess θ₀) ∧
      grad (newtonStepPaper grad hess θ₀) 0 = -4 := by
  intro α₁ β₁ δ θ₀ L grad hess
  have hH : condensedHess1 α₁ = Matrix.of ![![(2 : ℝ)]] := by
    ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]; simp [α₁]
  have hHpos : (condensedHess1 α₁).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.isHermitian_iff_isSymm]; exact isSymm_condensedHess1 α₁, fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)
    simp only [star_trivial, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.mulVec, hH, Matrix.of_apply, Matrix.cons_val_zero]
    rw [show x 0 * (2 * x 0) = 2 * x 0 ^ 2 by ring]; positivity
  have hHinv : (condensedHess1 α₁)⁻¹ = Matrix.of ![![(2 : ℝ)⁻¹]] := by
    apply Matrix.inv_eq_right_inv; ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]
    simp [hH, Matrix.mul_apply]
  have hg0 : grad θ₀ = ![-2] := by
    ext a; rw [Fin.eq_zero a]; simp [grad, α₁, β₁, θ₀]
  have hrep : newtonStepRepaired grad hess θ₀ = ![1] := by
    ext a; rw [Fin.eq_zero a]
    simp only [newtonStepRepaired, hess, hHinv, hg0, Pi.sub_apply, Matrix.mulVec, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply,
      Matrix.cons_val_zero, θ₀]
    norm_num
  have hpap : newtonStepPaper grad hess θ₀ = ![-1] := by
    ext a; rw [Fin.eq_zero a]
    simp only [newtonStepPaper, hess, hHinv, hg0, Pi.add_apply, Matrix.mulVec, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply,
      Matrix.cons_val_zero, θ₀]
    norm_num
  refine ⟨hHpos, ?_, hrep, ?_, ?_, hpap, ?_, ?_, ?_⟩
  · simp [L, dotProduct, α₁, β₁, δ, θ₀]
  · rw [hrep]; simp [L, dotProduct, α₁, β₁, δ]; norm_num
  · rw [hrep]; ext a; rw [Fin.eq_zero a]; simp [grad, α₁, β₁]
  · rw [hpap]; simp [L, dotProduct, α₁, β₁, δ]; norm_num
  · rw [hpap]; simp [L, dotProduct, α₁, β₁, δ, θ₀]; norm_num
  · rw [hpap]; simp [grad, α₁, β₁]; norm_num

/-- Weight-space counterexample for SPD discrete training data `IsDiscreteTrainingData A r s`
($A_0 = 2 I \succ 0$, $s_0 = 1$, $r_0 = 2$), orthogonal transform $T = I$, and Cholesky-like
local parametrization $\psi_1(\theta) = \theta^2$ at $\theta_0 = [1]$ ($P(\theta_0) = I \succ 0$,
$H(\theta_0) = [40] \succ 0$): `newtonStepRepaired` decreases `unoTrainLoss` from $1$ to $49/625$,
whereas `newtonStepPaper` increases `unoTrainLoss` from $1$ to $2209/625$. -/
theorem exists_alg4_unoTrainLoss_weight_counterexample :
    let A : Fin 1 → Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := fun _ ↦ (2 : ℝ) • 1
    let r : Fin 1 → Fin 1 × Fin 1 → ℝ := fun _ _ ↦ 2
    let s : Fin 1 → Fin 1 × Fin 1 → ℝ := fun _ _ ↦ 1
    let T : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 1
    let modes : Fin 0 ↪ Fin 1 := ⟨Fin.elim0, fun x ↦ Fin.elim0 x⟩
    let P : (Fin 1 → ℝ) → Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := fun θ ↦
      unoPrecondReal T (unoModeFundSol (localParam1 θ)
        (unoParamKernel id modes localParam1 Fin.elim0))
    let L : (Fin 1 → ℝ) → ℝ := fun θ ↦ unoTrainLoss (P θ) r s
    let gradW : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun θ ↦ ![16 * θ 0 ^ 3 - 8 * θ 0]
    let hessW : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun θ ↦ Matrix.of ![![48 * θ 0 ^ 2 - 8]]
    let θ₀ : Fin 1 → ℝ := ![1]
    (A 0).PosDef ∧ IsDiscreteTrainingData A r s ∧
      T ∈ Matrix.orthogonalGroup (Fin 1 × Fin 1) ℝ ∧ (P θ₀).PosDef ∧
      (∀ θ, HasFDerivAt L (dotCLM (gradW θ)) θ) ∧
      (∀ θ, HasFDerivAt gradW (mulVecCLM (hessW θ)) θ) ∧
      (hessW θ₀).PosDef ∧ L θ₀ = 1 ∧
      L (newtonStepRepaired gradW hessW θ₀) = 49 / 625 ∧
      L (newtonStepPaper gradW hessW θ₀) = 2209 / 625 ∧
      L (newtonStepRepaired gradW hessW θ₀) < L θ₀ ∧
      L θ₀ < L (newtonStepPaper gradW hessW θ₀) := by
  intro A r s T modes P L gradW hessW θ₀
  have hApos : (A 0).PosDef := Matrix.PosDef.smul Matrix.PosDef.one (by positivity)
  have hData : IsDiscreteTrainingData A r s := (isDiscreteTrainingData_iff A r s).mpr fun j ↦ by
    ext ⟨a, b⟩; rw [Fin.eq_zero j, Fin.eq_zero a, Fin.eq_zero b]
    simp [A, r, s, Matrix.smul_mulVec]
  have hTorth : T ∈ Matrix.orthogonalGroup (Fin 1 × Fin 1) ℝ := one_mem _
  have hker0 : unoParamKernel id modes localParam1 Fin.elim0 0 = 0 :=
    unoParamKernel_eq_zero_of_notMem id modes localParam1 Fin.elim0
      (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
  have hPentry : ∀ (θ : Fin 1 → ℝ) (p q : Fin 1 × Fin 1), P θ p q = θ 0 * θ 0 := fun θ p q ↦ by
    rcases p with ⟨a, i⟩; rcases q with ⟨b, k⟩
    rw [Fin.eq_zero a, Fin.eq_zero b, Fin.eq_zero i, Fin.eq_zero k]
    simp [P, T, unoPrecondReal_def, hker0]
  have hP0 : P θ₀ = 1 := by
    ext ⟨a, i⟩ ⟨b, k⟩
    rw [hPentry θ₀, Fin.eq_zero a, Fin.eq_zero b, Fin.eq_zero i, Fin.eq_zero k]; simp [θ₀]
  have hP0pos : (P θ₀).PosDef := hP0 ▸ Matrix.PosDef.one
  have hLeq : ∀ θ : Fin 1 → ℝ, L θ = (2 * (θ 0 * θ 0) - 1) * (2 * (θ 0 * θ 0) - 1) := fun θ ↦ by
    simp only [L, unoTrainLoss_def, mseSampleLoss_eq_sum, Fin.sum_univ_one, Fintype.sum_prod_type,
      Nat.cast_one, inv_one, one_mul, Matrix.mulVec, dotProduct, hPentry θ, r, s]
    ring
  have hLfderiv : ∀ θ : Fin 1 → ℝ, HasFDerivAt L (dotCLM (gradW θ)) θ := fun θ ↦ by
    have hp : HasFDerivAt (fun z : Fin 1 → ℝ ↦ z 0) (ContinuousLinearMap.proj 0) θ :=
      (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ).hasFDerivAt
    have h1 := ((hp.mul hp).const_mul (2 : ℝ)).sub_const (1 : ℝ)
    refine hasFDerivAt_congr_entry (h1.mul h1) (fun z ↦ hLeq z) ?_
    ext dθ; simp only [add_apply, smul_apply, Pi.mul_apply, ContinuousLinearMap.proj_apply,
      dotCLM_apply, dotProduct, Fin.sum_univ_one, gradW, Matrix.cons_val_zero, smul_eq_mul]; ring
  have hGfderiv : ∀ θ : Fin 1 → ℝ, HasFDerivAt gradW (mulVecCLM (hessW θ)) θ := fun θ ↦ by
    refine ((hasFDerivAt_pi
      (φ' := fun a ↦ (ContinuousLinearMap.proj a).comp (mulVecCLM (hessW θ)))).mpr
      fun a ↦ ?_).congr_fderiv (by ext dθ b; simp)
    change HasFDerivAt (fun z ↦ gradW z a)
      ((ContinuousLinearMap.proj a).comp (mulVecCLM (hessW θ))) θ
    rw [Fin.eq_zero a]
    have hp : HasFDerivAt (fun z : Fin 1 → ℝ ↦ z 0) (ContinuousLinearMap.proj 0) θ :=
      (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ).hasFDerivAt
    have h1 := (((hp.mul hp).mul hp).const_mul (16 : ℝ)).sub (hp.const_mul (8 : ℝ))
    refine hasFDerivAt_congr_entry h1 (fun z ↦ by simp [gradW, pow_three, mul_assoc]) ?_
    ext dθ; simp only [sub_apply, smul_apply, add_apply, Pi.mul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, mulVecCLM_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, hessW, Matrix.of_apply, Matrix.cons_val_zero,
      smul_eq_mul]; ring
  have hH0 : hessW θ₀ = Matrix.of ![![(40 : ℝ)]] := by
    ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]; simp [hessW, θ₀]; norm_num
  have hHpos : (hessW θ₀).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun a b ↦ by
      rw [Fin.eq_zero a, Fin.eq_zero b]), fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)
    simp only [star_trivial, dotProduct, Fin.sum_univ_one, Matrix.mulVec, hH0, Matrix.of_apply,
      Matrix.cons_val_zero]
    rw [show x 0 * (40 * x 0) = 40 * x 0 ^ 2 by ring]; positivity
  have hHinv : (hessW θ₀)⁻¹ = Matrix.of ![![(40 : ℝ)⁻¹]] := by
    apply Matrix.inv_eq_right_inv; ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]
    simp [hH0, Matrix.mul_apply]
  have hrep : newtonStepRepaired gradW hessW θ₀ = ![4 / 5] := by
    ext a; rw [Fin.eq_zero a]
    simp only [newtonStepRepaired, hHinv, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val_zero, gradW, θ₀]
    norm_num
  have hpap : newtonStepPaper gradW hessW θ₀ = ![6 / 5] := by
    ext a; rw [Fin.eq_zero a]
    simp only [newtonStepPaper, hHinv, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val_zero, gradW, θ₀]
    norm_num
  have hL0 : L θ₀ = 1 := by rw [hLeq]; simp [θ₀]; norm_num
  have hLrep : L (newtonStepRepaired gradW hessW θ₀) = 49 / 625 := by
    rw [hrep, hLeq]; simp; norm_num
  have hLpap : L (newtonStepPaper gradW hessW θ₀) = 2209 / 625 := by
    rw [hpap, hLeq]; simp; norm_num
  exact ⟨hApos, hData, hTorth, hP0pos, hLfderiv, hGfderiv, hHpos, hL0, hLrep, hLpap,
    by linarith, by linarith⟩

end NewtonRaphsonAndErratum

end Papers.arxiv_2508_02681
