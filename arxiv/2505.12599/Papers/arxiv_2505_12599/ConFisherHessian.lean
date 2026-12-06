module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Zhou, Shu Liu, Xinzhe Zuo, Wuchen Li,
   "Accelerated Markov Chain Monte Carlo Algorithms on Discrete States", arXiv:2505.12599v3,
   https://arxiv.org/abs/2505.12599. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12599.FlatGeodesicConvergence

import Mathlib.Analysis.Matrix.Order

/-!
# `con-Fisher` Hessian Theory and Equilibrium Spectral Lower Bound

This module formalizes under standard Lean axioms the explicit `con-Fisher` Bregman divergence
identity, Euclidean Hessian formulas, equilibrium factorization and continuity, reduced
$(|V| - 1) \times (|V| - 1)$ Rayleigh-quotient reformulation, and strict positivity of the
equilibrium `con-Fisher` Hessian lower bound on finite state spaces.

## Main declarations

* **`con-Fisher` Bregman identity, explicit Hessian, equilibrium factorization, and continuity**:
  `conFisherInfo_bregman_identity`, `conFisherHessian`, `conFisherHessian_diag`,
  `conFisherHessian_of_ne`, `isSymm_conFisherHessian`, `hasDerivAt_gradConFisherInfo_coord`,
  `conFisherHessian_at_target`, `continuousAt_conFisherHessian`,
  `tendsto_conFisherHessian_at_target`, `conFisherHessian_at_target_mulVec_self_eq_zero`,
  `dotProduct_mulVec_covariancePseudoInverse_self_pos_of_not_mem_span_one`,
  `not_posSemidef_conFisherHessian_at_target_sub_smul_covariancePseudoInverse`.
* **Minimum symmetric eigenvalue, reduced Onsager factor, Rayleigh quotient, and target bound**:
  `minSymmEigenvalue`, `minSymmEigenvalue_mul_le_dotProduct_mulVec`,
  `minSymmEigenvalue_le_rayleigh`, `exists_rayleigh_eq_minSymmEigenvalue`,
  `minSymmEigenvalue_pos_of_posDef`, `onsagerReducedFactor`,
  `onsagerReducedFactor_mul_transpose`, `mulVec_onsagerReducedFactor_injective`,
  `surjective_vecMul_onsagerReducedFactor_on_simplexTangent`,
  `rayleigh_onsager_eq_minSymmEigenvalue`, `posDef_reduced_conFisherHessian_at_target`,
  `exists_pos_conFisherHessian_at_target_ge`.

## Source correspondence

`main.tex` (`arXiv:2505.12599v3`):
* Section 4.4.2 (Eq. (36), Lemma 10, lines 691–715).
* Appendix D (Eq. (39), lines 1443–1518) and Appendix E (proof of Lemma 10, lines 1576–1588).

## Formalization Notes

* **Tangent-space restriction in Lemma 10 (`main.tex` lines 710–714)**:
  The paper writes $\mathrm{D}^2\mathcal{U}(p)\vert_{p=\pi} \succeq \lambda K^\dagger$ without
  explicitly specifying the subspace $\mathbbm{1}^\perp$. As proved in
  `not_posSemidef_conFisherHessian_at_target_sub_smul_covariancePseudoInverse`, the literal
  ambient $\mathbb{R}^V$ Loewner inequality fails for every non-uniform target
  $\pi \notin \mathrm{span}(\mathbbm{1})$ and every $\lambda > 0$ (evaluating along $\pi$ yields
  $\mathrm{D}^2\mathrm{I}_{\mathrm{con}}(\pi \| \pi)\,\pi = 0$ whereas
  $\pi \cdot (K^\dagger \pi) > 0$). Restricting to `simplexTangent V` ($\mathbbm{1}^\perp$)—or
  equivalently stating the global cotangent matrix inequality
  $(K\,\mathrm{D}^2\mathrm{I}_{\mathrm{con}}(\pi \| \pi)\,K - \lambda K).\mathrm{PosSemidef}$ used
  in Appendix D (`main.tex` line 1465)—yields the sharp true theorem proved in
  `exists_pos_conFisherHessian_at_target_ge`.
-/

public section

open scoped BigOperators Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2505_12599

/-! ### 1. `con-Fisher` Bregman identity, explicit Hessian, and equilibrium factorization -/

section ConFisherBregmanAndHessian
variable {V : Type*} [Fintype V]

/-- Exact Bregman divergence expansion for `conFisherInfo` (`main.tex` lines 694–701). -/
theorem conFisherInfo_bregman_identity [DecidableEq V] (ω Θ : Matrix V V ℝ)
    {π p pHat : V → ℝ} (hπ : ∀ i, 0 < π i) (hp : ∀ i, 0 < p i) (hpHat : ∀ i, 0 < pHat i) :
    conFisherInfo ω Θ π pHat - conFisherInfo ω Θ π p -
        (pHat - p) ⬝ᵥ gradConFisherInfo ω Θ π p =
      ∑ i, ∑ j ∈ Finset.univ.erase i, ω i j * Θ i j *
        ((1 / 4 : ℝ) * (Real.log ((pHat i * p j) / (p i * pHat j))) ^ 2 +
          (1 / 2 : ℝ) * Real.log ((pHat i * p j) / (p i * pHat j)) *
            Real.log ((π j * p i) / (π i * p j)) -
          (pHat i / p i - 1) * Real.log ((π j * p i) / (π i * p j))) := by
  have herase : ∀ q : V → ℝ, conFisherInfo ω Θ π q =
      ∑ i, ∑ j ∈ Finset.univ.erase i,
        (1 / 4 : ℝ) * (ω i j * Θ i j * (Real.log (q i / π i) - Real.log (q j / π j)) ^ 2) :=
    fun q ↦ by
      rw [conFisherInfo_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp [mul_assoc]
  have hgrad : (pHat - p) ⬝ᵥ gradConFisherInfo ω Θ π p =
      ∑ i, ∑ j ∈ Finset.univ.erase i,
        ω i j * Θ i j * (pHat i / p i - 1) * Real.log ((π j * p i) / (π i * p j)) := by
    simp only [dotProduct, Pi.sub_apply, gradConFisherInfo_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hne : p i ≠ 0 := (hp i).ne'; field_simp [hne]
  rw [herase pHat, herase p, hgrad, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlogA : Real.log ((π j * p i) / (π i * p j)) =
      Real.log (p i / π i) - Real.log (p j / π j) := by
    rw [Real.log_div (mul_pos (hπ j) (hp i)).ne' (mul_pos (hπ i) (hp j)).ne',
      Real.log_mul (hπ j).ne' (hp i).ne', Real.log_mul (hπ i).ne' (hp j).ne',
      Real.log_div (hp i).ne' (hπ i).ne', Real.log_div (hp j).ne' (hπ j).ne']; ring
  have hlogD : Real.log ((pHat i * p j) / (p i * pHat j)) =
      (Real.log (pHat i / π i) - Real.log (pHat j / π j)) -
        (Real.log (p i / π i) - Real.log (p j / π j)) := by
    rw [Real.log_div (mul_pos (hpHat i) (hp j)).ne' (mul_pos (hp i) (hpHat j)).ne',
      Real.log_mul (hpHat i).ne' (hp j).ne', Real.log_mul (hp i).ne' (hpHat j).ne',
      Real.log_div (hpHat i).ne' (hπ i).ne', Real.log_div (hpHat j).ne' (hπ j).ne',
      Real.log_div (hp i).ne' (hπ i).ne', Real.log_div (hp j).ne' (hπ j).ne']; ring
  rw [hlogA, hlogD]; ring

/-- Explicit Euclidean Hessian $\mathrm{D}^2\mathrm{I}_{\mathrm{con}}(p \| \pi)$ of
`conFisherInfo`. -/
@[nolint defsWithUnderscore]
noncomputable def conFisherHessian [DecidableEq V] (ω Θ : Matrix V V ℝ) (π p : V → ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      ∑ k ∈ Finset.univ.erase i,
        (ω i k * Θ i k / p i ^ 2) * (1 - Real.log ((π k * p i) / (π i * p k)))
    else -(ω i j * Θ i j) / (p i * p j)

/-- Definitional expansion of `conFisherHessian`. -/
lemma conFisherHessian_def [DecidableEq V] (ω Θ : Matrix V V ℝ) (π p : V → ℝ) :
    conFisherHessian ω Θ π p =
      Matrix.of fun i j ↦
        if i = j then
          ∑ k ∈ Finset.univ.erase i,
            (ω i k * Θ i k / p i ^ 2) * (1 - Real.log ((π k * p i) / (π i * p k)))
        else -(ω i j * Θ i j) / (p i * p j) := by rfl

/-- Diagonal entry $\partial_{ii}\mathrm{I}_{\mathrm{con}}(p \| \pi)$ of `conFisherHessian`. -/
@[simp, grind =] theorem conFisherHessian_diag [DecidableEq V] (ω Θ : Matrix V V ℝ)
    (π p : V → ℝ) (i : V) :
    conFisherHessian ω Θ π p i i =
      ∑ k ∈ Finset.univ.erase i,
        (ω i k * Θ i k / p i ^ 2) * (1 - Real.log ((π k * p i) / (π i * p k))) := by
  simp [conFisherHessian_def]

/-- Off-diagonal entry $-\frac{\omega_{ij}\Theta_{ij}}{p_i p_j}$ ($i \ne j$) of
`conFisherHessian`. -/
@[simp, grind =] theorem conFisherHessian_of_ne [DecidableEq V] (ω Θ : Matrix V V ℝ)
    (π p : V → ℝ) {i j : V} (hij : i ≠ j) :
    conFisherHessian ω Θ π p i j = -(ω i j * Θ i j) / (p i * p j) := by
  simp [conFisherHessian_def, hij]

/-- Symmetry of `conFisherHessian ω Θ π p` for symmetric $\omega$ and $\Theta$. -/
theorem isSymm_conFisherHessian [DecidableEq V] {ω Θ : Matrix V V ℝ}
    (hω : ω.IsSymm) (hΘ : Θ.IsSymm) (π p : V → ℝ) :
    (conFisherHessian ω Θ π p).IsSymm := by
  ext i j; by_cases hij : i = j
  · subst hij; rfl
  · simp only [Matrix.transpose_apply, conFisherHessian_of_ne _ _ _ _ (Ne.symm hij),
      conFisherHessian_of_ne _ _ _ _ hij, hω.apply i j, hΘ.apply i j, mul_comm (p j) (p i)]

/-- Exact second partial derivatives of `conFisherInfo`:
$\partial_{p_j}(\nabla_p\mathrm{I}_{\mathrm{con}}(p \| \pi)_i) =
\mathrm{conFisherHessian}\,\omega\,\Theta\,\pi\,p\,i\,j$. -/
theorem hasDerivAt_gradConFisherInfo_coord [DecidableEq V] (ω Θ : Matrix V V ℝ)
    {π p : V → ℝ} (hπ : ∀ k, 0 < π k) (hp : ∀ k, 0 < p k) (i j : V) :
    HasDerivAt (fun u ↦ gradConFisherInfo ω Θ π (Function.update p j u) i)
      (conFisherHessian ω Θ π p i j) (p j) := by
  by_cases hij : i = j
  · subst hij; rw [conFisherHessian_diag]
    have hev : (fun u ↦ gradConFisherInfo ω Θ π (Function.update p i u) i) =ᶠ[nhds (p i)]
        fun u ↦ ∑ k ∈ Finset.univ.erase i,
          ω i k * Θ i k * (u⁻¹ * (Real.log u + Real.log (π k / (π i * p k)))) := by
      filter_upwards [isOpen_Ioi.mem_nhds (hp i)] with u hu
      rw [gradConFisherInfo_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hk),
        show (π k * u) / (π i * p k) = u * (π k / (π i * p k)) by ring,
        Real.log_mul hu.ne' (div_pos (hπ k) (mul_pos (hπ i) (hp k))).ne']; ring
    refine (HasDerivAt.fun_sum fun k _ ↦ ?_).congr_of_eventuallyEq hev
    set c := Real.log (π k / (π i * p k))
    have hd_prod := ((hasDerivAt_inv (hp i).ne').mul
      ((Real.hasDerivAt_log (hp i).ne').add_const c)).const_mul (ω i k * Θ i k)
    refine hd_prod.congr_deriv ?_
    have hlog_eq : Real.log (p i) + c = Real.log ((π k * p i) / (π i * p k)) := by
      dsimp only [c]
      rw [← Real.log_mul (hp i).ne' (div_pos (hπ k) (mul_pos (hπ i) (hp k))).ne']; congr 1; ring
    rw [hlog_eq]; have hp_ne : p i ≠ 0 := (hp i).ne'; field_simp [hp_ne]; ring
  · rw [conFisherHessian_of_ne _ _ _ _ hij]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    have hev : (fun u ↦ gradConFisherInfo ω Θ π (Function.update p j u) i) =ᶠ[nhds (p j)]
        fun u ↦ (1 / p i) *
          (ω i j * Θ i j * (Real.log ((π j * p i) / π i) - Real.log u) +
            ∑ k ∈ (Finset.univ.erase i).erase j,
              ω i k * Θ i k * Real.log ((π k * p i) / (π i * p k))) := by
      filter_upwards [isOpen_Ioi.mem_nhds (hp j)] with u hu
      rw [gradConFisherInfo_apply, Function.update_of_ne hij]; congr 1
      rw [← Finset.add_sum_erase _ _ hj_mem, Function.update_self,
        show (π j * p i) / (π i * u) = ((π j * p i) / π i) / u by ring,
        Real.log_div (div_pos (mul_pos (hπ j) (hp i)) (hπ i)).ne' hu.ne']; congr 1
      exact Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
    have hd_j : HasDerivAt (fun u : ℝ ↦ Real.log ((π j * p i) / π i) - Real.log u)
        (-(p j)⁻¹) (p j) := by
      simpa using (Real.hasDerivAt_log (hp j).ne').const_sub (Real.log ((π j * p i) / π i))
    refine ((((hd_j.const_mul (ω i j * Θ i j)).add_const _).const_mul (1 / p i)
      ).congr_of_eventuallyEq hev).congr_deriv ?_
    have hpi : p i ≠ 0 := (hp i).ne'; have hpj : p j ≠ 0 := (hp j).ne'; field_simp [hpi, hpj]

/-- Equilibrium factorization $\mathrm{D}^2\mathrm{I}_{\mathrm{con}}(\pi \| \pi) =
\mathrm{diag}(\pi^{-1})\,\mathbb{K}(\omega, \Theta)\,\mathrm{diag}(\pi^{-1})$. -/
theorem conFisherHessian_at_target [DecidableEq V] (ω Θ : Matrix V V ℝ) {π : V → ℝ}
    (hπ : ∀ i, π i ≠ 0) :
    conFisherHessian ω Θ π π =
      Matrix.diagonal (fun i ↦ (π i)⁻¹) * onsagerMatrix ω Θ *
        Matrix.diagonal (fun i ↦ (π i)⁻¹) := by
  ext i j; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; by_cases hij : i = j
  · subst hij; rw [conFisherHessian_diag, onsagerMatrix_diag]
    have h1 : ∀ k ∈ Finset.univ.erase i,
        (ω i k * Θ i k / π i ^ 2) * (1 - Real.log ((π k * π i) / (π i * π k))) =
          ω i k * Θ i k / π i ^ 2 := fun k _ ↦ by
      rw [mul_comm (π k) (π i), div_self (mul_ne_zero (hπ i) (hπ k)), Real.log_one, sub_zero,
        mul_one]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_div]; have hne := hπ i; field_simp [hne]
  · rw [conFisherHessian_of_ne _ _ _ _ hij, onsagerMatrix_of_ne _ _ hij]
    have hni := hπ i; have hnj := hπ j; field_simp [hni, hnj]

/-- Continuity of $p \mapsto \mathrm{conFisherHessian}\,\omega\,\Theta\,\pi\,p$ at $p > 0$. -/
theorem continuousAt_conFisherHessian [DecidableEq V] (ω Θ : Matrix V V ℝ) {π p : V → ℝ}
    (hπ : ∀ i, 0 < π i) (hp : ∀ i, 0 < p i) :
    ContinuousAt (conFisherHessian ω Θ π) p := by
  rw [show ContinuousAt (conFisherHessian ω Θ π) p ↔
      ∀ i j, ContinuousAt (fun q ↦ conFisherHessian ω Θ π q i j) p from
    continuousAt_pi.trans (forall_congr' fun _ ↦ continuousAt_pi)]
  intro i j; by_cases hij : i = j
  · subst hij; simp only [conFisherHessian_diag]
    have hterm : ∀ k ∈ Finset.univ.erase i, ContinuousAt
        (fun q : V → ℝ ↦ (ω i k * Θ i k / q i ^ 2) *
          (1 - Real.log ((π k * q i) / (π i * q k)))) p := fun k _ ↦ by
      have hpi : ContinuousAt (fun q : V → ℝ ↦ q i) p := continuousAt_apply i p
      have hpk : ContinuousAt (fun q : V → ℝ ↦ q k) p := continuousAt_apply k p
      have hrat : ContinuousAt (fun q : V → ℝ ↦ (π k * q i) / (π i * q k)) p :=
        (continuousAt_const.mul hpi).div (continuousAt_const.mul hpk) (mul_pos (hπ i) (hp k)).ne'
      exact (continuousAt_const.div (hpi.pow 2) (pow_ne_zero 2 (hp i).ne')).mul
        (continuousAt_const.sub
          (hrat.log (div_pos (mul_pos (hπ k) (hp i)) (mul_pos (hπ i) (hp k))).ne'))
    have hsum : ∀ s : Finset V, (∀ k ∈ s, ContinuousAt
        (fun q : V → ℝ ↦ (ω i k * Θ i k / q i ^ 2) *
          (1 - Real.log ((π k * q i) / (π i * q k)))) p) →
        ContinuousAt (fun q : V → ℝ ↦ ∑ k ∈ s, (ω i k * Θ i k / q i ^ 2) *
          (1 - Real.log ((π k * q i) / (π i * q k)))) p := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro _; simp [continuousAt_const]
      | insert k s' hk ih =>
        intro hs; simp only [Finset.sum_insert hk]
        exact (hs k (Finset.mem_insert_self k s')).add
          (ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm))
    exact hsum (Finset.univ.erase i) hterm
  · simp only [conFisherHessian_of_ne _ _ _ _ hij]
    exact continuousAt_const.div ((continuousAt_apply i p).mul (continuousAt_apply j p))
      (mul_pos (hp i) (hp j)).ne'

/-- Continuity limit of `conFisherHessian` as $p \to \pi$ (`main.tex` lines 1478–1506). -/
theorem tendsto_conFisherHessian_at_target [DecidableEq V] (ω Θ : Matrix V V ℝ) {π : V → ℝ}
    (hπ : ∀ i, 0 < π i) :
    Filter.Tendsto (conFisherHessian ω Θ π) (nhds π)
      (nhds (Matrix.diagonal (fun i ↦ (π i)⁻¹) * onsagerMatrix ω Θ *
        Matrix.diagonal (fun i ↦ (π i)⁻¹))) := by
  rw [← conFisherHessian_at_target ω Θ (fun i ↦ (hπ i).ne')]
  exact continuousAt_conFisherHessian ω Θ hπ hπ

/-- Radial null-direction identity $\mathrm{D}^2\mathrm{I}_{\mathrm{con}}(\pi \| \pi)\,\pi = 0$. -/
theorem conFisherHessian_at_target_mulVec_self_eq_zero [DecidableEq V] (ω Θ : Matrix V V ℝ)
    {π : V → ℝ} (hπ : ∀ i, π i ≠ 0) :
    conFisherHessian ω Θ π π *ᵥ π = 0 := by
  rw [conFisherHessian_at_target ω Θ hπ, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  have hdiag_π : Matrix.diagonal (fun i ↦ (π i)⁻¹) *ᵥ π = (1 : V → ℝ) := by
    ext i; simp [Matrix.mulVec_diagonal, inv_mul_cancel₀ (hπ i)]
  have hK1 : onsagerMatrix ω Θ *ᵥ (1 : V → ℝ) = 0 := by
    ext i; simpa [Matrix.mulVec, dotProduct] using onsagerMatrix_row_sum ω Θ i
  rw [hdiag_π, hK1, Matrix.mulVec_zero]

private lemma covariancePseudoInverse_mulVec_mem_simplexTangent [DecidableEq V] {π : V → ℝ}
    {Q Θ : Matrix V V ℝ} (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j) (x : V → ℝ) :
    (onsagerMatrix (edgeWeight π Q) Θ).covariancePseudoInverse *ᵥ x ∈ simplexTangent V := by
  set K := onsagerMatrix (edgeWeight π Q) Θ
  rw [mem_simplexTangent_iff, ← Matrix.vecMul_transpose, (isSymm_covariancePseudoInverse K).eq]
  have hrow : ∀ i, ∑ j, K.covariancePseudoInverse i j = 0 := fun i ↦ by
    have h10 : K.covariancePseudoInverse *ᵥ (1 : V → ℝ) = 0 :=
      (Set.ext_iff.mp (setOf_mulVec_covariancePseudoInverse_onsagerMatrix hπ hIrr hRev hΘsymm
        hΘpos) 1).mpr (Submodule.mem_span_singleton_self _)
    simpa [Matrix.mulVec, dotProduct] using congrFun h10 i
  change ∑ i, (x ᵥ* K.covariancePseudoInverse) i = 0
  simp only [Matrix.vecMul, dotProduct]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.mul_sum, hrow j, mul_zero]

/-- Strict positivity $\pi \cdot (K^\dagger \pi) > 0$ whenever $\pi \notin
\mathrm{span}(\mathbbm{1})$. -/
theorem dotProduct_mulVec_covariancePseudoInverse_self_pos_of_not_mem_span_one [DecidableEq V]
    {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j)
    (hπ_nconst : π ∉ Submodule.span ℝ {(1 : V → ℝ)}) :
    0 < π ⬝ᵥ ((onsagerMatrix (edgeWeight π Q) Θ).covariancePseudoInverse *ᵥ π) := by
  set K := onsagerMatrix (edgeWeight π Q) Θ
  set u : V → ℝ := K.covariancePseudoInverse *ᵥ π
  have hu_ne : u ≠ 0 := fun hu0 ↦ hπ_nconst <|
    (Set.ext_iff.mp (setOf_mulVec_covariancePseudoInverse_onsagerMatrix hπ hIrr hRev hΘsymm
      hΘpos) π).mp hu0
  have hquad : π ⬝ᵥ u = u ⬝ᵥ (K *ᵥ u) := by
    calc π ⬝ᵥ u = π ⬝ᵥ ((K.covariancePseudoInverse * K * K.covariancePseudoInverse) *ᵥ π) := by
          rw [Matrix.covariancePseudoInverse_mul_self_mul K]
      _ = (π ᵥ* K.covariancePseudoInverse) ⬝ᵥ (K *ᵥ u) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec]
      _ = u ⬝ᵥ (K *ᵥ u) := by
          rw [← Matrix.mulVec_transpose, (isSymm_covariancePseudoInverse K).eq]
  rw [hquad]
  exact dotProduct_mulVec_onsagerMatrix_pos_of_mem_simplexTangent hπ hIrr hRev hΘsymm hΘpos
    (covariancePseudoInverse_mulVec_mem_simplexTangent hπ hIrr hRev hΘsymm hΘpos π) hu_ne

/-- Failure of the literal ambient $\mathbb{R}^V$ Loewner inequality
$\mathrm{D}^2\mathrm{I}_{\mathrm{con}}(\pi \| \pi) \succeq \lambda K^\dagger$ whenever $\pi$ is
non-uniform ($\pi \notin \mathrm{span}(\mathbbm{1})$) and $\lambda > 0$: evaluating along $\pi$
gives $\pi \cdot ((\mathrm{D}^2\mathrm{I}_{\mathrm{con}}(\pi \| \pi) - \lambda K^\dagger)\pi) =
-\lambda\,(\pi \cdot (K^\dagger \pi)) < 0$, which is why `exists_pos_conFisherHessian_at_target_ge`
restricts the inequality to `simplexTangent V` ($\mathbbm{1}^\perp$). -/
theorem not_posSemidef_conFisherHessian_at_target_sub_smul_covariancePseudoInverse [DecidableEq V]
    {π : V → ℝ} {Q Θ : Matrix V V ℝ} {lam : ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j)
    (hπ_nconst : π ∉ Submodule.span ℝ {(1 : V → ℝ)}) (hlam : 0 < lam) :
    let K := onsagerMatrix (edgeWeight π Q) Θ
    let H₀ := conFisherHessian (edgeWeight π Q) Θ π π
    ¬ (H₀ - lam • K.covariancePseudoInverse).PosSemidef := by
  intro K H₀ hpsd
  have hnn : 0 ≤ π ⬝ᵥ ((H₀ - lam • K.covariancePseudoInverse) *ᵥ π) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg π
  have hH0 : H₀ *ᵥ π = 0 :=
    conFisherHessian_at_target_mulVec_self_eq_zero (edgeWeight π Q) Θ fun i ↦ (hπ i).ne'
  have hquad : π ⬝ᵥ ((H₀ - lam • K.covariancePseudoInverse) *ᵥ π) =
      -(lam * (π ⬝ᵥ (K.covariancePseudoInverse *ᵥ π))) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hH0,
      dotProduct_zero, zero_sub]
  have hpos : 0 < lam * (π ⬝ᵥ (K.covariancePseudoInverse *ᵥ π)) :=
    mul_pos hlam (dotProduct_mulVec_covariancePseudoInverse_self_pos_of_not_mem_span_one
      hπ hIrr hRev hΘsymm hΘpos hπ_nconst)
  linarith

end ConFisherBregmanAndHessian

/-! ### 2. Rayleigh quotient, $(|V| - 1) \times (|V| - 1)$ SVD factor, and target positivity -/

section RayleighQuotientAndLambdaStrong

private lemma dotProduct_self_pos {W : Type*} [Fintype W] {v : W → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩

/-- Smallest eigenvalue $\lambda_{\min}(A) = \min_{i \in W} \lambda_i(A)$ of a real symmetric
matrix $A \in \mathbb{R}^{W \times W}$ on a nonempty finite index type $W$. -/
@[nolint defsWithUnderscore]
noncomputable def minSymmEigenvalue {W : Type*} [Fintype W] [Nonempty W] {A : Matrix W W ℝ}
    (hA : A.IsSymm) : ℝ :=
  let _ := Classical.decEq W
  Finset.univ.inf' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues

/-- Quadratic Rayleigh lower bound $\lambda_{\min}(A)\,(v \cdot v) \le v \cdot (A v)$. -/
theorem minSymmEigenvalue_mul_le_dotProduct_mulVec {W : Type*} [Fintype W] [Nonempty W]
    {A : Matrix W W ℝ} (hA : A.IsSymm) (v : W → ℝ) :
    minSymmEigenvalue hA * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
  let _ := Classical.decEq W
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  have hle : minSymmEigenvalue hA • (1 : Matrix W W ℝ) ≤ A := by
    rw [← Algebra.algebraMap_eq_smul_one,
      algebraMap_le_iff_le_spectrum hH.isSelfAdjoint, hH.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)
  have hnn := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hnn
  linarith

/-- Rayleigh-quotient lower bound $\lambda_{\min}(A) \le (v \cdot (A v)) / (v \cdot v)$ for
$v \ne 0$. -/
theorem minSymmEigenvalue_le_rayleigh {W : Type*} [Fintype W] [Nonempty W]
    {A : Matrix W W ℝ} (hA : A.IsSymm) {v : W → ℝ} (hv : v ≠ 0) :
    minSymmEigenvalue hA ≤ (v ⬝ᵥ (A *ᵥ v)) / (v ⬝ᵥ v) :=
  (le_div_iff₀ (dotProduct_self_pos hv)).mpr (minSymmEigenvalue_mul_le_dotProduct_mulVec hA v)

/-- Attainment of `minSymmEigenvalue hA` by a unit eigenvector $v \in \mathbb{R}^W$. -/
theorem exists_rayleigh_eq_minSymmEigenvalue {W : Type*} [Fintype W] [Nonempty W]
    {A : Matrix W W ℝ} (hA : A.IsSymm) :
    ∃ v : W → ℝ, v ≠ 0 ∧ v ⬝ᵥ v = 1 ∧ (v ⬝ᵥ (A *ᵥ v)) / (v ⬝ᵥ v) = minSymmEigenvalue hA := by
  let _ := Classical.decEq W
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
  set v : W → ℝ := (hH.eigenvectorBasis i₀).ofLp
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 : @inner ℝ _ _ (hH.eigenvectorBasis i₀) (hH.eigenvectorBasis i₀) = 1 := by
      rw [real_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.1 i₀, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1; exact h1
  refine ⟨v, fun h0 ↦ by simp [h0] at hv_norm, hv_norm, ?_⟩
  have hmul : A *ᵥ v = (minSymmEigenvalue hA) • v := by
    rw [show minSymmEigenvalue hA = hH.eigenvalues i₀ from hi₀]; exact hH.mulVec_eigenvectorBasis i₀
  rw [hmul, dotProduct_smul, smul_eq_mul, hv_norm, mul_one, div_one]

/-- Every positive-definite symmetric matrix on a nonempty finite index type has strictly positive
`minSymmEigenvalue`. -/
theorem minSymmEigenvalue_pos_of_posDef {W : Type*} [Fintype W] [Nonempty W]
    {A : Matrix W W ℝ} (hA : A.IsSymm) (hPos : A.PosDef) :
    0 < minSymmEigenvalue hA := by
  let _ := Classical.decEq W
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hPos.eigenvalues_pos i

section ReducedOnsagerFactor
variable {V : Type*} [Fintype V]

private noncomputable def symmEigBasis {K : Matrix V V ℝ} (hK : K.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
  let _ := Classical.decEq V
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hK).eigenvectorBasis
    (n := Fintype.card V) finrank_euclideanSpace

private noncomputable def symmEigVal {K : Matrix V V ℝ} (hK : K.IsHermitian) :
    Fin (Fintype.card V) → ℝ :=
  let _ := Classical.decEq V
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hK).eigenvalues
    (n := Fintype.card V) finrank_euclideanSpace

/-- Reduced $(|V| - 1)$-column square-root spectral factor
$\widehat{U}\sqrt{\widehat{\Sigma}} \in \mathbb{R}^{V \times \mathrm{Fin}(|V| - 1)}$ of $K$. -/
@[nolint defsWithUnderscore]
noncomputable def onsagerReducedFactor (K : Matrix V V ℝ) :
    Matrix V (Fin (Fintype.card V - 1)) ℝ :=
  let _ := Classical.decEq V
  if hK : K.IsHermitian then
    Matrix.of fun i (j : Fin (Fintype.card V - 1)) ↦
      (symmEigBasis hK ⟨j.1, by omega⟩).ofLp i * Real.sqrt (symmEigVal hK ⟨j.1, by omega⟩)
  else 0

/-- Definitional expansion of `onsagerReducedFactor` for a symmetric matrix $K$. -/
lemma onsagerReducedFactor_def {K : Matrix V V ℝ} (hK : K.IsSymm) :
    onsagerReducedFactor K =
      let _ := Classical.decEq V
      let hKH := Matrix.isHermitian_iff_isSymm.mpr hK
      Matrix.of fun i (j : Fin (Fintype.card V - 1)) ↦
        ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hKH).eigenvectorBasis
          (n := Fintype.card V) finrank_euclideanSpace ⟨j.1, by omega⟩).ofLp i *
          Real.sqrt ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hKH).eigenvalues
            (n := Fintype.card V) finrank_euclideanSpace ⟨j.1, by omega⟩) := by
  unfold onsagerReducedFactor; split_ifs with h
  · rfl
  · exact absurd (Matrix.isHermitian_iff_isSymm.mpr hK) h

private lemma onsager_eigenbasis_props {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j) :
    let hKH := Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_onsagerMatrix (isSymm_edgeWeight hRev) hΘsymm)
    (∀ k, 0 ≤ symmEigVal hKH k) ∧
    (∀ j : Fin (Fintype.card V - 1), 0 < symmEigVal hKH ⟨j.1, by omega⟩) ∧
    (∀ j : Fin (Fintype.card V - 1), (symmEigBasis hKH ⟨j.1, by omega⟩).ofLp ∈ simplexTangent V) ∧
    (∀ k : Fin (Fintype.card V), k.1 = Fintype.card V - 1 → symmEigVal hKH k = 0) := by
  classical
  set K := onsagerMatrix (edgeWeight π Q) Θ
  have hKsymm := isSymm_onsagerMatrix (isSymm_edgeWeight hRev) hΘsymm
  have hKH : K.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hKsymm
  have hKpsd := posSemidef_onsagerMatrix (fun i ↦ (hπ i).le) hIrr.isMarkovGenerator hRev hΘsymm
    (fun i j hij ↦ (hΘpos i j hij).le)
  let hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hKH
  have hmul : ∀ k, K *ᵥ (symmEigBasis hKH k).ofLp = symmEigVal hKH k • (symmEigBasis hKH k).ofLp :=
    fun k ↦ by
      dsimp only [symmEigBasis, symmEigVal]
      have h := congrArg WithLp.ofLp (hSym.apply_eigenvectorBasis finrank_euclideanSpace k)
      change (Matrix.toLpLin 2 2 K ((hSym.eigenvectorBasis finrank_euclideanSpace) k)).ofLp = _ at h
      rwa [Matrix.toLpLin_apply] at h
  have hunit : ∀ k, (symmEigBasis hKH k).ofLp ⬝ᵥ (symmEigBasis hKH k).ofLp = 1 := fun k ↦ by
    have h1 : @inner ℝ _ _ (symmEigBasis hKH k) (symmEigBasis hKH k) = 1 := by
      rw [real_inner_self_eq_norm_sq, (symmEigBasis hKH).orthonormal.1 k, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1; exact h1
  have horth : ∀ k l, k ≠ l → (symmEigBasis hKH k).ofLp ⬝ᵥ (symmEigBasis hKH l).ofLp = 0 :=
    fun k l hkl ↦ by
      simpa [EuclideanSpace.inner_eq_star_dotProduct] using
        (symmEigBasis hKH).orthonormal.2 hkl.symm
  have hσ_nn : ∀ k, 0 ≤ symmEigVal hKH k := fun k ↦ by
    have hnn := hKpsd.dotProduct_mulVec_nonneg (symmEigBasis hKH k).ofLp
    change 0 ≤ (symmEigBasis hKH k).ofLp ⬝ᵥ (K *ᵥ (symmEigBasis hKH k).ofLp) at hnn
    rw [hmul k, dotProduct_smul, smul_eq_mul, hunit k, mul_one] at hnn; exact hnn
  have hσ_zero_iff : ∀ k, symmEigVal hKH k = 0 ↔
      (symmEigBasis hKH k).ofLp ∈ Submodule.span ℝ {(1 : V → ℝ)} := fun k ↦ by
    rw [← SetLike.mem_coe, ← setOf_mulVec_onsagerMatrix_eq_zero hπ hIrr hRev hΘsymm hΘpos]
    change symmEigVal hKH k = 0 ↔ K *ᵥ (symmEigBasis hKH k).ofLp = 0
    rw [hmul k]
    refine ⟨fun h0 ↦ by rw [h0, zero_smul], fun h0 ↦ ?_⟩
    have hdot : symmEigVal hKH k * 1 = 0 := by
      rw [← hunit k, ← smul_eq_mul, ← dotProduct_smul, h0, dotProduct_zero]
    exact mul_one (symmEigVal hKH k) ▸ hdot
  have hanti : Antitone (symmEigVal hKH) :=
    LinearMap.IsSymmetric.eigenvalues_antitone hSym finrank_euclideanSpace
  have hex_zero : ∀ (_ : Nonempty V), ∃ k₀, symmEigVal hKH k₀ = 0 := fun hNE ↦ by
    by_contra! hall
    obtain ⟨i₀⟩ := hNE
    have h1_ne : WithLp.toLp 2 (1 : V → ℝ) ≠ 0 :=
      fun h0 ↦ one_ne_zero (congrFun (congrArg WithLp.ofLp h0) i₀)
    have hcoeff0 : ∀ k, @inner ℝ _ _ (symmEigBasis hKH k) (WithLp.toLp 2 (1 : V → ℝ)) = 0 :=
      fun k ↦ by
      have hk1 : @inner ℝ _ _ (symmEigBasis hKH k) (WithLp.toLp 2 (1 : V → ℝ)) *
          symmEigVal hKH k = 0 := by
        calc @inner ℝ _ _ (symmEigBasis hKH k) (WithLp.toLp 2 (1 : V → ℝ)) * symmEigVal hKH k
            = (1 : V → ℝ) ⬝ᵥ (K *ᵥ (symmEigBasis hKH k).ofLp) := by
              rw [hmul k, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_smul,
                smul_eq_mul, mul_comm]
          _ = ((1 : V → ℝ) ᵥ* K) ⬝ᵥ (symmEigBasis hKH k).ofLp :=
              Matrix.dotProduct_mulVec (1 : V → ℝ) K (symmEigBasis hKH k).ofLp
          _ = 0 := by
              have h1K : (1 : V → ℝ) ᵥ* K = 0 := by
                rw [← Matrix.mulVec_transpose, hKsymm.eq]
                ext i; simpa [Matrix.mulVec, dotProduct] using onsagerMatrix_row_sum _ _ i
              rw [h1K, zero_dotProduct]
      exact (mul_eq_zero.mp hk1).resolve_right (hall k)
    exact h1_ne (((symmEigBasis hKH).sum_repr' (WithLp.toLp 2 (1 : V → ℝ))).symm.trans
      (Finset.sum_eq_zero fun k _ ↦ by rw [hcoeff0 k, zero_smul]))
  have huniq_zero : ∀ k₁ k₂, symmEigVal hKH k₁ = 0 → symmEigVal hKH k₂ = 0 → k₁ = k₂ :=
    fun k₁ k₂ hk₁ hk₂ ↦ by
      by_contra hne
      obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp ((hσ_zero_iff k₁).mp hk₁)
      obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp ((hσ_zero_iff k₂).mp hk₂)
      have h0 := horth k₁ k₂ hne; have h1 := hunit k₁; have h2 := hunit k₂
      rw [← hc₁] at h0 h1; rw [← hc₂] at h0 h2
      simp only [dotProduct, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h0 h1 h2
      rcases mul_eq_zero.mp (h0 : (Fintype.card V : ℝ) * (c₁ * c₂) = 0) with hn0 | hc12
      · rw [hn0, zero_mul] at h1; exact zero_ne_one h1
      · rcases mul_eq_zero.mp hc12 with rfl | rfl
        · rw [mul_zero, mul_zero] at h1; exact zero_ne_one h1
        · rw [mul_zero, mul_zero] at h2; exact zero_ne_one h2
  have hlast_zero : ∀ k : Fin (Fintype.card V), k.1 = Fintype.card V - 1 → symmEigVal hKH k = 0 :=
    fun k hk ↦ by
      have := k.isLt
      obtain ⟨k₀, hk₀⟩ := hex_zero (Fintype.card_pos_iff.mp (by omega))
      have := k₀.isLt
      linarith [hσ_nn k, hanti (Fin.le_def.mpr (by omega) : k₀ ≤ k)]
  have hj_pos : ∀ j : Fin (Fintype.card V - 1), 0 < symmEigVal hKH ⟨j.1, by omega⟩ := fun j ↦ by
    have := j.isLt
    set j' : Fin (Fintype.card V) := ⟨j.1, by omega⟩
    set last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
    have hj_ne : j' ≠ last := fun heq ↦ by
      have := congrArg Fin.val heq; dsimp [j', last] at this; omega
    exact lt_of_le_of_ne (hσ_nn j')
      (Ne.symm fun h0 ↦ hj_ne (huniq_zero j' last h0 (hlast_zero last rfl)))
  have hj_tan : ∀ j : Fin (Fintype.card V - 1),
      (symmEigBasis hKH ⟨j.1, by omega⟩).ofLp ∈ simplexTangent V := fun j ↦ by
    rw [mem_simplexTangent_iff]
    set j' : Fin (Fintype.card V) := ⟨j.1, by omega⟩
    have hsumK : ∑ i, (K *ᵥ (symmEigBasis hKH j').ofLp) i = 0 := by
      rw [← Matrix.vecMul_transpose, hKsymm.eq]; simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [← Finset.mul_sum, onsagerMatrix_row_sum, mul_zero]
    rw [hmul j'] at hsumK; simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsumK
    exact (mul_eq_zero.mp hsumK).resolve_left (hj_pos j).ne'
  exact ⟨hσ_nn, hj_pos, hj_tan, hlast_zero⟩

/-- Reduced SVD factorization `onsagerReducedFactor K * (onsagerReducedFactor K)ᵀ = K`. -/
theorem onsagerReducedFactor_mul_transpose {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j) :
    let K := onsagerMatrix (edgeWeight π Q) Θ
    onsagerReducedFactor K * (onsagerReducedFactor K)ᵀ = K := by
  classical
  dsimp only
  set K := onsagerMatrix (edgeWeight π Q) Θ
  have hKH : K.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_onsagerMatrix (isSymm_edgeWeight hRev) hΘsymm)
  obtain ⟨hσ_nn, _, _, hlast_zero⟩ := onsager_eigenbasis_props hπ hIrr hRev hΘsymm hΘpos
  have hdef : onsagerReducedFactor K = Matrix.of fun i (j : Fin (Fintype.card V - 1)) ↦
      (symmEigBasis hKH ⟨j.1, by omega⟩).ofLp i * Real.sqrt (symmEigVal hKH ⟨j.1, by omega⟩) := by
    unfold onsagerReducedFactor; split_ifs; rfl
  rw [hdef]
  apply Matrix.toLin'.injective <| LinearMap.ext fun y ↦ funext fun i ↦ ?_
  simp only [Matrix.toLin'_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct]
  have hlhs : ∑ l, (∑ j : Fin (Fintype.card V - 1),
        ((symmEigBasis hKH ⟨j.1, by omega⟩).ofLp i * Real.sqrt (symmEigVal hKH ⟨j.1, by omega⟩)) *
          ((symmEigBasis hKH ⟨j.1, by omega⟩).ofLp l *
            Real.sqrt (symmEigVal hKH ⟨j.1, by omega⟩))) * y l =
      ∑ j : Fin (Fintype.card V - 1), symmEigVal hKH ⟨j.1, by omega⟩ *
        ((symmEigBasis hKH ⟨j.1, by omega⟩).ofLp ⬝ᵥ y) *
          (symmEigBasis hKH ⟨j.1, by omega⟩).ofLp i := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq := Real.mul_self_sqrt (hσ_nn ⟨j.1, by omega⟩)
    calc ∑ l, ((symmEigBasis hKH ⟨j.1, by omega⟩).ofLp i *
            Real.sqrt (symmEigVal hKH ⟨j.1, by omega⟩)) *
            ((symmEigBasis hKH ⟨j.1, by omega⟩).ofLp l *
              Real.sqrt (symmEigVal hKH ⟨j.1, by omega⟩)) * y l
        = ∑ l, (Real.sqrt (symmEigVal hKH ⟨j.1, by omega⟩) *
            Real.sqrt (symmEigVal hKH ⟨j.1, by omega⟩)) *
            ((symmEigBasis hKH ⟨j.1, by omega⟩).ofLp l * y l) *
            (symmEigBasis hKH ⟨j.1, by omega⟩).ofLp i := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by simp_rw [hsq, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [hlhs]
  have hfull : ∑ k : Fin (Fintype.card V),
      symmEigVal hKH k * ((symmEigBasis hKH k).ofLp ⬝ᵥ y) * (symmEigBasis hKH k).ofLp i =
        (K *ᵥ y) i := by
    have hKy := congrArg (fun z ↦ (Matrix.toLpLin 2 2 K z).ofLp i)
      ((symmEigBasis hKH).sum_repr' (WithLp.toLp 2 y))
    simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.toLpLin_apply] at hKy
    rw [← hKy]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hap : K *ᵥ (symmEigBasis hKH k).ofLp =
        symmEigVal hKH k • (symmEigBasis hKH k).ofLp := by
      have h := congrArg WithLp.ofLp
        ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hKH).apply_eigenvectorBasis
          finrank_euclideanSpace k)
      change (Matrix.toLpLin 2 2 K (symmEigBasis hKH k)).ofLp = _ at h
      rwa [Matrix.toLpLin_apply] at h
    rw [hap, Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm]; ring
  change _ = (K *ᵥ y) i; rw [← hfull]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · exact (Fintype.card_eq_zero_iff.mp h0).elim i
  · set last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last), hlast_zero last rfl, zero_mul,
      zero_mul, zero_add]
    exact Finset.sum_bij (fun (j : Fin (Fintype.card V - 1)) _ ↦ (⟨j.1, by omega⟩ : Fin _))
      (fun j _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg Fin.val h; dsimp [last] at this; omega, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun k hk ↦ ⟨⟨k.1, by
        have : k.1 ≠ Fintype.card V - 1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
        omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)

private lemma transpose_mul_onsagerReducedFactor {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j) :
    let K := onsagerMatrix (edgeWeight π Q) Θ
    let hKH := Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_onsagerMatrix (isSymm_edgeWeight hRev) hΘsymm)
    (onsagerReducedFactor K)ᵀ * onsagerReducedFactor K =
      Matrix.diagonal fun j : Fin (Fintype.card V - 1) ↦ symmEigVal hKH ⟨j.1, by omega⟩ := by
  dsimp only
  set K := onsagerMatrix (edgeWeight π Q) Θ
  have hKH : K.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_onsagerMatrix (isSymm_edgeWeight hRev) hΘsymm)
  obtain ⟨hσ_nn, _, _, _⟩ := onsager_eigenbasis_props hπ hIrr hRev hΘsymm hΘpos
  have hdef : onsagerReducedFactor K = Matrix.of fun i (j : Fin (Fintype.card V - 1)) ↦
      (symmEigBasis hKH ⟨j.1, by omega⟩).ofLp i * Real.sqrt (symmEigVal hKH ⟨j.1, by omega⟩) := by
    unfold onsagerReducedFactor; split_ifs; rfl
  rw [hdef]; ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply]
  have hpull : ∑ i, ((symmEigBasis hKH ⟨j₁.1, by omega⟩).ofLp i *
        Real.sqrt (symmEigVal hKH ⟨j₁.1, by omega⟩)) *
        ((symmEigBasis hKH ⟨j₂.1, by omega⟩).ofLp i *
          Real.sqrt (symmEigVal hKH ⟨j₂.1, by omega⟩)) =
      Real.sqrt (symmEigVal hKH ⟨j₁.1, by omega⟩) *
        Real.sqrt (symmEigVal hKH ⟨j₂.1, by omega⟩) *
        ((symmEigBasis hKH ⟨j₁.1, by omega⟩).ofLp ⬝ᵥ
          (symmEigBasis hKH ⟨j₂.1, by omega⟩).ofLp) := by
    simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull]; by_cases hj : j₁ = j₂
  · subst hj; simp only [↓reduceIte]
    have h1 : @inner ℝ _ _ (symmEigBasis hKH ⟨j₁.1, by omega⟩)
        (symmEigBasis hKH ⟨j₁.1, by omega⟩) = 1 := by
      rw [real_inner_self_eq_norm_sq, (symmEigBasis hKH).orthonormal.1 _, one_pow]
    have hdot : (symmEigBasis hKH ⟨j₁.1, by omega⟩).ofLp ⬝ᵥ
        (symmEigBasis hKH ⟨j₁.1, by omega⟩).ofLp = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1; exact h1
    rw [hdot, mul_one, Real.mul_self_sqrt (hσ_nn _)]
  · simp only [hj, ↓reduceIte]
    have hne : (⟨j₁.1, by omega⟩ : Fin (Fintype.card V)) ≠ ⟨j₂.1, by omega⟩ :=
      fun h ↦ hj (Fin.ext (by simpa using congrArg Fin.val h))
    have hdot : (symmEigBasis hKH ⟨j₁.1, by omega⟩).ofLp ⬝ᵥ
        (symmEigBasis hKH ⟨j₂.1, by omega⟩).ofLp = 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct] using
        (symmEigBasis hKH).orthonormal.2 hne.symm
    rw [hdot, mul_zero]

/-- Full column rank (injectivity of `mulVec`) of `onsagerReducedFactor K`. -/
theorem mulVec_onsagerReducedFactor_injective {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j) :
    Function.Injective (onsagerReducedFactor (onsagerMatrix (edgeWeight π Q) Θ)).mulVec := by
  set K := onsagerMatrix (edgeWeight π Q) Θ
  obtain ⟨_, hj_pos, _, _⟩ := onsager_eigenbasis_props hπ hIrr hRev hΘsymm hΘpos
  have hgram := transpose_mul_onsagerReducedFactor hπ hIrr hRev hΘsymm hΘpos
  intro x y hxy
  have hmul : ((onsagerReducedFactor K)ᵀ * onsagerReducedFactor K) *ᵥ (x - y) = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hxy, sub_self, Matrix.mulVec_zero]
  rw [hgram] at hmul; ext j
  have hj := congrFun hmul j
  simp only [Matrix.mulVec_diagonal, Pi.sub_apply, Pi.zero_apply, mul_eq_zero] at hj
  linarith [hj.resolve_left (hj_pos j).ne']

/-- Surjectivity of $\psi \mapsto \psi \mathbin{{}_v*} \widehat{U}\sqrt{\widehat{\Sigma}}$ from
`simplexTangent V` onto $\mathbb{R}^{|V| - 1}$. -/
theorem surjective_vecMul_onsagerReducedFactor_on_simplexTangent {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j)
    (φ : Fin (Fintype.card V - 1) → ℝ) :
    ∃ ψ ∈ simplexTangent V,
      ψ ᵥ* onsagerReducedFactor (onsagerMatrix (edgeWeight π Q) Θ) = φ := by
  set K := onsagerMatrix (edgeWeight π Q) Θ
  have hKH : K.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_onsagerMatrix (isSymm_edgeWeight hRev) hΘsymm)
  obtain ⟨_, hj_pos, hj_tan, _⟩ := onsager_eigenbasis_props hπ hIrr hRev hΘsymm hΘpos
  set w : Fin (Fintype.card V - 1) → ℝ := fun j ↦ φ j / symmEigVal hKH ⟨j.1, by omega⟩
  set ψ : V → ℝ := onsagerReducedFactor K *ᵥ w
  have hdef : onsagerReducedFactor K = Matrix.of fun i (j : Fin (Fintype.card V - 1)) ↦
      (symmEigBasis hKH ⟨j.1, by omega⟩).ofLp i * Real.sqrt (symmEigVal hKH ⟨j.1, by omega⟩) := by
    unfold onsagerReducedFactor; split_ifs; rfl
  have hψ_tan : ψ ∈ simplexTangent V := by
    dsimp only [ψ]; rw [hdef, mem_simplexTangent_iff]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hpull : ∑ i, (symmEigBasis hKH ⟨j.1, by omega⟩).ofLp i *
          Real.sqrt (symmEigVal hKH ⟨j.1, by omega⟩) * w j =
        (Real.sqrt (symmEigVal hKH ⟨j.1, by omega⟩) * w j) *
          ∑ i, (symmEigBasis hKH ⟨j.1, by omega⟩).ofLp i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull, mem_simplexTangent_iff.mp (hj_tan j), mul_zero]
  refine ⟨ψ, hψ_tan, ?_⟩
  rw [← Matrix.mulVec_transpose]
  dsimp only [ψ]
  rw [Matrix.mulVec_mulVec, transpose_mul_onsagerReducedFactor hπ hIrr hRev hΘsymm hΘpos]
  ext j; simp only [Matrix.mulVec_diagonal, w]; exact mul_div_cancel₀ (φ j) (hj_pos j).ne'

/-- Exact Rayleigh-quotient to reduced-eigenvalue equivalence on `simplexTangent V`. -/
theorem rayleigh_onsager_eq_minSymmEigenvalue [Nontrivial V] {π : V → ℝ} {Q Θ H : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j) (hHsymm : H.IsSymm) :
    let K := onsagerMatrix (edgeWeight π Q) Θ
    let F := onsagerReducedFactor K
    have : Nonempty (Fin (Fintype.card V - 1)) :=
      ⟨⟨0, by have := Fintype.one_lt_card (α := V); omega⟩⟩
    have hRsymm : (Fᵀ * H * F).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hHsymm.eq, Matrix.mul_assoc]
    (∀ ψ ∈ simplexTangent V, ψ ≠ 0 →
      minSymmEigenvalue hRsymm ≤ ((ψ ᵥ* K) ⬝ᵥ (H *ᵥ (K *ᵥ ψ))) / (ψ ⬝ᵥ (K *ᵥ ψ))) ∧
    ∃ ψ ∈ simplexTangent V, ψ ≠ 0 ∧
      ((ψ ᵥ* K) ⬝ᵥ (H *ᵥ (K *ᵥ ψ))) / (ψ ⬝ᵥ (K *ᵥ ψ)) = minSymmEigenvalue hRsymm := by
  dsimp only
  set K := onsagerMatrix (edgeWeight π Q) Θ
  set F := onsagerReducedFactor K
  let _ : Nonempty (Fin (Fintype.card V - 1)) :=
    ⟨⟨0, by have := Fintype.one_lt_card (α := V); omega⟩⟩
  have hKsymm := isSymm_onsagerMatrix (isSymm_edgeWeight hRev) hΘsymm
  have hRsymm : (Fᵀ * H * F).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hHsymm.eq, Matrix.mul_assoc]
  have hFFt : F * Fᵀ = K := onsagerReducedFactor_mul_transpose hπ hIrr hRev hΘsymm hΘpos
  have hident : ∀ ψ : V → ℝ,
      let φ := ψ ᵥ* F
      ψ ⬝ᵥ (K *ᵥ ψ) = φ ⬝ᵥ φ ∧ (ψ ᵥ* K) ⬝ᵥ (H *ᵥ (K *ᵥ ψ)) = φ ⬝ᵥ ((Fᵀ * H * F) *ᵥ φ) :=
    fun ψ ↦ by
      dsimp only
      set φ := ψ ᵥ* F
      have hKψ : K *ᵥ ψ = F *ᵥ φ := by rw [← hFFt, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
      have hψK : ψ ᵥ* K = F *ᵥ φ := by rw [← Matrix.mulVec_transpose, hKsymm.eq, hKψ]
      refine ⟨by rw [hKψ, Matrix.dotProduct_mulVec], ?_⟩
      rw [hψK, hKψ]
      calc (F *ᵥ φ) ⬝ᵥ (H *ᵥ (F *ᵥ φ))
          = (φ ᵥ* Fᵀ) ⬝ᵥ (H *ᵥ (F *ᵥ φ)) := by
            conv_lhs => arg 1; rw [← Matrix.transpose_transpose F, Matrix.mulVec_transpose]
        _ = φ ⬝ᵥ (Fᵀ *ᵥ (H *ᵥ (F *ᵥ φ))) := (Matrix.dotProduct_mulVec φ Fᵀ _).symm
        _ = φ ⬝ᵥ ((Fᵀ * H * F) *ᵥ φ) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  constructor
  · intro ψ hψ_tan hψ_ne
    obtain ⟨hq1, hq2⟩ := hident ψ
    have hφ_ne : ψ ᵥ* F ≠ 0 := fun h0 ↦
      (lt_irrefl (0 : ℝ)) (by
        have hpos := dotProduct_mulVec_onsagerMatrix_pos_of_mem_simplexTangent hπ hIrr hRev
          hΘsymm hΘpos hψ_tan hψ_ne
        rwa [hq1, h0, dotProduct_zero] at hpos)
    rw [hq1, hq2]; exact minSymmEigenvalue_le_rayleigh hRsymm hφ_ne
  · obtain ⟨φ₀, hφ₀_ne, _, hφ₀_eq⟩ := exists_rayleigh_eq_minSymmEigenvalue hRsymm
    obtain ⟨ψ₀, hψ₀_tan, hψ₀_φ⟩ := surjective_vecMul_onsagerReducedFactor_on_simplexTangent
      hπ hIrr hRev hΘsymm hΘpos φ₀
    obtain ⟨hq1, hq2⟩ := hident ψ₀
    exact ⟨ψ₀, hψ₀_tan, fun h0 ↦ hφ₀_ne (by rw [← hψ₀_φ, h0, Matrix.zero_vecMul]),
      by rw [hq1, hq2, hψ₀_φ, hφ₀_eq]⟩

/-- Strict positive definiteness of the reduced $(|V| - 1) \times (|V| - 1)$ equilibrium
`con-Fisher` Hessian matrix. -/
theorem posDef_reduced_conFisherHessian_at_target [Nontrivial V] [DecidableEq V]
    {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j) :
    let K := onsagerMatrix (edgeWeight π Q) Θ
    let F := onsagerReducedFactor K
    let R := Fᵀ * conFisherHessian (edgeWeight π Q) Θ π π * F
    have : Nonempty (Fin (Fintype.card V - 1)) :=
      ⟨⟨0, by have := Fintype.one_lt_card (α := V); omega⟩⟩
    ∃ hRsymm : R.IsSymm, R.PosDef ∧ 0 < minSymmEigenvalue hRsymm := by
  dsimp only
  set K := onsagerMatrix (edgeWeight π Q) Θ
  set F := onsagerReducedFactor K
  set H₀ := conFisherHessian (edgeWeight π Q) Θ π π
  set R := Fᵀ * H₀ * F
  let _ : Nonempty (Fin (Fintype.card V - 1)) :=
    ⟨⟨0, by have := Fintype.one_lt_card (α := V); omega⟩⟩
  have hH₀symm := isSymm_conFisherHessian (isSymm_edgeWeight hRev) hΘsymm π π
  have hRsymm : R.IsSymm := by
    rw [Matrix.IsSymm]; dsimp only [R]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hH₀symm.eq,
      Matrix.mul_assoc]
  set D := Matrix.diagonal (fun i ↦ (π i)⁻¹)
  set M := Fᵀ * D * F
  have hMsymm : M.IsSymm := by
    rw [Matrix.IsSymm]; dsimp only [M]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (Matrix.isSymm_diagonal _).eq, Matrix.mul_assoc]
  have hH₀_eq : H₀ = D * K * D := conFisherHessian_at_target _ _ (fun i ↦ (hπ.pos i).ne')
  have hFFt : F * Fᵀ = K := onsagerReducedFactor_mul_transpose hπ.pos hIrr hRev hΘsymm hΘpos
  have hR_eq_MM : R = M * M := by
    dsimp only [R, M]
    rw [hH₀_eq, ← hFFt]
    simp only [Matrix.mul_assoc]
  have hFinj := mulVec_onsagerReducedFactor_injective hπ.pos hIrr hRev hΘsymm hΘpos
  have hM_inj : ∀ x : Fin (Fintype.card V - 1) → ℝ, M *ᵥ x = 0 → x = 0 := fun x hx ↦ by
    have h0 : x ⬝ᵥ (M *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    set y : V → ℝ := F *ᵥ x
    have hy : x ⬝ᵥ (M *ᵥ x) = ∑ i, (π i)⁻¹ * y i ^ 2 := by
      have h1 : x ⬝ᵥ (M *ᵥ x) = y ⬝ᵥ (D *ᵥ y) := by
        dsimp only [M, y]
        calc x ⬝ᵥ ((Fᵀ * D * F) *ᵥ x)
            = x ⬝ᵥ (Fᵀ *ᵥ (D *ᵥ (F *ᵥ x))) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = (x ᵥ* Fᵀ) ⬝ᵥ (D *ᵥ (F *ᵥ x)) := Matrix.dotProduct_mulVec x Fᵀ _
          _ = (F *ᵥ x) ⬝ᵥ (D *ᵥ (F *ᵥ x)) := by
            rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      rw [h1]; simp only [D, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_diagonal]; ring
    rw [hy] at h0
    have hy0 : y = 0 := funext fun i ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
        mul_nonneg (inv_pos.mpr (hπ.pos l)).le (sq_nonneg _)).mp h0 i (Finset.mem_univ i)
      rw [mul_eq_zero, sq_eq_zero_iff] at hi
      exact hi.resolve_left (inv_pos.mpr (hπ.pos i)).ne'
    exact hFinj (by simpa [y] using hy0)
  have hRpos : R.PosDef :=
    Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hRsymm) fun x hx ↦ by
      have hdot : x ⬝ᵥ (R *ᵥ x) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
        rw [hR_eq_MM, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          hMsymm.eq]
      simpa [star_trivial, hdot] using dotProduct_self_pos (fun h0 ↦ hx (hM_inj x h0))
  exact ⟨hRsymm, hRpos, minSymmEigenvalue_pos_of_posDef hRsymm hRpos⟩

/-- Existence of $\lambda > 0$ such that $\mathrm{D}^2\mathrm{I}_{\mathrm{con}}(\pi \| \pi) \ge
\lambda K^\dagger$ on `simplexTangent V` and
$(K\,\mathrm{D}^2\mathrm{I}_{\mathrm{con}}(\pi \| \pi)\,K - \lambda K)$ is globally positive
semidefinite on $V \to \mathbb{R}$. -/
theorem exists_pos_conFisherHessian_at_target_ge [DecidableEq V] {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j) :
    let K := onsagerMatrix (edgeWeight π Q) Θ
    let H₀ := conFisherHessian (edgeWeight π Q) Θ π π
    ∃ lam > 0,
      (∀ v ∈ simplexTangent V, lam * (v ⬝ᵥ (K.covariancePseudoInverse *ᵥ v)) ≤ v ⬝ᵥ (H₀ *ᵥ v)) ∧
      (K * H₀ * K - lam • K).PosSemidef := by
  dsimp only
  set K := onsagerMatrix (edgeWeight π Q) Θ
  set H₀ := conFisherHessian (edgeWeight π Q) Θ π π
  have hH₀symm := isSymm_conFisherHessian (isSymm_edgeWeight hRev) hΘsymm π π
  have hpsd_of_tan : ∀ μ : ℝ,
      (∀ v ∈ simplexTangent V, μ * (v ⬝ᵥ (K.covariancePseudoInverse *ᵥ v)) ≤ v ⬝ᵥ (H₀ *ᵥ v)) →
        (K * H₀ * K - μ • K).PosSemidef := fun μ h ↦ by
    obtain ⟨heq1, heq2⟩ := tangent_hessian_ge_iff_cotangent_and_posSemidef (lam := μ)
      hπ.pos hIrr hRev hΘsymm hΘpos hH₀symm
    exact heq2.mp (heq1.mp h)
  by_cases hNontriv : Nontrivial V
  · let _ : Nontrivial V := hNontriv
    let _ : Nonempty (Fin (Fintype.card V - 1)) :=
      ⟨⟨0, by have := Fintype.one_lt_card (α := V); omega⟩⟩
    obtain ⟨hRsymm, _, hlam_pos⟩ := posDef_reduced_conFisherHessian_at_target hπ hIrr hRev
      hΘsymm hΘpos
    obtain ⟨hray_le, _⟩ := rayleigh_onsager_eq_minSymmEigenvalue hπ.pos hIrr hRev hΘsymm hΘpos
      hH₀symm
    set lam₀ : ℝ := minSymmEigenvalue hRsymm
    have htan : ∀ v ∈ simplexTangent V,
        lam₀ * (v ⬝ᵥ (K.covariancePseudoInverse *ᵥ v)) ≤ v ⬝ᵥ (H₀ *ᵥ v) := by
      intro v hv
      let _ : Nonempty V := hπ.nonempty
      have hKsymm := isSymm_onsagerMatrix (isSymm_edgeWeight hRev) hΘsymm
      have hKψ : K *ᵥ (K.covariancePseudoInverse *ᵥ v) = v := by
        rw [Matrix.mulVec_mulVec,
          onsagerMatrix_mul_covariancePseudoInverse hπ.pos hIrr hRev hΘsymm hΘpos,
          ← Matrix.vecMul_transpose, isSymm_tangentProjMatrix.eq, vecMul_tangentProjMatrix]
        exact tangentProj_eq_self_iff.mpr hv
      have hψK : (K.covariancePseudoInverse *ᵥ v) ᵥ* K = v := by
        rw [← Matrix.mulVec_transpose, hKsymm.eq, hKψ]
      by_cases hv0 : v = 0
      · subst hv0; simp
      · have hψ_ne : K.covariancePseudoInverse *ᵥ v ≠ 0 :=
          fun h0 ↦ hv0 (by rw [← hKψ, h0, Matrix.mulVec_zero])
        have hψ_tan := covariancePseudoInverse_mulVec_mem_simplexTangent hπ.pos hIrr hRev
          hΘsymm hΘpos v
        have hKpos := dotProduct_mulVec_onsagerMatrix_pos_of_mem_simplexTangent hπ.pos hIrr hRev
          hΘsymm hΘpos hψ_tan hψ_ne
        have hle : lam₀ * ((K.covariancePseudoInverse *ᵥ v) ⬝ᵥ
            (K *ᵥ (K.covariancePseudoInverse *ᵥ v))) ≤
            ((K.covariancePseudoInverse *ᵥ v) ᵥ* K) ⬝ᵥ
              (H₀ *ᵥ (K *ᵥ (K.covariancePseudoInverse *ᵥ v))) :=
          (le_div_iff₀ hKpos).mp (hray_le _ hψ_tan hψ_ne)
        have hquad : (K.covariancePseudoInverse *ᵥ v) ⬝ᵥ (K *ᵥ (K.covariancePseudoInverse *ᵥ v)) =
            v ⬝ᵥ (K.covariancePseudoInverse *ᵥ v) := by rw [hKψ, dotProduct_comm]
        rwa [hquad, hψK, hKψ] at hle
    exact ⟨lam₀, hlam_pos, htan, hpsd_of_tan lam₀ htan⟩
  · rw [not_nontrivial_iff_subsingleton] at hNontriv
    have htan : ∀ v ∈ simplexTangent V,
        (1 : ℝ) * (v ⬝ᵥ (K.covariancePseudoInverse *ᵥ v)) ≤ v ⬝ᵥ (H₀ *ᵥ v) := by
      intro v hv
      have hv0 : v = 0 := funext fun i ↦ by
        have hsum := mem_simplexTangent_iff.mp hv
        have huniv : (Finset.univ : Finset V) = {i} := by ext j; simp [Subsingleton.elim j i]
        rwa [huniv, Finset.sum_singleton] at hsum
      subst hv0; simp
    exact ⟨1, one_pos, htan, hpsd_of_tan 1 htan⟩

end ReducedOnsagerFactor
end RayleighQuotientAndLambdaStrong

end Papers.arxiv_2505_12599
