module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. V. Pletnev, "On the construction of a
   gradient method of quadratic optimization, optimal from the point of view of minimizing the
   distance to the exact solution", arXiv:2506.04866 (v1), https://arxiv.org/abs/2506.04866.
   Original paper copyright (c) 2025 N. V. Pletnev (© 2025 г. Н.В. Плетнев), licensed under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2506_04866.SpectralKrylov
public import Papers.arxiv_2506_04866.ZeroMomentMethod
public import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Infinite-Dimensional Diagonal `ℓ²(ℕ, ℝ)` Operators and Intended-Domain Spectral Models

Bounded diagonal multipliers `diagLpOp` and continuous affine operators `diagLpAffine` on
`ℓ²(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) 2`), with concrete infinite-dimensional spectral and composite
models for N. V. Pletnev (`arXiv:2506.04866v1`, Sections 3.4, 4, 5.1, 5.2, and 5.3), under
standard Lean axioms.

## Main declarations
* **`ℓ²(ℕ, ℝ)`**: `lpStdBasis`, `orthonormal_lp_single`, `summable_lp_sq`, `lp_norm_sq_eq_tsum`,
  `not_finiteDimensional_lp_nat_real`.
* **Diagonal operators**: `diagLpOp`, `diagLpOp_single`, `opNorm_diagLpOp`,
  `injective_diagLpOp_iff`, `adjoint_diagLpOp`, `gramOp_diagLpOp_apply`, `gramOp_diagLpOp_single`,
  `aeval_gramOp_diagLpOp_apply`, `isCompactOperator_diagLpOp_of_tendsto_zero`, `diagLpAffine`,
  `contLinear_diagLpAffine`, `quadLipConst_diagLpAffine`, `summable_diagLpOp_sq_mul_sub_sq`,
  `quadMisfit_diagLpAffine_eq_half_tsum`, `strongConvexOn_quadMisfit_diagLpAffine`.
* **Helmholtz model (Section 5.1)**: `helmholtzSingularVal`, `helmholtzRadicand_nonneg`,
  `helmholtzSingularVal_pos`, `helmholtzSingularVal_le_one`, `strictAnti_helmholtzSingularVal`,
  `tendsto_helmholtzSingularVal_zero`, `helmholtzSingularVal_sq`, `helmholtzSpectralAffine`,
  `gramOp_helmholtzSpectralAffine_single`, `injective_contLinear_helmholtzSpectralAffine`,
  `isCompactOperator_contLinear_helmholtzSpectralAffine`,
  `not_exists_antilipschitzWith_helmholtzSpectralAffine`,
  `tendsto_gradDescentIter_helmholtzSpectralAffine`, `exists_slow_krylov_helmholtzSpectralAffine`,
  `helmholtzSpectralAffine_inhomogeneous_witness`.
* **Heat model (Section 5.2)**: `heatSingularVal`, `heatSingularVal_pos`,
  `heatSingularVal_le_one`, `strictAnti_heatSingularVal`, `tendsto_heatSingularVal_zero`,
  `heatSingularVal_sq`, `heatSingularVal_strictAnti_kappa`, `heatSpectralAffine`,
  `gramOp_heatSpectralAffine_single`, `injective_contLinear_heatSpectralAffine`,
  `isCompactOperator_contLinear_heatSpectralAffine`,
  `not_exists_antilipschitzWith_heatSpectralAffine`, `tendsto_gradDescentIter_heatSpectralAffine`.
* **Composite model (Sections 3.4 & 5.3)**: `thermoComponentSingularVal`, `thermoCompositeModel`,
  `not_injective_contLinear_thermoCompositeModel`,
  `isCompactOperator_contLinear_thermoCompositeModel`,
  `injective_contLinear_piLpAffine_thermoCompositeModel`,
  `isCompactOperator_contLinear_piLpAffine_thermoCompositeModel`,
  `not_exists_antilipschitzWith_piLpAffine_thermoCompositeModel`,
  `thermoCompositeModel_nonvacuity`.
* **Strongly convex model (Section 4, Theorem 5)**: `strongConvexSingularVal`,
  `strongConvexSpectralAffine`, `quadLipConst_strongConvexSpectralAffine`,
  `strongConvexOn_quadMisfit_strongConvexSpectralAffine`,
  `norm_zeroMomentIter_strongConvexSpectralAffine_sub_sq_le`,
  `tendsto_zeroMomentIter_strongConvexSpectralAffine`, `strongConvexSpectralAffine_nonvacuity`.

## Source correspondence
* Sections 3.4 & 5.3 (`main.tex` lines 359–376, 890–960): `thermoCompositeModel`,
  `thermoCompositeModel_nonvacuity`.
* Section 4, Theorems 2, 5, 6 (`main.tex` lines 415–445, 485–495, 507–579): `diagLpOp`,
  `diagLpAffine`, `aeval_gramOp_diagLpOp_apply`, `isCompactOperator_diagLpOp_of_tendsto_zero`,
  `strongConvexOn_quadMisfit_diagLpAffine`, `strongConvexSpectralAffine_nonvacuity`.
* Section 5.1 (`main.tex` lines 586–605, 697–700):
  `helmholtzSingularVal`, `helmholtzSpectralAffine`, `gramOp_helmholtzSpectralAffine_single`,
  `helmholtzSpectralAffine_inhomogeneous_witness`.
* Section 5.2 (`main.tex` lines 706–734, 880):
  `heatSingularVal`, `heatSingularVal_strictAnti_kappa`, `heatSpectralAffine`,
  `gramOp_heatSpectralAffine_single`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2506_04866

open Filter Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace lp NNReal Polynomial

/-! ### 1. Infinite-Dimensional Real Hilbert Sequence Space `ℓ²(ℕ, ℝ)` -/

private lemma lp_single_one_ne_zero (n : ℕ) : (lp.single 2 n (1 : ℝ) : ℓ²(ℕ, ℝ)) ≠ 0 := by
  intro h0; simpa using congrArg (fun x : ℓ²(ℕ, ℝ) ↦ x n) h0
local instance instNontrivialLpNatReal : Nontrivial ℓ²(ℕ, ℝ) :=
  ⟨⟨lp.single 2 0 (1 : ℝ), 0, lp_single_one_ne_zero 0⟩⟩

/-- Canonical orthonormal Hilbert basis of `ℓ²(ℕ, ℝ)` given by `n ↦ lp.single 2 n 1`. -/
noncomputable def lpStdBasis : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ℓ²(ℕ, ℝ))
theorem lpStdBasis_def : lpStdBasis = HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ℓ²(ℕ, ℝ)) :=
  by rfl
@[simp, grind =] theorem lpStdBasis_apply (n : ℕ) : lpStdBasis n = lp.single 2 n (1 : ℝ) := by
  rw [← lpStdBasis.repr_symm_single]; rfl
@[simp, grind =] theorem lpStdBasis_repr_apply (x : ℓ²(ℕ, ℝ)) (n : ℕ) :
    lpStdBasis.repr x n = x n := by rfl

/-- The coordinate vectors `n ↦ lp.single 2 n 1` form an orthonormal family in `ℓ²(ℕ, ℝ)`. -/
theorem orthonormal_lp_single :
    Orthonormal ℝ (fun n : ℕ ↦ (lp.single 2 n (1 : ℝ) : ℓ²(ℕ, ℝ))) := by
  have hfun : (fun n : ℕ ↦ (lp.single 2 n (1 : ℝ) : ℓ²(ℕ, ℝ))) = ⇑lpStdBasis :=
    funext fun n ↦ (lpStdBasis_apply n).symm
  rw [hfun]; exact lpStdBasis.orthonormal
/-- Square-summability of coordinates `∑' n, (x n) ^ 2` for every `x : ℓ²(ℕ, ℝ)`. -/
theorem summable_lp_sq (x : ℓ²(ℕ, ℝ)) : Summable (fun n : ℕ ↦ (x n) ^ 2) := by
  simpa only [RCLike.inner_apply, conj_trivial, ← sq] using lp.summable_inner (𝕜 := ℝ) x x
/-- Parseval identity `‖x‖ ^ 2 = ∑' n, (x n) ^ 2` on `ℓ²(ℕ, ℝ)`. -/
theorem lp_norm_sq_eq_tsum (x : ℓ²(ℕ, ℝ)) : ‖x‖ ^ 2 = ∑' n : ℕ, (x n) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  exact tsum_congr fun n ↦ by rw [RCLike.inner_apply, conj_trivial, sq]
/-- The real Hilbert sequence space `ℓ²(ℕ, ℝ)` is not finite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lp_nat_real : ¬ FiniteDimensional ℝ ℓ²(ℕ, ℝ) := by
  intro _; have : Finite ℕ := LinearIndependent.finite orthonormal_lp_single.linearIndependent
  exact not_finite ℕ

/-! ### 2. Bounded Diagonal Multiplier `diagLpOp` and Continuous Affine Map `diagLpAffine` -/

private lemma memℓp_diag_mul {d : ℕ → ℝ} (hd : BddAbove (Set.range fun n ↦ |d n|))
    (x : ℓ²(ℕ, ℝ)) : Memℓp (fun n : ℕ ↦ d n * x n) 2 := by
  let M : ℝ := ⨆ n : ℕ, |d n|; have hM0 : 0 ≤ M := (abs_nonneg (d 0)).trans (le_ciSup hd 0)
  refine Memℓp.mono' (lp.memℓp (M • x)) fun n ↦ ?_
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_mul, abs_of_nonneg hM0]
  exact mul_le_mul_of_nonneg_right (le_ciSup hd n) (abs_nonneg _)
private noncomputable def diagLpLinear (d : ℕ → ℝ) (hd : BddAbove (Set.range fun n ↦ |d n|)) :
    ℓ²(ℕ, ℝ) →ₗ[ℝ] ℓ²(ℕ, ℝ) where
  toFun x := ⟨fun n ↦ d n * x n, memℓp_diag_mul hd x⟩
  map_add' x y := by ext n; exact mul_add (d n) (x n) (y n)
  map_smul' c x := by ext n; exact mul_left_comm (d n) c (x n)
private lemma norm_diagLpLinear_le {d : ℕ → ℝ} (hd : BddAbove (Set.range fun n ↦ |d n|))
    (x : ℓ²(ℕ, ℝ)) : ‖diagLpLinear d hd x‖ ≤ (⨆ n : ℕ, |d n|) * ‖x‖ := by
  let M : ℝ := ⨆ n : ℕ, |d n|; have hM0 : 0 ≤ M := (abs_nonneg (d 0)).trans (le_ciSup hd 0)
  have hmono : ‖diagLpLinear d hd x‖ ≤ ‖M • x‖ := lp.norm_mono (by norm_num) fun n ↦ by
    change ‖d n * x n‖ ≤ ‖M * x n‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM0]
    exact mul_le_mul_of_nonneg_right (le_ciSup hd n) (abs_nonneg _)
  exact hmono.trans_eq (by rw [lp.norm_const_smul (by norm_num), Real.norm_of_nonneg hM0])

/-- Bounded diagonal multiplier on `ℓ²(ℕ, ℝ)` acting coordinatewise by `d n * x n`. -/
noncomputable def diagLpOp (d : ℕ → ℝ) (hd : BddAbove (Set.range fun n ↦ |d n|)) :
    ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ) :=
  (diagLpLinear d hd).mkContinuous (⨆ n : ℕ, |d n|) (norm_diagLpLinear_le hd)
theorem diagLpOp_def (d : ℕ → ℝ) (hd : BddAbove (Set.range fun n ↦ |d n|)) (x : ℓ²(ℕ, ℝ)) :
    ⇑(diagLpOp d hd x) = fun n ↦ d n * x n := by rfl
@[simp, grind =] theorem diagLpOp_apply (d : ℕ → ℝ) (hd : BddAbove (Set.range fun n ↦ |d n|))
    (x : ℓ²(ℕ, ℝ)) (n : ℕ) : (diagLpOp d hd x) n = d n * x n := by rfl
/-- Action of `diagLpOp d hd` on `lp.single 2 n c`. -/
@[simp, grind =] theorem diagLpOp_single (d : ℕ → ℝ) (hd : BddAbove (Set.range fun n ↦ |d n|))
    (n : ℕ) (c : ℝ) : diagLpOp d hd (lp.single 2 n c) = lp.single 2 n (d n * c) := by
  ext k; simp only [diagLpOp_apply, lp.single_apply, Pi.single_apply]
  split_ifs with h <;> [subst h; skip] <;> ring

/-- Exact operator norm `‖diagLpOp d hd‖ = ⨆ n, |d n|`. -/
theorem opNorm_diagLpOp (d : ℕ → ℝ) (hd : BddAbove (Set.range fun n ↦ |d n|)) :
    ‖diagLpOp d hd‖ = ⨆ n : ℕ, |d n| := by
  have hM0 : 0 ≤ ⨆ n : ℕ, |d n| := (abs_nonneg (d 0)).trans (le_ciSup hd 0)
  refine le_antisymm ((diagLpLinear d hd).mkContinuous_norm_le hM0 (norm_diagLpLinear_le hd))
    (ciSup_le fun n ↦ ?_)
  have hbound := (diagLpOp d hd).le_opNorm (lp.single 2 n (1 : ℝ))
  rwa [diagLpOp_single, mul_one, lp.norm_single (by norm_num), lp.norm_single (by norm_num),
    Real.norm_eq_abs, norm_one, mul_one] at hbound
/-- `diagLpOp d hd` is injective if and only if every diagonal entry `d n` is nonzero. -/
theorem injective_diagLpOp_iff (d : ℕ → ℝ) (hd : BddAbove (Set.range fun n ↦ |d n|)) :
    Function.Injective (diagLpOp d hd) ↔ ∀ n, d n ≠ 0 := by
  refine ⟨fun hinj n hdn ↦ lp_single_one_ne_zero n (hinj ?_), fun hne x y hxy ↦ ?_⟩
  · rw [diagLpOp_single, hdn, zero_mul, lp.single_zero, map_zero]
  · ext n; exact mul_left_cancel₀ (hne n) (congrArg (fun z : ℓ²(ℕ, ℝ) ↦ z n) hxy)
/-- Over `ℝ`, the diagonal multiplier `diagLpOp d hd` is self-adjoint. -/
@[simp, grind =] theorem adjoint_diagLpOp (d : ℕ → ℝ) (hd : BddAbove (Set.range fun n ↦ |d n|)) :
    (diagLpOp d hd).adjoint = diagLpOp d hd := by
  ext x : 1; refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun n ↦ by simp only [diagLpOp_apply, RCLike.inner_apply, conj_trivial]; ring
/-- Coordinatewise formula for `(diagLpOp d hd).gramOp`. -/
@[grind =] theorem gramOp_diagLpOp_apply (d : ℕ → ℝ)
    (hd : BddAbove (Set.range fun n ↦ |d n|)) (x : ℓ²(ℕ, ℝ)) (n : ℕ) :
    ((diagLpOp d hd).gramOp x) n = (d n) ^ 2 * x n := by
  rw [ContinuousLinearMap.gramOp_apply, adjoint_diagLpOp, diagLpOp_apply, diagLpOp_apply]; ring
/-- Eigenvalue action of `(diagLpOp d hd).gramOp` on `lp.single 2 n 1`. -/
@[grind =] theorem gramOp_diagLpOp_single (d : ℕ → ℝ)
    (hd : BddAbove (Set.range fun n ↦ |d n|)) (n : ℕ) :
    (diagLpOp d hd).gramOp (lp.single 2 n (1 : ℝ)) = (d n) ^ 2 • lp.single 2 n (1 : ℝ) := by
  rw [ContinuousLinearMap.gramOp_apply, adjoint_diagLpOp, diagLpOp_single, diagLpOp_single,
    ← lp.single_smul, smul_eq_mul]; congr 1; ring

private lemma pow_gramOp_diagLpOp_apply (d : ℕ → ℝ) (hd : BddAbove (Set.range fun n ↦ |d n|))
    (k : ℕ) (x : ℓ²(ℕ, ℝ)) (n : ℕ) :
    ((((diagLpOp d hd).gramOp : Module.End ℝ ℓ²(ℕ, ℝ)) ^ k) x) n = ((d n) ^ 2) ^ k * x n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((((diagLpOp d hd).gramOp : Module.End ℝ ℓ²(ℕ, ℝ)) ^ (k + 1)) x) =
        (diagLpOp d hd).gramOp ((((diagLpOp d hd).gramOp : Module.End ℝ ℓ²(ℕ, ℝ)) ^ k) x) := by
      rw [pow_succ']; rfl
    rw [hstep, gramOp_diagLpOp_apply, ih, pow_succ']; ring
/-- Polynomial functional calculus on `(diagLpOp d hd).gramOp`: for every `p : ℝ[X]`,
`(aeval (diagLpOp d hd).gramOp p) x` multiplies coordinate `n` by `p.eval ((d n) ^ 2)`. -/
theorem aeval_gramOp_diagLpOp_apply (d : ℕ → ℝ) (hd : BddAbove (Set.range fun n ↦ |d n|))
    (p : ℝ[X]) (x : ℓ²(ℕ, ℝ)) (n : ℕ) :
    ((Polynomial.aeval ((diagLpOp d hd).gramOp : Module.End ℝ ℓ²(ℕ, ℝ)) p) x) n =
      p.eval ((d n) ^ 2) * x n := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, LinearMap.add_apply, lp.coeFn_add, Pi.add_apply, ihp, ihq, Polynomial.eval_add,
      add_mul]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, pow_gramOp_diagLpOp_apply,
      Polynomial.eval_monomial, mul_assoc]

/-- If `d n → 0`, then `diagLpOp d hd` is a compact operator on `ℓ²(ℕ, ℝ)`. -/
theorem isCompactOperator_diagLpOp_of_tendsto_zero {d : ℕ → ℝ}
    {hd : BddAbove (Set.range fun n ↦ |d n|)} (htend : Tendsto d atTop (𝓝 0)) :
    IsCompactOperator (diagLpOp d hd) := by
  let term (i : ℕ) : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ) :=
    (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 i).comp
      (d i • lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 i)
  let T (N : ℕ) : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ) := ∑ i ∈ Finset.range N, term i
  have hfin_term (i : ℕ) : (term i : ℓ²(ℕ, ℝ) →ₗ[ℝ] ℓ²(ℕ, ℝ)).HasFiniteRange :=
    LinearMap.HasFiniteRange.of_isNoetherian_rng.comp_left
      (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 i).toLinearMap
  have hfin (N : ℕ) : (T N : ℓ²(ℕ, ℝ) →ₗ[ℝ] ℓ²(ℕ, ℝ)).HasFiniteRange := by
    dsimp only [T]; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ContinuousLinearMap.toLinearMap_add]
      exact LinearMap.HasFiniteRange.add ih (hfin_term N)
  have hT_apply (N : ℕ) (x : ℓ²(ℕ, ℝ)) (n : ℕ) :
      (T N x) n = if n < N then d n * x n else 0 := by
    dsimp only [T]; rw [sum_apply, lp.coeFn_sum, Finset.sum_apply]
    have hsum (i : ℕ) : (term i x) n = if n = i then d i * x i else 0 := by
      dsimp only [term]; rw [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
        smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]; rfl
    simp_rw [hsum]; split_ifs with hn
    · rw [Finset.sum_eq_single n]; · simp
      · intro i _ hin; simp [hin.symm]
      · intro hmem; exact absurd (Finset.mem_range.mpr hn) hmem
    · exact Finset.sum_eq_zero fun i hi ↦ by
        have hne : n ≠ i := fun h ↦ hn (h ▸ Finset.mem_range.mp hi); simp [hne]
  have hconv : Tendsto T atTop (𝓝 (diagLpOp d hd)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
    refine ⟨N₀, fun N hN ↦ ?_⟩; rw [dist_eq_norm]
    have hop : ‖T N - diagLpOp d hd‖ ≤ ε / 2 :=
      ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x ↦ by
        have hmono : ‖(T N - diagLpOp d hd) x‖ ≤ ‖(ε / 2) • x‖ := lp.norm_mono (by norm_num)
          fun n ↦ by
            rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, hT_apply, diagLpOp_apply, lp.coeFn_smul,
              Pi.smul_apply, smul_eq_mul]; split_ifs with hn
            · rw [sub_self, norm_zero]; exact norm_nonneg _
            · rw [zero_sub, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
                abs_of_nonneg (half_pos hε).le]
              have hd_lt : |d n| < ε / 2 := by
                simpa [Real.dist_eq] using hN₀ n (le_trans hN (Nat.le_of_not_lt hn))
              exact mul_le_mul_of_nonneg_right hd_lt.le (abs_nonneg _)
        exact hmono.trans_eq
          (by rw [lp.norm_const_smul (by norm_num), Real.norm_of_nonneg (half_pos hε).le])
    linarith
  exact isCompactOperator_of_tendsto hconv
    (Eventually.of_forall fun N ↦ (hfin N).isCompactOperator)

/-- Continuous affine operator `x ↦ diagLpOp d hd x + b` on `ℓ²(ℕ, ℝ)`. -/
noncomputable def diagLpAffine (d : ℕ → ℝ) (hd : BddAbove (Set.range fun n ↦ |d n|))
    (b : ℓ²(ℕ, ℝ)) : ℓ²(ℕ, ℝ) →ᴬ[ℝ] ℓ²(ℕ, ℝ) where
  toFun x := diagLpOp d hd x + b
  linear := (diagLpOp d hd).toLinearMap
  map_vadd' q v := by
    change diagLpOp d hd (v + q) + b = diagLpOp d hd v + (diagLpOp d hd q + b)
    rw [map_add, add_assoc]
  cont := (diagLpOp d hd).continuous.add continuous_const
theorem diagLpAffine_def (d : ℕ → ℝ) (hd : BddAbove (Set.range fun n ↦ |d n|)) (b : ℓ²(ℕ, ℝ)) :
    ⇑(diagLpAffine d hd b) = fun x ↦ diagLpOp d hd x + b := by rfl
@[simp, grind =] theorem diagLpAffine_apply (d : ℕ → ℝ) (hd : BddAbove (Set.range fun n ↦ |d n|))
    (b x : ℓ²(ℕ, ℝ)) : diagLpAffine d hd b x = diagLpOp d hd x + b := by rfl
theorem diagLpAffine_coord_apply (d : ℕ → ℝ) (hd : BddAbove (Set.range fun n ↦ |d n|))
    (b x : ℓ²(ℕ, ℝ)) (n : ℕ) : (diagLpAffine d hd b x) n = d n * x n + b n := by rfl
@[simp, grind =] theorem contLinear_diagLpAffine (d : ℕ → ℝ)
    (hd : BddAbove (Set.range fun n ↦ |d n|)) (b : ℓ²(ℕ, ℝ)) :
    (diagLpAffine d hd b).contLinear = diagLpOp d hd := by ext x n; rfl
/-- Exact gradient Lipschitz constant `quadLipConst (diagLpAffine d hd b) = (⨆ n, |d n|) ^ 2`. -/
theorem quadLipConst_diagLpAffine (d : ℕ → ℝ) (hd : BddAbove (Set.range fun n ↦ |d n|))
    (b : ℓ²(ℕ, ℝ)) : quadLipConst (diagLpAffine d hd b) = (⨆ n : ℕ, |d n|) ^ 2 := by
  rw [quadLipConst_def, contLinear_diagLpAffine, opNorm_diagLpOp]
/-- Summability of the weighted coordinate error series for `diagLpOp d hd`. -/
theorem summable_diagLpOp_sq_mul_sub_sq (d : ℕ → ℝ) (hd : BddAbove (Set.range fun n ↦ |d n|))
    (q q_star : ℓ²(ℕ, ℝ)) : Summable (fun n : ℕ ↦ (d n) ^ 2 * (q n - q_star n) ^ 2) :=
  (summable_lp_sq (diagLpOp d hd (q - q_star))).congr fun n ↦ by
    rw [diagLpOp_apply, lp.coeFn_sub, Pi.sub_apply, mul_pow]
/-- Exact coordinate-series formula for `quadMisfit (diagLpAffine d hd b) f q`. -/
theorem quadMisfit_diagLpAffine_eq_half_tsum {d : ℕ → ℝ} {hd : BddAbove (Set.range fun n ↦ |d n|)}
    {b f q_star : ℓ²(ℕ, ℝ)} (hq_star : diagLpAffine d hd b q_star = f) (q : ℓ²(ℕ, ℝ)) :
    quadMisfit (diagLpAffine d hd b) f q =
      (1 / 2 : ℝ) * ∑' n : ℕ, (d n) ^ 2 * (q n - q_star n) ^ 2 := by
  rw [quadMisfit_eq_half_norm_contLinear_sub_sq hq_star, contLinear_diagLpAffine,
    lp_norm_sq_eq_tsum]
  congr 1; exact tsum_congr fun n ↦ by rw [diagLpOp_apply, lp.coeFn_sub, Pi.sub_apply, mul_pow]
/-- Strong convexity of `quadMisfit (diagLpAffine d hd b) f` with modulus `c ^ 2`. -/
theorem strongConvexOn_quadMisfit_diagLpAffine {d : ℕ → ℝ}
    {hd : BddAbove (Set.range fun n ↦ |d n|)} (b f : ℓ²(ℕ, ℝ)) {c : ℝ} (hc : 0 < c)
    (hcd : ∀ n, c ≤ |d n|) :
    StrongConvexOn Set.univ (c ^ 2) (quadMisfit (diagLpAffine d hd b) f) := by
  have hg (x : ℓ²(ℕ, ℝ)) : HasGradientAt (quadMisfit (diagLpAffine d hd b) f)
      (gradient (quadMisfit (diagLpAffine d hd b) f) x) x := by
    rw [gradient_quadMisfit]; exact hasGradientAt_quadMisfit (diagLpAffine d hd b) f x
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ (fun x _ ↦ hg x)]
  intro x _ y _; rw [gradient_quadMisfit_sub, contLinear_diagLpAffine, lp_norm_sq_eq_tsum,
    ← tsum_mul_left, lp.inner_eq_tsum]
  refine ((summable_lp_sq (y - x)).mul_left (c ^ 2)).tsum_le_tsum (fun n ↦ ?_)
    (lp.summable_inner (𝕜 := ℝ) ((diagLpOp d hd).gramOp (y - x)) (y - x))
  rw [gramOp_diagLpOp_apply, RCLike.inner_apply, conj_trivial]
  have hsq : c ^ 2 ≤ (d n) ^ 2 := by rw [← sq_abs (d n)]; exact pow_le_pow_left₀ hc.le (hcd n) 2
  nlinarith [sq_nonneg ((y - x) n)]

/-! ### 3.1. Helmholtz Cauchy Spectral Model (Section 5.1, `main.tex` lines 586–605, 697–700) -/

/-- Singular values `1 / cosh (√(π² (n + 1)² - κ²))` of the Helmholtz Cauchy forward operator. -/
noncomputable def helmholtzSingularVal (κ : ℝ) (n : ℕ) : ℝ :=
  1 / Real.cosh (Real.sqrt (Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 - κ ^ 2))
theorem helmholtzSingularVal_def (κ : ℝ) : helmholtzSingularVal κ = fun n : ℕ ↦
    1 / Real.cosh (Real.sqrt (Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 - κ ^ 2)) := by rfl
@[simp, grind =] theorem helmholtzSingularVal_apply (κ : ℝ) (n : ℕ) : helmholtzSingularVal κ n =
    1 / Real.cosh (Real.sqrt (Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 - κ ^ 2)) := by rfl
/-- When `κ ^ 2 ≤ π ^ 2`, every mode radicand `π² (n + 1)² - κ²` is nonnegative. -/
theorem helmholtzRadicand_nonneg {κ : ℝ} (hκ : κ ^ 2 ≤ Real.pi ^ 2) (n : ℕ) :
    0 ≤ Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 - κ ^ 2 := by
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hn2 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hn
  linarith [mul_le_mul_of_nonneg_left hn2 (sq_nonneg Real.pi)]
/-- Strict positivity `0 < helmholtzSingularVal κ n`. -/
theorem helmholtzSingularVal_pos (κ : ℝ) (n : ℕ) : 0 < helmholtzSingularVal κ n :=
  one_div_pos.mpr (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh _))
/-- Uniform upper bound `helmholtzSingularVal κ n ≤ 1`. -/
theorem helmholtzSingularVal_le_one (κ : ℝ) (n : ℕ) : helmholtzSingularVal κ n ≤ 1 :=
  div_le_one_of_le₀ (Real.one_le_cosh _) (zero_le_one.trans (Real.one_le_cosh _))
theorem bddAbove_abs_helmholtzSingularVal (κ : ℝ) :
    BddAbove (Set.range fun n ↦ |helmholtzSingularVal κ n|) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; dsimp only; rw [abs_of_pos (helmholtzSingularVal_pos κ n)]; exact
    helmholtzSingularVal_le_one κ n⟩
/-- When `κ ^ 2 ≤ π ^ 2`, the sequence `helmholtzSingularVal κ` is strictly decreasing. -/
theorem strictAnti_helmholtzSingularVal {κ : ℝ} (hκ : κ ^ 2 ≤ Real.pi ^ 2) :
    StrictAnti (helmholtzSingularVal κ) :=
  strictAnti_nat_of_succ_lt fun n ↦ by
    rw [helmholtzSingularVal_apply, helmholtzSingularVal_apply]
    refine one_div_lt_one_div_of_lt (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh _)) ?_
    rw [Real.cosh_lt_cosh, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_lt_sqrt (helmholtzRadicand_nonneg hκ n) ?_
    have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 < ((n + 1 + 1 : ℕ) : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (by exact_mod_cast Nat.lt_succ_self _) (Nat.cast_nonneg _) two_ne_zero
    linarith [mul_lt_mul_of_pos_left hsq (sq_pos_of_pos Real.pi_pos)]
/-- Decay `helmholtzSingularVal κ n → 0` as `n → ∞`. -/
theorem tendsto_helmholtzSingularVal_zero {κ : ℝ} (hκ : κ ^ 2 ≤ Real.pi ^ 2) :
    Tendsto (helmholtzSingularVal κ) atTop (𝓝 0) := by
  have hbase : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hrhs : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using hbase.const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun n ↦ (helmholtzSingularVal_pos κ n).le) fun n ↦ ?_
  set r := Real.sqrt (Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 - κ ^ 2)
  have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := one_le_pow₀ (by linarith [Real.two_le_pi])
  have hsub : (n : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 - 1 := by
    have hc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hc]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hmul := mul_le_mul_of_nonneg_right hpi2 ((sq_nonneg _).trans hsub)
  have hrad : (n : ℝ) ^ 2 ≤ Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 - κ ^ 2 := by linarith
  have hr_ge : (n : ℝ) ≤ r := by
    have h1 := Real.sqrt_le_sqrt hrad; rwa [Real.sqrt_sq (Nat.cast_nonneg n)] at h1
  have hcosh : ((n : ℝ) + 1) / 2 ≤ Real.cosh r := by
    rw [Real.cosh_eq]; linarith [Real.add_one_le_exp r, Real.exp_pos (-r)]
  rw [helmholtzSingularVal_apply,
    show (2 : ℝ) * (1 / ((n : ℝ) + 1)) = 1 / (((n : ℝ) + 1) / 2) by field_simp]
  exact one_div_le_one_div_of_le (half_pos (by positivity)) hcosh
/-- Exact Gram eigenvalue formula `(helmholtzSingularVal κ n) ^ 2`. -/
theorem helmholtzSingularVal_sq (κ : ℝ) (n : ℕ) : (helmholtzSingularVal κ n) ^ 2 =
    1 / (Real.cosh (Real.sqrt (Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 - κ ^ 2))) ^ 2 := by
  rw [helmholtzSingularVal_apply, one_div_pow]

/-- Spectral continuous affine model of the Helmholtz Cauchy problem on `ℓ²(ℕ, ℝ)`. -/
noncomputable def helmholtzSpectralAffine (κ : ℝ) (b : ℓ²(ℕ, ℝ)) : ℓ²(ℕ, ℝ) →ᴬ[ℝ] ℓ²(ℕ, ℝ) :=
  diagLpAffine (helmholtzSingularVal κ) (bddAbove_abs_helmholtzSingularVal κ) b
theorem helmholtzSpectralAffine_def (κ : ℝ) (b : ℓ²(ℕ, ℝ)) : helmholtzSpectralAffine κ b =
    diagLpAffine (helmholtzSingularVal κ) (bddAbove_abs_helmholtzSingularVal κ) b := by rfl
@[simp, grind =] theorem contLinear_helmholtzSpectralAffine (κ : ℝ) (b : ℓ²(ℕ, ℝ)) :
    (helmholtzSpectralAffine κ b).contLinear =
      diagLpOp (helmholtzSingularVal κ) (bddAbove_abs_helmholtzSingularVal κ) := by
  rw [helmholtzSpectralAffine_def, contLinear_diagLpAffine]
/-- Exact Gram eigenvalues of `helmholtzSpectralAffine κ b`. -/
theorem gramOp_helmholtzSpectralAffine_single (κ : ℝ) (b : ℓ²(ℕ, ℝ)) (n : ℕ) :
    (helmholtzSpectralAffine κ b).contLinear.gramOp (lp.single 2 n (1 : ℝ)) =
      (1 / (Real.cosh (Real.sqrt (Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 - κ ^ 2))) ^ 2) •
        lp.single 2 n (1 : ℝ) := by
  rw [contLinear_helmholtzSpectralAffine, gramOp_diagLpOp_single, helmholtzSingularVal_sq]
/-- Injectivity of `(helmholtzSpectralAffine κ b).contLinear`. -/
theorem injective_contLinear_helmholtzSpectralAffine (κ : ℝ) (b : ℓ²(ℕ, ℝ)) :
    Function.Injective (helmholtzSpectralAffine κ b).contLinear :=
  (contLinear_helmholtzSpectralAffine κ b).symm ▸
    (injective_diagLpOp_iff _ _).mpr fun n ↦ (helmholtzSingularVal_pos κ n).ne'
/-- Compactness of `(helmholtzSpectralAffine κ b).contLinear` when `κ ^ 2 ≤ π ^ 2`. -/
theorem isCompactOperator_contLinear_helmholtzSpectralAffine {κ : ℝ} (hκ : κ ^ 2 ≤ Real.pi ^ 2)
    (b : ℓ²(ℕ, ℝ)) : IsCompactOperator (helmholtzSpectralAffine κ b).contLinear := by
  rw [contLinear_helmholtzSpectralAffine]
  exact isCompactOperator_diagLpOp_of_tendsto_zero (tendsto_helmholtzSingularVal_zero hκ)
/-- Hadamard ill-posedness of `(helmholtzSpectralAffine κ b).contLinear` when `κ ^ 2 ≤ π ^ 2`. -/
theorem not_exists_antilipschitzWith_helmholtzSpectralAffine {κ : ℝ} (hκ : κ ^ 2 ≤ Real.pi ^ 2)
    (b : ℓ²(ℕ, ℝ)) : ¬ ∃ K : ℝ≥0, AntilipschitzWith K (helmholtzSpectralAffine κ b).contLinear :=
  (not_finiteDimensional_iff_not_antilipschitz_of_isCompactOperator
    (injective_contLinear_helmholtzSpectralAffine κ b)
    (isCompactOperator_contLinear_helmholtzSpectralAffine hκ b)).mp
    not_finiteDimensional_lp_nat_real
/-- Strong convergence of constant-step gradient descent on `helmholtzSpectralAffine κ b`. -/
theorem tendsto_gradDescentIter_helmholtzSpectralAffine {κ : ℝ} (hκ : κ ^ 2 ≤ Real.pi ^ 2)
    {b f q_star : ℓ²(ℕ, ℝ)} (hq_star : helmholtzSpectralAffine κ b q_star = f) {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / quadLipConst (helmholtzSpectralAffine κ b))
    (q₀ : ℓ²(ℕ, ℝ)) :
    Tendsto (gradDescentIter (helmholtzSpectralAffine κ b) f α q₀) atTop (𝓝 q_star) :=
  tendsto_gradDescentIter hq_star (injective_contLinear_helmholtzSpectralAffine κ b)
    (isCompactOperator_contLinear_helmholtzSpectralAffine hκ b) hα_pos hα_le q₀
/-- Arbitrarily slow Krylov convergence on `helmholtzSpectralAffine κ b`. -/
theorem exists_slow_krylov_helmholtzSpectralAffine {κ : ℝ} (hκ : κ ^ 2 ≤ Real.pi ^ 2)
    {b f q_star : ℓ²(ℕ, ℝ)} (hq_star : helmholtzSpectralAffine κ b q_star = f) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (N : ℕ) :
    ∃ q₀ : ℓ²(ℕ, ℝ), ‖q₀ - q_star‖ = 1 ∧ ∀ q : ℓ²(ℕ, ℝ),
      q - q₀ ∈ quadKrylovSubspace (helmholtzSpectralAffine κ b) f q₀ N → ε < ‖q - q_star‖ ^ 2 :=
  exists_init_norm_sub_eq_one_forall_mem_quadKrylovSubspace_lt_norm_sub_sq hq_star
    (injective_contLinear_helmholtzSpectralAffine κ b)
    (isCompactOperator_contLinear_helmholtzSpectralAffine hκ b)
    not_finiteDimensional_lp_nat_real hε0 hε1 N
/-- Inhomogeneous non-vacuity witness for `helmholtzSpectralAffine` with `b ≠ 0`, `q_star ≠ 0`. -/
theorem helmholtzSpectralAffine_inhomogeneous_witness {κ : ℝ} (hκ : κ ^ 2 ≤ Real.pi ^ 2) :
    ∃ b q_star f : ℓ²(ℕ, ℝ), b ≠ 0 ∧ q_star ≠ 0 ∧ helmholtzSpectralAffine κ b q_star = f ∧
      Function.Injective (helmholtzSpectralAffine κ b).contLinear ∧
      IsCompactOperator (helmholtzSpectralAffine κ b).contLinear ∧
      (¬ ∃ K : ℝ≥0, AntilipschitzWith K (helmholtzSpectralAffine κ b).contLinear) ∧
      (∀ α : ℝ, 0 < α → α ≤ 1 / quadLipConst (helmholtzSpectralAffine κ b) → ∀ q₀ : ℓ²(ℕ, ℝ),
        Tendsto (gradDescentIter (helmholtzSpectralAffine κ b) f α q₀) atTop (𝓝 q_star)) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ N : ℕ, ∃ q₀ : ℓ²(ℕ, ℝ), ‖q₀ - q_star‖ = 1 ∧ ∀ q : ℓ²(ℕ, ℝ),
        q - q₀ ∈ quadKrylovSubspace (helmholtzSpectralAffine κ b) f q₀ N →
          ε < ‖q - q_star‖ ^ 2) :=
  ⟨lp.single 2 1 1, lp.single 2 0 1,
    helmholtzSpectralAffine κ (lp.single 2 1 1) (lp.single 2 0 1),
    lp_single_one_ne_zero 1, lp_single_one_ne_zero 0, rfl,
    injective_contLinear_helmholtzSpectralAffine κ _,
    isCompactOperator_contLinear_helmholtzSpectralAffine hκ _,
    not_exists_antilipschitzWith_helmholtzSpectralAffine hκ _,
    fun _ hα0 hα1 q₀ ↦ tendsto_gradDescentIter_helmholtzSpectralAffine hκ rfl hα0 hα1 q₀,
    fun _ hε0 hε1 N ↦ exists_slow_krylov_helmholtzSpectralAffine hκ rfl hε0 hε1 N⟩

/-! ### 3.2. Retrospective Heat Cauchy Spectral Model (Section 5.2, `main.tex` line 880) -/

/-- Singular values `exp (-π² κ² (n + 1)²)` of the retrospective heat Cauchy forward operator. -/
noncomputable def heatSingularVal (κ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-Real.pi ^ 2 * κ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)
theorem heatSingularVal_def (κ : ℝ) : heatSingularVal κ = fun n : ℕ ↦
    Real.exp (-Real.pi ^ 2 * κ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by rfl
@[simp, grind =] theorem heatSingularVal_apply (κ : ℝ) (n : ℕ) :
    heatSingularVal κ n = Real.exp (-Real.pi ^ 2 * κ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by rfl
/-- Strict positivity `0 < heatSingularVal κ n`. -/
theorem heatSingularVal_pos (κ : ℝ) (n : ℕ) : 0 < heatSingularVal κ n := Real.exp_pos _
/-- Uniform upper bound `heatSingularVal κ n ≤ 1`. -/
theorem heatSingularVal_le_one (κ : ℝ) (n : ℕ) : heatSingularVal κ n ≤ 1 := by
  rw [heatSingularVal_apply, Real.exp_le_one_iff]
  linarith [show 0 ≤ Real.pi ^ 2 * κ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 by positivity]
theorem bddAbove_abs_heatSingularVal (κ : ℝ) :
    BddAbove (Set.range fun n ↦ |heatSingularVal κ n|) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; dsimp only; rw [abs_of_pos (heatSingularVal_pos κ n)]; exact
    heatSingularVal_le_one κ n⟩
/-- Strict decrease of `heatSingularVal κ` in the mode index `n` when `0 < κ`. -/
theorem strictAnti_heatSingularVal {κ : ℝ} (hκ : 0 < κ) : StrictAnti (heatSingularVal κ) :=
  strictAnti_nat_of_succ_lt fun n ↦ by
    rw [heatSingularVal_apply, heatSingularVal_apply, Real.exp_lt_exp]
    have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 < ((n + 1 + 1 : ℕ) : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (by exact_mod_cast Nat.lt_succ_self _) (Nat.cast_nonneg _) two_ne_zero
    linarith [mul_lt_mul_of_pos_left hsq (show 0 < Real.pi ^ 2 * κ ^ 2 by positivity)]
/-- Decay `heatSingularVal κ n → 0` as `n → ∞` when `0 < κ`. -/
theorem tendsto_heatSingularVal_zero {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (heatSingularVal κ) atTop (𝓝 0) := by
  set c : ℝ := Real.pi ^ 2 * κ ^ 2; have hc : 0 < c := by positivity
  have hbase : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hrhs : Tendsto (fun n : ℕ ↦ (1 / c) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using hbase.const_mul (1 / c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun n ↦ (heatSingularVal_pos κ n).le) fun n ↦ ?_
  have hexp : heatSingularVal κ n = 1 / Real.exp (c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    rw [heatSingularVal_apply, show -Real.pi ^ 2 * κ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 =
      -(c * ((n + 1 : ℕ) : ℝ) ^ 2) by ring, Real.exp_neg, one_div]
  have hcast : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [h1]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hden : c * ((n : ℝ) + 1) ≤ Real.exp (c * ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (mul_le_mul_of_nonneg_left hcast hc.le).trans
      (by linarith [Real.add_one_le_exp (c * ((n + 1 : ℕ) : ℝ) ^ 2)])
  rw [hexp, show (1 / c) * (1 / ((n : ℝ) + 1)) = 1 / (c * ((n : ℝ) + 1)) by field_simp]
  exact one_div_le_one_div_of_le (by positivity) hden
/-- Exact Gram eigenvalue formula `(heatSingularVal κ n) ^ 2 = exp (-2 π² κ² (n + 1)²)`. -/
theorem heatSingularVal_sq (κ : ℝ) (n : ℕ) :
    (heatSingularVal κ n) ^ 2 = Real.exp (-2 * Real.pi ^ 2 * κ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  rw [heatSingularVal_apply, ← Real.exp_nat_mul]; congr 1; push_cast; ring
/-- Spectral stiffness: for `0 < κ₁ < κ₂`, `heatSingularVal κ₂ n < heatSingularVal κ₁ n`. -/
theorem heatSingularVal_strictAnti_kappa {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ : κ₁ < κ₂) (n : ℕ) :
    heatSingularVal κ₂ n < heatSingularVal κ₁ n := by
  rw [heatSingularVal_apply, heatSingularVal_apply, Real.exp_lt_exp]
  have hsq : κ₁ ^ 2 < κ₂ ^ 2 := by nlinarith
  have hmode : 0 < Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 :=
    mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos (by exact_mod_cast Nat.succ_pos n))
  nlinarith

/-- Spectral continuous affine model of the retrospective heat Cauchy problem on `ℓ²(ℕ, ℝ)`. -/
noncomputable def heatSpectralAffine (κ : ℝ) (b : ℓ²(ℕ, ℝ)) : ℓ²(ℕ, ℝ) →ᴬ[ℝ] ℓ²(ℕ, ℝ) :=
  diagLpAffine (heatSingularVal κ) (bddAbove_abs_heatSingularVal κ) b
theorem heatSpectralAffine_def (κ : ℝ) (b : ℓ²(ℕ, ℝ)) : heatSpectralAffine κ b =
    diagLpAffine (heatSingularVal κ) (bddAbove_abs_heatSingularVal κ) b := by rfl
@[simp, grind =] theorem contLinear_heatSpectralAffine (κ : ℝ) (b : ℓ²(ℕ, ℝ)) :
    (heatSpectralAffine κ b).contLinear =
      diagLpOp (heatSingularVal κ) (bddAbove_abs_heatSingularVal κ) := by
  rw [heatSpectralAffine_def, contLinear_diagLpAffine]
/-- Exact Gram eigenvalues `exp (-2 π² κ² (n + 1)²)` of `heatSpectralAffine κ b`. -/
theorem gramOp_heatSpectralAffine_single (κ : ℝ) (b : ℓ²(ℕ, ℝ)) (n : ℕ) :
    (heatSpectralAffine κ b).contLinear.gramOp (lp.single 2 n (1 : ℝ)) =
      Real.exp (-2 * Real.pi ^ 2 * κ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) • lp.single 2 n (1 : ℝ) := by
  rw [contLinear_heatSpectralAffine, gramOp_diagLpOp_single, heatSingularVal_sq]
/-- Injectivity of `(heatSpectralAffine κ b).contLinear`. -/
theorem injective_contLinear_heatSpectralAffine (κ : ℝ) (b : ℓ²(ℕ, ℝ)) :
    Function.Injective (heatSpectralAffine κ b).contLinear :=
  (contLinear_heatSpectralAffine κ b).symm ▸
    (injective_diagLpOp_iff _ _).mpr fun n ↦ (heatSingularVal_pos κ n).ne'
/-- Compactness of `(heatSpectralAffine κ b).contLinear` for `0 < κ`. -/
theorem isCompactOperator_contLinear_heatSpectralAffine {κ : ℝ} (hκ : 0 < κ) (b : ℓ²(ℕ, ℝ)) :
    IsCompactOperator (heatSpectralAffine κ b).contLinear := by
  rw [contLinear_heatSpectralAffine]
  exact isCompactOperator_diagLpOp_of_tendsto_zero (tendsto_heatSingularVal_zero hκ)
/-- Hadamard ill-posedness of `(heatSpectralAffine κ b).contLinear` for `0 < κ`. -/
theorem not_exists_antilipschitzWith_heatSpectralAffine {κ : ℝ} (hκ : 0 < κ) (b : ℓ²(ℕ, ℝ)) :
    ¬ ∃ K : ℝ≥0, AntilipschitzWith K (heatSpectralAffine κ b).contLinear :=
  (not_finiteDimensional_iff_not_antilipschitz_of_isCompactOperator
    (injective_contLinear_heatSpectralAffine κ b)
    (isCompactOperator_contLinear_heatSpectralAffine hκ b)).mp
    not_finiteDimensional_lp_nat_real
/-- Strong gradient-descent convergence on `heatSpectralAffine κ b` for `0 < κ`. -/
theorem tendsto_gradDescentIter_heatSpectralAffine {κ : ℝ} (hκ : 0 < κ)
    {b f q_star : ℓ²(ℕ, ℝ)} (hq_star : heatSpectralAffine κ b q_star = f) {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ 1 / quadLipConst (heatSpectralAffine κ b)) (q₀ : ℓ²(ℕ, ℝ)) :
    Tendsto (gradDescentIter (heatSpectralAffine κ b) f α q₀) atTop (𝓝 q_star) :=
  tendsto_gradDescentIter hq_star (injective_contLinear_heatSpectralAffine κ b)
    (isCompactOperator_contLinear_heatSpectralAffine hκ b) hα_pos hα_le q₀

/-! ### 3.3. Three-Boundary Composite Model (Sections 3.4 & 5.3, `main.tex` lines 363, 932) -/

/-- Decaying singular values `1 / (n + 1)` supported on `n % 3 = l.1` (`l : Fin 3`). -/
noncomputable def thermoComponentSingularVal (l : Fin 3) (n : ℕ) : ℝ :=
  if n % 3 = l.1 then 1 / ((n + 1 : ℕ) : ℝ) else 0
theorem thermoComponentSingularVal_def (l : Fin 3) (n : ℕ) :
    thermoComponentSingularVal l n = if n % 3 = l.1 then 1 / ((n + 1 : ℕ) : ℝ) else 0 := by rfl
private lemma thermoComponentSingularVal_nonneg (l : Fin 3) (n : ℕ) :
    0 ≤ thermoComponentSingularVal l n := by
  rw [thermoComponentSingularVal_def]; split_ifs <;> positivity
private lemma thermoComponentSingularVal_le_one (l : Fin 3) (n : ℕ) :
    thermoComponentSingularVal l n ≤ 1 := by
  rw [thermoComponentSingularVal_def]; split_ifs
  · exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (Nat.cast_nonneg _)
  · exact zero_le_one
theorem bddAbove_abs_thermoComponentSingularVal (l : Fin 3) :
    BddAbove (Set.range fun n ↦ |thermoComponentSingularVal l n|) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; dsimp only; rw [abs_of_nonneg (thermoComponentSingularVal_nonneg l n)]
         exact thermoComponentSingularVal_le_one l n⟩
/-- Decay `thermoComponentSingularVal l n → 0` as `n → ∞`. -/
theorem tendsto_thermoComponentSingularVal_zero (l : Fin 3) :
    Tendsto (thermoComponentSingularVal l) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (thermoComponentSingularVal_nonneg l) fun n ↦ by
      rw [thermoComponentSingularVal_def]; split_ifs
      · rw [Nat.cast_add, Nat.cast_one]
      · positivity

/-- Explicit 3-component infinite-dimensional continuous affine forward model on `ℓ²(ℕ, ℝ)`,
observing residue classes `n % 3 = l.1` with shift `lp.single 2 l.1 1`. -/
noncomputable def thermoCompositeModel (l : Fin 3) : ℓ²(ℕ, ℝ) →ᴬ[ℝ] ℓ²(ℕ, ℝ) :=
  diagLpAffine (thermoComponentSingularVal l) (bddAbove_abs_thermoComponentSingularVal l)
    (lp.single 2 l.1 (1 : ℝ))
theorem thermoCompositeModel_def (l : Fin 3) : thermoCompositeModel l =
    diagLpAffine (thermoComponentSingularVal l) (bddAbove_abs_thermoComponentSingularVal l)
      (lp.single 2 l.1 (1 : ℝ)) := by rfl
/-- No single boundary component `(thermoCompositeModel l).contLinear` is injective. -/
theorem not_injective_contLinear_thermoCompositeModel (l : Fin 3) :
    ¬ Function.Injective (thermoCompositeModel l).contLinear := by
  rw [thermoCompositeModel_def, contLinear_diagLpAffine, injective_diagLpOp_iff]
  intro hall; have hmod : (l.1 + 1) % 3 ≠ l.1 := by have := l.2; omega
  exact hall (l.1 + 1) (by simp [thermoComponentSingularVal_def, hmod])
/-- Every boundary component `(thermoCompositeModel l).contLinear` is a compact operator. -/
theorem isCompactOperator_contLinear_thermoCompositeModel (l : Fin 3) :
    IsCompactOperator (thermoCompositeModel l).contLinear := by
  rw [thermoCompositeModel_def, contLinear_diagLpAffine]
  exact isCompactOperator_diagLpOp_of_tendsto_zero (tendsto_thermoComponentSingularVal_zero l)
/-- The assembled 3-component operator `(piLpAffine thermoCompositeModel).contLinear` is injective
even though none of its individual components is injective. -/
theorem injective_contLinear_piLpAffine_thermoCompositeModel :
    Function.Injective (piLpAffine thermoCompositeModel).contLinear := by
  rw [injective_contLinear_piLpAffine_iff]; intro v hv; ext n
  let l : Fin 3 := ⟨n % 3, Nat.mod_lt n (by decide)⟩
  have hln := congrArg (fun z : ℓ²(ℕ, ℝ) ↦ z n) (hv l)
  simp only [thermoCompositeModel_def, contLinear_diagLpAffine, diagLpOp_apply,
    thermoComponentSingularVal_def, l, ↓reduceIte, lp.coeFn_zero, Pi.zero_apply] at hln
  exact (mul_eq_zero.mp hln).resolve_left (one_div_ne_zero (by exact_mod_cast Nat.succ_ne_zero n))
/-- Compactness of the assembled operator `(piLpAffine thermoCompositeModel).contLinear`. -/
theorem isCompactOperator_contLinear_piLpAffine_thermoCompositeModel :
    IsCompactOperator (piLpAffine thermoCompositeModel).contLinear :=
  isCompactOperator_contLinear_piLpAffine isCompactOperator_contLinear_thermoCompositeModel
/-- Hadamard ill-posedness of `(piLpAffine thermoCompositeModel).contLinear`. -/
theorem not_exists_antilipschitzWith_piLpAffine_thermoCompositeModel :
    ¬ ∃ K : ℝ≥0, AntilipschitzWith K (piLpAffine thermoCompositeModel).contLinear :=
  (not_finiteDimensional_iff_not_antilipschitz_of_isCompactOperator
    injective_contLinear_piLpAffine_thermoCompositeModel
    isCompactOperator_contLinear_piLpAffine_thermoCompositeModel).mp
    not_finiteDimensional_lp_nat_real
/-- Joint infinite-dimensional non-vacuity of the composite quadratic framework on
`thermoCompositeModel`. -/
theorem thermoCompositeModel_nonvacuity :
    ∃ (q_star : ℓ²(ℕ, ℝ)) (f : Fin 3 → ℓ²(ℕ, ℝ)),
      q_star ≠ 0 ∧ (∀ l, thermoCompositeModel l q_star = f l) ∧
      (∀ l, ¬ Function.Injective (thermoCompositeModel l).contLinear) ∧
      Function.Injective (piLpAffine thermoCompositeModel).contLinear ∧
      IsCompactOperator (piLpAffine thermoCompositeModel).contLinear ∧
      (∀ q, compositeQuadMisfit thermoCompositeModel f q =
        quadMisfit (piLpAffine thermoCompositeModel) (piLpTarget f) q) ∧
      (∀ α : ℝ, 0 < α → α ≤ 1 / quadLipConst (piLpAffine thermoCompositeModel) → ∀ q₀ : ℓ²(ℕ, ℝ),
        Tendsto (gradDescentIter (piLpAffine thermoCompositeModel) (piLpTarget f) α q₀)
          atTop (𝓝 q_star)) := by
  let q_star : ℓ²(ℕ, ℝ) := lp.single 2 0 (1 : ℝ)
  let f : Fin 3 → ℓ²(ℕ, ℝ) := fun l ↦ thermoCompositeModel l q_star
  have hpi := (piLpAffine_eq_piLpTarget_iff thermoCompositeModel f q_star).mpr fun _ ↦ rfl
  exact ⟨q_star, f, lp_single_one_ne_zero 0, fun _ ↦ rfl,
    not_injective_contLinear_thermoCompositeModel,
    injective_contLinear_piLpAffine_thermoCompositeModel,
    isCompactOperator_contLinear_piLpAffine_thermoCompositeModel,
    fun q ↦ (quadMisfit_piLpAffine thermoCompositeModel f q).symm,
    fun α hα0 hα1 q₀ ↦ tendsto_gradDescentIter hpi
      injective_contLinear_piLpAffine_thermoCompositeModel
      isCompactOperator_contLinear_piLpAffine_thermoCompositeModel hα0 hα1 q₀⟩

/-! ### 3.4. Infinite-Dimensional Strongly Convex Model (Section 4, Theorem 5) -/

/-- Bounded coercive diagonal entries `1 + 1 / (n + 2)` on `ℓ²(ℕ, ℝ)`. -/
noncomputable def strongConvexSingularVal (n : ℕ) : ℝ := 1 + 1 / ((n + 2 : ℕ) : ℝ)
theorem strongConvexSingularVal_def (n : ℕ) :
    strongConvexSingularVal n = 1 + 1 / ((n + 2 : ℕ) : ℝ) := by rfl
/-- Uniform lower bound `1 ≤ strongConvexSingularVal n`. -/
theorem one_le_strongConvexSingularVal (n : ℕ) : 1 ≤ strongConvexSingularVal n := by
  rw [strongConvexSingularVal_def]; linarith [show (0 : ℝ) ≤ 1 / ((n + 2 : ℕ) : ℝ) by positivity]
/-- Sharp upper bound `strongConvexSingularVal n ≤ 3 / 2` (attained at `n = 0`). -/
theorem strongConvexSingularVal_le_three_halves (n : ℕ) : strongConvexSingularVal n ≤ 3 / 2 := by
  rw [strongConvexSingularVal_def]
  linarith [one_div_le_one_div_of_le zero_lt_two
    (show (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) by exact_mod_cast Nat.le_add_left 2 n)]
theorem bddAbove_abs_strongConvexSingularVal :
    BddAbove (Set.range fun n ↦ |strongConvexSingularVal n|) :=
  ⟨3 / 2, by rintro _ ⟨n, rfl⟩; dsimp only
             rw [abs_of_nonneg (zero_le_one.trans (one_le_strongConvexSingularVal n))]
             exact strongConvexSingularVal_le_three_halves n⟩
/-- Infinite-dimensional strongly convex continuous affine operator on `ℓ²(ℕ, ℝ)`. -/
noncomputable def strongConvexSpectralAffine (b : ℓ²(ℕ, ℝ)) : ℓ²(ℕ, ℝ) →ᴬ[ℝ] ℓ²(ℕ, ℝ) :=
  diagLpAffine strongConvexSingularVal bddAbove_abs_strongConvexSingularVal b
theorem strongConvexSpectralAffine_def (b : ℓ²(ℕ, ℝ)) : strongConvexSpectralAffine b =
    diagLpAffine strongConvexSingularVal bddAbove_abs_strongConvexSingularVal b := by rfl
@[simp, grind =] theorem contLinear_strongConvexSpectralAffine (b : ℓ²(ℕ, ℝ)) :
    (strongConvexSpectralAffine b).contLinear =
      diagLpOp strongConvexSingularVal bddAbove_abs_strongConvexSingularVal := by
  rw [strongConvexSpectralAffine_def, contLinear_diagLpAffine]
/-- Exact gradient Lipschitz constant `quadLipConst (strongConvexSpectralAffine b) = 9 / 4`. -/
theorem quadLipConst_strongConvexSpectralAffine (b : ℓ²(ℕ, ℝ)) :
    quadLipConst (strongConvexSpectralAffine b) = 9 / 4 := by
  rw [strongConvexSpectralAffine_def, quadLipConst_diagLpAffine]
  have hsup : (⨆ n : ℕ, |strongConvexSingularVal n|) = 3 / 2 :=
    le_antisymm (ciSup_le fun n ↦ by
      rw [abs_of_nonneg (zero_le_one.trans (one_le_strongConvexSingularVal n))]
      exact strongConvexSingularVal_le_three_halves n)
      (le_trans (by rw [strongConvexSingularVal_def]; norm_num)
        (le_ciSup bddAbove_abs_strongConvexSingularVal 0))
  rw [hsup]; norm_num
/-- Global `1`-strong convexity of `quadMisfit (strongConvexSpectralAffine b) f` on `ℓ²(ℕ, ℝ)`. -/
theorem strongConvexOn_quadMisfit_strongConvexSpectralAffine (b f : ℓ²(ℕ, ℝ)) :
    StrongConvexOn Set.univ 1 (quadMisfit (strongConvexSpectralAffine b) f) := by
  simpa only [one_pow, strongConvexSpectralAffine_def] using
    strongConvexOn_quadMisfit_diagLpAffine (d := strongConvexSingularVal)
      (hd := bddAbove_abs_strongConvexSingularVal) b f zero_lt_one fun n ↦
        (one_le_strongConvexSingularVal n).trans (le_abs_self _)
/-- Geometric `(5 / 9) ^ k` squared-error contraction of `zeroMomentIter` on
`strongConvexSpectralAffine b`. -/
theorem norm_zeroMomentIter_strongConvexSpectralAffine_sub_sq_le
    {b f q_star : ℓ²(ℕ, ℝ)} (hq_star : strongConvexSpectralAffine b q_star = f)
    (q₀ : ℓ²(ℕ, ℝ)) (k : ℕ) :
    ‖zeroMomentIter (strongConvexSpectralAffine b) f q₀ k - q_star‖ ^ 2 ≤
      (5 / 9 : ℝ) ^ k * ‖q₀ - q_star‖ ^ 2 := by
  have hrate := norm_zeroMomentIter_sub_sq_le_pow_of_strongConvexOn hq_star zero_lt_one
    (strongConvexOn_quadMisfit_strongConvexSpectralAffine b f) q₀ k
  rwa [quadLipConst_strongConvexSpectralAffine,
    show (1 : ℝ) - 1 / (9 / 4 : ℝ) = 5 / 9 by norm_num] at hrate
/-- Strong iterate convergence `zeroMomentIter (strongConvexSpectralAffine b) f q₀ → q_star`. -/
theorem tendsto_zeroMomentIter_strongConvexSpectralAffine
    {b f q_star : ℓ²(ℕ, ℝ)} (hq_star : strongConvexSpectralAffine b q_star = f) (q₀ : ℓ²(ℕ, ℝ)) :
    Tendsto (zeroMomentIter (strongConvexSpectralAffine b) f q₀) atTop (𝓝 q_star) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrhs : Tendsto (fun k : ℕ ↦ (5 / 9 : ℝ) ^ k * ‖q₀ - q_star‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const
      (‖q₀ - q_star‖ ^ 2)
  have hsq := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ sq_nonneg _) (norm_zeroMomentIter_strongConvexSpectralAffine_sub_sq_le hq_star q₀)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
/-- Infinite-dimensional non-vacuity witness for geometric convergence of `zeroMomentIter` under
`1`-strong convexity with `b ≠ 0` and `q_star ≠ 0`. -/
theorem strongConvexSpectralAffine_nonvacuity :
    ¬ FiniteDimensional ℝ ℓ²(ℕ, ℝ) ∧ ∃ b q_star f : ℓ²(ℕ, ℝ),
      b ≠ 0 ∧ q_star ≠ 0 ∧ strongConvexSpectralAffine b q_star = f ∧
      StrongConvexOn Set.univ 1 (quadMisfit (strongConvexSpectralAffine b) f) ∧
      (∀ q₀ k, ‖zeroMomentIter (strongConvexSpectralAffine b) f q₀ k - q_star‖ ^ 2 ≤
        (5 / 9 : ℝ) ^ k * ‖q₀ - q_star‖ ^ 2) ∧
      (∀ q₀, Tendsto (zeroMomentIter (strongConvexSpectralAffine b) f q₀) atTop (𝓝 q_star)) :=
  ⟨not_finiteDimensional_lp_nat_real, lp.single 2 1 1, lp.single 2 0 1,
    strongConvexSpectralAffine (lp.single 2 1 1) (lp.single 2 0 1),
    lp_single_one_ne_zero 1, lp_single_one_ne_zero 0, rfl,
    strongConvexOn_quadMisfit_strongConvexSpectralAffine _ _,
    norm_zeroMomentIter_strongConvexSpectralAffine_sub_sq_le rfl,
    tendsto_zeroMomentIter_strongConvexSpectralAffine rfl⟩

end Papers.arxiv_2506_04866
