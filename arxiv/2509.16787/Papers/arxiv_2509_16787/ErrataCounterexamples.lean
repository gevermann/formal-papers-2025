module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Han, Moises Gomez Solis, "On the
   Ballistic Transport for limit-periodic Jacobi Matrices", arXiv:2509.16787 (v1),
   https://arxiv.org/abs/2509.16787. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16787.GroupVelocity
public import Papers.arxiv_2509_16787.HeisenbergEvolution
public import Papers.arxiv_2509_16787.FoldedSpectrum

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formalization Notes and Statement Discrepancies

Verified counterexamples on genuine Jacobi-operator carriers (`L2Z`, `LInftyReal`,
`floquetMatrix`, `groupVelocityOp`, `heisenbergMomentumIntegral`, `heisenbergPosition`)
documenting two statement discrepancies in Rui Han and Moises Gomez Solis, *On the Ballistic
Transport for limit-periodic Jacobi Matrices* (`arXiv:2509.16787v1`), proved under standard Lean
axioms:

1. **Normalization factor $1/(2\pi)$ in `Q_q(\theta)`** (`Section 4`, line 624, `Appendix B`):
for `(a, b) = (1, 0)` at $\theta = 1/4$,
   `q * deriv λ_{1,0}(1/4) • P_0(1/4)` differs from $P_0(1/4) A_1(1/4) P_0(1/4)$ and from the
   time average by $2 - 4\pi \neq 0$, and on $\ell^2(\mathbb{Z})$ `groupVelocityOp` matches
   `momentumOperator 1` and $t^{-1} X_{\mathfrak{J}}(t)$ while $2\pi Q_1$ does not.
2. **$\ell^2(\mathbb{Z}) \to \ell^2(\mathbb{Z})$ vs. $\ell^1(\mathbb{Z}) \to \ell^2(\mathbb{Z})$
   norm in Theorem 4.1**: for `(a, b) = (1, 0)` in
   $\mathcal{J}(2) \cap \mathrm{EC}(7 c_1(2) + 1)$ and $q_n = 2^n \cdot 4$, both Estimate I and
   Estimate II fail in the $\ell^2 \to \ell^2$ operator norm squared for every `n : ℕ`.

## Main declarations

- `counterexample_unnormalized_groupVelocity_diagonal`
- `counterexample_thm41_l2_opNorm`
-/

public section

noncomputable section

open Filter Topology Complex MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2509_16787

/-! ### Shared Commutation and Torus Integration Helpers -/

private lemma one_linfty_apply (n : ℤ) : (1 : LInftyReal) n = 1 := by simp [lp.infty_coeFn_one]

private lemma one_linfty_pos (n : ℤ) : (0 : ℝ) < (1 : LInftyReal) n := by
  rw [one_linfty_apply]; exact zero_lt_one

private lemma floquetConjugate_congr_eq {q : ℕ} (hq : 0 < q)
    (M₁ M₂ : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hm1 : ∀ i j, Measurable fun θ ↦ M₁ θ i j) (hm2 : ∀ i j, Measurable fun θ ↦ M₂ θ i j)
    (hp1 : ∀ θ, M₁ (θ + 1) = M₁ θ) (hp2 : ∀ θ, M₂ (θ + 1) = M₂ θ)
    {C₁ C₂ : ℝ} (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂)
    (hb1 : ∀ θ, ‖M₁ θ‖ ≤ C₁) (hb2 : ∀ θ, ‖M₂ θ‖ ≤ C₂)
    (hpt : ∀ θ : ℝ, M₁ θ = M₂ θ) :
    floquetConjugate hq M₁ hm1 hp1 hC1 hb1 = floquetConjugate hq M₂ hm2 hp2 hC2 hb2 := by
  ext ϕ : 1; rw [floquetConjugate_apply, floquetConjugate_apply]; congr 1
  refine PiLp.ext fun i ↦ ?_; ext1
  filter_upwards [fiberwiseOp_apply_ae M₁ hm1 hp1 hC1 hb1 (floquetTransform hq ϕ) i,
    fiberwiseOp_apply_ae M₂ hm2 hp2 hC2 hb2 (floquetTransform hq ϕ) i] with t ht1 ht2
  rw [ht1, ht2]
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Function.Periodic.lift_coe, hpt θ]

private lemma integrable_finset_sum_torus {ι : Type*} (s : Finset ι)
    (f : ι → AddCircle (1 : ℝ) → ℝ) (hf : ∀ i ∈ s, Integrable (f i) torusHaar) :
    Integrable (fun t ↦ ∑ i ∈ s, f i t) torusHaar := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_torus {ι : Type*} (s : Finset ι)
    (f : ι → AddCircle (1 : ℝ) → ℝ) (hf : ∀ i ∈ s, Integrable (f i) torusHaar) :
    ∫ t, ∑ i ∈ s, f i t ∂torusHaar = ∑ i ∈ s, ∫ t, f i t ∂torusHaar := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_torus s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma freeLaplacian_commute_momentum :
    Commute (momentumOperator (1 : LInftyReal))
      (JacobiOperator.jacobiOperator (1 : LInftyReal) 0) := by
  change momentumOperator 1 ∘L JacobiOperator.jacobiOperator 1 0 =
    JacobiOperator.jacobiOperator 1 0 ∘L momentumOperator 1
  ext ψ n
  simp only [ContinuousLinearMap.comp_apply, momentumOperator_apply,
    JacobiOperator.jacobiOperator_apply, one_linfty_apply, lp.coeFn_zero, Pi.zero_apply,
    Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero, add_sub_cancel_right,
    sub_add_cancel]
  ring

private lemma heisenbergMomentumIntegral_freeLaplacian (t : ℝ) :
    heisenbergMomentumIntegral (1 : LInftyReal) 0 t =
      t • momentumOperator (1 : LInftyReal) := by
  have hconst : ∀ s : ℝ,
      schrodingerPropagator (JacobiOperator.jacobiOperator (1 : LInftyReal) 0) (-s) ∘L
        (momentumOperator (1 : LInftyReal) ∘L
          schrodingerPropagator (JacobiOperator.jacobiOperator (1 : LInftyReal) 0) s) =
        momentumOperator (1 : LInftyReal) := by
    intro s
    have hcomm : Commute (momentumOperator (1 : LInftyReal))
        (schrodingerPropagator (JacobiOperator.jacobiOperator (1 : LInftyReal) 0) s) := by
      rw [schrodingerPropagator_def]
      exact (freeLaplacian_commute_momentum.smul_right _).exp_right
    have hcomp : momentumOperator (1 : LInftyReal) ∘L
          schrodingerPropagator (JacobiOperator.jacobiOperator (1 : LInftyReal) 0) s =
        schrodingerPropagator (JacobiOperator.jacobiOperator (1 : LInftyReal) 0) s ∘L
          momentumOperator (1 : LInftyReal) := hcomm.eq
    rw [hcomp, ← ContinuousLinearMap.comp_assoc, schrodingerPropagator_neg_comp,
      ContinuousLinearMap.id_comp]
  rw [heisenbergMomentumIntegral_def]; simp_rw [hconst]
  rw [intervalIntegral.integral_const, sub_zero]

/-! ### Counterexample 1: Missing $1/(2\pi)$ Factor in `Q_q(\theta)` -/

private lemma freeLaplacian_isPeriodicRBounded : isPeriodicRBounded 1 1 (1 : LInftyReal) 0 :=
  ⟨⟨zero_lt_one, fun n ↦ by simp [one_linfty_apply]⟩, ⟨zero_lt_one, fun n ↦ by simp⟩⟩

private lemma freeLaplacian_isExponentialClass {η : ℝ} (hη : 0 < η) :
    IsExponentialClass η (1 : LInftyReal) 0 :=
  (isExponentialClass_iff _ _ _).mpr ⟨hη, fun n ↦ 2 ^ n, fun _ ↦ 1, fun _ ↦ 0,
    fun n ↦ ⟨⟨by positivity, fun _ ↦ by simp⟩, ⟨2, by ring⟩,
      (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)).ne⟩,
    by simp only [sub_self, norm_zero, mul_zero, tendsto_const_nhds]⟩

private lemma floquetMatrix_freeLaplacian_apply (θ : ℝ) :
    floquetMatrix 1 (1 : LInftyReal) 0 θ 0 0 = 2 * Complex.cos (2 * Real.pi * (θ : ℂ)) := by
  simp only [floquetMatrix_apply, Fin.val_zero, zero_add, Nat.mod_self, ↓reduceIte,
    lp.coeFn_zero, Pi.zero_apply, one_linfty_apply, Complex.ofReal_zero, Complex.ofReal_one,
    one_mul, zero_add, floquetPhase_def, Complex.ofReal_neg]
  rw [Complex.cos,
    show 2 * Real.pi * (θ : ℂ) * Complex.I = (2 * Real.pi * (θ : ℂ)) * Complex.I by ring,
    show 2 * Real.pi * -(θ : ℂ) * Complex.I = -(2 * Real.pi * (θ : ℂ)) * Complex.I by ring]
  ring

private lemma floquetEigenvalue_freeLaplacian (θ : ℝ) :
    floquetEigenvalue 1 (1 : LInftyReal) 0 θ 0 = 2 * Real.cos (2 * Real.pi * θ) := by
  have hev := floquetDiscriminantPoly_eval_floquetEigenvalue (b := (0 : LInftyReal))
    zero_lt_one one_linfty_pos θ 0
  have hpoly : (floquetDiscriminantPoly 1 (1 : LInftyReal) 0).eval
      (floquetEigenvalue 1 1 0 θ 0) = floquetEigenvalue 1 1 0 θ 0 := by
    rw [floquetDiscriminantPoly_def]
    simp [dirichletPolyPReal_one, dirichletPolyQReal_zero, one_linfty_apply]
  rwa [hpoly] at hev

private lemma deriv_floquetEigenvalue_freeLaplacian_quarter :
    deriv (fun x : ℝ ↦ floquetEigenvalue 1 (1 : LInftyReal) 0 x 0) (1 / 4) = -4 * Real.pi := by
  rw [show (fun x : ℝ ↦ floquetEigenvalue 1 (1 : LInftyReal) 0 x 0) =
    fun x : ℝ ↦ 2 * Real.cos (2 * Real.pi * x) from funext floquetEigenvalue_freeLaplacian]
  have hd : HasDerivAt (fun x : ℝ ↦ 2 * Real.cos (2 * Real.pi * x))
      (2 * (-Real.sin (2 * Real.pi * (1 / 4)) * (2 * Real.pi))) (1 / 4) := by
    simpa [mul_assoc] using ((Real.hasDerivAt_cos (2 * Real.pi * (1 / 4))).comp (1 / 4)
      (by simpa using (hasDerivAt_id (1 / 4 : ℝ)).const_mul (2 * Real.pi))).const_mul 2
  rw [hd.deriv, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; ring

private lemma momentumMatrix_freeLaplacian_apply (θ : ℝ) :
    momentumMatrix 1 (1 : LInftyReal) θ 0 0 = ((-2 * Real.sin (2 * Real.pi * θ) : ℝ) : ℂ) := by
  simp only [momentumMatrix_apply, Fin.val_zero, zero_add, Nat.mod_self, ↓reduceIte,
    one_linfty_apply, Complex.ofReal_one, mul_one, floquetPhase_def, Complex.ofReal_neg]
  rw [show 2 * Real.pi * (θ : ℂ) * Complex.I = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    show 2 * Real.pi * -(θ : ℂ) * Complex.I = ((-(2 * Real.pi * θ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  push_cast; rw [Complex.cos_neg, Complex.sin_neg]
  linear_combination (2 * Complex.sin (2 * (Real.pi : ℂ) * (θ : ℂ))) * Complex.I_mul_I

private lemma groupVelocityOp_freeLaplacian_eq :
    groupVelocityOp (by norm_num : (0 : ℕ) < 1) (1 : LInftyReal) 0 one_linfty_pos =
      momentumOperator (1 : LInftyReal) := by
  have hp1 : isPeriodic 1 (1 : LInftyReal) 1 := ⟨zero_lt_one, fun _ ↦ by simp⟩
  rw [momentumOperator_eq_floquetConjugate (by norm_num : (0 : ℕ) < 1) hp1, groupVelocityOp_def]
  refine floquetConjugate_congr_eq zero_lt_one _ _ _ _ _ _ (by positivity) (by positivity) _ _
    fun θ ↦ ?_
  by_cases hθ : Real.sin (2 * Real.pi * θ) = 0
  · rw [groupVelocityMatrix_def, ite_eq_left_iff.mpr fun h ↦ (h hθ).elim]
    ext i j; fin_cases i; fin_cases j
    change (0 : ℂ) = momentumMatrix 1 (1 : LInftyReal) θ 0 0
    rw [momentumMatrix_freeLaplacian_apply θ, hθ]; simp
  · rw [groupVelocityMatrix_eq_sum_pinch zero_lt_one one_linfty_pos hθ, Fin.sum_univ_one]
    have hsum := sum_floquetSpectralProj (b := (0 : LInftyReal)) zero_lt_one one_linfty_pos hθ
    rw [Fin.sum_univ_one] at hsum; rw [hsum, Matrix.one_mul, Matrix.mul_one]

/-- **Counterexample 1** (missing $1/(2\pi)$ factor in `Q_q(\theta)` at `Section 4`, line 624,
and `Appendix B`):
for `(a, b) = (1, 0)` (`isPeriodicRBounded 1 1 1 0` and `IsExponentialClass η 1 0` for all
$\eta > 0$), at $q = 1, \theta = 1/4$ the unnormalized operator $Q_1^{\mathrm{unnorm}}(1/4)$
differs from $P_0(1/4) A_1(1/4) P_0(1/4)$ and from the time average by $2 - 4\pi \neq 0$, and on
$\ell^2(\mathbb{Z})$ at $\phi = \delta_0 \in \mathfrak{D}(X)$,
$t^{-1} X_{\mathfrak{J}_{1,0}}(t)\phi = A_1\phi = Q_1\phi$ for all $t > 0$, whereas
$2\pi Q_1\phi \neq A_1\phi$. -/
theorem counterexample_unnormalized_groupVelocity_diagonal :
    isPeriodicRBounded 1 1 (1 : LInftyReal) 0 ∧
    (∀ η > (0 : ℝ), IsExponentialClass η (1 : LInftyReal) 0) ∧
    (7 * c1Last 1 < 7 * c1Last 1 + 1 ∧
      IsExponentialClass (7 * c1Last 1 + 1) (1 : LInftyReal) 0) ∧
    Real.sin (2 * Real.pi * (1 / 4)) = 1 ∧
    (∀ θ : ℝ, floquetMatrix 1 (1 : LInftyReal) 0 θ 0 0 =
      2 * Complex.cos (2 * Real.pi * (θ : ℂ))) ∧
    (∀ θ : ℝ, floquetEigenvalue 1 (1 : LInftyReal) 0 θ 0 =
      2 * Real.cos (2 * Real.pi * θ)) ∧
    deriv (fun x : ℝ ↦ floquetEigenvalue 1 (1 : LInftyReal) 0 x 0) (1 / 4) = -4 * Real.pi ∧
    momentumMatrix 1 (1 : LInftyReal) (1 / 4) 0 0 = -2 ∧
    (let Q_unnorm : Matrix (Fin 1) (Fin 1) ℂ :=
        ((1 : ℝ) : ℂ) •
          ((deriv (fun x : ℝ ↦ floquetEigenvalue 1 (1 : LInftyReal) 0 x 0) (1 / 4) : ℝ) : ℂ) •
            floquetSpectralProj 1 (1 : LInftyReal) 0 (1 / 4) 0
      let e₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 (1 : ℂ)
      Q_unnorm 0 0 = ((-4 * Real.pi : ℝ) : ℂ) ∧
      (floquetSpectralProj 1 (1 : LInftyReal) 0 (1 / 4) 0 *
        momentumMatrix 1 (1 : LInftyReal) (1 / 4) *
        floquetSpectralProj 1 (1 : LInftyReal) 0 (1 / 4) 0) 0 0 = -2 ∧
      Q_unnorm ≠
        floquetSpectralProj 1 (1 : LInftyReal) 0 (1 / 4) 0 *
          momentumMatrix 1 (1 : LInftyReal) (1 / 4) *
          floquetSpectralProj 1 (1 : LInftyReal) 0 (1 / 4) 0 ∧
      ∀ t : ℝ, t ≠ 0 →
        ⟪e₀, (Q_unnorm -
          (t⁻¹ : ℂ) • ∫ s in (0 : ℝ)..t,
            NormedSpace.exp
                ((Complex.I * (s : ℂ)) • floquetMatrix 1 (1 : LInftyReal) 0 (1 / 4)) *
              momentumMatrix 1 (1 : LInftyReal) (1 / 4) *
              NormedSpace.exp (-(Complex.I * (s : ℂ)) •
                floquetMatrix 1 (1 : LInftyReal) 0 (1 / 4))).toEuclideanLin e₀⟫_ℂ =
          ((2 - 4 * Real.pi : ℝ) : ℂ) ∧
        ⟪e₀, (Q_unnorm -
          (t⁻¹ : ℂ) • ∫ s in (0 : ℝ)..t,
            NormedSpace.exp
                ((Complex.I * (s : ℂ)) • floquetMatrix 1 (1 : LInftyReal) 0 (1 / 4)) *
              momentumMatrix 1 (1 : LInftyReal) (1 / 4) *
              NormedSpace.exp (-(Complex.I * (s : ℂ)) •
                floquetMatrix 1 (1 : LInftyReal) 0 (1 / 4))).toEuclideanLin e₀⟫_ℂ ≠ 0) ∧
    (let ϕ : L2Z := lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ)
      ∃ hϕ : inPositionDomain ϕ,
        (∀ t : ℝ, 0 < t →
          (t⁻¹ : ℝ) • heisenbergPosition (1 : LInftyReal) 0 t ϕ hϕ =
            momentumOperator (1 : LInftyReal) ϕ) ∧
        (∀ (hq1 : (0 : ℕ) < 1) (ha1 : ∀ n : ℤ, 0 < (1 : LInftyReal) n),
          groupVelocityOp hq1 (1 : LInftyReal) 0 ha1 ϕ = momentumOperator (1 : LInftyReal) ϕ ∧
          (2 * Real.pi : ℂ) • groupVelocityOp hq1 (1 : LInftyReal) 0 ha1 ϕ ≠
            momentumOperator (1 : LInftyReal) ϕ)) := by
  have hsin : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hcos : Real.cos (2 * Real.pi * (1 / 4)) = 0 := by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hP0 : floquetSpectralProj 1 (1 : LInftyReal) 0 (1 / 4) 0 = 1 := by
    have hsum := sum_floquetSpectralProj (b := (0 : LInftyReal)) zero_lt_one one_linfty_pos
      (by rw [hsin]; exact one_ne_zero)
    simpa [Fin.sum_univ_one] using hsum
  have hJ0 : floquetMatrix 1 (1 : LInftyReal) 0 (1 / 4) = 0 := by
    ext i j; fin_cases i; fin_cases j
    change floquetMatrix 1 (1 : LInftyReal) 0 (1 / 4) 0 0 = 0
    rw [floquetMatrix_freeLaplacian_apply, show 2 * Real.pi * ((1 / 4 : ℝ) : ℂ) =
      ((2 * Real.pi * (1 / 4 : ℝ) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos, hcos]
    simp
  have hA0 : momentumMatrix 1 (1 : LInftyReal) (1 / 4) 0 0 = -2 := by
    rw [momentumMatrix_freeLaplacian_apply, hsin]; norm_num
  have hpi_ne : (2 - 4 * Real.pi : ℝ) ≠ 0 := by linarith [Real.pi_gt_three]
  refine ⟨freeLaplacian_isPeriodicRBounded, fun η hη ↦ freeLaplacian_isExponentialClass hη,
    ⟨by linarith, freeLaplacian_isExponentialClass (by linarith [c1Last_pos 1])⟩, hsin,
    floquetMatrix_freeLaplacian_apply, floquetEigenvalue_freeLaplacian,
    deriv_floquetEigenvalue_freeLaplacian_quarter, hA0, ?_, ?_⟩
  · dsimp only
    let Q_unnorm : Matrix (Fin 1) (Fin 1) ℂ := ((1 : ℝ) : ℂ) •
      ((deriv (fun x : ℝ ↦ floquetEigenvalue 1 (1 : LInftyReal) 0 x 0) (1 / 4) : ℝ) : ℂ) •
        floquetSpectralProj 1 (1 : LInftyReal) 0 (1 / 4) 0
    let e₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 (1 : ℂ)
    have hQ00 : Q_unnorm 0 0 = ((-4 * Real.pi : ℝ) : ℂ) := by
      dsimp only [Q_unnorm]; rw [deriv_floquetEigenvalue_freeLaplacian_quarter, hP0]; simp
    have hPAP : (floquetSpectralProj 1 (1 : LInftyReal) 0 (1 / 4) 0 *
        momentumMatrix 1 (1 : LInftyReal) (1 / 4) *
        floquetSpectralProj 1 (1 : LInftyReal) 0 (1 / 4) 0) 0 0 = -2 := by
      rw [hP0, Matrix.one_mul, Matrix.mul_one, hA0]
    have hmat_ne : Q_unnorm ≠ floquetSpectralProj 1 (1 : LInftyReal) 0 (1 / 4) 0 *
        momentumMatrix 1 (1 : LInftyReal) (1 / 4) *
        floquetSpectralProj 1 (1 : LInftyReal) 0 (1 / 4) 0 := by
      intro heq
      have h00 := congrFun (congrFun heq 0) 0; rw [hQ00, hPAP] at h00
      have hreal := congrArg Complex.re h00
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.re_ofNat] at hreal
      linarith [Real.pi_gt_three]
    refine ⟨hQ00, hPAP, hmat_ne, fun t ht ↦ ?_⟩
    have hint : (t⁻¹ : ℂ) • ∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((Complex.I * (s : ℂ)) • floquetMatrix 1 (1 : LInftyReal) 0 (1 / 4)) *
          momentumMatrix 1 (1 : LInftyReal) (1 / 4) * NormedSpace.exp (-(Complex.I * (s : ℂ)) •
            floquetMatrix 1 (1 : LInftyReal) 0 (1 / 4)) =
        momentumMatrix 1 (1 : LInftyReal) (1 / 4) := by
      simp_rw [hJ0, smul_zero, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one]
      rw [intervalIntegral.integral_const, sub_zero]
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
      rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht), one_mul]
    have hinner : ∀ M : Matrix (Fin 1) (Fin 1) ℂ, ⟪e₀, M.toEuclideanLin e₀⟫_ℂ = M 0 0 :=
      fun M ↦ by simp [e₀, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct]
    rw [hint, hinner, Matrix.sub_apply]
    change Q_unnorm 0 0 - momentumMatrix 1 (1 : LInftyReal) (1 / 4) 0 0 = _ ∧
      Q_unnorm 0 0 - momentumMatrix 1 (1 : LInftyReal) (1 / 4) 0 0 ≠ 0
    rw [hQ00, hA0]
    refine ⟨by push_cast; ring, ?_⟩
    rw [show ((-4 * Real.pi : ℝ) : ℂ) - -2 = ((2 - 4 * Real.pi : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hpi_ne
  · dsimp only
    let ϕ : L2Z := lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ)
    have hϕ : inPositionDomain ϕ := by
      rw [inPositionDomain_iff]
      refine memℓp_gen (summable_of_ne_finset_zero (s := {(0 : ℤ)}) fun n hn ↦ ?_)
      simp [ϕ, show n ≠ 0 by simpa using hn]
    refine ⟨hϕ, fun t ht ↦ ?_, fun hq1 ha1 ↦ ?_⟩
    · have hX0 : positionOp ϕ hϕ = 0 := by
        ext n; rw [positionOp_apply, lp.coeFn_zero, Pi.zero_apply]
        by_cases hn : n = 0
        · subst hn; simp
        · simp [ϕ, hn]
      rw [heisenbergPosition_eq_add_integral _ _ t hϕ, hX0, zero_add,
        heisenbergMomentumIntegral_freeLaplacian t, smul_apply, smul_smul,
        inv_mul_cancel₀ ht.ne', one_smul]
    · have hQ_eq : groupVelocityOp hq1 (1 : LInftyReal) 0 ha1 =
          momentumOperator (1 : LInftyReal) := by
        have hha : ha1 = one_linfty_pos := Subsingleton.elim _ _
        subst hha; exact groupVelocityOp_freeLaplacian_eq
      have hA_ne : momentumOperator (1 : LInftyReal) ϕ ≠ 0 := fun h0 ↦ by
        have h1 := congrArg (fun ψ : L2Z ↦ ψ (1 : ℤ)) h0
        simp [ϕ, momentumOperator_apply, one_linfty_apply] at h1
      rw [hQ_eq]; refine ⟨rfl, fun heq ↦ hA_ne ?_⟩
      have hsub : ((2 * Real.pi : ℂ) - 1) • momentumOperator (1 : LInftyReal) ϕ = 0 := by
        rw [sub_smul, one_smul, heq, sub_self]
      have hc : (2 * Real.pi : ℂ) - 1 ≠ 0 := fun heq_c ↦ by
        have hre := congrArg Complex.re heq_c; norm_num at hre; linarith [Real.pi_gt_three]
      exact (smul_eq_zero.mp hsub).resolve_left hc

/-! ### Counterexample 2: $\ell^2 \to \ell^2$ vs. $\ell^1 \to \ell^2$ in Theorem 4.1 -/

private def thm41Period (n : ℕ) : ℕ := 2 ^ n * 4

private def thm41Eta : ℝ := 7 * c1Last 2 + 1

private def thm41Delta (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ((thm41Period k : ℝ) ^ 4 + 1)⁻¹ *
    Real.exp (-4 * thm41Eta * (thm41Period k : ℝ))

private lemma thm41Period_pos (n : ℕ) : 0 < thm41Period n := by dsimp [thm41Period]; positivity

private lemma thm41Period_ge_four (n : ℕ) : 4 ≤ thm41Period n := by
  dsimp [thm41Period]; have := Nat.one_le_pow n 2 (by norm_num); nlinarith

private lemma thm41Period_succ (n : ℕ) : thm41Period (n + 1) = 2 * thm41Period n := by
  dsimp [thm41Period]; ring

private lemma six_lt_c1Last_two : 6 < c1Last 2 := by
  rw [c1Last_def, show max (2 : ℝ) 1 = 2 by norm_num]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 6 * 2 ^ 2)]

private lemma thm41Eta_gt : 43 < thm41Eta := by dsimp [thm41Eta]; linarith [six_lt_c1Last_two]

private lemma thm41Delta_pos (k : ℕ) : 0 < thm41Delta k := by dsimp [thm41Delta]; positivity

private lemma thm41Delta_le_half (k : ℕ) : thm41Delta k ≤ 1 / 2 := by
  dsimp only [thm41Delta]
  have hinv : ((thm41Period k : ℝ) ^ 4 + 1)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; linarith [show (0 : ℝ) ≤ (thm41Period k : ℝ) ^ 4 by positivity]
  have hexp : Real.exp (-4 * thm41Eta * (thm41Period k : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [thm41Eta_gt, Nat.cast_nonneg (α := ℝ) (thm41Period k)])
  simpa using mul_le_mul (mul_le_mul_of_nonneg_left hinv (by norm_num)) hexp
    (by positivity) (by norm_num)

private def thm41BPer (k : ℕ) : LInftyReal :=
  ⟨fun n : ℤ ↦ if n % 4 = 0 then thm41Delta k else 0, by
    refine memℓp_infty_iff.mpr ⟨1 / 2, ?_⟩; rintro _ ⟨n, rfl⟩
    dsimp only; rw [Real.norm_eq_abs]; split_ifs
    · rw [abs_of_pos (thm41Delta_pos k)]; exact thm41Delta_le_half k
    · norm_num⟩

private lemma thm41BPer_apply (k : ℕ) (n : ℤ) :
    thm41BPer k n = if n % 4 = 0 then thm41Delta k else 0 := rfl

private lemma thm41BPer_isPeriodic_four (k : ℕ) :
    isPeriodic 4 (1 : LInftyReal) (thm41BPer k) := by
  refine ⟨by norm_num, fun n ↦ ⟨rfl, ?_⟩⟩
  simp only [thm41BPer_apply, show ((4 : ℕ) : ℤ) = (4 : ℤ) from rfl, Int.add_emod_right]

private lemma thm41BPer_isPeriodicRBounded (k : ℕ) :
    isPeriodicRBounded (thm41Period k) 2 (1 : LInftyReal) (thm41BPer k) := by
  refine ⟨⟨by norm_num, fun n ↦ ⟨by norm_num [one_linfty_apply], by norm_num [one_linfty_apply],
    ?_⟩⟩, isPeriodic_of_dvd (thm41BPer_isPeriodic_four k) ⟨2 ^ k, by dsimp [thm41Period]; ring⟩
    (thm41Period_pos k)⟩
  rw [thm41BPer_apply]; split_ifs
  · rw [abs_of_pos (thm41Delta_pos k)]; exact (thm41Delta_le_half k).trans (by norm_num)
  · norm_num

private lemma thm41_jacobi_diff_norm_le (k : ℕ) :
    ‖JacobiOperator.jacobiOperator (1 : LInftyReal) 0 -
        JacobiOperator.jacobiOperator (1 : LInftyReal) (thm41BPer k)‖ ≤ thm41Delta k := by
  rw [show JacobiOperator.jacobiOperator (1 : LInftyReal) 0 -
      JacobiOperator.jacobiOperator (1 : LInftyReal) (thm41BPer k) =
      JacobiOperator.jacobiOperator 0 (-thm41BPer k) by
    ext ψ n; simp [JacobiOperator.jacobiOperator_apply]]
  have hle := JacobiOperator.norm_jacobiOperator_le (0 : LInftyReal) (-thm41BPer k)
  have hb : ‖-thm41BPer k‖ ≤ thm41Delta k := by
    refine lp.norm_le_of_forall_le (thm41Delta_pos k).le fun n ↦ ?_
    rw [Real.norm_eq_abs, lp.coeFn_neg, Pi.neg_apply, abs_neg, thm41BPer_apply]
    split_ifs
    · exact le_of_eq (abs_of_pos (thm41Delta_pos k))
    · rw [abs_zero]; exact (thm41Delta_pos k).le
  linarith [norm_zero (E := LInftyReal)]

private lemma thm41_isExponentialClass :
    Tendsto (fun n : ℕ ↦ (thm41Period (n + 1) : ℝ) ^ 3 *
      Real.exp (thm41Eta * (thm41Period n : ℝ)) *
      ‖JacobiOperator.jacobiOperator (1 : LInftyReal) 0 -
        JacobiOperator.jacobiOperator (1 : LInftyReal) (thm41BPer n)‖) atTop (𝓝 0) ∧
    IsExponentialClass thm41Eta (1 : LInftyReal) 0 := by
  have hbound : ∀ n : ℕ, (thm41Period (n + 1) : ℝ) ^ 3 *
      Real.exp (thm41Eta * (thm41Period n : ℝ)) *
      ‖JacobiOperator.jacobiOperator (1 : LInftyReal) 0 -
        JacobiOperator.jacobiOperator (1 : LInftyReal) (thm41BPer n)‖ ≤
      4 * (Real.exp (-12 * thm41Eta)) ^ n := by
    intro n
    have hq_ge1 : (1 : ℝ) ≤ (thm41Period n : ℝ) := by
      exact_mod_cast (by have := thm41Period_ge_four n; omega : 1 ≤ thm41Period n)
    have hq_succ : (thm41Period (n + 1) : ℝ) = 2 * (thm41Period n : ℝ) := by
      exact_mod_cast thm41Period_succ n
    have hq_lin : (4 : ℝ) * (n : ℝ) ≤ (thm41Period n : ℝ) := by
      have hcast : (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
      rw [show (thm41Period n : ℝ) = ((2 ^ n : ℕ) : ℝ) * 4 by
        dsimp [thm41Period]; push_cast; ring]
      nlinarith
    have hfrac : (thm41Period n : ℝ) ^ 3 * ((thm41Period n : ℝ) ^ 4 + 1)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      have h3 : (0 : ℝ) ≤ (thm41Period n : ℝ) ^ 3 := by positivity
      nlinarith [hq_ge1, h3]
    have hexp_comb : Real.exp (thm41Eta * (thm41Period n : ℝ)) *
        Real.exp (-4 * thm41Eta * (thm41Period n : ℝ)) ≤ (Real.exp (-12 * thm41Eta)) ^ n := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by nlinarith [thm41Eta_gt])
    calc (thm41Period (n + 1) : ℝ) ^ 3 * Real.exp (thm41Eta * (thm41Period n : ℝ)) *
          ‖JacobiOperator.jacobiOperator (1 : LInftyReal) 0 -
            JacobiOperator.jacobiOperator (1 : LInftyReal) (thm41BPer n)‖
        ≤ (thm41Period (n + 1) : ℝ) ^ 3 * Real.exp (thm41Eta * (thm41Period n : ℝ)) *
            thm41Delta n :=
          mul_le_mul_of_nonneg_left (thm41_jacobi_diff_norm_le n) (by positivity)
      _ = 4 * ((thm41Period n : ℝ) ^ 3 * ((thm41Period n : ℝ) ^ 4 + 1)⁻¹) *
            (Real.exp (thm41Eta * (thm41Period n : ℝ)) *
              Real.exp (-4 * thm41Eta * (thm41Period n : ℝ))) := by
          rw [hq_succ]; dsimp only [thm41Delta]; ring
      _ ≤ 4 * 1 * (Real.exp (-12 * thm41Eta)) ^ n := by gcongr
      _ = 4 * (Real.exp (-12 * thm41Eta)) ^ n := by ring
  have hpow_lim : Tendsto (fun n : ℕ ↦ 4 * (Real.exp (-12 * thm41Eta)) ^ n) atTop (𝓝 0) := by
    have hlt1 : Real.exp (-12 * thm41Eta) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [thm41Eta_gt])
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt1).const_mul 4
  have hlim : Tendsto (fun n : ℕ ↦ (thm41Period (n + 1) : ℝ) ^ 3 *
      Real.exp (thm41Eta * (thm41Period n : ℝ)) *
      ‖JacobiOperator.jacobiOperator (1 : LInftyReal) 0 -
        JacobiOperator.jacobiOperator (1 : LInftyReal) (thm41BPer n)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_lim
      (fun _ ↦ by positivity) hbound
  refine ⟨hlim, (isExponentialClass_iff _ _ _).mpr ⟨by linarith [thm41Eta_gt], thm41Period,
    fun _ ↦ 1, thm41BPer, fun n ↦ ⟨(thm41BPer_isPeriodicRBounded n).2,
      ⟨2, by rw [thm41Period_succ]; ring⟩,
      (by rw [thm41Period_succ]; linarith [thm41Period_pos n] :
        thm41Period n < thm41Period (n + 1)).ne⟩, hlim⟩⟩

private lemma floquetDiscriminantPoly_four_eval (d x : ℝ) (b₀ : LInftyReal)
    (hb0 : b₀ 0 = d) (hb1 : b₀ 1 = 0) (hb2 : b₀ 2 = 0) (hb3 : b₀ 3 = 0) :
    (floquetDiscriminantPoly 4 (1 : LInftyReal) b₀).eval x - 2 =
      x * (x ^ 3 - d * x ^ 2 - 4 * x + 2 * d) := by
  rw [floquetDiscriminantPoly_def]
  simp only [Nat.reduceSub, Finset.prod_range_succ, Finset.prod_range_zero, one_linfty_apply,
    mul_one, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_zero, dirichletPolyPReal_add_two, dirichletPolyPReal_zero,
    dirichletPolyQReal_add_two, dirichletPolyQReal_zero, Nat.cast_ofNat, Nat.cast_one,
    Nat.zero_add, dirichletPolyPReal_one, dirichletPolyQReal_one]
  rw [show ((1 + 1 : ℕ) : ℤ) = 2 from rfl, show ((2 + 1 : ℕ) : ℤ) = 3 from rfl,
    hb0, hb1, hb2, hb3]
  ring

private lemma deriv_floquetDiscriminantPoly_four_zero_ne_zero (m : ℕ) (j : Fin 4) :
    (floquetDiscriminantPoly 4 (1 : LInftyReal) (thm41BPer m)).derivative.eval
      (floquetEigenvalue 4 (1 : LInftyReal) (thm41BPer m) 0 j) ≠ 0 := by
  let b₀ := thm41BPer m
  let d := thm41Delta m
  have hd_pos : 0 < d := thm41Delta_pos m
  have hd_le : d ≤ 1 / 2 := thm41Delta_le_half m
  have hb0 : b₀ 0 = d := by simp [b₀, thm41BPer_apply]; rfl
  have hb1 : b₀ 1 = 0 := by simp [b₀, thm41BPer_apply]
  have hb2 : b₀ 2 = 0 := by simp [b₀, thm41BPer_apply]
  have hb3 : b₀ 3 = 0 := by simp [b₀, thm41BPer_apply]
  let p : ℝ → ℝ := fun x ↦ x ^ 3 - d * x ^ 2 - 4 * x + 2 * d
  have hp_cont : Continuous p := by fun_prop
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc (by norm_num : (-3 : ℝ) ≤ -1)
    hp_cont.continuousOn (show (0 : ℝ) ∈ Set.Icc (p (-3)) (p (-1)) from
      ⟨by dsimp [p]; nlinarith, by dsimp [p]; nlinarith⟩)
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    hp_cont.continuousOn (show (0 : ℝ) ∈ Set.Icc (p 1) (p 0) from
      ⟨by dsimp [p]; nlinarith, by dsimp [p]; linarith⟩)
  obtain ⟨r₃, hr₃_mem, hr₃_eq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 3)
    hp_cont.continuousOn (show (0 : ℝ) ∈ Set.Icc (p 1) (p 3) from
      ⟨by dsimp [p]; nlinarith, by dsimp [p]; nlinarith⟩)
  have hr₂_pos : 0 < r₂ := lt_of_le_of_ne hr₂_mem.1 fun h ↦ by
    dsimp [p] at hr₂_eq; rw [← h] at hr₂_eq; linarith
  have hr₂_lt1 : r₂ < 1 := lt_of_le_of_ne hr₂_mem.2 fun h ↦ by
    dsimp [p] at hr₂_eq; rw [h] at hr₂_eq; nlinarith
  have hr₃_gt1 : 1 < r₃ := lt_of_le_of_ne hr₃_mem.1 fun h ↦ by
    dsimp [p] at hr₃_eq; rw [← h] at hr₃_eq; nlinarith
  let r : Fin 4 → ℝ := ![r₀, 0, r₂, r₃]
  have hr_strict : StrictMono r := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> dsimp [r] <;> linarith [hr₀_mem.2]
  have hroot : ∀ i : Fin 4, ∃ k : Fin 4, r i = floquetEigenvalue 4 1 b₀ 0 k := by
    intro i
    have hfac := congrArg (Polynomial.eval (r i)) (floquetDiscriminantPoly_sub_two_cos_eq_prod
      (b := b₀) (by norm_num : (0 : ℕ) < 4) one_linfty_pos 0)
    simp only [mul_zero, Real.cos_zero, mul_one, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_X, Finset.prod_const_one,
      one_linfty_apply, one_mul] at hfac
    have hzero : (floquetDiscriminantPoly 4 1 b₀).eval (r i) - 2 = 0 := by
      rw [floquetDiscriminantPoly_four_eval d (r i) b₀ hb0 hb1 hb2 hb3]
      fin_cases i <;> dsimp [r]
      · dsimp [p] at hr₀_eq; rw [hr₀_eq, mul_zero]
      · ring
      · dsimp [p] at hr₂_eq; rw [hr₂_eq, mul_zero]
      · dsimp [p] at hr₃_eq; rw [hr₃_eq, mul_zero]
    rw [hzero, eq_comm, Finset.prod_eq_zero_iff] at hfac
    obtain ⟨k, _, hk⟩ := hfac; exact ⟨k, sub_eq_zero.mp hk⟩
  choose φ hφ using hroot
  have hφ_bij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨fun i₁ i₂ heq ↦ hr_strict.injective (by rw [hφ i₁, hφ i₂, heq]), rfl⟩
  have heig_inj : Function.Injective (floquetEigenvalue 4 (1 : LInftyReal) b₀ 0) := by
    intro k₁ k₂ heq
    obtain ⟨i₁, rfl⟩ := hφ_bij.surjective k₁
    obtain ⟨i₂, rfl⟩ := hφ_bij.surjective k₂
    exact congrArg φ (hr_strict.injective (by rw [hφ i₁, hφ i₂, heq]))
  have hprod := deriv_floquetDiscriminantPoly_mul_prod (b := b₀) (by norm_num : (0 : ℕ) < 4)
    one_linfty_pos 0 j
  simp only [one_linfty_apply, Finset.prod_const_one, one_mul] at hprod; rw [hprod]
  exact Finset.prod_ne_zero_iff.mpr fun k hk ↦
    sub_ne_zero.mpr (heig_inj.ne (Finset.mem_erase.mp hk).1.symm)

private lemma exists_small_deriv_four (m : ℕ) :
    ∃ η₀ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ x ∈ Set.Ioo (0 : ℝ) η₀, ∀ j : Fin 4,
      |(4 : ℝ) / (2 * Real.pi) *
        deriv (fun t : ℝ ↦ floquetEigenvalue 4 (1 : LInftyReal) (thm41BPer m) t j) x| <
          1 / 10 := by
  let b₀ := thm41BPer m
  have hrad : ∀ j : Fin 4, ∃ ηj > (0 : ℝ), ∀ x ∈ Set.Ioo (0 : ℝ) (min ηj (1 / 2)),
      |(4 : ℝ) / (2 * Real.pi) *
        deriv (fun t : ℝ ↦ floquetEigenvalue 4 (1 : LInftyReal) b₀ t j) x| < 1 / 10 := by
    intro j
    let F : ℝ → ℝ := fun x ↦
      ((4 : ℝ) / (2 * Real.pi)) * (-4 * Real.pi * Real.sin (2 * Real.pi * x) /
        (floquetDiscriminantPoly 4 (1 : LInftyReal) b₀).derivative.eval
          (floquetEigenvalue 4 (1 : LInftyReal) b₀ x j))
    have hF_cont : ContinuousAt F 0 := by
      have hden : ContinuousAt (fun x : ℝ ↦ (floquetDiscriminantPoly 4 (1 : LInftyReal)
          b₀).derivative.eval (floquetEigenvalue 4 (1 : LInftyReal) b₀ x j)) 0 :=
        ((floquetDiscriminantPoly 4 1 b₀).derivative.continuous.comp
          (continuous_floquetEigenvalue 4 1 b₀ j)).continuousAt
      exact continuousAt_const.mul (((continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousAt).div
        hden (deriv_floquetDiscriminantPoly_four_zero_ne_zero m j))
    have hF0 : F 0 = 0 := by simp [F]
    have hnhds : ∀ᶠ x in 𝓝 (0 : ℝ), |F x| < 1 / 10 := by
      filter_upwards [hF_cont.eventually
        (Metric.ball_mem_nhds (F 0) (by norm_num : (0 : ℝ) < 1 / 10))] with x hx
      rwa [hF0, Real.dist_eq, sub_zero] at hx
    obtain ⟨ηj, hηj_pos, hηj⟩ := Metric.eventually_nhds_iff.mp hnhds
    refine ⟨ηj, hηj_pos, fun x hx ↦ ?_⟩
    have hx_oo : x ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
    have hsin : Real.sin (2 * Real.pi * x) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hx_oo.1])
        (by nlinarith [Real.pi_pos, hx_oo.2])).ne'
    have hFx := hηj (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2.trans_le (min_le_left _ _))
    dsimp only [F] at hFx
    rwa [← deriv_floquetEigenvalue (b := b₀) (by norm_num : (0 : ℕ) < 4) one_linfty_pos hsin j]
      at hFx
  choose ηf hηf_pos hηf using hrad
  let η₀ : ℝ := min (1 / 4) (Finset.univ.inf' Finset.univ_nonempty ηf)
  have hη₀_pos : 0 < η₀ :=
    lt_min (by norm_num) ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ hηf_pos j)
  have hη₀_lt : η₀ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨η₀, ⟨hη₀_pos, hη₀_lt⟩, fun x hx j ↦ hηf j x ⟨hx.1, hx.2.trans_le (le_min
    ((min_le_right _ _).trans (Finset.inf'_le ηf (Finset.mem_univ j))) hη₀_lt.le)⟩⟩

private def blochPhase (ℓ : ℕ) (θ : ℝ) (s : ℕ) : ℂ :=
  ((Real.sqrt (ℓ : ℝ))⁻¹ : ℂ) *
    Complex.exp (2 * Real.pi * (θ / (ℓ : ℝ) : ℂ) * (s : ℂ) * Complex.I)

private lemma blochPhase_succ (ℓ : ℕ) (θ : ℝ) (s : ℕ) :
    blochPhase ℓ θ (s + 1) = blochPhase ℓ θ s * floquetPhase (θ / (ℓ : ℝ)) := by
  simp only [blochPhase, floquetPhase_def, mul_assoc]
  congr 1; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma blochPhase_zero_wrap {ℓ : ℕ} (hℓ : 0 < ℓ) (θ : ℝ) :
    floquetPhase θ * blochPhase ℓ θ 0 =
      blochPhase ℓ θ (ℓ - 1) * floquetPhase (θ / (ℓ : ℝ)) := by
  have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  have hsub : ((ℓ - 1 : ℕ) : ℂ) = (ℓ : ℂ) - 1 := by rw [Nat.cast_sub hℓ, Nat.cast_one]
  simp only [blochPhase, floquetPhase_def, Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
    mul_one, hsub]
  rw [mul_comm, mul_assoc ((Real.sqrt (ℓ : ℝ))⁻¹ : ℂ), ← Complex.exp_add]
  congr 2; push_cast; field_simp [hℓ0]; ring

private lemma blochPhase_neg_wrap {ℓ : ℕ} (hℓ : 0 < ℓ) (θ : ℝ) :
    floquetPhase (-θ) * blochPhase ℓ θ (ℓ - 1) =
      blochPhase ℓ θ 0 * floquetPhase (-(θ / (ℓ : ℝ))) := by
  have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  have hsub : ((ℓ - 1 : ℕ) : ℂ) = (ℓ : ℂ) - 1 := by rw [Nat.cast_sub hℓ, Nat.cast_one]
  simp only [blochPhase, floquetPhase_def, Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
    mul_one, hsub]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2; push_cast; field_simp [hℓ0]; ring

private lemma blochPhase_pred {ℓ : ℕ} {s : ℕ} (hs : 1 ≤ s) (θ : ℝ) :
    blochPhase ℓ θ (s - 1) = blochPhase ℓ θ s * floquetPhase (-(θ / (ℓ : ℝ))) := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [Nat.succ_sub_one, blochPhase_succ, mul_assoc, floquetPhase_def, floquetPhase_def,
    ← Complex.exp_add]
  rw [show 2 * Real.pi * ((θ / (ℓ : ℝ) : ℝ) : ℂ) * Complex.I +
      2 * Real.pi * ((-(θ / (ℓ : ℝ)) : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
    Complex.exp_zero, mul_one]

private def blochEmbed (ℓ : ℕ) (θ : ℝ) (u : EuclideanSpace ℂ (Fin 4)) :
    EuclideanSpace ℂ (Fin (ℓ * 4)) :=
  WithLp.toLp 2 fun k : Fin (ℓ * 4) ↦
    blochPhase ℓ θ (k.1 / 4) * u.ofLp ⟨k.1 % 4, Nat.mod_lt _ (by norm_num)⟩

private def blochEmbedLin {ℓ : ℕ} (hℓ : 0 < ℓ) (θ : ℝ) :
    EuclideanSpace ℂ (Fin 4) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (ℓ * 4)) where
  toFun := blochEmbed ℓ θ
  map_add' u v := by ext k; simp [blochEmbed, mul_add]
  map_smul' c u := by ext k; simp [blochEmbed]; ring
  norm_map' u := by
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
    let e : Fin (ℓ * 4) ≃ Fin ℓ × Fin 4 :=
      { toFun := fun k ↦ (⟨k.1 / 4, Nat.div_lt_of_lt_mul (mul_comm ℓ 4 ▸ k.2)⟩,
          ⟨k.1 % 4, Nat.mod_lt _ (by norm_num)⟩)
        invFun := fun sj ↦ ⟨sj.1.1 * 4 + sj.2.1, by have := sj.1.2; have := sj.2.2; nlinarith⟩
        left_inv := fun k ↦ by ext; simp [Nat.div_add_mod' k.1 4]
        right_inv := fun ⟨s, j⟩ ↦ by
          have hj := j.2; ext
          · dsimp; omega
          · dsimp; omega }
    have hsq : ‖blochEmbed ℓ θ u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hterm (k : Fin (ℓ * 4)) : ‖(blochEmbed ℓ θ u).ofLp k‖ ^ 2 =
          (ℓ : ℝ)⁻¹ * ‖u.ofLp ⟨k.1 % 4, Nat.mod_lt _ (by norm_num)⟩‖ ^ 2 := by
        dsimp only [blochEmbed, blochPhase]
        rw [norm_mul, norm_mul,
          show 2 * Real.pi * (θ / (ℓ : ℝ) : ℂ) * ((k.1 / 4 : ℕ) : ℂ) * Complex.I =
            ((2 * Real.pi * (θ / (ℓ : ℝ)) * (k.1 / 4 : ℕ) : ℝ) : ℂ) * Complex.I by
              push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hℓ_pos.le]
      simp_rw [hterm]
      rw [← Equiv.sum_comp e.symm (fun k : Fin (ℓ * 4) ↦
        (ℓ : ℝ)⁻¹ * ‖u.ofLp ⟨k.1 % 4, Nat.mod_lt _ (by norm_num)⟩‖ ^ 2), Fintype.sum_prod_type]
      have hsum_j (s : Fin ℓ) : ∑ j : Fin 4,
          (ℓ : ℝ)⁻¹ * ‖u.ofLp ⟨(e.symm (s, j)).1 % 4, Nat.mod_lt _ (by norm_num)⟩‖ ^ 2 =
          (ℓ : ℝ)⁻¹ * ∑ j : Fin 4, ‖u.ofLp j‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmod : (s.1 * 4 + j.1) % 4 = j.1 := by have hj := j.2; omega
        have hfin : (⟨(s.1 * 4 + j.1) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = j :=
          Fin.ext hmod
        change (ℓ : ℝ)⁻¹ * ‖u.ofLp ⟨(s.1 * 4 + j.1) % 4, Nat.mod_lt _ (by norm_num)⟩‖ ^ 2 =
          (ℓ : ℝ)⁻¹ * ‖u.ofLp j‖ ^ 2
        rw [hfin]
      simp_rw [hsum_j, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hℓ_pos.ne', one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def perTridiag (q : ℕ) (d : ℤ → ℂ) (u₀ l₀ : ℂ) (θ : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j ↦
    (if i = j then d (i.1 : ℤ) else 0) +
    (if (i.1 + 1) % q = j.1 then u₀ * (if i.1 + 1 = q then floquetPhase θ else 1) else 0) +
    (if (j.1 + 1) % q = i.1 then l₀ * (if j.1 + 1 = q then floquetPhase (-θ) else 1) else 0)

private lemma perTridiag_blochEmbed {ℓ : ℕ} (hℓ : 0 < ℓ) {d : ℤ → ℂ}
    (hd : ∀ k : ℕ, d (k : ℤ) = d ((k % 4 : ℕ) : ℤ)) (u₀ l₀ : ℂ) (θ : ℝ)
    (u : EuclideanSpace ℂ (Fin 4)) :
    (perTridiag (ℓ * 4) d u₀ l₀ θ).toEuclideanLin (blochEmbed ℓ θ u) =
      blochEmbed ℓ θ ((perTridiag 4 d u₀ l₀ (θ / (ℓ : ℝ))).toEuclideanLin u) := by
  have hℓq : 0 < ℓ * 4 := Nat.mul_pos hℓ (by norm_num)
  ext k
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    blochEmbed, perTridiag, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  let k₀ : Fin 4 := ⟨k.1 % 4, Nat.mod_lt _ (by norm_num)⟩
  let s₀ : ℕ := k.1 / 4
  have hk_decomp : k.1 = s₀ * 4 + k₀.1 := by dsimp [s₀, k₀]; omega
  let k_next : Fin (ℓ * 4) := ⟨(k.1 + 1) % (ℓ * 4), Nat.mod_lt _ hℓq⟩
  let j_next : Fin 4 := ⟨(k₀.1 + 1) % 4, Nat.mod_lt _ (by norm_num)⟩
  let k_prev : Fin (ℓ * 4) := ⟨(k.1 + (ℓ * 4 - 1)) % (ℓ * 4), Nat.mod_lt _ hℓq⟩
  let j_prev : Fin 4 := ⟨(k₀.1 + 3) % 4, Nat.mod_lt _ (by norm_num)⟩
  have hk_next_mod : k_next.1 % 4 = j_next.1 := by
    rw [Nat.mod_mod_of_dvd _ ⟨ℓ, by ring⟩]; dsimp [j_next, k₀]; omega
  have hk_prev_mod : k_prev.1 % 4 = j_prev.1 := by
    dsimp only [k_prev, j_prev, k₀]
    rw [Nat.mod_mod_of_dvd _ ⟨ℓ, by ring⟩, show ℓ * 4 - 1 = (ℓ - 1) * 4 + 3 by omega]; omega
  have hk_prev_iff (x : Fin (ℓ * 4)) : (x.1 + 1) % (ℓ * 4) = k.1 ↔ x = k_prev := by
    constructor
    · intro h; ext; dsimp only [k_prev]
      rw [← h, Nat.mod_add_mod, show x.1 + 1 + (ℓ * 4 - 1) = x.1 + ℓ * 4 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
    · intro h; subst h; dsimp only [k_prev]
      rw [Nat.mod_add_mod, show k.1 + (ℓ * 4 - 1) + 1 = k.1 + ℓ * 4 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
  have hj_prev_iff (x : Fin 4) : (x.1 + 1) % 4 = k₀.1 ↔ x = j_prev := by
    constructor
    · intro h; ext; dsimp only [j_prev]
      rw [← h, Nat.mod_add_mod, show x.1 + 1 + 3 = x.1 + 4 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
    · intro h; subst h; dsimp only [j_prev]
      rw [Nat.mod_add_mod, show k₀.1 + 3 + 1 = k₀.1 + 4 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k₀.2]
  have hdiagL : (∑ x : Fin (ℓ * 4),
      (if k = x then d (k.1 : ℤ) else 0) *
        (blochPhase ℓ θ (x.1 / 4) * u.ofLp ⟨x.1 % 4, Nat.mod_lt _ (by norm_num)⟩)) =
      blochPhase ℓ θ s₀ * (d (k₀.1 : ℤ) * u.ofLp k₀) := by
    rw [Finset.sum_eq_single k (fun x _ hkx ↦ by simp [hkx.symm])
      (fun h ↦ absurd (Finset.mem_univ k) h)]
    simp only [↓reduceIte, hd k.1]
    change d (k₀.1 : ℤ) * (blochPhase ℓ θ s₀ * u.ofLp k₀) = _; ring
  have hdiagR : (∑ x : Fin 4, (if k₀ = x then d (k₀.1 : ℤ) else 0) * u.ofLp x) =
      d (k₀.1 : ℤ) * u.ofLp k₀ := by
    rw [Finset.sum_eq_single k₀ (fun x _ hkx ↦ by simp [hkx.symm])
      (fun h ↦ absurd (Finset.mem_univ k₀) h)]; simp
  have hnextL : (∑ x : Fin (ℓ * 4), (if (k.1 + 1) % (ℓ * 4) = x.1 then
        u₀ * (if k.1 + 1 = ℓ * 4 then floquetPhase θ else 1) else 0) *
        (blochPhase ℓ θ (x.1 / 4) * u.ofLp ⟨x.1 % 4, Nat.mod_lt _ (by norm_num)⟩)) =
      blochPhase ℓ θ s₀ *
        (u₀ * (if k₀.1 + 1 = 4 then floquetPhase (θ / (ℓ : ℝ)) else 1) * u.ofLp j_next) := by
    rw [Finset.sum_eq_single k_next
      (fun x _ hkx ↦ by simp [show (k.1 + 1) % (ℓ * 4) ≠ x.1 from fun h ↦ hkx (Fin.ext h.symm)])
      (fun h ↦ absurd (Finset.mem_univ k_next) h)]
    simp only [k_next, ↓reduceIte, (Fin.ext hk_next_mod :
      (⟨k_next.1 % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = j_next)]
    by_cases hk0_wrap : k₀.1 + 1 = 4
    · simp only [hk0_wrap, ↓reduceIte]
      by_cases hk_wrap : k.1 + 1 = ℓ * 4
      · have hs0 : s₀ = ℓ - 1 := by dsimp [s₀, k₀] at *; omega
        simp only [hk_wrap, ↓reduceIte, Nat.mod_self, Nat.zero_div, hs0]
        rw [show u₀ * floquetPhase θ * (blochPhase ℓ θ 0 * u.ofLp j_next) =
            u₀ * (floquetPhase θ * blochPhase ℓ θ 0) * u.ofLp j_next by ring,
          blochPhase_zero_wrap hℓ θ]; ring
      · have hk_lt : k.1 + 1 < ℓ * 4 := by omega
        have hdiv : (k.1 + 1) % (ℓ * 4) / 4 = s₀ + 1 := by rw [Nat.mod_eq_of_lt hk_lt]; omega
        simp only [hk_wrap, ↓reduceIte, hdiv, blochPhase_succ]; ring
    · have hk_lt : k.1 + 1 < ℓ * 4 := by have := k₀.2; omega
      have hdiv : (k.1 + 1) % (ℓ * 4) / 4 = s₀ := by
        rw [Nat.mod_eq_of_lt hk_lt]; have := k₀.2; omega
      simp only [hk0_wrap, hk_lt.ne, ↓reduceIte, hdiv]; ring
  have hnextR : (∑ x : Fin 4, (if (k₀.1 + 1) % 4 = x.1 then
      u₀ * (if k₀.1 + 1 = 4 then floquetPhase (θ / (ℓ : ℝ)) else 1) else 0) * u.ofLp x) =
      u₀ * (if k₀.1 + 1 = 4 then floquetPhase (θ / (ℓ : ℝ)) else 1) * u.ofLp j_next := by
    rw [Finset.sum_eq_single j_next
      (fun x _ hkx ↦ by simp [show (k₀.1 + 1) % 4 ≠ x.1 from fun h ↦ hkx (Fin.ext h.symm)])
      (fun h ↦ absurd (Finset.mem_univ j_next) h)]; simp [j_next]
  have hprevL : (∑ x : Fin (ℓ * 4), (if (x.1 + 1) % (ℓ * 4) = k.1 then
        l₀ * (if x.1 + 1 = ℓ * 4 then floquetPhase (-θ) else 1) else 0) *
        (blochPhase ℓ θ (x.1 / 4) * u.ofLp ⟨x.1 % 4, Nat.mod_lt _ (by norm_num)⟩)) =
      blochPhase ℓ θ s₀ * (l₀ * (if j_prev.1 + 1 = 4 then
        floquetPhase (-(θ / (ℓ : ℝ))) else 1) * u.ofLp j_prev) := by
    simp_rw [hk_prev_iff]
    rw [Finset.sum_eq_single k_prev (fun x _ hkx ↦ by simp [hkx])
      (fun h ↦ absurd (Finset.mem_univ k_prev) h)]
    simp only [↓reduceIte, (Fin.ext hk_prev_mod :
      (⟨k_prev.1 % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = j_prev)]
    by_cases hj_wrap : j_prev.1 + 1 = 4
    · simp only [hj_wrap, ↓reduceIte]
      have hk0_eq : k₀.1 = 0 := by
        have h := (hj_prev_iff j_prev).2 rfl; rw [hj_wrap, Nat.mod_self] at h; exact h.symm
      by_cases hk_zero : k.1 = 0
      · have hkprev_val : k_prev.1 = ℓ * 4 - 1 := by
          dsimp [k_prev]; rw [hk_zero, zero_add, Nat.mod_eq_of_lt (by omega)]
        have hs0 : s₀ = 0 := by dsimp [s₀]; rw [hk_zero]
        simp only [show k_prev.1 + 1 = ℓ * 4 by omega, ↓reduceIte,
          show k_prev.1 / 4 = ℓ - 1 by rw [hkprev_val]; omega, hs0]
        rw [show l₀ * floquetPhase (-θ) * (blochPhase ℓ θ (ℓ - 1) * u.ofLp j_prev) =
            l₀ * (floquetPhase (-θ) * blochPhase ℓ θ (ℓ - 1)) * u.ofLp j_prev by ring,
          blochPhase_neg_wrap hℓ θ]; ring
      · have hk_ge4 : 4 ≤ k.1 := by omega
        have hkprev_val : k_prev.1 = k.1 - 1 := by
          dsimp only [k_prev]
          rw [show k.1 + (ℓ * 4 - 1) = (k.1 - 1) + ℓ * 4 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        simp only [show k_prev.1 + 1 ≠ ℓ * 4 by have := k.2; omega, ↓reduceIte,
          show k_prev.1 / 4 = s₀ - 1 by rw [hkprev_val]; omega,
          blochPhase_pred (by omega : 1 ≤ s₀)]; ring
    · have hk0_ne : k₀.1 ≠ 0 := fun h0 ↦ hj_wrap (by simp [j_prev, h0])
      have hk_ge1 : 1 ≤ k.1 := by omega
      have hkprev_val : k_prev.1 = k.1 - 1 := by
        dsimp only [k_prev]
        rw [show k.1 + (ℓ * 4 - 1) = (k.1 - 1) + ℓ * 4 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      simp only [hj_wrap, show k_prev.1 + 1 ≠ ℓ * 4 by have := k.2; omega, ↓reduceIte,
        show k_prev.1 / 4 = s₀ by rw [hkprev_val]; omega]; ring
  have hprevR : (∑ x : Fin 4, (if (x.1 + 1) % 4 = k₀.1 then
      l₀ * (if x.1 + 1 = 4 then floquetPhase (-(θ / (ℓ : ℝ))) else 1) else 0) * u.ofLp x) =
      l₀ * (if j_prev.1 + 1 = 4 then floquetPhase (-(θ / (ℓ : ℝ))) else 1) * u.ofLp j_prev := by
    simp_rw [hj_prev_iff]
    rw [Finset.sum_eq_single j_prev (fun x _ hkx ↦ by simp [hkx])
      (fun h ↦ absurd (Finset.mem_univ j_prev) h)]; simp
  rw [hdiagL, hnextL, hprevL]
  change _ = blochPhase ℓ θ s₀ * _
  rw [hdiagR, hnextR, hprevR]; ring

private lemma floquetMatrix_blochEmbed {ℓ : ℕ} (hℓ : 0 < ℓ) (m : ℕ) (θ : ℝ)
    (u : EuclideanSpace ℂ (Fin 4)) :
    (floquetMatrix (ℓ * 4) (1 : LInftyReal) (thm41BPer m) θ).toEuclideanLin
        (blochEmbed ℓ θ u) =
      blochEmbed ℓ θ
        ((floquetMatrix 4 (1 : LInftyReal) (thm41BPer m) (θ / (ℓ : ℝ))).toEuclideanLin u) := by
  have hmat : ∀ q : ℕ, ∀ θ' : ℝ, floquetMatrix q (1 : LInftyReal) (thm41BPer m) θ' =
      perTridiag q (fun n ↦ (thm41BPer m n : ℂ)) 1 1 θ' := fun q θ' ↦ by
    ext i j; simp [floquetMatrix_apply, perTridiag, one_linfty_apply]
  have hd : ∀ k : ℕ, (thm41BPer m (k : ℤ) : ℂ) = (thm41BPer m ((k % 4 : ℕ) : ℤ) : ℂ) := fun k ↦ by
    simp only [thm41BPer_apply, Int.natCast_emod, Nat.cast_ofNat, Int.emod_emod]
  rw [hmat (ℓ * 4) θ, hmat 4 (θ / (ℓ : ℝ))]
  exact perTridiag_blochEmbed hℓ hd 1 1 θ u

private lemma momentumMatrix_blochEmbed_zero {ℓ : ℕ} (hℓ : 0 < ℓ)
    (u : EuclideanSpace ℂ (Fin 4)) :
    (momentumMatrix (ℓ * 4) (1 : LInftyReal) 0).toEuclideanLin (blochEmbed ℓ 0 u) =
      blochEmbed ℓ 0 ((momentumMatrix 4 (1 : LInftyReal) 0).toEuclideanLin u) := by
  have hmat : ∀ q : ℕ, momentumMatrix q (1 : LInftyReal) 0 =
      perTridiag q (fun _ ↦ 0) Complex.I (-Complex.I) 0 := fun q ↦ by
    ext i j; simp [momentumMatrix_apply, perTridiag, one_linfty_apply]
  rw [hmat (ℓ * 4), hmat 4]
  simpa using perTridiag_blochEmbed hℓ (fun _ ↦ rfl) Complex.I (-Complex.I) 0 u

private lemma aeval_floquetMatrix_blochEmbed {ℓ : ℕ} (hℓ : 0 < ℓ) (m : ℕ) (θ : ℝ)
    (P : Polynomial ℂ) (u : EuclideanSpace ℂ (Fin 4)) :
    (Polynomial.aeval (floquetMatrix (ℓ * 4) (1 : LInftyReal) (thm41BPer m) θ) P).toEuclideanLin
        (blochEmbed ℓ θ u) =
      blochEmbed ℓ θ ((Polynomial.aeval
        (floquetMatrix 4 (1 : LInftyReal) (thm41BPer m) (θ / (ℓ : ℝ))) P).toEuclideanLin u) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply]; rw [ih₁, ih₂]; ext k; simp [blochEmbed, mul_add]
  | monomial n c =>
    have hpow : ∀ (k : ℕ) (v : EuclideanSpace ℂ (Fin 4)),
        ((floquetMatrix (ℓ * 4) (1 : LInftyReal) (thm41BPer m) θ) ^ k).toEuclideanLin
            (blochEmbed ℓ θ v) =
          blochEmbed ℓ θ (((floquetMatrix 4 (1 : LInftyReal) (thm41BPer m)
            (θ / (ℓ : ℝ))) ^ k).toEuclideanLin v) := by
      intro k
      induction k with
      | zero => intro v; simp [Matrix.toEuclideanLin]
      | succ k ih =>
        intro v
        have hmul_eq : ∀ {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℂ) (w : EuclideanSpace ℂ (Fin q)),
            (A * B).toEuclideanLin w = A.toEuclideanLin (B.toEuclideanLin w) := fun A B w ↦ by
          ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        simp_rw [pow_succ', hmul_eq]; rw [ih v, floquetMatrix_blochEmbed hℓ m θ]
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, map_smul, LinearMap.smul_apply, hpow n u]
    ext k; simp [blochEmbed]; ring

private lemma norm_groupVelocityMatrix_blochEmbed_le {ℓ : ℕ} (hℓ : 0 < ℓ) (m : ℕ)
    {η₀ θ : ℝ} (hη₀ : η₀ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hder : ∀ x ∈ Set.Ioo (0 : ℝ) η₀, ∀ j : Fin 4,
      |(4 : ℝ) / (2 * Real.pi) *
        deriv (fun t : ℝ ↦ floquetEigenvalue 4 (1 : LInftyReal) (thm41BPer m) t j) x| < 1 / 10)
    (hθ0 : 0 < θ) (hθ_lt : θ < min (ℓ * η₀) (1 / 2)) (u : EuclideanSpace ℂ (Fin 4)) :
    ‖(groupVelocityMatrix (ℓ * 4) (1 : LInftyReal) (thm41BPer m) θ).toEuclideanLin
        (blochEmbed ℓ θ u)‖ ≤
      (1 / 10 : ℝ) * ‖u‖ := by
  let b₀ := thm41BPer m
  let qm := ℓ * 4
  have hqm : 0 < qm := Nat.mul_pos hℓ (by norm_num)
  have hθ_Ioo : θ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hθ0, hθ_lt.trans_le (min_le_right _ _)⟩
  have hsin : Real.sin (2 * Real.pi * θ) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hθ_Ioo.1])
      (by nlinarith [Real.pi_pos, hθ_Ioo.2])).ne'
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hθdiv : θ / (ℓ : ℝ) ∈ Set.Ioo (0 : ℝ) η₀ := ⟨div_pos hθ0 hℓ_pos,
    (div_lt_iff₀ hℓ_pos).mpr (by linarith [hθ_lt.trans_le (min_le_left _ _)])⟩
  let v := blochEmbed ℓ θ u
  let P_u : Fin qm → EuclideanSpace ℂ (Fin qm) := fun k ↦
    (floquetSpectralProj qm 1 b₀ θ k).toEuclideanLin v
  let c : Fin qm → ℝ := fun k ↦
    (qm : ℝ) / (2 * Real.pi) * deriv (fun x ↦ floquetEigenvalue qm 1 b₀ x k) θ
  have hQ_apply : (groupVelocityMatrix qm 1 b₀ θ).toEuclideanLin v =
      ∑ k : Fin qm, (c k : ℂ) • P_u k := by
    rw [groupVelocityMatrix_def, ite_eq_right_iff.mpr (fun h ↦ (hsin h).elim), map_smul, map_sum,
      LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_smul, c, P_u, Complex.ofReal_mul]
  have hortho : ∀ {j k : Fin qm}, j ≠ k → ⟪P_u j, P_u k⟫_ℂ = 0 := by
    intro j k hjk
    have heig_j : P_u j ∈ floquetEigenspace qm 1 b₀ θ j := by
      dsimp only [P_u]; rw [toEuclideanLin_floquetSpectralProj]
      exact Submodule.starProjection_apply_mem _ v
    have heig_k : P_u k ∈ floquetEigenspace qm 1 b₀ θ k := by
      dsimp only [P_u]; rw [toEuclideanLin_floquetSpectralProj]
      exact Submodule.starProjection_apply_mem _ v
    rw [mem_floquetEigenspace_iff] at heig_j heig_k
    have h1 := (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_floquetMatrix qm 1 b₀ θ))
      (P_u j) (P_u k)
    rw [heig_j, heig_k, inner_smul_left, inner_smul_right, starRingEnd_apply, Complex.star_def,
      Complex.conj_ofReal] at h1
    have hne : (floquetEigenvalue qm 1 b₀ θ j : ℂ) - (floquetEigenvalue qm 1 b₀ θ k : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub, ne_eq, Complex.ofReal_eq_zero, sub_eq_zero]
      exact (floquetEigenvalue_strictMono hqm one_linfty_pos hsin).injective.ne hjk
    exact (mul_eq_zero.mp (by linear_combination h1 :
      ((floquetEigenvalue qm 1 b₀ θ j : ℂ) - (floquetEigenvalue qm 1 b₀ θ k : ℂ)) *
        ⟪P_u j, P_u k⟫_ℂ = 0)).resolve_left hne
  have hP_sum : ∑ k : Fin qm, P_u k = v := by
    have h := congrArg (fun M : Matrix (Fin qm) (Fin qm) ℂ ↦ M.toEuclideanLin v)
      (sum_floquetSpectralProj (b := b₀) hqm one_linfty_pos hsin)
    rw [map_sum, LinearMap.sum_apply] at h
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, P_u] using h
  have hv_sq : ‖v‖ ^ 2 = ∑ k : Fin qm, ‖P_u k‖ ^ 2 := by
    have h1 : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪∑ j : Fin qm, P_u j, ∑ k : Fin qm, P_u k⟫_ℂ := by
      conv_lhs => rw [← hP_sum]
      simp [inner_self_eq_norm_sq_to_K]
    rw [sum_inner] at h1; simp_rw [inner_sum] at h1
    have hdiag (j : Fin qm) : (∑ k : Fin qm, ⟪P_u j, P_u k⟫_ℂ) = ((‖P_u j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ hortho hkj.symm)
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp [inner_self_eq_norm_sq_to_K]
    simp_rw [hdiag, ← Complex.ofReal_sum] at h1; exact Complex.ofReal_injective h1
  have hQ_sq : ‖(groupVelocityMatrix qm 1 b₀ θ).toEuclideanLin v‖ ^ 2 =
      ∑ k : Fin qm, c k ^ 2 * ‖P_u k‖ ^ 2 := by
    rw [hQ_apply]
    have h1 : ((‖∑ k : Fin qm, (c k : ℂ) • P_u k‖ ^ 2 : ℝ) : ℂ) =
        ⟪∑ j : Fin qm, (c j : ℂ) • P_u j, ∑ k : Fin qm, (c k : ℂ) • P_u k⟫_ℂ := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [sum_inner] at h1
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, Complex.star_def,
      Complex.conj_ofReal] at h1
    have hdiag (j : Fin qm) : (∑ k : Fin qm, (c j : ℂ) * ((c k : ℂ) * ⟪P_u j, P_u k⟫_ℂ)) =
        ((c j ^ 2 * ‖P_u j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by rw [hortho hkj.symm, mul_zero, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp [inner_self_eq_norm_sq_to_K]; ring
    simp_rw [hdiag, ← Complex.ofReal_sum] at h1; exact Complex.ofReal_injective h1
  have hck_bd (k : Fin qm) : c k ^ 2 * ‖P_u k‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 * ‖P_u k‖ ^ 2 := by
    by_cases hPk : P_u k = 0
    · simp [hPk]
    · have hlag := floquetSpectralProj_eq_lagrange (b := b₀) hqm one_linfty_pos hsin k
      let lagPoly : Polynomial ℂ := ∏ j ∈ Finset.univ.erase k,
        Polynomial.C (((floquetEigenvalue qm 1 b₀ θ k -
          floquetEigenvalue qm 1 b₀ θ j)⁻¹ : ℝ) : ℂ) *
          (Polynomial.X - Polynomial.C (floquetEigenvalue qm 1 b₀ θ j : ℂ))
      let w : EuclideanSpace ℂ (Fin 4) :=
        (Polynomial.aeval (floquetMatrix 4 1 b₀ (θ / (ℓ : ℝ))) lagPoly).toEuclideanLin u
      have hw : P_u k = blochEmbed ℓ θ w := by
        dsimp only [P_u, v, w]; rw [hlag]; dsimp only [lagPoly, qm, b₀]
        exact aeval_floquetMatrix_blochEmbed hℓ m θ _ u
      have hw_ne : w ≠ 0 := fun hw0 ↦ hPk (by rw [hw, hw0]; ext i; simp [blochEmbed])
      have heig_v : (floquetMatrix qm 1 b₀ θ).toEuclideanLin (blochEmbed ℓ θ w) =
          (floquetEigenvalue qm 1 b₀ θ k : ℂ) • blochEmbed ℓ θ w := by
        rw [← hw]
        exact (mem_floquetEigenspace_iff qm 1 b₀ θ k _).mp
          (by dsimp [P_u]; rw [toEuclideanLin_floquetSpectralProj]
              exact Submodule.starProjection_apply_mem _ _)
      rw [floquetMatrix_blochEmbed hℓ m θ w] at heig_v
      have heig_w : (floquetMatrix 4 1 b₀ (θ / (ℓ : ℝ))).toEuclideanLin w =
          (floquetEigenvalue qm 1 b₀ θ k : ℂ) • w := by
        apply (blochEmbedLin hℓ θ).injective
        change blochEmbed ℓ θ ((floquetMatrix 4 1 b₀ (θ / (ℓ : ℝ))).toEuclideanLin w) =
          blochEmbed ℓ θ ((floquetEigenvalue qm 1 b₀ θ k : ℂ) • w)
        rw [heig_v]; exact ((blochEmbedLin hℓ θ).map_smul _ _).symm
      have hdet0 : ((floquetEigenvalue qm 1 b₀ θ k : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
          floquetMatrix 4 1 b₀ (θ / (ℓ : ℝ))).det = 0 := by
        rw [← Matrix.exists_mulVec_eq_zero_iff]
        refine ⟨w.ofLp, fun hw0 ↦ hw_ne (WithLp.ofLp_injective _ hw0), ?_⟩
        ext i
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] using
          (congrFun (congrArg WithLp.ofLp heig_w) i).symm
      have hdet_discr := det_sub_floquetMatrix_eq_discriminant (by norm_num : (0 : ℕ) < 4) 1 b₀
        (fun n ↦ (one_linfty_pos n).ne') (θ / (ℓ : ℝ)) (floquetEigenvalue qm 1 b₀ θ k : ℂ)
      rw [hdet0] at hdet_discr
      have hre := congrArg Complex.re hdet_discr
      have hcos_cast : 2 * Complex.cos (2 * Real.pi * ((θ / (ℓ : ℝ) : ℝ) : ℂ)) =
          ((2 * Real.cos (2 * Real.pi * (θ / (ℓ : ℝ))) : ℝ) : ℂ) := by
        rw [show 2 * Real.pi * ((θ / (ℓ : ℝ) : ℝ) : ℂ) =
          ((2 * Real.pi * (θ / (ℓ : ℝ)) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos]
        push_cast; rfl
      simp only [one_linfty_apply, Complex.ofReal_one, Finset.prod_const_one, one_mul,
        Complex.zero_re, hcos_cast, Complex.sub_re, Complex.ofReal_re] at hre
      rw [← floquetDiscriminantPoly_eval (by norm_num : (0 : ℕ) < 4) 1 b₀
        (fun n ↦ (one_linfty_pos n).ne')] at hre
      have hfac := congrArg (Polynomial.eval (floquetEigenvalue qm 1 b₀ θ k))
        (floquetDiscriminantPoly_sub_two_cos_eq_prod (b := b₀) (by norm_num : (0 : ℕ) < 4)
          one_linfty_pos (θ / (ℓ : ℝ)))
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_X, one_linfty_apply, Finset.prod_const_one,
        ← hre, mul_zero] at hfac
      rw [eq_comm, Finset.prod_eq_zero_iff] at hfac
      obtain ⟨j', _, hj'⟩ := hfac
      have heig_eq : floquetEigenvalue qm 1 b₀ θ k =
          floquetEigenvalue 4 1 b₀ ((θ + ((⟨0, hℓ⟩ : Fin ℓ).1 : ℝ)) / (ℓ : ℝ)) j' := by
        simpa using (sub_eq_zero.mp hj')
      obtain ⟨r, j, hbr⟩ :=
        exists_folded_branch_eq_on_Icc (thm41BPer_isPeriodic_four m) one_linfty_pos hℓ k
      have hr0_j : (r, j) = ((⟨0, hℓ⟩ : Fin ℓ), j') :=
        foldedBranch_injOn_Ioo (thm41BPer_isPeriodic_four m) one_linfty_pos hℓ hθ_Ioo
          (by simpa [← hbr θ (Set.Ioo_subset_Icc_self hθ_Ioo)] using heig_eq)
      have hr0 : r = ⟨0, hℓ⟩ := congrArg Prod.fst hr0_j
      subst hr0
      have hfn_eq : (fun x : ℝ ↦ floquetEigenvalue qm 1 b₀ x k) =ᶠ[𝓝 θ]
          (fun x : ℝ ↦ floquetEigenvalue 4 1 b₀ (x / (ℓ : ℝ)) j) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hθ_Ioo) fun x hx ↦ by
          simpa using hbr x (Set.Ioo_subset_Icc_self hx)
      have hsin_div : Real.sin (2 * Real.pi * (θ / (ℓ : ℝ))) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hθdiv.1])
          (by nlinarith [Real.pi_pos, hθdiv.2, hη₀.2])).ne'
      have hd_div := hasDerivAt_floquetEigenvalue (b := b₀) (by norm_num : (0 : ℕ) < 4)
        one_linfty_pos hsin_div j
      have hd_div' : HasDerivAt (fun t ↦ floquetEigenvalue 4 1 b₀ t j)
          (deriv (fun t ↦ floquetEigenvalue 4 1 b₀ t j) (θ / (ℓ : ℝ))) (θ / (ℓ : ℝ)) := by
        rw [hd_div.deriv]; exact hd_div
      have hd_comp := hd_div'.comp θ (by simpa using (hasDerivAt_id θ).div_const (ℓ : ℝ))
      have hck_eq : c k = (4 : ℝ) / (2 * Real.pi) *
          deriv (fun t ↦ floquetEigenvalue 4 1 b₀ t j) (θ / (ℓ : ℝ)) := by
        dsimp only [c, qm]
        rw [hfn_eq.deriv_eq, show (fun x : ℝ ↦ floquetEigenvalue 4 1 b₀ (x / (ℓ : ℝ)) j) =
          (fun t ↦ floquetEigenvalue 4 1 b₀ t j) ∘ (fun x ↦ x / (ℓ : ℝ)) from rfl,
          hd_comp.deriv]
        push_cast; field_simp [hℓ_pos.ne']
      have hck_lt : |c k| < 1 / 10 := by rw [hck_eq]; exact hder (θ / (ℓ : ℝ)) hθdiv j
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]; exact hck_lt.le))
        (sq_nonneg _)
  have hsq_le : ‖(groupVelocityMatrix qm 1 b₀ θ).toEuclideanLin v‖ ^ 2 ≤
      ((1 / 10 : ℝ) * ‖u‖) ^ 2 := by
    have hv_eq : ‖v‖ = ‖u‖ := (blochEmbedLin hℓ θ).norm_map u
    rw [hQ_sq]
    exact (Finset.sum_le_sum fun k _ ↦ hck_bd k).trans (by
      rw [← Finset.mul_sum, ← hv_sq, hv_eq, mul_pow])
  exact le_of_sq_le_sq hsq_le (by positivity)

private lemma norm_momentumMatrix_four_zero :
    let u₁ : EuclideanSpace ℂ (Fin 4) :=
      WithLp.toLp 2 ![0, ((Real.sqrt 2)⁻¹ : ℂ), 0, (-(Real.sqrt 2)⁻¹ : ℂ)]
    ‖u₁‖ = 1 ∧ ‖(momentumMatrix 4 (1 : LInftyReal) 0).toEuclideanLin u₁‖ = 2 := by
  let u₁ : EuclideanSpace ℂ (Fin 4) :=
    WithLp.toLp 2 ![0, ((Real.sqrt 2)⁻¹ : ℂ), 0, (-(Real.sqrt 2)⁻¹ : ℂ)]
  have hs2_inv : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hu₁ : ‖u₁‖ = 1 := by
    have hsq : ‖u₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [u₁, norm_inv, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hAu₁ : ‖(momentumMatrix 4 (1 : LInftyReal) 0).toEuclideanLin u₁‖ = 2 := by
    have hvec : (momentumMatrix 4 (1 : LInftyReal) 0).toEuclideanLin u₁ =
        WithLp.toLp 2 ![2 * Complex.I * ((Real.sqrt 2)⁻¹ : ℂ), 0,
          -(2 * Complex.I * ((Real.sqrt 2)⁻¹ : ℂ)), 0] := by
      ext i; fin_cases i <;>
        simp [u₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four, momentumMatrix_apply, floquetPhase_def, one_linfty_apply] <;> ring
    have hsq : ‖(momentumMatrix 4 (1 : LInftyReal) 0).toEuclideanLin u₁‖ ^ 2 = 4 := by
      rw [hvec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
        Complex.norm_mul, norm_ofNat, norm_I, mul_one, norm_inv, norm_real, Real.norm_eq_abs,
        Matrix.cons_val_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, Matrix.cons_val, norm_neg]
      rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, hs2_inv]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [hsq]; norm_num)
  exact ⟨hu₁, hAu₁⟩

private lemma norm_groupVelocityOp_sub_momentum_ge (m : ℕ) :
    (17 / 10 : ℝ) ≤
      ‖groupVelocityOp (thm41Period_pos m) (1 : LInftyReal) (thm41BPer m)
          (pos_of_isRBounded (thm41BPer_isPeriodicRBounded m).1) -
        momentumOperator (1 : LInftyReal)‖ := by
  let ℓ := 2 ^ m
  have hℓ : 0 < ℓ := pow_pos (by norm_num) m
  let b₀ := thm41BPer m
  have hqm_pos : 0 < ℓ * 4 := Nat.mul_pos hℓ (by norm_num)
  let u₁ : EuclideanSpace ℂ (Fin 4) :=
    WithLp.toLp 2 ![0, ((Real.sqrt 2)⁻¹ : ℂ), 0, (-(Real.sqrt 2)⁻¹ : ℂ)]
  obtain ⟨hu₁, hAu₁⟩ := norm_momentumMatrix_four_zero
  let v₀ : EuclideanSpace ℂ (Fin (ℓ * 4)) := blochEmbed ℓ 0 u₁
  have hv₀ : ‖v₀‖ = 1 := ((blochEmbedLin hℓ 0).norm_map u₁).trans hu₁
  obtain ⟨η₀, hη₀_mem, hder⟩ := exists_small_deriv_four m
  have hcont_emb : Continuous (fun θ : ℝ ↦ blochEmbed ℓ θ u₁) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
    dsimp only [blochPhase]; fun_prop
  have hcont_mom : Continuous (fun θ : ℝ ↦
      ‖(momentumMatrix (ℓ * 4) (1 : LInftyReal) θ).toEuclideanLin v₀‖) := by
    refine continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_))
    change Continuous fun θ ↦ ∑ j : Fin (ℓ * 4), momentumMatrix (ℓ * 4) 1 θ i j * v₀.ofLp j
    have hph : Continuous floquetPhase := by
      rw [show floquetPhase = fun θ : ℝ ↦ Complex.exp (2 * Real.pi * (θ : ℂ) * Complex.I) from
        funext floquetPhase_def]; fun_prop
    have hentry (i j : Fin (ℓ * 4)) : Continuous fun θ ↦ momentumMatrix (ℓ * 4) 1 θ i j := by
      simp only [momentumMatrix_apply]
      refine Continuous.add ?_ ?_ <;> split_ifs <;>
        first | exact continuous_const.mul hph |
          exact continuous_const.mul (hph.comp continuous_neg) | exact continuous_const
    exact continuous_multiset_sum Finset.univ.val fun j _ ↦ (hentry i j).mul continuous_const
  have hA_zero : ‖(momentumMatrix (ℓ * 4) (1 : LInftyReal) 0).toEuclideanLin v₀‖ = 2 := by
    change ‖(momentumMatrix (ℓ * 4) 1 0).toEuclideanLin (blochEmbed ℓ 0 u₁)‖ = 2
    rw [momentumMatrix_blochEmbed_zero hℓ u₁]
    exact ((blochEmbedLin hℓ 0).norm_map _).trans hAu₁
  have hnhds1 : ∀ᶠ θ in 𝓝 (0 : ℝ), ‖blochEmbed ℓ θ u₁ - v₀‖ < 1 / 20 := by
    filter_upwards [hcont_emb.continuousAt.eventually
      (Metric.ball_mem_nhds (blochEmbed ℓ 0 u₁) (by norm_num : (0 : ℝ) < 1 / 20))] with θ hθ
    rwa [dist_eq_norm] at hθ
  have hnhds2 : ∀ᶠ θ in 𝓝 (0 : ℝ),
      19 / 10 < ‖(momentumMatrix (ℓ * 4) (1 : LInftyReal) θ).toEuclideanLin v₀‖ := by
    filter_upwards [hcont_mom.continuousAt.eventually
      (Metric.ball_mem_nhds ‖(momentumMatrix (ℓ * 4) 1 0).toEuclideanLin v₀‖
        (by norm_num : (0 : ℝ) < 1 / 10))] with θ hθ
    rw [hA_zero, Real.dist_eq] at hθ; linarith [(abs_lt.mp hθ).1]
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hnhds1
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp hnhds2
  let δ : ℝ := min (min (ℓ * η₀) (1 / 4)) (min r₁ r₂)
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (mul_pos (Nat.cast_pos.mpr hℓ) hη₀_mem.1) (by norm_num))
      (lt_min hr₁_pos hr₂_pos)
  have hδ_le_quarter : δ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  let B : Set (AddCircle (1 : ℝ)) :=
    (AddCircle.measurableEquivIoc (1 : ℝ) 0) ⁻¹' {y | y.1 ∈ Set.Ioo (0 : ℝ) δ}
  have hB_meas : MeasurableSet B :=
    measurableSet_preimage (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable
      (measurableSet_preimage measurable_subtype_coe measurableSet_Ioo)
  have hB_torus : torusHaar B = ENNReal.ofReal δ := by
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) B = ENNReal.ofReal δ := by
      rw [AddCircle.add_projection_respects_measure 1 0 hB_meas, zero_add]
      have hpre : QuotientAddGroup.mk ⁻¹' B ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioo (0 : ℝ) δ := by
        ext θ; simp only [Set.mem_inter_iff, Set.mem_preimage, B]
        change (AddCircle.equivIoc (1 : ℝ) 0 (θ : AddCircle (1 : ℝ))).1 ∈ Set.Ioo 0 δ ∧
          θ ∈ Set.Ioc 0 1 ↔ θ ∈ Set.Ioo 0 δ
        exact ⟨fun ⟨hθB, hIoc⟩ ↦ by rwa [AddCircle.equivIoc_coe_eq (by simpa using hIoc)] at hθB,
          fun hIoo ↦ by
            have hIoc : θ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hIoo.1, hIoo.2.le.trans (by linarith)⟩
            exact ⟨by rwa [AddCircle.equivIoc_coe_eq (by simpa using hIoc)], hIoc⟩⟩
      rw [hpre, Real.volume_Ioo, sub_zero]
    rw [← hvol, AddCircle.volume_eq_smul_haarAddCircle, smul_apply, ENNReal.ofReal_one,
      smul_eq_mul, one_mul]
  have hB_pos : 0 < (torusHaar B).toReal := by
    rw [hB_torus, ENNReal.toReal_ofReal hδ_pos.le]; exact hδ_pos
  let χ : Lp ℂ 2 torusHaar := MemLp.toLp (Set.indicator B (fun _ ↦ (1 : ℂ)))
    (MemLp.indicator hB_meas.nullMeasurableSet (memLp_const (1 : ℂ)))
  have hχ_norm_sq : ‖χ‖ ^ 2 = (torusHaar B).toReal := by
    rw [Lp.norm_def]
    have hB_ne : torusHaar B ≠ 0 := by rw [hB_torus, ne_eq, ENNReal.ofReal_eq_zero]; linarith
    rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _),
      eLpNorm_indicator_eq_eLpNorm_restrict hB_meas.nullMeasurableSet,
      eLpNorm_const (1 : ℂ) (by norm_num) (by simp [hB_ne])]
    simp only [eNorm_one, one_mul, one_div, Measure.restrict_apply_univ, ENNReal.toReal_ofNat]
    rw [← ENNReal.toReal_rpow (torusHaar B) (2⁻¹ : ℝ), ← Real.rpow_two,
      ← Real.rpow_mul ENNReal.toReal_nonneg, inv_mul_cancel₀ (by norm_num), Real.rpow_one]
  let g : FloquetSpace (ℓ * 4) := WithLp.toLp 2 fun j : Fin (ℓ * 4) ↦ v₀.ofLp j • χ
  have hg_norm_sq : ‖g‖ ^ 2 = (torusHaar B).toReal := by
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [g, norm_smul, mul_pow, ← Finset.sum_mul, hχ_norm_sq]
    rw [show ∑ j : Fin (ℓ * 4), ‖v₀.ofLp j‖ ^ 2 = 1 by
      rw [← EuclideanSpace.norm_sq_eq v₀, hv₀, one_pow], one_mul]
  let M_diff : ℝ → Matrix (Fin (ℓ * 4)) (Fin (ℓ * 4)) ℂ := fun θ ↦
    groupVelocityMatrix (ℓ * 4) 1 b₀ θ - momentumMatrix (ℓ * 4) 1 θ
  have hm_diff : ∀ i j, Measurable fun θ ↦ M_diff θ i j := fun i j ↦
    (measurable_groupVelocityMatrix hqm_pos one_linfty_pos i j).sub
      (measurable_momentumMatrix (ℓ * 4) 1 i j)
  have hp_diff : ∀ θ, M_diff (θ + 1) = M_diff θ := fun θ ↦ by
    simp [M_diff, periodic_groupVelocityMatrix, periodic_momentumMatrix]
  have ha_norm : ‖(1 : LInftyReal)‖ ≤ 1 :=
    lp.norm_le_of_forall_le zero_le_one fun _ ↦ by simp [one_linfty_apply]
  have hbdd_diff : ∀ θ, ‖M_diff θ‖ ≤ 4 := fun θ ↦ (norm_sub_le _ _).trans (by
    linarith [ha_norm, norm_groupVelocityMatrix_le hqm_pos (b := b₀) one_linfty_pos θ,
      norm_momentumMatrix_le (ℓ * 4) 1 θ])
  have hconj_diff : groupVelocityOp hqm_pos 1 b₀ one_linfty_pos - momentumOperator 1 =
      floquetConjugate hqm_pos M_diff hm_diff hp_diff (by norm_num) hbdd_diff := by
    have hp1 : isPeriodic (ℓ * 4) (1 : LInftyReal) 1 := ⟨hqm_pos, fun _ ↦ by simp⟩
    rw [groupVelocityOp_def, momentumOperator_eq_floquetConjugate hqm_pos hp1, sub_eq_add_neg,
      ← neg_one_smul ℂ (floquetConjugate hqm_pos (momentumMatrix (ℓ * 4) 1) _ _ _ _),
      ← floquetConjugate_smul, ← floquetConjugate_add]
    exact floquetConjugate_congr_eq hqm_pos _ _ _ _ _ _ (by positivity) (by norm_num) _ _
      fun θ ↦ by simp [M_diff, sub_eq_add_neg]
  have hpt_lb : ∀ θ ∈ Set.Ioo (0 : ℝ) δ, (17 / 10 : ℝ) ≤ ‖(M_diff θ).toEuclideanLin v₀‖ := by
    intro θ hθ
    have hθ_emb : ‖blochEmbed ℓ θ u₁ - v₀‖ < 1 / 20 := by
      refine hr₁ ?_; rw [Real.dist_eq, sub_zero, abs_of_pos hθ.1]
      exact hθ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hθ_mom : 19 / 10 < ‖(momentumMatrix (ℓ * 4) 1 θ).toEuclideanLin v₀‖ := by
      refine hr₂ ?_; rw [Real.dist_eq, sub_zero, abs_of_pos hθ.1]
      exact hθ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hθ_lt : θ < min (ℓ * η₀) (1 / 2) :=
      lt_min (hθ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        (hθ.2.trans_le (hδ_le_quarter.trans (by norm_num)))
    have hQ_emb : ‖(groupVelocityMatrix (ℓ * 4) 1 b₀ θ).toEuclideanLin (blochEmbed ℓ θ u₁)‖ ≤
        (1 / 10 : ℝ) := by
      have h := norm_groupVelocityMatrix_blochEmbed_le hℓ m hη₀_mem hder hθ.1 hθ_lt u₁
      rwa [hu₁, mul_one] at h
    have hQ_diff : ‖(groupVelocityMatrix (ℓ * 4) 1 b₀ θ).toEuclideanLin
        (v₀ - blochEmbed ℓ θ u₁)‖ ≤ 2 * ‖v₀ - blochEmbed ℓ θ u₁‖ := by
      have hop := ContinuousLinearMap.le_opNorm
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (ℓ * 4)) (groupVelocityMatrix (ℓ * 4) 1 b₀ θ))
        (v₀ - blochEmbed ℓ θ u₁)
      rw [Matrix.l2_opNorm_toEuclideanCLM] at hop
      exact hop.trans (mul_le_mul_of_nonneg_right
        ((norm_groupVelocityMatrix_le hqm_pos one_linfty_pos θ).trans (by linarith [ha_norm]))
        (norm_nonneg _))
    have hQ_v₀ : ‖(groupVelocityMatrix (ℓ * 4) 1 b₀ θ).toEuclideanLin v₀‖ ≤ 1 / 5 := by
      rw [show (groupVelocityMatrix (ℓ * 4) 1 b₀ θ).toEuclideanLin v₀ =
        (groupVelocityMatrix (ℓ * 4) 1 b₀ θ).toEuclideanLin (blochEmbed ℓ θ u₁) +
          (groupVelocityMatrix (ℓ * 4) 1 b₀ θ).toEuclideanLin (v₀ - blochEmbed ℓ θ u₁) by
        rw [← map_add, add_sub_cancel]]
      linarith [norm_add_le
        ((groupVelocityMatrix (ℓ * 4) 1 b₀ θ).toEuclideanLin (blochEmbed ℓ θ u₁))
        ((groupVelocityMatrix (ℓ * 4) 1 b₀ θ).toEuclideanLin (v₀ - blochEmbed ℓ θ u₁)),
        hQ_emb, hQ_diff, norm_sub_rev v₀ (blochEmbed ℓ θ u₁), hθ_emb]
    have hrev : ‖(momentumMatrix (ℓ * 4) 1 θ).toEuclideanLin v₀‖ -
        ‖(groupVelocityMatrix (ℓ * 4) 1 b₀ θ).toEuclideanLin v₀‖ ≤
        ‖(M_diff θ).toEuclideanLin v₀‖ := by
      rw [show (M_diff θ).toEuclideanLin v₀ =
        (groupVelocityMatrix (ℓ * 4) 1 b₀ θ).toEuclideanLin v₀ -
          (momentumMatrix (ℓ * 4) 1 θ).toEuclideanLin v₀ by simp [M_diff], norm_sub_rev]
      exact norm_sub_norm_le _ _
    linarith
  have hfib_ge : (17 / 10 : ℝ) ^ 2 * (torusHaar B).toReal ≤
      ‖fiberwiseOp M_diff hm_diff hp_diff (by norm_num) hbdd_diff g‖ ^ 2 := by
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hlp (f : Lp ℂ 2 torusHaar) : ‖f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂torusHaar := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ) f, L2.inner_def, ← integral_re (L2.integrable_inner f f)]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp only [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    simp_rw [hlp]
    have hint_i (i : Fin (ℓ * 4)) : Integrable (fun t ↦
        ‖(fiberwiseOp M_diff hm_diff hp_diff (by norm_num) hbdd_diff g).ofLp i t‖ ^ 2)
        torusHaar := (Lp.memLp _).norm.integrable_sq
    have hae_fib := ae_all_iff.2 fun i ↦
      fiberwiseOp_apply_ae M_diff hm_diff hp_diff (by norm_num) hbdd_diff g i
    have hae_smul : ∀ᵐ t ∂torusHaar, ∀ j : Fin (ℓ * 4), (v₀.ofLp j • χ) t = v₀.ofLp j * χ t := by
      rw [ae_all_iff]; intro j; filter_upwards [Lp.coeFn_smul (v₀.ofLp j) χ] with t ht; simp [ht]
    have hbound_int : (fun t ↦ Set.indicator B (fun _ ↦ (17 / 10 : ℝ) ^ 2) t) ≤ᵐ[torusHaar]
        fun t ↦ ∑ i : Fin (ℓ * 4),
          ‖(fiberwiseOp M_diff hm_diff hp_diff (by norm_num) hbdd_diff g).ofLp i t‖ ^ 2 := by
      filter_upwards [hae_fib, MemLp.coeFn_toLp (f := Set.indicator B (fun _ ↦ (1 : ℂ)))
        (MemLp.indicator hB_meas.nullMeasurableSet (memLp_const (1 : ℂ))),
        hae_smul] with t hfib hχt hsm
      by_cases htB : t ∈ B
      · let θ := (AddCircle.equivIoc (1 : ℝ) 0 t).1
        have hθ_coe : (θ : AddCircle (1 : ℝ)) = t := AddCircle.coe_equivIoc
        have hvec (i : Fin (ℓ * 4)) :
            (fiberwiseOp M_diff hm_diff hp_diff (by norm_num) hbdd_diff g).ofLp i t =
              χ t * ((M_diff θ).toEuclideanLin v₀).ofLp i := by
          rw [hfib i, ← hθ_coe]; simp only [Function.Periodic.lift_coe]; rw [hθ_coe]
          simp only [g, hsm, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
            dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        simp_rw [hvec, norm_mul, mul_pow, ← Finset.mul_sum]
        rw [hχt, Set.indicator_of_mem htB, Set.indicator_of_mem htB, norm_one, one_pow, one_mul,
          ← EuclideanSpace.norm_sq_eq]
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (by norm_num), abs_of_nonneg (norm_nonneg _)]; exact hpt_lb θ htB)
      · rw [Set.indicator_of_notMem htB]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [← integral_finset_sum_torus Finset.univ _ fun i _ ↦ hint_i i]
    calc (17 / 10 : ℝ) ^ 2 * (torusHaar B).toReal
        = ∫ t, Set.indicator B (fun _ ↦ (17 / 10 : ℝ) ^ 2) t ∂torusHaar := by
          rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_comm,
            Measure.real_def]
      _ ≤ ∫ t, ∑ i : Fin (ℓ * 4),
            ‖(fiberwiseOp M_diff hm_diff hp_diff (by norm_num) hbdd_diff g).ofLp i t‖ ^ 2
              ∂torusHaar := integral_mono_ae
          ((integrable_const ((17 / 10 : ℝ) ^ 2)).indicator hB_meas)
          (integrable_finset_sum_torus Finset.univ _ fun i _ ↦ hint_i i) hbound_int
  let ϕ : L2Z := (floquetTransform hqm_pos).symm g
  have hϕ_norm : ‖ϕ‖ ^ 2 = (torusHaar B).toReal := by
    simp only [ϕ, LinearIsometryEquiv.norm_map, hg_norm_sq]
  have hϕ_pos : 0 < ‖ϕ‖ := (norm_nonneg _).lt_of_ne' fun h ↦ by
    linarith [show ‖ϕ‖ ^ 2 = 0 by rw [h, zero_pow (by norm_num)]]
  have hTϕ_sq : (17 / 10 : ℝ) ^ 2 * ‖ϕ‖ ^ 2 ≤
      ‖(groupVelocityOp hqm_pos 1 b₀ one_linfty_pos - momentumOperator 1) ϕ‖ ^ 2 := by
    dsimp only [ϕ]
    rw [hconj_diff, floquetConjugate_apply]
    simp_rw [LinearIsometryEquiv.norm_map]
    rw [LinearIsometryEquiv.apply_symm_apply, hg_norm_sq]; exact hfib_ge
  have hTϕ_le : (17 / 10 : ℝ) * ‖ϕ‖ ≤
      ‖(groupVelocityOp hqm_pos 1 b₀ one_linfty_pos - momentumOperator 1) ϕ‖ :=
    le_of_sq_le_sq (by rwa [mul_pow]) (norm_nonneg _)
  have hres := (mul_le_mul_iff_left₀ hϕ_pos).mp (hTϕ_le.trans (ContinuousLinearMap.le_opNorm _ ϕ))
  have hha : pos_of_isRBounded (thm41BPer_isPeriodicRBounded m).1 = one_linfty_pos :=
    Subsingleton.elim _ _
  have hgv_eq : groupVelocityOp (thm41Period_pos m) 1 (thm41BPer m)
        (pos_of_isRBounded (thm41BPer_isPeriodicRBounded m).1) =
      groupVelocityOp hqm_pos 1 b₀ one_linfty_pos := by rw [hha]; rfl
  rwa [hgv_eq]

/-- **Counterexample 2** ($\ell^2(\mathbb{Z}) \to \ell^2(\mathbb{Z})$ operator norm vs.
$\ell^1(\mathbb{Z}) \to \ell^2(\mathbb{Z})$ norm in Theorem 4.1,
lines 599–607): for `(a, b) = (1, 0) ∈ 𝓙(2) ∩ EC(η)` with $\eta = 7 c_1(2) + 1$, periods
$q_n = 2^n \cdot 4$, and $4$-periodic approximants `(aPer n, bPer n) ∈ 𝓙_{q_n}(2)`, for every
`n : ℕ` there exist $t > 0$ and $\varepsilon > \gamma_{n+1}$ such that the $\ell^2 \to \ell^2$
operator norm squared strictly exceeds both Estimate I and Estimate II. -/
theorem counterexample_thm41_l2_opNorm :
    ∃ (R η : ℝ) (a b : LInftyReal) (q : ℕ → ℕ) (aPer bPer : ℕ → LInftyReal),
      7 * c1Last R < η ∧
      isRBounded R a b ∧
      (∀ n : ℕ, isPeriodicRBounded (q n) R (aPer n) (bPer n) ∧
        q n ∣ q (n + 1) ∧ q n ≠ q (n + 1)) ∧
      Tendsto (fun n : ℕ ↦ (q (n + 1) : ℝ) ^ 3 * Real.exp (η * (q n : ℝ)) *
        ‖JacobiOperator.jacobiOperator a b -
          JacobiOperator.jacobiOperator (aPer n) (bPer n)‖) atTop (𝓝 0) ∧
      IsExponentialClass η a b ∧
      ∀ n : ℕ, ∃ t > (0 : ℝ), ∃ ε > gammaSeq η q n,
        ∀ (hq : 0 < q (n + 1)) (ha : ∀ k : ℤ, 0 < aPer (n + 1) k),
          4 * R ^ 2 * (q (n + 1) : ℝ) ^ 2 / (t ^ 2 * ε ^ 2) +
            64 * R ^ 2 * Real.exp (c1Last R * (q (n + 1) : ℝ) / 2) * Real.sqrt ε <
          ‖groupVelocityOp hq (aPer (n + 1)) (bPer (n + 1)) ha -
            (t⁻¹ : ℝ) • heisenbergMomentumIntegral (aPer (n + 1)) (bPer (n + 1)) t‖ ^ 2 ∧
          4 * R ^ 2 * (q (n + 1) : ℝ) ^ 2 / (t ^ 2 * ε ^ 2) +
            16 * R ^ 2 * (q (n + 1) : ℝ) * Real.exp (c1Last R * (q n : ℝ) / 2) * Real.sqrt ε <
          ‖groupVelocityOp hq (aPer (n + 1)) (bPer (n + 1)) ha -
            (t⁻¹ : ℝ) • heisenbergMomentumIntegral (aPer (n + 1)) (bPer (n + 1)) t‖ ^ 2 := by
  refine ⟨2, thm41Eta, 1, 0, thm41Period, fun _ ↦ 1, thm41BPer,
    by dsimp [thm41Eta]; linarith,
    ⟨by norm_num, fun _ ↦ by simp [one_linfty_apply]; norm_num⟩, fun n ↦
      ⟨thm41BPer_isPeriodicRBounded n, ⟨2, by rw [thm41Period_succ]; ring⟩,
        (by rw [thm41Period_succ]; linarith [thm41Period_pos n] :
          thm41Period n < thm41Period (n + 1)).ne⟩,
    thm41_isExponentialClass.1, thm41_isExponentialClass.2, fun n ↦ ?_⟩
  let m := n + 1
  let ε : ℝ := 2 * gammaSeq thm41Eta thm41Period n
  have hγ_pos : 0 < gammaSeq thm41Eta thm41Period n :=
    gammaSeq_pos thm41Eta thm41Period n (thm41Period_pos m)
  have hε_pos : 0 < ε := by positivity
  let t : ℝ := 8 * (thm41Period m : ℝ) / ε
  have hqm_ge : (8 : ℝ) ≤ (thm41Period m : ℝ) := by
    exact_mod_cast (by
      rw [show m = n + 1 by rfl, thm41Period_succ]; linarith [thm41Period_ge_four n] :
      8 ≤ thm41Period m)
  have hqn_ge : (4 : ℝ) ≤ (thm41Period n : ℝ) := by exact_mod_cast thm41Period_ge_four n
  have hqm_pos : (0 : ℝ) < (thm41Period m : ℝ) := by linarith
  have ht_eq : t = 4 * (thm41Period m : ℝ) ^ 4 * Real.exp (thm41Eta * (thm41Period n : ℝ)) := by
    dsimp only [t, ε]; rw [gammaSeq_def, neg_mul, Real.exp_neg]
    field_simp [(Real.exp_pos _).ne', hqm_pos.ne']; ring
  have ht_ge1 : 1 ≤ t := by
    rw [ht_eq]
    have h1 : 1 ≤ Real.exp (thm41Eta * (thm41Period n : ℝ)) :=
      Real.one_le_exp_iff.mpr (by nlinarith [thm41Eta_gt])
    have h2 : (1 : ℝ) ≤ (thm41Period m : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    nlinarith
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  refine ⟨t, ht_pos, ε, by dsimp [ε]; linarith, fun hq ha ↦ ?_⟩
  have hfirst_eq : 4 * (2 : ℝ) ^ 2 * (thm41Period m : ℝ) ^ 2 / (t ^ 2 * ε ^ 2) = 1 / 4 := by
    have hmul : t * ε = 8 * (thm41Period m : ℝ) := by dsimp only [t]; field_simp [hε_pos.ne']
    rw [show t ^ 2 * ε ^ 2 = (t * ε) ^ 2 by ring, hmul]; field_simp [hqm_pos.ne']; ring
  have hexp_60 : Real.exp (-60 : ℝ) ≤ 1 / 65536 := by
    have h60 : (65536 : ℝ) ≤ Real.exp 60 := by
      rw [show (60 : ℝ) = ((4 : ℕ) : ℝ) * 15 by norm_num, Real.exp_nat_mul]
      exact (by norm_num : (65536 : ℝ) ≤ 16 ^ 4).trans
        (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (15 : ℝ)]) 4)
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h60
  have hsqrt_eps_eq : Real.sqrt ε = Real.sqrt 2 * Real.exp (-(thm41Eta / 2) *
      (thm41Period n : ℝ)) * Real.sqrt ((thm41Period m : ℝ) ^ 3)⁻¹ := by
    rw [show ε = 2 * Real.exp (-thm41Eta * (thm41Period n : ℝ)) * ((thm41Period m : ℝ) ^ 3)⁻¹
        by dsimp only [ε]; rw [gammaSeq_def, div_eq_mul_inv]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), ← Real.exp_half,
      show (-thm41Eta * (thm41Period n : ℝ)) / 2 = -(thm41Eta / 2) * (thm41Period n : ℝ) by ring]
  have hsqrt2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hqm_inv_sq : Real.sqrt ((thm41Period m : ℝ) ^ 3)⁻¹ ≤ 1 := by
    rw [Real.sqrt_inv, inv_le_one_iff₀]
    exact Or.inr (Real.one_le_sqrt.mpr (one_le_pow₀ (by linarith)))
  have hsqrt_eps : Real.sqrt ε ≤ 2 * Real.exp (-(thm41Eta / 2) * (thm41Period n : ℝ)) := by
    rw [hsqrt_eps_eq]
    simpa using mul_le_mul (mul_le_mul_of_nonneg_right hsqrt2 (by positivity)) hqm_inv_sq
      (by positivity) (by positivity)
  have hqm_eq : (thm41Period m : ℝ) = 2 * (thm41Period n : ℝ) := by
    exact_mod_cast thm41Period_succ n
  have hsecond1 : 64 * (2 : ℝ) ^ 2 * Real.exp (c1Last 2 * (thm41Period m : ℝ) / 2) *
      Real.sqrt ε < 1 / 4 := by
    have hexp_comb : Real.exp (c1Last 2 * (thm41Period m : ℝ) / 2) *
        Real.exp (-(thm41Eta / 2) * (thm41Period n : ℝ)) ≤ Real.exp (-60 : ℝ) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      rw [show c1Last 2 * (thm41Period m : ℝ) / 2 + -(thm41Eta / 2) * (thm41Period n : ℝ) =
        (-(5 / 2 : ℝ) * c1Last 2 - 1 / 2) * (thm41Period n : ℝ) by
          rw [hqm_eq]; dsimp only [thm41Eta]; ring]
      nlinarith [six_lt_c1Last_two]
    calc 64 * (2 : ℝ) ^ 2 * Real.exp (c1Last 2 * (thm41Period m : ℝ) / 2) * Real.sqrt ε
        ≤ 512 * (Real.exp (c1Last 2 * (thm41Period m : ℝ) / 2) *
            Real.exp (-(thm41Eta / 2) * (thm41Period n : ℝ))) := by
          have h512 : 64 * (2 : ℝ) ^ 2 * Real.exp (c1Last 2 * (thm41Period m : ℝ) / 2) *
              Real.sqrt ε ≤ 64 * (2 : ℝ) ^ 2 * Real.exp (c1Last 2 * (thm41Period m : ℝ) / 2) *
                (2 * Real.exp (-(thm41Eta / 2) * (thm41Period n : ℝ))) := by gcongr
          linarith
      _ ≤ 512 * (1 / 65536 : ℝ) := by gcongr; exact hexp_comb.trans hexp_60
      _ < 1 / 4 := by norm_num
  have hsecond2 : 16 * (2 : ℝ) ^ 2 * (thm41Period m : ℝ) *
      Real.exp (c1Last 2 * (thm41Period n : ℝ) / 2) * Real.sqrt ε < 1 / 4 := by
    have hqm_sqrt : (thm41Period m : ℝ) * Real.sqrt ((thm41Period m : ℝ) ^ 3)⁻¹ ≤ 1 := by
      rw [Real.sqrt_inv, ← div_eq_mul_inv, div_le_one (Real.sqrt_pos.mpr (by positivity)),
        Real.le_sqrt (by positivity) (by positivity)]
      nlinarith
    have hqm_sqrt_eps : (thm41Period m : ℝ) * Real.sqrt ε ≤
        2 * Real.exp (-(thm41Eta / 2) * (thm41Period n : ℝ)) := by
      rw [hsqrt_eps_eq, mul_comm (thm41Period m : ℝ), mul_assoc]
      calc Real.sqrt 2 * Real.exp (-(thm41Eta / 2) * (thm41Period n : ℝ)) *
            (Real.sqrt ((thm41Period m : ℝ) ^ 3)⁻¹ * (thm41Period m : ℝ))
          ≤ 2 * Real.exp (-(thm41Eta / 2) * (thm41Period n : ℝ)) * 1 := by
            gcongr; rwa [mul_comm]
        _ = 2 * Real.exp (-(thm41Eta / 2) * (thm41Period n : ℝ)) := mul_one _
    have hexp_comb : Real.exp (c1Last 2 * (thm41Period n : ℝ) / 2) *
        Real.exp (-(thm41Eta / 2) * (thm41Period n : ℝ)) ≤ Real.exp (-60 : ℝ) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      rw [show c1Last 2 * (thm41Period n : ℝ) / 2 + -(thm41Eta / 2) * (thm41Period n : ℝ) =
        (-3 * c1Last 2 - 1 / 2) * (thm41Period n : ℝ) by dsimp only [thm41Eta]; ring]
      nlinarith [six_lt_c1Last_two]
    calc 16 * (2 : ℝ) ^ 2 * (thm41Period m : ℝ) *
          Real.exp (c1Last 2 * (thm41Period n : ℝ) / 2) * Real.sqrt ε
        = 64 * (Real.exp (c1Last 2 * (thm41Period n : ℝ) / 2) *
            ((thm41Period m : ℝ) * Real.sqrt ε)) := by ring
      _ ≤ 128 * (Real.exp (c1Last 2 * (thm41Period n : ℝ) / 2) *
            Real.exp (-(thm41Eta / 2) * (thm41Period n : ℝ))) := by
          have h128 : 64 * (Real.exp (c1Last 2 * (thm41Period n : ℝ) / 2) *
              ((thm41Period m : ℝ) * Real.sqrt ε)) ≤
              64 * (Real.exp (c1Last 2 * (thm41Period n : ℝ) / 2) *
                (2 * Real.exp (-(thm41Eta / 2) * (thm41Period n : ℝ)))) := by gcongr
          linarith
      _ ≤ 128 * (1 / 65536 : ℝ) := by gcongr; exact hexp_comb.trans hexp_60
      _ < 1 / 4 := by norm_num
  have hpert : ‖(t⁻¹ : ℝ) • heisenbergMomentumIntegral 1 (thm41BPer m) t -
      momentumOperator (1 : LInftyReal)‖ ≤ 1 / 10 := by
    rw [← show (t⁻¹ : ℝ) • heisenbergMomentumIntegral (1 : LInftyReal) 0 t =
        momentumOperator (1 : LInftyReal) by
      rw [heisenbergMomentumIntegral_freeLaplacian t, smul_smul, inv_mul_cancel₀ ht_pos.ne',
        one_smul], ← smul_sub]
    have hbd := norm_heisenbergMomentumIntegral_sub_le (thm41BPer_isPeriodicRBounded m).1
      (⟨by norm_num, fun _ ↦ by simp [one_linfty_apply]; norm_num⟩ :
        isRBounded 2 (1 : LInftyReal) 0) ht_ge1
    have hJ_rev : ‖JacobiOperator.jacobiOperator (1 : LInftyReal) (thm41BPer m) -
        JacobiOperator.jacobiOperator (1 : LInftyReal) 0‖ ≤ thm41Delta m := by
      rw [norm_sub_rev]; exact thm41_jacobi_diff_norm_le m
    have htd_le : t * thm41Delta m ≤ 1 / 64 := by
      have hfrac : (thm41Period m : ℝ) ^ 4 * ((thm41Period m : ℝ) ^ 4 + 1)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
      have hexp_le : Real.exp (thm41Eta * (thm41Period n : ℝ)) *
          Real.exp (-4 * thm41Eta * (thm41Period m : ℝ)) ≤ Real.exp (-60 : ℝ) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by rw [hqm_eq]; nlinarith [thm41Eta_gt])
      calc t * thm41Delta m = 2 * ((thm41Period m : ℝ) ^ 4 * ((thm41Period m : ℝ) ^ 4 + 1)⁻¹) *
            (Real.exp (thm41Eta * (thm41Period n : ℝ)) *
              Real.exp (-4 * thm41Eta * (thm41Period m : ℝ))) := by
            rw [ht_eq]; dsimp only [thm41Delta]; ring
        _ ≤ 2 * 1 * Real.exp (-60 : ℝ) := by gcongr
        _ ≤ 1 / 64 := by linarith
    calc ‖(t⁻¹ : ℝ) • (heisenbergMomentumIntegral 1 (thm41BPer m) t -
            heisenbergMomentumIntegral 1 0 t)‖
        ≤ 2 * (2 + 1) * t * ‖JacobiOperator.jacobiOperator (1 : LInftyReal) (thm41BPer m) -
            JacobiOperator.jacobiOperator 1 0‖ := hbd
      _ ≤ 6 * (t * thm41Delta m) := by
          linarith [mul_le_mul_of_nonneg_left hJ_rev (by positivity : 0 ≤ 6 * t)]
      _ ≤ 1 / 10 := by linarith
  have hmain : (17 / 10 : ℝ) ≤
      ‖groupVelocityOp hq 1 (thm41BPer m) ha - momentumOperator (1 : LInftyReal)‖ := by
    have hha : ha = pos_of_isRBounded (thm41BPer_isPeriodicRBounded m).1 := Subsingleton.elim _ _
    subst hha; exact norm_groupVelocityOp_sub_momentum_ge m
  have hlow : (16 / 10 : ℝ) ≤ ‖groupVelocityOp hq 1 (thm41BPer m) ha -
      (t⁻¹ : ℝ) • heisenbergMomentumIntegral 1 (thm41BPer m) t‖ := by
    rw [show groupVelocityOp hq 1 (thm41BPer m) ha -
        (t⁻¹ : ℝ) • heisenbergMomentumIntegral 1 (thm41BPer m) t =
      (groupVelocityOp hq 1 (thm41BPer m) ha - momentumOperator 1) -
        ((t⁻¹ : ℝ) • heisenbergMomentumIntegral 1 (thm41BPer m) t - momentumOperator 1) by abel]
    linarith [norm_sub_norm_le (groupVelocityOp hq 1 (thm41BPer m) ha - momentumOperator 1)
      ((t⁻¹ : ℝ) • heisenbergMomentumIntegral 1 (thm41BPer m) t - momentumOperator 1),
      hmain, hpert]
  have hsq_low : (2 : ℝ) < ‖groupVelocityOp hq 1 (thm41BPer m) ha -
      (t⁻¹ : ℝ) • heisenbergMomentumIntegral 1 (thm41BPer m) t‖ ^ 2 := by
    linarith [pow_le_pow_left₀ (by norm_num) hlow 2]
  rw [hfirst_eq]; constructor <;> linarith

end Papers.arxiv_2509_16787
