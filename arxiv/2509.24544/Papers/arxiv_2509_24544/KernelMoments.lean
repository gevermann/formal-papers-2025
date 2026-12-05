module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Mosig, Andrea Agazzi, Dario Trevisan,
   "Quantitative convergence of trained single layer neural networks to Gaussian processes",
   arXiv:2509.24544 (v1), https://arxiv.org/abs/2509.24544. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24544.InitMoments

import PaperLib.Probability.Moments.Rosenthal
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Empirical Neural Tangent Kernel Moments, Joint Wasserstein Limit, and Eigenvalue Tails

Moment estimates, quantitative $L^p$ and $p$-Wasserstein convergence to the deterministic NTK
limit, joint initialization normal approximation, and spectral concentration bounds for the
empirical neural tangent kernel in `arXiv:2509.24544v1` under standard Lean axioms.

## Source correspondence (`versione_finale.tex`, `arXiv:2509.24544v1`)

- **Proposition B.6 (`\label{prop:kernelbound}`, lines 1471–1479, proof 2212–2227)**:
  `integral_empiricalNTK_eq_limitingNTK`, `integral_abs_empiricalNTK_le`,
  `integral_abs_empiricalNTK_pow_le`, `integral_abs_empiricalNTK_pow_le_hiddenEmpiricalKernel`.
  In display (1476) / proof line 2220, $\mathbb{E}[|\tilde k_{11}|] = |\tilde{\mathcal{K}}(x, x')|$
  was dropped as zero, whereas for $x = x' \neq 0$ and $\Phi' \neq 0$ one has $k(x, x) \ge 0$ and
  $\mathbb{E}[|k(x, x)|] = k_\infty(x, x)$; `integral_abs_empiricalNTK_le` proves the sharp $L^1$
  bound $\|\Phi'\|_\infty^2 |\tilde{\mathcal{K}}(x, x')| + \|\Phi\|_\infty^2$.
- **Proposition B.4 (`\label{prop:kernelp}`, lines 1452–1460, proof 2229–2285) & Remark B.5**:
  `hiddenEmpiricalKernel_diag_eq_preactKernel`,
  `integral_abs_hiddenEmpiricalKernel_sub_preactKernel_pow_eq_zero`,
  `integral_abs_empiricalNTK_sub_limitingNTK_pow_le`,
  `integral_frobenius_empiricalNTKMatrix_sub_pow_le`,
  `integral_norm_empiricalNTKTestVec_sub_pow_le`, `matrixToEuclid`,
  `wasserstein_empiricalNTKMatrix_dirac`.
  In display (1457), $\tilde k_{11}(x, x')$ equals $\tilde{\mathcal{K}}(x, x')$ (`preactKernel`);
  in proof lines 2259–2261, the centered sum
  $n_1^{-1}\sum_v \Phi'(X_v)\Phi'(X'_v)((\theta^{(1)}_v)^2 - 1)$ has nonzero $p$-th moment for
  $p \ge 2$ since $\mathrm{Var}((\theta^{(1)}_v)^2 - 1) = 2$, but is $O(n_1^{-p/2})$ by
  Rosenthal's inequality, so display (1458) holds for all $p \ge 1$.
- **Proposition B.7 (`\label{prop:trevisan}`, lines 1483–1490, proof 2289–2298)**:
  `trevisan_joint_init_wasserstein_bound`.
- **Lemma B.16 (`\label{lem:lammin}`, lines 1655–1665) & Remark B.17 (lines 1666–1685)**:
  `measureReal_frobenius_empiricalNTKMatrix_sub_gt_le`,
  `measureReal_frobenius_empiricalNTKMatrix_sub_le_ge`,
  `measureReal_empiricalNTKMatrix_eigenvalue_bounds_ge`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp Set Filter
open scoped Matrix.Norms.Frobenius RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2509_24544

section PrivateHelpers

private lemma isProbMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf .univ, Set.preimage_univ, measure_univ]⟩

private lemma frobenius_norm_sq_eq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  have hnn : ‖A‖₊ ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖₊ ^ 2 := by
    rw [Matrix.frobenius_nnNorm_def, ← NNReal.sqrt_eq_rpow, NNReal.sq_sqrt]
    simp_rw [NNReal.rpow_two]
  simpa only [NNReal.coe_pow, coe_nnNorm, NNReal.coe_sum, Real.norm_eq_abs, sq_abs] using
    congrArg ((↑) : ℝ≥0 → ℝ) hnn

private lemma sum_pow_le_card_pow_mul_sum {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i)
    {p : ℕ} (hp : 1 ≤ p) : (∑ i : Fin m, a i) ^ p ≤ (m : ℝ) ^ (p - 1) * ∑ i : Fin m, a i ^ p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [zero_pow (show p ≠ 0 by omega)]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have h := Real.pow_arith_mean_le_arith_mean_pow (s := Finset.univ)
      (fun _ : Fin m ↦ (m : ℝ)⁻¹) a (fun _ _ ↦ by positivity) (by simp [hm_pos.ne'])
      (fun i _ ↦ ha i) p
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow, inv_pow] at h
    have hmul := mul_le_mul_of_nonneg_left h (pow_nonneg hm_pos.le p)
    rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero p hm_pos.ne'), one_mul, ← mul_assoc,
      show (m : ℝ) ^ p * (m : ℝ)⁻¹ = (m : ℝ) ^ (p - 1) by
        conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ]
        rw [mul_assoc, mul_inv_cancel₀ hm_pos.ne', mul_one]] at hmul

private lemma frobenius_norm_pow_le_sum_abs_pow {n p : ℕ} (hp : 1 ≤ p)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M‖ ^ p ≤ ((n * n : ℕ) : ℝ) ^ (p - 1) * ∑ i : Fin n, ∑ j : Fin n, |M i j| ^ p := by
  have hle : ‖M‖ ≤ ∑ k : Fin n × Fin n, |M k.1 k.2| := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ?_
    rw [frobenius_norm_sq_eq,
      show (∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2) = ∑ k : Fin n × Fin n, |M k.1 k.2| ^ 2 by
        rw [Fintype.sum_prod_type]; simp_rw [sq_abs]]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
  let e := finProdFinEquiv (m := n) (n := n)
  calc ‖M‖ ^ p ≤ (∑ k : Fin (n * n), |M (e.symm k).1 (e.symm k).2|) ^ p := by
        rw [e.symm.sum_comp (fun k : Fin n × Fin n ↦ |M k.1 k.2|)]
        exact pow_le_pow_left₀ (norm_nonneg M) hle p
    _ ≤ ((n * n : ℕ) : ℝ) ^ (p - 1) * ∑ k : Fin (n * n), |M (e.symm k).1 (e.symm k).2| ^ p :=
        sum_pow_le_card_pow_mul_sum (fun _ ↦ abs_nonneg _) hp
    _ = ((n * n : ℕ) : ℝ) ^ (p - 1) * ∑ i : Fin n, ∑ j : Fin n, |M i j| ^ p := by
        rw [e.symm.sum_comp (fun k : Fin n × Fin n ↦ |M k.1 k.2| ^ p),
          Fintype.sum_prod_type (fun k : Fin n × Fin n ↦ |M k.1 k.2| ^ p)]

private lemma euclid_norm_pow_le_sum_abs_pow {n p : ℕ} (hp : 1 ≤ p)
    (w : EuclideanSpace ℝ (Fin n)) :
    ‖w‖ ^ p ≤ (n : ℝ) ^ (p - 1) * ∑ i : Fin n, |w.ofLp i| ^ p := by
  have hle : ‖w‖ ≤ ∑ i : Fin n, |w.ofLp i| := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ?_
    rw [EuclideanSpace.real_norm_sq_eq,
      show (∑ i : Fin n, (w.ofLp i) ^ 2) = ∑ i : Fin n, |w.ofLp i| ^ 2 from
        Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
  exact (pow_le_pow_left₀ (norm_nonneg w) hle p).trans
    (sum_pow_le_card_pow_mul_sum (fun _ ↦ abs_nonneg _) hp)

private lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  simpa [Fin.sum_univ_two] using sum_pow_le_card_pow_mul_sum (m := 2)
    (a := fun i : Fin 2 ↦ if i = 0 then a else b) (fun i ↦ by fin_cases i <;> assumption) hp

private lemma rpow_inv_le_imp_pow_le {x y : ℝ} {p : ℕ} (hp : 1 ≤ p) (hx : 0 ≤ x)
    (h : x ^ (1 / (p : ℝ)) ≤ y) : x ≤ y ^ p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hx _) h hp_pos.le
  rwa [← Real.rpow_mul hx, one_div_mul_cancel hp_pos.ne', Real.rpow_one, Real.rpow_natCast] at h1

private lemma memLp_iff_integrable_norm_pow {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} {p : ℕ} (hp : 1 ≤ p) (hfm : AEStronglyMeasurable f μ) :
    MemLp f (ENNReal.ofReal (p : ℝ)) μ ↔ Integrable (fun ω ↦ ‖f ω‖ ^ p) μ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp0 : ENNReal.ofReal (p : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  rw [← memLp_norm_rpow_iff hfm hp0 ENNReal.ofReal_ne_top,
    ENNReal.div_self hp0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le,
    memLp_one_iff_integrable]
  simp only [Real.rpow_natCast]

private lemma eLpNorm_eq_ofReal_integral_norm_pow {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} {p : ℕ} (hp : 1 ≤ p)
    (hf : MemLp f (ENNReal.ofReal (p : ℝ)) μ) : eLpNorm f (ENNReal.ofReal (p : ℝ)) μ =
      ENNReal.ofReal ((∫ ω, ‖f ω‖ ^ p ∂μ) ^ (1 / (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, eLpNorm', ENNReal.toReal_ofReal hp_pos.le,
    show (∫⁻ ω, ‖f ω‖ₑ ^ (p : ℝ) ∂μ) = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ p ∂μ) by
      rw [ofReal_integral_eq_lintegral_ofReal
        ((memLp_iff_integrable_norm_pow hp hf.aestronglyMeasurable).mp hf)
        (Filter.Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _)]
      exact lintegral_congr fun _ ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
          Real.rpow_natCast],
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
      (by positivity)]

private lemma iIndepFun_centered_avg_lp_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n₁ p : ℕ} (hn₁ : 1 ≤ n₁) (hp : 1 ≤ p) {X : Fin n₁ → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hmean : ∀ v : Fin n₁, ∫ ω, X v ω ∂μ = 0)
    (hLp : ∀ v : Fin n₁, MemLp (X v) (ENNReal.ofReal (max (p : ℝ) 2)) μ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ v : Fin n₁, eLpNorm (X v) (ENNReal.ofReal (max (p : ℝ) 2)) μ ≤ ENNReal.ofReal M) :
    (∫ ω, |(n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, X v ω| ^ p ∂μ) ^ (1 / (p : ℝ)) ≤
      rosenthalExplicitConst * rosenthalOrderScale (max (p : ℝ) 2) * M / Real.sqrt (n₁ : ℝ) := by
  set q : ℝ := max (p : ℝ) 2; have hq2 : 2 ≤ q := le_max_right _ _
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
  have h2_le_q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq2
  have hsum_rpow : ∀ {r : ℝ} (_ : 2 ≤ r) {f : Fin n₁ → ℝ≥0∞} (_ : ∀ v, f v ≤ ENNReal.ofReal M),
      (∑ v : Fin n₁, f v ^ r) ^ (1 / r) ≤ ENNReal.ofReal (Real.sqrt (n₁ : ℝ) * M) := by
    intro r hr f hf; have hr_pos : 0 < r := by linarith
    have hsum_le : (∑ v : Fin n₁, f v ^ r) ≤ (n₁ : ℝ≥0∞) * ENNReal.ofReal M ^ r :=
      (Finset.sum_le_sum (g := fun _ : Fin n₁ ↦ ENNReal.ofReal M ^ r) fun v _ ↦
        ENNReal.rpow_le_rpow (hf v) hr_pos.le).trans_eq (by simp)
    refine (ENNReal.rpow_le_rpow hsum_le (by positivity)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_rpow_of_nonneg hn₁_pos.le (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hM)
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn₁)
      (one_div_le_one_div_of_le zero_lt_two hr)
  have hsum2 : eLpNorm (fun ω ↦ ∑ v : Fin n₁, X v ω) 2 μ ≤
      ENNReal.ofReal (Real.sqrt (n₁ : ℝ) * M) := by
    rw [h_indep.eLpNorm_sum_two_eq (fun v _ ↦ hmean v) fun v _ ↦ (hLp v).mono_exponent h2_le_q]
    exact hsum_rpow le_rfl fun v ↦ (eLpNorm_le_eLpNorm_of_exponent_le h2_le_q).trans (hbound v)
  have hros := (eLpNorm_sum_le_explicit_rosenthal (s := Finset.univ) hq2 h_indep
    (fun v _ ↦ hmean v) (fun v _ ↦ hLp v)).trans
    (mul_le_mul_right (max_le hsum2 (hsum_rpow hq2 hbound)) _)
  have havg_mem : MemLp (fun ω ↦ (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, X v ω) (ENNReal.ofReal (p : ℝ)) μ :=
    ((memLp_finsetSum Finset.univ fun v _ ↦ hLp v).const_mul _).mono_exponent
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hrc : 0 ≤ rosenthalExplicitConst * rosenthalOrderScale q :=
    mul_nonneg rosenthalExplicitConst_pos.le (rosenthalOrderScale_pos hq2).le
  have hle : eLpNorm (fun ω ↦ (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, X v ω) (ENNReal.ofReal (p : ℝ)) μ ≤
      ENNReal.ofReal (rosenthalExplicitConst * rosenthalOrderScale q * M / Real.sqrt (n₁ : ℝ)) :=
    calc eLpNorm (fun ω ↦ (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, X v ω) (ENNReal.ofReal (p : ℝ)) μ
        ≤ eLpNorm (fun ω ↦ (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, X v ω) (ENNReal.ofReal q) μ :=
          eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      _ = ‖(n₁ : ℝ)⁻¹‖ₑ * eLpNorm (fun ω ↦ ∑ v : Fin n₁, X v ω) (ENNReal.ofReal q) μ :=
          eLpNorm_const_smul (n₁ : ℝ)⁻¹ (fun ω ↦ ∑ v : Fin n₁, X v ω) _ _
      _ ≤ ENNReal.ofReal (n₁ : ℝ)⁻¹ * (ENNReal.ofReal
            (rosenthalExplicitConst * rosenthalOrderScale q) *
              ENNReal.ofReal (Real.sqrt (n₁ : ℝ) * M)) := by
          rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]; gcongr
      _ = ENNReal.ofReal
            (rosenthalExplicitConst * rosenthalOrderScale q * M / Real.sqrt (n₁ : ℝ)) := by
          rw [← ENNReal.ofReal_mul hrc, ← ENNReal.ofReal_mul (by positivity)]; congr 1
          have hsq : (n₁ : ℝ)⁻¹ * Real.sqrt (n₁ : ℝ) = (Real.sqrt (n₁ : ℝ))⁻¹ := by
            field_simp [(Real.sqrt_pos.mpr hn₁_pos).ne']; exact Real.sq_sqrt hn₁_pos.le
          rw [show (n₁ : ℝ)⁻¹ * (rosenthalExplicitConst * rosenthalOrderScale q *
              (Real.sqrt (n₁ : ℝ) * M)) = rosenthalExplicitConst * rosenthalOrderScale q * M *
                ((n₁ : ℝ)⁻¹ * Real.sqrt (n₁ : ℝ)) by ring, hsq, div_eq_mul_inv]
  rw [eLpNorm_eq_ofReal_integral_norm_pow hp havg_mem,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  simpa only [Real.norm_eq_abs] using hle

end PrivateHelpers

/-! ### 1. Empirical Kernel Decomposition and $L^p$ Moment Bounds -/

section EmpiricalKernelBounds

variable {n₀ n₁ n : ℕ}

/-- Every diagonal entry of `hiddenEmpiricalKernel x x' θ` equals `preactKernel x x'`. -/
theorem hiddenEmpiricalKernel_diag_eq_preactKernel
    (x x' : EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) (v : Fin n₁) :
    hiddenEmpiricalKernel x x' θ v v = preactKernel x x' := by
  simp only [hiddenEmpiricalKernel_apply, ↓reduceIte, preactKernel_def, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Representation of `empiricalNTK Φ Φ' x x' θ` via `preactKernel x x'`. -/
theorem empiricalNTK_eq_preactKernel_add (Φ Φ' : ℝ → ℝ)
    (x x' : EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    empiricalNTK Φ Φ' x x' θ = preactKernel x x' * ((n₁ : ℝ)⁻¹ * ∑ v : Fin n₁,
        Φ' (preactivation x θ v) * Φ' (preactivation x' θ v) * ((outerWeights θ).ofLp v) ^ 2) +
      (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, Φ (preactivation x θ v) * Φ (preactivation x' θ v) := by
  rw [empiricalNTK_eq_sum, preactKernel_def]
  have hinner : ⟪x, x'⟫ = ∑ u : Fin n₀, x.ofLp u * x'.ofLp u := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hinner, mul_inv]; ring

theorem continuous_empiricalNTK {Φ Φ' : ℝ → ℝ} (hΦ : Continuous Φ) (hΦ' : Continuous Φ')
    (x x' : EuclideanSpace ℝ (Fin n₀)) :
    Continuous (empiricalNTK Φ Φ' x x' : ParamSpace n₀ n₁ → ℝ) := by
  rw [funext (empiricalNTK_eq_preactKernel_add Φ Φ' x x')]
  have ha : ∀ v : Fin n₁, Continuous (fun θ : ParamSpace n₀ n₁ ↦ (outerWeights θ).ofLp v) :=
    fun v ↦ ((continuous_apply v).comp (PiLp.continuous_ofLp 2 _)).comp continuous_outerWeights
  have h1 : ∀ v : Fin n₁, Continuous (fun θ : ParamSpace n₀ n₁ ↦
      Φ' (preactivation x θ v) * Φ' (preactivation x' θ v) * ((outerWeights θ).ofLp v) ^ 2) :=
    fun v ↦ ((hΦ'.comp (continuous_preactivation x v)).mul
      (hΦ'.comp (continuous_preactivation x' v))).mul ((ha v).pow 2)
  have h2 : ∀ v : Fin n₁, Continuous (fun θ : ParamSpace n₀ n₁ ↦
      Φ (preactivation x θ v) * Φ (preactivation x' θ v)) :=
    fun v ↦ (hΦ.comp (continuous_preactivation x v)).mul (hΦ.comp (continuous_preactivation x' v))
  fun_prop

theorem continuous_empiricalNTKMatrix {Φ Φ' : ℝ → ℝ} (hΦ : Continuous Φ) (hΦ' : Continuous Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    Continuous (empiricalNTKMatrix Φ Φ' 𝒳 : ParamSpace n₀ n₁ → Matrix (Fin n) (Fin n) ℝ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ by
    simpa only [empiricalNTKMatrix_apply] using continuous_empiricalNTK hΦ hΦ' (𝒳 i) (𝒳 j)

theorem continuous_empiricalNTKTestVec {Φ Φ' : ℝ → ℝ} (hΦ : Continuous Φ) (hΦ' : Continuous Φ')
    (x : EuclideanSpace ℝ (Fin n₀)) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    Continuous (empiricalNTKTestVec Φ Φ' x 𝒳 : ParamSpace n₀ n₁ → EuclideanSpace ℝ (Fin n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    simpa only [empiricalNTKTestVec_ofLp_apply] using continuous_empiricalNTK hΦ hΦ' x (𝒳 i))

private lemma integral_preact_prod_eq_nngpKernel {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ z, |g z| ≤ M) (x x' : EuclideanSpace ℝ (Fin n₀)) (v : Fin n₁) :
    Integrable (fun θ : ParamSpace n₀ n₁ ↦ g (preactivation x θ v) * g (preactivation x' θ v))
        (gaussianInitMeasure n₀ n₁) ∧
      ∫ θ, g (preactivation x θ v) * g (preactivation x' θ v) ∂(gaussianInitMeasure n₀ n₁) =
        nngpKernel g x x' := by
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0)
  have hint : Integrable (fun θ : ParamSpace n₀ n₁ ↦
      g (preactivation x θ v) * g (preactivation x' θ v)) (gaussianInitMeasure n₀ n₁) :=
    Integrable.of_bound ((hg.comp (continuous_preactivation x v)).mul
      (hg.comp (continuous_preactivation x' v))).aestronglyMeasurable (M * M)
      (Filter.Eventually.of_forall fun θ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hM _) (hM _) (abs_nonneg _) hM0)
  let ψ : EuclideanSpace ℝ (Fin n₀) → ℝ :=
    fun ξ ↦ g ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x, ξ⟫) * g ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x', ξ⟫)
  have hψ_cont : Continuous ψ :=
    (hg.comp (continuous_const.mul (continuous_const.inner continuous_id))).mul
      (hg.comp (continuous_const.mul (continuous_const.inner continuous_id)))
  have hmap := integral_map (μ := gaussianInitMeasure n₀ n₁) (measurable_neuronCol v).aemeasurable
    hψ_cont.aestronglyMeasurable
  rw [map_neuronCol_gaussianInitMeasure] at hmap
  refine ⟨hint, ?_⟩
  rw [nngpKernel_eq_integral_stdGaussian hg.measurable, hmap]
  exact integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by
    dsimp [ψ]; simp_rw [preactivation_eq_inner_neuronCol])

private lemma outerWeight_sq_integrable_and_integral (v : Fin n₁) :
    Integrable (fun θ : ParamSpace n₀ n₁ ↦ ((outerWeights θ).ofLp v) ^ 2)
        (gaussianInitMeasure n₀ n₁) ∧
      ∫ θ, ((outerWeights θ).ofLp v) ^ 2 ∂(gaussianInitMeasure n₀ n₁) = 1 := by
  have hlaw := hasLaw_outerWeights_apply_gaussianInitMeasure n₀ v
  have hsq_int : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs, sq_abs] using (memLp_iff_integrable_norm_pow (p := 2) (by omega)
      aestronglyMeasurable_id).mp (IsGaussian.memLp_id (gaussianReal 0 1)
        (ENNReal.ofReal ((2 : ℕ) : ℝ)) ENNReal.ofReal_ne_top)
  have hdf : (2 * 1 - 1).doubleFactorial = 1 := by decide
  have hval : ∫ z, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
    simpa [sub_zero, NNReal.coe_one, one_pow, one_mul, hdf] using
      TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 1
  exact ⟨hlaw.integrable_comp hsq_int,
    (hlaw.integral_comp (continuous_pow 2).aestronglyMeasurable).trans hval⟩

/-- Exact expectation of `empiricalNTK Φ Φ' x x'` at standard Gaussian initialization (`1 ≤ n₁`). -/
theorem integral_empiricalNTK_eq_limitingNTK {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x x' : EuclideanSpace ℝ (Fin n₀)) {n₁ : ℕ} (hn₁ : 1 ≤ n₁) :
    ∫ θ, empiricalNTK Φ Φ' x x' θ ∂(gaussianInitMeasure n₀ n₁) = limitingNTK Φ Φ' x x' := by
  let P := gaussianInitMeasure n₀ n₁
  have hn₁_ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm1 : ∀ v : Fin n₁, Integrable (fun θ : ParamSpace n₀ n₁ ↦
        Φ' (preactivation x θ v) * Φ' (preactivation x' θ v) * ((outerWeights θ).ofLp v) ^ 2) P ∧
      ∫ θ, Φ' (preactivation x θ v) * Φ' (preactivation x' θ v) * ((outerWeights θ).ofLp v) ^ 2 ∂P =
        nngpKernel Φ' x x' := fun v ↦ by
    let gW : Matrix (Fin n₀) (Fin n₁) ℝ → ℝ :=
      fun W ↦ Φ' (preactivation x (mkParams W 0) v) * Φ' (preactivation x' (mkParams W 0) v)
    let ga : EuclideanSpace ℝ (Fin n₁) → ℝ := fun a ↦ (a.ofLp v) ^ 2
    have hgW_meas : Measurable gW :=
      ((hΦ.measurable_deriv.comp ((measurable_preactivation x v).comp
        (measurable_mkParams.comp (measurable_id.prodMk measurable_const)))).mul
      (hΦ.measurable_deriv.comp ((measurable_preactivation x' v).comp
        (measurable_mkParams.comp (measurable_id.prodMk measurable_const)))))
    have hga_meas : Measurable ga :=
      (((continuous_apply v).comp (PiLp.continuous_ofLp 2 _)).pow 2).measurable
    have hind : IndepFun (gW ∘ innerWeights) (ga ∘ outerWeights) P :=
      indepFun_innerWeights_outerWeights.comp hgW_meas hga_meas
    have hA_eq : gW ∘ innerWeights = fun θ : ParamSpace n₀ n₁ ↦
        Φ' (preactivation x θ v) * Φ' (preactivation x' θ v) := by
      ext θ; dsimp [gW]
      rw [← preactivation_mkParams x (innerWeights θ) (outerWeights θ) v,
        ← preactivation_mkParams x' (innerWeights θ) (outerWeights θ) v,
        mkParams_innerWeights_outerWeights]
    obtain ⟨hA_int, hA_val⟩ :=
      integral_preact_prod_eq_nngpKernel hΦ.continuous_deriv hΦ.abs_deriv_le_funcSupNorm x x' v
    obtain ⟨hB_int, hB_val⟩ := outerWeight_sq_integrable_and_integral (n₀ := n₀) v
    have hprod_int : Integrable (fun θ ↦ (gW ∘ innerWeights) θ * (ga ∘ outerWeights) θ) P := by
      rw [← Pi.mul_def]; exact hind.integrable_mul (hA_eq.symm ▸ hA_int) hB_int
    have hprod_val := hind.integral_fun_mul_eq_mul_integral
      (hA_eq.symm ▸ hA_int).aestronglyMeasurable hB_int.aestronglyMeasurable
    have heq_prod : (fun θ : ParamSpace n₀ n₁ ↦ (gW ∘ innerWeights) θ * (ga ∘ outerWeights) θ) =
        fun θ ↦ Φ' (preactivation x θ v) * Φ' (preactivation x' θ v) *
          ((outerWeights θ).ofLp v) ^ 2 := by
      ext θ; exact congrArg (· * ((outerWeights θ).ofLp v) ^ 2) (congrFun hA_eq θ)
    rw [heq_prod] at hprod_int hprod_val
    rw [hA_eq] at hprod_val
    exact ⟨hprod_int, hprod_val.trans (by dsimp [ga]; rw [hA_val, hB_val, mul_one])⟩
  have hterm2 : ∀ v : Fin n₁, Integrable (fun θ : ParamSpace n₀ n₁ ↦
        Φ (preactivation x θ v) * Φ (preactivation x' θ v)) P ∧
      ∫ θ, Φ (preactivation x θ v) * Φ (preactivation x' θ v) ∂P = nngpKernel Φ x x' :=
    integral_preact_prod_eq_nngpKernel hΦ.continuous hΦ.abs_le_funcSupNorm x x'
  have hs1 : Integrable (fun θ ↦ preactKernel x x' * ((n₁ : ℝ)⁻¹ * ∑ v : Fin n₁,
      Φ' (preactivation x θ v) * Φ' (preactivation x' θ v) * ((outerWeights θ).ofLp v) ^ 2)) P :=
    ((integrable_finsetSum Finset.univ fun v _ ↦ (hterm1 v).1).const_mul _).const_mul _
  have hs2 : Integrable (fun θ ↦ (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁,
      Φ (preactivation x θ v) * Φ (preactivation x' θ v)) P :=
    (integrable_finsetSum Finset.univ fun v _ ↦ (hterm2 v).1).const_mul _
  rw [funext (empiricalNTK_eq_preactKernel_add Φ Φ' x x'), integral_add hs1 hs2]
  simp_rw [integral_const_mul]
  rw [integral_finsetSum Finset.univ fun v _ ↦ (hterm1 v).1,
    integral_finsetSum Finset.univ fun v _ ↦ (hterm2 v).1]
  simp_rw [fun v ↦ (hterm1 v).2, fun v ↦ (hterm2 v).2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hn₁_ne, limitingNTK_def, ← nngpKernel_def Φ']
  ring

private lemma abs_empiricalNTK_le_pointwise {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x x' : EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    |empiricalNTK Φ Φ' x x' θ| ≤
      |preactKernel x x'| * funcSupNorm Φ' ^ 2 * (‖outerWeights θ‖ / Real.sqrt (n₁ : ℝ)) ^ 2 +
        funcSupNorm Φ ^ 2 := by
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · rw [empiricalNTK_eq_preactKernel_add]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, abs_zero,
      Nat.cast_zero, Real.sqrt_zero, div_zero, zero_pow two_ne_zero]
    positivity
  · have hn₁_ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'
    rw [empiricalNTK_eq_preactKernel_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_nonneg (a := (n₁ : ℝ)⁻¹) (by positivity)]
      have hsum : |∑ v : Fin n₁, Φ' (preactivation x θ v) * Φ' (preactivation x' θ v) *
          ((outerWeights θ).ofLp v) ^ 2| ≤ funcSupNorm Φ' ^ 2 * ‖outerWeights θ‖ ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (a := ((outerWeights θ).ofLp v) ^ 2) (sq_nonneg _)]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        simpa only [sq] using mul_le_mul (hΦ.abs_deriv_le_funcSupNorm _)
          (hΦ.abs_deriv_le_funcSupNorm _) (abs_nonneg _) hΦ.funcSupNorm_deriv_nonneg
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n₁)))
        (abs_nonneg _)).trans_eq ?_
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n₁)]; ring
    · rw [abs_mul, abs_of_nonneg (a := (n₁ : ℝ)⁻¹) (by positivity)]
      have hsum : |∑ v : Fin n₁, Φ (preactivation x θ v) * Φ (preactivation x' θ v)| ≤
          (n₁ : ℝ) * funcSupNorm Φ ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum (g := fun _ : Fin n₁ ↦ funcSupNorm Φ ^ 2) fun v _ ↦ ?_).trans_eq
          (by simp)
        rw [abs_mul]
        simpa only [sq] using mul_le_mul (hΦ.abs_le_funcSupNorm _) (hΦ.abs_le_funcSupNorm _)
          (abs_nonneg _) hΦ.funcSupNorm_nonneg
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
        (inv_mul_cancel_left₀ hn₁_ne _)

/-- Integrability of `|empiricalNTK Φ Φ' x x' θ| ^ p` under `gaussianInitMeasure n₀ n₁`. -/
theorem integrable_abs_empiricalNTK_pow {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x x' : EuclideanSpace ℝ (Fin n₀)) (p : ℕ) :
    Integrable (fun θ : ParamSpace n₀ n₁ ↦ |empiricalNTK Φ Φ' x x' θ| ^ p)
      (gaussianInitMeasure n₀ n₁) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have hout : Integrable (fun θ : ParamSpace n₀ n₁ ↦
        (‖outerWeights θ‖ / Real.sqrt (n₁ : ℝ)) ^ (2 * p)) (gaussianInitMeasure n₀ n₁) := by
      simp_rw [div_pow]; exact (integrable_norm_outerWeights_pow_two_mul n₀ n₁ p).div_const _
    let C₁ : ℝ := (|preactKernel x x'| * funcSupNorm Φ' ^ 2) ^ p
    let C₂ : ℝ := funcSupNorm Φ ^ (2 * p)
    have hdom : Integrable (fun θ : ParamSpace n₀ n₁ ↦
        2 ^ (p - 1) * (C₁ * (‖outerWeights θ‖ / Real.sqrt (n₁ : ℝ)) ^ (2 * p) + C₂))
        (gaussianInitMeasure n₀ n₁) :=
      ((hout.const_mul C₁).add (integrable_const C₂)).const_mul _
    refine hdom.mono' (((continuous_empiricalNTK hΦ.continuous hΦ.continuous_deriv x x').abs).pow
      p).aestronglyMeasurable (Filter.Eventually.of_forall fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p)]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_empiricalNTK_le_pointwise hΦ x x' θ) p).trans ?_
    refine (add_pow_le_two_pow_mul (by positivity) (sq_nonneg _) hp).trans_eq ?_
    dsimp [C₁, C₂]; rw [mul_pow, ← pow_mul (‖outerWeights θ‖ / Real.sqrt (n₁ : ℝ)) 2 p,
      ← pow_mul (funcSupNorm Φ) 2 p]

/-- Empirical NTK $L^p$ bound: for `1 ≤ p`,
$\mathbb{E}[|k(x, x')|^p] \le 2^{p-1} (2p-1)!! \|\Phi'\|_\infty^{2p} |\tilde{\mathcal{K}}(x, x')|^p
+ 2^{p-1} \|\Phi\|_\infty^{2p}$. -/
theorem integral_abs_empiricalNTK_pow_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x x' : EuclideanSpace ℝ (Fin n₀)) {p : ℕ} (hp : 1 ≤ p) :
    ∫ θ, |empiricalNTK Φ Φ' x x' θ| ^ p ∂(gaussianInitMeasure n₀ n₁) ≤
      2 ^ (p - 1) * ((2 * p - 1).doubleFactorial : ℝ) * funcSupNorm Φ' ^ (2 * p) *
        |preactKernel x x'| ^ p + 2 ^ (p - 1) * funcSupNorm Φ ^ (2 * p) := by
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · have h0 : (fun θ : ParamSpace n₀ 0 ↦ |empiricalNTK Φ Φ' x x' θ| ^ p) = fun _ ↦ 0 := by
      ext θ; rw [empiricalNTK_eq_preactKernel_add]; simp [zero_pow (show p ≠ 0 by omega)]
    have := hΦ.funcSupNorm_nonneg; have := hΦ.funcSupNorm_deriv_nonneg
    rw [h0, integral_zero]; positivity
  · have hout : Integrable (fun θ : ParamSpace n₀ n₁ ↦
        (‖outerWeights θ‖ / Real.sqrt (n₁ : ℝ)) ^ (2 * p)) (gaussianInitMeasure n₀ n₁) := by
      simp_rw [div_pow]; exact (integrable_norm_outerWeights_pow_two_mul n₀ n₁ p).div_const _
    let C₁ : ℝ := (|preactKernel x x'| * funcSupNorm Φ' ^ 2) ^ p
    let C₂ : ℝ := funcSupNorm Φ ^ (2 * p)
    have hdom : Integrable (fun θ : ParamSpace n₀ n₁ ↦
        2 ^ (p - 1) * (C₁ * (‖outerWeights θ‖ / Real.sqrt (n₁ : ℝ)) ^ (2 * p) + C₂))
        (gaussianInitMeasure n₀ n₁) :=
      ((hout.const_mul C₁).add (integrable_const C₂)).const_mul _
    refine (integral_mono (integrable_abs_empiricalNTK_pow hΦ x x' p) hdom fun θ ↦ ?_).trans ?_
    · refine (pow_le_pow_left₀ (abs_nonneg _) (abs_empiricalNTK_le_pointwise hΦ x x' θ) p).trans ?_
      refine (add_pow_le_two_pow_mul (by positivity) (sq_nonneg _) hp).trans_eq ?_
      dsimp [C₁, C₂]; rw [mul_pow, ← pow_mul (‖outerWeights θ‖ / Real.sqrt (n₁ : ℝ)) 2 p,
        ← pow_mul (funcSupNorm Φ) 2 p]
    · rw [integral_const_mul, integral_add (hout.const_mul C₁) (integrable_const C₂),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      have hmom := integral_div_sqrt_outerWeights_pow_two_mul_le (n₀ := n₀) hn₁ p
      have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
      refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hmom hC₁) le_rfl)
        (by positivity)).trans_eq ?_
      dsimp [C₁, C₂]; rw [mul_pow, ← pow_mul (funcSupNorm Φ') 2 p]; ring

/-- Empirical NTK $L^p$ bound expressed in terms of the diagonal hidden empirical kernel
`\tilde k_{11}(x, x')` for `1 ≤ p` and `1 ≤ n₁`. -/
theorem integral_abs_empiricalNTK_pow_le_hiddenEmpiricalKernel {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x x' : EuclideanSpace ℝ (Fin n₀))
    {p : ℕ} (hp : 1 ≤ p) {n₁ : ℕ} (hn₁ : 1 ≤ n₁) :
    ∫ θ, |empiricalNTK Φ Φ' x x' θ| ^ p ∂(gaussianInitMeasure n₀ n₁) ≤
      2 ^ (p - 1) * ((2 * p - 1).doubleFactorial : ℝ) * funcSupNorm Φ' ^ (2 * p) *
        |hiddenEmpiricalKernel x x' (0 : ParamSpace n₀ n₁) ⟨0, hn₁⟩ ⟨0, hn₁⟩| ^ p +
          2 ^ (p - 1) * funcSupNorm Φ ^ (2 * p) := by
  rw [hiddenEmpiricalKernel_diag_eq_preactKernel]
  exact integral_abs_empiricalNTK_pow_le hΦ x x' hp

/-- Sharp empirical NTK $L^1$ bound:
$\mathbb{E}[|k(x, x')|] \le \|\Phi'\|_\infty^2 |\tilde{\mathcal{K}}(x, x')| + \|\Phi\|_\infty^2$. -/
theorem integral_abs_empiricalNTK_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x x' : EuclideanSpace ℝ (Fin n₀)) :
    ∫ θ, |empiricalNTK Φ Φ' x x' θ| ∂(gaussianInitMeasure n₀ n₁) ≤
      funcSupNorm Φ' ^ 2 * |preactKernel x x'| + funcSupNorm Φ ^ 2 := by
  have h := integral_abs_empiricalNTK_pow_le (n₁ := n₁) hΦ x x' (p := 1) le_rfl
  have hdf : (2 * 1 - 1).doubleFactorial = 1 := by decide
  simpa only [pow_one, Nat.sub_self, pow_zero, hdf, Nat.cast_one, one_mul, Nat.mul_one] using h

end EmpiricalKernelBounds

/-! ### 2. Empirical-to-Limiting Kernel Moments and Wasserstein Convergence -/

section KernelConvergence

variable {n₀ n₁ n : ℕ}

/-- The diagonal hidden empirical kernel difference
$\tilde k_{v v}(x, x') - \tilde{\mathcal{K}}(x, x')$ vanishes identically, so its $p$-th absolute
moment is $0$ for `1 ≤ p`. -/
theorem integral_abs_hiddenEmpiricalKernel_sub_preactKernel_pow_eq_zero
    (x x' : EuclideanSpace ℝ (Fin n₀)) (v : Fin n₁) {p : ℕ} (hp : 1 ≤ p) :
    ∫ θ, |hiddenEmpiricalKernel x x' θ v v - preactKernel x x'| ^ p
      ∂(gaussianInitMeasure n₀ n₁) = 0 := by
  simp only [hiddenEmpiricalKernel_diag_eq_preactKernel, sub_self, abs_zero,
    zero_pow (show p ≠ 0 by omega), integral_zero]

/-- Integrability of `|empiricalNTK Φ Φ' x x' θ - limitingNTK Φ Φ' x x'| ^ p`. -/
theorem integrable_abs_empiricalNTK_sub_limitingNTK_pow {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x x' : EuclideanSpace ℝ (Fin n₀)) (p : ℕ) :
    Integrable (fun θ : ParamSpace n₀ n₁ ↦
        |empiricalNTK Φ Φ' x x' θ - limitingNTK Φ Φ' x x'| ^ p)
      (gaussianInitMeasure n₀ n₁) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have hdom : Integrable (fun θ : ParamSpace n₀ n₁ ↦
        2 ^ (p - 1) * (|empiricalNTK Φ Φ' x x' θ| ^ p + |limitingNTK Φ Φ' x x'| ^ p))
        (gaussianInitMeasure n₀ n₁) :=
      ((integrable_abs_empiricalNTK_pow hΦ x x' p).add (integrable_const _)).const_mul _
    refine hdom.mono' ((((continuous_empiricalNTK hΦ.continuous hΦ.continuous_deriv x x').sub
      continuous_const).abs).pow p).aestronglyMeasurable (Filter.Eventually.of_forall fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p)]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) p).trans
      (add_pow_le_two_pow_mul (abs_nonneg _) (abs_nonneg _) hp)

private lemma centered_outer_sq_kernel_lp_bound {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x x' : EuclideanSpace ℝ (Fin n₀))
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ C₁ > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      ∫ θ, |(n₁ : ℝ)⁻¹ * ∑ v : Fin n₁,
          Φ' (preactivation x θ v) * Φ' (preactivation x' θ v) *
            (((outerWeights θ).ofLp v) ^ 2 - 1)| ^ p ∂(gaussianInitMeasure n₀ n₁) ≤
        C₁ / (n₁ : ℝ) ^ ((p : ℝ) / 2) := by
  set q : ℝ := max (p : ℝ) 2
  have hq2 : 2 ≤ q := le_max_right _ _
  let g_sq : ℝ → ℝ := fun z ↦ z ^ 2 + 1
  have hgsq_lp : MemLp g_sq (ENNReal.ofReal q) (gaussianReal 0 1) := by
    have hz2 : MemLp (fun z : ℝ ↦ ‖z‖ ^ 2) (ENNReal.ofReal q) (gaussianReal 0 1) := by
      have hdiv : ENNReal.ofReal (2 * q) / 2 = ENNReal.ofReal q := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_div_of_pos zero_lt_two]; ring_nf
      simpa only [hdiv, ENNReal.toReal_ofNat, Real.rpow_two, id_eq] using
        (memLp_norm_rpow_iff (aestronglyMeasurable_id (μ := gaussianReal 0 1)) two_ne_zero
          (by norm_num)).mpr (IsGaussian.memLp_id (gaussianReal 0 1) (ENNReal.ofReal (2 * q))
            ENNReal.ofReal_ne_top)
    have hfun : g_sq = fun z : ℝ ↦ ‖z‖ ^ 2 + 1 := by ext z; simp [g_sq, Real.norm_eq_abs, sq_abs]
    exact hfun ▸ hz2.add (memLp_const 1)
  set M_g : ℝ := (eLpNorm g_sq (ENNReal.ofReal q) (gaussianReal 0 1)).toReal + 1
  set M : ℝ := funcSupNorm Φ' ^ 2 * M_g
  have hM_nn : 0 ≤ M := by dsimp [M, M_g]; positivity
  set C₀ : ℝ := rosenthalExplicitConst * rosenthalOrderScale q * M + 1
  have hC₀_pos : 0 < C₀ := by
    dsimp [C₀]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg rosenthalExplicitConst_pos.le (rosenthalOrderScale_pos hq2).le) hM_nn)
      zero_lt_one
  refine ⟨C₀ ^ p, pow_pos hC₀_pos p, fun {n₁} hn₁ ↦ ?_⟩
  let P := gaussianInitMeasure n₀ n₁
  let ψ : WithLp 2 (EuclideanSpace ℝ (Fin n₀) × ℝ) → ℝ := fun u ↦
    Φ' ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x, u.ofLp.1⟫) *
      Φ' ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x', u.ofLp.1⟫) * (u.ofLp.2 ^ 2 - 1)
  have hψ_cont : Continuous ψ := by
    have h1 : Continuous (fun u : WithLp 2 (EuclideanSpace ℝ (Fin n₀) × ℝ) ↦ u.ofLp.1) :=
      continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (EuclideanSpace ℝ (Fin n₀)) ℝ)
    have h2 : Continuous (fun u : WithLp 2 (EuclideanSpace ℝ (Fin n₀) × ℝ) ↦ u.ofLp.2) :=
      continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (EuclideanSpace ℝ (Fin n₀)) ℝ)
    exact ((hΦ.continuous_deriv.comp (continuous_const.mul (continuous_const.inner h1))).mul
      (hΦ.continuous_deriv.comp (continuous_const.mul (continuous_const.inner h1)))).mul
      ((h2.pow 2).sub continuous_const)
  let Y : Fin n₁ → ParamSpace n₀ n₁ → ℝ :=
    fun v θ ↦ ψ (WithLp.toLp 2 (neuronCol θ v, (outerWeights θ).ofLp v))
  have hY_eq : ∀ v θ, Y v θ = Φ' (preactivation x θ v) * Φ' (preactivation x' θ v) *
      (((outerWeights θ).ofLp v) ^ 2 - 1) := fun v θ ↦ by
    dsimp [Y, ψ]; simp_rw [← preactivation_eq_inner_neuronCol]
  have hY_indep : iIndepFun Y P :=
    iIndepFun_neuronPair.comp (fun _ ↦ ψ) (fun _ ↦ hψ_cont.measurable)
  have hY_mean : ∀ v : Fin n₁, ∫ θ, Y v θ ∂P = 0 := fun v ↦ by
    let gW : Matrix (Fin n₀) (Fin n₁) ℝ → ℝ :=
      fun W ↦ Φ' (preactivation x (mkParams W 0) v) * Φ' (preactivation x' (mkParams W 0) v)
    let ga : EuclideanSpace ℝ (Fin n₁) → ℝ := fun a ↦ (a.ofLp v) ^ 2 - 1
    have hgW_meas : Measurable gW :=
      ((hΦ.measurable_deriv.comp ((measurable_preactivation x v).comp
        (measurable_mkParams.comp (measurable_id.prodMk measurable_const)))).mul
      (hΦ.measurable_deriv.comp ((measurable_preactivation x' v).comp
        (measurable_mkParams.comp (measurable_id.prodMk measurable_const)))))
    have hga_meas : Measurable ga :=
      ((((continuous_apply v).comp (PiLp.continuous_ofLp 2 _)).pow 2).sub
        continuous_const).measurable
    have hind : IndepFun (gW ∘ innerWeights) (ga ∘ outerWeights) P :=
      indepFun_innerWeights_outerWeights.comp hgW_meas hga_meas
    have hA_eq : gW ∘ innerWeights = fun θ : ParamSpace n₀ n₁ ↦
        Φ' (preactivation x θ v) * Φ' (preactivation x' θ v) := by
      ext θ; dsimp [gW]
      rw [← preactivation_mkParams x (innerWeights θ) (outerWeights θ) v,
        ← preactivation_mkParams x' (innerWeights θ) (outerWeights θ) v,
        mkParams_innerWeights_outerWeights]
    have hA_ae : AEStronglyMeasurable (gW ∘ innerWeights) P :=
      hA_eq.symm ▸ (integral_preact_prod_eq_nngpKernel hΦ.continuous_deriv
        hΦ.abs_deriv_le_funcSupNorm x x' v).1.aestronglyMeasurable
    obtain ⟨hB2_int, hB2_val⟩ := outerWeight_sq_integrable_and_integral (n₀ := n₀) v
    have hB_int : Integrable (ga ∘ outerWeights) P :=
      hB2_int.sub (integrable_const (1 : ℝ))
    have hprod := hind.integral_fun_mul_eq_mul_integral hA_ae hB_int.aestronglyMeasurable
    have heq : Y v = fun θ ↦ (gW ∘ innerWeights) θ * (ga ∘ outerWeights) θ := by
      ext θ; rw [hY_eq, congrFun hA_eq θ]; rfl
    have hB0 : ∫ θ, (ga ∘ outerWeights) θ ∂P = 0 := by
      change ∫ θ, ((outerWeights θ).ofLp v) ^ 2 - 1 ∂P = 0
      rw [integral_sub hB2_int (integrable_const 1), hB2_val, integral_const, probReal_univ,
        one_smul, sub_self]
    rw [heq, hprod, hB0, mul_zero]
  have hY_dom : ∀ v : Fin n₁, MemLp (fun θ : ParamSpace n₀ n₁ ↦
      funcSupNorm Φ' ^ 2 * (((outerWeights θ).ofLp v) ^ 2 + 1)) (ENNReal.ofReal q) P := fun v ↦ by
    have hm : MemLp g_sq (ENNReal.ofReal q) (P.map fun θ ↦ (outerWeights θ).ofLp v) := by
      rwa [map_outerWeights_apply_gaussianInitMeasure]
    have hcomp := (memLp_map_measure_iff hm.aestronglyMeasurable
      ((((continuous_apply v).comp (PiLp.continuous_ofLp 2 _)).comp
        continuous_outerWeights).measurable.aemeasurable)).mp hm
    exact hcomp.const_mul (funcSupNorm Φ' ^ 2)
  have hY_pt : ∀ v θ, |Y v θ| ≤ funcSupNorm Φ' ^ 2 * (((outerWeights θ).ofLp v) ^ 2 + 1) :=
    fun v θ ↦ by
      rw [hY_eq, abs_mul, abs_mul]
      have h1 : |Φ' (preactivation x θ v)| * |Φ' (preactivation x' θ v)| ≤ funcSupNorm Φ' ^ 2 := by
        simpa only [sq] using mul_le_mul (hΦ.abs_deriv_le_funcSupNorm _)
          (hΦ.abs_deriv_le_funcSupNorm _) (abs_nonneg _) hΦ.funcSupNorm_deriv_nonneg
      have h2 : |((outerWeights θ).ofLp v) ^ 2 - 1| ≤ ((outerWeights θ).ofLp v) ^ 2 + 1 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (sq_nonneg _), abs_one]
      exact mul_le_mul h1 h2 (abs_nonneg _) (sq_nonneg _)
  have hY_lp : ∀ v : Fin n₁, MemLp (Y v) (ENNReal.ofReal q) P := fun v ↦ by
    have hY_meas : Continuous (Y v) :=
      hψ_cont.comp ((WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin n₀)) ℝ).comp
        ((continuous_neuronCol v).prodMk
          (((continuous_apply v).comp (PiLp.continuous_ofLp 2 _)).comp continuous_outerWeights)))
    exact MemLp.mono' (hY_dom v) hY_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hY_pt v θ)
  have hY_bound : ∀ v : Fin n₁, eLpNorm (Y v) (ENNReal.ofReal q) P ≤ ENNReal.ofReal M := fun v ↦ by
    let Gv : ParamSpace n₀ n₁ → ℝ := fun θ ↦ ((outerWeights θ).ofLp v) ^ 2 + 1
    refine (eLpNorm_mono_ae (g := funcSupNorm Φ' ^ 2 • Gv) (hY_lp v).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ ↦ ?_)).trans ?_
    · rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_of_nonneg
        (mul_nonneg (sq_nonneg _) (by dsimp [Gv]; positivity))]
      exact hY_pt v θ
    · rw [eLpNorm_const_smul (funcSupNorm Φ' ^ 2) Gv _ _, ← ofReal_norm,
        Real.norm_of_nonneg (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _)]
      gcongr
      have hgm : AEStronglyMeasurable g_sq (P.map fun θ ↦ (outerWeights θ).ofLp v) := by
        rw [map_outerWeights_apply_gaussianInitMeasure]; exact hgsq_lp.aestronglyMeasurable
      have heq := eLpNorm_map_measure hgm
        ((((continuous_apply v).comp (PiLp.continuous_ofLp 2 _)).comp
          continuous_outerWeights).measurable.aemeasurable) (p := ENNReal.ofReal q)
      rw [map_outerWeights_apply_gaussianInitMeasure] at heq
      change eLpNorm (g_sq ∘ fun θ ↦ (outerWeights θ).ofLp v) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal M_g
      rw [← heq, ← ENNReal.ofReal_toReal hgsq_lp.eLpNorm_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_rfl (a := M_g)])
  have hres := (iIndepFun_centered_avg_lp_bound hn₁ hp hY_indep hY_mean hY_lp hM_nn hY_bound).trans
    (div_le_div_of_nonneg_right (show rosenthalExplicitConst * rosenthalOrderScale q * M ≤ C₀ by
      linarith [le_rfl (a := C₀)]) (Real.sqrt_nonneg _))
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
  have hpow := rpow_inv_le_imp_pow_le hp (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) p) hres
  rw [div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n₁ : ℝ) ^ (1 / 2 : ℝ)),
    ← Real.rpow_mul hn₁_pos.le, one_div_mul_eq_div] at hpow
  simpa only [hY_eq] using hpow

/-- Entrywise empirical NTK $L^p$ convergence bound: for inputs `x, x'` and `1 ≤ p`, there exists
`C > 0` independent of `n₁` such that for all `1 ≤ n₁`,
$\mathbb{E}[|k(x, x') - k_\infty(x, x')|^p] \le C / n_1^{p / 2}$. -/
theorem integral_abs_empiricalNTK_sub_limitingNTK_pow_le {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x x' : EuclideanSpace ℝ (Fin n₀)) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      ∫ θ, |empiricalNTK Φ Φ' x x' θ - limitingNTK Φ Φ' x x'| ^ p
        ∂(gaussianInitMeasure n₀ n₁) ≤ C / (n₁ : ℝ) ^ ((p : ℝ) / 2) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := centered_outer_sq_kernel_lp_bound hΦ x x' hp
  obtain ⟨c_cov, hc_cov_pos, hc_cov⟩ := trevisan_preact_empirical_cov_lp_bound x x' hp
  set K₀ : ℝ := |preactKernel x x'| ^ p
  set C₂ : ℝ := c_cov * (funcLipConst Φ' + |Φ' 0|) ^ (2 * p)
  set C₃ : ℝ := c_cov * (funcLipConst Φ + |Φ 0|) ^ (2 * p)
  set C : ℝ := 2 ^ (p - 1) * (2 ^ (p - 1) * (K₀ * C₁ + K₀ * C₂) + C₃) + 1
  have hC_pos : 0 < C := by
    have := hΦ.funcLipConst_nonneg; have := hΦ.funcLipConst_deriv_nonneg
    dsimp [C, K₀, C₂, C₃]; positivity
  refine ⟨C, hC_pos, fun {n₁} hn₁ ↦ ?_⟩
  let P := gaussianInitMeasure n₀ n₁
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
  have hn₁_ne : (n₁ : ℝ) ≠ 0 := hn₁_pos.ne'
  have hsqrt_pow : (Real.sqrt (n₁ : ℝ)) ^ p = (n₁ : ℝ) ^ ((p : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n₁ : ℝ) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul hn₁_pos.le, one_div_mul_eq_div]
  let T₁ : ParamSpace n₀ n₁ → ℝ := fun θ ↦ (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁,
    Φ' (preactivation x θ v) * Φ' (preactivation x' θ v) * (((outerWeights θ).ofLp v) ^ 2 - 1)
  let T₂ : ParamSpace n₀ n₁ → ℝ := fun θ ↦ (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁,
    Φ' (preactivation x θ v) * Φ' (preactivation x' θ v) - nngpKernel Φ' x x'
  let T₃ : ParamSpace n₀ n₁ → ℝ := fun θ ↦ (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁,
    Φ (preactivation x θ v) * Φ (preactivation x' θ v) - nngpKernel Φ x x'
  have hsplit : ∀ θ, empiricalNTK Φ Φ' x x' θ - limitingNTK Φ Φ' x x' =
      (preactKernel x x' * T₁ θ + preactKernel x x' * T₂ θ) + T₃ θ := fun θ ↦ by
    rw [empiricalNTK_eq_preactKernel_add, limitingNTK_def, ← nngpKernel_def Φ']
    dsimp [T₁, T₂, T₃]
    have hsum : (∑ v : Fin n₁, Φ' (preactivation x θ v) * Φ' (preactivation x' θ v) *
          (((outerWeights θ).ofLp v) ^ 2 - 1)) =
        (∑ v : Fin n₁, Φ' (preactivation x θ v) * Φ' (preactivation x' θ v) *
          ((outerWeights θ).ofLp v) ^ 2) -
        ∑ v : Fin n₁, Φ' (preactivation x θ v) * Φ' (preactivation x' θ v) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; ring
  have hpt : ∀ θ, |empiricalNTK Φ Φ' x x' θ - limitingNTK Φ Φ' x x'| ^ p ≤
      2 ^ (p - 1) * (2 ^ (p - 1) * (K₀ * |T₁ θ| ^ p + K₀ * |T₂ θ| ^ p) + |T₃ θ| ^ p) := fun θ ↦ by
    rw [hsplit θ]
    have h1 := (pow_le_pow_left₀ (abs_nonneg _)
        (abs_add_le (preactKernel x x' * T₁ θ + preactKernel x x' * T₂ θ) (T₃ θ)) p).trans
      (add_pow_le_two_pow_mul (abs_nonneg _) (abs_nonneg _) hp)
    have h2 := (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le (preactKernel x x' * T₁ θ)
      (preactKernel x x' * T₂ θ)) p).trans (add_pow_le_two_pow_mul (abs_nonneg _) (abs_nonneg _) hp)
    rw [abs_mul (preactKernel x x') (T₁ θ), abs_mul (preactKernel x x') (T₂ θ),
      mul_pow, mul_pow] at h2
    dsimp only [K₀]
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add_left h2 (|T₃ θ| ^ p)) (by positivity))
  have hT₂_int : Integrable (fun θ ↦ |T₂ θ| ^ p) P := by
    refine Integrable.of_bound ?_ ((funcSupNorm Φ' ^ 2 + |nngpKernel Φ' x x'|) ^ p)
      (Filter.Eventually.of_forall fun θ ↦ ?_)
    · have hc : Continuous T₂ := by
        dsimp [T₂]
        have hv : ∀ v : Fin n₁, Continuous (fun θ : ParamSpace n₀ n₁ ↦
            Φ' (preactivation x θ v) * Φ' (preactivation x' θ v)) := fun v ↦
          (hΦ.continuous_deriv.comp (continuous_preactivation x v)).mul
            (hΦ.continuous_deriv.comp (continuous_preactivation x' v))
        fun_prop
      exact (hc.abs.pow p).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p)]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) p
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hs : |∑ v : Fin n₁, Φ' (preactivation x θ v) * Φ' (preactivation x' θ v)| ≤
          (n₁ : ℝ) * funcSupNorm Φ' ^ 2 :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
          (g := fun _ : Fin n₁ ↦ funcSupNorm Φ' ^ 2) fun v _ ↦ by
            rw [abs_mul]; simpa only [sq] using mul_le_mul (hΦ.abs_deriv_le_funcSupNorm _)
              (hΦ.abs_deriv_le_funcSupNorm _) (abs_nonneg _) hΦ.funcSupNorm_deriv_nonneg
          ).trans_eq (by simp))
      exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (inv_mul_cancel_left₀ hn₁_ne _)
  have hT₃_int : Integrable (fun θ ↦ |T₃ θ| ^ p) P := by
    refine Integrable.of_bound ?_ ((funcSupNorm Φ ^ 2 + |nngpKernel Φ x x'|) ^ p)
      (Filter.Eventually.of_forall fun θ ↦ ?_)
    · have hc : Continuous T₃ := by
        dsimp [T₃]
        have hv : ∀ v : Fin n₁, Continuous (fun θ : ParamSpace n₀ n₁ ↦
            Φ (preactivation x θ v) * Φ (preactivation x' θ v)) := fun v ↦
          (hΦ.continuous.comp (continuous_preactivation x v)).mul
            (hΦ.continuous.comp (continuous_preactivation x' v))
        fun_prop
      exact (hc.abs.pow p).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p)]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) p
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hs : |∑ v : Fin n₁, Φ (preactivation x θ v) * Φ (preactivation x' θ v)| ≤
          (n₁ : ℝ) * funcSupNorm Φ ^ 2 :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
          (g := fun _ : Fin n₁ ↦ funcSupNorm Φ ^ 2) fun v _ ↦ by
            rw [abs_mul]; simpa only [sq] using mul_le_mul (hΦ.abs_le_funcSupNorm _)
              (hΦ.abs_le_funcSupNorm _) (abs_nonneg _) hΦ.funcSupNorm_nonneg
          ).trans_eq (by simp))
      exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (inv_mul_cancel_left₀ hn₁_ne _)
  have hT₁_int : Integrable (fun θ ↦ |T₁ θ| ^ p) P := by
    have hout : Integrable (fun θ : ParamSpace n₀ n₁ ↦
        (‖outerWeights θ‖ / Real.sqrt (n₁ : ℝ)) ^ (2 * p)) P := by
      simp_rw [div_pow]; exact (integrable_norm_outerWeights_pow_two_mul n₀ n₁ p).div_const _
    have hdom : Integrable (fun θ : ParamSpace n₀ n₁ ↦ (funcSupNorm Φ' ^ 2) ^ p *
        2 ^ (p - 1) * ((‖outerWeights θ‖ / Real.sqrt (n₁ : ℝ)) ^ (2 * p) + 1)) P :=
      (hout.add (integrable_const 1)).const_mul _
    have hc : Continuous T₁ := by
      dsimp [T₁]
      have ha : ∀ v : Fin n₁, Continuous (fun θ : ParamSpace n₀ n₁ ↦ (outerWeights θ).ofLp v) :=
        fun v ↦ ((continuous_apply v).comp (PiLp.continuous_ofLp 2 _)).comp continuous_outerWeights
      have hv : ∀ v : Fin n₁, Continuous (fun θ : ParamSpace n₀ n₁ ↦
          Φ' (preactivation x θ v) * Φ' (preactivation x' θ v) *
            (((outerWeights θ).ofLp v) ^ 2 - 1)) := fun v ↦
        ((hΦ.continuous_deriv.comp (continuous_preactivation x v)).mul
          (hΦ.continuous_deriv.comp (continuous_preactivation x' v))).mul
          (((ha v).pow 2).sub continuous_const)
      fun_prop
    refine hdom.mono' (hc.abs.pow p).aestronglyMeasurable (Filter.Eventually.of_forall fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p)]
    have hle1 : |T₁ θ| ≤
        funcSupNorm Φ' ^ 2 * ((‖outerWeights θ‖ / Real.sqrt (n₁ : ℝ)) ^ 2 + 1) := by
      dsimp [T₁]; rw [abs_mul, abs_of_nonneg (by positivity)]
      have hs : |∑ v : Fin n₁, Φ' (preactivation x θ v) * Φ' (preactivation x' θ v) *
          (((outerWeights θ).ofLp v) ^ 2 - 1)| ≤
            funcSupNorm Φ' ^ 2 * (‖outerWeights θ‖ ^ 2 + (n₁ : ℝ)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [EuclideanSpace.real_norm_sq_eq]
        have hrhs : funcSupNorm Φ' ^ 2 *
              ((∑ i : Fin n₁, ((outerWeights θ).ofLp i) ^ 2) + (n₁ : ℝ)) =
            ∑ v : Fin n₁, funcSupNorm Φ' ^ 2 * (((outerWeights θ).ofLp v) ^ 2 + 1) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [hrhs]; refine Finset.sum_le_sum fun v _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hv1 : |Φ' (preactivation x θ v)| * |Φ' (preactivation x' θ v)| ≤
            funcSupNorm Φ' ^ 2 := by
          simpa only [sq] using mul_le_mul (hΦ.abs_deriv_le_funcSupNorm _)
            (hΦ.abs_deriv_le_funcSupNorm _) (abs_nonneg _) hΦ.funcSupNorm_deriv_nonneg
        have hv2 : |((outerWeights θ).ofLp v) ^ 2 - 1| ≤ ((outerWeights θ).ofLp v) ^ 2 + 1 :=
          (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_one])
        exact mul_le_mul hv1 hv2 (abs_nonneg _) (sq_nonneg _)
      refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
      rw [div_pow, Real.sq_sqrt hn₁_pos.le]; field_simp [hn₁_ne]
    refine (pow_le_pow_left₀ (abs_nonneg _) hle1 p).trans ?_
    rw [mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa only [← pow_mul, one_pow] using add_pow_le_two_pow_mul (sq_nonneg _) zero_le_one hp
  have h12_int : Integrable (fun θ ↦ K₀ * |T₁ θ| ^ p + K₀ * |T₂ θ| ^ p) P :=
    (hT₁_int.const_mul K₀).add (hT₂_int.const_mul K₀)
  have hdom_int : Integrable (fun θ ↦
      2 ^ (p - 1) * (2 ^ (p - 1) * (K₀ * |T₁ θ| ^ p + K₀ * |T₂ θ| ^ p) + |T₃ θ| ^ p)) P :=
    ((h12_int.const_mul _).add hT₃_int).const_mul _
  refine (integral_mono (integrable_abs_empiricalNTK_sub_limitingNTK_pow hΦ x x' p)
    hdom_int hpt).trans ?_
  rw [integral_const_mul, integral_add (h12_int.const_mul _) hT₃_int, integral_const_mul,
    integral_add (hT₁_int.const_mul K₀) (hT₂_int.const_mul K₀), integral_const_mul,
    integral_const_mul]
  have hb1 : ∫ θ, |T₁ θ| ^ p ∂P ≤ C₁ / (n₁ : ℝ) ^ ((p : ℝ) / 2) := hC₁ hn₁
  have hb2 : ∫ θ, |T₂ θ| ^ p ∂P ≤ C₂ / (n₁ : ℝ) ^ ((p : ℝ) / 2) := by
    have h := hc_cov hΦ.exists_deriv_lipschitz hn₁
    rwa [div_pow, hsqrt_pow, ← mul_div_assoc, ← pow_mul] at h
  have hb3 : ∫ θ, |T₃ θ| ^ p ∂P ≤ C₃ / (n₁ : ℝ) ^ ((p : ℝ) / 2) := by
    have h := hc_cov hΦ.exists_lipschitz hn₁
    rwa [div_pow, hsqrt_pow, ← mul_div_assoc, ← pow_mul] at h
  have hcomb : 2 ^ (p - 1) * (2 ^ (p - 1) * (K₀ * ∫ θ, |T₁ θ| ^ p ∂P + K₀ * ∫ θ, |T₂ θ| ^ p ∂P) +
      ∫ θ, |T₃ θ| ^ p ∂P) ≤ (C - 1) / (n₁ : ℝ) ^ ((p : ℝ) / 2) := by
    have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
    refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hb1 hK₀) (mul_le_mul_of_nonneg_left hb2 hK₀))
      (by positivity)) hb3) (by positivity)).trans_eq ?_
    dsimp [C]; ring
  exact hcomb.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

/-- Integrability of `‖empiricalNTKMatrix Φ Φ' 𝒳 θ - limitingNTKMatrix Φ Φ' 𝒳‖ ^ p`. -/
theorem integrable_frobenius_empiricalNTKMatrix_sub_pow {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (p : ℕ) :
    Integrable (fun θ : ParamSpace n₀ n₁ ↦
        ‖empiricalNTKMatrix Φ Φ' 𝒳 θ - limitingNTKMatrix Φ Φ' 𝒳‖ ^ p)
      (gaussianInitMeasure n₀ n₁) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have hentry : ∀ i j : Fin n, Integrable (fun θ : ParamSpace n₀ n₁ ↦
        |(empiricalNTKMatrix Φ Φ' 𝒳 θ - limitingNTKMatrix Φ Φ' 𝒳) i j| ^ p)
        (gaussianInitMeasure n₀ n₁) := fun i j ↦ by
      simpa only [Matrix.sub_apply, empiricalNTKMatrix_apply, limitingNTKMatrix_apply] using
        integrable_abs_empiricalNTK_sub_limitingNTK_pow hΦ (𝒳 i) (𝒳 j) p
    have hdom : Integrable (fun θ : ParamSpace n₀ n₁ ↦ ((n * n : ℕ) : ℝ) ^ (p - 1) *
        ∑ i : Fin n, ∑ j : Fin n,
          |(empiricalNTKMatrix Φ Φ' 𝒳 θ - limitingNTKMatrix Φ Φ' 𝒳) i j| ^ p)
        (gaussianInitMeasure n₀ n₁) :=
      (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hentry i j).const_mul _
    exact hdom.mono' ((((continuous_empiricalNTKMatrix hΦ.continuous hΦ.continuous_deriv 𝒳).sub
      continuous_const).norm).pow p).aestronglyMeasurable (Filter.Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) p)]
        exact frobenius_norm_pow_le_sum_abs_pow hp _)

/-- Dataset empirical NTK matrix Frobenius $L^p$ bound: there exists `C > 0` independent of `n₁`
such that $\mathbb{E}[\|k_0(\mathcal{X}, \mathcal{X}) - k_\infty(\mathcal{X}, \mathcal{X})\|_F^p]
\le C / n_1^{p / 2}$ for all `1 ≤ n₁`. -/
theorem integral_frobenius_empiricalNTKMatrix_sub_pow_le {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ C > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      ∫ θ, ‖empiricalNTKMatrix Φ Φ' 𝒳 θ - limitingNTKMatrix Φ Φ' 𝒳‖ ^ p
        ∂(gaussianInitMeasure n₀ n₁) ≤ C / (n₁ : ℝ) ^ ((p : ℝ) / 2) := by
  classical
  let c_entry : Fin n → Fin n → ℝ := fun i j ↦
    (integral_abs_empiricalNTK_sub_limitingNTK_pow_le hΦ (𝒳 i) (𝒳 j) hp).choose
  have hc_pos : ∀ i j, 0 < c_entry i j := fun i j ↦
    (integral_abs_empiricalNTK_sub_limitingNTK_pow_le hΦ (𝒳 i) (𝒳 j) hp).choose_spec.1
  have hc_le : ∀ i j {n₁ : ℕ}, 1 ≤ n₁ →
      ∫ θ, |empiricalNTK Φ Φ' (𝒳 i) (𝒳 j) θ - limitingNTK Φ Φ' (𝒳 i) (𝒳 j)| ^ p
        ∂(gaussianInitMeasure n₀ n₁) ≤ c_entry i j / (n₁ : ℝ) ^ ((p : ℝ) / 2) := fun i j ↦
    (integral_abs_empiricalNTK_sub_limitingNTK_pow_le hΦ (𝒳 i) (𝒳 j) hp).choose_spec.2
  set S : ℝ := ∑ i : Fin n, ∑ j : Fin n, c_entry i j
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hc_pos i j).le
  refine ⟨((n * n : ℕ) : ℝ) ^ (p - 1) * S + 1, by positivity, fun {n₁} hn₁ ↦ ?_⟩
  let P := gaussianInitMeasure n₀ n₁
  have hentry_int : ∀ i j : Fin n, Integrable (fun θ : ParamSpace n₀ n₁ ↦
      |(empiricalNTKMatrix Φ Φ' 𝒳 θ - limitingNTKMatrix Φ Φ' 𝒳) i j| ^ p) P := fun i j ↦ by
    simpa only [Matrix.sub_apply, empiricalNTKMatrix_apply, limitingNTKMatrix_apply] using
      integrable_abs_empiricalNTK_sub_limitingNTK_pow hΦ (𝒳 i) (𝒳 j) p
  have hdom : Integrable (fun θ : ParamSpace n₀ n₁ ↦ ((n * n : ℕ) : ℝ) ^ (p - 1) *
      ∑ i : Fin n, ∑ j : Fin n,
        |(empiricalNTKMatrix Φ Φ' 𝒳 θ - limitingNTKMatrix Φ Φ' 𝒳) i j| ^ p) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hentry_int i j).const_mul _
  refine (integral_mono (integrable_frobenius_empiricalNTKMatrix_sub_pow hΦ 𝒳 p) hdom
    fun _ ↦ frobenius_norm_pow_le_sum_abs_pow hp _).trans ?_
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hentry_int i j]
  have hsum_le : (∑ i : Fin n, ∫ θ, (∑ j : Fin n,
      |(empiricalNTKMatrix Φ Φ' 𝒳 θ - limitingNTKMatrix Φ Φ' 𝒳) i j| ^ p) ∂P) ≤
      S / (n₁ : ℝ) ^ ((p : ℝ) / 2) := by
    refine (Finset.sum_congr rfl fun i _ ↦
      integral_finsetSum Finset.univ fun j _ ↦ hentry_int i j).trans_le ?_
    exact (Finset.sum_le_sum (g := fun i : Fin n ↦
        ∑ j : Fin n, c_entry i j / (n₁ : ℝ) ^ ((p : ℝ) / 2)) fun i _ ↦
      Finset.sum_le_sum (g := fun j : Fin n ↦ c_entry i j / (n₁ : ℝ) ^ ((p : ℝ) / 2))
        fun j _ ↦ by
          simpa only [Matrix.sub_apply, empiricalNTKMatrix_apply, limitingNTKMatrix_apply] using
            hc_le i j hn₁).trans_eq (by simp_rw [← Finset.sum_div]; rfl)
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans ?_
  rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Integrability of `‖empiricalNTKTestVec Φ Φ' x 𝒳 θ - limitingNTKTestVec Φ Φ' x 𝒳‖ ^ p`. -/
theorem integrable_norm_empiricalNTKTestVec_sub_pow {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (p : ℕ) :
    Integrable (fun θ : ParamSpace n₀ n₁ ↦
        ‖empiricalNTKTestVec Φ Φ' x 𝒳 θ - limitingNTKTestVec Φ Φ' x 𝒳‖ ^ p)
      (gaussianInitMeasure n₀ n₁) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have hentry : ∀ i : Fin n, Integrable (fun θ : ParamSpace n₀ n₁ ↦
        |(empiricalNTKTestVec Φ Φ' x 𝒳 θ - limitingNTKTestVec Φ Φ' x 𝒳).ofLp i| ^ p)
        (gaussianInitMeasure n₀ n₁) := fun i ↦ by
      simpa only [WithLp.ofLp_sub, Pi.sub_apply, empiricalNTKTestVec_ofLp_apply,
        limitingNTKTestVec_ofLp_apply] using
        integrable_abs_empiricalNTK_sub_limitingNTK_pow hΦ x (𝒳 i) p
    have hdom : Integrable (fun θ : ParamSpace n₀ n₁ ↦ (n : ℝ) ^ (p - 1) * ∑ i : Fin n,
        |(empiricalNTKTestVec Φ Φ' x 𝒳 θ - limitingNTKTestVec Φ Φ' x 𝒳).ofLp i| ^ p)
        (gaussianInitMeasure n₀ n₁) :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hentry i).const_mul _
    exact hdom.mono' ((((continuous_empiricalNTKTestVec hΦ.continuous hΦ.continuous_deriv x 𝒳).sub
      continuous_const).norm).pow p).aestronglyMeasurable (Filter.Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) p)]
        exact euclid_norm_pow_le_sum_abs_pow hp _)

/-- Test-vector empirical NTK Euclidean $L^p$ bound: there exists `C > 0` independent of `n₁` such
that $\mathbb{E}[\|k_0(x, \mathcal{X}) - k_\infty(x, \mathcal{X})\|_2^p] \le C / n_1^{p / 2}$ for
all `1 ≤ n₁`. -/
theorem integral_norm_empiricalNTKTestVec_sub_pow_le {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      ∫ θ, ‖empiricalNTKTestVec Φ Φ' x 𝒳 θ - limitingNTKTestVec Φ Φ' x 𝒳‖ ^ p
        ∂(gaussianInitMeasure n₀ n₁) ≤ C / (n₁ : ℝ) ^ ((p : ℝ) / 2) := by
  classical
  let c_vec : Fin n → ℝ := fun i ↦
    (integral_abs_empiricalNTK_sub_limitingNTK_pow_le hΦ x (𝒳 i) hp).choose
  have hc_pos : ∀ i, 0 < c_vec i := fun i ↦
    (integral_abs_empiricalNTK_sub_limitingNTK_pow_le hΦ x (𝒳 i) hp).choose_spec.1
  have hc_le : ∀ i {n₁ : ℕ}, 1 ≤ n₁ →
      ∫ θ, |empiricalNTK Φ Φ' x (𝒳 i) θ - limitingNTK Φ Φ' x (𝒳 i)| ^ p
        ∂(gaussianInitMeasure n₀ n₁) ≤ c_vec i / (n₁ : ℝ) ^ ((p : ℝ) / 2) := fun i ↦
    (integral_abs_empiricalNTK_sub_limitingNTK_pow_le hΦ x (𝒳 i) hp).choose_spec.2
  set S : ℝ := ∑ i : Fin n, c_vec i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ (hc_pos i).le
  refine ⟨(n : ℝ) ^ (p - 1) * S + 1, by positivity, fun {n₁} hn₁ ↦ ?_⟩
  let P := gaussianInitMeasure n₀ n₁
  have hentry_int : ∀ i : Fin n, Integrable (fun θ : ParamSpace n₀ n₁ ↦
      |(empiricalNTKTestVec Φ Φ' x 𝒳 θ - limitingNTKTestVec Φ Φ' x 𝒳).ofLp i| ^ p) P := fun i ↦ by
    simpa only [WithLp.ofLp_sub, Pi.sub_apply, empiricalNTKTestVec_ofLp_apply,
      limitingNTKTestVec_ofLp_apply] using
      integrable_abs_empiricalNTK_sub_limitingNTK_pow hΦ x (𝒳 i) p
  have hdom : Integrable (fun θ : ParamSpace n₀ n₁ ↦ (n : ℝ) ^ (p - 1) * ∑ i : Fin n,
      |(empiricalNTKTestVec Φ Φ' x 𝒳 θ - limitingNTKTestVec Φ Φ' x 𝒳).ofLp i| ^ p) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hentry_int i).const_mul _
  refine (integral_mono (integrable_norm_empiricalNTKTestVec_sub_pow hΦ x 𝒳 p) hdom
    fun _ ↦ euclid_norm_pow_le_sum_abs_pow hp _).trans ?_
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hentry_int i]
  have hsum_le : (∑ i : Fin n, ∫ θ,
      |(empiricalNTKTestVec Φ Φ' x 𝒳 θ - limitingNTKTestVec Φ Φ' x 𝒳).ofLp i| ^ p ∂P) ≤
      S / (n₁ : ℝ) ^ ((p : ℝ) / 2) :=
    (Finset.sum_le_sum (g := fun i : Fin n ↦ c_vec i / (n₁ : ℝ) ^ ((p : ℝ) / 2))
      fun i _ ↦ by
        simpa only [WithLp.ofLp_sub, Pi.sub_apply, empiricalNTKTestVec_ofLp_apply,
          limitingNTKTestVec_ofLp_apply] using hc_le i hn₁).trans_eq
      (by simp_rw [← Finset.sum_div]; rfl)
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans ?_
  rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Linear isometric flattening `Matrix (Fin n) (Fin n) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n * n))`
identifying the Frobenius norm on `n × n` real matrices with the Euclidean $\ell^2$ norm. -/
noncomputable def matrixToEuclid (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n * n)) where
  toFun M := WithLp.toLp 2 fun k ↦
    M (finProdFinEquiv (m := n) (n := n) |>.symm k).1
      (finProdFinEquiv (m := n) (n := n) |>.symm k).2
  invFun v := Matrix.of fun i j ↦ v.ofLp (finProdFinEquiv (i, j))
  left_inv M := by ext i j; simp
  right_inv v := by
    ext k
    exact congrArg v.ofLp (finProdFinEquiv.apply_symm_apply k)
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl
  norm_map' M := by
    let e := finProdFinEquiv (m := n) (n := n)
    let w : EuclideanSpace ℝ (Fin (n * n)) :=
      WithLp.toLp 2 fun k ↦ M (e.symm k).1 (e.symm k).2
    have hsq : ‖w‖ ^ 2 = ‖M‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, frobenius_norm_sq_eq,
        e.symm.sum_comp (fun ij : Fin n × Fin n ↦ (M ij.1 ij.2) ^ 2),
        Fintype.sum_prod_type (fun ij : Fin n × Fin n ↦ (M ij.1 ij.2) ^ 2)]
    exact (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg M)).mp hsq

@[simp] theorem matrixToEuclid_ofLp_apply (M : Matrix (Fin n) (Fin n) ℝ) (k : Fin (n * n)) :
    (matrixToEuclid n M).ofLp k =
      M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

@[simp] theorem matrixToEuclid_symm_apply (v : EuclideanSpace ℝ (Fin (n * n))) (i j : Fin n) :
    (matrixToEuclid n).symm v i j = v.ofLp (finProdFinEquiv (i, j)) := by rfl

theorem continuous_matrixToEuclid_empiricalNTKMatrix {Φ Φ' : ℝ → ℝ} (hΦ : Continuous Φ)
    (hΦ' : Continuous Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    Continuous (fun θ : ParamSpace n₀ n₁ ↦ matrixToEuclid n (empiricalNTKMatrix Φ Φ' 𝒳 θ)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ by
    simpa only [empiricalNTKMatrix_apply] using continuous_empiricalNTK hΦ hΦ'
      (𝒳 (finProdFinEquiv.symm k).1) (𝒳 (finProdFinEquiv.symm k).2))

/-- Since `limitingNTKMatrix Φ Φ' 𝒳` is deterministic,
$\mathcal{W}_p^p(k_0(\mathcal{X}, \mathcal{X}), \delta_{k_\infty(\mathcal{X}, \mathcal{X})}) =
\mathbb{E}[\|k_0(\mathcal{X}, \mathcal{X}) - k_\infty(\mathcal{X}, \mathcal{X})\|_F^p]$. -/
theorem wasserstein_empiricalNTKMatrix_dirac {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    {p : ℕ} (hp : 1 ≤ p) :
    TauCeti.wassersteinEDist (ENNReal.ofReal (p : ℝ))
      ((gaussianInitMeasure n₀ n₁).map
        (fun θ ↦ matrixToEuclid n (empiricalNTKMatrix Φ Φ' 𝒳 θ)))
      (Measure.dirac (matrixToEuclid n (limitingNTKMatrix Φ Φ' 𝒳))) ^ (p : ℝ) =
      ENNReal.ofReal (∫ θ,
        ‖empiricalNTKMatrix Φ Φ' 𝒳 θ - limitingNTKMatrix Φ Φ' 𝒳‖ ^ p
          ∂(gaussianInitMeasure n₀ n₁)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let P := gaussianInitMeasure n₀ n₁
  let Z : ParamSpace n₀ n₁ → EuclideanSpace ℝ (Fin (n * n)) :=
    fun θ ↦ matrixToEuclid n (empiricalNTKMatrix Φ Φ' 𝒳 θ)
  let c := matrixToEuclid n (limitingNTKMatrix Φ Φ' 𝒳)
  have hZ_meas : Measurable Z :=
    (continuous_matrixToEuclid_empiricalNTKMatrix hΦ.continuous hΦ.continuous_deriv 𝒳).measurable
  have _ : IsProbabilityMeasure (P.map Z) := isProbMap hZ_meas.aemeasurable
  have hg_ae : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin (n * n)) ↦ ‖z - c‖ ^ (p : ℝ)) (P.map Z) :=
    ((continuous_id.sub continuous_const).norm.rpow_const fun _ ↦ Or.inr hp_pos.le
      ).aestronglyMeasurable
  have hnorm : ∀ θ, ‖Z θ - c‖ ^ (p : ℝ) =
      ‖empiricalNTKMatrix Φ Φ' 𝒳 θ - limitingNTKMatrix Φ Φ' 𝒳‖ ^ p := fun θ ↦ by
    rw [Real.rpow_natCast, show Z θ - c = matrixToEuclid n _ from (map_sub _ _ _).symm,
      LinearIsometryEquiv.norm_map]
  have hint_P : Integrable (fun θ ↦ ‖Z θ - c‖ ^ (p : ℝ)) P := by
    simp_rw [hnorm]; exact integrable_frobenius_empiricalNTKMatrix_sub_pow hΦ 𝒳 p
  rw [wasserstein_rpow_dirac_right_eq_ofReal_integral (by exact_mod_cast hp) (P.map Z) c
      ((integrable_map_measure hg_ae hZ_meas.aemeasurable).mpr hint_P),
    integral_map hZ_meas.aemeasurable hg_ae]
  simp_rw [hnorm]; rfl

end KernelConvergence

/-! ### 3. Joint Initialization Limit -/

section JointWasserstein

variable {n₀ n : ℕ}

private def euclidPairSwap (a b : ℕ) :
    EuclideanSpace ℝ (Fin a ⊕ Fin b) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin b ⊕ Fin a) where
  toFun w := WithLp.toLp 2 (w.ofLp ∘ Sum.swap)
  invFun w := WithLp.toLp 2 (w.ofLp ∘ Sum.swap)
  left_inv w := by ext k; rcases k with i | j <;> rfl
  right_inv w := by ext k; rcases k with i | j <;> rfl
  map_add' _ _ := by ext k; rcases k with i | j <;> rfl
  map_smul' _ _ := by ext k; rcases k with i | j <;> rfl
  norm_map' w := by
    let u : EuclideanSpace ℝ (Fin b ⊕ Fin a) := WithLp.toLp 2 (w.ofLp ∘ Sum.swap)
    have hsq : ‖u‖ ^ 2 = ‖w‖ ^ 2 := by
      simp [u, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, add_comm]
    exact (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg w)).mp hsq

/-- Joint initialization Wasserstein convergence: for any bounded-Lipschitz activation `(Φ, Φ')`,
dataset `𝒳`, and `1 ≤ p`, there exists `C > 0` independent of `n₁` such that for all `1 ≤ n₁`,
$\mathcal{W}_p((k_0(\mathcal{X}, \mathcal{X}), f_0(\mathcal{X})),
(k_\infty(\mathcal{X}, \mathcal{X}), G_0(\mathcal{X}))) \le C / \sqrt{n_1}$. -/
theorem trevisan_joint_init_wasserstein_bound {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ C > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      TauCeti.wassersteinEDist (ENNReal.ofReal (p : ℝ))
        ((gaussianInitMeasure n₀ n₁).map (fun θ ↦
          euclidPair (matrixToEuclid n (empiricalNTKMatrix Φ Φ' 𝒳 θ))
            (shallowNetVec Φ 𝒳 θ)))
        ((multivariateGaussian 0 (nngpKernelMatrix Φ 𝒳)).map (fun g ↦
          euclidPair (matrixToEuclid n (limitingNTKMatrix Φ Φ' 𝒳)) g)) ≤
        ENNReal.ofReal (C / Real.sqrt (n₁ : ℝ)) := by
  obtain ⟨D, hD_pos, hD⟩ := trevisan_init_wasserstein_bound hΦ.exists_lipschitz 𝒳 hp
  obtain ⟨C_K, hCK_pos, hCK⟩ := integral_frobenius_empiricalNTKMatrix_sub_pow_le hΦ 𝒳 hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  refine ⟨D + C_K ^ (1 / (p : ℝ)), add_pos hD_pos (Real.rpow_pos_of_pos hCK_pos _),
    fun {n₁} hn₁ ↦ ?_⟩
  let P := gaussianInitMeasure n₀ n₁
  let μ_G := multivariateGaussian 0 (nngpKernelMatrix Φ 𝒳)
  let X : ParamSpace n₀ n₁ → EuclideanSpace ℝ (Fin n) := shallowNetVec Φ 𝒳
  let Z : ParamSpace n₀ n₁ → EuclideanSpace ℝ (Fin (n * n)) :=
    fun θ ↦ matrixToEuclid n (empiricalNTKMatrix Φ Φ' 𝒳 θ)
  let c := matrixToEuclid n (limitingNTKMatrix Φ Φ' 𝒳)
  have hX_meas : Measurable X := measurable_shallowNetVec hΦ.measurable 𝒳
  have hZ_meas : Measurable Z :=
    (continuous_matrixToEuclid_empiricalNTKMatrix hΦ.continuous hΦ.continuous_deriv 𝒳).measurable
  let sw := euclidPairSwap n (n * n)
  have hmXZ : Measurable (fun θ ↦ euclidPair (X θ) (Z θ)) :=
    (measurable_euclidPair_uncurry n (n * n)).comp (hX_meas.prodMk hZ_meas)
  have hmap1 : P.map (fun θ ↦ euclidPair (Z θ) (X θ)) =
      (P.map fun θ ↦ euclidPair (X θ) (Z θ)).map sw := by
    rw [Measure.map_map sw.continuous.measurable hmXZ]
    congr 1; ext θ k
    rcases k with j | i <;> simp [sw, euclidPairSwap]
  have hmap2 : μ_G.map (fun g ↦ euclidPair c g) = (μ_G.map fun g ↦ euclidPair g c).map sw := by
    rw [Measure.map_map sw.continuous.measurable
      (measurableEmbedding_euclidPair_right c).measurable]
    congr 1; ext g k
    rcases k with j | i <;> simp [sw, euclidPairSwap]
  rw [show (gaussianInitMeasure n₀ n₁).map (fun θ ↦
        euclidPair (matrixToEuclid n (empiricalNTKMatrix Φ Φ' 𝒳 θ)) (shallowNetVec Φ 𝒳 θ)) =
      P.map (fun θ ↦ euclidPair (Z θ) (X θ)) from rfl,
    show (multivariateGaussian 0 (nngpKernelMatrix Φ 𝒳)).map (fun g ↦
        euclidPair (matrixToEuclid n (limitingNTKMatrix Φ Φ' 𝒳)) g) =
      μ_G.map (fun g ↦ euclidPair c g) from rfl,
    hmap1, hmap2, ProbabilityTheory.wassersteinEDist_map_linearIsometryEquiv]
  refine (wass_prop_4_joint_const_subadd (p := (p : ℝ)) (by exact_mod_cast hp)
    hX_meas.aestronglyMeasurable hZ_meas.aestronglyMeasurable μ_G c).trans ?_
  have hwZ_pow := (wasserstein_empiricalNTKMatrix_dirac (n₁ := n₁) hΦ 𝒳 hp).trans_le
    (ENNReal.ofReal_le_ofReal (hCK hn₁))
  have hwZ := ENNReal.rpow_le_rpow hwZ_pow (show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity)
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.div_rpow hCK_pos.le (by positivity), ← Real.rpow_mul hn₁_pos.le,
    show ((p : ℝ) / 2) * (1 / (p : ℝ)) = 1 / 2 by field_simp [hp_pos.ne'],
    ← Real.sqrt_eq_rpow] at hwZ
  refine (add_le_add (hD hn₁) hwZ).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_div]

end JointWasserstein

/-! ### 4. Empirical NTK Spectral Concentration Tails -/

section EigenvalueTails

variable {n₀ n : ℕ}

private lemma measureReal_gt_le_pow_inv_mul_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ ω, 0 ≤ g ω) {p : ℕ} (hg_int : Integrable (fun ω ↦ g ω ^ p) μ)
    {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a < g ω} ≤ (a⁻¹) ^ p * ∫ ω, g ω ^ p ∂μ := by
  let S : Set Ω := {ω | a < g ω}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hg_meas
  have hpt : ∀ ω, S.indicator (fun _ ↦ a ^ p) ω ≤ g ω ^ p := fun ω ↦ by
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]; exact pow_le_pow_left₀ ha.le (le_of_lt hω) p
    · rw [Set.indicator_of_notMem hω]; exact pow_nonneg (hg_nn ω) p
  have hind := integral_mono ((integrable_const (a ^ p)).indicator hS_meas) hg_int hpt
  rw [integral_indicator_const _ hS_meas, smul_eq_mul] at hind
  have hap : 0 < a ^ p := pow_pos ha p
  rw [inv_pow, inv_mul_eq_div, le_div_iff₀ hap]
  exact hind

/-- Empirical NTK Frobenius upper-tail bound: assuming
`0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)` and `1 ≤ p`, there exists `C > 0` independent of `n₁`
such that for all `1 ≤ n₁` and `0 < γ`,
$\mathbb{P}(\|k_0 - k_\infty\|_F > \gamma \lambda_{\min}(k_\infty) / 2) \le
(2 / (\gamma \lambda_{\min}(k_\infty)))^p \cdot C / n_1^{p / 2}$. -/
theorem measureReal_frobenius_empiricalNTKMatrix_sub_gt_le {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
    (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ → ∀ {γ : ℝ}, 0 < γ →
      (gaussianInitMeasure n₀ n₁).real
        {θ | γ * symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) / 2 <
          ‖empiricalNTKMatrix Φ Φ' 𝒳 θ - limitingNTKMatrix Φ Φ' 𝒳‖} ≤
        (2 / (γ * symmLamMin (limitingNTKMatrix Φ Φ' 𝒳))) ^ p *
          (C / (n₁ : ℝ) ^ ((p : ℝ) / 2)) := by
  obtain ⟨C, hC_pos, hC⟩ := integral_frobenius_empiricalNTKMatrix_sub_pow_le hΦ 𝒳 hp
  refine ⟨C, hC_pos, fun {n₁} hn₁ {γ} hγ ↦ ?_⟩
  have ha : 0 < γ * symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) / 2 := by positivity
  have hg_meas : Measurable (fun θ : ParamSpace n₀ n₁ ↦
      ‖empiricalNTKMatrix Φ Φ' 𝒳 θ - limitingNTKMatrix Φ Φ' 𝒳‖) :=
    (((continuous_empiricalNTKMatrix hΦ.continuous hΦ.continuous_deriv 𝒳).sub
      continuous_const).norm).measurable
  have hm := measureReal_gt_le_pow_inv_mul_integral hg_meas (fun _ ↦ norm_nonneg _)
    (integrable_frobenius_empiricalNTKMatrix_sub_pow hΦ 𝒳 p) ha
  rw [inv_div] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (hC hn₁) (by positivity))

/-- Empirical NTK Frobenius concentration lower bound: under
`0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)` and `1 ≤ p`, there exists `C > 0` independent of `n₁`
such that for all `1 ≤ n₁` and `0 < γ`, $\|k_0 - k_\infty\|_F \le \gamma \lambda_{\min}(k_\infty) /
2$ holds with probability at least $1 - (2 / (\gamma \lambda_{\min}(k_\infty)))^p \cdot C /
n_1^{p / 2}$. -/
theorem measureReal_frobenius_empiricalNTKMatrix_sub_le_ge {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
    (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ → ∀ {γ : ℝ}, 0 < γ →
      1 - (2 / (γ * symmLamMin (limitingNTKMatrix Φ Φ' 𝒳))) ^ p *
          (C / (n₁ : ℝ) ^ ((p : ℝ) / 2)) ≤
        (gaussianInitMeasure n₀ n₁).real
          {θ | ‖empiricalNTKMatrix Φ Φ' 𝒳 θ - limitingNTKMatrix Φ Φ' 𝒳‖ ≤
            γ * symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) / 2} := by
  obtain ⟨C, hC_pos, hC⟩ := measureReal_frobenius_empiricalNTKMatrix_sub_gt_le hΦ hlam hp
  refine ⟨C, hC_pos, fun {n₁} hn₁ {γ} hγ ↦ ?_⟩
  let S : Set (ParamSpace n₀ n₁) :=
    {θ | γ * symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) / 2 <
      ‖empiricalNTKMatrix Φ Φ' 𝒳 θ - limitingNTKMatrix Φ Φ' 𝒳‖}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const
    ((((continuous_empiricalNTKMatrix hΦ.continuous hΦ.continuous_deriv 𝒳).sub
      continuous_const).norm).measurable)
  have hcompl : {θ : ParamSpace n₀ n₁ |
      ‖empiricalNTKMatrix Φ Φ' 𝒳 θ - limitingNTKMatrix Φ Φ' 𝒳‖ ≤
        γ * symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) / 2} = Sᶜ := by ext θ; simp [S]
  rw [hcompl, probReal_compl_eq_one_sub hS_meas]
  linarith [hC hn₁ hγ]

/-- Simultaneous eigenvalue bounds at initialization: under
`0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)` and `1 ≤ p`, there exists `C > 0` independent of `n₁`
such that for all `1 ≤ n₁`, both $\lambda_{\min}(k_0) \ge \lambda_{\min}(k_\infty) / 2$ and
$\lambda_{\max}(k_0) \le \lambda_{\max}(k_\infty) + \lambda_{\min}(k_\infty) / 2$ hold
simultaneously with probability at least $1 - (2 / \lambda_{\min}(k_\infty))^p \cdot C /
n_1^{p / 2}$. -/
theorem measureReal_empiricalNTKMatrix_eigenvalue_bounds_ge {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
    (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      1 - (2 / symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) ^ p * (C / (n₁ : ℝ) ^ ((p : ℝ) / 2)) ≤
        (gaussianInitMeasure n₀ n₁).real
          {θ | symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) / 2 ≤
              symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ) ∧
            symmLamMax (empiricalNTKMatrix Φ Φ' 𝒳 θ) ≤
              symmLamMax (limitingNTKMatrix Φ Φ' 𝒳) +
                symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) / 2} := by
  obtain ⟨C, hC_pos, hC⟩ := measureReal_frobenius_empiricalNTKMatrix_sub_le_ge hΦ hlam hp
  refine ⟨C, hC_pos, fun {n₁} hn₁ ↦ ?_⟩
  have h1 := hC (n₁ := n₁) hn₁ (γ := 1) zero_lt_one
  rw [one_mul] at h1
  refine h1.trans (measureReal_mono (fun θ hθ ↦ ?_) (measure_ne_top _ _))
  exact ⟨symmLamMin_div_two_le_of_frobenius_le (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ)
      (isSymm_limitingNTKMatrix Φ Φ' 𝒳) hθ,
    symmLamMax_le_of_frobenius_le (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ)
      (isSymm_limitingNTKMatrix Φ Φ' 𝒳) hθ⟩

end EigenvalueTails

end Papers.arxiv_2509_24544
