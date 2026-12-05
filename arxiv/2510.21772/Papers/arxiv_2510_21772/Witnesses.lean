module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwoo Baek, "Chebyshev Moment
   Regularization (CMR): Condition-Number Control with Moment Shaping", arXiv:2510.21772 (v1),
   https://arxiv.org/abs/2510.21772. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21772.ConditionProxyFlow
public import Papers.arxiv_2510_21772.Method
public import Papers.arxiv_2510_21772.MomentGradient

/-!
# Condition-Proxy and Moment-Gradient Witnesses and Note 3 Counterexamples

This module provides explicit, low-dimensional non-vacuity witnesses for Section 3 and
Appendix B.1 & B.3 of `Papers.arxiv_2510_21772`, together with formal counterexamples for
Note 3a and Note 3b documented in `Papers/arxiv_2510_21772/README.md` (`## Formalization Notes`).
For Section 4 witnesses and Note 1, Note 2, and Note 4 counterexamples, see
`Papers.arxiv_2510_21772.LayerwiseWitnesses`.

1. **Non-vacuity witnesses (Section 3 & Appendix B.1 / B.3)**:
   - `condProxy_simple_witness_fin_two`: joint witness for Appendix B.1 Lemma
     (`\label{lem:grad_form_app}`, `hasGradientAt_condProxy_of_simple` and
     `norm_sq_gradient_condProxy_eq_of_simple`).
   - `condProxy_gradientFlow_witness_fin_two`: explicit non-constant diagonal ODE trajectory
     witness for Theorem 1 (`hasDerivAt_condProxy_along_gradientFlow`,
     `condProxy_strictAntiOn_along_gradientFlow`,
     `condProxy_strictAntiOn_of_isIntegralCurveOn_of_simple`) and Corollary 2
     (`log_pinvL2CondNumber_gradientFlow_le` for `Matrix.pinvL2CondNumber`).
   - `momentProxy_spread_witness_fin_two`: joint witness for Lemma 3 / Appendix B.3
     (`frobenius_norm_gradient_momentProxy_le_of_spread_of_eps_lt`).
2. **Source clarification counterexamples (`Papers/arxiv_2510_21772/README.md`,
   `## Formalization Notes`, Notes 3a–3b)**:
   - Note 3a (`counterexample_momentGrad_center_spread_scaling_fin_two`,
     `not_exists_cubic_decay_center_spread_remainder`,
     `counterexample_momentProxy_grad_center_spread_scaling_fin_two`,
     `not_exists_cubic_decay_momentProxy_remainder`): $(\nabla c, \nabla d)$ remainder scales as
     $\Theta(\|W\|_2^{-1})$ rather than $\mathcal{O}(\|W\|_2^{-3})$ (`main.tex` lines 119 and 440).
   - Note 3b (`not_exists_inv_sqrt_card_general_moment_grad_bound`): full moment gradient lacks
     an $n$-independent $1/\sqrt{n}$ factor in the general non-spread regime (`main.tex` line 123).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21772

open Matrix Polynomial
open scoped BigOperators Matrix Matrix.Norms.Frobenius Topology

/-! ### Private Diagonal-Matrix, Frobenius-Norm, and Chebyshev Helpers -/

private theorem frobenius_norm_diagonal_fin_two (a b : ℝ) :
    ‖Matrix.diagonal ![a, b]‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  simp [Fin.sum_univ_two, Matrix.diagonal]

private theorem eigenvalues₀_gramMatrix_diagonal_of_antitone {n : ℕ} {w lam : Fin n → ℝ}
    (hw : ∀ i, w i ^ 2 = lam i) (hlam : Antitone lam) (k : Fin (Fintype.card (Fin n))) :
    (isHermitian_gramMatrix (Matrix.diagonal w)).eigenvalues₀ k =
      lam (k.cast (Fintype.card_fin n)) := by
  have hG : gramMatrix (Matrix.diagonal w) = Matrix.diagonal lam := by
    rw [gramMatrix_def, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; rw [← sq, hw i]
  have hroots :
      ((gramMatrix (Matrix.diagonal w)).charpoly.roots.map RCLike.re) = ↑(List.ofFn lam) := by
    rw [hG, Matrix.charpoly_diagonal]
    have hprod : (∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))).roots =
        Finset.univ.val.bind fun i ↦ {lam i} := by
      rw [Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (lam i))]
      exact Multiset.bind_congr fun i _ ↦ Polynomial.roots_X_sub_C (lam i)
    rw [hprod, Multiset.bind_singleton]
    change Multiset.map (fun x : ℝ ↦ x) (Multiset.map lam Finset.univ.val) = ↑(List.ofFn lam)
    rw [Multiset.map_id', List.ofFn_eq_map]
    rfl
  have hsort := (isHermitian_gramMatrix (Matrix.diagonal w)).sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots] at hsort
  have hperm : List.Perm ((↑(List.ofFn lam) : Multiset ℝ).sort (· ≥ ·)) (List.ofFn lam) :=
    Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
  have hp1 : ((↑(List.ofFn lam) : Multiset ℝ).sort (· ≥ ·)).Pairwise (· ≥ ·) :=
    Multiset.pairwise_sort _ _
  have hp2 : (List.ofFn lam).Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.mpr fun i j hij ↦ hlam hij.le
  have heq_list :
      List.ofFn (isHermitian_gramMatrix (Matrix.diagonal w)).eigenvalues₀ = List.ofFn lam :=
    hsort.symm.trans
      (List.Perm.eq_of_pairwise (fun a b _ _ hab hba ↦ le_antisymm hba hab) hp1 hp2 hperm)
  have hk_lt : k.1 < n := by simpa [Fintype.card_fin] using k.isLt
  have hget := congrArg (fun l : List ℝ ↦ l[k.1]?) heq_list
  simp only [List.getElem?_ofFn, k.isLt, hk_lt, ↓reduceDIte] at hget
  exact Option.some.inj hget

private theorem gram_eigen_diagonal_fin_two (a b : ℝ) (_ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    gramMaxEigenvalue (Matrix.diagonal ![a, b]) = a ^ 2 ∧
      gramMinEigenvalue (Matrix.diagonal ![a, b]) = b ^ 2 := by
  have hw : ∀ i : Fin 2, (![a, b] : Fin 2 → ℝ) i ^ 2 = (![a ^ 2, b ^ 2] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> simp
  have hlam : Antitone (![a ^ 2, b ^ 2] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact le_rfl | exact pow_le_pow_left₀ hb hba 2 | exact absurd hij (by decide)
  have he0 := eigenvalues₀_gramMatrix_diagonal_of_antitone hw hlam ⟨0, Fintype.card_pos⟩
  have he1 := eigenvalues₀_gramMatrix_diagonal_of_antitone hw hlam
    ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  refine ⟨?_, ?_⟩
  · rw [gramMaxEigenvalue_def, (isHermitian_gramMatrix _).maxEigenvalue_def, he0]; rfl
  · rw [gramMinEigenvalue_def, (isHermitian_gramMatrix _).minEigenvalue_eq_eigenvalues₀_last, he1]
    rfl

private theorem spectralNorm_diagonal_fin_two (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    (Matrix.diagonal ![a, b]).spectralNorm = a := by
  rw [spectralNorm_eq_sqrt_gramMaxEigenvalue,
    (gram_eigen_diagonal_fin_two a b ha hb hba).1, Real.sqrt_sq ha]

private theorem minSingularValue_diagonal_fin_two (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hba : b ≤ a) : (Matrix.diagonal ![a, b]).minSingularValue = b := by
  have hsq : (Matrix.diagonal ![a, b]).minSingularValue ^ 2 = b ^ 2 := by
    rw [minSingularValue_sq_eq_gramMinEigenvalue, (gram_eigen_diagonal_fin_two a b ha hb hba).2]
  exact (sq_eq_sq₀ (Matrix.minSingularValue_nonneg _) hb).mp hsq

private theorem isSimpleGramEigenvalue_zero_fin_two {m : Type*} [Fintype m]
    {W : Matrix m (Fin 2) ℝ} (hlt : gramMinEigenvalue W < gramMaxEigenvalue W) :
    IsSimpleGramEigenvalue W ⟨0, by decide⟩ := by
  rw [isSimpleGramEigenvalue_def]; intro j hj
  have hne : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
  have hj_lt : j.1 < 2 := by simpa [Fintype.card_fin] using j.isLt
  have hj1 : j.1 = 1 := by omega
  have hjeq : j = ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    Fin.ext hj1
  rw [hjeq, ← (isHermitian_gramMatrix W).minEigenvalue_eq_eigenvalues₀_last,
    ← (isHermitian_gramMatrix W).maxEigenvalue_def, ← gramMinEigenvalue_def,
    ← gramMaxEigenvalue_def]
  exact ne_of_lt hlt

private theorem isSimpleGramEigenvalue_one_fin_two {m : Type*} [Fintype m]
    {W : Matrix m (Fin 2) ℝ} (hlt : gramMinEigenvalue W < gramMaxEigenvalue W) :
    IsSimpleGramEigenvalue W ⟨1, by decide⟩ := by
  rw [isSimpleGramEigenvalue_def]; intro j hj
  have hne : j.1 ≠ 1 := fun h ↦ hj (Fin.ext h)
  have hj_lt : j.1 < 2 := by simpa [Fintype.card_fin] using j.isLt
  have hj0 : j.1 = 0 := by omega
  have hjeq : j = ⟨0, Fintype.card_pos⟩ := Fin.ext hj0
  have h1 : (⟨1, by decide⟩ : Fin (Fintype.card (Fin 2))) =
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := rfl
  rw [hjeq, h1, ← (isHermitian_gramMatrix W).maxEigenvalue_def,
    ← (isHermitian_gramMatrix W).minEigenvalue_eq_eigenvalues₀_last,
    ← gramMaxEigenvalue_def, ← gramMinEigenvalue_def]
  exact (ne_of_lt hlt).symm

private theorem gramMatrix_diagonal_fin_two (a b : ℝ) :
    gramMatrix (Matrix.diagonal ![a, b]) = Matrix.diagonal ![a ^ 2, b ^ 2] := by
  rw [gramMatrix_def, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i <;> simp <;> ring

private theorem hasGradientAt_center_spread_diagonal_fin_two {t ε : ℝ} (ht : 0 < t)
    (hε_lt : ε < 3 * t ^ 2 / 2) :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2 * t, t]
    HasGradientAt gramCenter W W ∧
      HasGradientAt (gramHalfSpread ε) (Matrix.diagonal ![2 * t, -t]) W := by
  intro W
  obtain ⟨hmax_sq, hmin⟩ := gram_eigen_diagonal_fin_two (2 * t) t (by linarith) ht.le (by linarith)
  have hmax : gramMaxEigenvalue W = 4 * t ^ 2 := by rw [hmax_sq]; ring
  have hlt : gramMinEigenvalue W < gramMaxEigenvalue W := by
    rw [hmax, hmin]; nlinarith [sq_pos_of_pos ht]
  have hs0 := isSimpleGramEigenvalue_zero_fin_two hlt
  have hs1 := isSimpleGramEigenvalue_one_fin_two hlt
  have hv1_unit : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] = 1 := by
    norm_num [dotProduct, Fin.sum_univ_two]
  have hvr_unit : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ ![0, 1] = 1 := by
    norm_num [dotProduct, Fin.sum_univ_two]
  have hgram : gramMatrix W = Matrix.diagonal ![4 * t ^ 2, t ^ 2] := by
    rw [gramMatrix_diagonal_fin_two]; congr 1; ext i; fin_cases i <;> simp; ring
  have hv1_eig : gramMatrix W *ᵥ ![1, 0] = gramMaxEigenvalue W • ![1, 0] := by
    rw [hgram, hmax]; ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
  have hvr_eig : gramMatrix W *ᵥ ![0, 1] = gramMinEigenvalue W • ![0, 1] := by
    rw [hgram, hmin]; ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
  have hc_raw := hasGradientAt_gramCenter_of_simple hs0 hs1 hv1_unit hv1_eig hvr_unit hvr_eig
  have hd_raw := hasGradientAt_gramHalfSpread_of_simple_of_gt
    (by rw [hmax, hmin]; linarith : ε < (gramMaxEigenvalue W - gramMinEigenvalue W) / 2)
    hs0 hs1 hv1_unit hv1_eig hvr_unit hvr_eig
  have hgc_eq : W * Matrix.vecMulVec ![1, 0] ![1, 0] + W * Matrix.vecMulVec ![0, 1] ![0, 1] =
      W := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_two]
  have hgd_eq : W * Matrix.vecMulVec ![1, 0] ![1, 0] - W * Matrix.vecMulVec ![0, 1] ![0, 1] =
      Matrix.diagonal ![2 * t, -t] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨(congrArg (fun M ↦ HasGradientAt gramCenter M W) hgc_eq).mp hc_raw,
    (congrArg (fun M ↦ HasGradientAt (gramHalfSpread ε) M W) hgd_eq).mp hd_raw⟩


private theorem chebyshev_T_three_eq :
    Polynomial.Chebyshev.T ℝ (3 : ℤ) =
      Polynomial.C 4 * Polynomial.X ^ 3 - Polynomial.C 3 * Polynomial.X := by
  have h2 := Polynomial.Chebyshev.T_add_two ℝ 0; have h3 := Polynomial.Chebyshev.T_add_two ℝ 1
  norm_num at h2 h3; rw [h3, h2]; simp only [Polynomial.C_ofNat]; ring

private theorem chebyshev_T_three_deriv_eq :
    (Polynomial.Chebyshev.T ℝ (3 : ℤ)).derivative =
      Polynomial.C 12 * Polynomial.X ^ 2 - Polynomial.C 3 := by
  rw [chebyshev_T_three_eq]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
    Polynomial.derivative_X, mul_one]
  rw [← mul_assoc, ← Polynomial.C_mul]; norm_num

private theorem chebyshev_T_four_eq :
    Polynomial.Chebyshev.T ℝ (4 : ℤ) =
      Polynomial.C 8 * Polynomial.X ^ 4 - Polynomial.C 8 * Polynomial.X ^ 2 + 1 := by
  have h4 := Polynomial.Chebyshev.T_add_two ℝ 2; norm_num at h4
  rw [h4, chebyshev_T_three_eq, Polynomial.Chebyshev.T_two]; simp only [Polynomial.C_ofNat]; ring

private theorem chebyshev_T_four_deriv_eq :
    (Polynomial.Chebyshev.T ℝ (4 : ℤ)).derivative =
      Polynomial.C 32 * Polynomial.X ^ 3 - Polynomial.C 16 * Polynomial.X := by
  rw [chebyshev_T_four_eq]
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
    Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_one, mul_one,
    add_zero]
  rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]; norm_num

private theorem aeval_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) (p : ℝ[X]) :
    Polynomial.aeval (Matrix.diagonal d) p = Matrix.diagonal (fun i ↦ p.eval (d i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq]; ext i j; by_cases hij : i = j <;> simp [hij]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, ← Algebra.smul_def, Matrix.diagonal_pow,
      ← Matrix.diagonal_smul, Polynomial.eval_monomial, Pi.smul_def, Pi.pow_apply, smul_eq_mul]

private theorem abs_entry_le_frobenius_norm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ ‖A‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_sq (abs_nonneg (A i j)), Real.sqrt_eq_rpow]
  refine Real.rpow_le_rpow (sq_nonneg _) ?_ (by norm_num)
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  exact (Finset.single_le_sum (fun s _ ↦ sq_nonneg (A i s)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ sq_nonneg (A r s))
      (Finset.mem_univ i))


private def witnessEigenvalues (n : ℕ) (i : Fin n) : ℝ :=
  if i.1 = 0 then 3 / 2
  else if i.1 = n - 1 then 1 / 2
  else 5 / 4 + ((n - 1 - i.1 : ℕ) : ℝ) / (8 * (n : ℝ))

private theorem witnessEigenvalues_zero {n : ℕ} (i : Fin n) (hi : i.1 = 0) :
    witnessEigenvalues n i = 3 / 2 := by
  simp [witnessEigenvalues, hi]

private theorem witnessEigenvalues_last {n : ℕ} (hn : 4 ≤ n) (i : Fin n) (hi : i.1 = n - 1) :
    witnessEigenvalues n i = 1 / 2 := by
  have hn0 : n - 1 ≠ 0 := by omega
  simp [witnessEigenvalues, hi, hn0]

private theorem witnessEigenvalues_mid_bounds {n : ℕ} (hn : 4 ≤ n) (i : Fin n)
    (hi0 : i.1 ≠ 0) (hilast : i.1 ≠ n - 1) :
    witnessEigenvalues n i = 5 / 4 + ((n - 1 - i.1 : ℕ) : ℝ) / (8 * (n : ℝ)) ∧
      5 / 4 ≤ witnessEigenvalues n i ∧ witnessEigenvalues n i ≤ 11 / 8 := by
  have heq : witnessEigenvalues n i = 5 / 4 + ((n - 1 - i.1 : ℕ) : ℝ) / (8 * (n : ℝ)) := by
    simp [witnessEigenvalues, hi0, hilast]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hle_n : ((n - 1 - i.1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 - i.1 ≤ n)
  have hdiv_nonneg : 0 ≤ ((n - 1 - i.1 : ℕ) : ℝ) / (8 * (n : ℝ)) := by positivity
  have hdiv_le : ((n - 1 - i.1 : ℕ) : ℝ) / (8 * (n : ℝ)) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨heq, ?_, ?_⟩ <;> linarith

private theorem witnessEigenvalues_strictAnti {n : ℕ} (hn : 4 ≤ n) :
    StrictAnti (witnessEigenvalues n) := by
  intro i j hij
  change i.1 < j.1 at hij
  by_cases hi0 : i.1 = 0
  · rw [witnessEigenvalues_zero i hi0]
    by_cases hjlast : j.1 = n - 1
    · rw [witnessEigenvalues_last hn j hjlast]; norm_num
    · have hj0 : j.1 ≠ 0 := by omega
      linarith [(witnessEigenvalues_mid_bounds hn j hj0 hjlast).2.2]
  · have hilast : i.1 ≠ n - 1 := by omega
    obtain ⟨hieq, hilo, _⟩ := witnessEigenvalues_mid_bounds hn i hi0 hilast
    by_cases hjlast : j.1 = n - 1
    · rw [witnessEigenvalues_last hn j hjlast]; linarith
    · have hj0 : j.1 ≠ 0 := by omega
      obtain ⟨hjeq, _, _⟩ := witnessEigenvalues_mid_bounds hn j hj0 hjlast
      rw [hieq, hjeq]
      have hnat : n - 1 - j.1 < n - 1 - i.1 := by omega
      have hcast : ((n - 1 - j.1 : ℕ) : ℝ) < ((n - 1 - i.1 : ℕ) : ℝ) := Nat.cast_lt.mpr hnat
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      linarith [div_lt_div_of_pos_right hcast (by positivity : (0 : ℝ) < 8 * (n : ℝ))]

private theorem witnessEigenvalues_pos {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    0 < witnessEigenvalues n i := by
  by_cases hi0 : i.1 = 0
  · rw [witnessEigenvalues_zero i hi0]; norm_num
  · by_cases hilast : i.1 = n - 1
    · rw [witnessEigenvalues_last hn i hilast]; norm_num
    · linarith [(witnessEigenvalues_mid_bounds hn i hi0 hilast).2.1]

/-! ### Non-Vacuity Witnesses -/

/-- **Non-Vacuity Witness (Appendix B.1 Lemma)**: explicit
$2 \times 2$ witness $W = \mathrm{diag}(2, 1)$, $\epsilon = 1/4$ jointly satisfying simplicity of
extremal Gram eigenvalues, unit singular vector pairs, the rank-one `HasGradientAt` formula, and
the squared Frobenius norm identity for $\nabla_W \rho_{\mathrm{cond}}(W)$. -/
theorem condProxy_simple_witness_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    W.spectralNorm = 2 ∧
      W.minSingularValue = 1 ∧
      IsSimpleGramEigenvalue W ⟨0, by decide⟩ ∧
      IsSimpleGramEigenvalue W ⟨1, by decide⟩ ∧
      IsSingularVectorPair W W.spectralNorm ![1, 0] ![1, 0] ∧
      IsSingularVectorPair W W.minSingularValue ![0, 1] ![0, 1] ∧
      HasGradientAt (condProxy (1 / 4 : ℝ)) (Matrix.diagonal ![1 / 2, -(4 / 5)]) W ∧
      ‖gradient (condProxy (1 / 4 : ℝ)) W‖ ^ 2 = 1 / 4 + (1 / (1 + 1 / 4)) ^ 2 := by
  intro W
  have hmax : W.spectralNorm = 2 :=
    spectralNorm_diagonal_fin_two 2 1 (by norm_num) (by norm_num) (by norm_num)
  have hmin : W.minSingularValue = 1 :=
    minSingularValue_diagonal_fin_two 2 1 (by norm_num) (by norm_num) (by norm_num)
  have heig := gram_eigen_diagonal_fin_two 2 1 (by norm_num) (by norm_num) (by norm_num)
  have hlt : gramMinEigenvalue W < gramMaxEigenvalue W := by
    rw [heig.1, heig.2]; norm_num
  have hs0 : IsSimpleGramEigenvalue W ⟨0, by decide⟩ := isSimpleGramEigenvalue_zero_fin_two hlt
  have hs1 : IsSimpleGramEigenvalue W ⟨1, by decide⟩ := isSimpleGramEigenvalue_one_fin_two hlt
  have hpmax : IsSingularVectorPair W W.spectralNorm ![1, 0] ![1, 0] := by
    rw [isSingularVectorPair_def, hmax]
    refine ⟨by norm_num [dotProduct, Fin.sum_univ_two],
      by norm_num [dotProduct, Fin.sum_univ_two], ?_, ?_⟩
    · ext i; fin_cases i <;> simp [W, Matrix.mulVec_diagonal]
    · ext i; fin_cases i <;> simp [W, Matrix.diagonal_transpose, Matrix.mulVec_diagonal]
  have hpmin : IsSingularVectorPair W W.minSingularValue ![0, 1] ![0, 1] := by
    rw [isSingularVectorPair_def, hmin]
    refine ⟨by norm_num [dotProduct, Fin.sum_univ_two],
      by norm_num [dotProduct, Fin.sum_univ_two], ?_, ?_⟩
    · ext i; fin_cases i <;> simp [W, Matrix.mulVec_diagonal]
    · ext i; fin_cases i <;> simp [W, Matrix.diagonal_transpose, Matrix.mulVec_diagonal]
  have hgrad := hasGradientAt_condProxy_of_simple (by norm_num : (0 : ℝ) < 1 / 4)
    (by rw [hmax]; norm_num) hs0 hs1 hpmax hpmin
  have hmat : W.spectralNorm⁻¹ • Matrix.vecMulVec (![1, 0] : Fin 2 → ℝ) ![1, 0] -
      (W.minSingularValue / (W.minSingularValue ^ 2 + (1 / 4 : ℝ))) •
        Matrix.vecMulVec (![0, 1] : Fin 2 → ℝ) ![0, 1] =
      Matrix.diagonal ![1 / 2, -(4 / 5)] := by
    rw [hmax, hmin]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [smul_eq_mul]
    norm_num
  have hgrad' : HasGradientAt (condProxy (1 / 4 : ℝ)) (Matrix.diagonal ![1 / 2, -(4 / 5)]) W := by
    rw [← hmat]; exact hgrad
  have hsq := norm_sq_gradient_condProxy_eq_of_simple (by decide : 2 ≤ Fintype.card (Fin 2))
    (by norm_num : (0 : ℝ) < 1 / 4) hs0 hs1
  rw [hmax, hmin] at hsq
  refine ⟨hmax, hmin, hs0, hs1, hpmax, hpmin, hgrad', ?_⟩
  rw [hsq]
  norm_num

private def flowF (y : ℝ) : ℝ := y ^ 2 / 2 + Real.log y
private def flowA (t : ℝ) : ℝ := Real.sqrt (9 - 2 * t)
private def flowB (t : ℝ) : ℝ := Function.invFunOn flowF (Set.Icc (1 / 2) 2) (1 / 2 + t)
private def flowW (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![flowA t, flowB t]

private theorem flowF_strictMonoOn : StrictMonoOn flowF (Set.Ioi 0) := fun x hx y hy hxy ↦
  add_lt_add (by nlinarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy]) (Real.log_lt_log hx hxy)

private theorem flowB_mem_and_eq {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 4 : ℝ) (5 / 4)) :
    flowB t ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ flowF (flowB t) = 1 / 2 + t := by
  have h1 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlo : flowF (1 / 2) < 1 / 4 := by rw [flowF, one_div, Real.log_inv]; linarith
  have hhi : (7 / 4 : ℝ) < flowF 2 := by
    rw [flowF]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hcont : ContinuousOn flowF (Set.Icc (1 / 2) 2) :=
    ((continuous_pow 2).div_const 2).continuousOn.add
      (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt (lt_of_lt_of_le (by norm_num) hx.1))
  have hex : ∃ a ∈ Set.Icc (1 / 2 : ℝ) 2, flowF a = 1 / 2 + t :=
    intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 2) hcont
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmem := Function.invFunOn_mem hex
  have heq : flowF (flowB t) = 1 / 2 + t := Function.invFunOn_eq hex
  refine ⟨⟨lt_of_le_of_ne hmem.1 fun h ↦ ?_, lt_of_le_of_ne hmem.2 fun h ↦ ?_⟩, heq⟩
  · rw [← h] at heq; linarith [ht.1]
  · rw [h] at heq; linarith [ht.2]

private theorem flowB_continuousAt {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 4 : ℝ) (5 / 4)) :
    ContinuousAt flowB t := by
  obtain ⟨hmem, heq⟩ := flowB_mem_and_eq ht
  have hnhds : ∀ᶠ s in 𝓝 t, s ∈ Set.Ioo (-1 / 4 : ℝ) (5 / 4) := isOpen_Ioo.mem_nhds ht
  rw [ContinuousAt, tendsto_order]
  refine ⟨fun a ha_lt ↦ ?_, fun b hb_lt ↦ ?_⟩
  · rcases lt_or_ge a (1 / 2) with ha_half | ha_half
    · exact hnhds.mono fun s hs ↦ ha_half.trans (flowB_mem_and_eq hs).1.1
    · have hfa : flowF a < 1 / 2 + t := by
        rw [← heq]; exact flowF_strictMonoOn (Set.mem_Ioi.mpr (by linarith))
          (Set.mem_Ioi.mpr (by linarith [hmem.1])) ha_lt
      refine (hnhds.and ((continuousAt_const.add continuousAt_id).preimage_mem_nhds
        (Ioi_mem_nhds hfa))).mono fun s ⟨hs, hfs⟩ ↦ not_le.mp fun hle ↦
          (hfs : flowF a < 1 / 2 + s).not_ge ((flowB_mem_and_eq hs).2.symm.trans_le
            (flowF_strictMonoOn.monotoneOn
              (Set.mem_Ioi.mpr (by linarith [(flowB_mem_and_eq hs).1.1]))
              (Set.mem_Ioi.mpr (by linarith)) hle))
  · rcases le_or_gt 2 b with hb2 | hb2
    · exact hnhds.mono fun s hs ↦ (flowB_mem_and_eq hs).1.2.trans_le hb2
    · have hfb : 1 / 2 + t < flowF b := by
        rw [← heq]; exact flowF_strictMonoOn (Set.mem_Ioi.mpr (by linarith [hmem.1]))
          (Set.mem_Ioi.mpr (by linarith [hmem.1])) hb_lt
      refine (hnhds.and ((continuousAt_const.add continuousAt_id).preimage_mem_nhds
        (Iio_mem_nhds hfb))).mono fun s ⟨hs, hfs⟩ ↦ not_le.mp fun hle ↦
          (hfs : 1 / 2 + s < flowF b).not_ge ((flowF_strictMonoOn.monotoneOn
            (Set.mem_Ioi.mpr (by linarith [hmem.1]))
            (Set.mem_Ioi.mpr (by linarith [(flowB_mem_and_eq hs).1.1])) hle).trans_eq
              (flowB_mem_and_eq hs).2)

private theorem flowB_hasDerivAt {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 4 : ℝ) (5 / 4)) :
    HasDerivAt flowB (flowB t / (flowB t ^ 2 + 1)) t := by
  have hy_pos : 0 < flowB t := lt_trans (by norm_num) (flowB_mem_and_eq ht).1.1
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (flowB t) (flowB t) := by
    refine ((hasDerivAt_pow 2 (flowB t)).div_const 2).congr_deriv ?_; norm_num
  have hF : HasDerivAt flowF (flowB t + (flowB t)⁻¹) (flowB t) :=
    hsq.add (Real.hasDerivAt_log hy_pos.ne')
  have hd := HasDerivAt.of_comp_left (flowB_continuousAt ht) hF
    (by simpa using (hasDerivAt_id t).const_add (1 / 2 : ℝ))
    (by positivity : flowB t + (flowB t)⁻¹ ≠ 0)
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ (flowB_mem_and_eq hs).2)
  convert hd using 1; field_simp [hy_pos.ne']

private theorem flowB_Icc_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ flowB t ∧ flowB t < 2 := by
  obtain ⟨hmem, heq⟩ := flowB_mem_and_eq (⟨by linarith [ht.1], by linarith [ht.2]⟩ :
    t ∈ Set.Ioo (-1 / 4 : ℝ) (5 / 4))
  refine ⟨not_lt.mp fun hlt ↦ (flowF_strictMonoOn
    (Set.mem_Ioi.mpr (lt_trans (by norm_num) hmem.1))
    (Set.mem_Ioi.mpr (by norm_num)) hlt).not_ge
      (by rw [heq, flowF, Real.log_one]; linarith [ht.1]), hmem.2⟩

private theorem condProxy_gradient_diag_fin_two {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    IsSimpleGramEigenvalue (Matrix.diagonal ![a, b]) ⟨0, by decide⟩ ∧
      IsSimpleGramEigenvalue (Matrix.diagonal ![a, b]) ⟨1, by decide⟩ ∧
      HasGradientAt (condProxy 1) (Matrix.diagonal ![1 / a, -(b / (b ^ 2 + 1))])
        (Matrix.diagonal ![a, b]) := by
  have ha : 0 < a := hb.trans hba
  have hmax := spectralNorm_diagonal_fin_two a b ha.le hb.le hba.le
  have hmin := minSingularValue_diagonal_fin_two a b ha.le hb.le hba.le
  have heig := gram_eigen_diagonal_fin_two a b ha.le hb.le hba.le
  have hlt : gramMinEigenvalue (Matrix.diagonal ![a, b]) <
      gramMaxEigenvalue (Matrix.diagonal ![a, b]) := by rw [heig.1, heig.2]; nlinarith
  have hs0 := isSimpleGramEigenvalue_zero_fin_two hlt
  have hs1 := isSimpleGramEigenvalue_one_fin_two hlt
  have hp1 : IsSingularVectorPair (Matrix.diagonal ![a, b])
      (Matrix.diagonal ![a, b]).spectralNorm ![1, 0] ![1, 0] := by
    rw [isSingularVectorPair_def, hmax]
    exact ⟨by norm_num [dotProduct, Fin.sum_univ_two], by norm_num [dotProduct, Fin.sum_univ_two],
      by ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal],
      by ext i; fin_cases i <;> simp [Matrix.diagonal_transpose, Matrix.mulVec_diagonal]⟩
  have hp2 : IsSingularVectorPair (Matrix.diagonal ![a, b])
      (Matrix.diagonal ![a, b]).minSingularValue ![0, 1] ![0, 1] := by
    rw [isSingularVectorPair_def, hmin]
    exact ⟨by norm_num [dotProduct, Fin.sum_univ_two], by norm_num [dotProduct, Fin.sum_univ_two],
      by ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal],
      by ext i; fin_cases i <;> simp [Matrix.diagonal_transpose, Matrix.mulVec_diagonal]⟩
  have hmat : (Matrix.diagonal ![a, b]).spectralNorm⁻¹ •
        Matrix.vecMulVec (![1, 0] : Fin 2 → ℝ) ![1, 0] -
      ((Matrix.diagonal ![a, b]).minSingularValue /
        ((Matrix.diagonal ![a, b]).minSingularValue ^ 2 + 1)) •
          Matrix.vecMulVec (![0, 1] : Fin 2 → ℝ) ![0, 1] =
      Matrix.diagonal ![1 / a, -(b / (b ^ 2 + 1))] := by
    rw [hmax, hmin]; ext i j; fin_cases i <;> fin_cases j <;> simp [smul_eq_mul, one_div]
  refine ⟨hs0, hs1, ?_⟩; rw [← hmat]
  exact hasGradientAt_condProxy_of_simple zero_lt_one (by rw [hmax]; exact ha) hs0 hs1 hp1 hp2

private theorem pinvL2CondNumber_diagonal_fin_two (a b : ℝ) (hb : 0 < b) (hba : b ≤ a) :
    Matrix.pinvL2CondNumber (Matrix.diagonal ![a, b]) = a / b := by
  have hmin := minSingularValue_diagonal_fin_two a b (hb.le.trans hba) hb.le hba
  rw [pinvL2CondNumber_eq_spectralNorm_div_minSingularValue (by rw [hmin]; exact hb),
    spectralNorm_diagonal_fin_two a b (hb.le.trans hba) hb.le hba, hmin]

/-- **Non-Vacuity Witness (Theorem 1 & Corollary 2)**: explicit diagonal gradient-flow trajectory
$W(t) = \mathrm{diag}(\sqrt{9-2t}, b(t))$ on $[0, 1]$ with $\epsilon = \eta = 1$, where
$\frac{1}{2}b(t)^2 + \log b(t) = \frac{1}{2} + t$ ($b(t) \in [1, 2)$), witnessing Theorem 1 and
Corollary 2 (`log_pinvL2CondNumber_gradientFlow_le` for `Matrix.pinvL2CondNumber`). -/
theorem condProxy_gradientFlow_witness_fin_two :
    ∃ W : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 < (W t).minSingularValue ∧
          IsSimpleGramEigenvalue (W t) ⟨0, by decide⟩ ∧
          IsSimpleGramEigenvalue (W t) ⟨1, by decide⟩ ∧
          HasGradientAt (condProxy 1) (gradient (condProxy 1) (W t)) (W t) ∧
          HasDerivAt W (-1 • gradient (condProxy 1) (W t)) t) ∧
        IsIntegralCurveOn W (fun _ X ↦ -gradient (condProxy 1) X) (Set.Icc 0 1) ∧
        StrictAntiOn (condProxy 1 ∘ W) (Set.Icc 0 1) ∧
        condProxy 1 (W 1) < condProxy 1 (W 0) ∧
        Real.log (W 1).pinvL2CondNumber < Real.log (W 0).pinvL2CondNumber ∧
        Real.log (W 1).pinvL2CondNumber ≤
          Real.log (W 0).pinvL2CondNumber +
            (1 / 2 : ℝ) * Real.log (1 + 1 / (W 1).minSingularValue ^ 2) := by
  have hsqrt7_gt2 : (2 : ℝ) < Real.sqrt 7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < (flowW t).minSingularValue ∧ IsSimpleGramEigenvalue (flowW t) ⟨0, by decide⟩ ∧
        IsSimpleGramEigenvalue (flowW t) ⟨1, by decide⟩ ∧
        HasGradientAt (condProxy 1) (gradient (condProxy 1) (flowW t)) (flowW t) ∧
        HasDerivAt flowW (-1 • gradient (condProxy 1) (flowW t)) t := by
    intro t ht
    obtain ⟨hb1, hb2⟩ := flowB_Icc_bounds ht
    have ha_ge : Real.sqrt 7 ≤ flowA t := Real.sqrt_le_sqrt (by linarith [ht.2])
    have ha_pos : 0 < flowA t := by linarith
    have hb_pos : 0 < flowB t := by linarith
    have hmin : (flowW t).minSingularValue = flowB t :=
      minSingularValue_diagonal_fin_two _ _ ha_pos.le hb_pos.le (by linarith)
    obtain ⟨hs0, hs1, hgrad_diag⟩ :=
      condProxy_gradient_diag_fin_two (a := flowA t) hb_pos (by linarith)
    have hgrad_eq : gradient (condProxy 1) (flowW t) =
        Matrix.diagonal ![1 / flowA t, -(flowB t / (flowB t ^ 2 + 1))] := hgrad_diag.gradient
    have hA_deriv : HasDerivAt flowA (-(1 / flowA t)) t := by
      refine ((((hasDerivAt_id t).const_mul 2).const_sub (9 : ℝ)).sqrt
        (by linarith [ht.2] : 9 - 2 * t ≠ 0)).congr_deriv ?_
      dsimp only [flowA, id]; field_simp [show Real.sqrt (9 - 2 * t) ≠ 0 from ha_pos.ne']
    have hW_eq : flowW = (fun s ↦ flowA s • Matrix.diagonal (![1, 0] : Fin 2 → ℝ)) +
        (fun s ↦ flowB s • Matrix.diagonal (![0, 1] : Fin 2 → ℝ)) := by
      funext s; ext i j; fin_cases i <;> fin_cases j <;> simp [flowW]
    have hflow_raw := (hA_deriv.smul_const (Matrix.diagonal (![1, 0] : Fin 2 → ℝ))).add
      ((flowB_hasDerivAt ⟨by linarith [ht.1], by linarith [ht.2]⟩).smul_const
        (Matrix.diagonal (![0, 1] : Fin 2 → ℝ)))
    have hrhs : (-(1 / flowA t)) • Matrix.diagonal (![1, 0] : Fin 2 → ℝ) +
        (flowB t / (flowB t ^ 2 + 1)) • Matrix.diagonal (![0, 1] : Fin 2 → ℝ) =
        -1 • gradient (condProxy 1) (flowW t) := by
      rw [hgrad_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [smul_eq_mul]
    rw [← hW_eq, hrhs] at hflow_raw
    exact ⟨by rw [hmin]; exact hb_pos, hs0, hs1, by rwa [hgrad_eq], hflow_raw⟩
  have hcurve : IsIntegralCurveOn flowW (fun _ X ↦ -gradient (condProxy 1) X) (Set.Icc 0 1) :=
    fun t ht ↦ by simpa only [neg_one_smul] using (hpoint t ht).2.2.2.2.hasDerivWithinAt
  have hflow_eta : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt flowW (-(1 : ℝ) • gradient (condProxy 1) (flowW t)) t := fun t ht ↦ by
    simpa only [neg_one_smul, neg_smul, one_smul] using (hpoint t ht).2.2.2.2
  have hcont : ContinuousOn (fun s ↦ condProxy 1 (flowW s)) (Set.Icc 0 1) := fun t ht ↦
    (hasDerivAt_condProxy_along_gradientFlow (η := (1 : ℝ)) (hpoint t ht).2.2.2.1
      (hflow_eta t ht)).continuousAt.continuousWithinAt
  have hstrict : StrictAntiOn (condProxy 1 ∘ flowW) (Set.Icc 0 1) :=
    condProxy_strictAntiOn_of_isIntegralCurveOn_of_simple (by decide : 2 ≤ Fintype.card (Fin 2))
      zero_lt_one hcurve (convex_Icc 0 1)
      (fun t ht ↦ differentiableAt_condProxy_of_simple zero_lt_one
        ((hpoint t ht).1.trans_le (minSingularValue_le_spectralNorm _))
        (hpoint t ht).2.1 (hpoint t ht).2.2.1)
      (fun t ht ↦ (hpoint t (interior_subset ht)).2.1)
      (fun t ht ↦ (hpoint t (interior_subset ht)).2.2.1)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hstrict_gf := condProxy_strictAntiOn_along_gradientFlow (η := (1 : ℝ)) zero_lt_one hcont
    (fun t ht ↦ (hpoint t (Set.Ioo_subset_Icc_self ht)).2.2.2.1)
    (fun t ht ↦ hflow_eta t (Set.Ioo_subset_Icc_self ht))
    (fun t ht ↦ gradient_condProxy_ne_zero_of_simple' (by decide : 2 ≤ Fintype.card (Fin 2))
      zero_lt_one (hpoint t (Set.Ioo_subset_Icc_self ht)).2.1
      (hpoint t (Set.Ioo_subset_Icc_self ht)).2.2.1)
  have hcor2 := log_pinvL2CondNumber_gradientFlow_le (η := (1 : ℝ)) zero_lt_one zero_le_one hcont
    (fun t ht ↦ (hpoint t (Set.Ioo_subset_Icc_self ht)).2.2.2.1)
    (fun t ht ↦ hflow_eta t (Set.Ioo_subset_Icc_self ht))
    h0_mem h1_mem zero_le_one (hpoint 0 h0_mem).1 (hpoint 1 h1_mem).1
  have hb0 : flowB 0 = 1 := by
    obtain ⟨hmem, heq⟩ := flowB_mem_and_eq
      (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Ioo (-1 / 4) (5 / 4))
    exact flowF_strictMonoOn.injOn (Set.mem_Ioi.mpr (lt_trans (by norm_num) hmem.1))
      (Set.mem_Ioi.mpr (by norm_num)) (by rw [heq, flowF, Real.log_one]; norm_num)
  have ha0 : flowA 0 = 3 := by
    simp only [flowA, mul_zero, sub_zero]
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ha1 : flowA 1 = Real.sqrt 7 := by simp [flowA]; norm_num
  have hk0 : (flowW 0).pinvL2CondNumber = 3 := by
    rw [flowW, pinvL2CondNumber_diagonal_fin_two _ _ (by rw [hb0]; norm_num)
      (by rw [ha0, hb0]; norm_num), ha0, hb0, div_one]
  have hk1_lt : (flowW 1).pinvL2CondNumber < 3 := by
    rw [flowW, pinvL2CondNumber_diagonal_fin_two _ _ (by linarith [(flowB_Icc_bounds h1_mem).1])
      (by rw [ha1]; linarith [(flowB_Icc_bounds h1_mem).2]), ha1,
      div_lt_iff₀ (by linarith [(flowB_Icc_bounds h1_mem).1])]
    have hsqrt7_lt3 : Real.sqrt 7 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith [(flowB_Icc_bounds h1_mem).1]
  have hlog_lt : Real.log (flowW 1).pinvL2CondNumber < Real.log (flowW 0).pinvL2CondNumber := by
    rw [hk0]
    exact Real.log_lt_log (pinvL2CondNumber_pos_of_minSingularValue_pos (hpoint 1 h1_mem).1)
      hk1_lt
  exact ⟨flowW, hpoint, hcurve, hstrict, hstrict_gf h0_mem h1_mem zero_lt_one, hlog_lt, hcor2⟩

/-- **Non-Vacuity Witness (Lemma 3)**: explicit $2 \times 2$ witness
$W = \mathrm{diag}(2, 1)$, $\epsilon = 1/4$, $\theta = 3/4$, $\beta = 1$, $K = 4$ jointly
satisfying the spectral-spread assumption, edge-dominance $2 \epsilon < \theta \|W\|_2^2$, simple
extremal Gram eigenvalues, and the $O(K / \|W\|_2)$ full moment-gradient bound. -/
theorem momentProxy_spread_witness_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    0 < W.spectralNorm ∧
      (3 / 4 : ℝ) * gramMaxEigenvalue W ≤ gramMaxEigenvalue W - gramMinEigenvalue W ∧
      2 * (1 / 4 : ℝ) < (3 / 4 : ℝ) * W.spectralNorm ^ 2 ∧
      IsSimpleGramEigenvalue W ⟨0, by decide⟩ ∧
      IsSimpleGramEigenvalue W ⟨1, by decide⟩ ∧
      ‖gradient (momentProxy (1 / 4 : ℝ) 1 4) W‖ ≤
        fullMomentGradSpreadConst (Fin 2) (3 / 4 : ℝ) 1 4 * 4 / W.spectralNorm := by
  intro W
  have hmax : W.spectralNorm = 2 :=
    spectralNorm_diagonal_fin_two 2 1 (by norm_num) (by norm_num) (by norm_num)
  have heig := gram_eigen_diagonal_fin_two 2 1 (by norm_num) (by norm_num) (by norm_num)
  have hW_pos : 0 < W.spectralNorm := by rw [hmax]; norm_num
  have hspread : (3 / 4 : ℝ) * gramMaxEigenvalue W ≤ gramMaxEigenvalue W - gramMinEigenvalue W := by
    rw [heig.1, heig.2]; norm_num
  have hε_lt : 2 * (1 / 4 : ℝ) < (3 / 4 : ℝ) * W.spectralNorm ^ 2 := by rw [hmax]; norm_num
  have hlt : gramMinEigenvalue W < gramMaxEigenvalue W := by rw [heig.1, heig.2]; norm_num
  have hs0 := isSimpleGramEigenvalue_zero_fin_two hlt
  have hs1 := isSimpleGramEigenvalue_one_fin_two hlt
  exact ⟨hW_pos, hspread, hε_lt, hs0, hs1,
    frobenius_norm_gradient_momentProxy_le_of_spread_of_eps_lt
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 3 / 4) 1 4 hW_pos hspread hε_lt
      hs0 hs1⟩

/-! ### Source Clarification Counterexamples (Notes 3a and 3b) -/

/-- **Note 3a (`main.tex` lines 119 and 440, single-moment exact family,
`Papers/arxiv_2510_21772/README.md`)**: along the spread-regime family $W(t) = \mathrm{diag}(2t, t)$
($t > 0$, $\theta = 3/4$) with $0 < \epsilon < \frac{3}{2} t^2$, the $(\nabla_W c, \nabla_W d)$
normalization remainder in $\nabla_W s_3(W(t))$ has exact Frobenius norm
$\frac{6\sqrt{5}}{t} = \frac{12\sqrt{5}}{\|W(t)\|_2} = \Theta(\|W(t)\|_2^{-1})$, rather than
$\mathcal{O}(\|W\|_2^{-3})$. -/
theorem counterexample_momentGrad_center_spread_scaling_fin_two (t ε : ℝ) (ht : 0 < t)
    (hε : 0 < ε) (hε_lt : ε < 3 * t ^ 2 / 2) :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2 * t, t]
    let g_c : Matrix (Fin 2) (Fin 2) ℝ := W
    let g_d : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2 * t, -t]
    W.spectralNorm = 2 * t ∧
      (3 / 4 : ℝ) * gramMaxEigenvalue W ≤ gramMaxEigenvalue W - gramMinEigenvalue W ∧
      IsSimpleGramEigenvalue W ⟨0, by decide⟩ ∧
      IsSimpleGramEigenvalue W ⟨1, by decide⟩ ∧
      HasGradientAt gramCenter g_c W ∧
      HasGradientAt (gramHalfSpread ε) g_d W ∧
      gradient (chebyshevMoment ε 3) W = fullChebyshevMomentGrad ε 3 W g_c g_d ∧
      chebyshevMoment ε 3 W = 0 ∧
      ‖fullChebyshevMomentGrad ε 3 W g_c g_d - dominantChebyshevMomentGrad ε 3 W‖ =
        6 * Real.sqrt 5 / t ∧
      ‖gradient (chebyshevMoment ε 3) W - dominantChebyshevMomentGrad ε 3 W‖ =
        12 * Real.sqrt 5 / W.spectralNorm := by
  intro W g_c g_d
  have hmax_spec : W.spectralNorm = 2 * t :=
    spectralNorm_diagonal_fin_two (2 * t) t (by linarith) ht.le (by linarith)
  have heig := gram_eigen_diagonal_fin_two (2 * t) t (by linarith) ht.le (by linarith)
  have hspread : (3 / 4 : ℝ) * gramMaxEigenvalue W ≤ gramMaxEigenvalue W - gramMinEigenvalue W := by
    rw [heig.1, heig.2]; nlinarith [sq_pos_of_pos ht]
  have hlt : gramMinEigenvalue W < gramMaxEigenvalue W := by
    rw [heig.1, heig.2]; nlinarith [sq_pos_of_pos ht]
  have hs0 : IsSimpleGramEigenvalue W ⟨0, by decide⟩ := isSimpleGramEigenvalue_zero_fin_two hlt
  have hs1 : IsSimpleGramEigenvalue W ⟨1, by decide⟩ := isSimpleGramEigenvalue_one_fin_two hlt
  obtain ⟨hc, hd⟩ := hasGradientAt_center_spread_diagonal_fin_two ht hε_lt
  have hgrad_eq : gradient (chebyshevMoment ε 3) W = fullChebyshevMomentGrad ε 3 W g_c g_d :=
    gradient_chebyshevMoment_of_center_spread hε 3 hc hd
  have hc_val : gramCenter W = 5 * t ^ 2 / 2 := by
    rw [gramCenter_def, heig.1, heig.2]; ring
  have hd_val : gramHalfSpread ε W = 3 * t ^ 2 / 2 := by
    rw [gramHalfSpread_def, heig.1, heig.2]
    have hsub : ((2 * t) ^ 2 - t ^ 2) / 2 = 3 * t ^ 2 / 2 := by ring
    rw [hsub, max_eq_left hε_lt.le]
  have hGhat : normalizedGram ε W = Matrix.diagonal ![1, -1] := by
    rw [normalizedGram_def, gramMatrix_diagonal_fin_two, hc_val, hd_val]
    have h0 : 2 / (3 * t ^ 2) * ((2 * t) ^ 2 - 5 * t ^ 2 / 2) = 1 := by field_simp [ht.ne']; ring
    have h1 : 2 / (3 * t ^ 2) * (t ^ 2 - 5 * t ^ 2 / 2) = -1 := by field_simp [ht.ne']; ring
    ext i j; fin_cases i <;> fin_cases j <;> simp [smul_eq_mul, h0, h1]
  have hGhat_sq : normalizedGram ε W ^ 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hGhat, sq, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hGhat_cube : normalizedGram ε W ^ 3 = normalizedGram ε W := by
    rw [pow_succ, hGhat_sq, one_mul]
  have hcast3 : ((3 : ℕ) : ℤ) = 3 := rfl
  have hmom : chebyshevMoment ε 3 W = 0 := by
    rw [chebyshevMoment_def, hcast3, chebyshev_T_three_eq, map_sub, map_mul, map_mul, aeval_C,
      aeval_C, map_pow, aeval_X, hGhat_cube, hGhat, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    have htr : ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![1, -1] -
        (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![1, -1]).trace = 0 := by
      simp [Matrix.trace, Fin.sum_univ_two]
    rw [htr, mul_zero]
  have hderiv_aeval :
      Polynomial.aeval (normalizedGram ε W) (Polynomial.Chebyshev.T ℝ (3 : ℤ)).derivative =
        (9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [chebyshev_T_three_deriv_eq, map_sub, map_mul, aeval_C, aeval_C, map_pow, aeval_X, hGhat_sq,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have htr1 :
      (Polynomial.aeval (normalizedGram ε W)
        (Polynomial.Chebyshev.T ℝ ((3 : ℕ) : ℤ)).derivative).trace = 18 := by
    rw [hcast3, hderiv_aeval, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have htr2 : (Polynomial.aeval (normalizedGram ε W)
      (Polynomial.Chebyshev.T ℝ ((3 : ℕ) : ℤ)).derivative * normalizedGram ε W).trace = 0 := by
    rw [hcast3, hderiv_aeval, Matrix.smul_mul, one_mul, Matrix.trace_smul, hGhat]
    simp [Matrix.trace, Fin.sum_univ_two]
  have hdiff : fullChebyshevMomentGrad ε 3 W g_c g_d - dominantChebyshevMomentGrad ε 3 W =
      Matrix.diagonal ![-(12 / t), -(6 / t)] := by
    rw [fullChebyshevMomentGrad_def, htr1, htr2, hd_val, Fintype.card_fin]
    have hcoeff : (18 : ℝ) / (((2 : ℕ) : ℝ) * (3 * t ^ 2 / 2)) = 6 / t ^ 2 := by
      norm_num; field_simp [ht.ne']; ring
    rw [hcoeff, zero_div, zero_smul, sub_zero, sub_sub_cancel_left]
    have h0 : -(6 / t ^ 2 * (2 * t)) = -(12 / t) := by field_simp [ht.ne']; ring
    have h1 : -(6 / t ^ 2 * t) = -(6 / t) := by field_simp [ht.ne']
    ext i j; fin_cases i <;> fin_cases j <;> simp [g_c, W, Matrix.smul_apply, smul_eq_mul, h0, h1]
  have hnorm_diff : ‖fullChebyshevMomentGrad ε 3 W g_c g_d - dominantChebyshevMomentGrad ε 3 W‖ =
      6 * Real.sqrt 5 / t := by
    rw [hdiff, frobenius_norm_diagonal_fin_two]
    have hsq : (-(12 / t)) ^ 2 + (-(6 / t)) ^ 2 = (6 / t) ^ 2 * 5 := by
      field_simp [ht.ne']; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  have hnorm_spec : ‖gradient (chebyshevMoment ε 3) W - dominantChebyshevMomentGrad ε 3 W‖ =
      12 * Real.sqrt 5 / W.spectralNorm := by
    rw [hgrad_eq, hnorm_diff, hmax_spec]
    field_simp [ht.ne']; ring
  exact ⟨hmax_spec, hspread, hs0, hs1, hc, hd, hgrad_eq, hmom, hnorm_diff, hnorm_spec⟩

/-- **Note 3a (`main.tex` lines 119 and 440, single-moment asymptotic negation,
`Papers/arxiv_2510_21772/README.md`)**: for every $\epsilon > 0$, the $(\nabla_W c, \nabla_W d)$
remainder $\nabla_W s_3(W) - \nabla_W^{\mathrm{dom}} s_3(W)$ cannot satisfy any asymptotic
$\mathcal{O}(\|W\|_2^{-3})$ bound on the spread regime. -/
theorem not_exists_cubic_decay_center_spread_remainder {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ C R : ℝ, ∀ (W g_c g_d : Matrix (Fin 2) (Fin 2) ℝ),
      R ≤ W.spectralNorm →
      (3 / 4 : ℝ) * gramMaxEigenvalue W ≤ gramMaxEigenvalue W - gramMinEigenvalue W →
      IsSimpleGramEigenvalue W ⟨0, by decide⟩ →
      IsSimpleGramEigenvalue W ⟨1, by decide⟩ →
      HasGradientAt gramCenter g_c W →
      HasGradientAt (gramHalfSpread ε) g_d W →
      ‖gradient (chebyshevMoment ε 3) W - dominantChebyshevMomentGrad ε 3 W‖ ≤
        C / W.spectralNorm ^ 3 := by
  rintro ⟨C, R, hbound⟩
  set t : ℝ := max (max 1 (R / 2)) (max (Real.sqrt ε + 1) |C|)
  have ht_one : 1 ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_one
  have ht_R : R / 2 ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have ht_eps : Real.sqrt ε + 1 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have ht_C : |C| ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  have hε_lt : ε < 3 * t ^ 2 / 2 := by
    have h1 : ε < (Real.sqrt ε + 1) ^ 2 := by
      nlinarith [Real.sqrt_nonneg ε, Real.sq_sqrt hε.le]
    have h2 : (Real.sqrt ε + 1) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht_eps 2
    linarith [sq_pos_of_pos ht_pos]
  obtain ⟨hmax_spec, hspread, hs0, hs1, hc, hd, _, _, _, hnorm_spec⟩ :=
    counterexample_momentGrad_center_spread_scaling_fin_two t ε ht_pos hε hε_lt
  set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2 * t, t]
  have hle := hbound W W (Matrix.diagonal ![2 * t, -t]) (by rw [hmax_spec]; linarith)
    hspread hs0 hs1 hc hd
  rw [hnorm_spec, hmax_spec] at hle
  have hsqrt5 : 1 ≤ Real.sqrt 5 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hC_lt : C < 12 * Real.sqrt 5 * (2 * t) ^ 2 := by
    have h1 : C ≤ t := (le_abs_self C).trans ht_C
    have h2 : t ≤ t ^ 2 := le_self_pow₀ ht_one (by norm_num)
    nlinarith [sq_pos_of_pos ht_pos]
  have hcontra : C / (2 * t) ^ 3 < 12 * Real.sqrt 5 / (2 * t) := by
    rw [div_lt_div_iff₀ (pow_pos (by positivity) 3) (by positivity)]
    nlinarith [pow_pos ht_pos 2]
  linarith

/-- **Note 3a (`main.tex` lines 119 and 440, full moment-penalty exact family,
`Papers/arxiv_2510_21772/README.md`)**: along the spread-regime family $W(t) = \mathrm{diag}(2t, t)$
($t > 0$, $\theta = 3/4$) with $0 < \epsilon < \frac{3}{2} t^2$ and $(K, \beta) = (4, 0)$,
$s_3(W(t)) = 0$ and $s_4(W(t)) = 1$, so the $(\nabla_W c, \nabla_W d)$ normalization remainder in
$\nabla_W \rho_{\mathrm{moment}}(W(t))$ has exact Frobenius norm
$\frac{64\sqrt{5}}{3t} = \frac{128\sqrt{5}}{3\|W(t)\|_2} = \Theta(\|W(t)\|_2^{-1})$. -/
theorem counterexample_momentProxy_grad_center_spread_scaling_fin_two (t ε : ℝ) (ht : 0 < t)
    (hε : 0 < ε) (hε_lt : ε < 3 * t ^ 2 / 2) :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2 * t, t]
    let g_c : Matrix (Fin 2) (Fin 2) ℝ := W
    let g_d : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2 * t, -t]
    W.spectralNorm = 2 * t ∧
      (3 / 4 : ℝ) * gramMaxEigenvalue W ≤ gramMaxEigenvalue W - gramMinEigenvalue W ∧
      IsSimpleGramEigenvalue W ⟨0, by decide⟩ ∧
      IsSimpleGramEigenvalue W ⟨1, by decide⟩ ∧
      HasGradientAt gramCenter g_c W ∧
      HasGradientAt (gramHalfSpread ε) g_d W ∧
      gradient (momentProxy ε 0 4) W = fullMomentProxyGrad ε 0 4 W g_c g_d ∧
      momentProxy ε 0 4 W = 1 ∧
      ‖fullMomentProxyGrad ε 0 4 W g_c g_d - dominantMomentProxyGrad ε 0 4 W‖ =
        64 * Real.sqrt 5 / (3 * t) ∧
      ‖gradient (momentProxy ε 0 4) W - dominantMomentProxyGrad ε 0 4 W‖ =
        128 * Real.sqrt 5 / (3 * W.spectralNorm) := by
  intro W g_c g_d
  obtain ⟨hmax_spec, hspread, hs0, hs1, hc, hd, _, hmom3, _, _⟩ :=
    counterexample_momentGrad_center_spread_scaling_fin_two t ε ht hε hε_lt
  have heig := gram_eigen_diagonal_fin_two (2 * t) t (by linarith) ht.le (by linarith)
  have hgrad_eq : gradient (momentProxy ε 0 4) W = fullMomentProxyGrad ε 0 4 W g_c g_d :=
    gradient_momentProxy_of_center_spread hε 0 4 hc hd
  have hc_val : gramCenter W = 5 * t ^ 2 / 2 := by rw [gramCenter_def, heig.1, heig.2]; ring
  have hd_val : gramHalfSpread ε W = 3 * t ^ 2 / 2 := by
    rw [gramHalfSpread_def, heig.1, heig.2]
    have hsub : ((2 * t) ^ 2 - t ^ 2) / 2 = 3 * t ^ 2 / 2 := by ring
    rw [hsub, max_eq_left hε_lt.le]
  have hGhat : normalizedGram ε W = Matrix.diagonal ![1, -1] := by
    rw [normalizedGram_def, gramMatrix_diagonal_fin_two, hc_val, hd_val]
    have h0 : 2 / (3 * t ^ 2) * ((2 * t) ^ 2 - 5 * t ^ 2 / 2) = 1 := by field_simp [ht.ne']; ring
    have h1 : 2 / (3 * t ^ 2) * (t ^ 2 - 5 * t ^ 2 / 2) = -1 := by field_simp [ht.ne']; ring
    ext i j; fin_cases i <;> fin_cases j <;> simp [smul_eq_mul, h0, h1]
  have hGhat_sq : normalizedGram ε W ^ 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hGhat, sq, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hGhat_cube : normalizedGram ε W ^ 3 = normalizedGram ε W := by
    rw [pow_succ, hGhat_sq, one_mul]
  have hGhat_four : normalizedGram ε W ^ 4 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hGhat_sq, one_pow]
  have hcast4 : ((4 : ℕ) : ℤ) = 4 := rfl
  have hmom4 : chebyshevMoment ε 4 W = 1 := by
    rw [chebyshevMoment_def, hcast4, chebyshev_T_four_eq, map_add, map_sub, map_mul, map_mul,
      map_one, aeval_C, map_pow, map_pow, aeval_X, hGhat_four, hGhat_sq,
      Algebra.algebraMap_eq_smul_one]
    have htr : ((8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 -
        (8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 + 1).trace = 2 := by simp [Matrix.trace]
    rw [htr, Fintype.card_fin]; norm_num
  have hproxy : momentProxy ε 0 4 W = 1 := by
    rw [momentProxy_def, show Finset.Icc 3 4 = {3, 4} by decide, Finset.sum_pair (by decide),
      hmom3, hmom4]
    simp [momentWeight_def]
  have hderiv4_aeval :
      Polynomial.aeval (normalizedGram ε W) (Polynomial.Chebyshev.T ℝ (4 : ℤ)).derivative =
        Matrix.diagonal ![16, -16] := by
    rw [chebyshev_T_four_deriv_eq, map_sub, map_mul, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, hGhat_cube, hGhat]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal] <;> norm_num
  have htr1 :
      (Polynomial.aeval (normalizedGram ε W)
        (Polynomial.Chebyshev.T ℝ ((4 : ℕ) : ℤ)).derivative).trace = 0 := by
    rw [hcast4, hderiv4_aeval]; simp [Matrix.trace, Fin.sum_univ_two]
  have htr2 : (Polynomial.aeval (normalizedGram ε W)
      (Polynomial.Chebyshev.T ℝ ((4 : ℕ) : ℤ)).derivative * normalizedGram ε W).trace = 32 := by
    rw [hcast4, hderiv4_aeval, hGhat, Matrix.diagonal_mul_diagonal]
    simp [Matrix.trace, Fin.sum_univ_two]; norm_num
  have hdiff4 : fullChebyshevMomentGrad ε 4 W g_c g_d - dominantChebyshevMomentGrad ε 4 W =
      Matrix.diagonal ![-(64 / (3 * t)), 32 / (3 * t)] := by
    rw [fullChebyshevMomentGrad_def, htr1, htr2, hd_val, Fintype.card_fin,
      zero_div, zero_smul, sub_zero, sub_sub_cancel_left]
    have h0 : 32 / (2 * (3 * t ^ 2 / 2)) * (2 * t) = 64 / (3 * t) := by field_simp [ht.ne']; ring
    have h1 : 32 / (2 * (3 * t ^ 2 / 2)) * t = 32 / (3 * t) := by field_simp [ht.ne']
    ext i j; fin_cases i <;> fin_cases j <;> simp [g_d, Matrix.smul_apply, smul_eq_mul, h0, h1]
  have hdiff_proxy : fullMomentProxyGrad ε 0 4 W g_c g_d - dominantMomentProxyGrad ε 0 4 W =
      Matrix.diagonal ![-(128 / (3 * t)), 64 / (3 * t)] := by
    rw [fullMomentProxyGrad_def, dominantMomentProxyGrad_def,
      show Finset.Icc 3 4 = {3, 4} by decide, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide), hmom3, hmom4]
    simp only [mul_zero, zero_smul, zero_add, momentWeight_def, Nat.cast_ofNat]
    norm_num; rw [← smul_sub, hdiff4]
    have h0 : 2 * (64 / (3 * t)) = 128 / (3 * t) := by ring
    have h1 : 2 * (32 / (3 * t)) = 64 / (3 * t) := by ring
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, smul_eq_mul, h0, h1]
  have hnorm_diff : ‖fullMomentProxyGrad ε 0 4 W g_c g_d - dominantMomentProxyGrad ε 0 4 W‖ =
      64 * Real.sqrt 5 / (3 * t) := by
    rw [hdiff_proxy, frobenius_norm_diagonal_fin_two]
    have hsq : (-(128 / (3 * t))) ^ 2 + (64 / (3 * t)) ^ 2 = (64 / (3 * t)) ^ 2 * 5 := by
      field_simp [ht.ne']; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  have hnorm_spec : ‖gradient (momentProxy ε 0 4) W - dominantMomentProxyGrad ε 0 4 W‖ =
      128 * Real.sqrt 5 / (3 * W.spectralNorm) := by
    rw [hgrad_eq, hnorm_diff, hmax_spec]; field_simp [ht.ne']; ring
  exact ⟨hmax_spec, hspread, hs0, hs1, hc, hd, hgrad_eq, hproxy, hnorm_diff, hnorm_spec⟩

/-- **Note 3a (`main.tex` lines 119 and 440, full moment-penalty asymptotic negation,
`Papers/arxiv_2510_21772/README.md`)**: for every $\epsilon > 0$, the $(\nabla_W c, \nabla_W d)$
remainder $\nabla_W \rho_{\mathrm{moment}}(W) - \nabla_W^{\mathrm{dom}} \rho_{\mathrm{moment}}(W)$
cannot satisfy any asymptotic $\mathcal{O}(\|W\|_2^{-3})$ bound on the spread regime. -/
theorem not_exists_cubic_decay_momentProxy_remainder {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ C R : ℝ, ∀ (W g_c g_d : Matrix (Fin 2) (Fin 2) ℝ),
      R ≤ W.spectralNorm →
      (3 / 4 : ℝ) * gramMaxEigenvalue W ≤ gramMaxEigenvalue W - gramMinEigenvalue W →
      IsSimpleGramEigenvalue W ⟨0, by decide⟩ →
      IsSimpleGramEigenvalue W ⟨1, by decide⟩ →
      HasGradientAt gramCenter g_c W →
      HasGradientAt (gramHalfSpread ε) g_d W →
      ‖gradient (momentProxy ε 0 4) W - dominantMomentProxyGrad ε 0 4 W‖ ≤
        C / W.spectralNorm ^ 3 := by
  rintro ⟨C, R, hbound⟩
  set t : ℝ := max (max 1 (R / 2)) (max (Real.sqrt ε + 1) |C|)
  have ht_one : 1 ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_one
  have ht_R : R / 2 ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have ht_eps : Real.sqrt ε + 1 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have ht_C : |C| ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  have hε_lt : ε < 3 * t ^ 2 / 2 := by
    have h1 : ε < (Real.sqrt ε + 1) ^ 2 := by
      nlinarith [Real.sqrt_nonneg ε, Real.sq_sqrt hε.le]
    have h2 : (Real.sqrt ε + 1) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht_eps 2
    linarith [sq_pos_of_pos ht_pos]
  obtain ⟨hmax_spec, hspread, hs0, hs1, hc, hd, _, _, _, hnorm_spec⟩ :=
    counterexample_momentProxy_grad_center_spread_scaling_fin_two t ε ht_pos hε hε_lt
  set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2 * t, t]
  have hle := hbound W W (Matrix.diagonal ![2 * t, -t]) (by rw [hmax_spec]; linarith)
    hspread hs0 hs1 hc hd
  rw [hnorm_spec, hmax_spec] at hle
  have hsqrt5 : 1 ≤ Real.sqrt 5 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hC_lt : 3 * C < 128 * Real.sqrt 5 * (2 * t) ^ 2 := by
    have h1 : C ≤ t := (le_abs_self C).trans ht_C
    have h2 : t ≤ t ^ 2 := le_self_pow₀ ht_one (by norm_num)
    nlinarith [sq_pos_of_pos ht_pos]
  have hcontra : C / (2 * t) ^ 3 < 128 * Real.sqrt 5 / (3 * (2 * t)) := by
    rw [div_lt_div_iff₀ (pow_pos (by positivity) 3) (by positivity)]
    nlinarith [pow_pos ht_pos 2]
  linarith

/-- **Note 3b (`main.tex` line 123, general non-spread dimension scaling,
`Papers/arxiv_2510_21772/README.md`)**: in the general regime without spectral spread, no
dimension-independent constant $C'$ satisfies
$\|\nabla_W \rho_{\mathrm{moment}}(W)\|_F \le \frac{C'}{\sqrt{n}\,\epsilon} K \|W\|_2$ across all
dimensions $n \ge 4$ when $d = \epsilon$. -/
theorem not_exists_inv_sqrt_card_general_moment_grad_bound :
    ¬ ∃ C' : ℝ, ∀ (n : ℕ) [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ),
      4 ≤ n →
      IsSimpleGramEigenvalue W ⟨0, Fintype.card_pos⟩ →
      IsSimpleGramEigenvalue W
        ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ →
      (gramMaxEigenvalue W - gramMinEigenvalue W) / 2 ≠ 1 →
      gramHalfSpread 1 W = 1 →
      ‖gradient (momentProxy 1 0 3) W‖ ≤
        C' / (Real.sqrt (Fintype.card (Fin n) : ℝ) * 1) * (3 : ℝ) * W.spectralNorm := by
  rintro ⟨C', hbound⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max 2 (12 * C'))
  set n : ℕ := (k + 2) ^ 2
  have hn_ge : 4 ≤ n := Nat.le_trans (by decide) (Nat.pow_le_pow_left (by omega : 2 ≤ k + 2) 2)
  let : NeZero n := ⟨by omega⟩
  let lam : Fin n → ℝ := witnessEigenvalues n
  have hpos : ∀ i : Fin n, 0 < lam i := witnessEigenvalues_pos hn_ge
  have hstrict : StrictAnti lam := witnessEigenvalues_strictAnti hn_ge
  let w : Fin n → ℝ := fun i ↦ Real.sqrt (lam i)
  let W : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal w
  have hw_sq : ∀ i : Fin n, w i ^ 2 = lam i := fun i ↦ Real.sq_sqrt (hpos i).le
  have hGram : gramMatrix W = Matrix.diagonal lam := by
    rw [gramMatrix_def]; dsimp only [W]; rw [Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext i; rw [← sq, hw_sq]
  have hEig : ∀ idx : Fin (Fintype.card (Fin n)),
      (isHermitian_gramMatrix W).eigenvalues₀ idx = lam (idx.cast (Fintype.card_fin n)) :=
    fun idx ↦ eigenvalues₀_gramMatrix_diagonal_of_antitone hw_sq hstrict.antitone idx
  have hSimple : ∀ idx : Fin (Fintype.card (Fin n)), IsSimpleGramEigenvalue W idx := fun idx ↦ by
    rw [isSimpleGramEigenvalue_def]; intro j hj; rw [hEig j, hEig idx]
    intro heq
    have hval : (j.cast (Fintype.card_fin n)).1 = (idx.cast (Fintype.card_fin n)).1 :=
      congrArg Fin.val (hstrict.injective heq)
    exact hj (Fin.ext hval)
  have hs0 : IsSimpleGramEigenvalue W ⟨0, Fintype.card_pos⟩ := hSimple _
  have hslast : IsSimpleGramEigenvalue W
      ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := hSimple _
  let i₀ : Fin n := ⟨0, by omega⟩
  let i_last : Fin n := ⟨n - 1, by omega⟩
  have hMax : gramMaxEigenvalue W = 3 / 2 := by
    rw [gramMaxEigenvalue_def, (isHermitian_gramMatrix W).maxEigenvalue_def, hEig]
    exact witnessEigenvalues_zero _ rfl
  have hMin : gramMinEigenvalue W = 1 / 2 := by
    rw [gramMinEigenvalue_def, (isHermitian_gramMatrix W).minEigenvalue_eq_eigenvalues₀_last, hEig]
    exact witnessEigenvalues_last hn_ge _ (by simp [Fintype.card_fin])
  have hSpec : W.spectralNorm = Real.sqrt (3 / 2) := by
    rw [spectralNorm_eq_sqrt_gramMaxEigenvalue, hMax]
  have hSpec_pos : 0 < W.spectralNorm := by rw [hSpec]; positivity
  have hNe : (gramMaxEigenvalue W - gramMinEigenvalue W) / 2 ≠ 1 := by rw [hMax, hMin]; norm_num
  let e₀ : Fin n → ℝ := fun i ↦ if i = i₀ then 1 else 0
  let e_last : Fin n → ℝ := fun i ↦ if i = i_last then 1 else 0
  have he0_unit : e₀ ⬝ᵥ e₀ = 1 := by simp [dotProduct, e₀]
  have helast_unit : e_last ⬝ᵥ e_last = 1 := by simp [dotProduct, e_last]
  have he0_eig : gramMatrix W *ᵥ e₀ = gramMaxEigenvalue W • e₀ := by
    rw [hMax, hGram]; ext i; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, e₀]
    split_ifs with hi
    · subst hi; dsimp only [lam]; rw [witnessEigenvalues_zero _ rfl, mul_one]
    · simp
  have helast_eig : gramMatrix W *ᵥ e_last = gramMinEigenvalue W • e_last := by
    rw [hMin, hGram]; ext i; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, e_last]
    split_ifs with hi
    · subst hi; dsimp only [lam]; rw [witnessEigenvalues_last hn_ge _ rfl, mul_one]
    · simp
  let g_c : Matrix (Fin n) (Fin n) ℝ :=
    W * Matrix.vecMulVec e₀ e₀ + W * Matrix.vecMulVec e_last e_last
  have hc : HasGradientAt gramCenter g_c W :=
    hasGradientAt_gramCenter_of_simple hs0 hslast he0_unit he0_eig helast_unit helast_eig
  have hd : HasGradientAt (gramHalfSpread 1) 0 W :=
    hasGradientAt_gramHalfSpread_of_lt (by rw [hMax, hMin]; norm_num)
  have hgrad : gradient (momentProxy 1 0 3) W = fullMomentProxyGrad 1 0 3 W g_c 0 :=
    gradient_momentProxy_of_center_spread zero_lt_one 0 3 hc hd
  let x : Fin n → ℝ := fun i ↦ lam i - 1
  have hCenter : gramCenter W = 1 := by rw [gramCenter_def, hMax, hMin]; norm_num
  have hSpread : gramHalfSpread 1 W = 1 := by rw [gramHalfSpread_def, hMax, hMin]; norm_num
  have hGhat : normalizedGram 1 W = Matrix.diagonal x := by
    rw [normalizedGram_def, hCenter, hSpread, inv_one, one_smul, hGram]
    ext i j; by_cases hij : i = j <;> simp [hij, x]
  have hx0 : x i₀ = 1 / 2 := by dsimp only [x, lam]; rw [witnessEigenvalues_zero _ rfl]; norm_num
  have hxlast : x i_last = -(1 / 2) := by
    dsimp only [x, lam]; rw [witnessEigenvalues_last hn_ge _ rfl]; norm_num
  have hxmid : ∀ i : Fin n, i ≠ i₀ → i ≠ i_last → 1 / 4 ≤ x i ∧ x i ≤ 3 / 8 := by
    intro i hi0 hilast
    obtain ⟨_, hlo, hhi⟩ := witnessEigenvalues_mid_bounds hn_ge i
      (fun h ↦ hi0 (Fin.ext h)) (fun h ↦ hilast (Fin.ext h))
    exact ⟨by change 1 / 4 ≤ lam i - 1; linarith, by change lam i - 1 ≤ 3 / 8; linarith⟩
  have hi0_ne_last : i₀ ≠ i_last := fun h ↦ by
    have : (0 : ℕ) = n - 1 := congrArg Fin.val h; omega
  have hcast3 : ((3 : ℕ) : ℤ) = 3 := rfl
  have hmom3_le : chebyshevMoment 1 3 W ≤ -(1 / 4 : ℝ) := by
    rw [chebyshevMoment_def, hGhat, hcast3, aeval_diagonal, Matrix.trace_diagonal,
      Fintype.card_fin]
    have hsum : (∑ i : Fin n, (Polynomial.Chebyshev.T ℝ (3 : ℤ)).eval (x i)) ≤
        ∑ i : Fin n, ((if i = i₀ then -(1 / 2 : ℝ) else 0) +
          (if i = i_last then (3 / 2 : ℝ) else 0) - 1 / 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [chebyshev_T_three_eq]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      by_cases hi0 : i = i₀
      · subst hi0
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hi0_ne_last h)), hx0]; norm_num
      · by_cases hilast : i = i_last
        · subst hilast
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi0 h)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), hxlast]; norm_num
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi0 h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hilast h))]
          obtain ⟨hlo, hhi⟩ := hxmid i hi0 hilast
          have hpow : x i ^ 3 ≤ (3 / 8 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hhi 3
          linarith
    have hrhs : (∑ i : Fin n, ((if i = i₀ then -(1 / 2 : ℝ) else 0) +
          (if i = i_last then (3 / 2 : ℝ) else 0) - 1 / 2)) = 1 - (n : ℝ) / 2 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    rw [hrhs] at hsum; rw [← div_eq_inv_mul, div_le_iff₀ hn_pos]; linarith
  set M := Polynomial.aeval (normalizedGram 1 W) (Polynomial.Chebyshev.T ℝ 3).derivative
  have hM_eq : Polynomial.aeval (normalizedGram 1 W)
      (Polynomial.Chebyshev.T ℝ ((3 : ℕ) : ℤ)).derivative = M := by rw [hcast3]
  have hM_diag : M = Matrix.diagonal (fun i ↦ (12 : ℝ) * x i ^ 2 - 3) := by
    dsimp only [M]; rw [hGhat, aeval_diagonal, chebyshev_T_three_deriv_eq]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hM_trace_le : M.trace / (n : ℝ) ≤ -(1 / 2 : ℝ) := by
    rw [hM_diag, Matrix.trace_diagonal]
    have hsum : (∑ i : Fin n, ((12 : ℝ) * x i ^ 2 - 3)) ≤
        ∑ i : Fin n, ((if i = i₀ then (1 : ℝ) else 0) +
          (if i = i_last then (1 : ℝ) else 0) - 1) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi0 : i = i₀
      · subst hi0
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hi0_ne_last h)), hx0]; norm_num
      · by_cases hilast : i = i_last
        · subst hilast
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi0 h)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), hxlast]; norm_num
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi0 h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hilast h))]
          obtain ⟨hlo, hhi⟩ := hxmid i hi0 hilast
          have hsq : x i ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := sq_le_sq' (by linarith) hhi
          linarith
    have hrhs : (∑ i : Fin n, ((if i = i₀ then (1 : ℝ) else 0) +
          (if i = i_last then (1 : ℝ) else 0) - 1)) = 2 - (n : ℝ) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    rw [hrhs] at hsum; rw [div_le_iff₀ hn_pos]; linarith
  have hdom_entry : (dominantChebyshevMomentGrad 1 3 W) i₀ i₀ = 0 := by
    rw [dominantChebyshevMomentGrad_def, hM_eq, hM_diag, Matrix.diagonal_mul_diagonal]
    simp [Matrix.smul_apply, smul_eq_mul, hx0]; norm_num
  have hgc_entry : g_c i₀ i₀ = W.spectralNorm := by
    have h1 : (W * Matrix.vecMulVec e₀ e₀) i₀ i₀ = w i₀ := by
      simp only [W, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, e₀,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one]
    have h2 : (W * Matrix.vecMulVec e_last e_last) i₀ i₀ = 0 := by
      simp [W, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, e_last,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hi0_ne_last h))]
    change (W * Matrix.vecMulVec e₀ e₀ + W * Matrix.vecMulVec e_last e_last) i₀ i₀ =
      W.spectralNorm
    rw [Matrix.add_apply, h1, h2, add_zero]
    dsimp only [w, lam]; rw [witnessEigenvalues_zero _ rfl, hSpec]
  have hgrad_entry : (gradient (momentProxy 1 0 3) W) i₀ i₀ =
      -(2 * (-chebyshevMoment 1 3 W) * (-(M.trace / (n : ℝ))) * W.spectralNorm) := by
    rw [hgrad, fullMomentProxyGrad_def, Finset.Icc_self, Finset.sum_singleton, momentWeight_def]
    simp only [Nat.cast_ofNat, sub_self, mul_zero, Real.exp_zero, mul_one]
    rw [fullChebyshevMomentGrad_def, hSpread, Fintype.card_fin, mul_one, hM_eq]
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hdom_entry, hgc_entry,
      Matrix.zero_apply, mul_zero, sub_zero]
    ring
  have hlower : (1 / 4 : ℝ) * W.spectralNorm ≤ ‖gradient (momentProxy 1 0 3) W‖ := by
    have hprod : (1 / 4 : ℝ) ≤ 2 * (-chebyshevMoment 1 3 W) * (-(M.trace / (n : ℝ))) := by
      have h1 : (1 / 4 : ℝ) ≤ -chebyshevMoment 1 3 W := by linarith
      have h2 : (1 / 2 : ℝ) ≤ -(M.trace / (n : ℝ)) := by linarith
      nlinarith
    have hge : (1 / 4 : ℝ) * W.spectralNorm ≤ -((gradient (momentProxy 1 0 3) W) i₀ i₀) := by
      rw [hgrad_entry, neg_neg]; exact mul_le_mul_of_nonneg_right hprod hSpec_pos.le
    exact hge.trans ((neg_le_abs _).trans (abs_entry_le_frobenius_norm _ i₀ i₀))
  have hupper := hbound n W hn_ge hs0 hslast hNe hSpread
  rw [Fintype.card_fin, mul_one] at hupper
  have hle_c : (1 / 4 : ℝ) ≤ C' / Real.sqrt (n : ℝ) * 3 :=
    le_of_mul_le_mul_right (by linarith) hSpec_pos
  have hsqrt_n : Real.sqrt (n : ℝ) = (k : ℝ) + 2 := by
    rw [show (n : ℝ) = ((k : ℝ) + 2) ^ 2 by simp only [n]; push_cast; ring,
      Real.sqrt_sq (by positivity)]
  have hk_lt : 12 * C' < (k : ℝ) + 2 := by
    have hmax : 12 * C' ≤ max 2 (12 * C') := le_max_right _ _; linarith
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := by rw [hsqrt_n]; positivity
  have hlt_c : C' / Real.sqrt (n : ℝ) * 3 < 1 / 4 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hsqrt_pos (by norm_num)]; linarith
  linarith

end Papers.arxiv_2510_21772

end
