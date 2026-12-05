module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Dubovets'ka, Mykhailo Moklyachuk,
   "Minimax Estimation Problem for Periodically Correlated Stochastic Processes",
   arXiv:2510.14033, https://arxiv.org/abs/2510.14033. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14033.CaratheodoryNehari
public import Papers.arxiv_2510_14033.InfiniteSpectralOperator
public import Papers.arxiv_2510_14033.PeriodicallyCorrelated

/-!
# Linear Functionals, Causal Estimators, and Spectral MSE Upper Bound

This module defines the target linear functionals, finite-lag causal estimators, and mean square
error criterion of Section 3 of Dubovets'ka and Moklyachuk (`arXiv:2510.14033`), and establishes the
Cesàro / trigonometric-polynomial upper bound on the mean square error (equation `(8)`):

- `Papers.arxiv_2510_14033.slicePairing`: inner-product pairing
  $\sum_{n=0}^{\infty} v_n \zeta_{n, j} \in L_2(\mathbb{P})$ (line 119).
- `Papers.arxiv_2510_14033.finFunctional`: finite-horizon functional
  $A_N \zeta = \sum_{j=0}^N \vec{a}_j^{\top} \vec{\zeta}_j$ (line 183).
- `Papers.arxiv_2510_14033.infFunctional`: infinite-horizon functional
  $A \zeta = \sum_{j=0}^{\infty} \vec{a}_j^{\top} \vec{\zeta}_j$ (line 119).
- `Papers.arxiv_2510_14033.finCausalEst`: finite-lag causal estimator
  $\hat{A}_N \zeta = \sum_{m=1}^M \vec{c}_m^{\top} \vec{\zeta}_{-m} \in H_\zeta(-1)$ (line 206).
- `Papers.arxiv_2510_14033.mseFunctional`: mean square error
  $\Delta(\zeta, \hat{A}) = E|A\zeta - \hat{A}\zeta|^2$ (line 182).
- `Papers.arxiv_2510_14033.spectral_mse_upper_bound`: Cesàro / spectral upper bound
  $\Delta(Z, \hat{A}_N) \le P \cdot R$ whenever
  $\sup_{\theta \in \mathbb{R}} \|A_N(e^{i\theta}) - C(e^{i\theta})\|_{\ell_2}^2 \le R$.

## Source correspondence

Corresponds to `New-ArXiv-MinimaxEstimation.tex`
(`arXiv:2510.14033`), Sections 2–3 (lines 119–121, 179–183, 206–218).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate ENNReal NNReal Real
open MeasureTheory Filter Topology

namespace Papers.arxiv_2510_14033

section FunctionalsAndEstimators

variable {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)

lemma summable_norm_slicePairing_terms {T : ℝ} (hT : 0 < T) (v : SeqL2) (X : PeriodL2 ℙ T) :
    Summable (fun n : ℕ ↦ ‖v n • pcComponentL2 ℙ T X n‖) := by
  have hv : Summable (fun n : ℕ ↦ ‖v n‖ ^ 2) := by
    refine ((lp.memℓp v).summable (by simp)).congr fun n ↦ ?_
    simp
  have hX := summable_norm_sq_pcComponentL2 ℙ hT X
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ ?_) ((hv.add hX).div_const 2)
  rw [norm_smul]
  nlinarith [sq_nonneg (‖v n‖ - ‖pcComponentL2 ℙ T X n‖)]

lemma summable_slicePairing_terms {T : ℝ} (hT : 0 < T) (v : SeqL2) (X : PeriodL2 ℙ T) :
    Summable (fun n : ℕ ↦ v n • pcComponentL2 ℙ T X n) :=
  (summable_norm_slicePairing_terms ℙ hT v X).of_norm

/-- Inner-product pairing $\sum_{n=0}^{\infty} v_n \zeta_{n, j} \in L_2(\mathbb{P})$ of an
$\ell_2(\mathbb{N})$ coefficient vector $v$ with a period slice $X \in L_2([0, T); H)$
(line 119). -/
noncomputable def slicePairing {T : ℝ} (_hT : 0 < T) (v : SeqL2) (X : PeriodL2 ℙ T) : ProbL2 ℙ :=
  ∑' n : ℕ, v n • pcComponentL2 ℙ T X n

lemma slicePairing_def {T : ℝ} (hT : 0 < T) (v : SeqL2) (X : PeriodL2 ℙ T) :
    slicePairing ℙ hT v X = ∑' n : ℕ, v n • pcComponentL2 ℙ T X n := rfl

lemma norm_slicePairing_le {T : ℝ} (hT : 0 < T) (v : SeqL2) (X : PeriodL2 ℙ T) :
    ‖slicePairing ℙ hT v X‖ ≤ ‖v‖ * ‖X‖ := by
  have hnorm_sum := summable_norm_slicePairing_terms ℙ hT v X
  have hv_sq : Summable (fun n : ℕ ↦ ‖v n‖ ^ 2) := by
    refine ((lp.memℓp v).summable (by simp)).congr fun n ↦ ?_
    simp
  have hX_sq := summable_norm_sq_pcComponentL2 ℙ hT X
  have hv_tsum : ∑' n : ℕ, ‖v n‖ ^ 2 = ‖v‖ ^ 2 := by
    have h2 : (2 : ℝ) = (2 : ℝ≥0∞).toReal := by simp
    rw [← Real.rpow_two, h2, lp.norm_rpow_eq_tsum (by simp)]
    refine tsum_congr fun n ↦ ?_
    simp
  have hX_tsum : ∑' n : ℕ, ‖pcComponentL2 ℙ T X n‖ ^ 2 = ‖X‖ ^ 2 :=
    (norm_sq_periodL2_eq_tsum_pcComponentL2 ℙ hT X).symm
  by_cases hv0 : ‖v‖ = 0
  · have hv_zero : v = 0 := norm_eq_zero.mp hv0
    simp [slicePairing, hv_zero]
  by_cases hX0 : ‖X‖ = 0
  · have hX_zero : X = 0 := norm_eq_zero.mp hX0
    have hcomp0 (n : ℕ) : pcComponentL2 ℙ T (0 : PeriodL2 ℙ T) n = 0 := by
      have hsq : ∑' m : ℕ, ‖pcComponentL2 ℙ T (0 : PeriodL2 ℙ T) m‖ ^ 2 = 0 := by
        rw [← norm_sq_periodL2_eq_tsum_pcComponentL2 ℙ hT 0]
        simp
      have h0 : ‖pcComponentL2 ℙ T (0 : PeriodL2 ℙ T) n‖ ^ 2 = 0 :=
        le_antisymm
          ((summable_norm_sq_pcComponentL2 ℙ hT 0).le_tsum n (fun _ _ ↦ sq_nonneg _)
            |>.trans_eq hsq)
          (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    simp [slicePairing, hX_zero, hcomp0]
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
  have hX_pos : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hX0)
  have hcs : ∑' n : ℕ, ‖v n‖ * ‖pcComponentL2 ℙ T X n‖ ≤ ‖v‖ * ‖X‖ := by
    have hprod_sum : Summable (fun n : ℕ ↦ ‖v n‖ * ‖pcComponentL2 ℙ T X n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (fun n ↦ by nlinarith [sq_nonneg (‖v n‖ - ‖pcComponentL2 ℙ T X n‖)])
        ((hv_sq.add hX_sq).div_const 2)
    have hbound_n (n : ℕ) :
        (‖v n‖ / ‖v‖) * (‖pcComponentL2 ℙ T X n‖ / ‖X‖) ≤
          (‖v n‖ ^ 2 / ‖v‖ ^ 2 + ‖pcComponentL2 ℙ T X n‖ ^ 2 / ‖X‖ ^ 2) / 2 := by
      have hsq0 : 0 ≤ (‖v n‖ / ‖v‖ - ‖pcComponentL2 ℙ T X n‖ / ‖X‖) ^ 2 := sq_nonneg _
      have hsq1 : (‖v n‖ / ‖v‖ - ‖pcComponentL2 ℙ T X n‖ / ‖X‖) ^ 2 =
          ‖v n‖ ^ 2 / ‖v‖ ^ 2 + ‖pcComponentL2 ℙ T X n‖ ^ 2 / ‖X‖ ^ 2 -
            2 * ((‖v n‖ / ‖v‖) * (‖pcComponentL2 ℙ T X n‖ / ‖X‖)) := by ring
      linarith
    have hscaled :
        (∑' n : ℕ, ‖v n‖ * ‖pcComponentL2 ℙ T X n‖) / (‖v‖ * ‖X‖) ≤ 1 := by
      calc
        (∑' n : ℕ, ‖v n‖ * ‖pcComponentL2 ℙ T X n‖) / (‖v‖ * ‖X‖)
          = ∑' n : ℕ, (‖v n‖ / ‖v‖) * (‖pcComponentL2 ℙ T X n‖ / ‖X‖) := by
              rw [← tsum_div_const]
              refine tsum_congr fun n ↦ ?_
              ring
        _ ≤ ∑' n : ℕ, (‖v n‖ ^ 2 / ‖v‖ ^ 2 + ‖pcComponentL2 ℙ T X n‖ ^ 2 / ‖X‖ ^ 2) / 2 :=
              Summable.tsum_le_tsum hbound_n
                (hprod_sum.div_const (‖v‖ * ‖X‖) |>.congr fun n ↦ by ring)
                (((hv_sq.div_const _).add (hX_sq.div_const _)).div_const 2)
        _ = ((∑' n : ℕ, ‖v n‖ ^ 2) / ‖v‖ ^ 2 +
              (∑' n : ℕ, ‖pcComponentL2 ℙ T X n‖ ^ 2) / ‖X‖ ^ 2) / 2 := by
              rw [tsum_div_const, Summable.tsum_add (hv_sq.div_const _) (hX_sq.div_const _),
                tsum_div_const, tsum_div_const]
        _ = 1 := by
              rw [hv_tsum, hX_tsum, div_self (pow_ne_zero 2 hv_pos.ne'),
                div_self (pow_ne_zero 2 hX_pos.ne')]
              norm_num
    exact (div_le_one (mul_pos hv_pos hX_pos)).mp hscaled
  calc
    ‖slicePairing ℙ hT v X‖ ≤ ∑' n : ℕ, ‖v n • pcComponentL2 ℙ T X n‖ :=
      norm_tsum_le_tsum_norm hnorm_sum
    _ = ∑' n : ℕ, ‖v n‖ * ‖pcComponentL2 ℙ T X n‖ := by
      refine tsum_congr fun n ↦ norm_smul _ _
    _ ≤ ‖v‖ * ‖X‖ := hcs

lemma slicePairing_zero_left {T : ℝ} (hT : 0 < T) (X : PeriodL2 ℙ T) :
    slicePairing ℙ hT 0 X = 0 := by
  simp [slicePairing]

lemma slicePairing_add_left {T : ℝ} (hT : 0 < T) (u v : SeqL2) (X : PeriodL2 ℙ T) :
    slicePairing ℙ hT (u + v) X = slicePairing ℙ hT u X + slicePairing ℙ hT v X := by
  simp only [slicePairing, lp.coeFn_add, Pi.add_apply, add_smul]
  exact (summable_slicePairing_terms ℙ hT u X).tsum_add (summable_slicePairing_terms ℙ hT v X)

lemma slicePairing_smul_left {T : ℝ} (hT : 0 < T) (c : ℂ) (v : SeqL2) (X : PeriodL2 ℙ T) :
    slicePairing ℙ hT (c • v) X = c • slicePairing ℙ hT v X := by
  simp only [slicePairing, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_smul]
  exact (summable_slicePairing_terms ℙ hT v X).tsum_const_smul c

lemma pcComponentL2_add {T : ℝ} (hT : 0 < T) (X Y : PeriodL2 ℙ T) (n : ℕ) :
    pcComponentL2 ℙ T (X + Y) n = pcComponentL2 ℙ T X n + pcComponentL2 ℙ T Y n := by
  rw [pcComponentL2_def, pcComponentFun_congr_ae ℙ hT (Lp.coeFn_add X Y), pcComponentFun_def]
  have hintX := integrableOn_fourier_smul ℙ hT X (paperFreq n)
  have hintY := integrableOn_fourier_smul ℙ hT Y (paperFreq n)
  simp_rw [Pi.add_apply, smul_add]
  rw [intervalIntegral.integral_add hintX hintY, smul_add]
  rfl

lemma pcComponentL2_smul {T : ℝ} (hT : 0 < T) (c : ℂ) (X : PeriodL2 ℙ T) (n : ℕ) :
    pcComponentL2 ℙ T (c • X) n = c • pcComponentL2 ℙ T X n := by
  rw [pcComponentL2_def, pcComponentFun_congr_ae ℙ hT (Lp.coeFn_smul c X), pcComponentFun_def]
  simp_rw [Pi.smul_apply, smul_comm (star (fourier (paperFreq n) _)) c]
  rw [intervalIntegral.integral_smul, smul_comm]
  rfl

lemma slicePairing_add_right {T : ℝ} (hT : 0 < T) (v : SeqL2) (X Y : PeriodL2 ℙ T) :
    slicePairing ℙ hT v (X + Y) = slicePairing ℙ hT v X + slicePairing ℙ hT v Y := by
  simp only [slicePairing, pcComponentL2_add ℙ hT, smul_add]
  exact (summable_slicePairing_terms ℙ hT v X).tsum_add (summable_slicePairing_terms ℙ hT v Y)

lemma slicePairing_smul_right {T : ℝ} (hT : 0 < T) (v : SeqL2) (c : ℂ) (X : PeriodL2 ℙ T) :
    slicePairing ℙ hT v (c • X) = c • slicePairing ℙ hT v X := by
  simp only [slicePairing, pcComponentL2_smul ℙ hT, smul_comm _ c]
  exact (summable_slicePairing_terms ℙ hT v X).tsum_const_smul c

/-- Finite-horizon linear functional $A_N \zeta = \sum_{j=0}^{N} \vec{a}_j^{\top} \vec{\zeta}_j$
(line 183). -/
noncomputable def finFunctional {T : ℝ} (hT : 0 < T) (N : ℕ) (a : ℕ → SeqL2)
    (Z : ℤ → PeriodL2 ℙ T) : ProbL2 ℙ :=
  ∑ p : Fin (N + 1), slicePairing ℙ hT (a p.1) (Z p.1)

lemma finFunctional_def {T : ℝ} (hT : 0 < T) (N : ℕ) (a : ℕ → SeqL2)
    (Z : ℤ → PeriodL2 ℙ T) :
    finFunctional ℙ hT N a Z = ∑ p : Fin (N + 1), slicePairing ℙ hT (a p.1) (Z p.1) := rfl

/-- Infinite-horizon functional $A \zeta = \sum_{j=0}^{\infty} \vec{a}_j^{\top} \vec{\zeta}_j$
(line 119). -/
noncomputable def infFunctional {T : ℝ} (hT : 0 < T) (a : ℕ → SeqL2)
    (Z : ℤ → PeriodL2 ℙ T) : ProbL2 ℙ :=
  ∑' p : ℕ, slicePairing ℙ hT (a p) (Z p)

lemma infFunctional_def {T : ℝ} (hT : 0 < T) (a : ℕ → SeqL2)
    (Z : ℤ → PeriodL2 ℙ T) :
    infFunctional ℙ hT a Z = ∑' p : ℕ, slicePairing ℙ hT (a p) (Z p) := rfl

lemma summable_infFunctional_terms {P T : ℝ} (hT : 0 < T) {a : ℕ → SeqL2}
    (ha : HasFiniteKernelEnergy a) {Z : ℤ → PeriodL2 ℙ T}
    (hZ : Z ∈ admissibleStationarySeqSet ℙ P T) :
    Summable (fun p : ℕ ↦ slicePairing ℙ hT (a p) (Z p)) := by
  refine Summable.of_norm_bounded (ha.1.mul_right (Real.sqrt P)) fun p ↦ ?_
  have hZp : ‖Z p‖ ≤ Real.sqrt P := Real.le_sqrt_of_sq_le (hZ.2 p)
  calc
    ‖slicePairing ℙ hT (a p) (Z p)‖ ≤ ‖a p‖ * ‖Z p‖ := norm_slicePairing_le ℙ hT (a p) (Z p)
    _ ≤ ‖a p‖ * Real.sqrt P := by gcongr

lemma norm_infFunctional_sub_finFunctional_le {P T : ℝ} (hT : 0 < T)
    {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a) {Z : ℤ → PeriodL2 ℙ T}
    (hZ : Z ∈ admissibleStationarySeqSet ℙ P T) (N : ℕ) :
    ‖infFunctional ℙ hT a Z - finFunctional ℙ hT N a Z‖ ≤
      (∑' p : ℕ, ‖a (p + (N + 1))‖) * Real.sqrt P := by
  have hsum := summable_infFunctional_terms ℙ hT ha hZ
  have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
  have hfin_eq : finFunctional ℙ hT N a Z =
      ∑ p ∈ Finset.range (N + 1), slicePairing ℙ hT (a p) (Z p) :=
    Fin.sum_univ_eq_sum_range (fun p ↦ slicePairing ℙ hT (a p) (Z p)) (N + 1)
  have hdiff : infFunctional ℙ hT a Z - finFunctional ℙ hT N a Z =
      ∑' p : ℕ, slicePairing ℙ hT (a (p + (N + 1))) (Z (p + (N + 1))) := by
    rw [infFunctional, hfin_eq, ← hsplit]
    abel
  rw [hdiff]
  have ha_tail : Summable (fun p : ℕ ↦ ‖a (p + (N + 1))‖) :=
    (summable_nat_add_iff (N + 1)).mpr ha.1
  have htail_norm :
      Summable (fun p : ℕ ↦ ‖slicePairing ℙ hT (a (p + (N + 1))) (Z (p + (N + 1)))‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (ha_tail.mul_right (Real.sqrt P))
    have hZp : ‖Z (p + (N + 1))‖ ≤ Real.sqrt P := Real.le_sqrt_of_sq_le (hZ.2 _)
    calc
      ‖slicePairing ℙ hT (a (p + (N + 1))) (Z (p + (N + 1)))‖
        ≤ ‖a (p + (N + 1))‖ * ‖Z (p + (N + 1))‖ := norm_slicePairing_le ℙ hT _ _
      _ ≤ ‖a (p + (N + 1))‖ * Real.sqrt P := by gcongr
  calc
    ‖∑' p : ℕ, slicePairing ℙ hT (a (p + (N + 1))) (Z (p + (N + 1)))‖
      ≤ ∑' p : ℕ, ‖slicePairing ℙ hT (a (p + (N + 1))) (Z (p + (N + 1)))‖ :=
          norm_tsum_le_tsum_norm htail_norm
    _ ≤ ∑' p : ℕ, ‖a (p + (N + 1))‖ * Real.sqrt P := by
          refine Summable.tsum_le_tsum (fun p ↦ ?_) htail_norm
            (ha_tail.mul_right (Real.sqrt P))
          have hZp : ‖Z (p + (N + 1))‖ ≤ Real.sqrt P := Real.le_sqrt_of_sq_le (hZ.2 _)
          calc
            ‖slicePairing ℙ hT (a (p + (N + 1))) (Z (p + (N + 1)))‖
              ≤ ‖a (p + (N + 1))‖ * ‖Z (p + (N + 1))‖ := norm_slicePairing_le ℙ hT _ _
            _ ≤ ‖a (p + (N + 1))‖ * Real.sqrt P := by gcongr
    _ = (∑' p : ℕ, ‖a (p + (N + 1))‖) * Real.sqrt P := tsum_mul_right

/-- Finite-lag causal linear estimator $\hat{A} \zeta = \sum_{m=1}^{M} \vec{c}_m^{\top}
\vec{\zeta}_{-m}$ based on observations for $t < 0$ (line 206). -/
noncomputable def finCausalEst {T : ℝ} (hT : 0 < T) (M : ℕ) (c : Fin M → SeqL2)
    (Z : ℤ → PeriodL2 ℙ T) : ProbL2 ℙ :=
  ∑ m : Fin M, slicePairing ℙ hT (c m) (Z (-((m.1 + 1 : ℕ) : ℤ)))

lemma finCausalEst_def {T : ℝ} (hT : 0 < T) (M : ℕ) (c : Fin M → SeqL2)
    (Z : ℤ → PeriodL2 ℙ T) :
    finCausalEst ℙ hT M c Z =
      ∑ m : Fin M, slicePairing ℙ hT (c m) (Z (-((m.1 + 1 : ℕ) : ℤ))) := rfl

theorem finCausalEst_mem_pastSeqSubspace {T : ℝ} (hT : 0 < T) (M : ℕ) (c : Fin M → SeqL2)
    (Z : ℤ → PeriodL2 ℙ T) :
    finCausalEst ℙ hT M c Z ∈ pastSeqSubspace ℙ T Z (-1) := by
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    (summable_slicePairing_terms ℙ hT (c m) (Z (-((m.1 + 1 : ℕ) : ℤ)))).hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall fun K ↦ Submodule.sum_mem _ fun n _ ↦ ?_)
  refine Submodule.smul_mem _ _ (pcComponentL2_mem_pastSeqSubspace ℙ Z ?_ n)
  omega

/-- Mean square error $\Delta(\zeta, \hat{A}) = E|A\zeta - \hat{A}\zeta|^2$ (line 182). -/
noncomputable def mseFunctional (X Y : ProbL2 ℙ) : ℝ :=
  ‖X - Y‖ ^ 2

lemma mseFunctional_def (X Y : ProbL2 ℙ) : mseFunctional ℙ X Y = ‖X - Y‖ ^ 2 := rfl

end FunctionalsAndEstimators

section SpectralUpperBound

variable {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)

private lemma sum_circlePhase_root_of_unity {K : ℕ} (hK : 0 < K) {m : ℤ}
    (hm_lo : -(K : ℤ) < m) (hm_hi : m < (K : ℤ)) :
    (∑ s : Fin K, circlePhase ((m : ℝ) * (2 * Real.pi * (s.1 : ℝ) / (K : ℝ)))) =
      if m = 0 then (K : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [circlePhase_zero]
  · rw [ite_eq_right hm]
    let ζ : ℂ := circlePhase ((m : ℝ) * (2 * Real.pi / (K : ℝ)))
    have hpow (r : ℕ) :
        circlePhase ((m : ℝ) * (2 * Real.pi * (r : ℝ) / (K : ℝ))) = ζ ^ r := by
      induction r with
      | zero =>
          simp [circlePhase_zero]
      | succ r ih =>
          have harg :
              (m : ℝ) * (2 * Real.pi * ((r + 1 : ℕ) : ℝ) / (K : ℝ)) =
                (m : ℝ) * (2 * Real.pi * (r : ℝ) / (K : ℝ)) +
                  (m : ℝ) * (2 * Real.pi / (K : ℝ)) := by
            push_cast
            ring
          rw [harg, circlePhase_add, ih, pow_succ]
    have hpowK : ζ ^ K = 1 := by
      rw [← hpow K]
      have harg : (m : ℝ) * (2 * Real.pi * (K : ℝ) / (K : ℝ)) = (m : ℝ) * (2 * Real.pi) := by
        field_simp [(Nat.cast_pos.mpr hK).ne']
      rw [harg]
      rw [circlePhase_def]
      have hmul : Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [hmul]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      dsimp only [ζ] at h1
      rw [circlePhase_def] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hre : (m : ℝ) * (2 * Real.pi / (K : ℝ)) = (n : ℝ) * (2 * Real.pi) := by
        simpa [Complex.ofReal_ofNat] using congrArg Complex.im hn
      have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
      have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
      have hmn : (m : ℝ) = (n : ℝ) * (K : ℝ) := by
        field_simp [hK_ne] at hre
        linarith
      have hmn_int : m = n * (K : ℤ) := by exact_mod_cast hmn
      have hK_int : (0 : ℤ) < (K : ℤ) := Int.natCast_pos.mpr hK
      rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
      · have : n ≤ -1 := by omega
        nlinarith
      · simp [hmn_int] at hm
      · have : 1 ≤ n := by omega
        nlinarith
    have hsum_range : (∑ s : Fin K, ζ ^ s.1) = ∑ i ∈ Finset.range K, ζ ^ i :=
      Fin.sum_univ_eq_sum_range (fun i ↦ ζ ^ i) K
    have hgeom := geom_sum_eq hζ_ne K
    rw [hpowK, sub_self, zero_div] at hgeom
    simp_rw [hpow]
    rw [hsum_range, hgeom]

private lemma sum_fin_circlePhase_norm_sq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : ℕ} (hK : 0 < K) (S : Finset ℤ)
    (hS : ∀ u ∈ S, ∀ v ∈ S, -(K : ℤ) < u - v ∧ u - v < (K : ℤ))
    (w : ℤ → H) :
    (∑ s : Fin K,
      ‖∑ u ∈ S, circlePhase ((u : ℝ) * (2 * Real.pi * (s.1 : ℝ) / (K : ℝ))) • w u‖ ^ 2) =
      (K : ℝ) * ∑ u ∈ S, ‖w u‖ ^ 2 := by
  have hterm (s : Fin K) :
      ‖∑ u ∈ S, circlePhase ((u : ℝ) * (2 * Real.pi * (s.1 : ℝ) / (K : ℝ))) • w u‖ ^ 2 =
        Complex.re (∑ u ∈ S, ∑ v ∈ S,
          circlePhase (((v - u : ℤ) : ℝ) * (2 * Real.pi * (s.1 : ℝ) / (K : ℝ))) *
            ⟪w u, w v⟫_ℂ) := by
    have hre := congrArg Complex.re
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
        (∑ u ∈ S, circlePhase ((u : ℝ) * (2 * Real.pi * (s.1 : ℝ) / (K : ℝ))) • w u))
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [← hre, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [inner_smul_left, inner_smul_right]
    simp only [starRingEnd_apply]
    rw [star_circlePhase, ← mul_assoc, ← circlePhase_add]
    congr 2
    push_cast
    ring
  simp_rw [hterm]
  rw [← Complex.re_sum, Finset.sum_comm]
  have hswap :
      (∑ u ∈ S, ∑ s : Fin K, ∑ v ∈ S,
        circlePhase (((v - u : ℤ) : ℝ) * (2 * Real.pi * (s.1 : ℝ) / (K : ℝ))) * ⟪w u, w v⟫_ℂ) =
      ∑ u ∈ S, ∑ v ∈ S,
        (∑ s : Fin K,
          circlePhase (((v - u : ℤ) : ℝ) * (2 * Real.pi * (s.1 : ℝ) / (K : ℝ)))) *
          ⟪w u, w v⟫_ℂ := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hswap, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hinner_v :
      (∑ v ∈ S,
        (∑ s : Fin K,
          circlePhase (((v - u : ℤ) : ℝ) * (2 * Real.pi * (s.1 : ℝ) / (K : ℝ)))) *
          ⟪w u, w v⟫_ℂ) =
      (K : ℂ) * ⟪w u, w u⟫_ℂ := by
    rw [Finset.sum_eq_single u]
    · have h0 := sum_circlePhase_root_of_unity hK (m := 0) (by omega) (by omega)
      simp only [sub_self, ↓reduceIte] at h0 ⊢
      rw [h0]
    · intro v hv hvu
      have hbounds := hS v hv u hu
      have hne : v - u ≠ 0 := sub_ne_zero.mpr hvu
      rw [sum_circlePhase_root_of_unity hK hbounds.1 hbounds.2, ite_eq_right hne, zero_mul]
    · intro hu'; exact absurd hu hu'
  rw [hinner_v, inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma inner_tsum_tsum_probL2 {f g : ℕ → ProbL2 ℙ} (hf : Summable f) (hg : Summable g) :
    ⟪∑' n : ℕ, f n, ∑' m : ℕ, g m⟫_ℂ = ∑' n : ℕ, ∑' m : ℕ, ⟪f n, g m⟫_ℂ := by
  have h1 : ⟪∑' n : ℕ, f n, ∑' m : ℕ, g m⟫_ℂ = ∑' n : ℕ, ⟪f n, ∑' m : ℕ, g m⟫_ℂ := by
    have hhas := (((innerSL ℂ (∑' m : ℕ, g m)).hasSum hf.hasSum).map
      Complex.conjCLE.toAddMonoidHom Complex.conjCLE.continuous)
    have heq := hhas.tsum_eq.symm
    change (starRingEnd ℂ) ⟪∑' m : ℕ, g m, ∑' n : ℕ, f n⟫_ℂ =
      ∑' n : ℕ, (starRingEnd ℂ) ⟪∑' m : ℕ, g m, f n⟫_ℂ at heq
    simpa only [inner_conj_symm] using heq
  rw [h1]
  refine tsum_congr fun n ↦ ?_
  rw [← innerSL_apply_apply, ← ((innerSL ℂ (f n)).hasSum hg.hasSum).tsum_eq]
  simp only [innerSL_apply_apply]

private lemma norm_sq_sum_slicePairing_shift {T : ℝ} (hT : 0 < T)
    {Z : ℤ → PeriodL2 ℙ T} (hZ : IsStationaryPeriodSeq ℙ T Z)
    (S : Finset ℤ) (d : ℤ → SeqL2) (s : ℤ) :
    ‖∑ r ∈ S, slicePairing ℙ hT (d r) (Z (r + s))‖ ^ 2 =
      ‖∑ r ∈ S, slicePairing ℙ hT (d r) (Z r)‖ ^ 2 := by
  have hinner_eq (shift : ℤ) :
      (⟪∑ r ∈ S, slicePairing ℙ hT (d r) (Z (r + shift)),
        ∑ q ∈ S, slicePairing ℙ hT (d q) (Z (q + shift))⟫_ℂ).re =
      ∑ r ∈ S, ∑ q ∈ S, Complex.re
        (∑' n : ℕ, ∑' m : ℕ,
          star (d r n) * d q m *
            ⟪pcComponentL2 ℙ T (Z (r + shift)) n, pcComponentL2 ℙ T (Z (q + shift)) m⟫_ℂ) := by
    rw [sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1
    have hsum_r := summable_slicePairing_terms ℙ hT (d r) (Z (r + shift))
    have hsum_q := summable_slicePairing_terms ℙ hT (d q) (Z (q + shift))
    rw [slicePairing, slicePairing, inner_tsum_tsum_probL2 ℙ hsum_r hsum_q]
    refine tsum_congr fun n ↦ tsum_congr fun m ↦ ?_
    rw [inner_smul_left, inner_smul_right, mul_assoc]
    rfl
  have hre_s := congrArg Complex.re
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ r ∈ S, slicePairing ℙ hT (d r) (Z (r + s))))
  have hre_0 := congrArg Complex.re
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ r ∈ S, slicePairing ℙ hT (d r) (Z r)))
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre_s hre_0
  rw [← hre_s, ← hre_0]
  have h0_eq : (∑ r ∈ S, slicePairing ℙ hT (d r) (Z r)) =
      ∑ r ∈ S, slicePairing ℙ hT (d r) (Z (r + 0)) := by simp
  rw [h0_eq, hinner_eq s, hinner_eq 0]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  refine tsum_congr fun n ↦ tsum_congr fun m ↦ ?_
  simp only [add_zero, hZ.2 n m r q s]

private noncomputable def negLagCoeff (M : ℕ) (c : Fin M → SeqL2) (r : ℤ) : SeqL2 :=
  if h : -(M : ℤ) ≤ r ∧ r < 0 then c ⟨(-r - 1).toNat, by omega⟩ else 0

private lemma negLagCoeff_of_mem {M : ℕ} (c : Fin M → SeqL2) {r : ℤ}
    (hr : -(M : ℤ) ≤ r ∧ r < 0) :
    negLagCoeff M c r = c ⟨(-r - 1).toNat, by omega⟩ :=
  dite_eq_left hr

private lemma negLagCoeff_of_not_mem {M : ℕ} (c : Fin M → SeqL2) {r : ℤ}
    (hr : ¬ (-(M : ℤ) ≤ r ∧ r < 0)) :
    negLagCoeff M c r = 0 :=
  dite_eq_right hr

/-- Spectral / Cesàro upper bound (equation `(8)`): for every weakly stationary sequence
$Z \in \mathbf{Y}$ (`admissibleStationarySeqSet ℙ P T`) and every causal finite-lag filter
$c : \mathrm{Fin}\,M \to \mathrm{SeqL2}$ satisfying
$\sup_{\theta \in \mathbb{R}} \|A_N(e^{i\theta}) - C(e^{i\theta})\|_{\ell_2}^2 \le R$,
$$\Delta(Z, \hat{A}_N) \le P \cdot R.$$ -/
theorem spectral_mse_upper_bound {P T : ℝ} (hP : 0 ≤ P) (hT : 0 < T)
    {Z : ℤ → PeriodL2 ℙ T} (hZ : Z ∈ admissibleStationarySeqSet ℙ P T)
    (N M : ℕ) (a : ℕ → SeqL2) (c : Fin M → SeqL2) {R : ℝ} (hR : 0 ≤ R)
    (hsup : ∀ θ : ℝ, ‖finTrigPoly N a θ - negTrigPoly M c θ‖ ^ 2 ≤ R) :
    mseFunctional ℙ (finFunctional ℙ hT N a Z) (finCausalEst ℙ hT M c Z) ≤ P * R := by
  let S_lag : Finset ℤ := Finset.Icc (-((M : ℤ))) (N : ℤ)
  let d : ℤ → SeqL2 := fun r ↦
    (if 0 ≤ r ∧ r ≤ (N : ℤ) then a r.toNat else 0) - negLagCoeff M c r
  have herr_eq :
      finFunctional ℙ hT N a Z - finCausalEst ℙ hT M c Z =
        ∑ r ∈ S_lag, slicePairing ℙ hT (d r) (Z r) := by
    have hpos_sum :
        (∑ r ∈ S_lag, slicePairing ℙ hT (if 0 ≤ r ∧ r ≤ (N : ℤ) then a r.toNat else 0) (Z r)) =
          finFunctional ℙ hT N a Z := by
      rw [finFunctional]
      refine Finset.sum_bij_ne_zero (fun r _ _ ↦ ⟨r.toNat, by
        by_contra hnot
        have hcond : ¬ (0 ≤ r ∧ r ≤ (N : ℤ)) := by omega
        simp [hcond, slicePairing_zero_left] at *⟩)
        (fun _ _ _ ↦ Finset.mem_univ _)
        (fun r₁ _ hne₁ r₂ _ hne₂ h ↦ by
          have hr1 : 0 ≤ r₁ ∧ r₁ ≤ (N : ℤ) := by
            by_contra hnot
            simp [hnot, slicePairing_zero_left] at hne₁
          have hr2 : 0 ≤ r₂ ∧ r₂ ≤ (N : ℤ) := by
            by_contra hnot
            simp [hnot, slicePairing_zero_left] at hne₂
          have hval : r₁.toNat = r₂.toNat := congrArg Fin.val h
          omega)
        (fun j _ hne ↦ by
          refine ⟨(j.1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
          · have hcond : 0 ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) ≤ (N : ℤ) := ⟨by omega, by omega⟩
            simp only [hcond, and_self, ↓reduceIte, Int.toNat_natCast]
            exact hne
          · ext; simp)
        (fun r _ hne ↦ by
          have hr : 0 ≤ r ∧ r ≤ (N : ℤ) := by
            by_contra hnot
            simp [hnot, slicePairing_zero_left] at hne
          have hr_eq : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr.1
          simp only [hr, and_self, ↓reduceIte, hr_eq])
    have hneg_sum :
        (∑ r ∈ S_lag, slicePairing ℙ hT (negLagCoeff M c r) (Z r)) =
          finCausalEst ℙ hT M c Z := by
      rw [finCausalEst]
      refine Finset.sum_bij_ne_zero (fun r _ hne ↦ ⟨(-r - 1).toNat, by
        have hr : -(M : ℤ) ≤ r ∧ r < 0 := by
          by_contra hnot
          have h0 : negLagCoeff M c r = 0 := negLagCoeff_of_not_mem c hnot
          simp [h0, slicePairing_zero_left] at hne
        omega⟩)
        (fun _ _ _ ↦ Finset.mem_univ _)
        (fun r₁ _ hne₁ r₂ _ hne₂ h ↦ by
          have hr1 : -(M : ℤ) ≤ r₁ ∧ r₁ < 0 := by
            by_contra hnot
            have h0 : negLagCoeff M c r₁ = 0 := negLagCoeff_of_not_mem c hnot
            simp [h0, slicePairing_zero_left] at hne₁
          have hr2 : -(M : ℤ) ≤ r₂ ∧ r₂ < 0 := by
            by_contra hnot
            have h0 : negLagCoeff M c r₂ = 0 := negLagCoeff_of_not_mem c hnot
            simp [h0, slicePairing_zero_left] at hne₂
          have hval : (-r₁ - 1).toNat = (-r₂ - 1).toNat := congrArg Fin.val h
          omega)
        (fun m _ hne ↦ by
          refine ⟨-((m.1 + 1 : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
          · have hcond : -(M : ℤ) ≤ -((m.1 + 1 : ℕ) : ℤ) ∧ -((m.1 + 1 : ℕ) : ℤ) < 0 :=
              ⟨by omega, by omega⟩
            have hmem : negLagCoeff M c (-((m.1 + 1 : ℕ) : ℤ)) =
                c ⟨(- -((m.1 + 1 : ℕ) : ℤ) - 1).toNat, by omega⟩ :=
              negLagCoeff_of_mem c hcond
            have hidx : (⟨(- -((m.1 + 1 : ℕ) : ℤ) - 1).toNat, by omega⟩ : Fin M) = m := by
              ext; dsimp; omega
            simp only [hmem, hidx]
            exact hne
          · ext; dsimp; omega)
        (fun r _ hne ↦ by
          have hr : -(M : ℤ) ≤ r ∧ r < 0 := by
            by_contra hnot
            have h0 : negLagCoeff M c r = 0 := negLagCoeff_of_not_mem c hnot
            simp [h0, slicePairing_zero_left] at hne
          have hmem : negLagCoeff M c r = c ⟨(-r - 1).toNat, by omega⟩ :=
            negLagCoeff_of_mem c hr
          have hr_eq : -((((-r - 1).toNat + 1 : ℕ) : ℤ)) = r := by omega
          simp only [hmem, hr_eq])
    rw [← hpos_sum, ← hneg_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change slicePairing ℙ hT (if 0 ≤ r ∧ r ≤ (N : ℤ) then a r.toNat else 0) (Z r) -
        slicePairing ℙ hT (negLagCoeff M c r) (Z r) =
      slicePairing ℙ hT ((if 0 ≤ r ∧ r ≤ (N : ℤ) then a r.toNat else 0) - negLagCoeff M c r) (Z r)
    rw [sub_eq_add_neg, sub_eq_add_neg, slicePairing_add_left,
      ← neg_one_smul ℂ (negLagCoeff M c r), slicePairing_smul_left, neg_one_smul]
  have hpoly_eq (θ : ℝ) :
      (∑ r ∈ S_lag, circlePhase ((r : ℝ) * θ) • d r) =
        finTrigPoly N a θ - negTrigPoly M c θ := by
    simp only [d, smul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [finTrigPoly_def]
      refine Finset.sum_bij_ne_zero (fun r _ hne ↦ ⟨r.toNat, by
        have hr : 0 ≤ r ∧ r ≤ (N : ℤ) := by
          by_contra hnot
          simp [hnot] at hne
        omega⟩)
        (fun _ _ _ ↦ Finset.mem_univ _)
        (fun r₁ _ hne₁ r₂ _ hne₂ h ↦ by
          have hr1 : 0 ≤ r₁ ∧ r₁ ≤ (N : ℤ) := by by_contra hnot; simp [hnot] at hne₁
          have hr2 : 0 ≤ r₂ ∧ r₂ ≤ (N : ℤ) := by by_contra hnot; simp [hnot] at hne₂
          have hval : r₁.toNat = r₂.toNat := congrArg Fin.val h
          omega)
        (fun j _ hne ↦ by
          refine ⟨(j.1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
          · have hcond : 0 ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) ≤ (N : ℤ) := ⟨by omega, by omega⟩
            simp only [hcond, and_self, ↓reduceIte, Int.toNat_natCast]
            exact hne
          · ext; simp)
        (fun r _ hne ↦ by
          have hr : 0 ≤ r ∧ r ≤ (N : ℤ) := by by_contra hnot; simp [hnot] at hne
          have hr_eq : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr.1
          simp only [hr, and_self, ↓reduceIte, hr_eq])
    · rw [negTrigPoly_def]
      refine Finset.sum_bij_ne_zero (fun r _ hne ↦ ⟨(-r - 1).toNat, by
        have hr : -(M : ℤ) ≤ r ∧ r < 0 := by
          by_contra hnot
          have h0 : negLagCoeff M c r = 0 := negLagCoeff_of_not_mem c hnot
          simp [h0] at hne
        omega⟩)
        (fun _ _ _ ↦ Finset.mem_univ _)
        (fun r₁ _ hne₁ r₂ _ hne₂ h ↦ by
          have hr1 : -(M : ℤ) ≤ r₁ ∧ r₁ < 0 := by
            by_contra hnot
            have h0 : negLagCoeff M c r₁ = 0 := negLagCoeff_of_not_mem c hnot
            simp [h0] at hne₁
          have hr2 : -(M : ℤ) ≤ r₂ ∧ r₂ < 0 := by
            by_contra hnot
            have h0 : negLagCoeff M c r₂ = 0 := negLagCoeff_of_not_mem c hnot
            simp [h0] at hne₂
          have hval : (-r₁ - 1).toNat = (-r₂ - 1).toNat := congrArg Fin.val h
          omega)
        (fun m _ hne ↦ by
          refine ⟨-((m.1 + 1 : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
          · have hcond : -(M : ℤ) ≤ -((m.1 + 1 : ℕ) : ℤ) ∧ -((m.1 + 1 : ℕ) : ℤ) < 0 :=
              ⟨by omega, by omega⟩
            have hmem : negLagCoeff M c (-((m.1 + 1 : ℕ) : ℤ)) =
                c ⟨(- -((m.1 + 1 : ℕ) : ℤ) - 1).toNat, by omega⟩ :=
              negLagCoeff_of_mem c hcond
            have hidx : (⟨(- -((m.1 + 1 : ℕ) : ℤ) - 1).toNat, by omega⟩ : Fin M) = m := by
              ext; dsimp; omega
            simp only [hmem, hidx, Int.cast_neg, Int.cast_natCast]
            exact hne
          · ext; dsimp; omega)
        (fun r _ hne ↦ by
          have hr : -(M : ℤ) ≤ r ∧ r < 0 := by
            by_contra hnot
            have h0 : negLagCoeff M c r = 0 := negLagCoeff_of_not_mem c hnot
            simp [h0] at hne
          have hmem : negLagCoeff M c r = c ⟨(-r - 1).toNat, by omega⟩ :=
            negLagCoeff_of_mem c hr
          have hr_eq : -((((-r - 1).toNat + 1 : ℕ) : ℝ)) = (r : ℝ) := by
            have hz : -((((-r - 1).toNat + 1 : ℕ) : ℤ)) = r := by omega
            exact_mod_cast hz
          simp only [hmem, hr_eq])
  have hcesaro (L : ℕ) (hL : N + M + 1 ≤ L) :
      ((L - (N + M) : ℕ) : ℝ) *
        mseFunctional ℙ (finFunctional ℙ hT N a Z) (finCausalEst ℙ hT M c Z) ≤
        (L : ℝ) * (P * R) := by
    let K : ℕ := L + N + M + 2
    have hK_pos : 0 < K := by dsimp [K]; omega
    let θ_grid : Fin K → ℝ := fun s ↦ 2 * Real.pi * (s.1 : ℝ) / (K : ℝ)
    let Y_grid : Fin K → PeriodL2 ℙ T := fun s ↦
      ∑ q ∈ Finset.range L, circlePhase (-((q : ℤ) : ℝ) * θ_grid s) • Z (q : ℤ)
    have hY_sum_sq :
        (∑ s : Fin K, ‖Y_grid s‖ ^ 2) ≤ (K : ℝ) * ((L : ℝ) * P) := by
      let S_q : Finset ℤ := (Finset.range L).image (fun q : ℕ ↦ -(q : ℤ))
      have hY_rewr (s : Fin K) :
          Y_grid s = ∑ u ∈ S_q, circlePhase ((u : ℝ) * θ_grid s) • Z (-u) := by
        simp only [Y_grid, S_q]
        rw [Finset.sum_image (fun x _ y _ h ↦ by omega)]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp
      simp_rw [hY_rewr]
      rw [sum_fin_circlePhase_norm_sq hK_pos S_q (fun u hu v hv ↦ by
        simp only [S_q, Finset.mem_image, Finset.mem_range] at hu hv
        rcases hu with ⟨qu, hqu, rfl⟩
        rcases hv with ⟨qv, hqv, rfl⟩
        dsimp [K]
        omega)]
      have hZ_sum : (∑ u ∈ S_q, ‖Z (-u)‖ ^ 2) ≤ (L : ℝ) * P := by
        simp only [S_q]
        rw [Finset.sum_image (fun x _ y _ h ↦ by omega)]
        calc
          (∑ q ∈ Finset.range L, ‖Z (-(-(q : ℤ)))‖ ^ 2)
            ≤ ∑ _ ∈ Finset.range L, P := by
                refine Finset.sum_le_sum fun q _ ↦ ?_
                simp [hZ.2 (q : ℤ)]
          _ = (L : ℝ) * P := by simp
      gcongr
    let Ψ_grid : Fin K → ProbL2 ℙ := fun s ↦
      slicePairing ℙ hT (∑ r ∈ S_lag, circlePhase ((r : ℝ) * θ_grid s) • d r) (Y_grid s)
    have hΨ_bound :
        (∑ s : Fin K, ‖Ψ_grid s‖ ^ 2) ≤ R * ((K : ℝ) * ((L : ℝ) * P)) := by
      calc
        (∑ s : Fin K, ‖Ψ_grid s‖ ^ 2)
          ≤ ∑ s : Fin K, R * ‖Y_grid s‖ ^ 2 := by
              refine Finset.sum_le_sum fun s _ ↦ ?_
              have h1 := norm_slicePairing_le ℙ hT
                (∑ r ∈ S_lag, circlePhase ((r : ℝ) * θ_grid s) • d r) (Y_grid s)
              have h2 : ‖∑ r ∈ S_lag, circlePhase ((r : ℝ) * θ_grid s) • d r‖ ^ 2 ≤ R := by
                rw [hpoly_eq]; exact hsup (θ_grid s)
              calc
                ‖Ψ_grid s‖ ^ 2 ≤ (‖∑ r ∈ S_lag, circlePhase ((r : ℝ) * θ_grid s) • d r‖ *
                    ‖Y_grid s‖) ^ 2 :=
                  sq_le_sq.mpr (by
                    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
                    exact h1)
                _ = ‖∑ r ∈ S_lag, circlePhase ((r : ℝ) * θ_grid s) • d r‖ ^ 2 *
                    ‖Y_grid s‖ ^ 2 := by ring
                _ ≤ R * ‖Y_grid s‖ ^ 2 := by gcongr
        _ = R * ∑ s : Fin K, ‖Y_grid s‖ ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ R * ((K : ℝ) * ((L : ℝ) * P)) := by gcongr
    let S_u : Finset ℤ := Finset.Icc (-((M : ℤ)) - (L : ℤ)) (N : ℤ)
    let W : ℤ → ProbL2 ℙ := fun u ↦
      ∑ r ∈ S_lag, if r - u ∈ Finset.Ico (0 : ℤ) (L : ℤ) then
        slicePairing ℙ hT (d r) (Z (r - u)) else 0
    have hΨ_expand (s : Fin K) :
        Ψ_grid s = ∑ u ∈ S_u, circlePhase ((u : ℝ) * θ_grid s) • W u := by
      dsimp only [Ψ_grid, Y_grid]
      have hleft :
          slicePairing ℙ hT (∑ r ∈ S_lag, circlePhase ((r : ℝ) * θ_grid s) • d r)
            (∑ q ∈ Finset.range L, circlePhase (-((q : ℤ) : ℝ) * θ_grid s) • Z (q : ℤ)) =
          ∑ r ∈ S_lag, ∑ q ∈ Finset.range L,
            circlePhase (((r - (q : ℤ) : ℤ) : ℝ) * θ_grid s) •
              slicePairing ℙ hT (d r) (Z (q : ℤ)) := by
        have h1 (v : SeqL2) :
            slicePairing ℙ hT v
              (∑ q ∈ Finset.range L, circlePhase (-((q : ℤ) : ℝ) * θ_grid s) • Z (q : ℤ)) =
            ∑ q ∈ Finset.range L,
              circlePhase (-((q : ℤ) : ℝ) * θ_grid s) • slicePairing ℙ hT v (Z (q : ℤ)) := by
          induction Finset.range L using Finset.induction_on with
          | empty =>
              simp only [Finset.sum_empty]
              have hcomp0 (n : ℕ) : pcComponentL2 ℙ T (0 : PeriodL2 ℙ T) n = 0 := by
                have hsq : ∑' m : ℕ, ‖pcComponentL2 ℙ T (0 : PeriodL2 ℙ T) m‖ ^ 2 = 0 := by
                  rw [← norm_sq_periodL2_eq_tsum_pcComponentL2 ℙ hT 0]
                  simp
                have h0 : ‖pcComponentL2 ℙ T (0 : PeriodL2 ℙ T) n‖ ^ 2 = 0 :=
                  le_antisymm
                    ((summable_norm_sq_pcComponentL2 ℙ hT 0).le_tsum n (fun _ _ ↦ sq_nonneg _)
                      |>.trans_eq hsq)
                    (sq_nonneg _)
                exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
              simp [slicePairing, hcomp0]
          | insert a s' ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, slicePairing_add_right,
                slicePairing_smul_right, ih]
        have h2 (X : PeriodL2 ℙ T) :
            slicePairing ℙ hT (∑ r ∈ S_lag, circlePhase ((r : ℝ) * θ_grid s) • d r) X =
            ∑ r ∈ S_lag, circlePhase ((r : ℝ) * θ_grid s) • slicePairing ℙ hT (d r) X := by
          induction S_lag using Finset.induction_on with
          | empty => simp [slicePairing_zero_left]
          | insert a s' ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, slicePairing_add_left,
                slicePairing_smul_left, ih]
        rw [h2]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [h1, Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [smul_smul, ← circlePhase_add]
        congr 2
        push_cast
        ring
      rw [hleft]
      simp_rw [W, Finset.smul_sum, smul_ite, smul_zero]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      refine Finset.sum_bij_ne_zero (fun q _ _ ↦ r - (q : ℤ))
        (fun q hq _ ↦ by
          simp only [Finset.mem_range] at hq
          simp only [S_lag, S_u, Finset.mem_Icc] at hr ⊢
          omega)
        (fun _ _ _ _ _ _ h ↦ by omega)
        (fun u hu hne ↦ by
          have hmem : r - u ∈ Finset.Ico (0 : ℤ) (L : ℤ) := by
            by_contra hnot
            simp [hnot] at hne
          simp only [Finset.mem_Ico] at hmem
          refine ⟨(r - u).toNat, Finset.mem_range.mpr (by omega), ?_, ?_⟩
          · have hsub : r - (((r - u).toNat : ℕ) : ℤ) = u := by omega
            have hnat : (((r - u).toNat : ℕ) : ℤ) = r - u := by omega
            intro h0
            rw [hsub, hnat] at h0
            exact hne (by rw [ite_eq_left (Finset.mem_Ico.mpr hmem)]; exact h0)
          · omega)
        (fun q hq _ ↦ by
          simp only [Finset.mem_range] at hq
          have hmem : r - (r - (q : ℤ)) ∈ Finset.Ico (0 : ℤ) (L : ℤ) :=
            Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hsub : r - (r - (q : ℤ)) = (q : ℤ) := by ring
          rw [ite_eq_left hmem, hsub])
    simp_rw [hΨ_expand] at hΨ_bound
    rw [sum_fin_circlePhase_norm_sq hK_pos S_u (fun u hu v hv ↦ by
      simp only [S_u, Finset.mem_Icc] at hu hv
      dsimp [K]
      omega)] at hΨ_bound
    have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hW_sum_le : (∑ u ∈ S_u, ‖W u‖ ^ 2) ≤ (L : ℝ) * (P * R) := by
      have h1 : (K : ℝ) * (∑ u ∈ S_u, ‖W u‖ ^ 2) ≤ (K : ℝ) * ((L : ℝ) * (P * R)) := by
        linarith
      exact le_of_mul_le_mul_left h1 hK_real_pos
    let S_int : Finset ℤ := Finset.Icc (-((L : ℤ)) + 1 + (N : ℤ)) (-((M : ℤ)))
    have hS_sub : S_int ⊆ S_u := by
      intro u hu
      simp only [S_int, S_u, Finset.mem_Icc] at hu ⊢
      omega
    have hS_card : S_int.card = L - (N + M) := by
      simp only [S_int, Int.card_Icc]
      omega
    have hW_int (u : ℤ) (hu : u ∈ S_int) :
        ‖W u‖ ^ 2 = mseFunctional ℙ (finFunctional ℙ hT N a Z) (finCausalEst ℙ hT M c Z) := by
      simp only [S_int, Finset.mem_Icc] at hu
      have hWu : W u = ∑ r ∈ S_lag, slicePairing ℙ hT (d r) (Z (r + (-u))) := by
        dsimp only [W]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        simp only [S_lag, Finset.mem_Icc] at hr
        have hmem : r - u ∈ Finset.Ico (0 : ℤ) (L : ℤ) :=
          Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        rw [ite_eq_left hmem]
        congr 2
      rw [mseFunctional, herr_eq, hWu]
      exact norm_sq_sum_slicePairing_shift ℙ hT hZ.1 S_lag d (-u)
    have hlow :
        ((L - (N + M) : ℕ) : ℝ) *
          mseFunctional ℙ (finFunctional ℙ hT N a Z) (finCausalEst ℙ hT M c Z) ≤
          ∑ u ∈ S_u, ‖W u‖ ^ 2 := by
      calc
        ((L - (N + M) : ℕ) : ℝ) *
            mseFunctional ℙ (finFunctional ℙ hT N a Z) (finCausalEst ℙ hT M c Z)
          = ∑ u ∈ S_int, ‖W u‖ ^ 2 := by
              rw [Finset.sum_congr rfl hW_int, Finset.sum_const, hS_card, nsmul_eq_mul]
        _ ≤ ∑ u ∈ S_u, ‖W u‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ ↦ sq_nonneg _)
    linarith
  let E_mse : ℝ := mseFunctional ℙ (finFunctional ℙ hT N a Z) (finCausalEst ℙ hT M c Z)
  have hlim_lhs :
      Tendsto (fun L : ℕ ↦ ((L - (N + M) : ℕ) : ℝ) / (L : ℝ) * E_mse)
        atTop (nhds E_mse) := by
    have hratio : Tendsto (fun L : ℕ ↦ ((L - (N + M) : ℕ) : ℝ) / (L : ℝ)) atTop (nhds 1) := by
      have hsub :
          ∀ᶠ L : ℕ in atTop,
            ((L - (N + M) : ℕ) : ℝ) / (L : ℝ) = 1 - ((N + M : ℕ) : ℝ) / (L : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop (N + M + 1)] with L hL
        have hL_pos : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
        rw [Nat.cast_sub (by omega)]
        field_simp [hL_pos]
      rw [tendsto_congr' hsub]
      have h0 : Tendsto (fun L : ℕ ↦ ((N + M : ℕ) : ℝ) / (L : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    simpa using hratio.mul (tendsto_const_nhds (x := E_mse))
  refine le_of_tendsto' hlim_lhs fun L ↦ ?_
  by_cases hL : N + M + 1 ≤ L
  · have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_mul_eq_mul_div, div_le_iff₀ hL_pos]
    linarith [hcesaro L hL]
  · have hzero : L - (N + M) = 0 := by omega
    rw [hzero]
    simp only [Nat.cast_zero, zero_div, zero_mul]
    positivity

end SpectralUpperBound

end Papers.arxiv_2510_14033
