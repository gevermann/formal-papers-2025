module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinay Kanakeri, Aritra Mitra,
   "Boosting-Enabled Robust System Identification of Partially Observed LTI Systems Under
   Heavy-Tailed Noise", arXiv:2504.18444 (v1), https://arxiv.org/abs/2504.18444. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18444.BoostingMain

/-!
# Source-Errata Probabilistic Counterexamples and Non-Degenerate MIMO Non-Vacuity Witness

This module provides:
1. **Probabilistic counterexamples backing Erratum 1** (`\label{lemma:boosting}`, Section 4
L337–365):
   - `Papers.arxiv_2504_18444.lemma_boosting_unscaled_counterexample`: in the small-$\delta$
     regime $\delta = e^{-1} \le e^{-1/32}$ with $K = \lceil 32 \log(1/\delta) \rceil = 32$ and
     $N = M K$, fixed pre-boosting constants $C_1, C_2$ without the boosting factor
     $3\sqrt{K / \log(1/\delta)}$ fail in **spectral norm** with success probability
     $0 < 1 - \delta$.
   - `Papers.arxiv_2504_18444.lemma_boosting_large_K_counterexample`: for any fixed universal
     multiplier $c > 0$ and $\delta = e^{-1} \le e^{-1/32}$, allowing arbitrary
     $K \ge \lceil 32 \log(1/\delta) \rceil$ (instead of $K = \lceil 32 \log(1/\delta) \rceil$)
     fails in **spectral norm** with success probability $0 < 1 - \delta$ once $K$ is sufficiently
     large.
2. **Genuine probabilistic counterexample backing Erratum 2** (`\label{thm:markov_parameters}`,
Section 4 L281–294):
   - `Papers.arxiv_2504_18444.thm_markov_parameters_large_delta_counterexample`: for any positive
     universal constants $c_1, c_2, c_4 > 0$, constructs a concrete Rademacher probability space
     $(\Omega, P)$, odd rollout count $M = 2\lceil c_4 \rceil + 1$, $K = 1$, $N = M$, and LTI
     system satisfying **all** hypotheses of Theorem 1 with $\delta \in (e^{-1/32}, 1)$ and
     $K = \lceil 32 \log(1/\delta) \rceil = 1$, for which the boosted OLS error satisfies
     $\|\hat{G}(\omega) - G\|_2 \ge 1/M > \mathrm{Err}(\delta)$ everywhere, yielding
     $\mathbb{P}(\|\hat{G} - G\|_2 \le \mathrm{Err}(\delta)) = 0 < 1 - \delta$.
3. **Non-degenerate multi-step MIMO joint non-vacuity witness** for Theorem 1:
   - `Papers.arxiv_2504_18444.exists_heavy_tailed_lti_sysid_witness`: constructs a concrete
     probability space $(\Omega, P)$ and $2$-step MIMO LTI system ($T = 2$, $n = m = p = 2$,
     $A = B = C = D = I_2$, $F \ne 0$, $C_2 > 0$, $K = 32$, $M = 4608$, $N = 147456$,
     $\delta = e^{-1}$) satisfying all hypotheses of `thm_markov_parameters` jointly with
     non-trivial state evolution, process noise transfer, off-diagonal covariance orthogonality,
     and cross-time independence.

## Main declarations

- `Papers.arxiv_2504_18444.lemma_boosting_unscaled_counterexample`
- `Papers.arxiv_2504_18444.lemma_boosting_large_K_counterexample`
- `Papers.arxiv_2504_18444.thm_markov_parameters_large_delta_counterexample`
- `Papers.arxiv_2504_18444.exists_heavy_tailed_lti_sysid_witness`

## Source correspondence

- `arXiv_V1.tex` (`arXiv:2504.18444v1`):
  - Lemma 4 (`\label{lemma:boosting}`, L337–365):
    `lemma_boosting_unscaled_counterexample`, `lemma_boosting_large_K_counterexample`.
  - Theorem 1 (`\label{thm:markov_parameters}`, L281–294):
    `thm_markov_parameters_large_delta_counterexample`, `exists_heavy_tailed_lti_sysid_witness`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix BigOperators RealInnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_18444

/-! ### 1. Erratum 1 Counterexamples (Lemma 4) -/

section ErratumOneCounterexamples

private lemma spectralNorm_eq_abs_one_by_one (X : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ) :
    spectralNorm X = |X 0 (0, 0)| := by
  have hfrob : ‖X‖ = |X 0 (0, 0)| := by
    have hsq : ‖X‖ ^ 2 = |X 0 (0, 0)| ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq]
      simp [sq_abs, Fintype.sum_prod_type]
    nlinarith [norm_nonneg X, abs_nonneg (X 0 (0, 0))]
  have hle₁ : spectralNorm X ≤ ‖X‖ := spectralNorm_le_frobenius_norm X
  have hle₂ : ‖X‖ ≤ spectralNorm X := by
    have h := frobenius_norm_le_sqrt_card_rows_mul_spectralNorm X
    simpa [Fintype.card_fin] using h
  linarith

private lemma iIndepFun_const_dirac {ι β : Type*} [MeasurableSpace β]
    (f : ι → β) :
    iIndepFun (fun i (_ : PUnit) ↦ f i) (Measure.dirac PUnit.unit) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _hsets
  by_cases hall : ∀ i ∈ S, f i ∈ sets i
  · have hL : (⋂ i ∈ S, (fun _ : PUnit ↦ f i) ⁻¹' sets i) = Set.univ := by
      ext ⟨⟩
      simpa only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true] using hall
    rw [hL, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
      Pi.one_apply]
    symm
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hi_eq : (fun _ : PUnit ↦ f i) ⁻¹' sets i = Set.univ := by
      ext ⟨⟩
      simp [hall i hi]
    rw [hi_eq, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
      Pi.one_apply]
  · push Not at hall
    rcases hall with ⟨i₀, hi₀, hnot⟩
    have hL : (⋂ i ∈ S, (fun _ : PUnit ↦ f i) ⁻¹' sets i) = ∅ := by
      ext ⟨⟩
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨i₀, hi₀, hnot⟩
    have hR : (fun _ : PUnit ↦ f i₀) ⁻¹' sets i₀ = ∅ := by
      ext ⟨⟩
      simp [hnot]
    rw [hL, measure_empty]
    symm
    exact Finset.prod_eq_zero hi₀ (by rw [hR, measure_empty])

/-- **Counterexample 1a (Source Erratum in Lemma 4)**:
even in the small-failure-probability regime $\delta = e^{-1} \le e^{-1/32}$ with
$K = \lceil 32 \log(1/\delta) \rceil = 32$ and $N = M K$, if $C_1 = 2\sqrt{3}\,T^{1.5}\sqrt{pm}$
and $C_2 = 2\sqrt{3}\,\|F\|_2 T^{2.5}\sqrt{nm}$ are kept from `\label{eqn:bound_before_boosting}`
without absorbing the boosting factor $3\sqrt{K / \log(1/\delta)}$, there exists a concrete
probability space $(\Omega, P)$ and $K$ mutually independent bucket estimators
$\hat{G}_1, \ldots, \hat{G}_K$ satisfying the $q = 1/8$ single-bucket spectral-norm bound with
failure probability $0 \le 1/8$, while the geometric median $\hat{G}$ violates the unscaled
**spectral-norm** bound `\label{eqn:boosting_lemma}` everywhere, giving success probability
$0 < 1 - \delta$. -/
theorem lemma_boosting_unscaled_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (K M N T n m p : ℕ) (_ : NeZero K) (_ : NeZero M) (_ : NeZero T)
      (_ : NeZero n) (_ : NeZero m) (_ : NeZero p)
      (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
      (σ_u σ_v σ_w δ : ℝ)
      (G_hat : Fin K → Ω → Matrix (Fin p) (Fin T × Fin m) ℝ)
      (G_med : Ω → Matrix (Fin p) (Fin T × Fin m) ℝ),
      0 < σ_u ∧ 0 < σ_v ∧ 0 < σ_w ∧ 0 < δ ∧ δ ≤ Real.exp (-1 / 32) ∧
      K = Nat.ceil (32 * Real.log (1 / δ)) ∧ N = M * K ∧
      iIndepFun (fun j ω (r : Fin p) (c : Fin T × Fin m) ↦ G_hat j ω r c) P ∧
      (∀ j r c, Measurable (fun ω ↦ G_hat j ω r c)) ∧
      (∀ ω, G_med ω ∈ empiricalFrechetMedianSet (fun j ↦ G_hat j ω)) ∧
      (∀ j : Fin K,
        P.real {ω |
          Real.sqrt (8 / (M : ℝ)) *
            ((σ_v * markovConstC1 (2 * Real.sqrt 3) T p m +
              σ_w * markovConstC2 (2 * Real.sqrt 3) A C T m) / σ_u) <
            spectralNorm (G_hat j ω - markovParameters A B C D T)} ≤ 1 / 8) ∧
      P.real {ω |
        spectralNorm (G_med ω - markovParameters A B C D T) ≤
          ((σ_v * markovConstC1 (2 * Real.sqrt 3) T p m +
              σ_w * markovConstC2 (2 * Real.sqrt 3) A C T m) / σ_u) *
            Real.sqrt ((p : ℝ) * Real.log (1 / δ) / (N : ℝ))} < 1 - δ := by
  let _ : InnerProductSpace ℝ (Matrix (Fin 1) (Fin 1 × Fin 1) ℝ) :=
    Matrix.frobeniusInnerProductSpace
  let C₁ : ℝ := markovConstC1 (2 * Real.sqrt 3) 1 1 1
  let ε : ℝ := Real.sqrt 8 * C₁
  let X₀ : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := fun _ _ ↦ ε
  let Z₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hG_zero : markovParameters Z₁ Z₁ Z₁ Z₁ 1 = 0 := by
    ext r ka
    rw [markovParameters_apply]
    simp [Z₁]
  have hF_zero : noiseTransferMatrix Z₁ Z₁ 1 = 0 := by
    ext r ka
    rw [noiseTransferMatrix_apply]
    simp
  have hC₂_zero : markovConstC2 (2 * Real.sqrt 3) Z₁ Z₁ 1 1 = 0 := by
    rw [markovConstC2_def, hF_zero, spectralNorm_zero]
    ring
  have hC₁_pos : 0 < C₁ := by
    dsimp only [C₁]
    rw [markovConstC1_def]
    positivity
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hX₀_spec : spectralNorm X₀ = ε := by
    rw [spectralNorm_eq_abs_one_by_one]
    exact abs_of_pos hε_pos
  let P₀ : Measure PUnit := Measure.dirac PUnit.unit
  refine ⟨PUnit, inferInstance, P₀, inferInstance,
    32, 1, 32, 1, 1, 1, 1, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, Z₁, Z₁, Z₁, Z₁, 1, 1, 1, Real.exp (-1),
    fun _ _ ↦ X₀, fun _ ↦ X₀, zero_lt_one, zero_lt_one, zero_lt_one, Real.exp_pos (-1),
    Real.exp_le_exp.mpr (by norm_num), ?_, by rfl, ?_, fun _ _ _ ↦ measurable_const, ?_, ?_, ?_⟩
  · rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    norm_num
  · exact iIndepFun_const_dirac (fun (_ : Fin 32) (r : Fin 1) (c : Fin 1 × Fin 1) ↦ X₀ r c)
  · intro _ω
    rw [mem_empiricalFrechetMedianSet_iff_sum_le]
    intro z
    simp only [dist_self, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  · intro _j
    have hempty :
        {ω : PUnit |
          Real.sqrt (8 / ((1 : ℕ) : ℝ)) *
            ((1 * markovConstC1 (2 * Real.sqrt 3) 1 1 1 +
              1 * markovConstC2 (2 * Real.sqrt 3) Z₁ Z₁ 1 1) / 1) <
            spectralNorm (X₀ - markovParameters Z₁ Z₁ Z₁ Z₁ 1)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [hG_zero, sub_zero, hC₂_zero, hX₀_spec]
      simp [ε, C₁]
    rw [hempty, measureReal_empty]
    norm_num
  · have hempty :
        {ω : PUnit |
          spectralNorm (X₀ - markovParameters Z₁ Z₁ Z₁ Z₁ 1) ≤
            ((1 * markovConstC1 (2 * Real.sqrt 3) 1 1 1 +
                1 * markovConstC2 (2 * Real.sqrt 3) Z₁ Z₁ 1 1) / 1) *
              Real.sqrt (((1 : ℕ) : ℝ) * Real.log (1 / Real.exp (-1)) / ((32 : ℕ) : ℝ))} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_le]
      rw [hG_zero, sub_zero, hC₂_zero, hX₀_spec, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
      dsimp only [ε]
      have hlt_sqrt : Real.sqrt (((1 : ℕ) : ℝ) * 1 / ((32 : ℕ) : ℝ)) < Real.sqrt 8 :=
        Real.sqrt_lt_sqrt (by positivity) (by norm_num)
      have h1 : ((1 : ℝ) * C₁ + 1 * 0) / 1 = C₁ := by ring
      rw [h1]
      nlinarith
    rw [hempty, measureReal_empty]
    have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith

/-- **Counterexample 1b (Source Erratum in Lemma 4 for arbitrary
$K \ge \lceil 32\log(1/\delta)\rceil$)**:
for **any** fixed universal multiplier $c > 0$, even in the small-failure-probability regime
$\delta = e^{-1} \le e^{-1/32}$, allowing $K \ge \lceil 32 \log(1/\delta) \rceil$ (as stated in
`arXiv_V1.tex` L338) rather than $K = \lceil 32 \log(1/\delta) \rceil$ fails in **spectral norm**
for sufficiently large $K$: there exist a probability space $(\Omega, P)$ and $K$ independent
bucket estimators satisfying the $q = 1/8$ pre-boosting bound whose geometric median violates
$\|\hat{G} - G\|_2 \le c \frac{\sigma_v C_1 + \sigma_w C_2}{\sigma_u}
\sqrt{\frac{p \log(1/\delta)}{N}}$ everywhere, giving success probability $0 < 1 - \delta$. -/
theorem lemma_boosting_large_K_counterexample {c : ℝ} (hc : 0 < c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (K M N T n m p : ℕ) (_ : NeZero K) (_ : NeZero M) (_ : NeZero T)
      (_ : NeZero n) (_ : NeZero m) (_ : NeZero p)
      (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
      (σ_u σ_v σ_w δ : ℝ)
      (G_hat : Fin K → Ω → Matrix (Fin p) (Fin T × Fin m) ℝ)
      (G_med : Ω → Matrix (Fin p) (Fin T × Fin m) ℝ),
      0 < σ_u ∧ 0 < σ_v ∧ 0 < σ_w ∧ 0 < δ ∧ δ ≤ Real.exp (-1 / 32) ∧
      Nat.ceil (32 * Real.log (1 / δ)) ≤ K ∧ N = M * K ∧
      iIndepFun (fun j ω (r : Fin p) (c : Fin T × Fin m) ↦ G_hat j ω r c) P ∧
      (∀ j r c, Measurable (fun ω ↦ G_hat j ω r c)) ∧
      (∀ ω, G_med ω ∈ empiricalFrechetMedianSet (fun j ↦ G_hat j ω)) ∧
      (∀ j : Fin K,
        P.real {ω |
          Real.sqrt (8 / (M : ℝ)) *
            ((σ_v * markovConstC1 (2 * Real.sqrt 3) T p m +
              σ_w * markovConstC2 (2 * Real.sqrt 3) A C T m) / σ_u) <
            spectralNorm (G_hat j ω - markovParameters A B C D T)} ≤ 1 / 8) ∧
      P.real {ω |
        spectralNorm (G_med ω - markovParameters A B C D T) ≤
          c * ((σ_v * markovConstC1 (2 * Real.sqrt 3) T p m +
                σ_w * markovConstC2 (2 * Real.sqrt 3) A C T m) / σ_u) *
            Real.sqrt ((p : ℝ) * Real.log (1 / δ) / (N : ℝ))} < 1 - δ := by
  let _ : InnerProductSpace ℝ (Matrix (Fin 1) (Fin 1 × Fin 1) ℝ) :=
    Matrix.frobeniusInnerProductSpace
  let K : ℕ := max 32 (Nat.ceil (c ^ 2) + 1)
  have hK_ge_32 : 32 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by omega
  have : NeZero K := ⟨hK_pos.ne'⟩
  have hK_gt_c2 : c ^ 2 < (K : ℝ) := by
    have h1 : Nat.ceil (c ^ 2) + 1 ≤ K := le_max_right _ _
    have h2 : c ^ 2 ≤ (Nat.ceil (c ^ 2) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (c ^ 2) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast h1
    linarith
  let C₁ : ℝ := markovConstC1 (2 * Real.sqrt 3) 1 1 1
  let ε : ℝ := Real.sqrt 8 * C₁
  let X₀ : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := fun _ _ ↦ ε
  let Z₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hG_zero : markovParameters Z₁ Z₁ Z₁ Z₁ 1 = 0 := by
    ext r ka
    rw [markovParameters_apply]
    simp [Z₁]
  have hF_zero : noiseTransferMatrix Z₁ Z₁ 1 = 0 := by
    ext r ka
    rw [noiseTransferMatrix_apply]
    simp
  have hC₂_zero : markovConstC2 (2 * Real.sqrt 3) Z₁ Z₁ 1 1 = 0 := by
    rw [markovConstC2_def, hF_zero, spectralNorm_zero]
    ring
  have hC₁_pos : 0 < C₁ := by
    dsimp only [C₁]
    rw [markovConstC1_def]
    positivity
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hX₀_spec : spectralNorm X₀ = ε := by
    rw [spectralNorm_eq_abs_one_by_one]
    exact abs_of_pos hε_pos
  let P₀ : Measure PUnit := Measure.dirac PUnit.unit
  refine ⟨PUnit, inferInstance, P₀, inferInstance,
    K, 1, 1 * K, 1, 1, 1, 1, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, Z₁, Z₁, Z₁, Z₁, 1, 1, 1, Real.exp (-1),
    fun _ _ ↦ X₀, fun _ ↦ X₀, zero_lt_one, zero_lt_one, zero_lt_one, Real.exp_pos (-1),
    Real.exp_le_exp.mpr (by norm_num), ?_, rfl, ?_, fun _ _ _ ↦ measurable_const, ?_, ?_, ?_⟩
  · rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    have hceil : Nat.ceil (32 * (1 : ℝ)) = 32 := by norm_num
    rw [hceil]
    exact hK_ge_32
  · exact iIndepFun_const_dirac (fun (_ : Fin K) (r : Fin 1) (c : Fin 1 × Fin 1) ↦ X₀ r c)
  · intro _ω
    rw [mem_empiricalFrechetMedianSet_iff_sum_le]
    intro z
    simp only [dist_self, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  · intro _j
    have hempty :
        {ω : PUnit |
          Real.sqrt (8 / ((1 : ℕ) : ℝ)) *
            ((1 * markovConstC1 (2 * Real.sqrt 3) 1 1 1 +
              1 * markovConstC2 (2 * Real.sqrt 3) Z₁ Z₁ 1 1) / 1) <
            spectralNorm (X₀ - markovParameters Z₁ Z₁ Z₁ Z₁ 1)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [hG_zero, sub_zero, hC₂_zero, hX₀_spec]
      simp [ε, C₁]
    rw [hempty, measureReal_empty]
    norm_num
  · have hempty :
        {ω : PUnit |
          spectralNorm (X₀ - markovParameters Z₁ Z₁ Z₁ Z₁ 1) ≤
            c * ((1 * markovConstC1 (2 * Real.sqrt 3) 1 1 1 +
                  1 * markovConstC2 (2 * Real.sqrt 3) Z₁ Z₁ 1 1) / 1) *
              Real.sqrt (((1 : ℕ) : ℝ) * Real.log (1 / Real.exp (-1)) / ((1 * K : ℕ) : ℝ))} =
          ∅ := by
      ext ω
      simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_le]
      rw [hG_zero, sub_zero, hC₂_zero, hX₀_spec, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
      dsimp only [ε]
      have h1 : ((1 : ℝ) * C₁ + 1 * 0) / 1 = C₁ := by ring
      rw [h1]
      have hc_lt_sqrtK : c < Real.sqrt (K : ℝ) := by
        rw [← Real.sqrt_sq hc.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg c) hK_gt_c2
      have hprod_lt_one : c * Real.sqrt (((1 : ℕ) : ℝ) * 1 / ((1 * K : ℕ) : ℝ)) < 1 := by
        have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK_pos)
        have heq : Real.sqrt (((1 : ℕ) : ℝ) * 1 / ((1 * K : ℕ) : ℝ)) = (Real.sqrt (K : ℝ))⁻¹ := by
          simp only [Nat.cast_one, one_mul, one_div, Real.sqrt_inv]
        rw [heq]
        calc
          c * (Real.sqrt (K : ℝ))⁻¹ < Real.sqrt (K : ℝ) * (Real.sqrt (K : ℝ))⁻¹ :=
            mul_lt_mul_of_pos_right hc_lt_sqrtK (inv_pos.mpr hsqrtK_pos)
          _ = 1 := mul_inv_cancel₀ hsqrtK_pos.ne'
      have h1_lt_sqrt8 : (1 : ℝ) < Real.sqrt 8 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      have hcoef_lt : c * Real.sqrt (((1 : ℕ) : ℝ) * 1 / ((1 * K : ℕ) : ℝ)) < Real.sqrt 8 :=
        hprod_lt_one.trans h1_lt_sqrt8
      nlinarith
    rw [hempty, measureReal_empty]
    have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith

end ErratumOneCounterexamples

/-! ### 2. Erratum 2 Genuine Probabilistic Counterexample (Theorem 1 as $\delta \to 1^-$) -/

section ErratumTwoCounterexample

private def radMeasure : Measure Bool :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac true) + ((1 / 2 : ℝ≥0∞) • Measure.dirac false)

private lemma isProbabilityMeasure_radMeasure : IsProbabilityMeasure radMeasure := by
  refine ⟨?_⟩
  simp only [radMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
    Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

private instance instIsProbabilityMeasureRadMeasure : IsProbabilityMeasure radMeasure :=
  isProbabilityMeasure_radMeasure

private def radVal (b : Bool) : ℝ := if b then 1 else -1

private def radInt (b : Bool) : ℤ := if b then 1 else -1

private lemma radVal_eq_cast_radInt (b : Bool) : radVal b = (radInt b : ℝ) := by
  cases b <;> simp [radVal, radInt]

private lemma radVal_sq (b : Bool) : (radVal b) ^ 2 = 1 := by
  cases b <;> norm_num [radVal]

private lemma radVal_pow_four (b : Bool) : (radVal b) ^ 4 = 1 := by
  cases b <;> norm_num [radVal]

private lemma integral_radMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂radMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ ∞ := by simp
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (a := true) (by simp)).smul_measure hhalf_ne
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (a := false) (by simp)).smul_measure hhalf_ne
  rw [radMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp

private lemma odd_sum_radInt {M : ℕ} (hM : Odd M) (f : Fin M → Bool) :
    Odd (∑ l : Fin M, radInt (f l)) := by
  have hmod : (∑ l : Fin M, radInt (f l)) % 2 = (M : ℤ) % 2 := by
    have hcongr : ∑ l : Fin M, (radInt (f l) % 2) = ∑ _l : Fin M, (1 : ℤ) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      cases f l <;> decide
    rw [Finset.sum_int_mod, hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rcases hM with ⟨k, rfl⟩
  rw [Int.odd_iff, hmod]
  omega

private lemma one_le_abs_sum_radVal_mul {M : ℕ} (hM : Odd M) (f g : Fin M → Bool) :
    (1 : ℝ) ≤ |∑ l : Fin M, radVal (f l) * radVal (g l)| := by
  let fg : Fin M → Bool := fun l ↦ (f l == g l)
  have hfg : ∀ l : Fin M, radVal (f l) * radVal (g l) = (radInt (fg l) : ℝ) := by
    intro l
    cases h1 : f l <;> cases h2 : g l <;> simp [radVal, radInt, fg, h1, h2]
  have hsum_eq :
      (∑ l : Fin M, radVal (f l) * radVal (g l)) = ((∑ l : Fin M, radInt (fg l) : ℤ) : ℝ) := by
    simp only [hfg, Int.cast_sum]
  have hodd : Odd (∑ l : Fin M, radInt (fg l)) := odd_sum_radInt hM fg
  have hne : (∑ l : Fin M, radInt (fg l)) ≠ 0 := by
    intro h0
    rw [h0] at hodd
    exact Int.not_odd_zero hodd
  have habs_int : (1 : ℤ) ≤ |∑ l : Fin M, radInt (fg l)| := Int.one_le_abs hne
  rw [hsum_eq, ← Int.cast_abs]
  exact_mod_cast habs_int

private lemma iIndepFun_fin_one {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : Fin 1 → Ω → β) :
    iIndepFun f P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _hsets
  have hS : S = ∅ ∨ S = {0} := by
    by_cases h0 : (0 : Fin 1) ∈ S
    · right
      ext x
      rw [Fin.eq_zero x]
      simp [h0]
    · left
      ext x
      rw [Fin.eq_zero x]
      simp [h0]
  rcases hS with rfl | rfl
  · simp
  · simp

private lemma empiricalFrechetMedianSet_fin_one_eq {E : Type*} [MetricSpace E]
    (x : Fin 1 → E) {y : E} (hy : y ∈ empiricalFrechetMedianSet x) :
    y = x 0 := by
  have hle := mem_empiricalFrechetMedianSet_iff_sum_le.mp hy (x 0)
  simp only [Fin.sum_univ_one, dist_self] at hle
  exact dist_le_zero.mp hle

private lemma isSecondMomentSeq_rademacher {M : ℕ}
    (sel : Fin M → (Fin M ⊕ Fin M ⊕ Fin M)) (hsel : Function.Injective sel) :
    let P : Measure ((Fin M ⊕ Fin M ⊕ Fin M) → Bool) := Measure.pi fun _ ↦ radMeasure
    IsSecondMomentSeq P
      (fun ω (l : Fin M) (_t : Fin 1) (_a : Fin 1) ↦ radVal (ω (sel l))) 1 := by
  let P : Measure ((Fin M ⊕ Fin M ⊕ Fin M) → Bool) := Measure.pi fun _ ↦ radMeasure
  have hind_all : iIndepFun (fun idx ω ↦ radVal (ω idx)) P :=
    iIndepFun_pi (μ := fun _ ↦ radMeasure) (X := fun _ b ↦ radVal b)
      (fun _ ↦ (measurable_of_finite _).aemeasurable)
  have hmp : ∀ idx, MeasurePreserving (fun ω : (Fin M ⊕ Fin M ⊕ Fin M) → Bool ↦ ω idx) P
      radMeasure := fun idx ↦ measurePreserving_eval (fun _ ↦ radMeasure) idx
  rw [isSecondMomentSeq_def]
  refine ⟨zero_le_one,
    fun l _ _ ↦ (measurable_of_finite radVal).comp (measurable_pi_apply (sel l)),
    fun l _ _ ↦ ?_,
    fun l _ _ ↦ ?_,
    fun l _ a b ↦ ?_,
    ?_, ?_⟩
  · refine MemLp.of_bound
      ((measurable_of_finite radVal).comp (measurable_pi_apply (sel l))).aestronglyMeasurable 1 ?_
    exact ae_of_all P fun ω ↦ by cases ω (sel l) <;> norm_num [radVal]
  · have hint_eq : ∫ ω, radVal (ω (sel l)) ∂P = ∫ b, radVal b ∂radMeasure := by
      rw [← (hmp (sel l)).map_eq, integral_map (measurable_pi_apply (sel l)).aemeasurable
        (measurable_of_finite radVal).aestronglyMeasurable]
    rw [hint_eq, integral_radMeasure]
    norm_num [radVal]
  · rw [Subsingleton.elim a b]
    simp only [↓reduceIte, one_pow]
    have heq :
        (fun ω : (Fin M ⊕ Fin M ⊕ Fin M) → Bool ↦ radVal (ω (sel l)) * radVal (ω (sel l))) =
          fun _ ↦ (1 : ℝ) := by
      ext ω
      rw [← sq, radVal_sq]
    rw [heq, integral_const, probReal_univ, smul_eq_mul, mul_one]
  · have hind_l : iIndepFun (fun l ω ↦ radVal (ω (sel l))) P := hind_all.precomp hsel
    have hφ : Measurable (fun (x : ℝ) (_t : Fin 1) (_a : Fin 1) ↦ x) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_id
    exact hind_l.comp (fun _ x (_t : Fin 1) (_a : Fin 1) ↦ x) (fun _ ↦ hφ)
  · have hlt_inj : Function.Injective (fun lt : Fin M × Fin 1 ↦ sel lt.1) := by
      intro lt₁ lt₂ h
      exact Prod.ext (hsel h) (Subsingleton.elim lt₁.2 lt₂.2)
    have hind_lt : iIndepFun (fun (lt : Fin M × Fin 1) ω ↦ radVal (ω (sel lt.1))) P :=
      hind_all.precomp hlt_inj
    have hψ : Measurable (fun (x : ℝ) (_a : Fin 1) ↦ x) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    exact hind_lt.comp (fun _ x (_a : Fin 1) ↦ x) (fun _ ↦ hψ)

private lemma areMutuallyIndepSeqs_rademacher {M : ℕ}
    (sel₁ sel₂ : Fin M → (Fin M ⊕ Fin M ⊕ Fin M))
    (hsel₁ : Function.Injective sel₁) (hsel₂ : Function.Injective sel₂)
    (hdisj : ∀ l₁ l₂, sel₁ l₁ ≠ sel₂ l₂) :
    let P : Measure ((Fin M ⊕ Fin M ⊕ Fin M) → Bool) := Measure.pi fun _ ↦ radMeasure
    AreMutuallyIndepSeqs P
      (fun ω (l : Fin M) (_t : Fin 1) (_a : Fin 1) ↦ radVal (ω (sel₁ l)))
      (fun ω (l : Fin M) (_t : Fin 1) (_a : Fin 1) ↦ radVal (ω (sel₂ l))) := by
  let P : Measure ((Fin M ⊕ Fin M ⊕ Fin M) → Bool) := Measure.pi fun _ ↦ radMeasure
  have hind_all : iIndepFun (fun idx ω ↦ radVal (ω idx)) P :=
    iIndepFun_pi (μ := fun _ ↦ radMeasure) (X := fun _ b ↦ radVal b)
      (fun _ ↦ (measurable_of_finite _).aemeasurable)
  rw [areMutuallyIndepSeqs_def]
  have hjoint_inj :
      Function.Injective
        (Sum.elim (fun lt : Fin M × Fin 1 ↦ sel₁ lt.1)
          (fun lt : Fin M × Fin 1 ↦ sel₂ lt.1)) := by
    rintro (lt₁ | lt₁) (lt₂ | lt₂) h
    · exact congrArg Sum.inl (Prod.ext (hsel₁ h) (Subsingleton.elim lt₁.2 lt₂.2))
    · exact False.elim (hdisj lt₁.1 lt₂.1 h)
    · exact False.elim (hdisj lt₂.1 lt₁.1 h.symm)
    · exact congrArg Sum.inr (Prod.ext (hsel₂ h) (Subsingleton.elim lt₁.2 lt₂.2))
  refine ⟨fun l₁ _t₁ l₂ _t₂ ↦ ?_, fun a b ↦ ?_⟩
  · have hscalar :
        IndepFun (fun ω ↦ radVal (ω (sel₁ l₁))) (fun ω ↦ radVal (ω (sel₂ l₂))) P :=
      hind_all.indepFun (hdisj l₁ l₂)
    have hψ : Measurable (fun (x : ℝ) (_a : Fin 1) ↦ x) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    exact hscalar.comp hψ hψ
  · have heq :
        jointCoordFamily
          (fun (ω : (Fin M ⊕ Fin M ⊕ Fin M) → Bool) (l : Fin M) (_t : Fin 1) (_a : Fin 1) ↦
            radVal (ω (sel₁ l)))
          (fun (ω : (Fin M ⊕ Fin M ⊕ Fin M) → Bool) (l : Fin M) (_t : Fin 1) (_a : Fin 1) ↦
            radVal (ω (sel₂ l))) a b =
          fun idx (ω : (Fin M ⊕ Fin M ⊕ Fin M) → Bool) ↦
            radVal (ω (Sum.elim (fun lt : Fin M × Fin 1 ↦ sel₁ lt.1)
              (fun lt : Fin M × Fin 1 ↦ sel₂ lt.1) idx)) := by
      ext (lt | lt) ω
      · rw [jointCoordFamily_inl]; rfl
      · rw [jointCoordFamily_inr]; rfl
    rw [heq]
    exact hind_all.precomp hjoint_inj

/-- **Counterexample 2 (Genuine Probabilistic Disproof of Theorem 1 as $\delta \to 1^-$)**:
for **any** positive universal constants $c_1, c_2, c_4 > 0$, there exist a concrete probability
space $(\Omega, P)$ (`IsProbabilityMeasure P`), an odd rollout count $M = 2\lceil c_4 \rceil + 1$,
$K = 1$, $N = M K$, LTI system matrices $(A, B, C, D)$, Rademacher input/noise processes
$(u, w, v)$ with $\sigma_u = \tilde{\sigma}_u = \sigma_w = \sigma_v = 1$, and a confidence level
$\delta \in (e^{-1/32}, 1)$ satisfying **all** hypotheses of Theorem 1
(`\label{thm:markov_parameters}`, L281–294):
- $K = \lceil 32 \log(1/\delta) \rceil = 1$, $N = M K$,
- $M \ge c_4 (mT)^2 (\tilde{\sigma}_u^4 / \sigma_u^4)$,
- mutually independent buckets, fourth-moment input model (`IsFourthMomentInputSeq`),
  second-moment noise models (`IsSecondMomentSeq`), and mutual independence
  (`AreMutuallyIndepSeqs`),

such that the boosted OLS estimator $\hat{G}$ violates `\label{eqn:main_result}` **everywhere**
($\|\hat{G}(\omega) - G\|_2 \ge 1 / M > \mathrm{Err}(\delta)$ for all $\omega \in \Omega$), so
$$\mathbb{P}\!\left(\|\hat{G} - G\|_2 \le \left(\frac{\sigma_v C_1 + \sigma_w C_2}{\sigma_u}\right)
\sqrt{\frac{p \log(1/\delta)}{N}}\right) = 0 < 1 - \delta.$$ -/
theorem thm_markov_parameters_large_delta_counterexample
    {c₁ c₂ c₄ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₄ : 0 < c₄) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (K M N T n m p : ℕ) (_ : NeZero K) (_ : NeZero M) (_ : NeZero T)
      (_ : NeZero n) (_ : NeZero m) (_ : NeZero p)
      (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
      (u : Fin K → Ω → Fin M → Fin T → Fin m → ℝ)
      (w : Fin K → Ω → Fin M → Fin T → Fin n → ℝ)
      (v : Fin K → Ω → Fin M → Fin T → Fin p → ℝ)
      (σ_u σ_tilde_u σ_w σ_v δ : ℝ),
      iIndepFun (fun j ω ↦ (u j ω, w j ω, v j ω)) P ∧
      (∀ j, IsFourthMomentInputSeq P (u j) σ_u σ_tilde_u) ∧
      (∀ j, IsSecondMomentSeq P (w j) σ_w) ∧
      (∀ j, IsSecondMomentSeq P (v j) σ_v) ∧
      (∀ j, AreMutuallyIndepSeqs P (w j) (u j)) ∧
      (∀ j, AreMutuallyIndepSeqs P (v j) (u j)) ∧
      0 < σ_u ∧ 0 < σ_w ∧ 0 < σ_v ∧
      Real.exp (-1 / 32) < δ ∧ δ < 1 ∧
      K = Nat.ceil (32 * Real.log (1 / δ)) ∧
      c₄ * ((m * T : ℕ) : ℝ) ^ 2 * (σ_tilde_u ^ 4 / σ_u ^ 4) ≤ (M : ℝ) ∧
      N = M * K ∧
      let C₁ := markovConstC1 c₁ T p m
      let C₂ := markovConstC2 c₂ A C T m
      let G_med := fun ω ↦
        boostedMarkovEstimator fun j ↦
          bucketOLSEstimator (bucketOutputMatrix A B C D (u j ω) (w j ω) (v j ω))
            (bucketInputMatrix (u j ω))
      let G := markovParameters A B C D T
      let Err := ((σ_v * C₁ + σ_w * C₂) / σ_u) * Real.sqrt ((p : ℝ) * Real.log (1 / δ) / (N : ℝ))
      P.real {ω | spectralNorm (G_med ω - G) ≤ Err} < 1 - δ := by
  let M : ℕ := 2 * Nat.ceil c₄ + 1
  have hM_odd : Odd M := ⟨Nat.ceil c₄, rfl⟩
  have hM_pos : 0 < M := Nat.succ_pos _
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hM_ge_c4 : c₄ ≤ (M : ℝ) := by
    have hceil : c₄ ≤ (Nat.ceil c₄ : ℝ) := Nat.le_ceil c₄
    have hM_cast : (M : ℝ) = 2 * (Nat.ceil c₄ : ℝ) + 1 := by
      dsimp only [M]
      push_cast
      ring
    linarith
  let Idx := Fin M ⊕ Fin M ⊕ Fin M
  let Ω₀ := Idx → Bool
  let P₀ : Measure Ω₀ := Measure.pi fun _ : Idx ↦ radMeasure
  let u : Fin 1 → Ω₀ → Fin M → Fin 1 → Fin 1 → ℝ :=
    fun _ ω l _ _ ↦ radVal (ω (Sum.inl l))
  let w : Fin 1 → Ω₀ → Fin M → Fin 1 → Fin 1 → ℝ :=
    fun _ ω l _ _ ↦ radVal (ω (Sum.inr (Sum.inl l)))
  let v : Fin 1 → Ω₀ → Fin M → Fin 1 → Fin 1 → ℝ :=
    fun _ ω l _ _ ↦ radVal (ω (Sum.inr (Sum.inr l)))
  let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C₁ : ℝ := markovConstC1 c₁ 1 1 1
  let C₂ : ℝ := markovConstC2 c₂ I₁ I₁ 1 1
  have hC₁_pos : 0 < C₁ := by
    dsimp only [C₁]
    rw [markovConstC1_def]
    positivity
  have hC₂_nonneg : 0 ≤ C₂ := by
    dsimp only [C₂]
    rw [markovConstC2_def]
    have : 0 ≤ spectralNorm (noiseTransferMatrix I₁ I₁ 1) := spectralNorm_nonneg _
    positivity
  let R : ℝ := (1 * C₁ + 1 * C₂) / 1
  have hR_pos : 0 < R := by
    dsimp only [R]
    linarith
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let τ : ℝ := min (1 / 64) (((1 / (2 * (M : ℝ) * R)) ^ 2) * (M : ℝ))
  have hτ_pos : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ_le : τ ≤ 1 / 64 := min_le_left _ _
  have hτ_lt_32 : τ < 1 / 32 := hτ_le.trans_lt (by norm_num)
  let δ : ℝ := Real.exp (-τ)
  have hlog : Real.log (1 / δ) = τ := by
    dsimp only [δ]
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hErr_lt :
      ((1 * C₁ + 1 * C₂) / 1) * Real.sqrt (((1 : ℕ) : ℝ) * Real.log (1 / δ) / ((M * 1 : ℕ) : ℝ)) <
        1 / (M : ℝ) := by
    rw [hlog]
    have hτ_bound : τ ≤ ((1 / (2 * (M : ℝ) * R)) ^ 2) * (M : ℝ) := min_le_right _ _
    have hdiv_le : ((1 : ℕ) : ℝ) * τ / ((M * 1 : ℕ) : ℝ) ≤ (1 / (2 * (M : ℝ) * R)) ^ 2 := by
      simp only [Nat.cast_one, one_mul, mul_one]
      rwa [div_le_iff₀ hM_real_pos]
    have hsqrt_le :
        Real.sqrt (((1 : ℕ) : ℝ) * τ / ((M * 1 : ℕ) : ℝ)) ≤ 1 / (2 * (M : ℝ) * R) := by
      calc
        Real.sqrt (((1 : ℕ) : ℝ) * τ / ((M * 1 : ℕ) : ℝ)) ≤
            Real.sqrt ((1 / (2 * (M : ℝ) * R)) ^ 2) := Real.sqrt_le_sqrt hdiv_le
        _ = 1 / (2 * (M : ℝ) * R) := Real.sqrt_sq (by positivity)
    calc
      R * Real.sqrt (((1 : ℕ) : ℝ) * τ / ((M * 1 : ℕ) : ℝ)) ≤ R * (1 / (2 * (M : ℝ) * R)) :=
        mul_le_mul_of_nonneg_left hsqrt_le hR_pos.le
      _ = 1 / (2 * (M : ℝ)) := by field_simp [hR_pos.ne', hM_real_pos.ne']
      _ < 1 / (M : ℝ) := by
        have h1 : (M : ℝ) < 2 * (M : ℝ) := by linarith
        exact one_div_lt_one_div_of_lt hM_real_pos h1
  have hu_sec : ∀ j : Fin 1, IsSecondMomentSeq P₀ (u j) 1 := fun _ ↦
    isSecondMomentSeq_rademacher Sum.inl Sum.inl_injective
  have hw_sec : ∀ j : Fin 1, IsSecondMomentSeq P₀ (w j) 1 := fun _ ↦
    isSecondMomentSeq_rademacher (fun l ↦ Sum.inr (Sum.inl l))
      (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h))
  have hv_sec : ∀ j : Fin 1, IsSecondMomentSeq P₀ (v j) 1 := fun _ ↦
    isSecondMomentSeq_rademacher (fun l ↦ Sum.inr (Sum.inr l))
      (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h))
  have hu_fourth : ∀ j : Fin 1, IsFourthMomentInputSeq P₀ (u j) 1 1 := by
    intro j
    rw [isFourthMomentInputSeq_def]
    refine ⟨hu_sec j, zero_le_one, fun l _ _ ↦ ?_, fun l _ _ ↦ ?_⟩
    · refine MemLp.of_bound
        ((measurable_of_finite radVal).comp (measurable_pi_apply (Sum.inl l))).aestronglyMeasurable
        1 ?_
      exact ae_of_all P₀ fun ω ↦ by cases h : ω (Sum.inl l) <;> norm_num [u, radVal, h]
    · have heq : (fun ω : Ω₀ ↦ (u j ω l 0 0) ^ 4) = fun _ ↦ (1 : ℝ) := by
        ext ω
        exact radVal_pow_four (ω (Sum.inl l))
      rw [heq, integral_const, probReal_univ, smul_eq_mul, mul_one, one_pow]
  have hwu : ∀ j : Fin 1, AreMutuallyIndepSeqs P₀ (w j) (u j) := fun _ ↦
    areMutuallyIndepSeqs_rademacher (fun l ↦ Sum.inr (Sum.inl l)) Sum.inl
      (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)) Sum.inl_injective
      (fun _ _ h ↦ Sum.inr_ne_inl h)
  have hvu : ∀ j : Fin 1, AreMutuallyIndepSeqs P₀ (v j) (u j) := fun _ ↦
    areMutuallyIndepSeqs_rademacher (fun l ↦ Sum.inr (Sum.inr l)) Sum.inl
      (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)) Sum.inl_injective
      (fun _ _ h ↦ Sum.inr_ne_inl h)
  refine ⟨Ω₀, inferInstance, P₀, inferInstance,
    1, M, M * 1, 1, 1, 1, 1, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, I₁, I₁, I₁, I₁,
    u, w, v, 1, 1, 1, 1, δ,
    iIndepFun_fin_one _, hu_fourth, hw_sec, hv_sec, hwu, hvu,
    zero_lt_one, zero_lt_one, zero_lt_one,
    Real.exp_lt_exp.mpr (by linarith), Real.exp_lt_one_iff.mpr (by linarith), ?_, ?_, rfl, ?_⟩
  · rw [hlog]
    have hle1 : Nat.ceil (32 * τ) ≤ 1 := Nat.ceil_le.mpr (by norm_num; linarith)
    have hpos1 : 0 < Nat.ceil (32 * τ) := Nat.ceil_pos.mpr (by positivity)
    omega
  · simpa using hM_ge_c4
  · intro C₁' C₂' G_med G Err
    have hlower : ∀ ω : Ω₀, 1 / (M : ℝ) ≤ spectralNorm (G_med ω - G) := by
      intro ω
      let U : Matrix (Fin 1 × Fin 1) (Fin M × Fin 1) ℝ := bucketInputMatrix (u 0 ω)
      let Y : Matrix (Fin 1) (Fin M × Fin 1) ℝ :=
        bucketOutputMatrix I₁ I₁ I₁ I₁ (u 0 ω) (w 0 ω) (v 0 ω)
      have hmed_eq : G_med ω = bucketOLSEstimator Y U := by
        let _ : InnerProductSpace ℝ (Matrix (Fin 1) (Fin 1 × Fin 1) ℝ) :=
          Matrix.frobeniusInnerProductSpace
        exact empiricalFrechetMedianSet_fin_one_eq
          (fun j : Fin 1 ↦
            bucketOLSEstimator (bucketOutputMatrix I₁ I₁ I₁ I₁ (u j ω) (w j ω) (v j ω))
              (bucketInputMatrix (u j ω)))
          (boostedMarkovEstimator_mem_empiricalFrechetMedianSet _)
      have hUUT : U * Uᵀ = (M : ℝ) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) := by
        ext a b
        rw [Subsingleton.elim a (0, 0), Subsingleton.elim b (0, 0)]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
          ↓reduceIte, smul_eq_mul, mul_one, U, bucketInputMatrix_apply, rolloutToeplitzMatrix_apply,
          le_refl, ↓reduceDIte, Fintype.sum_prod_type, Fin.sum_univ_one]
        have hsq : ∀ l : Fin M, u 0 ω l 0 0 * u 0 ω l 0 0 = 1 := fun l ↦ by
          rw [← sq]
          exact radVal_sq (ω (Sum.inl l))
        simp [hsq]
      have hUUT_unit : IsUnit (U * Uᵀ) := by
        rw [hUUT, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one,
          Fintype.card_prod, Fintype.card_fin]
        exact (pow_ne_zero _ hM_real_pos.ne').isUnit
      have hUUT_inv :
          (U * Uᵀ)⁻¹ = ((M : ℝ)⁻¹) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) := by
        refine Matrix.inv_eq_right_inv ?_
        rw [hUUT, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
          mul_inv_cancel₀ hM_real_pos.ne', one_smul]
      have hF_zero : noiseTransferMatrix I₁ I₁ 1 = 0 := by
        ext r ka
        rw [noiseTransferMatrix_apply]
        simp
      have herr_mat : G_med ω - G =
          (bucketMeasNoiseMatrix (v 0 ω) * Uᵀ) * (U * Uᵀ)⁻¹ := by
        rw [hmed_eq]
        have hsub := bucketOLSEstimator_sub_markovParameters I₁ I₁ I₁ I₁
          (u 0 ω) (w 0 ω) (v 0 ω) hUUT_unit
        simpa [G, U, Y, hF_zero] using hsub
      have hentry :
          (G_med ω - G) 0 (0, 0) =
            (M : ℝ)⁻¹ * ∑ l : Fin M, radVal (ω (Sum.inr (Sum.inr l))) * radVal (ω (Sum.inl l)) := by
        rw [herr_mat, hUUT_inv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
        congr 1
        simp only [Matrix.mul_apply, Matrix.transpose_apply, bucketMeasNoiseMatrix_apply,
          U, bucketInputMatrix_apply, rolloutToeplitzMatrix_apply, le_refl, ↓reduceDIte,
          Fintype.sum_prod_type, Fin.sum_univ_one]
        rfl
      rw [spectralNorm_eq_abs_one_by_one, hentry, abs_mul, abs_of_pos (inv_pos.mpr hM_real_pos),
        one_div]
      have habs := one_le_abs_sum_radVal_mul hM_odd
        (fun l ↦ ω (Sum.inr (Sum.inr l))) (fun l ↦ ω (Sum.inl l))
      calc
        (M : ℝ)⁻¹ = (M : ℝ)⁻¹ * 1 := (mul_one _).symm
        _ ≤ (M : ℝ)⁻¹ * |∑ l : Fin M, radVal (ω (Sum.inr (Sum.inr l))) * radVal (ω (Sum.inl l))| :=
          mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hM_real_pos.le)
    have hempty : {ω : Ω₀ | spectralNorm (G_med ω - G) ≤ Err} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_le]
      exact hErr_lt.trans_le (hlower ω)
    rw [hempty, measureReal_empty]
    have hlt : δ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith

end ErratumTwoCounterexample

/-! ### 3. Non-Degenerate Multi-Step MIMO Joint Non-Vacuity Witness for Theorem 1 -/

section NonVacuityWitness

private lemma isSecondMomentSeq_of_gaussian {Ω₀ Idx : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} {M T d : ℕ}
    {Y : Ω₀ → Idx → ℝ}
    (hY : IsRealGaussianVector P₀ Y)
    (hMeas : ∀ idx, Measurable (fun ω ↦ Y ω idx))
    (sel : Fin M → Fin T → Fin d → Idx)
    (hsel : Function.Injective (fun p : (Fin M × Fin T) × Fin d ↦ sel p.1.1 p.1.2 p.2)) :
    IsSecondMomentSeq P₀ (fun ω (l : Fin M) (t : Fin T) (a : Fin d) ↦ Y ω (sel l t a)) 1 := by
  rw [isSecondMomentSeq_def]
  refine ⟨zero_le_one,
    fun l t a ↦ hMeas (sel l t a),
    fun l t a ↦ hY.memLp_entry (sel l t a) (by simp),
    fun l t a ↦ hY.integral_entry (sel l t a),
    fun l t a b ↦ ?_,
    ?_, ?_⟩
  · by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, one_pow]
      simpa [sq] using hY.integral_entry_sq (sel l t a)
    · simp only [hab, ↓reduceIte]
      have hne : sel l t a ≠ sel l t b := fun h ↦
        hab (Prod.mk.inj (hsel (a₁ := ((l, t), a)) (a₂ := ((l, t), b)) h)).2
      exact hY.integral_mul_of_ne hne
  · let W_mat : Ω₀ → Matrix (Fin T × Fin d) (Fin M) ℝ :=
      fun ω ↦ Matrix.of fun ta l ↦ Y ω (sel l ta.1 ta.2)
    have hW_mat : IsRealGaussianMatrix P₀ W_mat := by
      rw [isRealGaussianMatrix_iff]
      refine ⟨?_, fun ta l ↦ hY.hasLaw_entry (sel l ta.1 ta.2)⟩
      have hinj : Function.Injective (fun p : (Fin T × Fin d) × Fin M ↦ sel p.2 p.1.1 p.1.2) := by
        intro p₁ p₂ h
        have h' := hsel (a₁ := ((p₁.2, p₁.1.1), p₁.1.2)) (a₂ := ((p₂.2, p₂.1.1), p₂.1.2)) h
        have h1 : p₁.2 = p₂.2 := (Prod.mk.inj (Prod.mk.inj h').1).1
        have h2 : p₁.1.1 = p₂.1.1 := (Prod.mk.inj (Prod.mk.inj h').1).2
        have h3 : p₁.1.2 = p₂.1.2 := (Prod.mk.inj h').2
        exact Prod.ext (Prod.ext h2 h3) h1
      exact hY.iIndepFun.precomp hinj
    have hcols := hW_mat.iIndepFun_cols
    let Φ : (Fin T × Fin d → ℝ) → (Fin T → Fin d → ℝ) := fun f t a ↦ f (t, a)
    have hΦ : Measurable Φ :=
      measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (t, a)
    exact hcols.comp (fun _ ↦ Φ) (fun _ ↦ hΦ)
  · let W_lt : Ω₀ → Matrix (Fin d) (Fin M × Fin T) ℝ :=
      fun ω ↦ Matrix.of fun a lt ↦ Y ω (sel lt.1 lt.2 a)
    have hW_lt : IsRealGaussianMatrix P₀ W_lt := by
      rw [isRealGaussianMatrix_iff]
      refine ⟨?_, fun a lt ↦ hY.hasLaw_entry (sel lt.1 lt.2 a)⟩
      have hinj : Function.Injective (fun p : Fin d × (Fin M × Fin T) ↦ sel p.2.1 p.2.2 p.1) := by
        intro p₁ p₂ h
        have h' := hsel (a₁ := (p₁.2, p₁.1)) (a₂ := (p₂.2, p₂.1)) h
        exact Prod.ext (Prod.mk.inj h').2 (Prod.mk.inj h').1
      exact hY.iIndepFun.precomp hinj
    exact hW_lt.iIndepFun_cols

private lemma areMutuallyIndepSeqs_of_gaussian {Ω₀ Idx : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} {M T d : ℕ}
    {Y : Ω₀ → Idx → ℝ}
    (hY : IsRealGaussianVector P₀ Y)
    (sel₁ sel₂ : Fin M → Fin T → Fin d → Idx)
    (hsel₁ : Function.Injective (fun p : (Fin M × Fin T) × Fin d ↦ sel₁ p.1.1 p.1.2 p.2))
    (hsel₂ : Function.Injective (fun p : (Fin M × Fin T) × Fin d ↦ sel₂ p.1.1 p.1.2 p.2))
    (hdisj : ∀ l₁ t₁ a₁ l₂ t₂ a₂, sel₁ l₁ t₁ a₁ ≠ sel₂ l₂ t₂ a₂) :
    AreMutuallyIndepSeqs P₀
      (fun ω (l : Fin M) (t : Fin T) (a : Fin d) ↦ Y ω (sel₁ l t a))
      (fun ω (l : Fin M) (t : Fin T) (a : Fin d) ↦ Y ω (sel₂ l t a)) := by
  rw [areMutuallyIndepSeqs_def]
  refine ⟨fun l₁ t₁ l₂ t₂ ↦ ?_, fun a b ↦ ?_⟩
  · let W_pair : Ω₀ → Matrix (Fin d) (Fin 2) ℝ :=
      fun ω ↦ Matrix.of fun a j ↦ if j = 0 then Y ω (sel₁ l₁ t₁ a) else Y ω (sel₂ l₂ t₂ a)
    have hW_pair : IsRealGaussianMatrix P₀ W_pair := by
      rw [isRealGaussianMatrix_iff]
      refine ⟨?_, fun a j ↦ ?_⟩
      · let f_idx : Fin d × Fin 2 → Idx :=
          fun p ↦ if p.2 = 0 then sel₁ l₁ t₁ p.1 else sel₂ l₂ t₂ p.1
        have hf_inj : Function.Injective f_idx := by
          rintro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ h
          dsimp only [f_idx] at h
          fin_cases j₁ <;> fin_cases j₂
          · have h' := hsel₁ (a₁ := ((l₁, t₁), a₁)) (a₂ := ((l₁, t₁), a₂)) h
            exact Prod.ext (Prod.mk.inj h').2 rfl
          · exact False.elim (hdisj l₁ t₁ a₁ l₂ t₂ a₂ h)
          · exact False.elim (hdisj l₁ t₁ a₂ l₂ t₂ a₁ h.symm)
          · have h' := hsel₂ (a₁ := ((l₂, t₂), a₁)) (a₂ := ((l₂, t₂), a₂)) h
            exact Prod.ext (Prod.mk.inj h').2 rfl
        have heq :
            (fun p : Fin d × Fin 2 ↦ fun ω ↦ W_pair ω p.1 p.2) =
              fun p ω ↦ Y ω (f_idx p) := by
          ext p ω
          dsimp only [W_pair, f_idx, Matrix.of_apply]
          split_ifs <;> rfl
        rw [heq]
        exact hY.iIndepFun.precomp hf_inj
      · dsimp only [W_pair, Matrix.of_apply]
        split_ifs
        · exact hY.hasLaw_entry (sel₁ l₁ t₁ a)
        · exact hY.hasLaw_entry (sel₂ l₂ t₂ a)
    have hind := hW_pair.iIndepFun_cols.indepFun (show (0 : Fin 2) ≠ 1 by decide)
    simpa [W_pair] using hind
  · have hjoint_inj :
        Function.Injective
          (Sum.elim (fun lt : Fin M × Fin T ↦ sel₁ lt.1 lt.2 a)
            (fun lt : Fin M × Fin T ↦ sel₂ lt.1 lt.2 b)) := by
      rintro (lt₁ | lt₁) (lt₂ | lt₂) h
      · have h' := hsel₁ (a₁ := (lt₁, a)) (a₂ := (lt₂, a)) h
        exact congrArg Sum.inl (Prod.mk.inj h').1
      · exact False.elim (hdisj lt₁.1 lt₁.2 a lt₂.1 lt₂.2 b h)
      · exact False.elim (hdisj lt₂.1 lt₂.2 a lt₁.1 lt₁.2 b h.symm)
      · have h' := hsel₂ (a₁ := (lt₁, b)) (a₂ := (lt₂, b)) h
        exact congrArg Sum.inr (Prod.mk.inj h').1
    have heq :
        jointCoordFamily
          (fun ω (l : Fin M) (t : Fin T) (a : Fin d) ↦ Y ω (sel₁ l t a))
          (fun ω (l : Fin M) (t : Fin T) (a : Fin d) ↦ Y ω (sel₂ l t a)) a b =
          fun idx ω ↦
            Y ω (Sum.elim (fun lt : Fin M × Fin T ↦ sel₁ lt.1 lt.2 a)
              (fun lt : Fin M × Fin T ↦ sel₂ lt.1 lt.2 b) idx) := by
      ext (lt | lt) ω
      · rw [jointCoordFamily_inl]; rfl
      · rw [jointCoordFamily_inr]; rfl
    rw [heq]
    exact hY.iIndepFun.precomp hjoint_inj

/-- **Joint Non-Vacuity Witness for Theorem 1**:
there exist a concrete probability space $(\Omega, P)$ with `[IsProbabilityMeasure P]`, a
non-degenerate multi-step MIMO LTI system with $T = 2, n = 2, m = 2, p = 2$,
$(A, B, C, D) = (I_2, I_2, I_2, I_2)$, $K = 32$, $M = 4608$, $N = 147456$, positive moment scales
$\sigma_u = 1, \tilde{\sigma}_u = 3^{1/4}, \sigma_w = 1, \sigma_v = 1$, confidence parameter
$\delta = e^{-1} \in (0, e^{-1/32}]$, and random processes $(u, w, v)$ satisfying:
1. All hypotheses of `thm_markov_parameters` jointly (`iIndepFun` across buckets,
   `IsFourthMomentInputSeq`, `IsSecondMomentSeq`, `AreMutuallyIndepSeqs`),
2. Non-degeneracy of the multi-step process-noise dynamics:
   `noiseTransferMatrix A C 2 ≠ 0` and `0 < markovConstC2 (48 * Real.sqrt 3) A C 2 2`,
3. The Theorem 1 high-probability recovery guarantee in both Frobenius norm and spectral norm. -/
theorem exists_heavy_tailed_lti_sysid_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (u : Fin 32 → Ω → Fin 4608 → Fin 2 → Fin 2 → ℝ)
      (w : Fin 32 → Ω → Fin 4608 → Fin 2 → Fin 2 → ℝ)
      (v : Fin 32 → Ω → Fin 4608 → Fin 2 → Fin 2 → ℝ),
      let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
      let C₁ := markovConstC1 (48 * Real.sqrt 3) 2 2 2
      let C₂ := markovConstC2 (48 * Real.sqrt 3) I₂ I₂ 2 2
      let Err := ((1 * C₁ + 1 * C₂) / 1) *
        Real.sqrt (((2 : ℕ) : ℝ) * Real.log (1 / Real.exp (-1)) / ((147456 : ℕ) : ℝ))
      let G_med := fun ω ↦
        boostedMarkovEstimator fun j ↦
          bucketOLSEstimator
            (bucketOutputMatrix I₂ I₂ I₂ I₂ (u j ω) (w j ω) (v j ω))
            (bucketInputMatrix (u j ω))
      let G := markovParameters I₂ I₂ I₂ I₂ 2
      noiseTransferMatrix I₂ I₂ 2 ≠ 0 ∧
      0 < C₂ ∧
      iIndepFun (fun j ω ↦ (u j ω, w j ω, v j ω)) P ∧
      (∀ j, IsFourthMomentInputSeq P (u j) 1 ((3 : ℝ) ^ (1 / 4 : ℝ))) ∧
      (∀ j, IsSecondMomentSeq P (w j) 1) ∧
      (∀ j, IsSecondMomentSeq P (v j) 1) ∧
      (∀ j, AreMutuallyIndepSeqs P (w j) (u j)) ∧
      (∀ j, AreMutuallyIndepSeqs P (v j) (u j)) ∧
      1 - Real.exp (-1) ≤ P.real {ω | ‖G_med ω - G‖ ≤ Err} ∧
      1 - Real.exp (-1) ≤ P.real {ω | spectralNorm (G_med ω - G) ≤ Err} := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hF_ne : noiseTransferMatrix I₂ I₂ 2 ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 0) (1, 0)
    rw [noiseTransferMatrix_apply] at h1
    simp [I₂] at h1
  have hF_spec_pos : 0 < spectralNorm (noiseTransferMatrix I₂ I₂ 2) := by
    have hfrob_pos : 0 < ‖noiseTransferMatrix I₂ I₂ 2‖ := norm_pos_iff.mpr hF_ne
    have hle := frobenius_norm_le_sqrt_card_rows_mul_spectralNorm (noiseTransferMatrix I₂ I₂ 2)
    have hsqrt_pos : 0 < Real.sqrt (Fintype.card (Fin 2) : ℝ) := by positivity
    nlinarith
  have hC₂_pos : 0 < markovConstC2 (48 * Real.sqrt 3) I₂ I₂ 2 2 := by
    rw [markovConstC2_def]
    positivity
  let Cell := Fin 4608 × Fin 2 × Fin 2
  let Idx := Cell ⊕ Cell ⊕ Cell
  let Ω₀ := Idx × Fin 32 → ℝ
  let P₀ : Measure Ω₀ := Measure.pi fun _ : Idx × Fin 32 ↦ gaussianReal 0 1
  have hW :
      IsRealGaussianMatrix P₀
        (fun ω : Ω₀ ↦ Matrix.of fun (i : Idx) (j : Fin 32) ↦ ω (i, j)) :=
    isRealGaussianMatrix_pi
  have : IsProbabilityMeasure P₀ := hW.isProbabilityMeasure
  let selU : Fin 4608 → Fin 2 → Fin 2 → Idx := fun l t a ↦ Sum.inl (l, t, a)
  let selW : Fin 4608 → Fin 2 → Fin 2 → Idx := fun l t a ↦ Sum.inr (Sum.inl (l, t, a))
  let selV : Fin 4608 → Fin 2 → Fin 2 → Idx := fun l t a ↦ Sum.inr (Sum.inr (l, t, a))
  have hselU_inj :
      Function.Injective (fun p : (Fin 4608 × Fin 2) × Fin 2 ↦ selU p.1.1 p.1.2 p.2) := by
    intro p₁ p₂ h
    have h1 := Sum.inl.inj h
    exact Prod.ext (Prod.ext (Prod.mk.inj h1).1 (Prod.mk.inj (Prod.mk.inj h1).2).1)
      (Prod.mk.inj (Prod.mk.inj h1).2).2
  have hselW_inj :
      Function.Injective (fun p : (Fin 4608 × Fin 2) × Fin 2 ↦ selW p.1.1 p.1.2 p.2) := by
    intro p₁ p₂ h
    have h1 := Sum.inl.inj (Sum.inr.inj h)
    exact Prod.ext (Prod.ext (Prod.mk.inj h1).1 (Prod.mk.inj (Prod.mk.inj h1).2).1)
      (Prod.mk.inj (Prod.mk.inj h1).2).2
  have hselV_inj :
      Function.Injective (fun p : (Fin 4608 × Fin 2) × Fin 2 ↦ selV p.1.1 p.1.2 p.2) := by
    intro p₁ p₂ h
    have h1 := Sum.inr.inj (Sum.inr.inj h)
    exact Prod.ext (Prod.ext (Prod.mk.inj h1).1 (Prod.mk.inj (Prod.mk.inj h1).2).1)
      (Prod.mk.inj (Prod.mk.inj h1).2).2
  let u : Fin 32 → Ω₀ → Fin 4608 → Fin 2 → Fin 2 → ℝ :=
    fun j ω l t a ↦ ω (selU l t a, j)
  let w : Fin 32 → Ω₀ → Fin 4608 → Fin 2 → Fin 2 → ℝ :=
    fun j ω l t a ↦ ω (selW l t a, j)
  let v : Fin 32 → Ω₀ → Fin 4608 → Fin 2 → Fin 2 → ℝ :=
    fun j ω l t a ↦ ω (selV l t a, j)
  have hBuckets : iIndepFun (fun j ω ↦ (u j ω, w j ω, v j ω)) P₀ := by
    let Φ : (Idx → ℝ) →
        (Fin 4608 → Fin 2 → Fin 2 → ℝ) ×
          (Fin 4608 → Fin 2 → Fin 2 → ℝ) ×
          (Fin 4608 → Fin 2 → Fin 2 → ℝ) :=
      fun col ↦
        (fun l t a ↦ col (selU l t a),
         fun l t a ↦ col (selW l t a),
         fun l t a ↦ col (selV l t a))
    have hΦ : Measurable Φ := by
      refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
      · exact measurable_pi_iff.mpr fun l ↦
          measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun a ↦
            measurable_pi_apply (selU l t a)
      · exact measurable_pi_iff.mpr fun l ↦
          measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun a ↦
            measurable_pi_apply (selW l t a)
      · exact measurable_pi_iff.mpr fun l ↦
          measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun a ↦
            measurable_pi_apply (selV l t a)
    exact hW.iIndepFun_cols.comp (fun _ ↦ Φ) (fun _ ↦ hΦ)
  have hu_sec : ∀ j, IsSecondMomentSeq P₀ (u j) 1 := fun j ↦
    isSecondMomentSeq_of_gaussian (hW.col j) (fun idx ↦ measurable_pi_apply (idx, j))
      selU hselU_inj
  have hw_sec : ∀ j, IsSecondMomentSeq P₀ (w j) 1 := fun j ↦
    isSecondMomentSeq_of_gaussian (hW.col j) (fun idx ↦ measurable_pi_apply (idx, j))
      selW hselW_inj
  have hv_sec : ∀ j, IsSecondMomentSeq P₀ (v j) 1 := fun j ↦
    isSecondMomentSeq_of_gaussian (hW.col j) (fun idx ↦ measurable_pi_apply (idx, j))
      selV hselV_inj
  have hpow4 : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 3 := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by positivity)]
    norm_num
  have hu_fourth : ∀ j, IsFourthMomentInputSeq P₀ (u j) 1 ((3 : ℝ) ^ (1 / 4 : ℝ)) := by
    intro j
    rw [isFourthMomentInputSeq_def]
    refine ⟨hu_sec j, by positivity,
      fun l t a ↦ (hW.col j).memLp_entry (selU l t a) (by simp),
      fun l t a ↦ ?_⟩
    rw [hpow4]
    exact (hW.col j).integral_entry_pow_four (selU l t a)
  have hwu : ∀ j, AreMutuallyIndepSeqs P₀ (w j) (u j) := fun j ↦
    areMutuallyIndepSeqs_of_gaussian (hW.col j) selW selU hselW_inj hselU_inj
      (fun _ _ _ _ _ _ h ↦ Sum.inr_ne_inl h)
  have hvu : ∀ j, AreMutuallyIndepSeqs P₀ (v j) (u j) := fun j ↦
    areMutuallyIndepSeqs_of_gaussian (hW.col j) selV selU hselV_inj hselU_inj
      (fun _ _ _ _ _ _ h ↦ Sum.inr_ne_inl h)
  have hK : (32 : ℕ) = Nat.ceil (32 * Real.log (1 / Real.exp (-1))) := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    norm_num
  have hM :
      96 * ((2 * 2 : ℕ) : ℝ) ^ 2 * (((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 / (1 : ℝ) ^ 4) ≤ (4608 : ℝ) := by
    rw [hpow4]
    norm_num
  have hthm :=
    thm_markov_parameters I₂ I₂ I₂ I₂
      hBuckets hu_fourth hw_sec hv_sec hwu hvu
      zero_lt_one zero_lt_one zero_lt_one
      (Real.exp_pos (-1)) (Real.exp_le_exp.mpr (by norm_num))
      hK hM (by norm_num : (147456 : ℕ) = 4608 * 32)
  refine ⟨Ω₀, inferInstance, P₀, inferInstance, u, w, v,
    hF_ne, hC₂_pos, hBuckets, hu_fourth, hw_sec, hv_sec, hwu, hvu,
    hthm.2.2.1, hthm.2.2.2⟩

end NonVacuityWitness

end Papers.arxiv_2504_18444
