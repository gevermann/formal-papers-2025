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

public import Papers.arxiv_2504_18444.NoiseBounds

/-!
# Geometric-Median Boosting (Lemma 4), Main Recovery Guarantee (Theorem 1), and Problem 1 Solution

This module establishes the boosting step and main Markov-parameter recovery guarantees of
`arXiv:2504.18444v1`:
1. Entrywise measurability of matrix inversion (`rightPseudoInverse`) and the per-bucket ordinary
   least-squares estimator (`bucketOLSEstimator`).
2. **Lemma 4** (Eq. (14)–(15), Section 4, lines 337–365): geometric-median boosting of $K$
   independent bucket OLS estimators via Minsker's breakdown lemma (`lemma_geometric_median`,
   $\alpha = 1/4$, $C_{1/4} = 3 / (2\sqrt{2})$) and Hoeffding's inequality
   (`HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`).
3. **Theorem 1** (Eq. (8)–(9), Section 4, lines 281–294) and **Problem 1** (Section 2,
   lines 208–216): finite-sample Markov parameter recovery under heavy-tailed process and
   measurement noise in both spectral norm and Frobenius norm (Remark 1, line 296).

Compiled probabilistic counterexamples backing the two formalization repairs and a non-degenerate
MIMO joint non-vacuity witness for Theorem 1 live in `Papers.arxiv_2504_18444.Witnesses`.

## Main declarations

- `Papers.arxiv_2504_18444.minskerConst_one_fourth`,
  `Papers.arxiv_2504_18444.eqn_boosting_proof_1`,
  `Papers.arxiv_2504_18444.lemma_boosting_exponential`,
  `Papers.arxiv_2504_18444.lemma_boosting`:
  evaluation of $C_{1/4} = 3 / (2\sqrt{2})$, deterministic breakdown implications `(a)–(c)`
  (Eq. (15)), and Lemma 4 (Eq. (14)).
- `Papers.arxiv_2504_18444.thm_markov_parameters_general`,
  `Papers.arxiv_2504_18444.thm_markov_parameters`,
  `Papers.arxiv_2504_18444.problem_robust_sysID`:
  Theorem 1 (Eq. (8)–(9)) and the solution to Problem 1.

## Source correspondence

- `arXiv_V1.tex` (`arXiv:2504.18444v1`):
  - Problem 1 (Section 2, lines 208–216): `problem_robust_sysID`.
  - Theorem 1 (Eq. (8)–(9), Section 4, lines 281–294) and Remark 1 (line 296):
    `thm_markov_parameters_general`, `thm_markov_parameters`.
  - Lemma 4 (Eq. (14)–(15), Section 4, lines 337–365): `minskerConst_one_fourth`,
    `eqn_boosting_proof_1`, `lemma_boosting_exponential`, `lemma_boosting`.

## Formalization notes

1. In Lemma 4 (Eq. (14), Section 4, lines 337–365), passing from
   $C_{1/4}\sqrt{p}\varepsilon = 3\frac{\sigma_v C_1 + \sigma_w C_2}{\sigma_u}\sqrt{\frac{pK}{N}}$
   to the displayed form with $\sqrt{\frac{p\log(1/\delta)}{N}}$ requires
   $K = \lceil 32\log(1/\delta)\rceil$ (not arbitrary $K \ge \lceil 32\log(1/\delta)\rceil$) and a
   constant factor $3\sqrt{K / \log(1/\delta)} \le 24$ for $\delta \le e^{-1/32}$.
   See `lemma_boosting_unscaled_counterexample` and `lemma_boosting_large_K_counterexample` in
   `Papers.arxiv_2504_18444.Witnesses`.
2. In Theorem 1 (Eq. (8), Section 4, lines 281–294), when
   $\delta \in (e^{-1/32}, 1)$, $K = \lceil 32\log(1/\delta)\rceil = 1$ and $N = M$ are fixed while
   $\sqrt{p\log(1/\delta)/N} \to 0$ as $\delta \to 1^-$, so no $\delta$-independent universal
   constants $c_1, c_2, c_4$ suffice over all $\delta \in (0, 1)$ without restricting to
   $\delta \le e^{-1/32}$ or retaining $\sqrt{pK/N}$.
   See `thm_markov_parameters_large_delta_counterexample` in `Papers.arxiv_2504_18444.Witnesses`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix BigOperators RealInnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_18444

/-! ### 1. Entrywise Measurability of Matrix Inversion and OLS Estimators -/

section MeasurableOLS

variable {α : Type*} [MeasurableSpace α]

private lemma measurable_frobenius_norm {I J : Type*} [Fintype I] [Fintype J]
    {X : α → Matrix I J ℝ} (hX : ∀ r c, Measurable (fun a ↦ X a r c)) :
    Measurable (fun a ↦ ‖X a‖) := by
  have heq : (fun a ↦ ‖X a‖) = fun a ↦ Real.sqrt (∑ r : I, ∑ c : J, (X a r c) ^ 2) := by
    ext a
    rw [← frobenius_norm_sq_eq_sum_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [heq]
  exact (Finset.measurable_sum Finset.univ fun r _ ↦
    Finset.measurable_sum Finset.univ fun c _ ↦ (hX r c).pow_const 2).sqrt

private lemma measurable_matrix_mul {I K J : Type*} [Fintype K]
    {X : α → Matrix I K ℝ} {Y : α → Matrix K J ℝ}
    (hX : ∀ r k, Measurable (fun a ↦ X a r k))
    (hY : ∀ k c, Measurable (fun a ↦ Y a k c)) (r : I) (c : J) :
    Measurable (fun a ↦ (X a * Y a) r c) := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ (hX r k).mul (hY k c)

private lemma measurable_matrix_det {I : Type*} [Fintype I] [DecidableEq I]
    {X : α → Matrix I I ℝ} (hX : ∀ r c, Measurable (fun a ↦ X a r c)) :
    Measurable (fun a ↦ (X a).det) := by
  have heq : (fun a ↦ (X a).det) =
      fun a ↦ ∑ σ : Equiv.Perm I, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : I, X a (σ i) i := by
    ext a
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
  exact measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦ hX (σ i) i)

private lemma measurable_matrix_adjugate {I : Type*} [Fintype I] [DecidableEq I]
    {X : α → Matrix I I ℝ} (hX : ∀ r c, Measurable (fun a ↦ X a r c)) (i j : I) :
    Measurable (fun a ↦ (X a).adjugate i j) := by
  have heq : (fun a ↦ (X a).adjugate i j) =
      fun a ↦ ((X a).updateRow j (Pi.single i 1)).det := by
    ext a
    exact Matrix.adjugate_apply (X a) i j
  rw [heq]
  refine measurable_matrix_det fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self]
    exact measurable_const
  · simp only [Matrix.updateRow_ne hr]
    exact hX r c

private lemma measurable_matrix_inv {I : Type*} [Fintype I] [DecidableEq I]
    {X : α → Matrix I I ℝ} (hX : ∀ r c, Measurable (fun a ↦ X a r c)) (i j : I) :
    Measurable (fun a ↦ (X a)⁻¹ i j) := by
  have heq : (fun a ↦ (X a)⁻¹ i j) = fun a ↦ ((X a).det)⁻¹ * (X a).adjugate i j := by
    ext a
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [heq]
  exact (measurable_matrix_det hX).inv.mul (measurable_matrix_adjugate hX i j)

private lemma measurable_rightPseudoInverse {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    {U : α → Matrix I J ℝ} (hU : ∀ r c, Measurable (fun a ↦ U a r c)) (c : J) (r : I) :
    Measurable (fun a ↦ rightPseudoInverse (U a) c r) := by
  have hUT : ∀ c' r', Measurable (fun a ↦ (U a)ᵀ c' r') := fun c' r' ↦ hU r' c'
  have hUUT : ∀ r₁ r₂, Measurable (fun a ↦ (U a * (U a)ᵀ) r₁ r₂) :=
    measurable_matrix_mul hU hUT
  have hInv : ∀ r₁ r₂, Measurable (fun a ↦ (U a * (U a)ᵀ)⁻¹ r₁ r₂) :=
    measurable_matrix_inv hUUT
  have heq : (fun a ↦ rightPseudoInverse (U a) c r) =
      fun a ↦ ((U a)ᵀ * (U a * (U a)ᵀ)⁻¹) c r := by
    ext a
    rw [rightPseudoInverse_def]
  rw [heq]
  exact measurable_matrix_mul hUT hInv c r

private lemma measurable_bucketInputMatrix {M T m : ℕ}
    {u : α → Fin M → Fin T → Fin m → ℝ}
    (hu : ∀ l t b, Measurable (fun a ↦ u a l t b))
    (ka : Fin T × Fin m) (lt : Fin M × Fin T) :
    Measurable (fun a ↦ bucketInputMatrix (u a) ka lt) := by
  simp only [bucketInputMatrix_apply, rolloutToeplitzMatrix_apply]
  by_cases h : ka.1.1 ≤ lt.2.1
  · simp only [h, ↓reduceDIte]
    exact hu lt.1 ⟨lt.2.1 - ka.1.1, by omega⟩ ka.2
  · simp only [h, ↓reduceDIte]
    exact measurable_const

private lemma measurable_bucketOutputMatrix {M T n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    {u : α → Fin M → Fin T → Fin m → ℝ}
    {w : α → Fin M → Fin T → Fin n → ℝ}
    {v : α → Fin M → Fin T → Fin p → ℝ}
    (hu : ∀ l t b, Measurable (fun a ↦ u a l t b))
    (hw : ∀ l t b, Measurable (fun a ↦ w a l t b))
    (hv : ∀ l t r, Measurable (fun a ↦ v a l t r))
    (r : Fin p) (lt : Fin M × Fin T) :
    Measurable (fun a ↦ bucketOutputMatrix A B C D (u a) (w a) (v a) r lt) := by
  have heq : (fun a ↦ bucketOutputMatrix A B C D (u a) (w a) (v a) r lt) =
      fun a ↦ ((markovParameters A B C D T * bucketInputMatrix (u a)) r lt +
        (noiseTransferMatrix A C T * bucketProcessNoiseMatrix (w a)) r lt) +
        bucketMeasNoiseMatrix (v a) r lt := by
    ext a
    rw [bucketOutputMatrix_eq]
    simp only [Matrix.add_apply]
  rw [heq]
  have h1 : Measurable (fun a ↦ (markovParameters A B C D T * bucketInputMatrix (u a)) r lt) :=
    measurable_matrix_mul (X := fun _ ↦ markovParameters A B C D T)
      (fun _ _ ↦ measurable_const) (measurable_bucketInputMatrix hu) r lt
  have h2 :
      Measurable (fun a ↦ (noiseTransferMatrix A C T * bucketProcessNoiseMatrix (w a)) r lt) :=
    measurable_matrix_mul (X := fun _ ↦ noiseTransferMatrix A C T)
      (fun _ _ ↦ measurable_const)
      (fun ka' lt' ↦ by
        simp only [bucketProcessNoiseMatrix_apply, ← bucketInputMatrix_apply]
        exact measurable_bucketInputMatrix hw ka' lt') r lt
  have h3 : Measurable (fun a ↦ bucketMeasNoiseMatrix (v a) r lt) := by
    simp only [bucketMeasNoiseMatrix_apply]
    exact hv lt.1 lt.2 r
  exact (h1.add h2).add h3

private lemma measurable_bucketOLSEstimator {M T n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    {u : α → Fin M → Fin T → Fin m → ℝ}
    {w : α → Fin M → Fin T → Fin n → ℝ}
    {v : α → Fin M → Fin T → Fin p → ℝ}
    (hu : ∀ l t b, Measurable (fun a ↦ u a l t b))
    (hw : ∀ l t b, Measurable (fun a ↦ w a l t b))
    (hv : ∀ l t r, Measurable (fun a ↦ v a l t r))
    (r : Fin p) (ka : Fin T × Fin m) :
    Measurable (fun a ↦
      bucketOLSEstimator (bucketOutputMatrix A B C D (u a) (w a) (v a))
        (bucketInputMatrix (u a)) r ka) := by
  have heq :
      (fun a ↦
        bucketOLSEstimator (bucketOutputMatrix A B C D (u a) (w a) (v a))
          (bucketInputMatrix (u a)) r ka) =
      fun a ↦
        (bucketOutputMatrix A B C D (u a) (w a) (v a) *
          rightPseudoInverse (bucketInputMatrix (u a))) r ka := by
    ext a
    rw [bucketOLSEstimator_def]
  rw [heq]
  exact measurable_matrix_mul (measurable_bucketOutputMatrix A B C D hu hw hv)
    (measurable_rightPseudoInverse (measurable_bucketInputMatrix hu)) r ka

end MeasurableOLS

/-! ### 2. Proof of Lemma 4 -/

section LemmaBoosting

variable {Ω : Type*} [MeasurableSpace Ω] {K M N T m p : ℕ}

/-- Evaluation of Minsker's breakdown constant at $\alpha = 1/4$ (Section 4, proof of Lemma 4,
L344):
$$C_{1/4} = \mathrm{minskerConst}(1/4) = \frac{3}{2\sqrt{2}} \quad \text{and} \quad
C_{1/4} \sqrt{8} = 3.$$ -/
theorem minskerConst_one_fourth :
    minskerConst (1 / 4) = 3 / (2 * Real.sqrt 2) ∧
      minskerConst (1 / 4) * Real.sqrt 8 = 3 := by
  have h1 : minskerConst (1 / 4) = 3 / (2 * Real.sqrt 2) := by
    rw [minskerConst_def]
    have hsub : (1 : ℝ) - 2 * (1 / 4) = 1 / 2 := by ring
    rw [hsub, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp [hsqrt2_ne]
    norm_num
  refine ⟨h1, ?_⟩
  rw [h1]
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rw [h8]
  have hne : 2 * Real.sqrt 2 ≠ 0 := by positivity
  exact div_mul_cancel₀ 3 hne

/-- Deterministic breakdown steps `(a)`, `(b)`, `(c)` in the proof of Lemma 4
(`\label{eqn:boosting_proof_1}`, Section 4 L345–353):
if $\hat{G} \in \mathrm{empiricalFrechetMedianSet}(\hat{G}_1, \ldots, \hat{G}_K)$ satisfies
$\|\hat{G} - G\|_2 > C_{1/4} \sqrt{p} \varepsilon$ with $\varepsilon > 0$, then:
- `(a)` $\|\hat{G} - G\|_F > C_{1/4} \sqrt{p} \varepsilon$,
- `(b)` strictly more than $K / 4$ buckets satisfy $\|\hat{G}_j - G\|_F > \sqrt{p} \varepsilon$, and
- `(c)` strictly more than $K / 4$ buckets satisfy $\|\hat{G}_j - G\|_2 > \varepsilon$. -/
theorem eqn_boosting_proof_1 [NeZero K] [NeZero p]
    (G_hat : Fin K → Matrix (Fin p) (Fin T × Fin m) ℝ)
    {G_med G : Matrix (Fin p) (Fin T × Fin m) ℝ}
    (hG_med : G_med ∈ empiricalFrechetMedianSet G_hat)
    {ε : ℝ} (hε : 0 < ε)
    (hbad : minskerConst (1 / 4) * Real.sqrt (p : ℝ) * ε < spectralNorm (G_med - G)) :
    minskerConst (1 / 4) * Real.sqrt (p : ℝ) * ε < ‖G_med - G‖ ∧
      (K : ℝ) / 4 <
        ((Finset.univ.filter fun j : Fin K ↦
          Real.sqrt (p : ℝ) * ε < ‖G_hat j - G‖).card : ℝ) ∧
      (K : ℝ) / 4 <
        ((Finset.univ.filter fun j : Fin K ↦
          ε < spectralNorm (G_hat j - G)).card : ℝ) := by
  let _ : InnerProductSpace ℝ (Matrix (Fin p) (Fin T × Fin m) ℝ) :=
    Matrix.frobeniusInnerProductSpace
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hsqrt_p_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have ha : minskerConst (1 / 4) * Real.sqrt (p : ℝ) * ε < ‖G_med - G‖ :=
    hbad.trans_le (spectralNorm_le_frobenius_norm (G_med - G))
  have hb :
      (K : ℝ) / 4 <
        ((Finset.univ.filter fun j : Fin K ↦
          Real.sqrt (p : ℝ) * ε < ‖G_hat j - G‖).card : ℝ) := by
    have h :=
      lt_card_of_lt_norm_sub_mem_empiricalFrechetMedianSet
        (x := G_hat) (y_star := G_med) (μ := G) (α := 1 / 4) (r := Real.sqrt (p : ℝ) * ε)
        hG_med (by norm_num) (by norm_num) (mul_pos hsqrt_p_pos hε)
        (by simpa [mul_assoc] using ha)
    simpa [Fintype.card_fin, div_eq_inv_mul] using h
  have hsub :
      (Finset.univ.filter fun j : Fin K ↦ Real.sqrt (p : ℝ) * ε < ‖G_hat j - G‖) ⊆
        (Finset.univ.filter fun j : Fin K ↦ ε < spectralNorm (G_hat j - G)) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hle := frobenius_norm_le_sqrt_card_rows_mul_spectralNorm (G_hat j - G)
    rw [Fintype.card_fin] at hle
    exact lt_of_mul_lt_mul_left (hj.trans_le hle) hsqrt_p_pos.le
  have hc :
      (K : ℝ) / 4 <
        ((Finset.univ.filter fun j : Fin K ↦
          ε < spectralNorm (G_hat j - G)).card : ℝ) :=
    hb.trans_le (Nat.cast_le.mpr (Finset.card_le_card hsub))
  exact ⟨ha, hb, hc⟩

/-- Exponential boosting bound for Lemma 4 (`\label{lemma:boosting}`, Section 4 L337–365):
given $K$ mutually independent bucket estimators $\hat{G}_1, \ldots, \hat{G}_K$ (entrywise
measurable) each satisfying `\label{eqn:bound_before_boosting}` with $q = 1/8$, i.e.,
$$\mathbb{P}\!\left(\|\hat{G}_j - G\|_2 >
\sqrt{\frac{8}{M}} \frac{\sigma_v C_1 + \sigma_w C_2}{\sigma_u}\right) \le \frac{1}{8},$$
any geometric median selector $\hat{G}_{\mathrm{med}}(\omega) \in
\mathrm{empiricalFrechetMedianSet}(\hat{G}_1(\omega), \ldots, \hat{G}_K(\omega))$ satisfies
$$\mathbb{P}\!\left(\|\hat{G}_{\mathrm{med}} - G\|_F >
3 \frac{\sigma_v C_1 + \sigma_w C_2}{\sigma_u} \sqrt{\frac{p K}{N}}\right)
\le \exp\!\left(-\frac{K}{32}\right)$$
when $N = M K$. Moreover, for any $\delta \in (0, 1)$ with $K \ge \lceil 32 \log(1/\delta) \rceil$,
$\exp(-K / 32) \le \delta$, so both $\|\hat{G}_{\mathrm{med}} - G\|_2$ and
$\|\hat{G}_{\mathrm{med}} - G\|_F$ are at most
$3 \frac{\sigma_v C_1 + \sigma_w C_2}{\sigma_u} \sqrt{\frac{p K}{N}}$ with probability at least
$1 - \delta$ (and failure probability at most $\delta$). -/
theorem lemma_boosting_exponential {P : Measure Ω} [IsProbabilityMeasure P]
    [NeZero K] [NeZero M] [NeZero p]
    {G_hat : Fin K → Ω → Matrix (Fin p) (Fin T × Fin m) ℝ}
    {G_med : Ω → Matrix (Fin p) (Fin T × Fin m) ℝ}
    (G : Matrix (Fin p) (Fin T × Fin m) ℝ)
    {σ_u σ_v σ_w C₁ C₂ δ : ℝ}
    (hIndep : iIndepFun (fun j ω (r : Fin p) (c : Fin T × Fin m) ↦ G_hat j ω r c) P)
    (hMeas : ∀ j r c, Measurable (fun ω ↦ G_hat j ω r c))
    (hG_med : ∀ ω, G_med ω ∈ empiricalFrechetMedianSet (fun j ↦ G_hat j ω))
    (hσ_u : 0 < σ_u) (hSum_pos : 0 < σ_v * C₁ + σ_w * C₂)
    (hBucket : ∀ j : Fin K,
      P.real {ω |
        Real.sqrt (8 / (M : ℝ)) * ((σ_v * C₁ + σ_w * C₂) / σ_u) <
          spectralNorm (G_hat j ω - G)} ≤ 1 / 8)
    (hN : N = M * K) (hδ₀ : 0 < δ)
    (hK : Nat.ceil (32 * Real.log (1 / δ)) ≤ K) :
    let B := 3 * ((σ_v * C₁ + σ_w * C₂) / σ_u) * Real.sqrt ((p : ℝ) * (K : ℝ) / (N : ℝ))
    P.real {ω | B < ‖G_med ω - G‖} ≤ Real.exp (-(K : ℝ) / 32) ∧
      Real.exp (-(K : ℝ) / 32) ≤ δ ∧
      P.real {ω | B < ‖G_med ω - G‖} ≤ δ ∧
      P.real {ω | B < spectralNorm (G_med ω - G)} ≤ δ ∧
      1 - δ ≤ P.real {ω | ‖G_med ω - G‖ ≤ B} ∧
      1 - δ ≤ P.real {ω | spectralNorm (G_med ω - G) ≤ B} := by
  intro B
  classical
  let _ : InnerProductSpace ℝ (Matrix (Fin p) (Fin T × Fin m) ℝ) :=
    Matrix.frobeniusInnerProductSpace
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  let ε : ℝ := Real.sqrt (8 / (M : ℝ)) * ((σ_v * C₁ + σ_w * C₂) / σ_u)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  let r : ℝ := Real.sqrt (p : ℝ) * ε
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hB_eq : B = minskerConst (1 / 4) * r := by
    dsimp only [B, r, ε]
    have hKN : (p : ℝ) * (K : ℝ) / (N : ℝ) = (p : ℝ) / (M : ℝ) := by
      rw [hN, Nat.cast_mul]
      field_simp [hK_pos.ne', hM_pos.ne']
    rw [hKN, Real.sqrt_div hp_pos.le, Real.sqrt_div (by positivity), ← minskerConst_one_fourth.2]
    field_simp [hσ_u.ne', (Real.sqrt_pos.mpr hM_pos).ne']
  let g : (Fin p → (Fin T × Fin m) → ℝ) → ℝ :=
    fun X ↦ if r < ‖Matrix.of X - G‖ then 1 else 0
  have hg_meas : Measurable g := by
    refine Measurable.ite ?_ measurable_const measurable_const
    have hnorm_meas : Measurable (fun X : Fin p → (Fin T × Fin m) → ℝ ↦ ‖Matrix.of X - G‖) := by
      refine measurable_frobenius_norm fun r' c' ↦ ?_
      simp only [Matrix.sub_apply, Matrix.of_apply]
      have hrc : Measurable (fun X : Fin p → (Fin T × Fin m) → ℝ ↦ X r' c') :=
        (measurable_pi_apply c').comp (measurable_pi_apply r')
      exact hrc.sub measurable_const
    exact measurableSet_lt measurable_const hnorm_meas
  let S : Fin K → Ω → ℝ := fun j ω ↦ g (fun r' c' ↦ G_hat j ω r' c')
  have hS_meas : ∀ j, Measurable (S j) := fun j ↦
    hg_meas.comp (measurable_pi_iff.mpr fun r' ↦ measurable_pi_iff.mpr fun c' ↦ hMeas j r' c')
  have hS_indep : iIndepFun S P := hIndep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hS_Icc : ∀ j, ∀ᵐ ω ∂P, S j ω ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ae_of_all P fun ω ↦ by
      dsimp only [S, g]
      split_ifs <;> norm_num
  have hS_int : ∀ j, ∫ ω, S j ω ∂P ≤ 1 / 8 := fun j ↦ by
    have hint_eq : ∫ ω, S j ω ∂P = P.real {ω | r < ‖G_hat j ω - G‖} := by
      have hset_eq : S j = {ω | r < ‖G_hat j ω - G‖}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        simp only [S, g, Set.indicator_apply, Set.mem_ofPred]
        rfl
      have hmeas_set : MeasurableSet {ω | r < ‖G_hat j ω - G‖} :=
        measurableSet_lt measurable_const
          (measurable_frobenius_norm fun r' c' ↦ (hMeas j r' c').sub measurable_const)
      rw [hset_eq, integral_indicator hmeas_set, setIntegral_const, smul_eq_mul, mul_one]
    rw [hint_eq]
    have hsub_event :
        {ω | r < ‖G_hat j ω - G‖} ⊆ {ω | ε < spectralNorm (G_hat j ω - G)} := by
      intro ω hω
      rw [Set.mem_ofPred] at hω ⊢
      have hle := frobenius_norm_le_sqrt_card_rows_mul_spectralNorm (G_hat j ω - G)
      rw [Fintype.card_fin] at hle
      exact lt_of_mul_lt_mul_left (hω.trans_le hle) (Real.sqrt_pos.mpr hp_pos).le
    exact (measureReal_mono hsub_event (measure_ne_top P _)).trans (hBucket j)
  let W : Fin K → Ω → ℝ := fun j ω ↦ S j ω - P[S j]
  have hW_meas : ∀ j, Measurable (W j) := fun j ↦ (hS_meas j).sub measurable_const
  have hW_indep : iIndepFun W P := by
    change iIndepFun (fun j ω ↦ (fun x : ℝ ↦ x - P[S j]) (S j ω)) P
    exact hS_indep.comp (fun j (x : ℝ) ↦ x - P[S j]) (fun _ ↦ measurable_id.sub measurable_const)
  have hW_subG : ∀ j ∈ (Finset.univ : Finset (Fin K)),
      HasSubgaussianMGF (W j) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P := fun j _ ↦
    hasSubgaussianMGF_of_mem_Icc (hS_meas j).aemeasurable (hS_Icc j)
  let t : ℝ := (K : ℝ) / 8
  have ht_nonneg : 0 ≤ t := by dsimp only [t]; positivity
  let E_hoeff : Set Ω := {ω | t ≤ ∑ j : Fin K, W j ω}
  have hE_hoeff_meas : MeasurableSet E_hoeff :=
    measurableSet_le measurable_const (Finset.measurable_sum Finset.univ fun j _ ↦ hW_meas j)
  have hbad_sub_hoeff : {ω | B < ‖G_med ω - G‖} ⊆ E_hoeff := by
    intro ω hω
    simp only [E_hoeff, Set.mem_ofPred] at hω ⊢
    rw [hB_eq] at hω
    have hcard :
        (1 / 4 : ℝ) * (K : ℝ) <
          ((Finset.univ.filter fun j : Fin K ↦ r < ‖G_hat j ω - G‖).card : ℝ) := by
      simpa [Fintype.card_fin] using
        lt_card_of_lt_norm_sub_mem_empiricalFrechetMedianSet
          (hG_med ω) (by norm_num) (by norm_num) hr_pos hω
    have hsumS :
        ((Finset.univ.filter fun j : Fin K ↦ r < ‖G_hat j ω - G‖).card : ℝ) =
          ∑ j : Fin K, S j ω := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((if r < ‖G_hat j ω - G‖ then 1 else 0 : ℕ) : ℝ) =
        if r < ‖G_hat j ω - G‖ then 1 else 0
      split_ifs <;> simp
    have hsum_int : ∑ j : Fin K, P[S j] ≤ (K : ℝ) * (1 / 8) := by
      calc
        ∑ j : Fin K, P[S j] ≤ ∑ _j : Fin K, (1 / 8 : ℝ) := Finset.sum_le_sum fun j _ ↦ hS_int j
        _ = (K : ℝ) * (1 / 8) := by simp
    have hsumW : ∑ j : Fin K, W j ω = ∑ j : Fin K, S j ω - ∑ j : Fin K, P[S j] := by
      simp only [W, Finset.sum_sub_distrib]
    dsimp only [t]
    linarith
  have hhoeff_bound : P.real E_hoeff ≤ Real.exp (-(K : ℝ) / 32) := by
    have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hW_indep (s := Finset.univ)
      (c := fun _ ↦ ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2)) hW_subG (ε := t) ht_nonneg
    have hexp_eq :
        -t ^ 2 / (2 * ((∑ _j : Fin K, ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ≥0) : ℝ)) =
          -(K : ℝ) / 32 := by
      have hconst : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by
        simp only [sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
          NNReal.coe_ofNat]
        norm_num
      rw [NNReal.coe_sum]
      simp_rw [hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      dsimp only [t]
      field_simp [hK_pos.ne']
      ring
    rwa [hexp_eq] at hhoeff
  have hfrob_exp : P.real {ω | B < ‖G_med ω - G‖} ≤ Real.exp (-(K : ℝ) / 32) :=
    (measureReal_mono hbad_sub_hoeff (measure_ne_top P _)).trans hhoeff_bound
  have hexp_le_δ : Real.exp (-(K : ℝ) / 32) ≤ δ := by
    have hceil : 32 * Real.log (1 / δ) ≤ (K : ℝ) :=
      (Nat.le_ceil (32 * Real.log (1 / δ))).trans (Nat.cast_le.mpr hK)
    have hlog : -(K : ℝ) / 32 ≤ Real.log δ := by
      rw [one_div, Real.log_inv] at hceil
      linarith
    calc
      Real.exp (-(K : ℝ) / 32) ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hlog
      _ = δ := Real.exp_log hδ₀
  have hfrob_fail : P.real {ω | B < ‖G_med ω - G‖} ≤ δ :=
    hfrob_exp.trans hexp_le_δ
  have hspec_sub_frob :
      {ω | B < spectralNorm (G_med ω - G)} ⊆ {ω | B < ‖G_med ω - G‖} := by
    intro ω hω
    rw [Set.mem_ofPred] at hω ⊢
    exact hω.trans_le (spectralNorm_le_frobenius_norm (G_med ω - G))
  have hspec_fail : P.real {ω | B < spectralNorm (G_med ω - G)} ≤ δ :=
    (measureReal_mono hspec_sub_frob (measure_ne_top P _)).trans hfrob_fail
  have hhoeff_compl_ge : 1 - δ ≤ P.real E_hoeffᶜ := by
    rw [measureReal_compl hE_hoeff_meas, probReal_univ]
    have : P.real E_hoeff ≤ δ := hhoeff_bound.trans hexp_le_δ
    linarith
  have hcompl_sub_frob : E_hoeffᶜ ⊆ {ω | ‖G_med ω - G‖ ≤ B} := by
    intro ω hω
    rw [Set.mem_compl_iff] at hω
    rw [Set.mem_ofPred]
    by_contra hnot
    push Not at hnot
    exact hω (hbad_sub_hoeff hnot)
  have hfrob_sub_spec : {ω | ‖G_med ω - G‖ ≤ B} ⊆ {ω | spectralNorm (G_med ω - G) ≤ B} := by
    intro ω hω
    rw [Set.mem_ofPred] at hω ⊢
    exact (spectralNorm_le_frobenius_norm (G_med ω - G)).trans hω
  have hfrob_good : 1 - δ ≤ P.real {ω | ‖G_med ω - G‖ ≤ B} :=
    hhoeff_compl_ge.trans (measureReal_mono hcompl_sub_frob (measure_ne_top P _))
  have hspec_good : 1 - δ ≤ P.real {ω | spectralNorm (G_med ω - G) ≤ B} :=
    hfrob_good.trans (measureReal_mono hfrob_sub_spec (measure_ne_top P _))
  exact ⟨hfrob_exp, hexp_le_δ, hfrob_fail, hspec_fail, hfrob_good, hspec_good⟩

/-- **Lemma 4 (Boosting)** (`\label{lemma:boosting}`, Section 4
L337–365): when $K = \lceil 32 \log(1/\delta) \rceil$, $N = M K$, and $\delta \in (0, e^{-1/32}]$
(so $1 \le 32 \log(1/\delta)$ and $K \le 64 \log(1/\delta)$), any geometric median selector
$\hat{G}_{\mathrm{med}}(\omega) \in
\mathrm{empiricalFrechetMedianSet}(\hat{G}_1(\omega), \ldots, \hat{G}_K(\omega))$ of $K$
independent bucket estimators satisfying `\label{eqn:bound_before_boosting}` at $q = 1/8$ satisfies
$$\|\hat{G}_{\mathrm{med}} - G\|_2 \le \|\hat{G}_{\mathrm{med}} - G\|_F \le
24 \left(\frac{\sigma_v C_1 + \sigma_w C_2}{\sigma_u}\right)
\sqrt{\frac{p \log(1/\delta)}{N}}$$
with probability at least $1 - \delta$ (and failure probability at most $\delta$). -/
theorem lemma_boosting {P : Measure Ω} [IsProbabilityMeasure P]
    [NeZero K] [NeZero M] [NeZero p]
    {G_hat : Fin K → Ω → Matrix (Fin p) (Fin T × Fin m) ℝ}
    {G_med : Ω → Matrix (Fin p) (Fin T × Fin m) ℝ}
    (G : Matrix (Fin p) (Fin T × Fin m) ℝ)
    {σ_u σ_v σ_w C₁ C₂ δ : ℝ}
    (hIndep : iIndepFun (fun j ω (r : Fin p) (c : Fin T × Fin m) ↦ G_hat j ω r c) P)
    (hMeas : ∀ j r c, Measurable (fun ω ↦ G_hat j ω r c))
    (hG_med : ∀ ω, G_med ω ∈ empiricalFrechetMedianSet (fun j ↦ G_hat j ω))
    (hσ_u : 0 < σ_u) (hSum_pos : 0 < σ_v * C₁ + σ_w * C₂)
    (hBucket : ∀ j : Fin K,
      P.real {ω |
        Real.sqrt (8 / (M : ℝ)) * ((σ_v * C₁ + σ_w * C₂) / σ_u) <
          spectralNorm (G_hat j ω - G)} ≤ 1 / 8)
    (hN : N = M * K) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ Real.exp (-1 / 32))
    (hK : K = Nat.ceil (32 * Real.log (1 / δ))) :
    let B :=
      24 * ((σ_v * C₁ + σ_w * C₂) / σ_u) *
        Real.sqrt ((p : ℝ) * Real.log (1 / δ) / (N : ℝ))
    P.real {ω | B < ‖G_med ω - G‖} ≤ δ ∧
      P.real {ω | B < spectralNorm (G_med ω - G)} ≤ δ ∧
      1 - δ ≤ P.real {ω | ‖G_med ω - G‖ ≤ B} ∧
      1 - δ ≤ P.real {ω | spectralNorm (G_med ω - G) ≤ B} := by
  intro B
  have hexp_res :=
    lemma_boosting_exponential G hIndep hMeas hG_med hσ_u hSum_pos hBucket hN hδ₀ hK.ge
  let B₀ := 3 * ((σ_v * C₁ + σ_w * C₂) / σ_u) * Real.sqrt ((p : ℝ) * (K : ℝ) / (N : ℝ))
  have hB₀_le_B : B₀ ≤ B := by
    have hlog_ge : 1 ≤ 32 * Real.log (1 / δ) := by
      have h1 : Real.log δ ≤ -1 / 32 := by
        calc
          Real.log δ ≤ Real.log (Real.exp (-1 / 32)) := Real.log_le_log hδ₀ hδ₁
          _ = -1 / 32 := Real.log_exp (-1 / 32)
      rw [one_div, Real.log_inv]
      linarith
    have hK_le : (K : ℝ) ≤ 64 * Real.log (1 / δ) := by
      rw [hK]
      have hlt : (Nat.ceil (32 * Real.log (1 / δ)) : ℝ) < 32 * Real.log (1 / δ) + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      linarith
    have hp_nonneg : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
    have hN_nonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    have hsqrt_le :
        Real.sqrt ((p : ℝ) * (K : ℝ) / (N : ℝ)) ≤
          8 * Real.sqrt ((p : ℝ) * Real.log (1 / δ) / (N : ℝ)) := by
      have h8 : (8 : ℝ) = Real.sqrt 64 := by
        rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h8, ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      have hnum : (p : ℝ) * (K : ℝ) ≤ 64 * ((p : ℝ) * Real.log (1 / δ)) := by
        calc
          (p : ℝ) * (K : ℝ) ≤ (p : ℝ) * (64 * Real.log (1 / δ)) :=
            mul_le_mul_of_nonneg_left hK_le hp_nonneg
          _ = 64 * ((p : ℝ) * Real.log (1 / δ)) := by ring
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hnum hN_nonneg
    dsimp only [B₀, B]
    have hcoef : 0 ≤ 3 * ((σ_v * C₁ + σ_w * C₂) / σ_u) := by positivity
    calc
      3 * ((σ_v * C₁ + σ_w * C₂) / σ_u) * Real.sqrt ((p : ℝ) * (K : ℝ) / (N : ℝ)) ≤
          3 * ((σ_v * C₁ + σ_w * C₂) / σ_u) *
            (8 * Real.sqrt ((p : ℝ) * Real.log (1 / δ) / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hsqrt_le hcoef
      _ = 24 * ((σ_v * C₁ + σ_w * C₂) / σ_u) *
            Real.sqrt ((p : ℝ) * Real.log (1 / δ) / (N : ℝ)) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (measureReal_mono ?_ (measure_ne_top P _)).trans hexp_res.2.2.1
    intro ω hω
    exact hB₀_le_B.trans_lt hω
  · refine (measureReal_mono ?_ (measure_ne_top P _)).trans hexp_res.2.2.2.1
    intro ω hω
    exact hB₀_le_B.trans_lt hω
  · refine hexp_res.2.2.2.2.1.trans (measureReal_mono ?_ (measure_ne_top P _))
    intro ω hω
    exact hω.trans hB₀_le_B
  · refine hexp_res.2.2.2.2.2.trans (measureReal_mono ?_ (measure_ne_top P _))
    intro ω hω
    exact hω.trans hB₀_le_B

end LemmaBoosting

/-! ### 3. Proof of Theorem 1 and Problem 1 -/

section TheoremMarkovParameters

variable {Ω : Type*} [MeasurableSpace Ω] {K M N T n m p : ℕ}

/-- **Theorem 1 (General $K$-bucket form)** (`\label{thm:markov_parameters}`, Section 4 L281–294):
for any $\delta \in (0, 1)$, $K \ge \lceil 32 \log(1/\delta) \rceil$,
$M \ge 96 (mT)^2 (\tilde{\sigma}_u^4 / \sigma_u^4)$, and $N = M K$, if the $K$ buckets
$(u_j, w_j, v_j)$ are mutually independent across $j \in \mathrm{Fin}\, K$ and satisfy the
fourth-moment input model (`IsFourthMomentInputSeq`) and heavy-tailed noise model
(`IsSecondMomentSeq`, `AreMutuallyIndepSeqs`), then the boosted Markov parameters estimator
$\hat{G}$ (`boostedMarkovEstimator`) satisfies both
$$\|\hat{G} - G\|_2 \le 3 \left(\frac{\sigma_v C_1 + \sigma_w C_2}{\sigma_u}\right)
\sqrt{\frac{p K}{N}} \quad \text{and} \quad
\|\hat{G} - G\|_F \le 3 \left(\frac{\sigma_v C_1 + \sigma_w C_2}{\sigma_u}\right)
\sqrt{\frac{p K}{N}}$$
with probability at least $1 - \delta$ (and failure probability at most $\delta$), where
$C_1 = 2\sqrt{3} \, T^{1.5} \sqrt{p m}$ and $C_2 = 2\sqrt{3} \, \|F\|_2 T^{2.5} \sqrt{n m}$. -/
theorem thm_markov_parameters_general {P : Measure Ω} [IsProbabilityMeasure P]
    [NeZero K] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero p]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    {u : Fin K → Ω → Fin M → Fin T → Fin m → ℝ}
    {w : Fin K → Ω → Fin M → Fin T → Fin n → ℝ}
    {v : Fin K → Ω → Fin M → Fin T → Fin p → ℝ}
    {σ_u σ_tilde_u σ_w σ_v δ : ℝ}
    (hBuckets : iIndepFun (fun j ω ↦ (u j ω, w j ω, v j ω)) P)
    (hu : ∀ j, IsFourthMomentInputSeq P (u j) σ_u σ_tilde_u)
    (hw : ∀ j, IsSecondMomentSeq P (w j) σ_w)
    (hv : ∀ j, IsSecondMomentSeq P (v j) σ_v)
    (hwu : ∀ j, AreMutuallyIndepSeqs P (w j) (u j))
    (hvu : ∀ j, AreMutuallyIndepSeqs P (v j) (u j))
    (hσ_u : 0 < σ_u) (hσ_w : 0 < σ_w) (hσ_v : 0 < σ_v)
    (hδ₀ : 0 < δ)
    (hK : Nat.ceil (32 * Real.log (1 / δ)) ≤ K)
    (hM : 96 * ((m * T : ℕ) : ℝ) ^ 2 * (σ_tilde_u ^ 4 / σ_u ^ 4) ≤ (M : ℝ))
    (hN : N = M * K) :
    let C₁ := markovConstC1 (2 * Real.sqrt 3) T p m
    let C₂ := markovConstC2 (2 * Real.sqrt 3) A C T m
    let G_hat := fun j ω ↦
      bucketOLSEstimator (bucketOutputMatrix A B C D (u j ω) (w j ω) (v j ω))
        (bucketInputMatrix (u j ω))
    let G_med := fun ω ↦ boostedMarkovEstimator (fun j ↦ G_hat j ω)
    let G := markovParameters A B C D T
    let Err := 3 * ((σ_v * C₁ + σ_w * C₂) / σ_u) * Real.sqrt ((p : ℝ) * (K : ℝ) / (N : ℝ))
    P.real {ω | Err < ‖G_med ω - G‖} ≤ δ ∧
      P.real {ω | Err < spectralNorm (G_med ω - G)} ≤ δ ∧
      1 - δ ≤ P.real {ω | ‖G_med ω - G‖ ≤ Err} ∧
      1 - δ ≤ P.real {ω | spectralNorm (G_med ω - G) ≤ Err} := by
  intro C₁ C₂ G_hat G_med G Err
  let TupleTy :=
    (Fin M → Fin T → Fin m → ℝ) × (Fin M → Fin T → Fin n → ℝ) × (Fin M → Fin T → Fin p → ℝ)
  let F_ols : TupleTy → (Fin p → (Fin T × Fin m) → ℝ) :=
    fun x r ka ↦
      bucketOLSEstimator (bucketOutputMatrix A B C D x.1 x.2.1 x.2.2) (bucketInputMatrix x.1) r ka
  have hF_meas : Measurable F_ols := by
    refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun ka ↦ ?_
    refine measurable_bucketOLSEstimator A B C D ?_ ?_ ?_ r ka
    · intro l t b
      exact (measurable_pi_apply b).comp
        ((measurable_pi_apply t).comp ((measurable_pi_apply l).comp measurable_fst))
    · intro l t b
      exact (measurable_pi_apply b).comp
        ((measurable_pi_apply t).comp
          ((measurable_pi_apply l).comp (measurable_fst.comp measurable_snd)))
    · intro l t r'
      exact (measurable_pi_apply r').comp
        ((measurable_pi_apply t).comp
          ((measurable_pi_apply l).comp (measurable_snd.comp measurable_snd)))
  have hG_hat_indep :
      iIndepFun (fun j ω (r : Fin p) (c : Fin T × Fin m) ↦ G_hat j ω r c) P :=
    hBuckets.comp (fun _ ↦ F_ols) (fun _ ↦ hF_meas)
  have hG_hat_meas : ∀ j r c, Measurable (fun ω ↦ G_hat j ω r c) := by
    intro j r c
    have hu' := (isSecondMomentSeq_def P (u j) σ_u).mp
      (((isFourthMomentInputSeq_def P (u j) σ_u σ_tilde_u).mp (hu j)).1)
    have hw' := (isSecondMomentSeq_def P (w j) σ_w).mp (hw j)
    have hv' := (isSecondMomentSeq_def P (v j) σ_v).mp (hv j)
    exact measurable_bucketOLSEstimator A B C D hu'.2.1 hw'.2.1 hv'.2.1 r c
  have hG_med_mem : ∀ ω, G_med ω ∈ empiricalFrechetMedianSet (fun j ↦ G_hat j ω) :=
    fun ω ↦ boostedMarkovEstimator_mem_empiricalFrechetMedianSet (fun j ↦ G_hat j ω)
  have hC₁_pos : 0 < C₁ := by
    dsimp only [C₁]
    rw [markovConstC1_def]
    have hT : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
    have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
    have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    positivity
  have hC₂_nonneg : 0 ≤ C₂ := by
    dsimp only [C₂]
    rw [markovConstC2_def]
    have hF : 0 ≤ spectralNorm (noiseTransferMatrix A C T) := spectralNorm_nonneg _
    positivity
  have hSum_pos : 0 < σ_v * C₁ + σ_w * C₂ :=
    add_pos_of_pos_of_nonneg (mul_pos hσ_v hC₁_pos) (mul_nonneg hσ_w.le hC₂_nonneg)
  have hBucket : ∀ j : Fin K,
      P.real {ω |
        Real.sqrt (8 / (M : ℝ)) * ((σ_v * C₁ + σ_w * C₂) / σ_u) <
          spectralNorm (G_hat j ω - G)} ≤ 1 / 8 := by
    intro j
    have hM_q :
        12 * (1 / (1 / 8 : ℝ)) * ((m * T : ℕ) : ℝ) ^ 2 * (σ_tilde_u ^ 4 / σ_u ^ 4) ≤ (M : ℝ) := by
      linarith
    have hpre :=
      (bound_before_boosting A B C D (hu j) (hw j) (hv j) (hwu j) (hvu j)
        hσ_u hσ_w hσ_v (by norm_num : (0 : ℝ) < 1 / 8) hM_q).1
    have hsqrt_eq :
        1 / Real.sqrt ((M : ℝ) * (1 / 8 : ℝ)) = Real.sqrt (8 / (M : ℝ)) := by
      rw [show (M : ℝ) * (1 / 8 : ℝ) = (M : ℝ) / 8 by ring,
        Real.sqrt_div (Nat.cast_nonneg M), Real.sqrt_div (by norm_num), one_div_div]
    dsimp only [G_hat, G, C₁, C₂]
    rwa [← hsqrt_eq]
  have hexp :=
    lemma_boosting_exponential G hG_hat_indep hG_hat_meas hG_med_mem hσ_u hSum_pos hBucket
      hN hδ₀ hK
  exact ⟨hexp.2.2.1, hexp.2.2.2.1, hexp.2.2.2.2.1, hexp.2.2.2.2.2⟩

/-- **Theorem 1 (Markov parameters recovery)** (`\label{thm:markov_parameters}`, Section 4
L281–294; Remark 1 L296):
for any confidence threshold $\delta \in (0, e^{-1/32}]$, $K = \lceil 32 \log(1/\delta) \rceil$,
$M \ge c_4 (mT)^2 (\tilde{\sigma}_u^4 / \sigma_u^4)$ with $c_4 = 96$, and $N = M K$, with
probability at least $1 - \delta$ (and failure probability at most $\delta$), the boosted Markov
parameters estimator $\hat{G}$ satisfies
$$\|\hat{G} - G\|_2 \le \|\hat{G} - G\|_F \le
\left(\frac{\sigma_v C_1 + \sigma_w C_2}{\sigma_u}\right) \sqrt{\frac{p \log(1/\delta)}{N}},$$
where $C_1 = c_1 T^{1.5} \sqrt{p m}$ and $C_2 = c_2 \|F\|_2 T^{2.5} \sqrt{n m}$ with universal
constants $c_1 = 48\sqrt{3}$ and $c_2 = 48\sqrt{3}$. -/
theorem thm_markov_parameters {P : Measure Ω} [IsProbabilityMeasure P]
    [NeZero K] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero p]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    {u : Fin K → Ω → Fin M → Fin T → Fin m → ℝ}
    {w : Fin K → Ω → Fin M → Fin T → Fin n → ℝ}
    {v : Fin K → Ω → Fin M → Fin T → Fin p → ℝ}
    {σ_u σ_tilde_u σ_w σ_v δ : ℝ}
    (hBuckets : iIndepFun (fun j ω ↦ (u j ω, w j ω, v j ω)) P)
    (hu : ∀ j, IsFourthMomentInputSeq P (u j) σ_u σ_tilde_u)
    (hw : ∀ j, IsSecondMomentSeq P (w j) σ_w)
    (hv : ∀ j, IsSecondMomentSeq P (v j) σ_v)
    (hwu : ∀ j, AreMutuallyIndepSeqs P (w j) (u j))
    (hvu : ∀ j, AreMutuallyIndepSeqs P (v j) (u j))
    (hσ_u : 0 < σ_u) (hσ_w : 0 < σ_w) (hσ_v : 0 < σ_v)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ Real.exp (-1 / 32))
    (hK : K = Nat.ceil (32 * Real.log (1 / δ)))
    (hM : 96 * ((m * T : ℕ) : ℝ) ^ 2 * (σ_tilde_u ^ 4 / σ_u ^ 4) ≤ (M : ℝ))
    (hN : N = M * K) :
    let C₁ := markovConstC1 (48 * Real.sqrt 3) T p m
    let C₂ := markovConstC2 (48 * Real.sqrt 3) A C T m
    let G_hat := fun j ω ↦
      bucketOLSEstimator (bucketOutputMatrix A B C D (u j ω) (w j ω) (v j ω))
        (bucketInputMatrix (u j ω))
    let G_med := fun ω ↦ boostedMarkovEstimator (fun j ↦ G_hat j ω)
    let G := markovParameters A B C D T
    let Err := ((σ_v * C₁ + σ_w * C₂) / σ_u) * Real.sqrt ((p : ℝ) * Real.log (1 / δ) / (N : ℝ))
    P.real {ω | Err < ‖G_med ω - G‖} ≤ δ ∧
      P.real {ω | Err < spectralNorm (G_med ω - G)} ≤ δ ∧
      1 - δ ≤ P.real {ω | ‖G_med ω - G‖ ≤ Err} ∧
      1 - δ ≤ P.real {ω | spectralNorm (G_med ω - G) ≤ Err} := by
  intro C₁ C₂ G_hat G_med G Err
  let TupleTy :=
    (Fin M → Fin T → Fin m → ℝ) × (Fin M → Fin T → Fin n → ℝ) × (Fin M → Fin T → Fin p → ℝ)
  let F_ols : TupleTy → (Fin p → (Fin T × Fin m) → ℝ) :=
    fun x r ka ↦
      bucketOLSEstimator (bucketOutputMatrix A B C D x.1 x.2.1 x.2.2) (bucketInputMatrix x.1) r ka
  have hF_meas : Measurable F_ols := by
    refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun ka ↦ ?_
    refine measurable_bucketOLSEstimator A B C D ?_ ?_ ?_ r ka
    · intro l t b
      exact (measurable_pi_apply b).comp
        ((measurable_pi_apply t).comp ((measurable_pi_apply l).comp measurable_fst))
    · intro l t b
      exact (measurable_pi_apply b).comp
        ((measurable_pi_apply t).comp
          ((measurable_pi_apply l).comp (measurable_fst.comp measurable_snd)))
    · intro l t r'
      exact (measurable_pi_apply r').comp
        ((measurable_pi_apply t).comp
          ((measurable_pi_apply l).comp (measurable_snd.comp measurable_snd)))
  have hG_hat_indep :
      iIndepFun (fun j ω (r : Fin p) (c : Fin T × Fin m) ↦ G_hat j ω r c) P :=
    hBuckets.comp (fun _ ↦ F_ols) (fun _ ↦ hF_meas)
  have hG_hat_meas : ∀ j r c, Measurable (fun ω ↦ G_hat j ω r c) := by
    intro j r c
    have hu' := (isSecondMomentSeq_def P (u j) σ_u).mp
      (((isFourthMomentInputSeq_def P (u j) σ_u σ_tilde_u).mp (hu j)).1)
    have hw' := (isSecondMomentSeq_def P (w j) σ_w).mp (hw j)
    have hv' := (isSecondMomentSeq_def P (v j) σ_v).mp (hv j)
    exact measurable_bucketOLSEstimator A B C D hu'.2.1 hw'.2.1 hv'.2.1 r c
  have hG_med_mem : ∀ ω, G_med ω ∈ empiricalFrechetMedianSet (fun j ↦ G_hat j ω) :=
    fun ω ↦ boostedMarkovEstimator_mem_empiricalFrechetMedianSet (fun j ↦ G_hat j ω)
  let C₁₀ := markovConstC1 (2 * Real.sqrt 3) T p m
  let C₂₀ := markovConstC2 (2 * Real.sqrt 3) A C T m
  have hC₁₀_pos : 0 < C₁₀ := by
    dsimp only [C₁₀]
    rw [markovConstC1_def]
    have hT : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
    have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
    have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    positivity
  have hC₂₀_nonneg : 0 ≤ C₂₀ := by
    dsimp only [C₂₀]
    rw [markovConstC2_def]
    have hF : 0 ≤ spectralNorm (noiseTransferMatrix A C T) := spectralNorm_nonneg _
    positivity
  have hSum_pos : 0 < σ_v * C₁₀ + σ_w * C₂₀ :=
    add_pos_of_pos_of_nonneg (mul_pos hσ_v hC₁₀_pos) (mul_nonneg hσ_w.le hC₂₀_nonneg)
  have hBucket : ∀ j : Fin K,
      P.real {ω |
        Real.sqrt (8 / (M : ℝ)) * ((σ_v * C₁₀ + σ_w * C₂₀) / σ_u) <
          spectralNorm (G_hat j ω - G)} ≤ 1 / 8 := by
    intro j
    have hM_q :
        12 * (1 / (1 / 8 : ℝ)) * ((m * T : ℕ) : ℝ) ^ 2 * (σ_tilde_u ^ 4 / σ_u ^ 4) ≤ (M : ℝ) := by
      linarith
    have hpre :=
      (bound_before_boosting A B C D (hu j) (hw j) (hv j) (hwu j) (hvu j)
        hσ_u hσ_w hσ_v (by norm_num : (0 : ℝ) < 1 / 8) hM_q).1
    have hsqrt_eq :
        1 / Real.sqrt ((M : ℝ) * (1 / 8 : ℝ)) = Real.sqrt (8 / (M : ℝ)) := by
      rw [show (M : ℝ) * (1 / 8 : ℝ) = (M : ℝ) / 8 by ring,
        Real.sqrt_div (Nat.cast_nonneg M), Real.sqrt_div (by norm_num), one_div_div]
    dsimp only [G_hat, G, C₁₀, C₂₀]
    rwa [← hsqrt_eq]
  have hboost :=
    lemma_boosting G hG_hat_indep hG_hat_meas hG_med_mem hσ_u hSum_pos hBucket hN hδ₀ hδ₁ hK
  have hC₁_eq : C₁ = 24 * C₁₀ := by
    dsimp only [C₁, C₁₀]
    rw [markovConstC1_def, markovConstC1_def]
    ring
  have hC₂_eq : C₂ = 24 * C₂₀ := by
    dsimp only [C₂, C₂₀]
    rw [markovConstC2_def, markovConstC2_def]
    ring
  have hErr_eq :
      24 * ((σ_v * C₁₀ + σ_w * C₂₀) / σ_u) *
          Real.sqrt ((p : ℝ) * Real.log (1 / δ) / (N : ℝ)) = Err := by
    dsimp only [Err]
    rw [hC₁_eq, hC₂_eq]
    ring
  dsimp only at hboost
  rwa [hErr_eq] at hboost

/-- **Solution to Problem 1** (`\label{pblm:robust_sysID}`, Section 2 L208–216):
given any confidence parameter $\delta \in (0, e^{-1/32}]$, the sample complexity threshold
$$N_S(\delta) = \lceil 32 \log(1/\delta) \rceil \cdot
\left\lceil 96 (mT)^2 (\tilde{\sigma}_u^4 / \sigma_u^4) \right\rceil$$
and error bound
$$\epsilon(\delta, N) = \left(\frac{\sigma_v C_1 + \sigma_w C_2}{\sigma_u}\right)
\sqrt{\frac{p \log(1/\delta)}{N}}$$
ensure that for any rollout budget $N = M K \ge N_S(\delta)$ partitioned into
$K = \lceil 32 \log(1/\delta) \rceil$ buckets of $M \ge 96 (mT)^2 (\tilde{\sigma}_u^4 / \sigma_u^4)$
rollouts, the 3-step boosted estimator $\hat{G}$ satisfies
$\mathbb{P}(\|\hat{G} - G\|_2 \le \epsilon(\delta, N)) \ge 1 - \delta$ and
$\mathbb{P}(\|\hat{G} - G\|_F \le \epsilon(\delta, N)) \ge 1 - \delta$. -/
theorem problem_robust_sysID {P : Measure Ω} [IsProbabilityMeasure P]
    [NeZero K] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero p]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    {u : Fin K → Ω → Fin M → Fin T → Fin m → ℝ}
    {w : Fin K → Ω → Fin M → Fin T → Fin n → ℝ}
    {v : Fin K → Ω → Fin M → Fin T → Fin p → ℝ}
    {σ_u σ_tilde_u σ_w σ_v δ : ℝ}
    (hBuckets : iIndepFun (fun j ω ↦ (u j ω, w j ω, v j ω)) P)
    (hu : ∀ j, IsFourthMomentInputSeq P (u j) σ_u σ_tilde_u)
    (hw : ∀ j, IsSecondMomentSeq P (w j) σ_w)
    (hv : ∀ j, IsSecondMomentSeq P (v j) σ_v)
    (hwu : ∀ j, AreMutuallyIndepSeqs P (w j) (u j))
    (hvu : ∀ j, AreMutuallyIndepSeqs P (v j) (u j))
    (hσ_u : 0 < σ_u) (hσ_w : 0 < σ_w) (hσ_v : 0 < σ_v)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ Real.exp (-1 / 32))
    (hK : K = Nat.ceil (32 * Real.log (1 / δ)))
    (hM : Nat.ceil (96 * ((m * T : ℕ) : ℝ) ^ 2 * (σ_tilde_u ^ 4 / σ_u ^ 4)) ≤ M)
    (hN : N = M * K) :
    let N_S : ℕ :=
      Nat.ceil (32 * Real.log (1 / δ)) *
        Nat.ceil (96 * ((m * T : ℕ) : ℝ) ^ 2 * (σ_tilde_u ^ 4 / σ_u ^ 4))
    let C₁ := markovConstC1 (48 * Real.sqrt 3) T p m
    let C₂ := markovConstC2 (48 * Real.sqrt 3) A C T m
    let ε_bound :=
      ((σ_v * C₁ + σ_w * C₂) / σ_u) * Real.sqrt ((p : ℝ) * Real.log (1 / δ) / (N : ℝ))
    let G_med := fun ω ↦
      boostedMarkovEstimator fun j ↦
        bucketOLSEstimator (bucketOutputMatrix A B C D (u j ω) (w j ω) (v j ω))
          (bucketInputMatrix (u j ω))
    let G := markovParameters A B C D T
    N_S ≤ N ∧
      1 - δ ≤ P.real {ω | spectralNorm (G_med ω - G) ≤ ε_bound} ∧
      1 - δ ≤ P.real {ω | ‖G_med ω - G‖ ≤ ε_bound} := by
  intro N_S C₁ C₂ ε_bound G_med G
  have hNS_le : N_S ≤ N := by
    dsimp only [N_S]
    rw [hN, ← hK, Nat.mul_comm]
    exact Nat.mul_le_mul_right K hM
  have hM_real : 96 * ((m * T : ℕ) : ℝ) ^ 2 * (σ_tilde_u ^ 4 / σ_u ^ 4) ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hM)
  have hthm :=
    thm_markov_parameters A B C D hBuckets hu hw hv hwu hvu hσ_u hσ_w hσ_v hδ₀ hδ₁ hK hM_real hN
  exact ⟨hNS_le, hthm.2.2.2, hthm.2.2.1⟩

end TheoremMarkovParameters

end Papers.arxiv_2504_18444
