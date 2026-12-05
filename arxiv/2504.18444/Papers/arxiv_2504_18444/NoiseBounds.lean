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

public import Papers.arxiv_2504_18444.Invertibility

/-!
# Process-Noise Bound (Lemma 2), Measurement-Noise Bound (Lemma 3), and Pre-Boosting OLS Error

This module formalizes Lemma 2
with its Appendix B.1.1 proof, Lemma 3
with its Appendix B.1.2 proof, and the combined single-bucket pre-boosting
OLS error bound from Section 4 and Appendix B of
`arXiv:2504.18444v1`.

## Main declarations

- `Papers.arxiv_2504_18444.processNoiseCrossBlock`,
  `Papers.arxiv_2504_18444.frobenius_norm_sq_bucketProcessNoise_mul_transpose`,
  `Papers.arxiv_2504_18444.expectation_frobenius_norm_sq_processNoiseCrossBlock`,
  `Papers.arxiv_2504_18444.eqn_num_1`,
  `Papers.arxiv_2504_18444.lemma_process_noise`:
  block decomposition of $W_j U_j^\top$, Appendix B.1.1 equation `\label{eqn:num_1}`, and Lemma 2.
- `Papers.arxiv_2504_18444.measNoiseCrossBlock`,
  `Papers.arxiv_2504_18444.frobenius_norm_sq_bucketMeasNoise_mul_transpose`,
  `Papers.arxiv_2504_18444.expectation_frobenius_norm_sq_measNoiseCrossBlock`,
  `Papers.arxiv_2504_18444.eqn_num_2`,
  `Papers.arxiv_2504_18444.lemma_measurement_noise`:
  block decomposition of $V_j U_j^\top$, Appendix B.1.2 equation `\label{eqn:num_2}`, and Lemma 3.
- `Papers.arxiv_2504_18444.markovConstC1`,
  `Papers.arxiv_2504_18444.markovConstC2`,
  `Papers.arxiv_2504_18444.bound_before_boosting`:
  dimension/system constants $C_1, C_2$ and the single-bucket pre-boosting
  OLS error bound.

## Source correspondence

- `arXiv_V1.tex` (`arXiv:2504.18444v1`):
  - Lemma 2 (`\label{lemma:process_noise}`, L311–316) and
    Appendix B.1.1 (`\label{eqn:num_1}`, L450–460):
    `processNoiseCrossBlock`, `frobenius_norm_sq_bucketProcessNoise_mul_transpose`,
    `expectation_frobenius_norm_sq_processNoiseCrossBlock`, `eqn_num_1`,
    `lemma_process_noise`.
  - Lemma 3 (`\label{lemma:measurement_noise}`, L318–323) and Appendix B.1.2 (`\label{eqn:num_2}`,
    L461–479):
    `measNoiseCrossBlock`, `frobenius_norm_sq_bucketMeasNoise_mul_transpose`,
    `expectation_frobenius_norm_sq_measNoiseCrossBlock`, `eqn_num_2`,
    `lemma_measurement_noise`.
  - Pre-boosting single-bucket OLS bound (`\label{eqn:bound_before_boosting}`, L325–329):
    `markovConstC1`, `markovConstC2`, `bound_before_boosting`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix BigOperators RealInnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_18444

/-! ### 1. Proof of Lemma 2 (`\label{lemma:process_noise}`, Appendix B.1.1) -/

section LemmaProcessNoise

variable {Ω : Type*} [MeasurableSpace Ω] {M T n m : ℕ}

private lemma memLp_two_mul_of_indepFun {P : Measure Ω} {f g : Ω → ℝ}
    (hfg : IndepFun f g P) (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    MemLp (fun ω ↦ f ω * g ω) 2 P := by
  have hfg_eq : (fun ω ↦ f ω * g ω) = f * g := rfl
  rw [hfg_eq, memLp_two_iff_integrable_sq (hf_meas.mul hg_meas).aestronglyMeasurable]
  have heq : (fun ω ↦ ((f * g) ω) ^ 2) = ((fun ω ↦ (f ω) ^ 2) * (fun ω ↦ (g ω) ^ 2)) := by
    ext ω
    simp [Pi.mul_apply, mul_pow]
  rw [heq]
  have hsq_indep : IndepFun (fun ω ↦ (f ω) ^ 2) (fun ω ↦ (g ω) ^ 2) P :=
    hfg.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  exact hsq_indep.integrable_mul hf.integrable_sq hg.integrable_sq

/-- The $(k, l)$-th block $(W_j U_j^\top)_{k, l} \in \mathbb{R}^{n \times m}$ of the process-noise
cross-covariance matrix $W_j U_j^\top$ for $k, l \in \mathrm{Fin}\, T$
(Appendix B.1.1, L451–453). -/
def processNoiseCrossBlock
    (w : Fin M → Fin T → Fin n → ℝ) (u : Fin M → Fin T → Fin m → ℝ)
    (k l : Fin T) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun a b ↦ (bucketProcessNoiseMatrix w * (bucketInputMatrix u)ᵀ) (k, a) (l, b)

/-- Unfolding lemma for `processNoiseCrossBlock`. -/
theorem processNoiseCrossBlock_def
    (w : Fin M → Fin T → Fin n → ℝ) (u : Fin M → Fin T → Fin m → ℝ)
    (k l : Fin T) :
    processNoiseCrossBlock w u k l =
      Matrix.of fun a b ↦
        (bucketProcessNoiseMatrix w * (bucketInputMatrix u)ᵀ) (k, a) (l, b) := by rfl

/-- Entrywise evaluation of `processNoiseCrossBlock`. -/
@[simp]
theorem processNoiseCrossBlock_apply
    (w : Fin M → Fin T → Fin n → ℝ) (u : Fin M → Fin T → Fin m → ℝ)
    (k l : Fin T) (a : Fin n) (b : Fin m) :
    processNoiseCrossBlock w u k l a b =
      (bucketProcessNoiseMatrix w * (bucketInputMatrix u)ᵀ) (k, a) (l, b) := by rfl

/-- Active time-index subset $\{s \in \mathrm{Fin}\, T \mid \max(k, l) \le s\}$ of cardinality
$T_{k, l} = T - \max(k, l)$ in the block sum for $(W_j U_j^\top)_{k, l}$
(Appendix B.1.1, L453). -/
def activeTimeSlice (k l : Fin T) : Finset (Fin T) :=
  Finset.univ.filter fun s : Fin T ↦ max k.1 l.1 ≤ s.1

/-- Membership in `activeTimeSlice k l`. -/
@[simp]
theorem mem_activeTimeSlice (k l s : Fin T) :
    s ∈ activeTimeSlice k l ↔ max k.1 l.1 ≤ s.1 := by
  simp [activeTimeSlice]

/-- The cardinality of `activeTimeSlice k l` is at most $T$ (Appendix B.1.1, step `(c)`). -/
theorem card_activeTimeSlice_le (k l : Fin T) :
    (activeTimeSlice k l).card ≤ T :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)

/-- Representation of `processNoiseCrossBlock w u k l` as a sum of $M \cdot |S_{k, l}|$ rank-1 outer
products $w_{s - k}^{(i)} (u_{s - l}^{(i)})^\top$ (Appendix B.1.1, L452). -/
theorem processNoiseCrossBlock_eq_sum_vecMulVec
    (w : Fin M → Fin T → Fin n → ℝ) (u : Fin M → Fin T → Fin m → ℝ)
    (k l : Fin T) :
    processNoiseCrossBlock w u k l =
      ∑ is ∈ Finset.univ ×ˢ activeTimeSlice k l,
        vecMulVec
          (fun a ↦ if hk : k.1 ≤ is.2.1 then w is.1 ⟨is.2.1 - k.1, by omega⟩ a else 0)
          (fun b ↦ if hl : l.1 ≤ is.2.1 then u is.1 ⟨is.2.1 - l.1, by omega⟩ b else 0) := by
  ext a b
  simp only [processNoiseCrossBlock_apply, Matrix.mul_apply, Matrix.transpose_apply,
    bucketProcessNoiseMatrix_apply, bucketInputMatrix_apply, rolloutToeplitzMatrix_apply,
    Matrix.sum_apply, vecMulVec_apply]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun is _ his ↦ ?_
  simp only [Finset.mem_product, Finset.mem_univ, mem_activeTimeSlice, true_and,
    max_le_iff, not_and_or] at his
  rcases his with hk | hl
  · simp [hk]
  · simp [hl]

/-- Block decomposition of the squared Frobenius norm of $W_j U_j^\top$
(Appendix B.1.1, L459):
$\|W_j U_j^\top\|_F^2 = \sum_{k \in \mathrm{Fin}\, T} \sum_{l \in \mathrm{Fin}\, T}
\|(W_j U_j^\top)_{k, l}\|_F^2$. -/
theorem frobenius_norm_sq_bucketProcessNoise_mul_transpose
    (w : Fin M → Fin T → Fin n → ℝ) (u : Fin M → Fin T → Fin m → ℝ) :
    ‖bucketProcessNoiseMatrix w * (bucketInputMatrix u)ᵀ‖ ^ 2 =
      ∑ k : Fin T, ∑ l : Fin T, ‖processNoiseCrossBlock w u k l‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq_sum_sq, processNoiseCrossBlock_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact Finset.sum_comm

/-- Appendix B.1.1, steps `(a)–(c)` (`\label{eqn:num_1}`, L453–458): for each block $(k, l)$,
$\mathbb{E}[\|(W_j U_j^\top)_{k, l}\|_F^2] =
M \cdot |\mathrm{activeTimeSlice}\, k\, l| \cdot \sigma_u^2 \sigma_w^2 n m \le
M T \sigma_u^2 \sigma_w^2 n m$. -/
theorem expectation_frobenius_norm_sq_processNoiseCrossBlock
    {P : Measure Ω} [IsProbabilityMeasure P]
    {w : Ω → Fin M → Fin T → Fin n → ℝ} {u : Ω → Fin M → Fin T → Fin m → ℝ}
    {σ_w σ_u : ℝ}
    (hw : IsSecondMomentSeq P w σ_w) (hu : IsSecondMomentSeq P u σ_u)
    (hwu : AreMutuallyIndepSeqs P w u) (k l : Fin T) :
    (∫ ω, ‖processNoiseCrossBlock (w ω) (u ω) k l‖ ^ 2 ∂P) =
        (M : ℝ) * ((activeTimeSlice k l).card : ℝ) * σ_u ^ 2 * σ_w ^ 2 * (n : ℝ) * (m : ℝ) ∧
      (∫ ω, ‖processNoiseCrossBlock (w ω) (u ω) k l‖ ^ 2 ∂P) ≤
        (M : ℝ) * (T : ℝ) * σ_u ^ 2 * σ_w ^ 2 * (n : ℝ) * (m : ℝ) := by
  have hw' := (isSecondMomentSeq_def P w σ_w).mp hw
  have hu' := (isSecondMomentSeq_def P u σ_u).mp hu
  have hwu' := (areMutuallyIndepSeqs_def P w u).mp hwu
  let S : Finset (Fin M × Fin T) := Finset.univ ×ˢ activeTimeSlice k l
  let Z : Fin M × Fin T → Ω → Matrix (Fin n) (Fin m) ℝ :=
    fun is ω ↦
      vecMulVec
        (fun a ↦ if hk : k.1 ≤ is.2.1 then w ω is.1 ⟨is.2.1 - k.1, by omega⟩ a else 0)
        (fun b ↦ if hl : l.1 ≤ is.2.1 then u ω is.1 ⟨is.2.1 - l.1, by omega⟩ b else 0)
  have hZ_memLp : ∀ is ∈ S, ∀ a b, MemLp (fun ω ↦ Z is ω a b) 2 P := by
    intro is his a b
    have hs := (Finset.mem_product.mp his).2
    rw [mem_activeTimeSlice, max_le_iff] at hs
    let tw : Fin T := ⟨is.2.1 - k.1, by omega⟩
    let tu : Fin T := ⟨is.2.1 - l.1, by omega⟩
    have heq : (fun ω ↦ Z is ω a b) = fun ω ↦ w ω is.1 tw a * u ω is.1 tu b := by
      ext ω
      dsimp only [Z, tw, tu]
      rw [vecMulVec_apply]
      simp only [hs.1, hs.2, ↓reduceDIte]
    rw [heq]
    have hind_ab : IndepFun (fun ω ↦ w ω is.1 tw a) (fun ω ↦ u ω is.1 tu b) P :=
      (hwu'.1 is.1 tw is.1 tu).comp (measurable_pi_apply a) (measurable_pi_apply b)
    exact memLp_two_mul_of_indepFun hind_ab
      (hw'.2.1 is.1 tw a) (hu'.2.1 is.1 tu b) (hw'.2.2.1 is.1 tw a) (hu'.2.2.1 is.1 tu b)
  have hZ_zero : ∀ is ∈ S, matrixExpectation P (Z is) = 0 := by
    intro is his
    have hs := (Finset.mem_product.mp his).2
    rw [mem_activeTimeSlice, max_le_iff] at hs
    let tw : Fin T := ⟨is.2.1 - k.1, by omega⟩
    let tu : Fin T := ⟨is.2.1 - l.1, by omega⟩
    ext a b
    rw [matrixExpectation_apply, Matrix.zero_apply]
    have heq : (fun ω ↦ Z is ω a b) =
        ((fun ω ↦ w ω is.1 tw a) * (fun ω ↦ u ω is.1 tu b)) := by
      ext ω
      dsimp only [Z, tw, tu, Pi.mul_apply]
      rw [vecMulVec_apply]
      simp only [hs.1, hs.2, ↓reduceDIte]
    rw [heq]
    have hind_ab : IndepFun (fun ω ↦ w ω is.1 tw a) (fun ω ↦ u ω is.1 tu b) P :=
      (hwu'.1 is.1 tw is.1 tu).comp (measurable_pi_apply a) (measurable_pi_apply b)
    rw [hind_ab.integral_mul_eq_mul_integral
      (hw'.2.1 is.1 tw a).aestronglyMeasurable (hu'.2.1 is.1 tu b).aestronglyMeasurable,
      hw'.2.2.2.1 is.1 tw a, zero_mul]
  have hZ_indep : ∀ a b,
      Set.Pairwise (S : Set (Fin M × Fin T)) fun is₁ is₂ ↦
        IndepFun (fun ω ↦ Z is₁ ω a b) (fun ω ↦ Z is₂ ω a b) P := by
    intro a b is₁ his₁ is₂ his₂ hne
    have hs₁ := (Finset.mem_product.mp his₁).2
    have hs₂ := (Finset.mem_product.mp his₂).2
    rw [mem_activeTimeSlice, max_le_iff] at hs₁ hs₂
    let tw₁ : Fin T := ⟨is₁.2.1 - k.1, by omega⟩
    let tu₁ : Fin T := ⟨is₁.2.1 - l.1, by omega⟩
    let tw₂ : Fin T := ⟨is₂.2.1 - k.1, by omega⟩
    let tu₂ : Fin T := ⟨is₂.2.1 - l.1, by omega⟩
    have hg_meas : ∀ idx, Measurable (jointCoordFamily w u a b idx) := by
      rintro (lt | lt)
      · rw [jointCoordFamily_inl_eq]
        exact hw'.2.1 lt.1 lt.2 a
      · rw [jointCoordFamily_inr_eq]
        exact hu'.2.1 lt.1 lt.2 b
    have hne_w : (Sum.inl (is₁.1, tw₁) : (Fin M × Fin T) ⊕ (Fin M × Fin T)) ≠
        Sum.inl (is₂.1, tw₂) := by
      intro h
      have hpair := Sum.inl.inj h
      have hi : is₁.1 = is₂.1 := (Prod.mk.inj hpair).1
      have htw : is₁.2.1 - k.1 = is₂.2.1 - k.1 :=
        congrArg Fin.val (Prod.mk.inj hpair).2
      exact hne (Prod.ext hi (Fin.ext (by omega)))
    have hne_u : (Sum.inr (is₁.1, tu₁) : (Fin M × Fin T) ⊕ (Fin M × Fin T)) ≠
        Sum.inr (is₂.1, tu₂) := by
      intro h
      have hpair := Sum.inr.inj h
      have hi : is₁.1 = is₂.1 := (Prod.mk.inj hpair).1
      have htu : is₁.2.1 - l.1 = is₂.2.1 - l.1 :=
        congrArg Fin.val (Prod.mk.inj hpair).2
      exact hne (Prod.ext hi (Fin.ext (by omega)))
    have hmul := (hwu'.2 a b).indepFun_mul_mul hg_meas
      (Sum.inl (is₁.1, tw₁)) (Sum.inr (is₁.1, tu₁))
      (Sum.inl (is₂.1, tw₂)) (Sum.inr (is₂.1, tu₂))
      hne_w (by simp) (by simp) hne_u
    have heq₁ : (fun ω ↦ Z is₁ ω a b) =
        (jointCoordFamily w u a b (Sum.inl (is₁.1, tw₁)) *
          jointCoordFamily w u a b (Sum.inr (is₁.1, tu₁))) := by
      ext ω
      dsimp only [Z, tw₁, tu₁, Pi.mul_apply]
      rw [vecMulVec_apply, jointCoordFamily_inl, jointCoordFamily_inr]
      simp only [hs₁.1, hs₁.2, ↓reduceDIte]
    have heq₂ : (fun ω ↦ Z is₂ ω a b) =
        (jointCoordFamily w u a b (Sum.inl (is₂.1, tw₂)) *
          jointCoordFamily w u a b (Sum.inr (is₂.1, tu₂))) := by
      ext ω
      dsimp only [Z, tw₂, tu₂, Pi.mul_apply]
      rw [vecMulVec_apply, jointCoordFamily_inl, jointCoordFamily_inr]
      simp only [hs₂.1, hs₂.2, ↓reduceDIte]
    rw [heq₁, heq₂]
    exact hmul
  have hsum_norm :
      (∫ ω, ‖processNoiseCrossBlock (w ω) (u ω) k l‖ ^ 2 ∂P) =
        ∑ is ∈ S, ∫ ω, ‖Z is ω‖ ^ 2 ∂P := by
    have heq : (fun ω ↦ ‖processNoiseCrossBlock (w ω) (u ω) k l‖ ^ 2) =
        fun ω ↦ ‖∑ is ∈ S, Z is ω‖ ^ 2 := by
      ext ω
      rw [processNoiseCrossBlock_eq_sum_vecMulVec]
    rw [heq]
    exact expectation_frobenius_norm_sq_sum_eq S Z hZ_memLp hZ_indep hZ_zero
  have hterm : ∀ is ∈ S,
      (∫ ω, ‖Z is ω‖ ^ 2 ∂P) = σ_u ^ 2 * σ_w ^ 2 * (n : ℝ) * (m : ℝ) := by
    intro is his
    have hs := (Finset.mem_product.mp his).2
    rw [mem_activeTimeSlice, max_le_iff] at hs
    let tw : Fin T := ⟨is.2.1 - k.1, by omega⟩
    let tu : Fin T := ⟨is.2.1 - l.1, by omega⟩
    have heq : (fun ω ↦ ‖Z is ω‖ ^ 2) =
        fun ω ↦ ‖vecMulVec (w ω is.1 tw) (u ω is.1 tu)‖ ^ 2 := by
      ext ω
      congr 2
      ext a b
      dsimp only [Z, tw, tu]
      rw [vecMulVec_apply, vecMulVec_apply]
      simp only [hs.1, hs.2, ↓reduceDIte]
    rw [heq]
    have hind_vec : IndepFun (fun ω ↦ w ω is.1 tw) (fun ω ↦ u ω is.1 tu) P :=
      hwu'.1 is.1 tw is.1 tu
    have hφ_w : Measurable (fun v : Fin n → ℝ ↦ ∑ a : Fin n, (v a) ^ 2) :=
      Finset.measurable_sum Finset.univ fun a _ ↦ (measurable_pi_apply a).pow_const 2
    have hφ_u : Measurable (fun v : Fin m → ℝ ↦ ∑ b : Fin m, (v b) ^ 2) :=
      Finset.measurable_sum Finset.univ fun b _ ↦ (measurable_pi_apply b).pow_const 2
    have hind_sq :
        IndepFun (fun ω ↦ ∑ a : Fin n, (w ω is.1 tw a) ^ 2)
          (fun ω ↦ ∑ b : Fin m, (u ω is.1 tu b) ^ 2) P :=
      hind_vec.comp hφ_w hφ_u
    rw [expectation_frobenius_norm_sq_vecMulVec_indep
      (fun a ↦ hw'.2.2.1 is.1 tw a) (fun b ↦ hu'.2.2.1 is.1 tu b) hind_sq,
      hw.integral_sum_sq is.1 tw, hu.integral_sum_sq is.1 tu]
    ring
  have hexact :
      (∫ ω, ‖processNoiseCrossBlock (w ω) (u ω) k l‖ ^ 2 ∂P) =
        (M : ℝ) * ((activeTimeSlice k l).card : ℝ) * σ_u ^ 2 * σ_w ^ 2 * (n : ℝ) * (m : ℝ) := by
    rw [hsum_norm, Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_product, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    ring
  refine ⟨hexact, ?_⟩
  rw [hexact]
  have hcard : ((activeTimeSlice k l).card : ℝ) ≤ (T : ℝ) :=
    Nat.cast_le.mpr (card_activeTimeSlice_le k l)
  have hσ_w : 0 ≤ σ_w := hw'.1
  have hσ_u : 0 ≤ σ_u := hu'.1
  have hnonneg : 0 ≤ (M : ℝ) * σ_u ^ 2 * σ_w ^ 2 * (n : ℝ) * (m : ℝ) := by positivity
  nlinarith

/-- Appendix B.1.1, equation `\label{eqn:num_1}` (L453–458): for any $\gamma > 0$,
$\mathbb{P}(\|(W_j U_j^\top)_{k, l}\|_F^2 \ge \gamma^2) \le
M T \sigma_u^2 \sigma_w^2 n m / \gamma^2$. -/
theorem eqn_num_1 {P : Measure Ω} [IsProbabilityMeasure P]
    {w : Ω → Fin M → Fin T → Fin n → ℝ} {u : Ω → Fin M → Fin T → Fin m → ℝ}
    {σ_w σ_u γ : ℝ}
    (hw : IsSecondMomentSeq P w σ_w) (hu : IsSecondMomentSeq P u σ_u)
    (hwu : AreMutuallyIndepSeqs P w u) (k l : Fin T) (hγ : 0 < γ) :
    P.real {ω | γ ^ 2 ≤ ‖processNoiseCrossBlock (w ω) (u ω) k l‖ ^ 2} ≤
      ((M : ℝ) * (T : ℝ) * σ_u ^ 2 * σ_w ^ 2 * (n : ℝ) * (m : ℝ)) / γ ^ 2 := by
  have hw' := (isSecondMomentSeq_def P w σ_w).mp hw
  have hu' := (isSecondMomentSeq_def P u σ_u).mp hu
  have hwu' := (areMutuallyIndepSeqs_def P w u).mp hwu
  have hmemLp : ∀ a b, MemLp (fun ω ↦ processNoiseCrossBlock (w ω) (u ω) k l a b) 2 P := by
    intro a b
    have heq : (fun ω ↦ processNoiseCrossBlock (w ω) (u ω) k l a b) =
        ∑ is ∈ Finset.univ ×ˢ activeTimeSlice k l,
          fun ω ↦
            (if hk : k.1 ≤ is.2.1 then w ω is.1 ⟨is.2.1 - k.1, by omega⟩ a else 0) *
              (if hl : l.1 ≤ is.2.1 then u ω is.1 ⟨is.2.1 - l.1, by omega⟩ b else 0) := by
      ext ω
      rw [processNoiseCrossBlock_eq_sum_vecMulVec]
      simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
    rw [heq]
    refine memLp_finsetSum' _ fun is his ↦ ?_
    have hs := (Finset.mem_product.mp his).2
    rw [mem_activeTimeSlice, max_le_iff] at hs
    let tw : Fin T := ⟨is.2.1 - k.1, by omega⟩
    let tu : Fin T := ⟨is.2.1 - l.1, by omega⟩
    have hterm :
        (fun ω ↦
            (if hk : k.1 ≤ is.2.1 then w ω is.1 ⟨is.2.1 - k.1, by omega⟩ a else 0) *
              (if hl : l.1 ≤ is.2.1 then u ω is.1 ⟨is.2.1 - l.1, by omega⟩ b else 0)) =
          fun ω ↦ w ω is.1 tw a * u ω is.1 tu b := by
      ext ω
      dsimp only [tw, tu]
      simp only [hs.1, hs.2, ↓reduceDIte]
    rw [hterm]
    have hind_ab : IndepFun (fun ω ↦ w ω is.1 tw a) (fun ω ↦ u ω is.1 tu b) P :=
      (hwu'.1 is.1 tw is.1 tu).comp (measurable_pi_apply a) (measurable_pi_apply b)
    exact memLp_two_mul_of_indepFun hind_ab
      (hw'.2.1 is.1 tw a) (hu'.2.1 is.1 tu b) (hw'.2.2.1 is.1 tw a) (hu'.2.2.1 is.1 tu b)
  have hint : Integrable (fun ω ↦ ‖processNoiseCrossBlock (w ω) (u ω) k l‖ ^ 2) P :=
    integrable_frobenius_norm_sq P hmemLp
  exact (measureReal_frobenius_norm_sq_ge_le P hint hγ).trans
    (div_le_div_of_nonneg_right
      (expectation_frobenius_norm_sq_processNoiseCrossBlock hw hu hwu k l).2 (sq_nonneg γ))

private lemma rpow_two_point_five_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (2.5 : ℝ)) ^ 2 = x ^ 5 := by
  rw [← Real.rpow_natCast (x ^ (2.5 : ℝ)) 2, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_one_point_five_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1.5 : ℝ)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast (x ^ (1.5 : ℝ)) 2, ← Real.rpow_mul hx]
  norm_num

private lemma measurable_bucketProcessNoise_mul_transpose
    {w : Ω → Fin M → Fin T → Fin n → ℝ} {u : Ω → Fin M → Fin T → Fin m → ℝ}
    (hw : ∀ l t a, Measurable (fun ω ↦ w ω l t a))
    (hu : ∀ l t b, Measurable (fun ω ↦ u ω l t b))
    (ka : Fin T × Fin n) (lb : Fin T × Fin m) :
    Measurable (fun ω ↦
      (bucketProcessNoiseMatrix (w ω) * (bucketInputMatrix (u ω))ᵀ) ka lb) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, bucketProcessNoiseMatrix_apply,
    bucketInputMatrix_apply, rolloutToeplitzMatrix_apply]
  refine Finset.measurable_sum Finset.univ fun is _ ↦ ?_
  by_cases hk : ka.1.1 ≤ is.2.1 <;> by_cases hl : lb.1.1 ≤ is.2.1
  · simp only [hk, hl, ↓reduceDIte]
    exact (hw is.1 ⟨is.2.1 - ka.1.1, by omega⟩ ka.2).mul
      (hu is.1 ⟨is.2.1 - lb.1.1, by omega⟩ lb.2)
  · simp only [hk, hl, ↓reduceDIte, mul_zero]
    exact measurable_const
  · simp only [hk, hl, ↓reduceDIte, zero_mul]
    exact measurable_const
  · simp only [hk, hl, ↓reduceDIte, zero_mul]
    exact measurable_const

/-- Lemma 2 (`\label{lemma:process_noise}`, Section 4 L311–316 and
Appendix B.1.1 L458–460):
fix $q \in (0, 1)$. With probability at least $1 - q / 3$ (and failure probability at most $q / 3$),
$\|W_j U_j^\top\|_2 \le \|W_j U_j^\top\|_F \le
\sqrt{3} T^{2.5} \sqrt{M n m / q} \, \sigma_u \sigma_w$
(with universal constant $c_2 = \sqrt{3}$). -/
theorem lemma_process_noise {P : Measure Ω} [IsProbabilityMeasure P]
    [NeZero M] [NeZero T] [NeZero n] [NeZero m]
    {w : Ω → Fin M → Fin T → Fin n → ℝ} {u : Ω → Fin M → Fin T → Fin m → ℝ}
    {σ_w σ_u q : ℝ}
    (hw : IsSecondMomentSeq P w σ_w) (hu : IsSecondMomentSeq P u σ_u)
    (hwu : AreMutuallyIndepSeqs P w u)
    (hσ_w : 0 < σ_w) (hσ_u : 0 < σ_u) (hq₀ : 0 < q) :
    P.real {ω |
        Real.sqrt 3 * (T : ℝ) ^ (2.5 : ℝ) *
            Real.sqrt (((M : ℝ) * (n : ℝ) * (m : ℝ)) / q) * σ_u * σ_w <
          spectralNorm (bucketProcessNoiseMatrix (w ω) * (bucketInputMatrix (u ω))ᵀ)} ≤
        q / 3 ∧
      1 - q / 3 ≤
        P.real {ω |
          spectralNorm (bucketProcessNoiseMatrix (w ω) * (bucketInputMatrix (u ω))ᵀ) ≤
            Real.sqrt 3 * (T : ℝ) ^ (2.5 : ℝ) *
              Real.sqrt (((M : ℝ) * (n : ℝ) * (m : ℝ)) / q) * σ_u * σ_w} := by
  have hw' := (isSecondMomentSeq_def P w σ_w).mp hw
  have hu' := (isSecondMomentSeq_def P u σ_u).mp hu
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  let B : ℝ :=
    Real.sqrt 3 * (T : ℝ) ^ (2.5 : ℝ) *
      Real.sqrt (((M : ℝ) * (n : ℝ) * (m : ℝ)) / q) * σ_u * σ_w
  let γ : ℝ :=
    Real.sqrt (3 * (1 / q) * (T : ℝ) ^ 3 * σ_u ^ 2 * σ_w ^ 2 * (M : ℝ) * (n : ℝ) * (m : ℝ))
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hγ_sq :
      γ ^ 2 = 3 * (1 / q) * (T : ℝ) ^ 3 * σ_u ^ 2 * σ_w ^ 2 * (M : ℝ) * (n : ℝ) * (m : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hB_sq : B ^ 2 = (T : ℝ) ^ 2 * γ ^ 2 := by
    rw [hγ_sq]
    dsimp only [B]
    have h1 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h2 : ((T : ℝ) ^ (2.5 : ℝ)) ^ 2 = (T : ℝ) ^ 5 := rpow_two_point_five_sq hT_pos.le
    have h3 : (Real.sqrt (((M : ℝ) * (n : ℝ) * (m : ℝ)) / q)) ^ 2 =
        ((M : ℝ) * (n : ℝ) * (m : ℝ)) / q :=
      Real.sq_sqrt (by positivity)
    calc
      (Real.sqrt 3 * (T : ℝ) ^ (2.5 : ℝ) *
          Real.sqrt (((M : ℝ) * (n : ℝ) * (m : ℝ)) / q) * σ_u * σ_w) ^ 2 =
          (Real.sqrt 3) ^ 2 * ((T : ℝ) ^ (2.5 : ℝ)) ^ 2 *
            (Real.sqrt (((M : ℝ) * (n : ℝ) * (m : ℝ)) / q)) ^ 2 * σ_u ^ 2 * σ_w ^ 2 := by
        ring
      _ = 3 * (T : ℝ) ^ 5 * (((M : ℝ) * (n : ℝ) * (m : ℝ)) / q) * σ_u ^ 2 * σ_w ^ 2 := by
        rw [h1, h2, h3]
      _ = (T : ℝ) ^ 2 *
          (3 * (1 / q) * (T : ℝ) ^ 3 * σ_u ^ 2 * σ_w ^ 2 * (M : ℝ) * (n : ℝ) * (m : ℝ)) := by
        ring
  have hsub_union :
      {ω | B <
          spectralNorm (bucketProcessNoiseMatrix (w ω) * (bucketInputMatrix (u ω))ᵀ)} ⊆
        ⋃ kl ∈ (Finset.univ : Finset (Fin T × Fin T)),
          {ω | γ ^ 2 ≤ ‖processNoiseCrossBlock (w ω) (u ω) kl.1 kl.2‖ ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred, Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hω ⊢
    by_contra hnot
    push Not at hnot
    have hlt_frob :
        B ^ 2 < ‖bucketProcessNoiseMatrix (w ω) * (bucketInputMatrix (u ω))ᵀ‖ ^ 2 := by
      have h1 := hω.trans_le (spectralNorm_le_frobenius_norm _)
      exact sq_lt_sq.mpr (by rwa [abs_of_pos hB_pos, abs_of_nonneg (norm_nonneg _)])
    rw [frobenius_norm_sq_bucketProcessNoise_mul_transpose, hB_sq] at hlt_frob
    have hsum_le :
        (∑ k : Fin T, ∑ l : Fin T, ‖processNoiseCrossBlock (w ω) (u ω) k l‖ ^ 2) ≤
          ∑ _k : Fin T, ∑ _l : Fin T, γ ^ 2 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      refine Finset.sum_le_sum fun l _ ↦ (hnot (k, l)).le
    have hconst : (∑ _k : Fin T, ∑ _l : Fin T, γ ^ 2) = (T : ℝ) ^ 2 * γ ^ 2 := by
      simp [sq, mul_assoc]
    linarith
  have hblock_le : ∀ kl : Fin T × Fin T,
      P.real {ω | γ ^ 2 ≤ ‖processNoiseCrossBlock (w ω) (u ω) kl.1 kl.2‖ ^ 2} ≤
        q / (3 * (T : ℝ) ^ 2) := by
    intro kl
    refine (eqn_num_1 hw hu hwu kl.1 kl.2 hγ_pos).trans_eq ?_
    rw [hγ_sq]
    field_simp [hq₀.ne', hT_pos.ne', hM_pos.ne', hn_pos.ne', hm_pos.ne', hσ_u.ne', hσ_w.ne']
  have hunion_le :
      P.real
        (⋃ kl ∈ (Finset.univ : Finset (Fin T × Fin T)),
          {ω | γ ^ 2 ≤ ‖processNoiseCrossBlock (w ω) (u ω) kl.1 kl.2‖ ^ 2}) ≤ q / 3 := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun kl _ ↦ hblock_le kl).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    field_simp [hT_pos.ne']
  have hbad_le :
      P.real {ω | B <
          spectralNorm (bucketProcessNoiseMatrix (w ω) * (bucketInputMatrix (u ω))ᵀ)} ≤
        q / 3 :=
    (measureReal_mono hsub_union (measure_ne_top P _)).trans hunion_le
  have hgood_sub :
      (⋃ kl ∈ (Finset.univ : Finset (Fin T × Fin T)),
          {ω | γ ^ 2 ≤ ‖processNoiseCrossBlock (w ω) (u ω) kl.1 kl.2‖ ^ 2})ᶜ ⊆
        {ω | spectralNorm (bucketProcessNoiseMatrix (w ω) * (bucketInputMatrix (u ω))ᵀ) ≤ B} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred] at hω ⊢
    by_contra hgt
    push Not at hgt
    exact hω (hsub_union hgt)
  have hmeas_union :
      MeasurableSet
        (⋃ kl ∈ (Finset.univ : Finset (Fin T × Fin T)),
          {ω | γ ^ 2 ≤ ‖processNoiseCrossBlock (w ω) (u ω) kl.1 kl.2‖ ^ 2}) := by
    refine Finset.measurableSet_biUnion Finset.univ fun kl _ ↦ ?_
    refine measurableSet_le measurable_const ?_
    have heq : (fun ω ↦ ‖processNoiseCrossBlock (w ω) (u ω) kl.1 kl.2‖ ^ 2) =
        fun ω ↦ ∑ a : Fin n, ∑ b : Fin m,
          ((bucketProcessNoiseMatrix (w ω) * (bucketInputMatrix (u ω))ᵀ)
            (kl.1, a) (kl.2, b)) ^ 2 := by
      ext ω
      rw [frobenius_norm_sq_eq_sum_sq]
      rfl
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
    refine Finset.measurable_sum Finset.univ fun b _ ↦ ?_
    exact
      (measurable_bucketProcessNoise_mul_transpose hw'.2.1 hu'.2.1 (kl.1, a) (kl.2, b)).pow_const 2
  have hgood_ge :
      1 - q / 3 ≤
        P.real {ω |
          spectralNorm (bucketProcessNoiseMatrix (w ω) * (bucketInputMatrix (u ω))ᵀ) ≤ B} := by
    have hcompl :
        P.real
          (⋃ kl ∈ (Finset.univ : Finset (Fin T × Fin T)),
            {ω | γ ^ 2 ≤ ‖processNoiseCrossBlock (w ω) (u ω) kl.1 kl.2‖ ^ 2})ᶜ =
        1 - P.real
          (⋃ kl ∈ (Finset.univ : Finset (Fin T × Fin T)),
            {ω | γ ^ 2 ≤ ‖processNoiseCrossBlock (w ω) (u ω) kl.1 kl.2‖ ^ 2}) := by
      rw [measureReal_compl hmeas_union, probReal_univ]
    have h1 :
        1 - q / 3 ≤
          P.real
            (⋃ kl ∈ (Finset.univ : Finset (Fin T × Fin T)),
              {ω | γ ^ 2 ≤ ‖processNoiseCrossBlock (w ω) (u ω) kl.1 kl.2‖ ^ 2})ᶜ := by
      linarith
    exact h1.trans (measureReal_mono hgood_sub (measure_ne_top P _))
  exact ⟨hbad_le, hgood_ge⟩

end LemmaProcessNoise

/-! ### 2. Proof of Lemma 3 (`\label{lemma:measurement_noise}`, Appendix B.1.2) -/

section LemmaMeasurementNoise

variable {Ω : Type*} [MeasurableSpace Ω] {M T p m : ℕ}

/-- The $l$-th block $(V_j U_j^\top)_l \in \mathbb{R}^{p \times m}$ of the measurement-noise
cross-covariance matrix $V_j U_j^\top$ for $l \in \mathrm{Fin}\, T$
(Appendix B.1.2, L462–470). -/
def measNoiseCrossBlock
    (v : Fin M → Fin T → Fin p → ℝ) (u : Fin M → Fin T → Fin m → ℝ)
    (l : Fin T) : Matrix (Fin p) (Fin m) ℝ :=
  Matrix.of fun r b ↦ (bucketMeasNoiseMatrix v * (bucketInputMatrix u)ᵀ) r (l, b)

/-- Unfolding lemma for `measNoiseCrossBlock`. -/
theorem measNoiseCrossBlock_def
    (v : Fin M → Fin T → Fin p → ℝ) (u : Fin M → Fin T → Fin m → ℝ)
    (l : Fin T) :
    measNoiseCrossBlock v u l =
      Matrix.of fun r b ↦ (bucketMeasNoiseMatrix v * (bucketInputMatrix u)ᵀ) r (l, b) := by rfl

/-- Entrywise evaluation of `measNoiseCrossBlock`. -/
@[simp]
theorem measNoiseCrossBlock_apply
    (v : Fin M → Fin T → Fin p → ℝ) (u : Fin M → Fin T → Fin m → ℝ)
    (l : Fin T) (r : Fin p) (b : Fin m) :
    measNoiseCrossBlock v u l r b =
      (bucketMeasNoiseMatrix v * (bucketInputMatrix u)ᵀ) r (l, b) := by rfl

/-- Active time-index subset $\{s \in \mathrm{Fin}\, T \mid l \le s\}$ of cardinality $T - l$ in
the block sum for $(V_j U_j^\top)_l$ (Appendix B.1.2, L469–473). -/
def measActiveTimeSlice (l : Fin T) : Finset (Fin T) :=
  Finset.univ.filter fun s : Fin T ↦ l.1 ≤ s.1

/-- Membership in `measActiveTimeSlice l`. -/
@[simp]
theorem mem_measActiveTimeSlice (l s : Fin T) :
    s ∈ measActiveTimeSlice l ↔ l.1 ≤ s.1 := by
  simp [measActiveTimeSlice]

/-- The cardinality of `measActiveTimeSlice l` is at most $T$ (Appendix B.1.2, L475). -/
theorem card_measActiveTimeSlice_le (l : Fin T) :
    (measActiveTimeSlice l).card ≤ T :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)

/-- Representation of `measNoiseCrossBlock v u l` as a sum of $M (T - l)$ rank-1 outer products
$v_s^{(i)} (u_{s - l}^{(i)})^\top$ (Appendix B.1.2, L463–470). -/
theorem measNoiseCrossBlock_eq_sum_vecMulVec
    (v : Fin M → Fin T → Fin p → ℝ) (u : Fin M → Fin T → Fin m → ℝ)
    (l : Fin T) :
    measNoiseCrossBlock v u l =
      ∑ is ∈ Finset.univ ×ˢ measActiveTimeSlice l,
        vecMulVec (v is.1 is.2)
          (fun b ↦ if hl : l.1 ≤ is.2.1 then u is.1 ⟨is.2.1 - l.1, by omega⟩ b else 0) := by
  ext r b
  simp only [measNoiseCrossBlock_apply, Matrix.mul_apply, Matrix.transpose_apply,
    bucketMeasNoiseMatrix_apply, bucketInputMatrix_apply, rolloutToeplitzMatrix_apply,
    Matrix.sum_apply, vecMulVec_apply]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun is _ his ↦ ?_
  simp only [Finset.mem_product, Finset.mem_univ, mem_measActiveTimeSlice, true_and] at his
  simp [his]

/-- Block decomposition of the squared Frobenius norm of $V_j U_j^\top$
(Appendix B.1.2, L478):
$\|V_j U_j^\top\|_F^2 = \sum_{l \in \mathrm{Fin}\, T} \|(V_j U_j^\top)_l\|_F^2$. -/
theorem frobenius_norm_sq_bucketMeasNoise_mul_transpose
    (v : Fin M → Fin T → Fin p → ℝ) (u : Fin M → Fin T → Fin m → ℝ) :
    ‖bucketMeasNoiseMatrix v * (bucketInputMatrix u)ᵀ‖ ^ 2 =
      ∑ l : Fin T, ‖measNoiseCrossBlock v u l‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq_sum_sq, measNoiseCrossBlock_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Appendix B.1.2 (`\label{eqn:num_2}`, L471–476): for each block $l \in \mathrm{Fin}\, T$,
$\mathbb{E}[\|(V_j U_j^\top)_l\|_F^2] =
M \cdot |\mathrm{measActiveTimeSlice}\, l| \cdot \sigma_u^2 \sigma_v^2 p m \le
M T \sigma_u^2 \sigma_v^2 p m$. -/
theorem expectation_frobenius_norm_sq_measNoiseCrossBlock
    {P : Measure Ω} [IsProbabilityMeasure P]
    {v : Ω → Fin M → Fin T → Fin p → ℝ} {u : Ω → Fin M → Fin T → Fin m → ℝ}
    {σ_v σ_u : ℝ}
    (hv : IsSecondMomentSeq P v σ_v) (hu : IsSecondMomentSeq P u σ_u)
    (hvu : AreMutuallyIndepSeqs P v u) (l : Fin T) :
    (∫ ω, ‖measNoiseCrossBlock (v ω) (u ω) l‖ ^ 2 ∂P) =
        (M : ℝ) * ((measActiveTimeSlice l).card : ℝ) * σ_u ^ 2 * σ_v ^ 2 * (p : ℝ) * (m : ℝ) ∧
      (∫ ω, ‖measNoiseCrossBlock (v ω) (u ω) l‖ ^ 2 ∂P) ≤
        (M : ℝ) * (T : ℝ) * σ_u ^ 2 * σ_v ^ 2 * (p : ℝ) * (m : ℝ) := by
  have hv' := (isSecondMomentSeq_def P v σ_v).mp hv
  have hu' := (isSecondMomentSeq_def P u σ_u).mp hu
  have hvu' := (areMutuallyIndepSeqs_def P v u).mp hvu
  let S : Finset (Fin M × Fin T) := Finset.univ ×ˢ measActiveTimeSlice l
  let Z : Fin M × Fin T → Ω → Matrix (Fin p) (Fin m) ℝ :=
    fun is ω ↦
      vecMulVec (v ω is.1 is.2)
        (fun b ↦ if hl : l.1 ≤ is.2.1 then u ω is.1 ⟨is.2.1 - l.1, by omega⟩ b else 0)
  have hZ_memLp : ∀ is ∈ S, ∀ r b, MemLp (fun ω ↦ Z is ω r b) 2 P := by
    intro is his r b
    have hs := (Finset.mem_product.mp his).2
    rw [mem_measActiveTimeSlice] at hs
    let tu : Fin T := ⟨is.2.1 - l.1, by omega⟩
    have heq : (fun ω ↦ Z is ω r b) = fun ω ↦ v ω is.1 is.2 r * u ω is.1 tu b := by
      ext ω
      dsimp only [Z, tu]
      rw [vecMulVec_apply]
      simp only [hs, ↓reduceDIte]
    rw [heq]
    have hind_rb : IndepFun (fun ω ↦ v ω is.1 is.2 r) (fun ω ↦ u ω is.1 tu b) P :=
      (hvu'.1 is.1 is.2 is.1 tu).comp (measurable_pi_apply r) (measurable_pi_apply b)
    exact memLp_two_mul_of_indepFun hind_rb
      (hv'.2.1 is.1 is.2 r) (hu'.2.1 is.1 tu b) (hv'.2.2.1 is.1 is.2 r) (hu'.2.2.1 is.1 tu b)
  have hZ_zero : ∀ is ∈ S, matrixExpectation P (Z is) = 0 := by
    intro is his
    have hs := (Finset.mem_product.mp his).2
    rw [mem_measActiveTimeSlice] at hs
    let tu : Fin T := ⟨is.2.1 - l.1, by omega⟩
    ext r b
    rw [matrixExpectation_apply, Matrix.zero_apply]
    have heq : (fun ω ↦ Z is ω r b) =
        ((fun ω ↦ v ω is.1 is.2 r) * (fun ω ↦ u ω is.1 tu b)) := by
      ext ω
      dsimp only [Z, tu, Pi.mul_apply]
      rw [vecMulVec_apply]
      simp only [hs, ↓reduceDIte]
    rw [heq]
    have hind_rb : IndepFun (fun ω ↦ v ω is.1 is.2 r) (fun ω ↦ u ω is.1 tu b) P :=
      (hvu'.1 is.1 is.2 is.1 tu).comp (measurable_pi_apply r) (measurable_pi_apply b)
    rw [hind_rb.integral_mul_eq_mul_integral
      (hv'.2.1 is.1 is.2 r).aestronglyMeasurable (hu'.2.1 is.1 tu b).aestronglyMeasurable,
      hv'.2.2.2.1 is.1 is.2 r, zero_mul]
  have hZ_indep : ∀ r b,
      Set.Pairwise (S : Set (Fin M × Fin T)) fun is₁ is₂ ↦
        IndepFun (fun ω ↦ Z is₁ ω r b) (fun ω ↦ Z is₂ ω r b) P := by
    intro r b is₁ his₁ is₂ his₂ hne
    have hs₁ := (Finset.mem_product.mp his₁).2
    have hs₂ := (Finset.mem_product.mp his₂).2
    rw [mem_measActiveTimeSlice] at hs₁ hs₂
    let tu₁ : Fin T := ⟨is₁.2.1 - l.1, by omega⟩
    let tu₂ : Fin T := ⟨is₂.2.1 - l.1, by omega⟩
    have hg_meas : ∀ idx, Measurable (jointCoordFamily v u r b idx) := by
      rintro (lt | lt)
      · rw [jointCoordFamily_inl_eq]
        exact hv'.2.1 lt.1 lt.2 r
      · rw [jointCoordFamily_inr_eq]
        exact hu'.2.1 lt.1 lt.2 b
    have hne_v : (Sum.inl is₁ : (Fin M × Fin T) ⊕ (Fin M × Fin T)) ≠ Sum.inl is₂ :=
      fun h ↦ hne (Sum.inl.inj h)
    have hne_u : (Sum.inr (is₁.1, tu₁) : (Fin M × Fin T) ⊕ (Fin M × Fin T)) ≠
        Sum.inr (is₂.1, tu₂) := by
      intro h
      have hpair := Sum.inr.inj h
      have hi : is₁.1 = is₂.1 := (Prod.mk.inj hpair).1
      have htu : is₁.2.1 - l.1 = is₂.2.1 - l.1 :=
        congrArg Fin.val (Prod.mk.inj hpair).2
      exact hne (Prod.ext hi (Fin.ext (by omega)))
    have hmul := (hvu'.2 r b).indepFun_mul_mul hg_meas
      (Sum.inl is₁) (Sum.inr (is₁.1, tu₁))
      (Sum.inl is₂) (Sum.inr (is₂.1, tu₂))
      hne_v (by simp) (by simp) hne_u
    have heq₁ : (fun ω ↦ Z is₁ ω r b) =
        (jointCoordFamily v u r b (Sum.inl is₁) *
          jointCoordFamily v u r b (Sum.inr (is₁.1, tu₁))) := by
      ext ω
      dsimp only [Z, tu₁, Pi.mul_apply]
      rw [vecMulVec_apply, jointCoordFamily_inl, jointCoordFamily_inr]
      simp only [hs₁, ↓reduceDIte]
    have heq₂ : (fun ω ↦ Z is₂ ω r b) =
        (jointCoordFamily v u r b (Sum.inl is₂) *
          jointCoordFamily v u r b (Sum.inr (is₂.1, tu₂))) := by
      ext ω
      dsimp only [Z, tu₂, Pi.mul_apply]
      rw [vecMulVec_apply, jointCoordFamily_inl, jointCoordFamily_inr]
      simp only [hs₂, ↓reduceDIte]
    rw [heq₁, heq₂]
    exact hmul
  have hsum_norm :
      (∫ ω, ‖measNoiseCrossBlock (v ω) (u ω) l‖ ^ 2 ∂P) =
        ∑ is ∈ S, ∫ ω, ‖Z is ω‖ ^ 2 ∂P := by
    have heq : (fun ω ↦ ‖measNoiseCrossBlock (v ω) (u ω) l‖ ^ 2) =
        fun ω ↦ ‖∑ is ∈ S, Z is ω‖ ^ 2 := by
      ext ω
      rw [measNoiseCrossBlock_eq_sum_vecMulVec]
    rw [heq]
    exact expectation_frobenius_norm_sq_sum_eq S Z hZ_memLp hZ_indep hZ_zero
  have hterm : ∀ is ∈ S,
      (∫ ω, ‖Z is ω‖ ^ 2 ∂P) = σ_u ^ 2 * σ_v ^ 2 * (p : ℝ) * (m : ℝ) := by
    intro is his
    have hs := (Finset.mem_product.mp his).2
    rw [mem_measActiveTimeSlice] at hs
    let tu : Fin T := ⟨is.2.1 - l.1, by omega⟩
    have heq : (fun ω ↦ ‖Z is ω‖ ^ 2) =
        fun ω ↦ ‖vecMulVec (v ω is.1 is.2) (u ω is.1 tu)‖ ^ 2 := by
      ext ω
      congr 2
      ext r b
      dsimp only [Z, tu]
      rw [vecMulVec_apply, vecMulVec_apply]
      simp only [hs, ↓reduceDIte]
    rw [heq]
    have hind_vec : IndepFun (fun ω ↦ v ω is.1 is.2) (fun ω ↦ u ω is.1 tu) P :=
      hvu'.1 is.1 is.2 is.1 tu
    have hφ_v : Measurable (fun x : Fin p → ℝ ↦ ∑ r : Fin p, (x r) ^ 2) :=
      Finset.measurable_sum Finset.univ fun r _ ↦ (measurable_pi_apply r).pow_const 2
    have hφ_u : Measurable (fun x : Fin m → ℝ ↦ ∑ b : Fin m, (x b) ^ 2) :=
      Finset.measurable_sum Finset.univ fun b _ ↦ (measurable_pi_apply b).pow_const 2
    have hind_sq :
        IndepFun (fun ω ↦ ∑ r : Fin p, (v ω is.1 is.2 r) ^ 2)
          (fun ω ↦ ∑ b : Fin m, (u ω is.1 tu b) ^ 2) P :=
      hind_vec.comp hφ_v hφ_u
    rw [expectation_frobenius_norm_sq_vecMulVec_indep
      (fun r ↦ hv'.2.2.1 is.1 is.2 r) (fun b ↦ hu'.2.2.1 is.1 tu b) hind_sq,
      hv.integral_sum_sq is.1 is.2, hu.integral_sum_sq is.1 tu]
    ring
  have hexact :
      (∫ ω, ‖measNoiseCrossBlock (v ω) (u ω) l‖ ^ 2 ∂P) =
        (M : ℝ) * ((measActiveTimeSlice l).card : ℝ) * σ_u ^ 2 * σ_v ^ 2 * (p : ℝ) * (m : ℝ) := by
    rw [hsum_norm, Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_product, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    ring
  refine ⟨hexact, ?_⟩
  rw [hexact]
  have hcard : ((measActiveTimeSlice l).card : ℝ) ≤ (T : ℝ) :=
    Nat.cast_le.mpr (card_measActiveTimeSlice_le l)
  have hσ_v : 0 ≤ σ_v := hv'.1
  have hσ_u : 0 ≤ σ_u := hu'.1
  have hnonneg : 0 ≤ (M : ℝ) * σ_u ^ 2 * σ_v ^ 2 * (p : ℝ) * (m : ℝ) := by positivity
  nlinarith

/-- Appendix B.1.2, equation `\label{eqn:num_2}` (L471–476): for any $\gamma > 0$,
$\mathbb{P}(\|(V_j U_j^\top)_l\|_F^2 \ge \gamma^2) \le
M T \sigma_u^2 \sigma_v^2 p m / \gamma^2$. -/
theorem eqn_num_2 {P : Measure Ω} [IsProbabilityMeasure P]
    {v : Ω → Fin M → Fin T → Fin p → ℝ} {u : Ω → Fin M → Fin T → Fin m → ℝ}
    {σ_v σ_u γ : ℝ}
    (hv : IsSecondMomentSeq P v σ_v) (hu : IsSecondMomentSeq P u σ_u)
    (hvu : AreMutuallyIndepSeqs P v u) (l : Fin T) (hγ : 0 < γ) :
    P.real {ω | γ ^ 2 ≤ ‖measNoiseCrossBlock (v ω) (u ω) l‖ ^ 2} ≤
      ((M : ℝ) * (T : ℝ) * σ_u ^ 2 * σ_v ^ 2 * (p : ℝ) * (m : ℝ)) / γ ^ 2 := by
  have hv' := (isSecondMomentSeq_def P v σ_v).mp hv
  have hu' := (isSecondMomentSeq_def P u σ_u).mp hu
  have hvu' := (areMutuallyIndepSeqs_def P v u).mp hvu
  have hmemLp : ∀ r b, MemLp (fun ω ↦ measNoiseCrossBlock (v ω) (u ω) l r b) 2 P := by
    intro r b
    have heq : (fun ω ↦ measNoiseCrossBlock (v ω) (u ω) l r b) =
        ∑ is ∈ Finset.univ ×ˢ measActiveTimeSlice l,
          fun ω ↦ v ω is.1 is.2 r *
            (if hl : l.1 ≤ is.2.1 then u ω is.1 ⟨is.2.1 - l.1, by omega⟩ b else 0) := by
      ext ω
      rw [measNoiseCrossBlock_eq_sum_vecMulVec]
      simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
    rw [heq]
    refine memLp_finsetSum' _ fun is his ↦ ?_
    have hs := (Finset.mem_product.mp his).2
    rw [mem_measActiveTimeSlice] at hs
    let tu : Fin T := ⟨is.2.1 - l.1, by omega⟩
    have hterm :
        (fun ω ↦ v ω is.1 is.2 r *
            (if hl : l.1 ≤ is.2.1 then u ω is.1 ⟨is.2.1 - l.1, by omega⟩ b else 0)) =
          fun ω ↦ v ω is.1 is.2 r * u ω is.1 tu b := by
      ext ω
      dsimp only [tu]
      simp only [hs, ↓reduceDIte]
    rw [hterm]
    have hind_rb : IndepFun (fun ω ↦ v ω is.1 is.2 r) (fun ω ↦ u ω is.1 tu b) P :=
      (hvu'.1 is.1 is.2 is.1 tu).comp (measurable_pi_apply r) (measurable_pi_apply b)
    exact memLp_two_mul_of_indepFun hind_rb
      (hv'.2.1 is.1 is.2 r) (hu'.2.1 is.1 tu b) (hv'.2.2.1 is.1 is.2 r) (hu'.2.2.1 is.1 tu b)
  have hint : Integrable (fun ω ↦ ‖measNoiseCrossBlock (v ω) (u ω) l‖ ^ 2) P :=
    integrable_frobenius_norm_sq P hmemLp
  exact (measureReal_frobenius_norm_sq_ge_le P hint hγ).trans
    (div_le_div_of_nonneg_right
      (expectation_frobenius_norm_sq_measNoiseCrossBlock hv hu hvu l).2 (sq_nonneg γ))

private lemma measurable_bucketMeasNoise_mul_transpose
    {v : Ω → Fin M → Fin T → Fin p → ℝ} {u : Ω → Fin M → Fin T → Fin m → ℝ}
    (hv : ∀ l t r, Measurable (fun ω ↦ v ω l t r))
    (hu : ∀ l t b, Measurable (fun ω ↦ u ω l t b))
    (r : Fin p) (lb : Fin T × Fin m) :
    Measurable (fun ω ↦
      (bucketMeasNoiseMatrix (v ω) * (bucketInputMatrix (u ω))ᵀ) r lb) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, bucketMeasNoiseMatrix_apply,
    bucketInputMatrix_apply, rolloutToeplitzMatrix_apply]
  refine Finset.measurable_sum Finset.univ fun is _ ↦ ?_
  by_cases hl : lb.1.1 ≤ is.2.1
  · simp only [hl, ↓reduceDIte]
    exact (hv is.1 is.2 r).mul (hu is.1 ⟨is.2.1 - lb.1.1, by omega⟩ lb.2)
  · simp only [hl, ↓reduceDIte, mul_zero]
    exact measurable_const

/-- Lemma 3 (`\label{lemma:measurement_noise}`, Section 4 L318–323 and Appendix B.1.2 L476–479):
fix $q \in (0, 1)$. With probability at least $1 - q / 3$ (and failure probability at most $q / 3$),
$\|V_j U_j^\top\|_2 \le \|V_j U_j^\top\|_F \le
\sqrt{3} T^{1.5} \sqrt{M p m / q} \, \sigma_u \sigma_v$
(with universal constant $c_1 = \sqrt{3}$). -/
theorem lemma_measurement_noise {P : Measure Ω} [IsProbabilityMeasure P]
    [NeZero M] [NeZero T] [NeZero p] [NeZero m]
    {v : Ω → Fin M → Fin T → Fin p → ℝ} {u : Ω → Fin M → Fin T → Fin m → ℝ}
    {σ_v σ_u q : ℝ}
    (hv : IsSecondMomentSeq P v σ_v) (hu : IsSecondMomentSeq P u σ_u)
    (hvu : AreMutuallyIndepSeqs P v u)
    (hσ_v : 0 < σ_v) (hσ_u : 0 < σ_u) (hq₀ : 0 < q) :
    P.real {ω |
        Real.sqrt 3 * (T : ℝ) ^ (1.5 : ℝ) *
            Real.sqrt (((M : ℝ) * (p : ℝ) * (m : ℝ)) / q) * σ_u * σ_v <
          spectralNorm (bucketMeasNoiseMatrix (v ω) * (bucketInputMatrix (u ω))ᵀ)} ≤
        q / 3 ∧
      1 - q / 3 ≤
        P.real {ω |
          spectralNorm (bucketMeasNoiseMatrix (v ω) * (bucketInputMatrix (u ω))ᵀ) ≤
            Real.sqrt 3 * (T : ℝ) ^ (1.5 : ℝ) *
              Real.sqrt (((M : ℝ) * (p : ℝ) * (m : ℝ)) / q) * σ_u * σ_v} := by
  have hv' := (isSecondMomentSeq_def P v σ_v).mp hv
  have hu' := (isSecondMomentSeq_def P u σ_u).mp hu
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  let B : ℝ :=
    Real.sqrt 3 * (T : ℝ) ^ (1.5 : ℝ) *
      Real.sqrt (((M : ℝ) * (p : ℝ) * (m : ℝ)) / q) * σ_u * σ_v
  let γ : ℝ :=
    Real.sqrt (3 * (1 / q) * (T : ℝ) ^ 2 * σ_u ^ 2 * σ_v ^ 2 * (M : ℝ) * (p : ℝ) * (m : ℝ))
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hγ_sq :
      γ ^ 2 = 3 * (1 / q) * (T : ℝ) ^ 2 * σ_u ^ 2 * σ_v ^ 2 * (M : ℝ) * (p : ℝ) * (m : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hB_sq : B ^ 2 = (T : ℝ) * γ ^ 2 := by
    rw [hγ_sq]
    dsimp only [B]
    have h1 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h2 : ((T : ℝ) ^ (1.5 : ℝ)) ^ 2 = (T : ℝ) ^ 3 := rpow_one_point_five_sq hT_pos.le
    have h3 : (Real.sqrt (((M : ℝ) * (p : ℝ) * (m : ℝ)) / q)) ^ 2 =
        ((M : ℝ) * (p : ℝ) * (m : ℝ)) / q :=
      Real.sq_sqrt (by positivity)
    calc
      (Real.sqrt 3 * (T : ℝ) ^ (1.5 : ℝ) *
          Real.sqrt (((M : ℝ) * (p : ℝ) * (m : ℝ)) / q) * σ_u * σ_v) ^ 2 =
          (Real.sqrt 3) ^ 2 * ((T : ℝ) ^ (1.5 : ℝ)) ^ 2 *
            (Real.sqrt (((M : ℝ) * (p : ℝ) * (m : ℝ)) / q)) ^ 2 * σ_u ^ 2 * σ_v ^ 2 := by
        ring
      _ = 3 * (T : ℝ) ^ 3 * (((M : ℝ) * (p : ℝ) * (m : ℝ)) / q) * σ_u ^ 2 * σ_v ^ 2 := by
        rw [h1, h2, h3]
      _ = (T : ℝ) *
          (3 * (1 / q) * (T : ℝ) ^ 2 * σ_u ^ 2 * σ_v ^ 2 * (M : ℝ) * (p : ℝ) * (m : ℝ)) := by
        ring
  have hsub_union :
      {ω | B <
          spectralNorm (bucketMeasNoiseMatrix (v ω) * (bucketInputMatrix (u ω))ᵀ)} ⊆
        ⋃ l ∈ (Finset.univ : Finset (Fin T)),
          {ω | γ ^ 2 ≤ ‖measNoiseCrossBlock (v ω) (u ω) l‖ ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred, Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hω ⊢
    by_contra hnot
    push Not at hnot
    have hlt_frob :
        B ^ 2 < ‖bucketMeasNoiseMatrix (v ω) * (bucketInputMatrix (u ω))ᵀ‖ ^ 2 := by
      have h1 := hω.trans_le (spectralNorm_le_frobenius_norm _)
      exact sq_lt_sq.mpr (by rwa [abs_of_pos hB_pos, abs_of_nonneg (norm_nonneg _)])
    rw [frobenius_norm_sq_bucketMeasNoise_mul_transpose, hB_sq] at hlt_frob
    have hsum_le :
        (∑ l : Fin T, ‖measNoiseCrossBlock (v ω) (u ω) l‖ ^ 2) ≤
          ∑ _l : Fin T, γ ^ 2 :=
      Finset.sum_le_sum fun l _ ↦ (hnot l).le
    have hconst : (∑ _l : Fin T, γ ^ 2) = (T : ℝ) * γ ^ 2 := by
      simp
    linarith
  have hblock_le : ∀ l : Fin T,
      P.real {ω | γ ^ 2 ≤ ‖measNoiseCrossBlock (v ω) (u ω) l‖ ^ 2} ≤
        q / (3 * (T : ℝ)) := by
    intro l
    refine (eqn_num_2 hv hu hvu l hγ_pos).trans_eq ?_
    rw [hγ_sq]
    field_simp [hq₀.ne', hT_pos.ne', hM_pos.ne', hp_pos.ne', hm_pos.ne', hσ_u.ne', hσ_v.ne']
  have hunion_le :
      P.real
        (⋃ l ∈ (Finset.univ : Finset (Fin T)),
          {ω | γ ^ 2 ≤ ‖measNoiseCrossBlock (v ω) (u ω) l‖ ^ 2}) ≤ q / 3 := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ ↦ hblock_le l).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hT_pos.ne']
  have hbad_le :
      P.real {ω | B <
          spectralNorm (bucketMeasNoiseMatrix (v ω) * (bucketInputMatrix (u ω))ᵀ)} ≤
        q / 3 :=
    (measureReal_mono hsub_union (measure_ne_top P _)).trans hunion_le
  have hgood_sub :
      (⋃ l ∈ (Finset.univ : Finset (Fin T)),
          {ω | γ ^ 2 ≤ ‖measNoiseCrossBlock (v ω) (u ω) l‖ ^ 2})ᶜ ⊆
        {ω | spectralNorm (bucketMeasNoiseMatrix (v ω) * (bucketInputMatrix (u ω))ᵀ) ≤ B} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred] at hω ⊢
    by_contra hgt
    push Not at hgt
    exact hω (hsub_union hgt)
  have hmeas_union :
      MeasurableSet
        (⋃ l ∈ (Finset.univ : Finset (Fin T)),
          {ω | γ ^ 2 ≤ ‖measNoiseCrossBlock (v ω) (u ω) l‖ ^ 2}) := by
    refine Finset.measurableSet_biUnion Finset.univ fun l _ ↦ ?_
    refine measurableSet_le measurable_const ?_
    have heq : (fun ω ↦ ‖measNoiseCrossBlock (v ω) (u ω) l‖ ^ 2) =
        fun ω ↦ ∑ r : Fin p, ∑ b : Fin m,
          ((bucketMeasNoiseMatrix (v ω) * (bucketInputMatrix (u ω))ᵀ) r (l, b)) ^ 2 := by
      ext ω
      rw [frobenius_norm_sq_eq_sum_sq]
      rfl
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun r _ ↦ ?_
    refine Finset.measurable_sum Finset.univ fun b _ ↦ ?_
    exact (measurable_bucketMeasNoise_mul_transpose hv'.2.1 hu'.2.1 r (l, b)).pow_const 2
  have hgood_ge :
      1 - q / 3 ≤
        P.real {ω |
          spectralNorm (bucketMeasNoiseMatrix (v ω) * (bucketInputMatrix (u ω))ᵀ) ≤ B} := by
    have hcompl :
        P.real
          (⋃ l ∈ (Finset.univ : Finset (Fin T)),
            {ω | γ ^ 2 ≤ ‖measNoiseCrossBlock (v ω) (u ω) l‖ ^ 2})ᶜ =
        1 - P.real
          (⋃ l ∈ (Finset.univ : Finset (Fin T)),
            {ω | γ ^ 2 ≤ ‖measNoiseCrossBlock (v ω) (u ω) l‖ ^ 2}) := by
      rw [measureReal_compl hmeas_union, probReal_univ]
    have h1 :
        1 - q / 3 ≤
          P.real
            (⋃ l ∈ (Finset.univ : Finset (Fin T)),
              {ω | γ ^ 2 ≤ ‖measNoiseCrossBlock (v ω) (u ω) l‖ ^ 2})ᶜ := by
      linarith
    exact h1.trans (measureReal_mono hgood_sub (measure_ne_top P _))
  exact ⟨hbad_le, hgood_ge⟩

end LemmaMeasurementNoise

/-! ### 3. Pre-Boosting Single-Bucket OLS Error Bound -/

section PreBoostingBound

variable {Ω : Type*} [MeasurableSpace Ω] {n m p T M : ℕ}

/-- Dimension constant $C_1(c_1) = c_1 T^{1.5} \sqrt{p m}$ from `\label{eqn:c1_c2}` (L287–292). -/
def markovConstC1 (c₁ : ℝ) (T p m : ℕ) : ℝ :=
  c₁ * (T : ℝ) ^ (1.5 : ℝ) * Real.sqrt ((p : ℝ) * (m : ℝ))

/-- Unfolding lemma for `markovConstC1`. -/
theorem markovConstC1_def (c₁ : ℝ) (T p m : ℕ) :
    markovConstC1 c₁ T p m =
      c₁ * (T : ℝ) ^ (1.5 : ℝ) * Real.sqrt ((p : ℝ) * (m : ℝ)) := by rfl

/-- System/dimension constant $C_2(c_2) = c_2 \|F\|_2 T^{2.5} \sqrt{n m}$ from `\label{eqn:c1_c2}`
(L287–292). -/
def markovConstC2 (c₂ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T m : ℕ) : ℝ :=
  c₂ * spectralNorm (noiseTransferMatrix A C T) *
    (T : ℝ) ^ (2.5 : ℝ) * Real.sqrt ((n : ℝ) * (m : ℝ))

/-- Unfolding lemma for `markovConstC2`. -/
theorem markovConstC2_def (c₂ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T m : ℕ) :
    markovConstC2 c₂ A C T m =
      c₂ * spectralNorm (noiseTransferMatrix A C T) *
        (T : ℝ) ^ (2.5 : ℝ) * Real.sqrt ((n : ℝ) * (m : ℝ)) := by rfl

/-- Single-bucket pre-boosting OLS error bound (`\label{eqn:bound_before_boosting}`, Section 4
L325–329): combining Lemmas 1, 2, and 3 via `\label{eqn:g_error_sub_mul}` and a union bound over
the three failure events (each of probability at most $q / 3$), provided
$M \ge 12 (1 / q) (mT)^2 (\tilde{\sigma}_u^4 / \sigma_u^4)$, with probability at least $1 - q$
(and failure probability at most $q$),
$$\|\hat{G}_j - G\|_2 \le \frac{1}{\sqrt{M q}} \frac{\sigma_v C_1 + \sigma_w C_2}{\sigma_u}$$
where $C_1 = 2\sqrt{3} \, T^{1.5} \sqrt{p m}$ and
$C_2 = 2\sqrt{3} \, \|F\|_2 T^{2.5} \sqrt{n m}$. -/
theorem bound_before_boosting {P : Measure Ω} [IsProbabilityMeasure P]
    [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero p]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    {u : Ω → Fin M → Fin T → Fin m → ℝ}
    {w : Ω → Fin M → Fin T → Fin n → ℝ}
    {v : Ω → Fin M → Fin T → Fin p → ℝ}
    {σ_u σ_tilde_u σ_w σ_v q : ℝ}
    (hu : IsFourthMomentInputSeq P u σ_u σ_tilde_u)
    (hw : IsSecondMomentSeq P w σ_w)
    (hv : IsSecondMomentSeq P v σ_v)
    (hwu : AreMutuallyIndepSeqs P w u)
    (hvu : AreMutuallyIndepSeqs P v u)
    (hσ_u : 0 < σ_u) (hσ_w : 0 < σ_w) (hσ_v : 0 < σ_v) (hq₀ : 0 < q)
    (hM : 12 * (1 / q) * ((m * T : ℕ) : ℝ) ^ 2 * (σ_tilde_u ^ 4 / σ_u ^ 4) ≤ (M : ℝ)) :
    let C₁ := markovConstC1 (2 * Real.sqrt 3) T p m
    let C₂ := markovConstC2 (2 * Real.sqrt 3) A C T m
    let G_hat := fun ω ↦
      bucketOLSEstimator (bucketOutputMatrix A B C D (u ω) (w ω) (v ω)) (bucketInputMatrix (u ω))
    let G := markovParameters A B C D T
    P.real {ω |
        (1 / Real.sqrt ((M : ℝ) * q)) * ((σ_v * C₁ + σ_w * C₂) / σ_u) <
          spectralNorm (G_hat ω - G)} ≤ q ∧
      1 - q ≤
        P.real {ω |
          spectralNorm (G_hat ω - G) ≤
            (1 / Real.sqrt ((M : ℝ) * q)) * ((σ_v * C₁ + σ_w * C₂) / σ_u)} := by
  intro C₁ C₂ G_hat G
  have hu_sec : IsSecondMomentSeq P u σ_u :=
    ((isFourthMomentInputSeq_def P u σ_u σ_tilde_u).mp hu).1
  have hu' := (isSecondMomentSeq_def P u σ_u).mp hu_sec
  have hw' := (isSecondMomentSeq_def P w σ_w).mp hw
  have hv' := (isSecondMomentSeq_def P v σ_v).mp hv
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  let B₂ : ℝ :=
    Real.sqrt 3 * (T : ℝ) ^ (2.5 : ℝ) *
      Real.sqrt (((M : ℝ) * (n : ℝ) * (m : ℝ)) / q) * σ_u * σ_w
  let B₃ : ℝ :=
    Real.sqrt 3 * (T : ℝ) ^ (1.5 : ℝ) *
      Real.sqrt (((M : ℝ) * (p : ℝ) * (m : ℝ)) / q) * σ_u * σ_v
  let E₂ : Set Ω :=
    {ω | B₂ < spectralNorm (bucketProcessNoiseMatrix (w ω) * (bucketInputMatrix (u ω))ᵀ)}
  let E₃ : Set Ω :=
    {ω | B₃ < spectralNorm (bucketMeasNoiseMatrix (v ω) * (bucketInputMatrix (u ω))ᵀ)}
  let γ₁ : ℝ := (M : ℝ) * σ_u ^ 2 / 2
  let E₁ : Set Ω := {ω | γ₁ ^ 2 ≤ ‖lastSliceCenteredPerturbation (u ω) σ_u‖ ^ 2}
  have hE₁_le : P.real E₁ ≤ q / 3 := by
    have hγ₁_pos : 0 < γ₁ := by dsimp only [γ₁]; positivity
    have hmarkov := (eqn_den_2 hu).2 hγ₁_pos
    have hbound :
        ((M : ℝ) * ((m * T : ℕ) : ℝ) ^ 2 * σ_tilde_u ^ 4) / γ₁ ^ 2 ≤ q / 3 := by
      dsimp only [γ₁]
      have hσ4_pos : 0 < σ_u ^ 4 := by positivity
      rw [div_le_iff₀ (by positivity)]
      have hM' : 12 * ((m * T : ℕ) : ℝ) ^ 2 * σ_tilde_u ^ 4 ≤ q * (M : ℝ) * σ_u ^ 4 := by
        have h1 :
            12 * (1 / q) * ((m * T : ℕ) : ℝ) ^ 2 * (σ_tilde_u ^ 4 / σ_u ^ 4) * (q * σ_u ^ 4) ≤
              (M : ℝ) * (q * σ_u ^ 4) :=
          mul_le_mul_of_nonneg_right hM (by positivity)
        have h2 :
            12 * (1 / q) * ((m * T : ℕ) : ℝ) ^ 2 * (σ_tilde_u ^ 4 / σ_u ^ 4) * (q * σ_u ^ 4) =
              12 * ((m * T : ℕ) : ℝ) ^ 2 * σ_tilde_u ^ 4 := by
          field_simp [hq₀.ne', hσ4_pos.ne']
        linarith
      nlinarith
    exact hmarkov.trans hbound
  have hE₂_le : P.real E₂ ≤ q / 3 :=
    (lemma_process_noise hw hu_sec hwu hσ_w hσ_u hq₀).1
  have hE₃_le : P.real E₃ ≤ q / 3 :=
    (lemma_measurement_noise hv hu_sec hvu hσ_v hσ_u hq₀).1
  have hdet : ∀ ω : Ω, ω ∉ E₁ → ω ∉ E₂ → ω ∉ E₃ →
      spectralNorm (G_hat ω - G) ≤
        (1 / Real.sqrt ((M : ℝ) * q)) * ((σ_v * C₁ + σ_w * C₂) / σ_u) := by
    intro ω h1 h2 h3
    simp only [E₁, E₂, E₃, Set.mem_ofPred, not_le, not_lt] at h1 h2 h3
    have hinv := minEigenvalue_and_inv_bound_of_lastSliceCenteredPerturbation_lt (u ω) hσ_u h1
    have hsub_mul :=
      spectralNorm_bucketOLSEstimator_sub_le A B C D (u ω) (w ω) (v ω) hinv.2.1
    have hcomb :
        spectralNorm (G_hat ω - G) ≤
          (2 / ((M : ℝ) * σ_u ^ 2)) *
            (spectralNorm (noiseTransferMatrix A C T) * B₂ + B₃) := by
      refine hsub_mul.trans ?_
      refine mul_le_mul hinv.2.2 ?_ ?_ (by positivity)
      · refine add_le_add ?_ h3
        exact mul_le_mul_of_nonneg_left h2 (spectralNorm_nonneg _)
      · exact add_nonneg
          (mul_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _))
          (spectralNorm_nonneg _)
    refine hcomb.trans_eq ?_
    dsimp only [B₂, B₃, C₁, C₂, markovConstC1, markovConstC2]
    have hsqrt_n :
        Real.sqrt (((M : ℝ) * (n : ℝ) * (m : ℝ)) / q) =
          (Real.sqrt (M : ℝ) / Real.sqrt q) * Real.sqrt ((n : ℝ) * (m : ℝ)) := by
      rw [show (M : ℝ) * (n : ℝ) * (m : ℝ) = (M : ℝ) * ((n : ℝ) * (m : ℝ)) by ring,
        Real.sqrt_div (by positivity), Real.sqrt_mul hM_pos.le]
      ring
    have hsqrt_p :
        Real.sqrt (((M : ℝ) * (p : ℝ) * (m : ℝ)) / q) =
          (Real.sqrt (M : ℝ) / Real.sqrt q) * Real.sqrt ((p : ℝ) * (m : ℝ)) := by
      rw [show (M : ℝ) * (p : ℝ) * (m : ℝ) = (M : ℝ) * ((p : ℝ) * (m : ℝ)) by ring,
        Real.sqrt_div (by positivity), Real.sqrt_mul hM_pos.le]
      ring
    have hsqrt_Mq :
        Real.sqrt ((M : ℝ) * q) = Real.sqrt (M : ℝ) * Real.sqrt q :=
      Real.sqrt_mul hM_pos.le q
    have hM_sq : (M : ℝ) = Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) :=
      (Real.mul_self_sqrt hM_pos.le).symm
    have hsqrtM_ne : Real.sqrt (M : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hM_pos
    have hsqrtq_ne : Real.sqrt q ≠ 0 := Real.sqrt_ne_zero'.mpr hq₀
    rw [hsqrt_n, hsqrt_p, hsqrt_Mq]
    conv_lhs =>
      arg 1
      arg 2
      arg 1
      rw [hM_sq]
    field_simp [hsqrtM_ne, hsqrtq_ne, hσ_u.ne']
    ring
  have hbad_sub :
      {ω | (1 / Real.sqrt ((M : ℝ) * q)) * ((σ_v * C₁ + σ_w * C₂) / σ_u) <
          spectralNorm (G_hat ω - G)} ⊆ (E₁ ∪ E₂) ∪ E₃ := by
    intro ω hω
    simp only [Set.mem_ofPred, Set.mem_union] at hω ⊢
    by_contra hnot
    push Not at hnot
    exact not_le_of_gt hω (hdet ω hnot.1.1 hnot.1.2 hnot.2)
  have hunion_le : P.real ((E₁ ∪ E₂) ∪ E₃) ≤ q := by
    have h12 : P.real (E₁ ∪ E₂) ≤ P.real E₁ + P.real E₂ := measureReal_union_le E₁ E₂
    have h123 : P.real ((E₁ ∪ E₂) ∪ E₃) ≤ P.real (E₁ ∪ E₂) + P.real E₃ :=
      measureReal_union_le (E₁ ∪ E₂) E₃
    linarith
  have hbad_le :
      P.real {ω | (1 / Real.sqrt ((M : ℝ) * q)) * ((σ_v * C₁ + σ_w * C₂) / σ_u) <
          spectralNorm (G_hat ω - G)} ≤ q :=
    (measureReal_mono hbad_sub (measure_ne_top P _)).trans hunion_le
  let γ₂ : ℝ :=
    Real.sqrt (3 * (1 / q) * (T : ℝ) ^ 3 * σ_u ^ 2 * σ_w ^ 2 * (M : ℝ) * (n : ℝ) * (m : ℝ))
  let U₂ : Set Ω :=
    ⋃ kl ∈ (Finset.univ : Finset (Fin T × Fin T)),
      {ω | γ₂ ^ 2 ≤ ‖processNoiseCrossBlock (w ω) (u ω) kl.1 kl.2‖ ^ 2}
  let γ₃ : ℝ :=
    Real.sqrt (3 * (1 / q) * (T : ℝ) ^ 2 * σ_u ^ 2 * σ_v ^ 2 * (M : ℝ) * (p : ℝ) * (m : ℝ))
  let U₃ : Set Ω :=
    ⋃ l ∈ (Finset.univ : Finset (Fin T)),
      {ω | γ₃ ^ 2 ≤ ‖measNoiseCrossBlock (v ω) (u ω) l‖ ^ 2}
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hγ₂_pos : 0 < γ₂ := by dsimp only [γ₂]; positivity
  have hγ₃_pos : 0 < γ₃ := by dsimp only [γ₃]; positivity
  have hγ₂_sq :
      γ₂ ^ 2 = 3 * (1 / q) * (T : ℝ) ^ 3 * σ_u ^ 2 * σ_w ^ 2 * (M : ℝ) * (n : ℝ) * (m : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hγ₃_sq :
      γ₃ ^ 2 = 3 * (1 / q) * (T : ℝ) ^ 2 * σ_u ^ 2 * σ_v ^ 2 * (M : ℝ) * (p : ℝ) * (m : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hE₂_sub_U₂ : E₂ ⊆ U₂ := by
    intro ω hω
    simp only [E₂, U₂, Set.mem_ofPred, Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hω ⊢
    by_contra hnot
    push Not at hnot
    have hB₂_pos : 0 < B₂ := by dsimp only [B₂]; positivity
    have hlt_frob :
        B₂ ^ 2 < ‖bucketProcessNoiseMatrix (w ω) * (bucketInputMatrix (u ω))ᵀ‖ ^ 2 := by
      have h1 := hω.trans_le (spectralNorm_le_frobenius_norm _)
      exact sq_lt_sq.mpr (by rwa [abs_of_pos hB₂_pos, abs_of_nonneg (norm_nonneg _)])
    have hB₂_sq : B₂ ^ 2 = (T : ℝ) ^ 2 * γ₂ ^ 2 := by
      rw [hγ₂_sq]
      dsimp only [B₂]
      have h1 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h2 : ((T : ℝ) ^ (2.5 : ℝ)) ^ 2 = (T : ℝ) ^ 5 := rpow_two_point_five_sq hT_pos.le
      have h3 : (Real.sqrt (((M : ℝ) * (n : ℝ) * (m : ℝ)) / q)) ^ 2 =
          ((M : ℝ) * (n : ℝ) * (m : ℝ)) / q :=
        Real.sq_sqrt (by positivity)
      calc
        (Real.sqrt 3 * (T : ℝ) ^ (2.5 : ℝ) *
            Real.sqrt (((M : ℝ) * (n : ℝ) * (m : ℝ)) / q) * σ_u * σ_w) ^ 2 =
            (Real.sqrt 3) ^ 2 * ((T : ℝ) ^ (2.5 : ℝ)) ^ 2 *
              (Real.sqrt (((M : ℝ) * (n : ℝ) * (m : ℝ)) / q)) ^ 2 * σ_u ^ 2 * σ_w ^ 2 := by
          ring
        _ = 3 * (T : ℝ) ^ 5 * (((M : ℝ) * (n : ℝ) * (m : ℝ)) / q) * σ_u ^ 2 * σ_w ^ 2 := by
          rw [h1, h2, h3]
        _ = (T : ℝ) ^ 2 *
            (3 * (1 / q) * (T : ℝ) ^ 3 * σ_u ^ 2 * σ_w ^ 2 * (M : ℝ) * (n : ℝ) * (m : ℝ)) := by
          ring
    rw [frobenius_norm_sq_bucketProcessNoise_mul_transpose, hB₂_sq] at hlt_frob
    have hsum_le :
        (∑ k : Fin T, ∑ l : Fin T, ‖processNoiseCrossBlock (w ω) (u ω) k l‖ ^ 2) ≤
          ∑ _k : Fin T, ∑ _l : Fin T, γ₂ ^ 2 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      refine Finset.sum_le_sum fun l _ ↦ (hnot (k, l)).le
    have hconst : (∑ _k : Fin T, ∑ _l : Fin T, γ₂ ^ 2) = (T : ℝ) ^ 2 * γ₂ ^ 2 := by
      simp [sq, mul_assoc]
    linarith
  have hE₃_sub_U₃ : E₃ ⊆ U₃ := by
    intro ω hω
    simp only [E₃, U₃, Set.mem_ofPred, Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hω ⊢
    by_contra hnot
    push Not at hnot
    have hB₃_pos : 0 < B₃ := by dsimp only [B₃]; positivity
    have hlt_frob :
        B₃ ^ 2 < ‖bucketMeasNoiseMatrix (v ω) * (bucketInputMatrix (u ω))ᵀ‖ ^ 2 := by
      have h1 := hω.trans_le (spectralNorm_le_frobenius_norm _)
      exact sq_lt_sq.mpr (by rwa [abs_of_pos hB₃_pos, abs_of_nonneg (norm_nonneg _)])
    have hB₃_sq : B₃ ^ 2 = (T : ℝ) * γ₃ ^ 2 := by
      rw [hγ₃_sq]
      dsimp only [B₃]
      have h1 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h2 : ((T : ℝ) ^ (1.5 : ℝ)) ^ 2 = (T : ℝ) ^ 3 := rpow_one_point_five_sq hT_pos.le
      have h3 : (Real.sqrt (((M : ℝ) * (p : ℝ) * (m : ℝ)) / q)) ^ 2 =
          ((M : ℝ) * (p : ℝ) * (m : ℝ)) / q :=
        Real.sq_sqrt (by positivity)
      calc
        (Real.sqrt 3 * (T : ℝ) ^ (1.5 : ℝ) *
            Real.sqrt (((M : ℝ) * (p : ℝ) * (m : ℝ)) / q) * σ_u * σ_v) ^ 2 =
            (Real.sqrt 3) ^ 2 * ((T : ℝ) ^ (1.5 : ℝ)) ^ 2 *
              (Real.sqrt (((M : ℝ) * (p : ℝ) * (m : ℝ)) / q)) ^ 2 * σ_u ^ 2 * σ_v ^ 2 := by
          ring
        _ = 3 * (T : ℝ) ^ 3 * (((M : ℝ) * (p : ℝ) * (m : ℝ)) / q) * σ_u ^ 2 * σ_v ^ 2 := by
          rw [h1, h2, h3]
        _ = (T : ℝ) *
            (3 * (1 / q) * (T : ℝ) ^ 2 * σ_u ^ 2 * σ_v ^ 2 * (M : ℝ) * (p : ℝ) * (m : ℝ)) := by
          ring
    rw [frobenius_norm_sq_bucketMeasNoise_mul_transpose, hB₃_sq] at hlt_frob
    have hsum_le :
        (∑ l : Fin T, ‖measNoiseCrossBlock (v ω) (u ω) l‖ ^ 2) ≤
          ∑ _l : Fin T, γ₃ ^ 2 :=
      Finset.sum_le_sum fun l _ ↦ (hnot l).le
    have hconst : (∑ _l : Fin T, γ₃ ^ 2) = (T : ℝ) * γ₃ ^ 2 := by simp
    linarith
  have hU₂_le : P.real U₂ ≤ q / 3 := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hblock : ∀ kl : Fin T × Fin T,
        P.real {ω | γ₂ ^ 2 ≤ ‖processNoiseCrossBlock (w ω) (u ω) kl.1 kl.2‖ ^ 2} ≤
          q / (3 * (T : ℝ) ^ 2) := by
      intro kl
      refine (eqn_num_1 hw hu_sec hwu kl.1 kl.2 hγ₂_pos).trans_eq ?_
      rw [hγ₂_sq]
      field_simp [hq₀.ne', hT_pos.ne', hM_pos.ne', hn_pos.ne', hm_pos.ne', hσ_u.ne', hσ_w.ne']
    refine (Finset.sum_le_sum fun kl _ ↦ hblock kl).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    field_simp [hT_pos.ne']
  have hU₃_le : P.real U₃ ≤ q / 3 := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hblock : ∀ l : Fin T,
        P.real {ω | γ₃ ^ 2 ≤ ‖measNoiseCrossBlock (v ω) (u ω) l‖ ^ 2} ≤
          q / (3 * (T : ℝ)) := by
      intro l
      refine (eqn_num_2 hv hu_sec hvu l hγ₃_pos).trans_eq ?_
      rw [hγ₃_sq]
      field_simp [hq₀.ne', hT_pos.ne', hM_pos.ne', hp_pos.ne', hm_pos.ne', hσ_u.ne', hσ_v.ne']
    refine (Finset.sum_le_sum fun l _ ↦ hblock l).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hT_pos.ne']
  have hE₁_meas : MeasurableSet E₁ := by
    refine measurableSet_le measurable_const ?_
    have heq : (fun ω ↦ ‖lastSliceCenteredPerturbation (u ω) σ_u‖ ^ 2) =
        fun ω ↦ ∑ ka : Fin T × Fin m, ∑ kb : Fin T × Fin m,
          (lastSliceCenteredPerturbation (u ω) σ_u ka kb) ^ 2 := by
      ext ω
      exact frobenius_norm_sq_eq_sum_sq _
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun ka _ ↦ ?_
    refine Finset.measurable_sum Finset.univ fun kb _ ↦ ?_
    refine Measurable.pow_const ?_ 2
    simp only [lastSliceCenteredPerturbation_def, Matrix.sub_apply, Matrix.sum_apply,
      vecMulVec_apply, rolloutStackVec_lastTimeIndex_apply]
    refine (Finset.measurable_sum Finset.univ fun l _ ↦ ?_).sub measurable_const
    exact (hu'.2.1 l ⟨T - 1 - ka.1.1, by omega⟩ ka.2).mul
      (hu'.2.1 l ⟨T - 1 - kb.1.1, by omega⟩ kb.2)
  have hU₂_meas : MeasurableSet U₂ := by
    refine Finset.measurableSet_biUnion Finset.univ fun kl _ ↦ ?_
    refine measurableSet_le measurable_const ?_
    have heq : (fun ω ↦ ‖processNoiseCrossBlock (w ω) (u ω) kl.1 kl.2‖ ^ 2) =
        fun ω ↦ ∑ a : Fin n, ∑ b : Fin m,
          ((bucketProcessNoiseMatrix (w ω) * (bucketInputMatrix (u ω))ᵀ)
            (kl.1, a) (kl.2, b)) ^ 2 := by
      ext ω
      rw [frobenius_norm_sq_eq_sum_sq]
      rfl
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
    refine Finset.measurable_sum Finset.univ fun b _ ↦ ?_
    exact
      (measurable_bucketProcessNoise_mul_transpose hw'.2.1 hu'.2.1 (kl.1, a) (kl.2, b)).pow_const 2
  have hU₃_meas : MeasurableSet U₃ := by
    refine Finset.measurableSet_biUnion Finset.univ fun l _ ↦ ?_
    refine measurableSet_le measurable_const ?_
    have heq : (fun ω ↦ ‖measNoiseCrossBlock (v ω) (u ω) l‖ ^ 2) =
        fun ω ↦ ∑ r : Fin p, ∑ b : Fin m,
          ((bucketMeasNoiseMatrix (v ω) * (bucketInputMatrix (u ω))ᵀ) r (l, b)) ^ 2 := by
      ext ω
      rw [frobenius_norm_sq_eq_sum_sq]
      rfl
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun r _ ↦ ?_
    refine Finset.measurable_sum Finset.univ fun b _ ↦ ?_
    exact (measurable_bucketMeasNoise_mul_transpose hv'.2.1 hu'.2.1 r (l, b)).pow_const 2
  have hU_all_le : P.real ((E₁ ∪ U₂) ∪ U₃) ≤ q := by
    have h12 : P.real (E₁ ∪ U₂) ≤ P.real E₁ + P.real U₂ := measureReal_union_le E₁ U₂
    have h123 : P.real ((E₁ ∪ U₂) ∪ U₃) ≤ P.real (E₁ ∪ U₂) + P.real U₃ :=
      measureReal_union_le (E₁ ∪ U₂) U₃
    linarith
  have hgood_sub :
      ((E₁ ∪ U₂) ∪ U₃)ᶜ ⊆
        {ω | spectralNorm (G_hat ω - G) ≤
          (1 / Real.sqrt ((M : ℝ) * q)) * ((σ_v * C₁ + σ_w * C₂) / σ_u)} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hω
    rw [Set.mem_ofPred]
    exact hdet ω hω.1.1 (fun h2 ↦ hω.1.2 (hE₂_sub_U₂ h2)) (fun h3 ↦ hω.2 (hE₃_sub_U₃ h3))
  have hgood_ge :
      1 - q ≤
        P.real {ω | spectralNorm (G_hat ω - G) ≤
          (1 / Real.sqrt ((M : ℝ) * q)) * ((σ_v * C₁ + σ_w * C₂) / σ_u)} := by
    have hcompl :
        P.real ((E₁ ∪ U₂) ∪ U₃)ᶜ = 1 - P.real ((E₁ ∪ U₂) ∪ U₃) := by
      rw [measureReal_compl ((hE₁_meas.union hU₂_meas).union hU₃_meas), probReal_univ]
    have h1 : 1 - q ≤ P.real ((E₁ ∪ U₂) ∪ U₃)ᶜ := by linarith
    exact h1.trans (measureReal_mono hgood_sub (measure_ne_top P _))
  exact ⟨hbad_le, hgood_ge⟩

end PreBoostingBound

end Papers.arxiv_2504_18444
