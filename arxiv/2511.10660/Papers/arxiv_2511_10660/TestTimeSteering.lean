module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qihang Zhang, Muchen Li, Ziao Wang, Renjie Liao, and Lele Wang, "Test-Time Steering for Lossless
Text Compression via Weighted Product of Experts", arXiv:2511.10660 (v1),
https://arxiv.org/abs/2511.10660, in Findings of the Association for Computational Linguistics:
EMNLP 2025, pp. 2076-2088 (https://doi.org/10.18653/v1/2025.findings-emnlp.110). Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_10660.ArithmeticCoding
public import Papers.arxiv_2511_10660.LidstoneSmoothing
public import Papers.arxiv_2511_10660.WeightedProduct

/-!
# Test-Time Steering, Convexity, Multi-Expert Expansion, and Dynamic Weights

This module formalizes the two-expert test-time steering model $\pi_\alpha$, its convexity
properties, multi-expert expansion monotonicity, context-dependent dynamic steering weights, and
arithmetic coding integration from Sections 5.2–5.4, Sections 6.2–6.3, and Appendix A.4.2 of
*Test-Time Steering for Lossless Text Compression via Weighted Product of Experts* (Zhang et al.,
`arXiv:2511.10660v1`).

## Main declarations

* `Papers.arxiv_2511_10660.twoDistPartition_convex_comb_le`,
  `Papers.arxiv_2511_10660.log_steeringPartition_convex_comb_le`, and
  `Papers.arxiv_2511_10660.crossEntropy_steeringModel_convex_comb_le`: log-convexity of
  $Z(\theta, w, i)$ and global convexity of $H(p_{\mathrm{data}}', \pi_w)$ in the scalar steering
  weight $w \in \mathbb{R}$ (Section 6.3).
* `Papers.arxiv_2511_10660.steeringPartition`, `Papers.arxiv_2511_10660.steeringCondProb`,
  `Papers.arxiv_2511_10660.steeringModel`, and `Papers.arxiv_2511_10660.laplaceSteeringModel`:
  the two-expert test-time steering model $\pi_w$, equivalence with `wpoeModel`, and endpoint
  recovery at $w = 0$ and $w = 1$ (Section 5.2, Eq. `\label{eq:wpoe_our}`).
* `Papers.arxiv_2511_10660.crossEntropy_steeringModel_eq`,
  `Papers.arxiv_2511_10660.crossEntropy_steeringModel_le`, and
  `Papers.arxiv_2511_10660.sInf_crossEntropy_steeringModel_le_min`: cross-entropy decomposition,
  convex upper bound, and optimal steering weight bound (Section 5.3).
* `Papers.arxiv_2511_10660.extendWeight` and
  `Papers.arxiv_2511_10660.sInf_crossEntropy_wpoeModel_comp_embedding_le`: monotonicity of optimal
  wPoE cross-entropy under injective expansion of the expert index set (Section 6.2).
* `Papers.arxiv_2511_10660.DynamicWeight`, `Papers.arxiv_2511_10660.IsBoundedDynamicWeight`,
  `Papers.arxiv_2511_10660.dynamicSteeringModel`, `Papers.arxiv_2511_10660.constDynamicWeight`,
  and `Papers.arxiv_2511_10660.sInf_crossEntropy_dynamicSteeringModel_le_global`: context-aware
  per-token dynamic steering weights and dominance over global scalar steering (Appendix A.4.2).
* `Papers.arxiv_2511_10660.acWidth_steeringModel_toStepProb`,
  `Papers.arxiv_2511_10660.eq_of_mem_acInterval_steeringModel`,
  `Papers.arxiv_2511_10660.exists_dyadicVal_mem_acInterval_steeringModel`,
  `Papers.arxiv_2511_10660.acWidth_laplaceSteeringModel_toStepProb`,
  `Papers.arxiv_2511_10660.eq_of_mem_acInterval_laplaceSteeringModel`,
  `Papers.arxiv_2511_10660.exists_dyadicVal_mem_acInterval_laplaceSteeringModel`,
  `Papers.arxiv_2511_10660.exists_laplaceSteeringModel_strict_improvement_and_codingIntervals`,
  and `Papers.arxiv_2511_10660.exists_laplaceSteeringModel_two_step_strict_improvement`: adaptive
  arithmetic coding via `InformationTheory.acInterval` and non-degenerate intended-domain witnesses
  (Section 5.4).

## Source correspondence

* Section 5.2, Section 5.3, and
  Section 6.3: `twoDistPartition_convex_comb_le`, `steeringPartition`, `steeringCondProb`,
  `steeringModel`, `steeringModel_eq_wpoeModel`, `steeringModel_zero`, `steeringModel_one`,
  `laplaceSteeringModel`, `crossEntropy_steeringModel_eq`, `crossEntropy_steeringModel_le`,
  `sInf_crossEntropy_steeringModel_le_min`, `log_steeringPartition_convex_comb_le`,
  `crossEntropy_steeringModel_convex_comb_le`.
* Section 6.2 (multi-expert expansion): `extendWeight`, `isProbDist_extendWeight`,
  `sInf_crossEntropy_wpoeModel_comp_embedding_le`.
* Appendix A.4.2: `DynamicWeight`, `IsBoundedDynamicWeight`,
  `dynamicSteeringModel`, `constDynamicWeight`, `dynamicSteeringModel_constDynamicWeight`,
  `sInf_crossEntropy_dynamicSteeringModel_le_global`.
* Section 5.4 (arithmetic coding with wPoE): `acWidth_steeringModel_toStepProb`,
  `eq_of_mem_acInterval_steeringModel`, `exists_dyadicVal_mem_acInterval_steeringModel`,
  `acWidth_laplaceSteeringModel_toStepProb`, `eq_of_mem_acInterval_laplaceSteeringModel`,
  `exists_dyadicVal_mem_acInterval_laplaceSteeringModel`,
  `exists_laplaceSteeringModel_strict_improvement_and_codingIntervals`,
  `exists_laplaceSteeringModel_two_step_strict_improvement`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_10660

/-! ### Log-Convexity of the Two-Distribution Partition Function -/

section TwoExpertConvexity

/-- **Log-Convexity of the Two-Distribution Partition Function** (Section 6.3): for a strictly
positive probability distribution $p$, strictly positive $q : \alpha \to \mathbb{R}$, arbitrary
weights $w_1, w_2 \in \mathbb{R}$, and $t \in [0, 1]$,
$\sum_j p(j)^{(1-t)w_1 + t w_2} q(j)^{1 - ((1-t)w_1 + t w_2)} \le
\left(\sum_j p(j)^{w_1} q(j)^{1 - w_1}\right)^{1 - t}
\left(\sum_j p(j)^{w_2} q(j)^{1 - w_2}\right)^t$. -/
theorem twoDistPartition_convex_comb_le {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hp_pos : ∀ j, 0 < p j)
    (hq_pos : ∀ j, 0 < q j)
    (w₁ w₂ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    twoDistPartition p q ((1 - t) * w₁ + t * w₂) ≤
      (twoDistPartition p q w₁) ^ (1 - t) * (twoDistPartition p q w₂) ^ t := by
  let Z₁ := twoDistPartition p q w₁
  let Z₂ := twoDistPartition p q w₂
  have hZ₁ : 0 < Z₁ := twoDistPartition_pos hp hp_pos hq_pos w₁
  have hZ₂ : 0 < Z₂ := twoDistPartition_pos hp hp_pos hq_pos w₂
  let r₁ := twoCompositeDist p q w₁
  let r₂ := twoCompositeDist p q w₂
  have hr₁ : ProbabilityTheory.IsProbDist r₁ :=
    isProbDist_twoCompositeDist hp hp_pos hq_pos w₁
  have hr₂ : ProbabilityTheory.IsProbDist r₂ :=
    isProbDist_twoCompositeDist hp hp_pos hq_pos w₂
  have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  have hpart_le : twoDistPartition r₁ r₂ (1 - t) ≤ 1 := twoDistPartition_le_one hr₁ hr₂ h1t
  have hden_pos : 0 < Z₁ ^ (1 - t) * Z₂ ^ t :=
    mul_pos (Real.rpow_pos_of_pos hZ₁ (1 - t)) (Real.rpow_pos_of_pos hZ₂ t)
  have hterm :
      ∀ j : α,
        (r₁ j) ^ (1 - t) * (r₂ j) ^ (1 - (1 - t)) =
          ((p j) ^ ((1 - t) * w₁ + t * w₂) * (q j) ^ (1 - ((1 - t) * w₁ + t * w₂))) /
            (Z₁ ^ (1 - t) * Z₂ ^ t) := by
    intro j
    have hpj : 0 < p j := hp_pos j
    have hqj : 0 < q j := hq_pos j
    have hnum₁ : 0 ≤ (p j) ^ w₁ * (q j) ^ (1 - w₁) :=
      mul_nonneg (Real.rpow_nonneg hpj.le w₁) (Real.rpow_nonneg hqj.le (1 - w₁))
    have hnum₂ : 0 ≤ (p j) ^ w₂ * (q j) ^ (1 - w₂) :=
      mul_nonneg (Real.rpow_nonneg hpj.le w₂) (Real.rpow_nonneg hqj.le (1 - w₂))
    have hr₁_eq :
        (r₁ j) ^ (1 - t) =
          ((p j) ^ (w₁ * (1 - t)) * (q j) ^ ((1 - w₁) * (1 - t))) / Z₁ ^ (1 - t) := by
      dsimp [r₁]
      rw [twoCompositeDist_def, Real.div_rpow hnum₁ hZ₁.le,
        Real.mul_rpow (Real.rpow_nonneg hpj.le w₁) (Real.rpow_nonneg hqj.le (1 - w₁)),
        ← Real.rpow_mul hpj.le, ← Real.rpow_mul hqj.le]
    have hr₂_eq :
        (r₂ j) ^ (1 - (1 - t)) =
          ((p j) ^ (w₂ * t) * (q j) ^ ((1 - w₂) * t)) / Z₂ ^ t := by
      dsimp [r₂]
      rw [sub_sub_cancel, twoCompositeDist_def, Real.div_rpow hnum₂ hZ₂.le,
        Real.mul_rpow (Real.rpow_nonneg hpj.le w₂) (Real.rpow_nonneg hqj.le (1 - w₂)),
        ← Real.rpow_mul hpj.le, ← Real.rpow_mul hqj.le]
    rw [hr₁_eq, hr₂_eq, div_mul_div_comm]
    congr 1
    have hexp_p : w₁ * (1 - t) + w₂ * t = (1 - t) * w₁ + t * w₂ := by ring
    have hexp_q : (1 - w₁) * (1 - t) + (1 - w₂) * t = 1 - ((1 - t) * w₁ + t * w₂) := by ring
    calc
      (p j) ^ (w₁ * (1 - t)) * (q j) ^ ((1 - w₁) * (1 - t)) *
          ((p j) ^ (w₂ * t) * (q j) ^ ((1 - w₂) * t))
        = ((p j) ^ (w₁ * (1 - t)) * (p j) ^ (w₂ * t)) *
            ((q j) ^ ((1 - w₁) * (1 - t)) * (q j) ^ ((1 - w₂) * t)) := by ring
      _ = (p j) ^ (w₁ * (1 - t) + w₂ * t) *
            (q j) ^ ((1 - w₁) * (1 - t) + (1 - w₂) * t) := by
          rw [← Real.rpow_add hpj, ← Real.rpow_add hqj]
      _ = (p j) ^ ((1 - t) * w₁ + t * w₂) *
            (q j) ^ (1 - ((1 - t) * w₁ + t * w₂)) := by rw [hexp_p, hexp_q]
  have hpart_eq :
      twoDistPartition r₁ r₂ (1 - t) =
        twoDistPartition p q ((1 - t) * w₁ + t * w₂) / (Z₁ ^ (1 - t) * Z₂ ^ t) := by
    rw [twoDistPartition_def, twoDistPartition_def]
    simp_rw [hterm, ← Finset.sum_div]
  rw [hpart_eq, div_le_one hden_pos] at hpart_le
  exact hpart_le

end TwoExpertConvexity

/-! ### Two-Expert Test-Time Steering Model & Optimal Weight Guarantees -/

section TwoExpertSteering

variable {α : Type*} [Fintype α] {n : ℕ}

/-- Normalization constant $Z(\theta, w, i) = \sum_{a \in \alpha} q(a \mid x_{<i})^w
p_\theta(a \mid x_{<i})^{1 - w}$ of the two-expert test-time steering model (Section 5.2
Eq. `\label{eq:wpoe_our}`). -/
noncomputable def steeringPartition (q pθ : AutoregressiveModel α n) (w : ℝ)
    (i : Fin n) (prefixSeq : Fin i.val → α) : ℝ :=
  twoDistPartition (q.condProb i prefixSeq) (pθ.condProb i prefixSeq) w

theorem steeringPartition_def (q pθ : AutoregressiveModel α n) (w : ℝ)
    (i : Fin n) (prefixSeq : Fin i.val → α) :
    steeringPartition q pθ w i prefixSeq =
      twoDistPartition (q.condProb i prefixSeq) (pθ.condProb i prefixSeq) w := by
  rfl

/-- The steering normalization constant $Z(\theta, w, i)$ is strictly positive. -/
theorem steeringPartition_pos (q pθ : AutoregressiveModel α n) (w : ℝ)
    (i : Fin n) (prefixSeq : Fin i.val → α) :
    0 < steeringPartition q pθ w i prefixSeq :=
  twoDistPartition_pos (q.isProbDist_condProb i prefixSeq)
    (q.condProb_pos i prefixSeq) (pθ.condProb_pos i prefixSeq) w

private lemma steeringPartition_ne_zero (q pθ : AutoregressiveModel α n) (w : ℝ)
    (i : Fin n) (prefixSeq : Fin i.val → α) :
    steeringPartition q pθ w i prefixSeq ≠ 0 :=
  (steeringPartition_pos q pθ w i prefixSeq).ne'

/-- For $w \in [0, 1]$, the steering normalization constant satisfies $Z(\theta, w, i) \le 1$. -/
theorem steeringPartition_le_one (q pθ : AutoregressiveModel α n) {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) (prefixSeq : Fin i.val → α) :
    steeringPartition q pθ w i prefixSeq ≤ 1 :=
  twoDistPartition_le_one (q.isProbDist_condProb i prefixSeq)
    (pθ.isProbDist_condProb i prefixSeq) hw

/-- For $w \in [0, 1]$, $\log Z(\theta, w, i) \le 0$. -/
theorem log_steeringPartition_le_zero (q pθ : AutoregressiveModel α n) {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) (prefixSeq : Fin i.val → α) :
    Real.log (steeringPartition q pθ w i prefixSeq) ≤ 0 :=
  Real.log_nonpos (steeringPartition_pos q pθ w i prefixSeq).le
    (steeringPartition_le_one q pθ hw i prefixSeq)

/-- At $w = 0$, the steering normalization constant equals $1$. -/
@[simp, grind =]
theorem steeringPartition_zero (q pθ : AutoregressiveModel α n)
    (i : Fin n) (prefixSeq : Fin i.val → α) :
    steeringPartition q pθ 0 i prefixSeq = 1 :=
  twoDistPartition_zero (pθ.isProbDist_condProb i prefixSeq)

/-- At $w = 1$, the steering normalization constant equals $1$. -/
@[simp, grind =]
theorem steeringPartition_one (q pθ : AutoregressiveModel α n)
    (i : Fin n) (prefixSeq : Fin i.val → α) :
    steeringPartition q pθ 1 i prefixSeq = 1 :=
  twoDistPartition_one (q.isProbDist_condProb i prefixSeq)

private lemma steeringPartition_eq_wpoePartition (q pθ : AutoregressiveModel α n) (w : ℝ)
    (i : Fin n) (prefixSeq : Fin i.val → α) :
    steeringPartition q pθ w i prefixSeq =
      wpoePartition ![q, pθ] (ProbabilityTheory.binaryPrior w) i prefixSeq := by
  rw [steeringPartition_def, wpoePartition_def, ← multiDistPartition_fin_two]
  have hfun : (fun k : Fin 2 ↦ (![q, pθ] k).condProb i prefixSeq) =
      ![q.condProb i prefixSeq, pθ.condProb i prefixSeq] := by
    ext k a
    fin_cases k <;> rfl
  rw [hfun]

/-- Conditional next-token probability
$\pi_w(a \mid x_{<i}) = \frac{q(a \mid x_{<i})^w p_\theta(a \mid x_{<i})^{1 - w}}{Z(\theta, w, i)}$
of the two-expert test-time steering model (Section 5.2 Eq. `\label{eq:wpoe_our}`). -/
noncomputable def steeringCondProb (q pθ : AutoregressiveModel α n) (w : ℝ)
    (i : Fin n) (prefixSeq : Fin i.val → α) (a : α) : ℝ :=
  ((q.condProb i prefixSeq a) ^ w * (pθ.condProb i prefixSeq a) ^ (1 - w)) /
    steeringPartition q pθ w i prefixSeq

theorem steeringCondProb_def (q pθ : AutoregressiveModel α n) (w : ℝ)
    (i : Fin n) (prefixSeq : Fin i.val → α) (a : α) :
    steeringCondProb q pθ w i prefixSeq a =
      ((q.condProb i prefixSeq a) ^ w * (pθ.condProb i prefixSeq a) ^ (1 - w)) /
        steeringPartition q pθ w i prefixSeq := by
  rfl

/-- Every conditional token probability of `steeringCondProb` is strictly positive. -/
theorem steeringCondProb_pos (q pθ : AutoregressiveModel α n) (w : ℝ)
    (i : Fin n) (prefixSeq : Fin i.val → α) (a : α) :
    0 < steeringCondProb q pθ w i prefixSeq a := by
  rw [steeringCondProb_def]
  exact div_pos
    (mul_pos (Real.rpow_pos_of_pos (q.condProb_pos i prefixSeq a) w)
      (Real.rpow_pos_of_pos (pθ.condProb_pos i prefixSeq a) (1 - w)))
    (steeringPartition_pos q pθ w i prefixSeq)

/-- The conditional token probabilities of `steeringCondProb` sum to $1$. -/
theorem sum_steeringCondProb_eq_one (q pθ : AutoregressiveModel α n) (w : ℝ)
    (i : Fin n) (prefixSeq : Fin i.val → α) :
    ∑ a : α, steeringCondProb q pθ w i prefixSeq a = 1 := by
  simp_rw [steeringCondProb_def, ← Finset.sum_div]
  rw [← twoDistPartition_def, ← steeringPartition_def]
  exact div_self (steeringPartition_ne_zero q pθ w i prefixSeq)

/-- At $w = 0$, `steeringCondProb` recovers the pretrained model conditional probability
$p_\theta(a \mid x_{<i})$. -/
@[simp, grind =]
theorem steeringCondProb_zero (q pθ : AutoregressiveModel α n)
    (i : Fin n) (prefixSeq : Fin i.val → α) (a : α) :
    steeringCondProb q pθ 0 i prefixSeq a = pθ.condProb i prefixSeq a := by
  rw [steeringCondProb_def, steeringPartition_zero]
  simp

/-- At $w = 1$, `steeringCondProb` recovers the steering expert conditional probability
$q(a \mid x_{<i})$. -/
@[simp, grind =]
theorem steeringCondProb_one (q pθ : AutoregressiveModel α n)
    (i : Fin n) (prefixSeq : Fin i.val → α) (a : α) :
    steeringCondProb q pθ 1 i prefixSeq a = q.condProb i prefixSeq a := by
  rw [steeringCondProb_def, steeringPartition_one]
  simp

/-- Bundled two-expert test-time steering autoregressive model $\pi_w$ combining steering expert $q$
with pretrained model $p_\theta$ at scalar weight $w$ (Section 5.2 Eq. `\label{eq:wpoe_our}`). -/
noncomputable def steeringModel (q pθ : AutoregressiveModel α n) (w : ℝ) :
    AutoregressiveModel α n where
  condProb := steeringCondProb q pθ w
  condProb_pos := steeringCondProb_pos q pθ w
  sum_condProb := sum_steeringCondProb_eq_one q pθ w

@[simp, grind =]
theorem steeringModel_condProb (q pθ : AutoregressiveModel α n) (w : ℝ)
    (i : Fin n) (prefixSeq : Fin i.val → α) (a : α) :
    (steeringModel q pθ w).condProb i prefixSeq a = steeringCondProb q pθ w i prefixSeq a := by
  rfl

/-- The two-expert steering model `steeringModel q pθ w` coincides with the general wPoE model on
experts `![q, pθ]` with weight vector `ProbabilityTheory.binaryPrior w`. -/
theorem steeringModel_eq_wpoeModel [Nonempty α] (q pθ : AutoregressiveModel α n) (w : ℝ) :
    steeringModel q pθ w = wpoeModel ![q, pθ] (ProbabilityTheory.binaryPrior w) := by
  ext i prefixSeq a
  rw [steeringModel_condProb, wpoeModel_condProb, steeringCondProb_def, wpoeCondProb_def,
    steeringPartition_eq_wpoePartition]
  simp [Fin.prod_univ_two, ProbabilityTheory.binaryPrior_zero, ProbabilityTheory.binaryPrior_one]

/-- **Endpoint Recovery at $w = 0$** (Section 6.3): at steering weight $w = 0$, `steeringModel`
degenerates to the pretrained expert $p_\theta$. -/
@[simp, grind =]
theorem steeringModel_zero (q pθ : AutoregressiveModel α n) :
    steeringModel q pθ 0 = pθ := by
  ext i prefixSeq a
  simp

/-- **Endpoint Recovery at $w = 1$** (Section 6.3): at steering weight $w = 1$, `steeringModel`
degenerates to the steering expert $q$. -/
@[simp, grind =]
theorem steeringModel_one (q pθ : AutoregressiveModel α n) :
    steeringModel q pθ 1 = q := by
  ext i prefixSeq a
  simp

/-- **Cross-Entropy Decomposition for Two-Expert Test-Time Steering** (Section 5.2–5.3):
$H(p_{\mathrm{data}}, \pi_w) = w H(p_{\mathrm{data}}, q) + (1 - w) H(p_{\mathrm{data}}, p_\theta)
+ \mathbb{E}_{p_{\mathrm{data}}} \sum_i \log Z(\theta, w, i)$. -/
theorem crossEntropy_steeringModel_eq [Nonempty α] (pData : (Fin n → α) → ℝ)
    (q pθ : AutoregressiveModel α n) (w : ℝ) :
    crossEntropy pData (steeringModel q pθ w).seqProb =
      w * crossEntropy pData q.seqProb + (1 - w) * crossEntropy pData pθ.seqProb +
        ∑ x : Fin n → α, pData x *
          ∑ i : Fin n, Real.log (steeringPartition q pθ w i (seqPrefix i x)) := by
  rw [steeringModel_eq_wpoeModel, crossEntropy_wpoeModel_eq]
  simp_rw [Fin.sum_univ_two, ProbabilityTheory.binaryPrior_zero,
    ProbabilityTheory.binaryPrior_one, steeringPartition_eq_wpoePartition]
  rfl

/-- **Convex Combination Upper Bound for Two-Expert Test-Time Steering**: for any probability
distribution $p_{\mathrm{data}}$ and $w \in [0, 1]$,
$H(p_{\mathrm{data}}, \pi_w) \le w H(p_{\mathrm{data}}, q) +
(1 - w) H(p_{\mathrm{data}}, p_\theta)$. -/
theorem crossEntropy_steeringModel_le [Nonempty α] {pData : (Fin n → α) → ℝ}
    (hpData : ProbabilityTheory.IsProbDist pData) (q pθ : AutoregressiveModel α n)
    {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    crossEntropy pData (steeringModel q pθ w).seqProb ≤
      w * crossEntropy pData q.seqProb + (1 - w) * crossEntropy pData pθ.seqProb := by
  rw [steeringModel_eq_wpoeModel]
  have hle := crossEntropy_wpoeModel_le_weighted_sum hpData ![q, pθ]
    (ProbabilityTheory.isProbDist_binaryPrior hw.1 hw.2)
  simpa [Fin.sum_univ_two, ProbabilityTheory.binaryPrior_zero,
    ProbabilityTheory.binaryPrior_one] using hle

/-- **Optimal Weight Guarantee for Two-Expert Test-Time Steering** (Section 5.3): the infimal
cross-entropy $\inf_{w \in [0, 1]} H(p_{\mathrm{data}}, \pi_w)$ is at most the minimum of the
individual expert cross-entropies $H(p_{\mathrm{data}}, q)$ and $H(p_{\mathrm{data}}, p_\theta)$. -/
theorem sInf_crossEntropy_steeringModel_le_min {pData : (Fin n → α) → ℝ}
    (hpData : ProbabilityTheory.IsProbDist pData) (q pθ : AutoregressiveModel α n) :
    sInf ((fun w : ℝ ↦ crossEntropy pData (steeringModel q pθ w).seqProb) '' Set.Icc (0 : ℝ) 1) ≤
      min (crossEntropy pData q.seqProb) (crossEntropy pData pθ.seqProb) := by
  have hbdd :
      BddBelow ((fun w : ℝ ↦ crossEntropy pData (steeringModel q pθ w).seqProb) ''
        Set.Icc (0 : ℝ) 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    exact crossEntropy_nonneg hpData (steeringModel q pθ w).isProbDist_seqProb
      (steeringModel q pθ w).seqProb_pos
  refine le_min ?_ ?_
  · refine csInf_le hbdd ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    simp
  · refine csInf_le hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp

/-- **Convexity of $\log Z(\theta, w, i)$ in the Steering Weight $w$** (Section 6.3). -/
theorem log_steeringPartition_convex_comb_le (q pθ : AutoregressiveModel α n)
    (i : Fin n) (prefixSeq : Fin i.val → α) (w₁ w₂ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Real.log (steeringPartition q pθ ((1 - t) * w₁ + t * w₂) i prefixSeq) ≤
      (1 - t) * Real.log (steeringPartition q pθ w₁ i prefixSeq) +
        t * Real.log (steeringPartition q pθ w₂ i prefixSeq) := by
  have hpos_comb : 0 < steeringPartition q pθ ((1 - t) * w₁ + t * w₂) i prefixSeq :=
    steeringPartition_pos q pθ ((1 - t) * w₁ + t * w₂) i prefixSeq
  have hpos₁ : 0 < steeringPartition q pθ w₁ i prefixSeq :=
    steeringPartition_pos q pθ w₁ i prefixSeq
  have hpos₂ : 0 < steeringPartition q pθ w₂ i prefixSeq :=
    steeringPartition_pos q pθ w₂ i prefixSeq
  have hconv :
      steeringPartition q pθ ((1 - t) * w₁ + t * w₂) i prefixSeq ≤
        (steeringPartition q pθ w₁ i prefixSeq) ^ (1 - t) *
          (steeringPartition q pθ w₂ i prefixSeq) ^ t := by
    rw [steeringPartition_def, steeringPartition_def, steeringPartition_def]
    exact twoDistPartition_convex_comb_le (q.isProbDist_condProb i prefixSeq)
      (q.condProb_pos i prefixSeq) (pθ.condProb_pos i prefixSeq) w₁ w₂ ht
  calc
    Real.log (steeringPartition q pθ ((1 - t) * w₁ + t * w₂) i prefixSeq)
      ≤ Real.log ((steeringPartition q pθ w₁ i prefixSeq) ^ (1 - t) *
          (steeringPartition q pθ w₂ i prefixSeq) ^ t) :=
        Real.log_le_log hpos_comb hconv
    _ = Real.log ((steeringPartition q pθ w₁ i prefixSeq) ^ (1 - t)) +
          Real.log ((steeringPartition q pθ w₂ i prefixSeq) ^ t) :=
        Real.log_mul (Real.rpow_pos_of_pos hpos₁ (1 - t)).ne'
          (Real.rpow_pos_of_pos hpos₂ t).ne'
    _ = (1 - t) * Real.log (steeringPartition q pθ w₁ i prefixSeq) +
          t * Real.log (steeringPartition q pθ w₂ i prefixSeq) := by
        rw [Real.log_rpow hpos₁, Real.log_rpow hpos₂]

/-- **Convexity of Test-Time Steering Cross-Entropy $H(p_{\mathrm{data}}, \pi_w)$ in $w$**
(Section 6.3): for any probability distribution $p_{\mathrm{data}}$, the cross-entropy of
`steeringModel q pθ w` is globally convex in $w \in \mathbb{R}$. -/
theorem crossEntropy_steeringModel_convex_comb_le [Nonempty α]
    {pData : (Fin n → α) → ℝ} (hpData : ProbabilityTheory.IsProbDist pData)
    (q pθ : AutoregressiveModel α n) (w₁ w₂ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    crossEntropy pData (steeringModel q pθ ((1 - t) * w₁ + t * w₂)).seqProb ≤
      (1 - t) * crossEntropy pData (steeringModel q pθ w₁).seqProb +
        t * crossEntropy pData (steeringModel q pθ w₂).seqProb := by
  rw [crossEntropy_steeringModel_eq, crossEntropy_steeringModel_eq, crossEntropy_steeringModel_eq]
  have hlin :
      ((1 - t) * w₁ + t * w₂) * crossEntropy pData q.seqProb +
          (1 - ((1 - t) * w₁ + t * w₂)) * crossEntropy pData pθ.seqProb =
        (1 - t) * (w₁ * crossEntropy pData q.seqProb +
            (1 - w₁) * crossEntropy pData pθ.seqProb) +
          t * (w₂ * crossEntropy pData q.seqProb +
            (1 - w₂) * crossEntropy pData pθ.seqProb) := by
    ring
  have hlog_sum :
      ∑ x : Fin n → α, pData x * ∑ i : Fin n,
          Real.log (steeringPartition q pθ ((1 - t) * w₁ + t * w₂) i (seqPrefix i x)) ≤
        (1 - t) * ∑ x : Fin n → α, pData x *
            ∑ i : Fin n, Real.log (steeringPartition q pθ w₁ i (seqPrefix i x)) +
          t * ∑ x : Fin n → α, pData x *
            ∑ i : Fin n, Real.log (steeringPartition q pθ w₂ i (seqPrefix i x)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun x _ ↦ ?_)
    have hinner :
        ∑ i : Fin n,
            Real.log (steeringPartition q pθ ((1 - t) * w₁ + t * w₂) i (seqPrefix i x)) ≤
          (1 - t) * ∑ i : Fin n, Real.log (steeringPartition q pθ w₁ i (seqPrefix i x)) +
            t * ∑ i : Fin n, Real.log (steeringPartition q pθ w₂ i (seqPrefix i x)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ ↦
        log_steeringPartition_convex_comb_le q pθ i (seqPrefix i x) w₁ w₂ ht)
    have hmul := mul_le_mul_of_nonneg_left hinner (hpData.nonneg x)
    linarith
  linarith

end TwoExpertSteering

section LaplaceSteering

variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] {n : ℕ}

/-- Test-time steering combining Laplace-smoothed Naive Bayes with a pretrained autoregressive
model $p_\theta$ at scalar weight $w$ (Section 5.2 Eq. `\label{eq:wpoe_our}`). -/
noncomputable def laplaceSteeringModel (pθ : AutoregressiveModel α n) (w : ℝ) :
    AutoregressiveModel α n :=
  steeringModel (laplaceNaiveBayesModel α n) pθ w

theorem laplaceSteeringModel_def (pθ : AutoregressiveModel α n) (w : ℝ) :
    laplaceSteeringModel pθ w = steeringModel (laplaceNaiveBayesModel α n) pθ w := by
  rfl

/-- At $w = 0$, `laplaceSteeringModel pθ 0` recovers the pretrained model $p_\theta$. -/
@[simp, grind =]
theorem laplaceSteeringModel_zero (pθ : AutoregressiveModel α n) :
    laplaceSteeringModel pθ 0 = pθ := by
  rw [laplaceSteeringModel_def, steeringModel_zero]

/-- At $w = 1$, `laplaceSteeringModel pθ 1` recovers the Laplace-smoothed Naive Bayes model. -/
@[simp, grind =]
theorem laplaceSteeringModel_one (pθ : AutoregressiveModel α n) :
    laplaceSteeringModel pθ 1 = laplaceNaiveBayesModel α n := by
  rw [laplaceSteeringModel_def, steeringModel_one]

end LaplaceSteering

/-! ### Progressive Multi-Expert Expansion & Dynamic Per-Token Steering -/

section MultiExpertAndDynamic

/-- Zero-extension of an expert weight vector $w : \iota_1 \to \mathbb{R}$ along an injective
embedding $e : \iota_1 \hookrightarrow \iota_2$ (Section 6.2). -/
def extendWeight {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₂]
    (e : ι₁ ↪ ι₂) (w : ι₁ → ℝ) (k₂ : ι₂) : ℝ :=
  ∑ k₁ : ι₁, if e k₁ = k₂ then w k₁ else 0

theorem extendWeight_def {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₂]
    (e : ι₁ ↪ ι₂) (w : ι₁ → ℝ) (k₂ : ι₂) :
    extendWeight e w k₂ = ∑ k₁ : ι₁, if e k₁ = k₂ then w k₁ else 0 := by
  rfl

/-- Evaluating `extendWeight e w` at an embedded index `e k₁` recovers `w k₁`. -/
@[simp, grind =]
theorem extendWeight_apply_mem {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₂]
    (e : ι₁ ↪ ι₂) (w : ι₁ → ℝ) (k₁ : ι₁) :
    extendWeight e w (e k₁) = w k₁ := by
  classical
  rw [extendWeight_def, Finset.sum_eq_single k₁]
  · simp
  · intro k _ hk
    simp [e.injective.ne hk]
  · intro hk₁
    exact (hk₁ (Finset.mem_univ k₁)).elim

/-- Evaluating `extendWeight e w` outside the range of `e` returns $0$. -/
theorem extendWeight_apply_not_mem {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₂]
    (e : ι₁ ↪ ι₂) (w : ι₁ → ℝ) {k₂ : ι₂} (hk₂ : k₂ ∉ Set.range e) :
    extendWeight e w k₂ = 0 := by
  rw [extendWeight_def]
  refine Finset.sum_eq_zero (fun k₁ _ ↦ ?_)
  have hne : e k₁ ≠ k₂ := fun h ↦ hk₂ ⟨k₁, h⟩
  simp [hne]

/-- Zero-extension along an embedding maps simplex weight vectors in $\Delta_{\iota_1}$ to simplex
weight vectors in $\Delta_{\iota_2}$. -/
theorem isProbDist_extendWeight {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ↪ ι₂) {w : ι₁ → ℝ} (hw : ProbabilityTheory.IsProbDist w) :
    ProbabilityTheory.IsProbDist (extendWeight e w) := by
  refine ⟨fun k₂ ↦ ?_, ?_⟩
  · rw [extendWeight_def]
    refine Finset.sum_nonneg (fun k₁ _ ↦ ?_)
    split_ifs
    · exact hw.nonneg k₁
    · exact le_rfl
  · simp_rw [extendWeight_def]
    rw [Finset.sum_comm]
    have hinner : ∀ k₁ : ι₁, (∑ k₂ : ι₂, if e k₁ = k₂ then w k₁ else 0) = w k₁ := by
      intro k₁
      simp
    simp_rw [hinner]
    exact hw.sum_eq_one

private lemma prod_rpow_extendWeight {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ↪ ι₂) (f : ι₂ → ℝ) (w : ι₁ → ℝ) :
    (∏ k₂ : ι₂, (f k₂) ^ (extendWeight e w k₂)) = ∏ k₁ : ι₁, (f (e k₁)) ^ (w k₁) := by
  have hsplit := Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image e))
    (f := fun k₂ : ι₂ ↦ (f k₂) ^ (extendWeight e w k₂))
  have hcomp :
      (∏ k₂ ∈ Finset.univ \ Finset.univ.image e, (f k₂) ^ (extendWeight e w k₂)) = 1 := by
    refine Finset.prod_eq_one (fun k₂ hk₂ ↦ ?_)
    have hnot : k₂ ∉ Set.range e := by
      rintro ⟨k₁, rfl⟩
      simp at hk₂
    rw [extendWeight_apply_not_mem e w hnot, Real.rpow_zero]
  rw [hcomp, one_mul] at hsplit
  rw [← hsplit, Finset.prod_image (fun x _ y _ h ↦ e.injective h)]
  refine Finset.prod_congr rfl (fun k₁ _ ↦ ?_)
  rw [extendWeight_apply_mem]

/-- Zero-extending a weight vector along an embedding `e : ι₁ ↪ ι₂` preserves the wPoE partition
function. -/
theorem wpoePartition_extendWeight {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype α] {n : ℕ} (θ : ι₂ → AutoregressiveModel α n) (e : ι₁ ↪ ι₂) (w : ι₁ → ℝ)
    (i : Fin n) (prefixSeq : Fin i.val → α) :
    wpoePartition θ (extendWeight e w) i prefixSeq =
      wpoePartition (θ ∘ e) w i prefixSeq := by
  rw [wpoePartition_def, wpoePartition_def, multiDistPartition_def, multiDistPartition_def]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  exact prod_rpow_extendWeight e (fun k₂ ↦ (θ k₂).condProb i prefixSeq a) w

/-- Zero-extending a weight vector along an embedding `e : ι₁ ↪ ι₂` preserves the wPoE
autoregressive model. -/
theorem wpoeModel_extendWeight {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype α] [Nonempty α] {n : ℕ} (θ : ι₂ → AutoregressiveModel α n)
    (e : ι₁ ↪ ι₂) (w : ι₁ → ℝ) :
    wpoeModel θ (extendWeight e w) = wpoeModel (θ ∘ e) w := by
  ext i prefixSeq a
  rw [wpoeModel_condProb, wpoeModel_condProb, wpoeCondProb_def, wpoeCondProb_def,
    wpoePartition_extendWeight, prod_rpow_extendWeight]
  rfl

/-- **Progressive Multi-Expert Expansion Monotonicity** (Section 6.2): enlarging an expert
ensemble along an injective embedding $e : \iota_1 \hookrightarrow \iota_2$ can only decrease (or
maintain) the infimal wPoE cross-entropy over the probability simplex. -/
theorem sInf_crossEntropy_wpoeModel_comp_embedding_le
    {ι₁ ι₂ α : Type*} [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂]
    [Fintype α] [Nonempty α] {n : ℕ} {pData : (Fin n → α) → ℝ}
    (hpData : ProbabilityTheory.IsProbDist pData) (θ : ι₂ → AutoregressiveModel α n)
    (e : ι₁ ↪ ι₂) :
    sInf ((fun w : ι₂ → ℝ ↦ crossEntropy pData (wpoeModel θ w).seqProb) ''
        {w : ι₂ → ℝ | ProbabilityTheory.IsProbDist w}) ≤
      sInf ((fun w : ι₁ → ℝ ↦ crossEntropy pData (wpoeModel (θ ∘ e) w).seqProb) ''
        {w : ι₁ → ℝ | ProbabilityTheory.IsProbDist w}) := by
  classical
  let u : ι₁ → ℝ := (PMF.uniformFintype ι₁).toProbDist
  have hu : ProbabilityTheory.IsProbDist u := PMF.isProbDist_toProbDist (PMF.uniformFintype ι₁)
  have hnonempty :
      ((fun w : ι₁ → ℝ ↦ crossEntropy pData (wpoeModel (θ ∘ e) w).seqProb) ''
        {w : ι₁ → ℝ | ProbabilityTheory.IsProbDist w}).Nonempty :=
    ⟨crossEntropy pData (wpoeModel (θ ∘ e) u).seqProb, u, hu, rfl⟩
  have hsub :
      ((fun w : ι₁ → ℝ ↦ crossEntropy pData (wpoeModel (θ ∘ e) w).seqProb) ''
          {w : ι₁ → ℝ | ProbabilityTheory.IsProbDist w}) ⊆
        ((fun w : ι₂ → ℝ ↦ crossEntropy pData (wpoeModel θ w).seqProb) ''
          {w : ι₂ → ℝ | ProbabilityTheory.IsProbDist w}) := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨extendWeight e w, isProbDist_extendWeight e hw, ?_⟩
    dsimp only
    rw [wpoeModel_extendWeight]
  exact csInf_le_csInf (bddBelow_image_crossEntropy_wpoeModel hpData θ) hnonempty hsub

/-- Context-dependent per-token steering weight schedule $w_i(x_{<i})$ assigning a scalar weight at
each position $i$ and prefix $x_{<i}$ (Appendix A.4.2 `\label{subsec:dynamic-alpha}`). -/
@[expose] def DynamicWeight (α : Type*) (n : ℕ) : Type _ :=
  (i : Fin n) → (Fin i.val → α) → ℝ

/-- A dynamic weight schedule is bounded if every per-token weight lies in $[0, 1]$
(Appendix A.4.2 `\label{subsec:dynamic-alpha}`). -/
def IsBoundedDynamicWeight {α : Type*} {n : ℕ} (w : DynamicWeight α n) : Prop :=
  ∀ i pre, w i pre ∈ Set.Icc (0 : ℝ) 1

theorem isBoundedDynamicWeight_def {α : Type*} {n : ℕ} (w : DynamicWeight α n) :
    IsBoundedDynamicWeight w = (∀ i pre, w i pre ∈ Set.Icc (0 : ℝ) 1) := by
  rfl

@[simp, grind =]
theorem isBoundedDynamicWeight_iff {α : Type*} {n : ℕ} {w : DynamicWeight α n} :
    IsBoundedDynamicWeight w ↔ ∀ i pre, 0 ≤ w i pre ∧ w i pre ≤ 1 := by
  simp [isBoundedDynamicWeight_def]

/-- Two-expert autoregressive steering model with context-dependent per-token weights
$w_i(x_{<i})$ (Appendix A.4.2 `\label{subsec:dynamic-alpha}`). -/
noncomputable def dynamicSteeringModel {α : Type*} [Fintype α] {n : ℕ}
    (q pθ : AutoregressiveModel α n) (w : DynamicWeight α n) : AutoregressiveModel α n where
  condProb i prefixSeq a := steeringCondProb q pθ (w i prefixSeq) i prefixSeq a
  condProb_pos i prefixSeq a := steeringCondProb_pos q pθ (w i prefixSeq) i prefixSeq a
  sum_condProb i prefixSeq := sum_steeringCondProb_eq_one q pθ (w i prefixSeq) i prefixSeq

@[simp, grind =]
theorem dynamicSteeringModel_condProb {α : Type*} [Fintype α] {n : ℕ}
    (q pθ : AutoregressiveModel α n) (w : DynamicWeight α n)
    (i : Fin n) (prefixSeq : Fin i.val → α) (a : α) :
    (dynamicSteeringModel q pθ w).condProb i prefixSeq a =
      steeringCondProb q pθ (w i prefixSeq) i prefixSeq a := by
  rfl

/-- Constant dynamic weight schedule returning the same global scalar weight $w$ at every token
step and prefix (Appendix A.4.2 `\label{subsec:dynamic-alpha}`). -/
def constDynamicWeight (α : Type*) (n : ℕ) (w : ℝ) : DynamicWeight α n :=
  fun _ _ ↦ w

@[simp, grind =]
theorem constDynamicWeight_apply (α : Type*) (n : ℕ) (w : ℝ)
    (i : Fin n) (pre : Fin i.val → α) :
    constDynamicWeight α n w i pre = w := by
  rfl

/-- A constant dynamic weight schedule built from $w \in [0, 1]$ is bounded. -/
theorem isBoundedDynamicWeight_constDynamicWeight {α : Type*} {n : ℕ} {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    IsBoundedDynamicWeight (constDynamicWeight α n w) := by
  intro _ _
  exact hw

/-- A dynamic steering model with a constant weight schedule reduces to the global scalar
`steeringModel`. -/
@[simp, grind =]
theorem dynamicSteeringModel_constDynamicWeight {α : Type*} [Fintype α] {n : ℕ}
    (q pθ : AutoregressiveModel α n) (w : ℝ) :
    dynamicSteeringModel q pθ (constDynamicWeight α n w) = steeringModel q pθ w := by
  ext i prefixSeq a
  simp

/-- **Dynamic vs. Global Steering Dominance** (Appendix A.4.2 `\label{subsec:dynamic-alpha}`):
optimizing over all bounded context-dependent per-token weights $w_i(x_{<i}) \in [0, 1]$ achieves
infimal cross-entropy at most that of global scalar steering $w \in [0, 1]$. -/
theorem sInf_crossEntropy_dynamicSteeringModel_le_global {α : Type*} [Fintype α]
    {n : ℕ} {pData : (Fin n → α) → ℝ} (hpData : ProbabilityTheory.IsProbDist pData)
    (q pθ : AutoregressiveModel α n) :
    sInf ((fun w : DynamicWeight α n ↦
      crossEntropy pData (dynamicSteeringModel q pθ w).seqProb) ''
        {w | IsBoundedDynamicWeight w}) ≤
      sInf ((fun w : ℝ ↦ crossEntropy pData (steeringModel q pθ w).seqProb) ''
        Set.Icc (0 : ℝ) 1) := by
  have hbdd :
      BddBelow ((fun w : DynamicWeight α n ↦
        crossEntropy pData (dynamicSteeringModel q pθ w).seqProb) ''
          {w | IsBoundedDynamicWeight w}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    exact crossEntropy_nonneg hpData (dynamicSteeringModel q pθ w).isProbDist_seqProb
      (dynamicSteeringModel q pθ w).seqProb_pos
  have hnonempty :
      ((fun w : ℝ ↦ crossEntropy pData (steeringModel q pθ w).seqProb) ''
        Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨crossEntropy pData (steeringModel q pθ 0).seqProb, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hsub :
      ((fun w : ℝ ↦ crossEntropy pData (steeringModel q pθ w).seqProb) '' Set.Icc (0 : ℝ) 1) ⊆
        ((fun w : DynamicWeight α n ↦
          crossEntropy pData (dynamicSteeringModel q pθ w).seqProb) ''
            {w | IsBoundedDynamicWeight w}) := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨constDynamicWeight α n w, isBoundedDynamicWeight_constDynamicWeight hw, ?_⟩
    dsimp only
    rw [dynamicSteeringModel_constDynamicWeight]
  exact csInf_le_csInf hbdd hnonempty hsub

end MultiExpertAndDynamic

/-! ### Arithmetic Coding with Laplace Test-Time Steering & Joint Non-Vacuity -/

section ArithmeticCodingWithSteering

/-- **Arithmetic Coding Interval Width for Two-Expert Steering** (Section 5.4): the width of the
final arithmetic coding interval produced by `steeringModel q pθ w` on sequence $x$ equals its
joint sequence probability `(steeringModel q pθ w).seqProb x`. -/
theorem acWidth_steeringModel_toStepProb {D n : ℕ}
    (q pθ : AutoregressiveModel (Fin D) n) (w : ℝ) (x : Fin n → Fin D) :
    InformationTheory.acWidth (steeringModel q pθ w).toStepProb x n =
      (steeringModel q pθ w).seqProb x :=
  acWidth_toStepProb_eq_seqProb (steeringModel q pθ w) x

/-- **Lossless Unique Decodability for Two-Expert Steering** (Section 5.4): any real code
$\lambda \in [0, 1)$ lying in the arithmetic coding intervals of sequences $x$ and $y$ under
`steeringModel q pθ w` uniquely determines $x = y$. -/
theorem eq_of_mem_acInterval_steeringModel {D n : ℕ}
    (q pθ : AutoregressiveModel (Fin D) n) (w : ℝ) {x y : Fin n → Fin D} {code : ℝ}
    (hx : code ∈ InformationTheory.acInterval (steeringModel q pθ w).toStepProb x)
    (hy : code ∈ InformationTheory.acInterval (steeringModel q pθ w).toStepProb y) :
    x = y :=
  eq_of_mem_acInterval_toStepProb (steeringModel q pθ w) hx hy

/-- **Dyadic Arithmetic Codeword Existence for Two-Expert Steering** (Section 5.4). -/
theorem exists_dyadicVal_mem_acInterval_steeringModel {D n : ℕ}
    (q pθ : AutoregressiveModel (Fin D) n) (w : ℝ) (x : Fin n → Fin D) :
    ∃ v : Fin (arithCodeLen (steeringModel q pθ w) x) → Fin 2,
      InformationTheory.dyadicVal v ∈
        InformationTheory.acInterval (steeringModel q pθ w).toStepProb x :=
  exists_dyadicVal_mem_acInterval_toStepProb (steeringModel q pθ w) x

/-- **Arithmetic Coding Interval Width for Laplace Test-Time Steering** (Section 5.4): the width
of the final arithmetic coding interval produced by `laplaceSteeringModel pθ w` on sequence $x$
equals its joint sequence probability `(laplaceSteeringModel pθ w).seqProb x`. -/
theorem acWidth_laplaceSteeringModel_toStepProb {D n : ℕ} [NeZero D]
    (pθ : AutoregressiveModel (Fin D) n) (w : ℝ) (x : Fin n → Fin D) :
    InformationTheory.acWidth (laplaceSteeringModel pθ w).toStepProb x n =
      (laplaceSteeringModel pθ w).seqProb x :=
  acWidth_steeringModel_toStepProb (laplaceNaiveBayesModel (Fin D) n) pθ w x

/-- **Lossless Unique Decodability for Laplace Test-Time Steering** (Section 5.4): any real code
$\lambda \in [0, 1)$ lying in the arithmetic coding intervals of sequences $x$ and $y$ under
`laplaceSteeringModel pθ w` uniquely determines $x = y$. -/
theorem eq_of_mem_acInterval_laplaceSteeringModel {D n : ℕ} [NeZero D]
    (pθ : AutoregressiveModel (Fin D) n) (w : ℝ) {x y : Fin n → Fin D} {code : ℝ}
    (hx : code ∈ InformationTheory.acInterval (laplaceSteeringModel pθ w).toStepProb x)
    (hy : code ∈ InformationTheory.acInterval (laplaceSteeringModel pθ w).toStepProb y) :
    x = y :=
  eq_of_mem_acInterval_steeringModel (laplaceNaiveBayesModel (Fin D) n) pθ w hx hy

/-- **Dyadic Arithmetic Codeword Existence for Laplace Test-Time Steering** (Section 5.4). -/
theorem exists_dyadicVal_mem_acInterval_laplaceSteeringModel {D n : ℕ} [NeZero D]
    (pθ : AutoregressiveModel (Fin D) n) (w : ℝ) (x : Fin n → Fin D) :
    ∃ v : Fin (arithCodeLen (laplaceSteeringModel pθ w) x) → Fin 2,
      InformationTheory.dyadicVal v ∈
        InformationTheory.acInterval (laplaceSteeringModel pθ w).toStepProb x :=
  exists_dyadicVal_mem_acInterval_steeringModel (laplaceNaiveBayesModel (Fin D) n) pθ w x

/-- **Concrete Intended-Domain Joint Non-Vacuity Theorem**: on the non-degenerate binary alphabet
$\mathrm{Fin}\,2$ ($D = 2$), there exist a pretrained autoregressive model $p_\theta$ and an
out-of-distribution data distribution $p_{\mathrm{data}}$ such that at steering weight
$w = 1/2 \in [0, 1]$, `laplaceSteeringModel pθ (1 / 2)` strictly improves cross-entropy over the
weighted average of `laplaceNaiveBayesModel (Fin 2) 1` and $p_\theta$ (and strictly improves over
each individual expert), while its `InformationTheory.acInterval` coding intervals in $[0, 1)$ are
nonempty, pairwise disjoint, and have exact width `(laplaceSteeringModel pθ (1 / 2)).seqProb x`. -/
theorem exists_laplaceSteeringModel_strict_improvement_and_codingIntervals :
    ∃ (pθ : AutoregressiveModel (Fin 2) 1) (pData : (Fin 1 → Fin 2) → ℝ),
      ProbabilityTheory.IsProbDist pData ∧
      crossEntropy pData (laplaceSteeringModel pθ (1 / 2)).seqProb <
        (1 / 2 : ℝ) * crossEntropy pData (laplaceNaiveBayesModel (Fin 2) 1).seqProb +
          (1 / 2 : ℝ) * crossEntropy pData pθ.seqProb ∧
      crossEntropy pData (laplaceSteeringModel pθ (1 / 2)).seqProb <
        crossEntropy pData (laplaceNaiveBayesModel (Fin 2) 1).seqProb ∧
      crossEntropy pData (laplaceSteeringModel pθ (1 / 2)).seqProb <
        crossEntropy pData pθ.seqProb ∧
      (∀ x : Fin 1 → Fin 2,
        (InformationTheory.acInterval (laplaceSteeringModel pθ (1 / 2)).toStepProb x).Nonempty ∧
        InformationTheory.acInterval (laplaceSteeringModel pθ (1 / 2)).toStepProb x ⊆
          Set.Ico (0 : ℝ) 1 ∧
        InformationTheory.acWidth (laplaceSteeringModel pθ (1 / 2)).toStepProb x 1 =
          (laplaceSteeringModel pθ (1 / 2)).seqProb x) ∧
      (∀ x y : Fin 1 → Fin 2, x ≠ y →
        Disjoint
          (InformationTheory.acInterval (laplaceSteeringModel pθ (1 / 2)).toStepProb x)
          (InformationTheory.acInterval (laplaceSteeringModel pθ (1 / 2)).toStepProb y)) := by
  let pθDist : Fin 2 → ℝ := ![1 / 5, 4 / 5]
  have hpθDist_pos : ∀ a : Fin 2, 0 < pθDist a := fun a ↦ by
    fin_cases a <;> norm_num [pθDist]
  have hpθDist : ProbabilityTheory.IsProbDist pθDist := by
    refine ⟨fun a ↦ (hpθDist_pos a).le, ?_⟩
    simp [Fin.sum_univ_two, pθDist]
    norm_num
  let pθ : AutoregressiveModel (Fin 2) 1 :=
    AutoregressiveModel.ofPosProbDist 1 pθDist hpθDist hpθDist_pos
  have hpθ_cond :
      ∀ (i : Fin 1) (pre : Fin i.val → Fin 2) (a : Fin 2), pθ.condProb i pre a = pθDist a :=
    fun i pre a ↦ AutoregressiveModel.ofPosProbDist_condProb 1 pθDist hpθDist hpθDist_pos i pre a
  let pDataDist : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let pData : (Fin 1 → Fin 2) → ℝ := fun x ↦ pDataDist (x 0)
  have hsum_eq : ∀ f : Fin 2 → ℝ, (∑ x : Fin 1 → Fin 2, f (x 0)) = f 0 + f 1 := by
    intro f
    have heq : (∑ x : Fin 1 → Fin 2, f (x 0)) = ∑ a : Fin 2, f a :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) (fun x ↦ f (x 0)) f (fun _ ↦ rfl)
    rw [heq, Fin.sum_univ_two]
  have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by
    intro a
    fin_cases a <;> simp
  have hpData : ProbabilityTheory.IsProbDist pData := by
    refine ⟨fun x ↦ ?_, ?_⟩
    · rcases hfin2 (x 0) with h | h <;> dsimp [pData] <;> rw [h] <;> norm_num [pDataDist]
    · rw [hsum_eq]
      norm_num [pDataDist]
  have hsqrt4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h45 : (pθDist 1) ^ (1 / 2 : ℝ) = 2 * (1 / 5 : ℝ) ^ (1 / 2 : ℝ) := by
    have hsplit : pθDist 1 = 4 * (1 / 5 : ℝ) := by norm_num [pθDist]
    rw [hsplit, Real.mul_rpow (by norm_num) (by norm_num), hsqrt4]
  have hpart :
      ∀ pre : Fin (0 : Fin 1).val → Fin 2,
        steeringPartition (laplaceNaiveBayesModel (Fin 2) 1) pθ (1 / 2) 0 pre =
          3 * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 5 : ℝ) ^ (1 / 2 : ℝ)) := by
    intro pre
    rw [steeringPartition_def, twoDistPartition_def, Fin.sum_univ_two]
    simp only [laplaceNaiveBayesModel_condProb, laplaceProb_empty_eq_uniformDist,
      uniformFintype_toProbDist_apply, Fintype.card_fin, Nat.cast_ofNat, hpθ_cond]
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have h0 : pθDist 0 = 1 / 5 := by norm_num [pθDist]
    rw [h1, h0, h45]
    ring
  have hseq_steered : (laplaceSteeringModel pθ (1 / 2)).seqProb = pData := by
    ext x
    rw [AutoregressiveModel.seqProb_def, Fin.prod_univ_one]
    rw [laplaceSteeringModel_def, steeringModel_condProb, steeringCondProb_def, hpart]
    simp only [laplaceNaiveBayesModel_condProb, laplaceProb_empty_eq_uniformDist,
      uniformFintype_toProbDist_apply, Fintype.card_fin, Nat.cast_ofNat, hpθ_cond]
    have hc_pos : 0 < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 5 : ℝ) ^ (1 / 2 : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
    have hc_ne : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 5 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := hc_pos.ne'
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1]
    rcases hfin2 (x 0) with h | h
    · have h0 : pθDist 0 = 1 / 5 := by norm_num [pθDist]
      have hp0 : pData x = 1 / 3 := by
        dsimp [pData]
        rw [h]
        norm_num [pDataDist]
      rw [h, h0, hp0]
      field_simp [hc_ne]
    · have hp1 : pData x = 2 / 3 := by
        dsimp [pData]
        rw [h]
        norm_num [pDataDist]
      rw [h, h45, hp1]
      field_simp [hc_ne]
  have hlt_nb :
      crossEntropy pData (laplaceSteeringModel pθ (1 / 2)).seqProb <
        crossEntropy pData (laplaceNaiveBayesModel (Fin 2) 1).seqProb := by
    rw [hseq_steered, ← shannonEntropy_def]
    refine lt_of_le_of_ne
      (shannonEntropy_le_crossEntropy hpData
        (laplaceNaiveBayesModel (Fin 2) 1).isProbDist_seqProb
        (laplaceNaiveBayesModel (Fin 2) 1).seqProb_pos) ?_
    rw [ne_eq, eq_comm,
      crossEntropy_eq_shannonEntropy_iff hpData
        (laplaceNaiveBayesModel (Fin 2) 1).isProbDist_seqProb
        (laplaceNaiveBayesModel (Fin 2) 1).seqProb_pos]
    intro heq
    have hx := congrFun heq (fun _ ↦ 0)
    rw [AutoregressiveModel.seqProb_def, Fin.prod_univ_one] at hx
    simp [pData, pDataDist, laplaceProb_empty_eq_uniformDist] at hx
  have hlt_pθ :
      crossEntropy pData (laplaceSteeringModel pθ (1 / 2)).seqProb <
        crossEntropy pData pθ.seqProb := by
    rw [hseq_steered, ← shannonEntropy_def]
    refine lt_of_le_of_ne
      (shannonEntropy_le_crossEntropy hpData pθ.isProbDist_seqProb pθ.seqProb_pos) ?_
    rw [ne_eq, eq_comm,
      crossEntropy_eq_shannonEntropy_iff hpData pθ.isProbDist_seqProb pθ.seqProb_pos]
    intro heq
    have hx := congrFun heq (fun _ ↦ 0)
    rw [AutoregressiveModel.seqProb_def, Fin.prod_univ_one] at hx
    simp [pData, pDataDist, hpθ_cond, pθDist] at hx
  have hlt_avg :
      crossEntropy pData (laplaceSteeringModel pθ (1 / 2)).seqProb <
        (1 / 2 : ℝ) * crossEntropy pData (laplaceNaiveBayesModel (Fin 2) 1).seqProb +
          (1 / 2 : ℝ) * crossEntropy pData pθ.seqProb := by
    linarith
  refine ⟨pθ, pData, hpData, hlt_avg, hlt_nb, hlt_pθ, ?_, ?_⟩
  · intro x
    exact ⟨nonempty_acInterval_toStepProb (laplaceSteeringModel pθ (1 / 2)) x,
      acInterval_toStepProb_subset_Ico (laplaceSteeringModel pθ (1 / 2)) x,
      acWidth_laplaceSteeringModel_toStepProb pθ (1 / 2) x⟩
  · intro x y hne
    exact acInterval_toStepProb_pairwiseDisjoint (laplaceSteeringModel pθ (1 / 2)) hne

/-- **Multi-Step Non-Vacuity Witness ($n = 2$) for Laplace Naive Bayes Steering**: for length-$2$
binary sequences, the Laplace Naive Bayes expert has genuinely prefix-dependent counts
(`tokenCount (seqPrefix 1 ![0, 0]) 0 = 1`, `q(0 | [0]) = 2/3`), and
`laplaceSteeringModel pθ (1/2)` strictly improves cross-entropy over the weighted expert average
while yielding valid disjoint `InformationTheory.acInterval` coding intervals. -/
theorem exists_laplaceSteeringModel_two_step_strict_improvement :
    ∃ (pθ : AutoregressiveModel (Fin 2) 2) (pData : (Fin 2 → Fin 2) → ℝ),
      ProbabilityTheory.IsProbDist pData ∧
      (laplaceNaiveBayesModel (Fin 2) 2).condProb 1 (seqPrefix 1 ![0, 0]) 0 = 2 / 3 ∧
      crossEntropy pData (laplaceSteeringModel pθ (1 / 2)).seqProb <
        (1 / 2 : ℝ) * crossEntropy pData (laplaceNaiveBayesModel (Fin 2) 2).seqProb +
          (1 / 2 : ℝ) * crossEntropy pData pθ.seqProb ∧
      (∀ x : Fin 2 → Fin 2,
        (InformationTheory.acInterval (laplaceSteeringModel pθ (1 / 2)).toStepProb x).Nonempty ∧
        InformationTheory.acWidth (laplaceSteeringModel pθ (1 / 2)).toStepProb x 2 =
          (laplaceSteeringModel pθ (1 / 2)).seqProb x) := by
  let pθDist : Fin 2 → ℝ := ![1 / 5, 4 / 5]
  have hpθDist_pos : ∀ a : Fin 2, 0 < pθDist a := fun a ↦ by
    fin_cases a <;> norm_num [pθDist]
  have hpθDist : ProbabilityTheory.IsProbDist pθDist := by
    refine ⟨fun a ↦ (hpθDist_pos a).le, ?_⟩
    simp [Fin.sum_univ_two, pθDist]
    norm_num
  let pθ : AutoregressiveModel (Fin 2) 2 :=
    AutoregressiveModel.ofPosProbDist 2 pθDist hpθDist hpθDist_pos
  let x₀ : Fin 2 → Fin 2 := ![0, 0]
  let pData : (Fin 2 → Fin 2) → ℝ := fun x ↦ if x = x₀ then 1 else 0
  have hpData : ProbabilityTheory.IsProbDist pData := by
    refine ⟨fun x ↦ ?_, ?_⟩
    · dsimp [pData]
      split_ifs <;> norm_num
    · simp [pData]
  have hpre_zero : ∀ t : Fin (1 : Fin 2).val, seqPrefix (1 : Fin 2) x₀ t = 0 := by
    intro t
    fin_cases t
    rw [seqPrefix_apply]
    rfl
  have hcount : tokenCount (seqPrefix (1 : Fin 2) x₀) 0 = 1 := by
    rw [tokenCount_def]
    have hfilt :
        Finset.univ.filter (fun k : Fin (1 : Fin 2).val ↦ seqPrefix (1 : Fin 2) x₀ k = 0) =
          Finset.univ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hpre_zero k
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
    rfl
  have hnb_step1 : (laplaceNaiveBayesModel (Fin 2) 2).condProb 1 (seqPrefix 1 x₀) 0 = 2 / 3 := by
    rw [laplaceNaiveBayesModel_condProb, laplaceProb_def, hcount]
    norm_num
  have hne_cond :
      (laplaceNaiveBayesModel (Fin 2) 2).condProb 1 (seqPrefix 1 x₀) ≠
        pθ.condProb 1 (seqPrefix 1 x₀) := by
    intro h
    have h0 := congrFun h 0
    rw [hnb_step1, AutoregressiveModel.ofPosProbDist_condProb] at h0
    norm_num [pθDist] at h0
  have hlt :
      crossEntropy pData (laplaceSteeringModel pθ (1 / 2)).seqProb <
        (1 / 2 : ℝ) * crossEntropy pData (laplaceNaiveBayesModel (Fin 2) 2).seqProb +
          (1 / 2 : ℝ) * crossEntropy pData pθ.seqProb := by
    rw [laplaceSteeringModel_def, steeringModel_eq_wpoeModel]
    have hstrict := crossEntropy_wpoeModel_lt_weighted_sum_of_ne hpData
      ![laplaceNaiveBayesModel (Fin 2) 2, pθ]
      (ProbabilityTheory.isProbDist_binaryPrior (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      (x := x₀) (i := 1) (k₁ := 0) (k₂ := 1)
      (by simp [pData]) (by norm_num [ProbabilityTheory.binaryPrior_zero])
      (by norm_num [ProbabilityTheory.binaryPrior_one]) (by simpa using hne_cond)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ProbabilityTheory.binaryPrior_zero, ProbabilityTheory.binaryPrior_one] at hstrict
    linarith
  refine ⟨pθ, pData, hpData, hnb_step1, hlt, fun x ↦ ?_⟩
  exact ⟨nonempty_acInterval_toStepProb (laplaceSteeringModel pθ (1 / 2)) x,
    acWidth_laplaceSteeringModel_toStepProb pθ (1 / 2) x⟩

end ArithmeticCodingWithSteering

end Papers.arxiv_2511_10660
