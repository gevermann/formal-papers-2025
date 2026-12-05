module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barproda Halder, Pasan Dissanayake,
   Sanghamitra Dutta, "Learning Invariant Graph Representations Through Redundant Information",
   arXiv:2512.06154 (v1), https://arxiv.org/abs/2512.06154v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06154.RIGOptimization
public import PaperLib.InformationTheory.Entropy.GibbsFanoBounds

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# RIG Alternating Optimization Losses, Variational Bounds, and Stabilization Coercivity

Formalization of Section 3.1 (Step 0, Step 1, Step 2, Algorithm 1), Appendix C, and Appendix D.1
of Halder, Dissanayake, and Dutta (`arXiv:2512.06154v1`) under standard Lean axioms.

## Source correspondence (`main.tex`)

- Algorithm 1 (`\label{algo:rig}`, lines 339–361): `RIGPhase`, `rigEpochPhase`, periodicity lemmas.
- Eq. (11) (`\label{eq:step0}`, lines 373–377): `step0CrossEntropyLoss`,
  `shannonEntropyRVReal_sub_condCrossEntropyRVReal_le_mutualInfoRV`,
  `step0_variational_mutualInfo_lower_bound`.
- Eq. (14) (`\label{eq:step1}`, lines 408–425): `alignmentLoss`,
  `ae_eq_of_integral_alignmentLoss_eq_zero`, `step1Loss`, `step1_variational_repS_lower_bound`,
  `two_branch_crossEntropy_rig_lower_bound`, `step1CrossEntropyObjective`.
- Eq. (15) (`\label{eq:step2}`, lines 431–441): `contrastiveLogRatio`,
  `expectedContrastiveLogRatio`, `infoNCELoss`, `step2Loss`, `step2CrossEntropyObjective`.
- Appendix C (`\label{app:objective}`, lines 592–599): `conditionalContrastiveLogRatio`,
  `expectedConditionalContrastiveLogRatio`, `conditionalInfoNCELoss`,
  `conditionalInfoNCE_le_condMutualInfoRVReal` (unconditional finite-$M$ lower bound on
  $I(\hat{G}_c^p; \hat{G}_c^n \mid Y)$ when negatives for label $y_0$ are drawn i.i.d. from
  `(pCond y₀).map Prod.snd`).
- Appendix D.1 (`\label{app:hyperparameter}`, line 655): `step1StabilizedLoss`,
  `tendsto_log_sq_nhdsWithin_zero`, `tendsto_log_sq_atTop`,
  `tendsto_step1StabilizedLoss_nhdsWithin_zero`, `tendsto_step1StabilizedLoss_atTop`.
- Non-vacuity `Bool` witnesses: `exists_bool_step0_and_crossEntropy_rig_witness`,
  `exists_bool_conditionalInfoNCE_witness`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set InformationTheory Filter

namespace Papers.arxiv_2512_06154

/-! ### Section 1: Alignment Loss, Step 1 Loss, and Appendix D.1 Coercivity -/

section AlignmentAndStep1Losses

variable {U V : ℕ}

/-- **Representation alignment loss $\mathcal{L}_c$ (`\label{eq:step1}`, `main.tex` line 425)**:
$\mathcal{L}_c(A, B) = \frac{1}{U V} \sum_{u=1}^U \sum_{v=1}^V (A_{u,v} - B_{u,v})^2$. -/
def alignmentLoss (A B : Fin U → Fin V → ℝ) : ℝ :=
  ((U : ℝ) * (V : ℝ))⁻¹ * ∑ u : Fin U, ∑ v : Fin V, (A u v - B u v) ^ 2

/-- Definitional unfolding of `alignmentLoss`. -/
lemma alignmentLoss_def (A B : Fin U → Fin V → ℝ) : alignmentLoss A B =
    ((U : ℝ) * (V : ℝ))⁻¹ * ∑ u : Fin U, ∑ v : Fin V, (A u v - B u v) ^ 2 := by rfl

/-- The representation alignment loss $\mathcal{L}_c(A, B)$ is always nonnegative. -/
theorem alignmentLoss_nonneg (A B : Fin U → Fin V → ℝ) : 0 ≤ alignmentLoss A B :=
  mul_nonneg (inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg U) (Nat.cast_nonneg V)))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Symmetry of the representation alignment loss: $\mathcal{L}_c(A, B) = \mathcal{L}_c(B, A)$. -/
theorem alignmentLoss_comm (A B : Fin U → Fin V → ℝ) : alignmentLoss A B = alignmentLoss B A := by
  rw [alignmentLoss_def, alignmentLoss_def]; congr 1
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

/-- The representation alignment loss of any representation with itself vanishes. -/
@[simp, grind =] theorem alignmentLoss_self (A : Fin U → Fin V → ℝ) : alignmentLoss A A = 0 := by
  simp [alignmentLoss_def]

/-- For $U, V > 0$, $\mathcal{L}_c(A, B) = 0 \iff A = B$, enforcing the Step 1 equality constraint
$f_{\theta_s}(\hat{G}_s) = f_{\theta_c}(\hat{G}_c)$ of Eq. (13). -/
theorem alignmentLoss_eq_zero_iff [NeZero U] [NeZero V] (A B : Fin U → Fin V → ℝ) :
    alignmentLoss A B = 0 ↔ A = B := by
  have hinv : ((U : ℝ) * (V : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_pos (Nat.cast_pos.2 (NeZero.pos U)) (Nat.cast_pos.2 (NeZero.pos V))).ne'
  rw [alignmentLoss_def, mul_eq_zero, or_iff_right hinv,
    Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ sq_nonneg _)]
  simp_rw [Finset.mem_univ, true_implies,
    Finset.sum_eq_zero_iff_of_nonneg (fun v _ ↦ sq_nonneg _), Finset.mem_univ, true_implies,
    sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ funext fun u ↦ funext fun v ↦ h u v, fun h u v ↦ by rw [h]⟩

/-- When the expected Step 1 alignment loss vanishes for $U, V > 0$, the two branch encodings agree
$P$-almost everywhere: $f_{\theta_c}(\hat{G}_c) = f_{\theta_s}(\hat{G}_s)$ $P$-a.e. -/
theorem ae_eq_of_integral_alignmentLoss_eq_zero
    {Ω GC GS : Type*} [MeasurableSpace Ω] {U V : ℕ} (hU : 0 < U) (hV : 0 < V)
    {P : Measure Ω} {gHatC : Ω → GC} {gHatS : Ω → GS}
    {fThetaC : GC → Fin U → Fin V → ℝ} {fThetaS : GS → Fin U → Fin V → ℝ}
    (hInt : Integrable (fun ω ↦ alignmentLoss (fThetaC (gHatC ω)) (fThetaS (gHatS ω))) P)
    (hZero : ∫ ω, alignmentLoss (fThetaC (gHatC ω)) (fThetaS (gHatS ω)) ∂P = 0) :
    ∀ᵐ ω ∂P, fThetaC (gHatC ω) = fThetaS (gHatS ω) := by
  have : NeZero U := ⟨hU.ne'⟩; have : NeZero V := ⟨hV.ne'⟩
  filter_upwards [(MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ alignmentLoss_nonneg _ _) hInt).1 hZero] with ω hω
  exact (alignmentLoss_eq_zero_iff _ _).1 hω

/-- **Step 1 redundancy-estimation loss $\mathcal{L}_r$ (Eq. 14 `\label{eq:step1}`)**:
$\mathcal{L}_r = \mathcal{L}_{\mathrm{CE}}(Y, \hat{Y}_s) +
\lambda_1\,\mathcal{L}_c(f_{\theta_s}(\hat{G}_s), f_{\theta_c}(\hat{G}_c))$. -/
def step1Loss (ceLossS lambda1 alignLoss : ℝ) : ℝ := ceLossS + lambda1 * alignLoss

/-- Definitional unfolding of `step1Loss`. -/
lemma step1Loss_def (ceLossS lambda1 alignLoss : ℝ) :
    step1Loss ceLossS lambda1 alignLoss = ceLossS + lambda1 * alignLoss := by rfl

/-- Nonnegativity of `step1Loss` for nonnegative loss terms and hyperparameter $\lambda_1 \ge 0$. -/
theorem step1Loss_nonneg {ceLossS lambda1 alignLoss : ℝ}
    (hce : 0 ≤ ceLossS) (hlam : 0 ≤ lambda1) (halign : 0 ≤ alignLoss) :
    0 ≤ step1Loss ceLossS lambda1 alignLoss := add_nonneg hce (mul_nonneg hlam halign)

/-- **Log-stabilized Step 1 loss (Appendix D.1 `\label{app:hyperparameter}`, `main.tex` line 655)**:
$\mathcal{L}_{r,\mathrm{stab}}(\mu) = \mathcal{L}_{\mathrm{CE}}(Y, \hat{Y}_s) +
\mu\,\mathcal{L}_c(f_{\theta_s}(\hat{G}_s), f_{\theta_c}(\hat{G}_c)) + \lambda_1 (\log \mu)^2$. -/
def step1StabilizedLoss (ceLossS mu alignLoss lambda1 : ℝ) : ℝ :=
  ceLossS + mu * alignLoss + lambda1 * (Real.log mu) ^ 2

/-- Definitional unfolding of `step1StabilizedLoss`. -/
lemma step1StabilizedLoss_def (ceLossS mu alignLoss lambda1 : ℝ) :
    step1StabilizedLoss ceLossS mu alignLoss lambda1 =
      ceLossS + mu * alignLoss + lambda1 * (Real.log mu) ^ 2 := by rfl

/-- The logarithmic stabilization penalty $(\log \mu)^2$ is always nonnegative. -/
theorem log_sq_nonneg (mu : ℝ) : 0 ≤ (Real.log mu) ^ 2 := sq_nonneg (Real.log mu)

/-- For $\mu > 0$, $(\log \mu)^2 = 0 \iff \mu = 1$. -/
theorem log_sq_eq_zero_iff {mu : ℝ} (hmu : 0 < mu) : (Real.log mu) ^ 2 = 0 ↔ mu = 1 := by
  rw [sq_eq_zero_iff, Real.log_eq_zero]
  exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> linarith, fun h ↦ Or.inr (Or.inl h)⟩

/-- At $\mu = 1$, `step1StabilizedLoss` reduces to `ceLossS + alignLoss`. -/
@[simp, grind =] theorem step1StabilizedLoss_one (ceLossS alignLoss lambda1 : ℝ) :
    step1StabilizedLoss ceLossS 1 alignLoss lambda1 = ceLossS + alignLoss := by
  simp [step1StabilizedLoss_def]

/-- Nonnegativity of `step1StabilizedLoss` for $\mathcal{L}_{\mathrm{CE}} \ge 0$, $\mu > 0$,
$\mathcal{L}_c \ge 0$, and $\lambda_1 > 0$. -/
theorem step1StabilizedLoss_nonneg {ceLossS mu alignLoss lambda1 : ℝ}
    (hce : 0 ≤ ceLossS) (hmu : 0 < mu) (halign : 0 ≤ alignLoss) (hlam : 0 < lambda1) :
    0 ≤ step1StabilizedLoss ceLossS mu alignLoss lambda1 :=
  add_nonneg (add_nonneg hce (mul_nonneg hmu.le halign)) (mul_nonneg hlam.le (sq_nonneg _))

/-- Vanishing characterization of `step1StabilizedLoss` when $\mathcal{L}_{\mathrm{CE}} \ge 0$,
$\mu > 0$, $\mathcal{L}_c \ge 0$, and $\lambda_1 > 0$. -/
theorem step1StabilizedLoss_eq_zero_iff {ceLossS mu alignLoss lambda1 : ℝ}
    (hce : 0 ≤ ceLossS) (hmu : 0 < mu) (halign : 0 ≤ alignLoss) (hlam : 0 < lambda1) :
    step1StabilizedLoss ceLossS mu alignLoss lambda1 = 0 ↔
      ceLossS = 0 ∧ alignLoss = 0 ∧ mu = 1 := by
  rw [step1StabilizedLoss_def]
  have h1 := mul_nonneg hmu.le halign; have h2 := mul_nonneg hlam.le (sq_nonneg (Real.log mu))
  refine ⟨fun h0 ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; simp⟩
  exact ⟨by linarith, (mul_eq_zero.1 (by linarith)).resolve_left hmu.ne',
    (log_sq_eq_zero_iff hmu).1 ((mul_eq_zero.1 (by linarith)).resolve_left hlam.ne')⟩

/-- **Appendix D.1 penalty divergence as $\mu \to 0^+$ (`\label{app:hyperparameter}`,
`main.tex` line 655)**: $(\log \mu)^2 \to +\infty$ as $\mu \to 0^+$. -/
theorem tendsto_log_sq_nhdsWithin_zero :
    Tendsto (fun mu : ℝ ↦ (Real.log mu) ^ 2) (𝓝[>] 0) atTop := by
  rw [Filter.tendsto_atTop]; intro b
  let r : ℝ := Real.sqrt (max b 0); have hr : 0 ≤ r := Real.sqrt_nonneg _
  filter_upwards [Real.tendsto_log_nhdsGT_zero (Filter.eventually_le_atBot (-r))] with mu hmu
  change Real.log mu ≤ -r at hmu
  have hsq : r ^ 2 ≤ (-Real.log mu) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  rw [Real.sq_sqrt (le_max_right b 0), neg_sq] at hsq
  exact (le_max_left b 0).trans hsq

/-- **Appendix D.1 penalty divergence as $\mu \to +\infty$ (`\label{app:hyperparameter}`,
`main.tex` line 655)**: $(\log \mu)^2 \to +\infty$ as $\mu \to +\infty$. -/
theorem tendsto_log_sq_atTop :
    Tendsto (fun mu : ℝ ↦ (Real.log mu) ^ 2) atTop atTop := by
  rw [Filter.tendsto_atTop]; intro b
  let r : ℝ := Real.sqrt (max b 0); have hr : 0 ≤ r := Real.sqrt_nonneg _
  filter_upwards [Real.tendsto_log_atTop (Filter.eventually_ge_atTop r)] with mu hmu
  change r ≤ Real.log mu at hmu
  have hsq : r ^ 2 ≤ (Real.log mu) ^ 2 := sq_le_sq' (by linarith) hmu
  rw [Real.sq_sqrt (le_max_right b 0)] at hsq
  exact (le_max_left b 0).trans hsq

/-- **Appendix D.1 coercivity as $\mu \to 0^+$ (`\label{app:hyperparameter}`, `main.tex` line
655)**: `step1StabilizedLoss` diverges to $+\infty$ as $\mu \to 0^+$. -/
theorem tendsto_step1StabilizedLoss_nhdsWithin_zero {ceLossS alignLoss lambda1 : ℝ}
    (hce : 0 ≤ ceLossS) (halign : 0 ≤ alignLoss) (hlam : 0 < lambda1) :
    Tendsto (fun mu : ℝ ↦ step1StabilizedLoss ceLossS mu alignLoss lambda1) (𝓝[>] 0) atTop := by
  rw [Filter.tendsto_atTop]; intro b
  filter_upwards [self_mem_nhdsWithin,
    tendsto_log_sq_nhdsWithin_zero (Filter.eventually_ge_atTop (b / lambda1))]
    with mu hmu_pos hlog
  change b / lambda1 ≤ (Real.log mu) ^ 2 at hlog
  have h1 := (div_le_iff₀' hlam).1 hlog; have h2 := mul_nonneg (Set.mem_Ioi.1 hmu_pos).le halign
  rw [step1StabilizedLoss_def]; linarith

/-- **Appendix D.1 coercivity as $\mu \to +\infty$ (`\label{app:hyperparameter}`, `main.tex` line
655)**: `step1StabilizedLoss` diverges to $+\infty$ as $\mu \to +\infty$. -/
theorem tendsto_step1StabilizedLoss_atTop {ceLossS alignLoss lambda1 : ℝ}
    (hce : 0 ≤ ceLossS) (halign : 0 ≤ alignLoss) (hlam : 0 < lambda1) :
    Tendsto (fun mu : ℝ ↦ step1StabilizedLoss ceLossS mu alignLoss lambda1) atTop atTop := by
  rw [Filter.tendsto_atTop]; intro b
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    tendsto_log_sq_atTop (Filter.eventually_ge_atTop (b / lambda1))] with mu hmu_pos hlog
  change b / lambda1 ≤ (Real.log mu) ^ 2 at hlog
  have h1 := (div_le_iff₀' hlam).1 hlog; have h2 := mul_nonneg hmu_pos.le halign
  rw [step1StabilizedLoss_def]; linarith

end AlignmentAndStep1Losses

/-! ### Section 2: InfoNCE Contrastive Losses, Step 2 Loss, and Conditional InfoNCE Bound -/

section ContrastiveAndStep2Losses

variable {Ξ R : Type*} {M : ℕ}

/-- **InfoNCE contrastive log-ratio integrand (Appendix C `\label{app:objective}`, lines 592–597)**:
$\ell_{\mathrm{cont}}(s_{\mathrm{pos}}, s_{\mathrm{neg}}) =
\log \frac{e^{s_{\mathrm{pos}}}}{e^{s_{\mathrm{pos}}} + \sum_{i=1}^M e^{s_{\mathrm{neg}, i}}}$. -/
def contrastiveLogRatio (simPos : ℝ) (simNeg : Fin M → ℝ) : ℝ :=
  Real.log (Real.exp simPos / (Real.exp simPos + ∑ i : Fin M, Real.exp (simNeg i)))

/-- Definitional unfolding of `contrastiveLogRatio`. -/
lemma contrastiveLogRatio_def (simPos : ℝ) (simNeg : Fin M → ℝ) :
    contrastiveLogRatio simPos simNeg =
      Real.log (Real.exp simPos / (Real.exp simPos + ∑ i : Fin M, Real.exp (simNeg i))) := by rfl

private lemma sum_exp_nonneg (simNeg : Fin M → ℝ) : 0 ≤ ∑ i : Fin M, Real.exp (simNeg i) :=
  Finset.sum_nonneg fun i _ ↦ (Real.exp_pos (simNeg i)).le

private lemma sum_exp_pos [NeZero M] (simNeg : Fin M → ℝ) :
    0 < ∑ i : Fin M, Real.exp (simNeg i) :=
  Finset.sum_pos (fun i _ ↦ Real.exp_pos (simNeg i)) Finset.univ_nonempty

private lemma exp_add_sum_exp_pos (simPos : ℝ) (simNeg : Fin M → ℝ) :
    0 < Real.exp simPos + ∑ i : Fin M, Real.exp (simNeg i) :=
  add_pos_of_pos_of_nonneg (Real.exp_pos simPos) (sum_exp_nonneg simNeg)

/-- The InfoNCE contrastive log-ratio is always nonpositive ($\ell_{\mathrm{cont}} \le 0$). -/
theorem contrastiveLogRatio_le_zero (simPos : ℝ) (simNeg : Fin M → ℝ) :
    contrastiveLogRatio simPos simNeg ≤ 0 := by
  rw [contrastiveLogRatio_def]; have hden := exp_add_sum_exp_pos simPos simNeg
  refine Real.log_nonpos (div_nonneg (Real.exp_pos simPos).le hden.le) ?_
  rw [div_le_one hden]; linarith [sum_exp_nonneg simNeg]

/-- Log-sum-exp decomposition of the InfoNCE contrastive log-ratio. -/
theorem contrastiveLogRatio_eq_sub_log (simPos : ℝ) (simNeg : Fin M → ℝ) :
    contrastiveLogRatio simPos simNeg =
      simPos - Real.log (Real.exp simPos + ∑ i : Fin M, Real.exp (simNeg i)) := by
  rw [contrastiveLogRatio_def,
    Real.log_div (Real.exp_ne_zero simPos) (exp_add_sum_exp_pos simPos simNeg).ne', Real.log_exp]

/-- When all similarities equal $s \in \mathbb{R}$,
$\ell_{\mathrm{cont}}(s, (s, \dots, s)) = -\log(1 + M)$. -/
theorem contrastiveLogRatio_const (s : ℝ) (M : ℕ) :
    contrastiveLogRatio s (fun _ : Fin M ↦ s) = -Real.log (1 + (M : ℝ)) := by
  rw [contrastiveLogRatio_def, show (∑ _ : Fin M, Real.exp s) = (M : ℝ) * Real.exp s by
    simp [Finset.sum_const, nsmul_eq_mul]]
  have h1 := Real.exp_ne_zero s; have h2 : (1 : ℝ) + (M : ℝ) ≠ 0 := by positivity
  rw [show Real.exp s / (Real.exp s + (M : ℝ) * Real.exp s) = (1 + (M : ℝ))⁻¹ by field_simp,
    Real.log_inv]

/-- Monotonicity of `contrastiveLogRatio` in `simPos` for fixed negative similarities. -/
theorem contrastiveLogRatio_mono_left (simNeg : Fin M → ℝ) :
    Monotone (fun simPos ↦ contrastiveLogRatio simPos simNeg) := by
  intro x y hxy; dsimp only; rw [contrastiveLogRatio_def, contrastiveLogRatio_def]
  have hx := exp_add_sum_exp_pos x simNeg; have hy := exp_add_sum_exp_pos y simNeg
  have hS := sum_exp_nonneg simNeg; have hexp : Real.exp x ≤ Real.exp y := Real.exp_le_exp.2 hxy
  refine Real.log_le_log (div_pos (Real.exp_pos x) hx) ((div_le_div_iff₀ hx hy).2 (by nlinarith))

/-- Strict monotonicity of `contrastiveLogRatio` in `simPos` when $M > 0$. -/
theorem contrastiveLogRatio_strictMono_left [NeZero M] (simNeg : Fin M → ℝ) :
    StrictMono (fun simPos ↦ contrastiveLogRatio simPos simNeg) := by
  intro x y hxy; dsimp only; rw [contrastiveLogRatio_def, contrastiveLogRatio_def]
  have hx := exp_add_sum_exp_pos x simNeg; have hy := exp_add_sum_exp_pos y simNeg
  have hS := sum_exp_pos simNeg; have hexp : Real.exp x < Real.exp y := Real.exp_lt_exp.2 hxy
  refine Real.log_lt_log (div_pos (Real.exp_pos x) hx) ((div_lt_div_iff₀ hx hy).2 (by nlinarith))

/-- **Expected InfoNCE contrastive log-ratio (Appendix C `\label{app:objective}`, lines 592–597)**:
$$\mathbb{E}_Q \left[ \log \frac{e^{\Phi(f_{\mathrm{pos}}, f_{\mathrm{neg}})}}
{e^{\Phi(f_{\mathrm{pos}}, f_{\mathrm{neg}})} +
\sum_{i=1}^M e^{\Phi(f_{\mathrm{anchor}}, f_{\mathrm{neg}, i})}} \right].$$ -/
def expectedContrastiveLogRatio [MeasurableSpace Ξ] (Q : Measure Ξ) (phi : R → R → ℝ)
    (fPos fNeg fAnchor : Ξ → R) (fNegs : Ξ → Fin M → R) : ℝ :=
  ∫ q, contrastiveLogRatio (phi (fPos q) (fNeg q)) (fun i ↦ phi (fAnchor q) (fNegs q i)) ∂Q

/-- Definitional unfolding of `expectedContrastiveLogRatio`. -/
lemma expectedContrastiveLogRatio_def [MeasurableSpace Ξ] (Q : Measure Ξ) (phi : R → R → ℝ)
    (fPos fNeg fAnchor : Ξ → R) (fNegs : Ξ → Fin M → R) :
    expectedContrastiveLogRatio Q phi fPos fNeg fAnchor fNegs =
      ∫ q, contrastiveLogRatio (phi (fPos q) (fNeg q))
        (fun i ↦ phi (fAnchor q) (fNegs q i)) ∂Q := by rfl

/-- **Expected InfoNCE contrastive loss (Appendix C `\label{app:objective}` and Eq. 15
`\label{eq:step2}`)**: $\mathcal{L}_{\mathrm{cont}} = -\mathbb{E}_Q[\ell_{\mathrm{cont}}]$. -/
def infoNCELoss [MeasurableSpace Ξ] (Q : Measure Ξ) (phi : R → R → ℝ)
    (fPos fNeg fAnchor : Ξ → R) (fNegs : Ξ → Fin M → R) : ℝ :=
  -expectedContrastiveLogRatio Q phi fPos fNeg fAnchor fNegs

/-- Definitional unfolding of `infoNCELoss`. -/
lemma infoNCELoss_def [MeasurableSpace Ξ] (Q : Measure Ξ) (phi : R → R → ℝ)
    (fPos fNeg fAnchor : Ξ → R) (fNegs : Ξ → Fin M → R) :
    infoNCELoss Q phi fPos fNeg fAnchor fNegs =
      -expectedContrastiveLogRatio Q phi fPos fNeg fAnchor fNegs := by rfl

/-- Exact duality between `expectedContrastiveLogRatio` and `infoNCELoss`. -/
theorem expectedContrastiveLogRatio_eq_neg_infoNCELoss [MeasurableSpace Ξ] (Q : Measure Ξ)
    (phi : R → R → ℝ) (fPos fNeg fAnchor : Ξ → R) (fNegs : Ξ → Fin M → R) :
    expectedContrastiveLogRatio Q phi fPos fNeg fAnchor fNegs =
      -infoNCELoss Q phi fPos fNeg fAnchor fNegs := by rw [infoNCELoss_def, neg_neg]

/-- Integral representation of `infoNCELoss`. -/
theorem infoNCELoss_eq_integral_neg [MeasurableSpace Ξ] (Q : Measure Ξ) (phi : R → R → ℝ)
    (fPos fNeg fAnchor : Ξ → R) (fNegs : Ξ → Fin M → R) :
    infoNCELoss Q phi fPos fNeg fAnchor fNegs =
      ∫ q, -contrastiveLogRatio (phi (fPos q) (fNeg q))
        (fun i ↦ phi (fAnchor q) (fNegs q i)) ∂Q := by
  rw [infoNCELoss_def, expectedContrastiveLogRatio_def, integral_neg]

/-- The expected InfoNCE contrastive log-ratio is unconditionally nonpositive. -/
theorem expectedContrastiveLogRatio_le_zero [MeasurableSpace Ξ] (Q : Measure Ξ)
    (phi : R → R → ℝ) (fPos fNeg fAnchor : Ξ → R) (fNegs : Ξ → Fin M → R) :
    expectedContrastiveLogRatio Q phi fPos fNeg fAnchor fNegs ≤ 0 := by
  rw [expectedContrastiveLogRatio_def]
  exact integral_nonpos fun q ↦ contrastiveLogRatio_le_zero _ _

/-- The InfoNCE contrastive loss `infoNCELoss` is unconditionally nonnegative. -/
theorem infoNCELoss_nonneg [MeasurableSpace Ξ] (Q : Measure Ξ) (phi : R → R → ℝ)
    (fPos fNeg fAnchor : Ξ → R) (fNegs : Ξ → Fin M → R) :
    0 ≤ infoNCELoss Q phi fPos fNeg fAnchor fNegs := by
  rw [infoNCELoss_def, neg_nonneg]
  exact expectedContrastiveLogRatio_le_zero Q phi fPos fNeg fAnchor fNegs

/-- Monotonicity of `expectedContrastiveLogRatio` in the positive-pair similarity. -/
theorem expectedContrastiveLogRatio_mono_left [MeasurableSpace Ξ] {Q : Measure Ξ}
    (phi : R → R → ℝ) {fPos₁ fPos₂ fNeg fAnchor : Ξ → R} {fNegs : Ξ → Fin M → R}
    (hInt₁ : Integrable
      (fun q ↦ contrastiveLogRatio (phi (fPos₁ q) (fNeg q)) (fun i ↦ phi (fAnchor q) (fNegs q i)))
      Q)
    (hInt₂ : Integrable
      (fun q ↦ contrastiveLogRatio (phi (fPos₂ q) (fNeg q)) (fun i ↦ phi (fAnchor q) (fNegs q i)))
      Q)
    (hle : ∀ᵐ q ∂Q, phi (fPos₁ q) (fNeg q) ≤ phi (fPos₂ q) (fNeg q)) :
    expectedContrastiveLogRatio Q phi fPos₁ fNeg fAnchor fNegs ≤
      expectedContrastiveLogRatio Q phi fPos₂ fNeg fAnchor fNegs := by
  rw [expectedContrastiveLogRatio_def, expectedContrastiveLogRatio_def]
  exact integral_mono_ae hInt₁ hInt₂ (hle.mono fun _ hq ↦ contrastiveLogRatio_mono_left _ hq)

/-- Antitonicity of `infoNCELoss` in the positive-pair similarity. -/
theorem infoNCELoss_antitone_left [MeasurableSpace Ξ] {Q : Measure Ξ}
    (phi : R → R → ℝ) {fPos₁ fPos₂ fNeg fAnchor : Ξ → R} {fNegs : Ξ → Fin M → R}
    (hInt₁ : Integrable
      (fun q ↦ contrastiveLogRatio (phi (fPos₁ q) (fNeg q)) (fun i ↦ phi (fAnchor q) (fNegs q i)))
      Q)
    (hInt₂ : Integrable
      (fun q ↦ contrastiveLogRatio (phi (fPos₂ q) (fNeg q)) (fun i ↦ phi (fAnchor q) (fNegs q i)))
      Q)
    (hle : ∀ᵐ q ∂Q, phi (fPos₁ q) (fNeg q) ≤ phi (fPos₂ q) (fNeg q)) :
    infoNCELoss Q phi fPos₂ fNeg fAnchor fNegs ≤
      infoNCELoss Q phi fPos₁ fNeg fAnchor fNegs := by
  rw [infoNCELoss_def, infoNCELoss_def, neg_le_neg_iff]
  exact expectedContrastiveLogRatio_mono_left phi hInt₁ hInt₂ hle

/-- Under a probability measure, constant similarity scores $s$ yield
`expectedContrastiveLogRatio = -Real.log (1 + M)` and `infoNCELoss = Real.log (1 + M)`. -/
theorem expectedContrastiveLogRatio_const [MeasurableSpace Ξ] (Q : Measure Ξ)
    [IsProbabilityMeasure Q] (phi : R → R → ℝ)
    {fPos fNeg fAnchor : Ξ → R} {fNegs : Ξ → Fin M → R} {s : ℝ}
    (hPos : ∀ q, phi (fPos q) (fNeg q) = s) (hNegs : ∀ q i, phi (fAnchor q) (fNegs q i) = s) :
    expectedContrastiveLogRatio Q phi fPos fNeg fAnchor fNegs = -Real.log (1 + (M : ℝ)) ∧
      infoNCELoss Q phi fPos fNeg fAnchor fNegs = Real.log (1 + (M : ℝ)) := by
  have hexp : expectedContrastiveLogRatio Q phi fPos fNeg fAnchor fNegs =
      -Real.log (1 + (M : ℝ)) := by
    rw [expectedContrastiveLogRatio_def, show (fun q ↦ contrastiveLogRatio (phi (fPos q) (fNeg q))
        (fun i ↦ phi (fAnchor q) (fNegs q i))) = fun _ ↦ -Real.log (1 + (M : ℝ)) from funext
      fun q ↦ by rw [hPos q, show (fun i ↦ phi (fAnchor q) (fNegs q i)) = fun _ ↦ s from
        funext (hNegs q), contrastiveLogRatio_const], integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  exact ⟨hexp, by rw [infoNCELoss_def, hexp, neg_neg]⟩

/-- **Step 2 composite optimization loss $\mathcal{L}$ (Eq. 15 `\label{eq:step2}`)**:
$\mathcal{L}(\beta, \eta_c, \phi_c) = \mathcal{L}_{\mathrm{CE}}(Y, \hat{Y}_c) +
\lambda_2\,\mathcal{L}_{\mathrm{CE}}(Y, \hat{Y}_s) +
\lambda_3\,\mathcal{L}_{\mathrm{cont}}(\hat{G}_c^p, \hat{G}_c^n)$. -/
def step2Loss (ceLossC ceLossS contLoss lambda2 lambda3 : ℝ) : ℝ :=
  ceLossC + lambda2 * ceLossS + lambda3 * contLoss

/-- Definitional unfolding of `step2Loss`. -/
lemma step2Loss_def (ceLossC ceLossS contLoss lambda2 lambda3 : ℝ) :
    step2Loss ceLossC ceLossS contLoss lambda2 lambda3 =
      ceLossC + lambda2 * ceLossS + lambda3 * contLoss := by rfl

/-- Nonnegativity of `step2Loss`. -/
theorem step2Loss_nonneg {ceLossC ceLossS contLoss lambda2 lambda3 : ℝ}
    (hceC : 0 ≤ ceLossC) (hceS : 0 ≤ ceLossS) (hcont : 0 ≤ contLoss)
    (hlam2 : 0 ≤ lambda2) (hlam3 : 0 ≤ lambda3) :
    0 ≤ step2Loss ceLossC ceLossS contLoss lambda2 lambda3 :=
  add_nonneg (add_nonneg hceC (mul_nonneg hlam2 hceS)) (mul_nonneg hlam3 hcont)

/-- Nonnegativity of Eq. (15) instantiated with `infoNCELoss`. -/
theorem step2Loss_infoNCELoss_nonneg [MeasurableSpace Ξ] (Q : Measure Ξ) (phi : R → R → ℝ)
    (fPos fNeg fAnchor : Ξ → R) (fNegs : Ξ → Fin M → R)
    {ceLossC ceLossS lambda2 lambda3 : ℝ}
    (hceC : 0 ≤ ceLossC) (hceS : 0 ≤ ceLossS) (hlam2 : 0 ≤ lambda2) (hlam3 : 0 ≤ lambda3) :
    0 ≤ step2Loss ceLossC ceLossS (infoNCELoss Q phi fPos fNeg fAnchor fNegs) lambda2 lambda3 :=
  step2Loss_nonneg hceC hceS (infoNCELoss_nonneg Q phi fPos fNeg fAnchor fNegs) hlam2 hlam3

/-- Higher expected contrastive log-ratio produces a smaller Eq. (15) Step 2 loss for
$\lambda_3 \ge 0$. -/
theorem step2Loss_infoNCELoss_le_of_expectedContrastiveLogRatio_le [MeasurableSpace Ξ]
    {Q₁ Q₂ : Measure Ξ} {phi : R → R → ℝ}
    {fPos₁ fPos₂ fNeg₁ fNeg₂ fAnchor₁ fAnchor₂ : Ξ → R} {fNegs₁ fNegs₂ : Ξ → Fin M → R}
    {ceLossC ceLossS lambda2 lambda3 : ℝ} (hlam3 : 0 ≤ lambda3)
    (hge : expectedContrastiveLogRatio Q₁ phi fPos₁ fNeg₁ fAnchor₁ fNegs₁ ≤
      expectedContrastiveLogRatio Q₂ phi fPos₂ fNeg₂ fAnchor₂ fNegs₂) :
    step2Loss ceLossC ceLossS (infoNCELoss Q₂ phi fPos₂ fNeg₂ fAnchor₂ fNegs₂) lambda2 lambda3 ≤
      step2Loss ceLossC ceLossS (infoNCELoss Q₁ phi fPos₁ fNeg₁ fAnchor₁ fNegs₁)
        lambda2 lambda3 := by
  rw [step2Loss_def, step2Loss_def, infoNCELoss_def, infoNCELoss_def]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (neg_le_neg hge) hlam3) _

section ConditionalInfoNCE

variable {Ω Y Z : Type*}

/-- Pointwise conditional InfoNCE contrastive log-ratio for anchor-positive pair `(gPos, gNeg)`
and $M$ negative samples `gNegs : Fin M → Z` under representation `rep : Z → R` and critic
`phi : R → R → ℝ` (Appendix C `\label{app:objective}`, `main.tex:592-597`). -/
def conditionalContrastiveLogRatio (phi : R → R → ℝ) (rep : Z → R)
    (gPos gNeg : Z) (gNegs : Fin M → Z) : ℝ :=
  contrastiveLogRatio (phi (rep gPos) (rep gNeg)) (fun i ↦ phi (rep gPos) (rep (gNegs i)))

/-- Definitional unfolding of `conditionalContrastiveLogRatio`. -/
lemma conditionalContrastiveLogRatio_def (phi : R → R → ℝ) (rep : Z → R)
    (gPos gNeg : Z) (gNegs : Fin M → Z) :
    conditionalContrastiveLogRatio phi rep gPos gNeg gNegs =
      contrastiveLogRatio (phi (rep gPos) (rep gNeg))
        (fun i ↦ phi (rep gPos) (rep (gNegs i))) := by rfl

/-- The pointwise conditional InfoNCE contrastive log-ratio is always nonpositive. -/
theorem conditionalContrastiveLogRatio_le_zero (phi : R → R → ℝ) (rep : Z → R)
    (gPos gNeg : Z) (gNegs : Fin M → Z) :
    conditionalContrastiveLogRatio phi rep gPos gNeg gNegs ≤ 0 := contrastiveLogRatio_le_zero _ _

/-- **Expected conditional InfoNCE contrastive log-ratio (Appendix C `\label{app:objective}`,
`main.tex:592-597`)**: averages `conditionalContrastiveLogRatio` over $Y \sim p_Y$,
$(G^p, G^n) \sim p_{\mathrm{cond}}(Y)$, and $M$ i.i.d. negatives from $p_{\mathrm{cond}}(Y)_2$. -/
def expectedConditionalContrastiveLogRatio [Fintype Y] [Fintype Z]
    (pY : PMF Y) (pCond : Y → PMF (Z × Z)) (phi : R → R → ℝ) (rep : Z → R) (M : ℕ) : ℝ :=
  ∑ y₀ : Y, (pY y₀).toReal * ∑ gp : Z × Z, (pCond y₀ gp).toReal *
    ∑ gNegs : Fin M → Z, (∏ i : Fin M, ((pCond y₀).map Prod.snd (gNegs i)).toReal) *
      conditionalContrastiveLogRatio phi rep gp.1 gp.2 gNegs

/-- Definitional unfolding of `expectedConditionalContrastiveLogRatio`. -/
lemma expectedConditionalContrastiveLogRatio_def [Fintype Y] [Fintype Z]
    (pY : PMF Y) (pCond : Y → PMF (Z × Z)) (phi : R → R → ℝ) (rep : Z → R) (M : ℕ) :
    expectedConditionalContrastiveLogRatio pY pCond phi rep M =
      ∑ y₀ : Y, (pY y₀).toReal * ∑ gp : Z × Z, (pCond y₀ gp).toReal *
        ∑ gNegs : Fin M → Z, (∏ i : Fin M, ((pCond y₀).map Prod.snd (gNegs i)).toReal) *
          conditionalContrastiveLogRatio phi rep gp.1 gp.2 gNegs := by rfl

/-- The expected conditional InfoNCE contrastive log-ratio is always nonpositive. -/
theorem expectedConditionalContrastiveLogRatio_le_zero [Fintype Y] [Fintype Z]
    (pY : PMF Y) (pCond : Y → PMF (Z × Z)) (phi : R → R → ℝ) (rep : Z → R) (M : ℕ) :
    expectedConditionalContrastiveLogRatio pY pCond phi rep M ≤ 0 := by
  rw [expectedConditionalContrastiveLogRatio_def]
  exact Finset.sum_nonpos fun _ _ ↦ mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg <|
    Finset.sum_nonpos fun _ _ ↦ mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg <|
    Finset.sum_nonpos fun _ _ ↦ mul_nonpos_of_nonneg_of_nonpos
      (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
      (conditionalContrastiveLogRatio_le_zero phi rep _ _ _)

/-- **Conditional InfoNCE loss (Appendix C `\label{app:objective}` and Eq. 15 `\label{eq:step2}`)**:
$\mathcal{L}_{\mathrm{cont}}^{\mathrm{cond}} = -\mathbb{E}[\ell_{\mathrm{cont}}]$. -/
def conditionalInfoNCELoss [Fintype Y] [Fintype Z]
    (pY : PMF Y) (pCond : Y → PMF (Z × Z)) (phi : R → R → ℝ) (rep : Z → R) (M : ℕ) : ℝ :=
  -expectedConditionalContrastiveLogRatio pY pCond phi rep M

/-- Definitional unfolding of `conditionalInfoNCELoss`. -/
lemma conditionalInfoNCELoss_def [Fintype Y] [Fintype Z]
    (pY : PMF Y) (pCond : Y → PMF (Z × Z)) (phi : R → R → ℝ) (rep : Z → R) (M : ℕ) :
    conditionalInfoNCELoss pY pCond phi rep M =
      -expectedConditionalContrastiveLogRatio pY pCond phi rep M := by rfl

/-- The conditional InfoNCE loss is unconditionally nonnegative. -/
theorem conditionalInfoNCELoss_nonneg [Fintype Y] [Fintype Z]
    (pY : PMF Y) (pCond : Y → PMF (Z × Z)) (phi : R → R → ℝ) (rep : Z → R) (M : ℕ) :
    0 ≤ conditionalInfoNCELoss pY pCond phi rep M := by
  rw [conditionalInfoNCELoss_def, neg_nonneg]
  exact expectedConditionalContrastiveLogRatio_le_zero pY pCond phi rep M

/-- Joint PMF on `Y × Z × Z` induced by `pY` and conditional law `pCond`. -/
def conditionalJointPMF (pY : PMF Y) (pCond : Y → PMF (Z × Z)) : PMF (Y × Z × Z) :=
  pY.bind fun y₀ ↦ (pCond y₀).map fun gp ↦ (y₀, gp)

/-- Definitional unfolding of `conditionalJointPMF`. -/
lemma conditionalJointPMF_def (pY : PMF Y) (pCond : Y → PMF (Z × Z)) :
    conditionalJointPMF pY pCond = pY.bind fun y₀ ↦ (pCond y₀).map fun gp ↦ (y₀, gp) := by rfl

/-- Pointwise evaluation of `conditionalJointPMF`. -/
@[simp, grind =] lemma conditionalJointPMF_apply (pY : PMF Y) (pCond : Y → PMF (Z × Z))
    (y₀ : Y) (a b : Z) :
    conditionalJointPMF pY pCond (y₀, a, b) = pY y₀ * pCond y₀ (a, b) := by
  classical
  rw [conditionalJointPMF_def, PMF.bind_apply, tsum_eq_single y₀]
  · rw [PMF.map_apply, tsum_eq_single (a, b) (fun p hp ↦ by simp [hp.symm])]; simp
  · intro y' hy'
    rw [PMF.map_apply]
    exact mul_eq_zero.2 (Or.inr (tsum_eq_zero_iff.2 fun gp ↦ by
      split_ifs with h
      · exact absurd (congrArg Prod.fst h).symm hy'
      · rfl))

private lemma sum_prod_weights_eq_one {α : Type*} [Fintype α] (m : ℕ) {w : α → ℝ}
    (hw : ∑ a : α, w a = 1) : ∑ v : Fin m → α, ∏ j : Fin m, w (v j) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin m) (a : α) ↦ w a)]; simp [hw]

private lemma cond_swap_expectation_eq_inv {α : Type*} [Fintype α] (m : ℕ) {w g : α → ℝ}
    (hw : ∑ a : α, w a = 1) (hg : ∀ a, 0 < g a) :
    ∑ v : Fin (m + 1) → α, (∏ j : Fin (m + 1), w (v j)) * (g (v 0) / ∑ j, g (v j)) =
      (m + 1 : ℝ)⁻¹ := by
  have hswap (i : Fin (m + 1)) :
      ∑ v : Fin (m + 1) → α, (∏ j, w (v j)) * (g (v 0) / ∑ j, g (v j)) =
        ∑ v : Fin (m + 1) → α, (∏ j, w (v j)) * (g (v i) / ∑ j, g (v j)) := by
    let s := Equiv.swap (0 : Fin (m + 1)) i
    let e : (Fin (m + 1) → α) ≃ (Fin (m + 1) → α) := Equiv.piCongrLeft (fun _ ↦ α) s
    refine Fintype.sum_equiv e _ _ fun v ↦ ?_
    have he (k) : e v k = v (s k) := by simp [e, s, Equiv.piCongrLeft, Equiv.swap_comm]
    have hp := (Equiv.prod_comp s fun j ↦ w (v j)).symm
    have hs := (Equiv.sum_comp s fun j ↦ g (v j)).symm
    simp_rw [← he] at hp hs; rw [← hp, ← hs, show g (v 0) = g (e v i) by rw [he]; simp [s]]
  suffices htot : (m + 1 : ℝ) * ∑ v : Fin (m + 1) → α,
      (∏ j, w (v j)) * (g (v 0) / ∑ j, g (v j)) = 1 from
    eq_inv_of_mul_eq_one_right (mul_comm (m + 1 : ℝ) _ ▸ htot)
  calc
    (m + 1 : ℝ) * _ = ∑ i : Fin (m + 1), ∑ v : Fin (m + 1) → α,
        (∏ j, w (v j)) * (g (v i) / ∑ j, g (v j)) := by simp_rw [← hswap]; simp [nsmul_eq_mul]
    _ = ∑ v : Fin (m + 1) → α, ∏ j, w (v j) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.mul_sum, ← Finset.sum_div,
        div_self (Finset.sum_pos (fun j _ ↦ hg (v j)) ⟨0, Finset.mem_univ 0⟩).ne', mul_one]
    _ = 1 := sum_prod_weights_eq_one (m + 1) hw

private lemma pmf_fst_toReal_eq_sum [Fintype Z] (p : PMF (Z × Z)) (a : Z) :
    (p.map Prod.fst a).toReal = ∑ b : Z, (p (a, b)).toReal := by
  rw [show p.map Prod.fst a = ∑ b : Z, p (a, b) by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single a
      (fun _ _ ha' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha'.symm])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp,
    ENNReal.toReal_sum fun _ _ ↦ p.apply_ne_top _]

private lemma pmf_snd_toReal_eq_sum [Fintype Z] (p : PMF (Z × Z)) (b : Z) :
    (p.map Prod.snd b).toReal = ∑ a : Z, (p (a, b)).toReal := by
  rw [show p.map Prod.snd b = ∑ a : Z, p (a, b) by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b
      (fun _ _ hb' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb'.symm])
      (fun hb ↦ absurd (Finset.mem_univ b) hb)]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp,
    ENNReal.toReal_sum fun _ _ ↦ p.apply_ne_top _]

private lemma pmf_pair_pos_parts [Finite Z] (p : PMF (Z × Z)) {a b : Z} (hp : p (a, b) ≠ 0) :
    0 < (p (a, b)).toReal ∧ 0 < (p.map Prod.fst a).toReal ∧ 0 < (p.map Prod.snd b).toReal := by
  let _ := Fintype.ofFinite Z
  have h1 : 0 < (p (a, b)).toReal := ENNReal.toReal_pos hp (p.apply_ne_top _)
  refine ⟨h1, h1.trans_le ?_, h1.trans_le ?_⟩
  · rw [pmf_fst_toReal_eq_sum]; exact Finset.single_le_sum (f := fun b' ↦ (p (a, b')).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ b)
  · rw [pmf_snd_toReal_eq_sum]; exact Finset.single_le_sum (f := fun a' ↦ (p (a', b)).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a)

private lemma condEntropyReal_bind_eq_sum {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pY : PMF Y) (qCond : Y → PMF X) :
    condEntropyReal (pY.bind fun y₀ ↦ (qCond y₀).map fun x ↦ (x, y₀)).toMeasure =
      ∑ y₀ : Y, (pY y₀).toReal * pmfShannonEntropyReal (qCond y₀) := by
  classical
  let μ : PMF (X × Y) := pY.bind fun y₀ ↦ (qCond y₀).map fun x ↦ (x, y₀)
  have hμ_apply : ∀ x y₀, μ (x, y₀) = pY y₀ * qCond y₀ x := fun x y₀ ↦ by
    dsimp only [μ]; rw [PMF.bind_apply, tsum_eq_single y₀]
    · rw [PMF.map_apply, tsum_eq_single x (fun x' hx' ↦ by simp [hx'.symm])]; simp
    · intro y' hy'
      rw [PMF.map_apply]
      exact mul_eq_zero.2 (Or.inr (tsum_eq_zero_iff.2 fun x' ↦ by
        split_ifs with h
        · exact absurd (congrArg Prod.snd h).symm hy'
        · rfl))
  have hsnd : ∀ y₀ : Y, μ.toMeasure.snd.real {y₀} = (pY y₀).toReal := fun y₀ ↦ by
    have hmap : μ.toMeasure.snd = pY.toMeasure := by
      change μ.toMeasure.map Prod.snd = pY.toMeasure
      rw [PMF.toMeasure_map Prod.snd μ measurable_snd]
      refine congrArg PMF.toMeasure (PMF.ext fun y' ↦ ?_)
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single
        y' (fun z _ hz ↦ Finset.sum_eq_zero fun x _ ↦ by simp [hz.symm])
        (fun hy ↦ absurd (Finset.mem_univ y') hy),
        Finset.sum_congr rfl fun _ _ ↦ ite_eq_left_iff.2 fun h ↦ absurd rfl h]
      simp_rw [hμ_apply]; rw [← Finset.mul_sum,
        (tsum_fintype (L := .unconditional X) (qCond y')).symm, (qCond y').tsum_coe, mul_one]
    rw [hmap, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y₀)]
  rw [condEntropyReal_def]; refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
  rw [hsnd y₀, pmfShannonEntropyReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show μ.toMeasure.real {(x, y₀)} = (pY y₀).toReal * (qCond y₀ x).toReal by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hμ_apply,
      ENNReal.toReal_mul]]
  by_cases hy0 : (pY y₀).toReal = 0
  · simp [hy0]
  · by_cases hx0 : (qCond y₀ x).toReal = 0
    · simp [hx0]
    · rw [div_mul_eq_div_div, div_self hy0, one_div, Real.log_inv, Real.negMulLog]; ring

private lemma condMutualInfoRVReal_conditionalJointPMF
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (pY : PMF Y) (pCond : Y → PMF (Z × Z)) :
    condMutualInfoRVReal coordA coordB coordY (conditionalJointPMF pY pCond).toMeasure =
      ∑ y₀ : Y, (pY y₀).toReal * (pmfShannonEntropyReal ((pCond y₀).map Prod.fst) +
        pmfShannonEntropyReal ((pCond y₀).map Prod.snd) - pmfShannonEntropyReal (pCond y₀)) := by
  let μ := conditionalJointPMF pY pCond
  have hA : μ.toMeasure.map (fun z ↦ (coordA z, coordY z)) =
      (pY.bind fun y₀ ↦ ((pCond y₀).map Prod.fst).map fun a ↦ (a, y₀)).toMeasure := by
    refine (PMF.toMeasure_map _ μ (measurable_coordA.prodMk measurable_coordY)).trans
      (congrArg PMF.toMeasure ?_)
    dsimp only [μ]; rw [conditionalJointPMF_def, PMF.map_bind]
    exact congrArg pY.bind (funext fun y₀ ↦ by rw [PMF.map_comp, PMF.map_comp]; rfl)
  have hB : μ.toMeasure.map (fun z ↦ (coordB z, coordY z)) =
      (pY.bind fun y₀ ↦ ((pCond y₀).map Prod.snd).map fun b ↦ (b, y₀)).toMeasure := by
    refine (PMF.toMeasure_map _ μ (measurable_coordB.prodMk measurable_coordY)).trans
      (congrArg PMF.toMeasure ?_)
    dsimp only [μ]; rw [conditionalJointPMF_def, PMF.map_bind]
    exact congrArg pY.bind (funext fun y₀ ↦ by rw [PMF.map_comp, PMF.map_comp]; rfl)
  have hAB : μ.toMeasure.map (fun z ↦ ((coordA z, coordB z), coordY z)) =
      (pY.bind fun y₀ ↦ (pCond y₀).map fun gp ↦ (gp, y₀)).toMeasure := by
    refine (PMF.toMeasure_map _ μ
      ((measurable_coordA.prodMk measurable_coordB).prodMk measurable_coordY)).trans
      (congrArg PMF.toMeasure ?_)
    dsimp only [μ]; rw [conditionalJointPMF_def, PMF.map_bind]
    exact congrArg pY.bind (funext fun y₀ ↦ by rw [PMF.map_comp]; rfl)
  rw [condMutualInfoRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def,
    condEntropyRVReal_def, hA, hB, hAB, condEntropyReal_bind_eq_sum,
    condEntropyReal_bind_eq_sum, condEntropyReal_bind_eq_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y₀ _ ↦ by ring

private lemma pmf_fiber_mutualInfo_eq [Fintype Z] (p : PMF (Z × Z)) :
    pmfShannonEntropyReal (p.map Prod.fst) + pmfShannonEntropyReal (p.map Prod.snd) -
        pmfShannonEntropyReal p =
      ∑ a : Z, ∑ b : Z, (p (a, b)).toReal * Real.log ((p (a, b)).toReal /
        ((p.map Prod.fst a).toReal * (p.map Prod.snd b).toReal)) := by
  let p₁ := p.map Prod.fst; let p₂ := p.map Prod.snd
  have hH1 : pmfShannonEntropyReal p₁ =
      ∑ a : Z, ∑ b : Z, (p (a, b)).toReal * (-Real.log (p₁ a).toReal) := by
    rw [pmfShannonEntropyReal_def]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_mul, ← pmf_fst_toReal_eq_sum p a, Real.negMulLog]; ring
  have hH2 : pmfShannonEntropyReal p₂ =
      ∑ a : Z, ∑ b : Z, (p (a, b)).toReal * (-Real.log (p₂ b).toReal) := by
    rw [Finset.sum_comm, pmfShannonEntropyReal_def]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_mul, ← pmf_snd_toReal_eq_sum p b, Real.negMulLog]; ring
  have hH12 : pmfShannonEntropyReal p = ∑ a : Z, ∑ b : Z, Real.negMulLog (p (a, b)).toReal := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
  rw [hH1, hH2, hH12, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hab : p (a, b) = 0
  · simp [hab]
  · obtain ⟨h0, h1, h2⟩ := pmf_pair_pos_parts p hab
    rw [Real.log_div h0.ne' (mul_pos h1 h2).ne', Real.log_mul h1.ne' h2.ne', Real.negMulLog]; ring

private lemma pmf_sum_pos_mul_pos {α : Type*} [Fintype α] (p : PMF α) {g : α → ℝ}
    (hg : ∀ a, 0 < g a) : 0 < ∑ a : α, (p a).toReal * g a := by
  have hsum1 := p.sum_toReal_eq_one
  by_contra hle; push Not at hle
  have h0 : ∑ a : α, (p a).toReal * g a = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (hg a).le)
  have hp0 : ∑ a : α, (p a).toReal = 0 := Finset.sum_eq_zero fun a _ ↦
    (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun a' _ ↦
      mul_nonneg ENNReal.toReal_nonneg (hg a').le)).1 h0 a (Finset.mem_univ a))).resolve_right
      (hg a).ne'
  linarith

private lemma pmf_fiber_infoNCE_kl_bound [Fintype Z]
    (p : PMF (Z × Z)) (phi : R → R → ℝ) (rep : Z → R) {M : ℕ} (gNegs : Fin M → Z) :
    let p₁ := p.map Prod.fst; let p₂ := p.map Prod.snd
    let r : Z → Z → ℝ := fun a b ↦ Real.exp (phi (rep a) (rep b)) /
      (Real.exp (phi (rep a) (rep b)) + ∑ i : Fin M, Real.exp (phi (rep a) (rep (gNegs i))))
    let normZ : Z → ℝ := fun a ↦ ∑ b : Z, (p₂ b).toReal * r a b
    ∑ gp : Z × Z, (p gp).toReal * conditionalContrastiveLogRatio phi rep gp.1 gp.2 gNegs ≤
      (pmfShannonEntropyReal p₁ + pmfShannonEntropyReal p₂ - pmfShannonEntropyReal p) +
        ∑ a : Z, (p₁ a).toReal * Real.log (normZ a) := by
  intro p₁ p₂ r normZ
  have hr_pos : ∀ a b, 0 < r a b := fun a b ↦ div_pos (Real.exp_pos _) (exp_add_sum_exp_pos _ _)
  have hZ_pos : ∀ a, 0 < normZ a := fun a ↦ pmf_sum_pos_mul_pos p₂ (hr_pos a)
  let q : Z × Z → ℝ := fun ⟨a, b⟩ ↦ (p₁ a).toReal * (p₂ b).toReal * r a b / normZ a
  have hq_sum : ∑ gp : Z × Z, q gp = 1 := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ a : Z, ∑ b : Z, q (a, b) = (p₁ a).toReal := fun a ↦ by
      dsimp only [q]
      rw [← Finset.sum_div, show ∑ b : Z, (p₁ a).toReal * (p₂ b).toReal * r a b =
          (p₁ a).toReal * normZ a by dsimp only [normZ]; rw [Finset.mul_sum]; congr 1; ext; ring]
      exact mul_div_cancel_right₀ _ (hZ_pos a).ne'
    simp_rw [hrow]; exact p₁.sum_toReal_eq_one
  have hkl : ∑ gp : Z × Z, (p gp).toReal * Real.log (q gp / (p gp).toReal) ≤ 0 := by
    have hpt : ∀ gp : Z × Z, (p gp).toReal * Real.log (q gp / (p gp).toReal) ≤
        q gp - (p gp).toReal := fun ⟨a, b⟩ ↦ by
      by_cases hab : p (a, b) = 0
      · simp [hab, show 0 ≤ q (a, b) from div_nonneg (mul_nonneg (mul_nonneg
          ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hr_pos a b).le) (hZ_pos a).le]
      · obtain ⟨h0, h1, h2⟩ := pmf_pair_pos_parts p hab
        have hqp : 0 < q (a, b) := div_pos (mul_pos (mul_pos h1 h2) (hr_pos a b)) (hZ_pos a)
        exact (mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos hqp h0)) h0.le).trans_eq (by field_simp [h0.ne'])
    have h1 := Finset.sum_le_sum fun gp (_ : gp ∈ Finset.univ) ↦ hpt gp
    rw [Finset.sum_sub_distrib, hq_sum, p.sum_toReal_eq_one, sub_self] at h1; exact h1
  have hsplit : ∑ gp : Z × Z, (p gp).toReal * Real.log (q gp / (p gp).toReal) =
      (∑ gp : Z × Z, (p gp).toReal * conditionalContrastiveLogRatio phi rep gp.1 gp.2 gNegs) -
        (pmfShannonEntropyReal p₁ + pmfShannonEntropyReal p₂ - pmfShannonEntropyReal p) -
        ∑ a : Z, (p₁ a).toReal * Real.log (normZ a) := by
    rw [pmf_fiber_mutualInfo_eq p, Fintype.sum_prod_type, Fintype.sum_prod_type,
      show ∑ a : Z, (p₁ a).toReal * Real.log (normZ a) =
        ∑ a : Z, ∑ b : Z, (p (a, b)).toReal * Real.log (normZ a) from
      Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_mul, ← pmf_fst_toReal_eq_sum p a]]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : p (a, b) = 0
    · simp [hab]
    · obtain ⟨h0, h1, h2⟩ := pmf_pair_pos_parts p hab
      have hnum : 0 < (p₁ a).toReal * (p₂ b).toReal * r a b :=
        mul_pos (mul_pos h1 h2) (hr_pos a b)
      dsimp only [q]; rw [conditionalContrastiveLogRatio_def, contrastiveLogRatio_def]
      change (p (a, b)).toReal * Real.log (((p₁ a).toReal * (p₂ b).toReal * r a b / normZ a) /
          (p (a, b)).toReal) = (p (a, b)).toReal * Real.log (r a b) -
        (p (a, b)).toReal * Real.log ((p (a, b)).toReal / ((p₁ a).toReal * (p₂ b).toReal)) -
        (p (a, b)).toReal * Real.log (normZ a)
      rw [Real.log_div (div_pos hnum (hZ_pos a)).ne' h0.ne',
        Real.log_div hnum.ne' (hZ_pos a).ne', Real.log_mul (mul_pos h1 h2).ne' (hr_pos a b).ne',
        Real.log_div h0.ne' (mul_pos h1 h2).ne']; ring
  linarith

/-- **Appendix C finite-$M$ conditional InfoNCE lower bound (`\label{app:objective}`,
`main.tex:592-599`)**:
$$\log(M + 1) + \mathbb{E}\!\left[\log \frac{e^{\Phi(\mathrm{rep}(G^p), \mathrm{rep}(G^n))}}
{e^{\Phi(\mathrm{rep}(G^p), \mathrm{rep}(G^n))} +
\sum_{i=1}^M e^{\Phi(\mathrm{rep}(G^p), \mathrm{rep}(G^i))}}\right] \le I(G^p; G^n \mid Y)$$
whenever $(G^p, G^n) \mid Y = y_0 \sim p_{\mathrm{cond}}(y_0)$ and $\{G^i\}_{i=1}^M$ are drawn
i.i.d. from the within-class conditional marginal $p_{\mathrm{cond}}(y_0)_2$. -/
theorem conditionalInfoNCE_le_condMutualInfoRVReal
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (pY : PMF Y) (pCond : Y → PMF (Z × Z)) (phi : R → R → ℝ) (rep : Z → R) (M : ℕ) :
    Real.log (M + 1 : ℝ) + expectedConditionalContrastiveLogRatio pY pCond phi rep M ≤
      condMutualInfoRVReal coordA coordB coordY (conditionalJointPMF pY pCond).toMeasure := by
  let p₁ : Y → PMF Z := fun y₀ ↦ (pCond y₀).map Prod.fst
  let p₂ : Y → PMF Z := fun y₀ ↦ (pCond y₀).map Prod.snd
  let w : Y → (Fin M → Z) → ℝ := fun y₀ gNegs ↦ ∏ i : Fin M, (p₂ y₀ (gNegs i)).toReal
  let r : Z → Z → (Fin M → Z) → ℝ := fun a b gNegs ↦ Real.exp (phi (rep a) (rep b)) /
    (Real.exp (phi (rep a) (rep b)) + ∑ i : Fin M, Real.exp (phi (rep a) (rep (gNegs i))))
  let normZ : Y → Z → (Fin M → Z) → ℝ := fun y₀ a gNegs ↦ ∑ b : Z, (p₂ y₀ b).toReal * r a b gNegs
  have hw_nn : ∀ y₀ gNegs, 0 ≤ w y₀ gNegs := fun _ _ ↦
    Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hw_sum : ∀ y₀, ∑ gNegs : Fin M → Z, w y₀ gNegs = 1 := fun y₀ ↦
    sum_prod_weights_eq_one M (p₂ y₀).sum_toReal_eq_one
  have hnorm_pos : ∀ y₀ a gNegs, 0 < normZ y₀ a gNegs := fun y₀ a gNegs ↦
    pmf_sum_pos_mul_pos (p₂ y₀) fun b ↦ div_pos (Real.exp_pos _) (exp_add_sum_exp_pos _ _)
  have hrowZ : ∀ y₀ a, ∑ gNegs : Fin M → Z, w y₀ gNegs * normZ y₀ a gNegs = (M + 1 : ℝ)⁻¹ :=
    fun y₀ a ↦ by
      let e : (Z × (Fin M → Z)) ≃ (Fin (M + 1) → Z) :=
        ⟨fun p ↦ Fin.cons p.1 p.2, fun v ↦ (v 0, Fin.tail v), fun ⟨_, _⟩ ↦ by simp,
          fun v ↦ Fin.cons_self_tail v⟩
      have heq : ∑ gNegs : Fin M → Z, w y₀ gNegs * normZ y₀ a gNegs =
          ∑ p : Z × (Fin M → Z), ((p₂ y₀ p.1).toReal * w y₀ p.2) * r a p.1 p.2 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]; simp_rw [normZ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heq, Fintype.sum_equiv e _ (fun v : Fin (M + 1) → Z ↦
          (∏ j, (p₂ y₀ (v j)).toReal) * (Real.exp (phi (rep a) (rep (v 0))) /
            ∑ j : Fin (M + 1), Real.exp (phi (rep a) (rep (v j))))) (fun ⟨b₀, gNegs⟩ ↦ by
          simp [e, w, r, Fin.prod_univ_succ, Fin.sum_univ_succ])]
      exact cond_swap_expectation_eq_inv M (p₂ y₀).sum_toReal_eq_one
        (g := fun b ↦ Real.exp (phi (rep a) (rep b))) fun _ ↦ Real.exp_pos _
  have hfiber : ∀ y₀, ∑ gp : Z × Z, (pCond y₀ gp).toReal *
        ∑ gNegs : Fin M → Z, w y₀ gNegs * conditionalContrastiveLogRatio phi rep gp.1 gp.2 gNegs ≤
      (pmfShannonEntropyReal (p₁ y₀) + pmfShannonEntropyReal (p₂ y₀) -
        pmfShannonEntropyReal (pCond y₀)) +
        ∑ gNegs : Fin M → Z, w y₀ gNegs * ∑ a : Z, (p₁ y₀ a).toReal * Real.log (normZ y₀ a gNegs) :=
    fun y₀ ↦ by
      rw [show ∑ gp : Z × Z, (pCond y₀ gp).toReal * ∑ gNegs : Fin M → Z, w y₀ gNegs *
            conditionalContrastiveLogRatio phi rep gp.1 gp.2 gNegs =
          ∑ gNegs : Fin M → Z, w y₀ gNegs * ∑ gp : Z × Z, (pCond y₀ gp).toReal *
            conditionalContrastiveLogRatio phi rep gp.1 gp.2 gNegs by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
      refine (Finset.sum_le_sum fun gNegs _ ↦ mul_le_mul_of_nonneg_left
        (pmf_fiber_infoNCE_kl_bound (pCond y₀) phi rep gNegs) (hw_nn y₀ gNegs)).trans_eq ?_
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum y₀, one_mul]; rfl
  have h1 : expectedConditionalContrastiveLogRatio pY pCond phi rep M ≤
      condMutualInfoRVReal coordA coordB coordY (conditionalJointPMF pY pCond).toMeasure +
        ∑ y₀ : Y, (pY y₀).toReal * ∑ gNegs : Fin M → Z, w y₀ gNegs *
          ∑ a : Z, (p₁ y₀ a).toReal * Real.log (normZ y₀ a gNegs) := by
    rw [expectedConditionalContrastiveLogRatio_def, condMutualInfoRVReal_conditionalJointPMF]
    refine (Finset.sum_le_sum fun y₀ _ ↦ mul_le_mul_of_nonneg_left
      (hfiber y₀) ENNReal.toReal_nonneg).trans_eq ?_
    dsimp only [p₁, p₂]; simp_rw [mul_add, Finset.sum_add_distrib]
  have hM1 : (0 : ℝ) < (M + 1 : ℝ) := by positivity
  have hjensen : ∑ y₀ : Y, (pY y₀).toReal * ∑ gNegs : Fin M → Z, w y₀ gNegs *
      ∑ a : Z, (p₁ y₀ a).toReal * Real.log (normZ y₀ a gNegs) ≤ -Real.log (M + 1 : ℝ) := by
    have hpt : ∀ y₀ a gNegs, Real.log (normZ y₀ a gNegs) ≤
        (M + 1 : ℝ) * normZ y₀ a gNegs - 1 - Real.log (M + 1 : ℝ) := fun y₀ a gNegs ↦ by
      have hlog := Real.log_le_sub_one_of_pos (mul_pos hM1 (hnorm_pos y₀ a gNegs))
      rw [Real.log_mul hM1.ne' (hnorm_pos y₀ a gNegs).ne'] at hlog; linarith
    have hsum_alpha : ∑ y₀ : Y, (pY y₀).toReal * ∑ gNegs : Fin M → Z, w y₀ gNegs *
        ∑ a : Z, (p₁ y₀ a).toReal * ((M + 1 : ℝ) * normZ y₀ a gNegs - 1 - Real.log (M + 1 : ℝ)) =
        -Real.log (M + 1 : ℝ) := by
      have hinner : ∀ y₀ : Y, ∑ gNegs : Fin M → Z, w y₀ gNegs * ∑ a : Z, (p₁ y₀ a).toReal *
            ((M + 1 : ℝ) * normZ y₀ a gNegs - 1 - Real.log (M + 1 : ℝ)) =
          -Real.log (M + 1 : ℝ) := fun y₀ ↦ by
        rw [show ∑ gNegs : Fin M → Z, w y₀ gNegs * ∑ a : Z, (p₁ y₀ a).toReal *
              ((M + 1 : ℝ) * normZ y₀ a gNegs - 1 - Real.log (M + 1 : ℝ)) =
            ∑ a : Z, (p₁ y₀ a).toReal * ∑ gNegs : Fin M → Z, w y₀ gNegs *
              ((M + 1 : ℝ) * normZ y₀ a gNegs - 1 - Real.log (M + 1 : ℝ)) by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
        have hterm (a : Z) : ∑ gNegs : Fin M → Z, w y₀ gNegs *
            ((M + 1 : ℝ) * normZ y₀ a gNegs - 1 - Real.log (M + 1 : ℝ)) =
            -Real.log (M + 1 : ℝ) := by
          simp_rw [show ∀ gNegs, w y₀ gNegs * ((M + 1 : ℝ) * normZ y₀ a gNegs - 1 -
              Real.log (M + 1 : ℝ)) = (M + 1 : ℝ) * (w y₀ gNegs * normZ y₀ a gNegs) -
              (1 + Real.log (M + 1 : ℝ)) * w y₀ gNegs from fun _ ↦ by ring,
            Finset.sum_sub_distrib, ← Finset.mul_sum, hrowZ y₀ a, hw_sum y₀,
            mul_inv_cancel₀ hM1.ne', mul_one]; ring
        simp_rw [hterm, ← Finset.sum_mul, (p₁ y₀).sum_toReal_eq_one, one_mul]
      simp_rw [hinner, ← Finset.sum_mul, pY.sum_toReal_eq_one, one_mul]
    exact (Finset.sum_le_sum fun y₀ _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun gNegs _ ↦
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (hpt y₀ a gNegs) ENNReal.toReal_nonneg) (hw_nn y₀ gNegs))
      ENNReal.toReal_nonneg).trans_eq hsum_alpha
  linarith

/-- Random-variable formulation of `conditionalInfoNCE_le_condMutualInfoRVReal`. -/
theorem conditionalInfoNCE_le_condMutualInfoRVReal_of_law
    [MeasurableSpace Ω] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {y : Ω → Y} {gPos gNeg : Ω → Z} {P : Measure Ω}
    (hy : AEMeasurable y P) (hgPos : AEMeasurable gPos P) (hgNeg : AEMeasurable gNeg P)
    (pY : PMF Y) (pCond : Y → PMF (Z × Z))
    (hlaw : P.map (fun ω ↦ (y ω, gPos ω, gNeg ω)) = (conditionalJointPMF pY pCond).toMeasure)
    (phi : R → R → ℝ) (rep : Z → R) (M : ℕ) :
    Real.log (M + 1 : ℝ) + expectedConditionalContrastiveLogRatio pY pCond phi rep M ≤
      condMutualInfoRVReal gPos gNeg y P := by
  have hm := hy.prodMk (hgPos.prodMk hgNeg)
  have h1 : P.map (fun ω ↦ (gPos ω, y ω)) =
      (P.map (fun ω ↦ (y ω, gPos ω, gNeg ω))).map (fun z ↦ (coordA z, coordY z)) := by
    rw [AEMeasurable.map_map_of_aemeasurable
      (measurable_coordA.prodMk measurable_coordY).aemeasurable hm]; rfl
  have h2 : P.map (fun ω ↦ (gNeg ω, y ω)) =
      (P.map (fun ω ↦ (y ω, gPos ω, gNeg ω))).map (fun z ↦ (coordB z, coordY z)) := by
    rw [AEMeasurable.map_map_of_aemeasurable
      (measurable_coordB.prodMk measurable_coordY).aemeasurable hm]; rfl
  have h12 : P.map (fun ω ↦ ((gPos ω, gNeg ω), y ω)) =
      (P.map (fun ω ↦ (y ω, gPos ω, gNeg ω))).map (fun z ↦ ((coordA z, coordB z), coordY z)) := by
    rw [AEMeasurable.map_map_of_aemeasurable
      ((measurable_coordA.prodMk measurable_coordB).prodMk measurable_coordY).aemeasurable hm]; rfl
  rw [condMutualInfoRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def,
    h1, h2, h12, hlaw, ← condEntropyRVReal_def, ← condEntropyRVReal_def, ← condEntropyRVReal_def,
    ← condMutualInfoRVReal_def]
  exact conditionalInfoNCE_le_condMutualInfoRVReal pY pCond phi rep M

/-- Loss-form corollary of `conditionalInfoNCE_le_condMutualInfoRVReal`. -/
theorem log_succ_sub_conditionalInfoNCELoss_le_condMutualInfoRVReal
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (pY : PMF Y) (pCond : Y → PMF (Z × Z)) (phi : R → R → ℝ) (rep : Z → R) (M : ℕ) :
    Real.log (M + 1 : ℝ) - conditionalInfoNCELoss pY pCond phi rep M ≤
      condMutualInfoRVReal coordA coordB coordY (conditionalJointPMF pY pCond).toMeasure := by
  rw [conditionalInfoNCELoss_def, sub_neg_eq_add]
  exact conditionalInfoNCE_le_condMutualInfoRVReal pY pCond phi rep M

end ConditionalInfoNCE

end ContrastiveAndStep2Losses

/-! ### Section 3: Step 0 Cross-Entropy and Variational RIG Lower Bounds -/

section Step0AndVariationalBounds

variable {Ω Y GC GS ZC ZS U Ξ R : Type*}

section Step0Defs

variable [MeasurableSpace Ω] [Fintype Y] [Fintype ZC] [MeasurableSpace Y] [MeasurableSpace ZC]

/-- **Step 0 warm-up cross-entropy loss $\mathcal{L}_{\mathrm{CE}}(Y, \hat{Y}_c)$ (Eq. 11
`\label{eq:step0}`, `main.tex` lines 373–377)**:
real-valued conditional cross-entropy $H_{\times,\mathbb{R}}(y \mid \mathrm{predC}; q_C)$. -/
def step0CrossEntropyLoss (y : Ω → Y) (predC : Ω → ZC) (P : Measure Ω) (qC : ZC → PMF Y) : ℝ :=
  condCrossEntropyRVReal y predC P qC

/-- Definitional unfolding of `step0CrossEntropyLoss`. -/
lemma step0CrossEntropyLoss_def (y : Ω → Y) (predC : Ω → ZC) (P : Measure Ω) (qC : ZC → PMF Y) :
    step0CrossEntropyLoss y predC P qC = condCrossEntropyRVReal y predC P qC := by rfl

/-- The Step 0 cross-entropy loss is always nonnegative. -/
theorem step0CrossEntropyLoss_nonneg (y : Ω → Y) (predC : Ω → ZC) (P : Measure Ω)
    (qC : ZC → PMF Y) : 0 ≤ step0CrossEntropyLoss y predC P qC :=
  condCrossEntropyRVReal_nonneg y predC P qC

end Step0Defs

section VariationalBounds

/-- **Barber–Agakov / Gibbs variational lower bound on mutual information**:
$$H_{P,\mathbb{R}}(y) - H_{\times,\mathbb{R}}(y \mid \mathrm{predC}; q_C) \le
(I_P(y; \mathrm{predC}))_{\mathbb{R}}.$$ -/
theorem shannonEntropyRVReal_sub_condCrossEntropyRVReal_le_mutualInfoRV
    [MeasurableSpace Ω] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype ZC] [MeasurableSpace ZC] [MeasurableSingletonClass ZC]
    {y : Ω → Y} {predC : Ω → ZC} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hpredC : AEMeasurable predC P) (qC : ZC → PMF Y)
    (hq : ∀ y₀ z₀, (P.map fun ω ↦ (y ω, predC ω)) {(y₀, z₀)} ≠ 0 → qC z₀ y₀ ≠ 0) :
    shannonEntropyRVReal y P - condCrossEntropyRVReal y predC P qC ≤
      (mutualInfoRV y predC P).toReal := by
  linarith [condEntropyRVReal_le_condCrossEntropyRVReal y predC P qC hq,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hy hpredC]

/-- Post-composition identity for conditional cross-entropy:
evaluating `q : B → PMF Y` on `f ∘ g` equals evaluating `q ∘ f` on `g`. -/
theorem condCrossEntropyRVReal_comp_right_eq
    {A B : Type*} [MeasurableSpace Ω] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {y : Ω → Y} {g : Ω → A} {P : Measure Ω} [IsFiniteMeasure P]
    (hy : AEMeasurable y P) (hg : AEMeasurable g P) (f : A → B) (q : B → PMF Y) :
    condCrossEntropyRVReal y (f ∘ g) P q = condCrossEntropyRVReal y g P (q ∘ f) := by
  classical
  have hcomp : P.map (fun ω ↦ (y ω, (f ∘ g) ω)) =
      (P.map (fun ω ↦ (y ω, g ω))).map (Prod.map id f) := by
    rw [AEMeasurable.map_map_of_aemeasurable
      (measurable_id.prodMap (Measurable.of_discrete : Measurable f)).aemeasurable
      (hy.prodMk hg)]; rfl
  have hsing : ∀ (y₀ : Y) (b : B),
      ((P.map (fun ω ↦ (y ω, g ω))).map (Prod.map id f)).real {(y₀, b)} =
        ∑ a : A, if f a = b then (P.map (fun ω ↦ (y ω, g ω))).real {(y₀, a)} else 0 :=
    fun y₀ b ↦ by
      rw [map_real_singleton_eq_sum _ (measurable_id.prodMap Measurable.of_discrete) (y₀, b),
        Fintype.sum_prod_type, Finset.sum_eq_single y₀
          (fun _ _ hy' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hy'])
          (fun hy0 ↦ absurd (Finset.mem_univ y₀) hy0)]
      exact Finset.sum_congr rfl fun a _ ↦ by by_cases hfa : f a = b <;> simp [hfa]
  rw [condCrossEntropyRVReal_def, condCrossEntropyReal_def, condCrossEntropyRVReal_def,
    condCrossEntropyReal_def, hcomp]
  simp_rw [hsing, Finset.sum_mul]
  rw [show ∑ b : B, ∑ y₀ : Y, ∑ a : A, (if f a = b then
        (P.map fun ω ↦ (y ω, g ω)).real {(y₀, a)} else 0) * (-Real.log (q b y₀).toReal) =
      ∑ y₀ : Y, ∑ a : A, ∑ b : B, (if f a = b then
        (P.map fun ω ↦ (y ω, g ω)).real {(y₀, a)} else 0) * (-Real.log (q b y₀).toReal) by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  rw [show ∑ y₀ : Y, ∑ a : A, ∑ b : B, (if f a = b then
        (P.map fun ω ↦ (y ω, g ω)).real {(y₀, a)} else 0) * (-Real.log (q b y₀).toReal) =
      ∑ y₀ : Y, ∑ a : A, (P.map fun ω ↦ (y ω, g ω)).real {(y₀, a)} *
        (-Real.log ((q ∘ f) a y₀).toReal) from
    Finset.sum_congr rfl fun y₀ _ ↦ Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.sum_eq_single (f a) (fun b _ hb ↦ by simp [Ne.symm hb])
        (fun hb ↦ absurd (Finset.mem_univ (f a)) hb)]; simp]
  exact Finset.sum_comm

/-- **Step 0 variational lower bound on $I_P(Y; \hat{G}_c)$ (Eq. 11 `\label{eq:step0}`,
`main.tex:373-377`)**:
minimizing `step0CrossEntropyLoss y (qC ∘ gHatC) P gPhiC` maximizes a variational lower bound
on $(I_P(y; \hat{g}_c))_{\mathbb{R}}$. -/
theorem step0_variational_mutualInfo_lower_bound
    [MeasurableSpace Ω] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Finite GC] [MeasurableSpace GC] [MeasurableSingletonClass GC]
    [Fintype ZC] [MeasurableSpace ZC] [MeasurableSingletonClass ZC]
    {y : Ω → Y} {gHatC : Ω → GC} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hC : AEMeasurable gHatC P) (qC : GC → ZC) (gPhiC : ZC → PMF Y)
    (hq : ∀ y₀ z₀, (P.map fun ω ↦ (y ω, (qC ∘ gHatC) ω)) {(y₀, z₀)} ≠ 0 → gPhiC z₀ y₀ ≠ 0) :
    shannonEntropyRVReal y P - step0CrossEntropyLoss y (qC ∘ gHatC) P gPhiC ≤
      (mutualInfoRV y gHatC P).toReal := by
  have h1 := shannonEntropyRVReal_sub_condCrossEntropyRVReal_le_mutualInfoRV hy
    ((Measurable.of_discrete : Measurable qC).comp_aemeasurable hC) gPhiC hq
  rw [step0CrossEntropyLoss_def]
  exact h1.trans (ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype y gHatC P)
    (mutualInfoRV_comp_le hy hC measurable_id Measurable.of_discrete))

/-- **Step 0 variational lower bound in composite-head form (`gPhiC ∘ fEtaC`)**. -/
theorem step0_variational_mutualInfo_lower_bound_comp
    [MeasurableSpace Ω] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype GC] [MeasurableSpace GC] [MeasurableSingletonClass GC]
    {y : Ω → Y} {gHatC : Ω → GC} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hC : AEMeasurable gHatC P) (fEtaC : GC → ZC) (gPhiC : ZC → PMF Y)
    (hq : ∀ y₀ g₀, (P.map fun ω ↦ (y ω, gHatC ω)) {(y₀, g₀)} ≠ 0 → gPhiC (fEtaC g₀) y₀ ≠ 0) :
    shannonEntropyRVReal y P - step0CrossEntropyLoss y gHatC P (gPhiC ∘ fEtaC) ≤
      (mutualInfoRV y gHatC P).toReal :=
  shannonEntropyRVReal_sub_condCrossEntropyRVReal_le_mutualInfoRV hy hC (gPhiC ∘ fEtaC) hq

/-- **Step 1 variational lower bound on $I_P(Y; f_{\theta_s}(\hat{G}_s))$ (Eq. 14
`\label{eq:step1}`, `main.tex:408-412`)**:
for an arbitrary measurable representation space `U` and measurable head `qS : U → ZS`,
minimizing `condCrossEntropyRVReal y (qS ∘ fThetaS ∘ gHatS) P gPhiS` maximizes a variational lower
bound on $(I_P(y; f_{\theta_s}(\hat{g}_s)))_{\mathbb{R}}$. -/
theorem step1_variational_repS_lower_bound
    [MeasurableSpace Ω] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Finite GS] [MeasurableSpace GS] [MeasurableSingletonClass GS]
    [MeasurableSpace U]
    [Fintype ZS] [MeasurableSpace ZS] [MeasurableSingletonClass ZS]
    {y : Ω → Y} {gHatS : Ω → GS} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hS : AEMeasurable gHatS P)
    (fThetaS : GS → U) {qS : U → ZS} (hqS : Measurable qS) (gPhiS : ZS → PMF Y)
    (hq : ∀ y₀ z₀, (P.map fun ω ↦ (y ω, (qS ∘ fThetaS ∘ gHatS) ω)) {(y₀, z₀)} ≠ 0 →
      gPhiS z₀ y₀ ≠ 0) :
    shannonEntropyRVReal y P - condCrossEntropyRVReal y (qS ∘ fThetaS ∘ gHatS) P gPhiS ≤
      (mutualInfoRV y (fThetaS ∘ gHatS) P).toReal := by
  have hfS : AEMeasurable (fThetaS ∘ gHatS) P :=
    (Measurable.of_discrete : Measurable fThetaS).comp_aemeasurable hS
  have h1 := shannonEntropyRVReal_sub_condCrossEntropyRVReal_le_mutualInfoRV hy
    (hqS.comp_aemeasurable hfS) gPhiS hq
  have hfin : mutualInfoRV y (fThetaS ∘ gHatS) P ≠ ∞ := ne_top_of_le_ne_top
    (mutualInfoRV_ne_top_of_fintype y gHatS P)
    (mutualInfoRV_comp_le hy hS measurable_id Measurable.of_discrete)
  exact h1.trans (ENNReal.toReal_mono hfin (mutualInfoRV_comp_le hy hfS measurable_id hqS))

/-- **Step 1 variational lower bound in composite-head form (`gPhiS ∘ fThetaS`)** without requiring
finiteness or measurability on `U` / `gPhiS`. -/
theorem step1_variational_repS_lower_bound_comp
    [MeasurableSpace Ω] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype GS] [MeasurableSpace GS] [MeasurableSingletonClass GS]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    {y : Ω → Y} {gHatS : Ω → GS} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hS : AEMeasurable gHatS P) (fThetaS : GS → U) (gPhiS : U → PMF Y)
    (hq : ∀ y₀ g₀, (P.map fun ω ↦ (y ω, gHatS ω)) {(y₀, g₀)} ≠ 0 →
      gPhiS (fThetaS g₀) y₀ ≠ 0) :
    shannonEntropyRVReal y P - condCrossEntropyRVReal y gHatS P (gPhiS ∘ fThetaS) ≤
      (mutualInfoRV y (fThetaS ∘ gHatS) P).toReal := by
  classical
  have _ : Nonempty GS := ⟨gHatS (nonempty_of_isProbabilityMeasure P).some⟩
  let Im := Set.range fThetaS
  let _ : Fintype Im := (Set.finite_range fThetaS).fintype
  let _ : MeasurableSpace Im := inferInstance; let _ : MeasurableSingletonClass Im := inferInstance
  let rFact : GS → Im := Set.rangeFactorization fThetaS; let qImg : Im → PMF Y := fun z ↦ gPhiS z.1
  have hce : condCrossEntropyRVReal y gHatS P (gPhiS ∘ fThetaS) =
      condCrossEntropyRVReal y (rFact ∘ gHatS) P qImg :=
    (condCrossEntropyRVReal_comp_right_eq hy hS rFact qImg).symm
  have hq' : ∀ y₀ z₀, (P.map fun ω ↦ (y ω, (rFact ∘ gHatS) ω)) {(y₀, z₀)} ≠ 0 →
      qImg z₀ y₀ ≠ 0 := fun y₀ z₀ hne ↦ by
    let μ := P.map fun ω ↦ (y ω, gHatS ω)
    rw [show P.map (fun ω ↦ (y ω, (rFact ∘ gHatS) ω)) = μ.map (Prod.map id rFact) by
        rw [AEMeasurable.map_map_of_aemeasurable
          (measurable_id.prodMap (Measurable.of_discrete : Measurable rFact)).aemeasurable
          (hy.prodMk hS)]; rfl,
      Measure.map_apply (measurable_id.prodMap Measurable.of_discrete) (measurableSet_singleton _),
      measure_eq_sum_singleton] at hne
    obtain ⟨⟨y', g₀⟩, hp, hμ⟩ : ∃ p : Y × GS, Prod.map id rFact p = (y₀, z₀) ∧ μ {p} ≠ 0 := by
      by_contra hnone; push Not at hnone
      exact hne (Finset.sum_eq_zero fun p _ ↦ by
        by_cases hp : Prod.map id rFact p = (y₀, z₀)
        · simp [Set.indicator, hp, hnone p hp]
        · simp [Set.indicator, hp])
    rw [Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩; exact hq y' g₀ hμ
  have hbound := shannonEntropyRVReal_sub_condCrossEntropyRVReal_le_mutualInfoRV hy
    ((Measurable.of_discrete : Measurable rFact).comp_aemeasurable hS) qImg hq'
  have hmi_le : mutualInfoRV y (rFact ∘ gHatS) P ≤ mutualInfoRV y (fThetaS ∘ gHatS) P := by
    let g₀ : Im := ⟨fThetaS (Classical.arbitrary GS), ⟨_, rfl⟩⟩
    let proj : U → Im := fun u ↦ if hu : u ∈ Im then ⟨u, hu⟩ else g₀
    have hproj_meas : Measurable proj := measurable_to_countable' fun z ↦ by
      by_cases hzg : z = g₀
      · subst hzg; rw [show proj ⁻¹' {g₀} = Imᶜ ∪ {g₀.1} by
          ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
            Set.mem_compl_iff, proj]; by_cases hu : u ∈ Im <;> simp [hu, Subtype.ext_iff]]
        exact (Set.finite_range fThetaS).measurableSet.compl.union (measurableSet_singleton _)
      · rw [show proj ⁻¹' {z} = {z.1} by
          ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, proj]; split_ifs with hu
          · exact Subtype.ext_iff
          · exact ⟨fun h ↦ absurd h.symm hzg, fun h ↦ absurd (h ▸ z.2) hu⟩]
        exact measurableSet_singleton _
    rw [show rFact ∘ gHatS = proj ∘ (fThetaS ∘ gHatS) by ext ω; simp [proj, rFact, Im]]
    exact mutualInfoRV_comp_le hy
      ((Measurable.of_discrete : Measurable fThetaS).comp_aemeasurable hS) measurable_id hproj_meas
  have hfin : mutualInfoRV y (fThetaS ∘ gHatS) P ≠ ∞ := ne_top_of_le_ne_top
    (mutualInfoRV_ne_top_of_fintype y gHatS P)
    (mutualInfoRV_comp_le hy hS measurable_id Measurable.of_discrete)
  rw [hce]; exact hbound.trans (ENNReal.toReal_mono hfin hmi_le)

private lemma two_branch_canonical_mi_sum_le
    [MeasurableSpace Ω] [Finite Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Finite GC] [Nonempty GC] [MeasurableSpace GC] [MeasurableSingletonClass GC]
    [Finite GS] [MeasurableSpace GS] [MeasurableSingletonClass GS]
    [MeasurableSpace ZC] [MeasurableSpace U] [MeasurableSingletonClass U]
    {y : Ω → Y} {gHatC : Ω → GC} {gHatS : Ω → GS} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hC : AEMeasurable gHatC P) (hS : AEMeasurable gHatS P)
    (fEtaC : GC → ZC) {fThetaC : GC → U} {fThetaS : GS → U}
    (hAlign : ∀ᵐ ω ∂P, fThetaC (gHatC ω) = fThetaS (gHatS ω)) :
    (mutualInfoRV y (fEtaC ∘ gHatC) P).toReal + (mutualInfoRV y (fThetaS ∘ gHatS) P).toReal ≤
      rigObjectiveRV y gHatC gHatS P := by
  let JL := jointLaw y gHatC gHatS P
  have hJL_meas : AEMeasurable (fun ω ↦ (y ω, gHatC ω, gHatS ω)) P := hy.prodMk (hC.prodMk hS)
  have _ : IsProbabilityMeasure JL := by dsimp only [JL]; rw [jointLaw_def]; infer_instance
  have hAlign' : ∀ᵐ z ∂JL, fThetaC z.2.1 = fThetaS z.2.2 := by
    dsimp only [JL]; rw [jointLaw_def, ae_map_iff hJL_meas MeasurableSet.of_discrete]; exact hAlign
  obtain ⟨h1, h2, h3⟩ := two_branch_rig_canonical_lower_bound_chain JL
    (Measurable.of_discrete : Measurable fEtaC) hAlign' (measurable_id : Measurable (id : U → U))
  have hChain := (h1.trans h2).trans h3
  have hmiC : mutualInfoRV y (fEtaC ∘ gHatC) P = mutualInfoRV coordY (fEtaC ∘ coordA) JL := by
    dsimp only [JL]; rw [mutualInfoRV_def, mutualInfoRV_def, jointLaw_def,
      AEMeasurable.map_map_of_aemeasurable (measurable_coordY.prodMk
        ((Measurable.of_discrete : Measurable fEtaC).comp measurable_coordA)).aemeasurable
        hJL_meas]; rfl
  have hmiS : mutualInfoRV y (fThetaS ∘ gHatS) P =
      mutualInfoRV coordY ((id ∘ fThetaS) ∘ coordB) JL := by
    dsimp only [JL]; rw [mutualInfoRV_def, mutualInfoRV_def, jointLaw_def,
      AEMeasurable.map_map_of_aemeasurable (measurable_coordY.prodMk
        ((measurable_id.comp Measurable.of_discrete).comp measurable_coordB)).aemeasurable
        hJL_meas]; rfl
  rw [← hmiC, ← hmiS, ← rigObjectiveRV_def y gHatC gHatS P] at hChain; exact hChain

/-- **End-to-end variational RIG lower bound** combining Step 0/1/2 cross-entropy bounds with
`two_branch_rig_canonical_lower_bound_chain`:
under Step 1 alignment $f_{\theta_c}(\hat{G}_c) = f_{\theta_s}(\hat{G}_s)$ ($P$-a.e.),
$$2\,H_{P,\mathbb{R}}(y) -
\bigl(H_{\times,\mathbb{R}}(y \mid f_{\eta_c}(\hat{g}_c); g_{\phi_c}) +
H_{\times,\mathbb{R}}(y \mid f_{\theta_s}(\hat{g}_s); g_{\phi_s})\bigr) \le
\mathcal{J}_{\mathrm{RIG}}(y, \hat{g}_c, \hat{g}_s; P).$$ -/
theorem two_branch_crossEntropy_rig_lower_bound
    [MeasurableSpace Ω]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Finite GC] [Nonempty GC] [MeasurableSpace GC] [MeasurableSingletonClass GC]
    [Finite GS] [MeasurableSpace GS] [MeasurableSingletonClass GS]
    [Fintype ZC] [MeasurableSpace ZC] [MeasurableSingletonClass ZC]
    [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {y : Ω → Y} {gHatC : Ω → GC} {gHatS : Ω → GS} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hC : AEMeasurable gHatC P) (hS : AEMeasurable gHatS P)
    (fEtaC : GC → ZC) (gPhiC : ZC → PMF Y)
    (hqC : ∀ y₀ z₀, (P.map fun ω ↦ (y ω, (fEtaC ∘ gHatC) ω)) {(y₀, z₀)} ≠ 0 → gPhiC z₀ y₀ ≠ 0)
    {fThetaC : GC → U} {fThetaS : GS → U}
    (hAlign : ∀ᵐ ω ∂P, fThetaC (gHatC ω) = fThetaS (gHatS ω)) (gPhiS : U → PMF Y)
    (hqS : ∀ y₀ u₀, (P.map fun ω ↦ (y ω, (fThetaS ∘ gHatS) ω)) {(y₀, u₀)} ≠ 0 → gPhiS u₀ y₀ ≠ 0) :
    2 * shannonEntropyRVReal y P - (condCrossEntropyRVReal y (fEtaC ∘ gHatC) P gPhiC +
        condCrossEntropyRVReal y (fThetaS ∘ gHatS) P gPhiS) ≤
      rigObjectiveRV y gHatC gHatS P := by
  have hCE_C := shannonEntropyRVReal_sub_condCrossEntropyRVReal_le_mutualInfoRV hy
    ((Measurable.of_discrete : Measurable fEtaC).comp_aemeasurable hC) gPhiC hqC
  have hCE_S := shannonEntropyRVReal_sub_condCrossEntropyRVReal_le_mutualInfoRV hy
    ((Measurable.of_discrete : Measurable fThetaS).comp_aemeasurable hS) gPhiS hqS
  linarith [two_branch_canonical_mi_sum_le hy hC hS fEtaC hAlign]

/-- **End-to-end variational RIG lower bound from vanishing expected Step 1 alignment loss**
($m, n > 0$). -/
theorem two_branch_crossEntropy_rig_lower_bound_of_integral_alignmentLoss_eq_zero
    [MeasurableSpace Ω]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Finite GC] [Nonempty GC] [MeasurableSpace GC] [MeasurableSingletonClass GC]
    [Fintype GS] [MeasurableSpace GS] [MeasurableSingletonClass GS]
    [Fintype ZC] [MeasurableSpace ZC] [MeasurableSingletonClass ZC]
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {y : Ω → Y} {gHatC : Ω → GC} {gHatS : Ω → GS} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hC : AEMeasurable gHatC P) (hS : AEMeasurable gHatS P)
    (fEtaC : GC → ZC) (gPhiC : ZC → PMF Y)
    (hqC : ∀ y₀ z₀, (P.map fun ω ↦ (y ω, (fEtaC ∘ gHatC) ω)) {(y₀, z₀)} ≠ 0 → gPhiC z₀ y₀ ≠ 0)
    {fThetaC : GC → Fin m → Fin n → ℝ} {fThetaS : GS → Fin m → Fin n → ℝ}
    (hInt : Integrable (fun ω ↦ alignmentLoss (fThetaC (gHatC ω)) (fThetaS (gHatS ω))) P)
    (hZero : ∫ ω, alignmentLoss (fThetaC (gHatC ω)) (fThetaS (gHatS ω)) ∂P = 0)
    (gPhiS : (Fin m → Fin n → ℝ) → PMF Y)
    (hqS : ∀ y₀ g₀, (P.map fun ω ↦ (y ω, gHatS ω)) {(y₀, g₀)} ≠ 0 → gPhiS (fThetaS g₀) y₀ ≠ 0) :
    2 * shannonEntropyRVReal y P - (condCrossEntropyRVReal y (fEtaC ∘ gHatC) P gPhiC +
        condCrossEntropyRVReal y gHatS P (gPhiS ∘ fThetaS)) ≤
      rigObjectiveRV y gHatC gHatS P := by
  have hAlign := ae_eq_of_integral_alignmentLoss_eq_zero hm hn hInt hZero
  have hCE_C := shannonEntropyRVReal_sub_condCrossEntropyRVReal_le_mutualInfoRV hy
    ((Measurable.of_discrete : Measurable fEtaC).comp_aemeasurable hC) gPhiC hqC
  have hCE_S := step1_variational_repS_lower_bound_comp hy hS fThetaS gPhiS hqS
  linarith [two_branch_canonical_mi_sum_le hy hC hS fEtaC hAlign]

/-- **Instantiated Step 1 cross-entropy + alignment objective (Eq. 14 `\label{eq:step1}`)**:
combines `condCrossEntropyRVReal y gHatS P (gPhiS ∘ fThetaS)` with expected `alignmentLoss`. -/
def step1CrossEntropyObjective [Fintype Y] [Fintype GS]
    [MeasurableSpace Y] [MeasurableSpace GS] [MeasurableSpace Ω] {U V : ℕ}
    (y : Ω → Y) (gHatC : Ω → GC) (gHatS : Ω → GS) (P : Measure Ω)
    (fThetaC : GC → Fin U → Fin V → ℝ) (fThetaS : GS → Fin U → Fin V → ℝ)
    (gPhiS : (Fin U → Fin V → ℝ) → PMF Y) (lambda1 : ℝ) : ℝ :=
  step1Loss (condCrossEntropyRVReal y gHatS P (gPhiS ∘ fThetaS)) lambda1
    (∫ ω, alignmentLoss (fThetaS (gHatS ω)) (fThetaC (gHatC ω)) ∂P)

/-- Definitional unfolding of `step1CrossEntropyObjective`. -/
lemma step1CrossEntropyObjective_def [Fintype Y] [Fintype GS]
    [MeasurableSpace Y] [MeasurableSpace GS] [MeasurableSpace Ω] {U V : ℕ}
    (y : Ω → Y) (gHatC : Ω → GC) (gHatS : Ω → GS) (P : Measure Ω)
    (fThetaC : GC → Fin U → Fin V → ℝ) (fThetaS : GS → Fin U → Fin V → ℝ)
    (gPhiS : (Fin U → Fin V → ℝ) → PMF Y) (lambda1 : ℝ) :
    step1CrossEntropyObjective y gHatC gHatS P fThetaC fThetaS gPhiS lambda1 =
      step1Loss (condCrossEntropyRVReal y gHatS P (gPhiS ∘ fThetaS)) lambda1
        (∫ ω, alignmentLoss (fThetaS (gHatS ω)) (fThetaC (gHatC ω)) ∂P) := by rfl

/-- Nonnegativity of `step1CrossEntropyObjective` when $\lambda_1 \ge 0$. -/
theorem step1CrossEntropyObjective_nonneg [Fintype Y] [Fintype GS]
    [MeasurableSpace Y] [MeasurableSpace GS] [MeasurableSpace Ω] {U V : ℕ}
    (y : Ω → Y) (gHatC : Ω → GC) (gHatS : Ω → GS) (P : Measure Ω)
    (fThetaC : GC → Fin U → Fin V → ℝ) (fThetaS : GS → Fin U → Fin V → ℝ)
    (gPhiS : (Fin U → Fin V → ℝ) → PMF Y) {lambda1 : ℝ} (hlam : 0 ≤ lambda1) :
    0 ≤ step1CrossEntropyObjective y gHatC gHatS P fThetaC fThetaS gPhiS lambda1 :=
  step1Loss_nonneg (condCrossEntropyRVReal_nonneg _ _ _ _) hlam
    (integral_nonneg fun _ ↦ alignmentLoss_nonneg _ _)

/-- **Instantiated Step 2 cross-entropy + InfoNCE objective (Eq. 15 `\label{eq:step2}`)**:
combines causal and spurious `condCrossEntropyRVReal` terms with `infoNCELoss`. -/
def step2CrossEntropyObjective [Fintype Y] [Fintype GC] [Fintype GS]
    [MeasurableSpace Y] [MeasurableSpace GC] [MeasurableSpace GS] [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {M : ℕ} (y : Ω → Y) (gHatC : Ω → GC) (gHatS : Ω → GS) (P : Measure Ω)
    (fEtaC : GC → ZC) (gPhiC : ZC → PMF Y) (fThetaS : GS → ZS) (gPhiS : ZS → PMF Y)
    (Q : Measure Ξ) (phi : R → R → ℝ) (fPos fNeg fAnchor : Ξ → R) (fNegs : Ξ → Fin M → R)
    (lambda2 lambda3 : ℝ) : ℝ :=
  step2Loss (condCrossEntropyRVReal y gHatC P (gPhiC ∘ fEtaC))
    (condCrossEntropyRVReal y gHatS P (gPhiS ∘ fThetaS))
    (infoNCELoss Q phi fPos fNeg fAnchor fNegs) lambda2 lambda3

/-- Definitional unfolding of `step2CrossEntropyObjective`. -/
lemma step2CrossEntropyObjective_def [Fintype Y] [Fintype GC] [Fintype GS]
    [MeasurableSpace Y] [MeasurableSpace GC] [MeasurableSpace GS] [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {M : ℕ} (y : Ω → Y) (gHatC : Ω → GC) (gHatS : Ω → GS) (P : Measure Ω)
    (fEtaC : GC → ZC) (gPhiC : ZC → PMF Y) (fThetaS : GS → ZS) (gPhiS : ZS → PMF Y)
    (Q : Measure Ξ) (phi : R → R → ℝ) (fPos fNeg fAnchor : Ξ → R) (fNegs : Ξ → Fin M → R)
    (lambda2 lambda3 : ℝ) :
    step2CrossEntropyObjective y gHatC gHatS P fEtaC gPhiC fThetaS gPhiS Q phi fPos fNeg fAnchor
        fNegs lambda2 lambda3 =
      step2Loss (condCrossEntropyRVReal y gHatC P (gPhiC ∘ fEtaC))
        (condCrossEntropyRVReal y gHatS P (gPhiS ∘ fThetaS))
        (infoNCELoss Q phi fPos fNeg fAnchor fNegs) lambda2 lambda3 := by rfl

/-- Nonnegativity of `step2CrossEntropyObjective` when $\lambda_2, \lambda_3 \ge 0$. -/
theorem step2CrossEntropyObjective_nonneg [Fintype Y] [Fintype GC] [Fintype GS]
    [MeasurableSpace Y] [MeasurableSpace GC] [MeasurableSpace GS] [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {M : ℕ} (y : Ω → Y) (gHatC : Ω → GC) (gHatS : Ω → GS) (P : Measure Ω)
    (fEtaC : GC → ZC) (gPhiC : ZC → PMF Y) (fThetaS : GS → ZS) (gPhiS : ZS → PMF Y)
    (Q : Measure Ξ) (phi : R → R → ℝ) (fPos fNeg fAnchor : Ξ → R) (fNegs : Ξ → Fin M → R)
    {lambda2 lambda3 : ℝ} (hlam2 : 0 ≤ lambda2) (hlam3 : 0 ≤ lambda3) :
    0 ≤ step2CrossEntropyObjective y gHatC gHatS P fEtaC gPhiC fThetaS gPhiS Q phi fPos fNeg
      fAnchor fNegs lambda2 lambda3 :=
  step2Loss_infoNCELoss_nonneg Q phi fPos fNeg fAnchor fNegs
    (condCrossEntropyRVReal_nonneg _ _ _ _) (condCrossEntropyRVReal_nonneg _ _ _ _) hlam2 hlam3

end VariationalBounds

end Step0AndVariationalBounds

/-! ### Section 4: Algorithm 1 Epoch Phase Scheduler and Non-Vacuity Witnesses -/

section EpochPhaseScheduler

/-- Training phases of Algorithm 1 (`\label{algo:rig}`, `main.tex` lines 339–361). -/
inductive RIGPhase : Type
  | step0WarmUp | step1EstimateRedundancy | step2MaximizeObjective
  deriving DecidableEq, Repr

/-- **Algorithm 1 epoch phase scheduler (`\label{algo:rig}`, `main.tex` lines 339–361)**. -/
def rigEpochPhase (eW e1 e2 i : ℕ) : RIGPhase :=
  if i < eW then .step0WarmUp
  else if (i - eW) % (e1 + e2) < e1 then .step1EstimateRedundancy else .step2MaximizeObjective

/-- Definitional unfolding of `rigEpochPhase`. -/
lemma rigEpochPhase_def (eW e1 e2 i : ℕ) : rigEpochPhase eW e1 e2 i =
    if i < eW then .step0WarmUp
    else if (i - eW) % (e1 + e2) < e1 then .step1EstimateRedundancy
    else .step2MaximizeObjective := by rfl

/-- During warm-up ($i < e_w$), `rigEpochPhase` selects `.step0WarmUp`. -/
@[simp, grind =] theorem rigEpochPhase_of_lt {eW e1 e2 i : ℕ} (hi : i < eW) :
    rigEpochPhase eW e1 e2 i = .step0WarmUp := by rw [rigEpochPhase_def]; split_ifs; rfl

/-- After warm-up ($e_w \le i$), $(i - e_w) \bmod (e_1 + e_2) < e_1$ selects Step 1. -/
@[simp, grind =] theorem rigEpochPhase_of_mod_lt {eW e1 e2 i : ℕ} (hi : eW ≤ i)
    (hmod : (i - eW) % (e1 + e2) < e1) :
    rigEpochPhase eW e1 e2 i = .step1EstimateRedundancy := by
  rw [rigEpochPhase_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.2 hi)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hmod h)]

/-- After warm-up ($e_w \le i$), $e_1 \le (i - e_w) \bmod (e_1 + e_2)$ selects Step 2. -/
@[simp, grind =] theorem rigEpochPhase_of_le_mod {eW e1 e2 i : ℕ} (hi : eW ≤ i)
    (hmod : e1 ≤ (i - eW) % (e1 + e2)) :
    rigEpochPhase eW e1 e2 i = .step2MaximizeObjective := by
  rw [rigEpochPhase_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.2 hi)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.2 hmod))]

/-- Characterization of `.step0WarmUp` epochs. -/
@[simp, grind =] theorem rigEpochPhase_eq_step0WarmUp_iff (eW e1 e2 i : ℕ) :
    rigEpochPhase eW e1 e2 i = .step0WarmUp ↔ i < eW := by
  rw [rigEpochPhase_def]; split_ifs with h1 <;> simp [h1]

/-- Characterization of `.step1EstimateRedundancy` epochs. -/
@[simp, grind =] theorem rigEpochPhase_eq_step1EstimateRedundancy_iff (eW e1 e2 i : ℕ) :
    rigEpochPhase eW e1 e2 i = .step1EstimateRedundancy ↔
      eW ≤ i ∧ (i - eW) % (e1 + e2) < e1 := by
  rw [rigEpochPhase_def]; split_ifs with h1 h2 <;>
    [simp [not_le_of_gt h1]; simp [not_lt.1 h1, h2]; simp [not_lt.1 h1, h2]]

/-- Characterization of `.step2MaximizeObjective` epochs. -/
@[simp, grind =] theorem rigEpochPhase_eq_step2MaximizeObjective_iff (eW e1 e2 i : ℕ) :
    rigEpochPhase eW e1 e2 i = .step2MaximizeObjective ↔
      eW ≤ i ∧ e1 ≤ (i - eW) % (e1 + e2) := by
  rw [rigEpochPhase_def]; split_ifs with h1 h2 <;>
    [simp [not_le_of_gt h1]; simp [not_lt.1 h1, not_le_of_gt h2]; simp [not_lt.1 h1, not_lt.1 h2]]

/-- **Periodicity of the post-warm-up alternating schedule**:
advancing by $e_1 + e_2$ epochs preserves the training phase for $i \ge e_w$. -/
@[simp, grind =] theorem rigEpochPhase_add_period {eW e1 e2 i : ℕ} (hi : eW ≤ i) :
    rigEpochPhase eW e1 e2 (i + (e1 + e2)) = rigEpochPhase eW e1 e2 i := by
  rw [rigEpochPhase_def, rigEpochPhase_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.2 (le_trans hi (Nat.le_add_right _ _)))),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.2 hi)), Nat.sub_add_comm hi, Nat.add_mod_right]

/-- Multi-cycle periodicity of the post-warm-up alternating schedule. -/
theorem rigEpochPhase_add_mul_period {eW e1 e2 i : ℕ} (hi : eW ≤ i) (k : ℕ) :
    rigEpochPhase eW e1 e2 (i + k * (e1 + e2)) = rigEpochPhase eW e1 e2 i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc,
    rigEpochPhase_add_period (le_trans hi (Nat.le_add_right _ _)), ih]

end EpochPhaseScheduler

section Witnesses

/-- Concrete `Bool` non-vacuity witness for `step0CrossEntropyLoss` and
`two_branch_crossEntropy_rig_lower_bound`. -/
theorem exists_bool_step0_and_crossEntropy_rig_witness :
    ∃ (P : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure P)
      (qUnif : Bool → PMF Bool),
      step0CrossEntropyLoss coordY coordA P qUnif = Real.log 2 ∧
      0 < step0CrossEntropyLoss coordY coordA P qUnif ∧
      step0CrossEntropyLoss coordY (id ∘ coordA) P PMF.pure = 0 ∧
      rigObjectiveRV coordY coordA coordB P = 2 * Real.log 2 ∧
      0 < rigObjectiveRV coordY coordA coordB P ∧
      2 * shannonEntropyRVReal coordY P -
          (condCrossEntropyRVReal coordY (id ∘ coordA) P PMF.pure +
            condCrossEntropyRVReal coordY (id ∘ coordB) P PMF.pure) =
        rigObjectiveRV coordY coordA coordB P := by
  let μ : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let P : Measure (Bool × Bool × Bool) := jointLaw id id id μ
  have _ : IsProbabilityMeasure P := instIsProbabilityMeasureJointLaw id id id μ
  let qUnif : Bool → PMF Bool := fun _ ↦ PMF.uniformFintype Bool
  have hmid : Measurable (fun ω : Bool ↦ (id ω, id ω, id ω)) :=
    measurable_id.prodMk (measurable_id.prodMk measurable_id)
  have hY : P.map coordY = μ := by
    dsimp only [P]; rw [jointLaw_def, Measure.map_map measurable_coordY hmid]; exact Measure.map_id
  have hYA : P.map (fun z ↦ (coordY z, coordA z)) = μ.map (fun b ↦ (b, b)) := by
    dsimp only [P]; rw [jointLaw_def,
      Measure.map_map (measurable_coordY.prodMk measurable_coordA) hmid]; rfl
  have hYB : P.map (fun z ↦ (coordY z, coordB z)) = μ.map (fun b ↦ (b, b)) := by
    dsimp only [P]; rw [jointLaw_def,
      Measure.map_map (measurable_coordY.prodMk measurable_coordB) hmid]; rfl
  have hsing : ∀ y₀ z₀ : Bool,
      (μ.map fun b ↦ (b, b)) {(y₀, z₀)} = if y₀ = z₀ then (2 : ℝ≥0∞)⁻¹ else 0 := fun y₀ z₀ ↦ by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      measure_eq_sum_singleton]
    cases y₀ <;> cases z₀ <;> simp [μ, PMF.uniformFintype_apply]
  have hH_Y : shannonEntropyRVReal coordY P = Real.log 2 := by
    rw [shannonEntropyRVReal_def, hY, shannonEntropyReal_toMeasure,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_bool]; norm_num
  have hCE_pure (f : Bool × Bool × Bool → Bool)
      (hmap : P.map (fun z ↦ (coordY z, f z)) = μ.map (fun b ↦ (b, b))) :
      condCrossEntropyRVReal coordY (id ∘ f) P PMF.pure = 0 := by
    rw [condCrossEntropyRVReal_def, show (fun z ↦ (coordY z, (id ∘ f) z)) =
      fun z ↦ (coordY z, f z) from rfl, hmap, condCrossEntropyReal_def]
    exact Finset.sum_eq_zero fun z₀ _ ↦ Finset.sum_eq_zero fun y₀ _ ↦ by
      rw [Measure.real, hsing]; by_cases hyz : y₀ = z₀ <;> simp [hyz, PMF.pure_apply]
  have hCE_pureA := hCE_pure coordA hYA; have hCE_pureB := hCE_pure coordB hYB
  have hCE_unif : step0CrossEntropyLoss coordY coordA P qUnif = Real.log 2 := by
    rw [step0CrossEntropyLoss_def, condCrossEntropyRVReal_def, hYA, condCrossEntropyReal_def]
    simp_rw [Measure.real, hsing, qUnif, PMF.uniformFintype_apply, Fintype.card_bool,
      Nat.cast_ofNat, Fintype.sum_bool]; norm_num; rw [one_div, Real.log_inv]; ring
  have hmiA : (mutualInfoRV coordY coordA P).toReal = Real.log 2 := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal measurable_coordY.aemeasurable
      measurable_coordA.aemeasurable, hH_Y, condEntropyRVReal_def, hYA,
      show (fun b : Bool ↦ (b, b)) = fun b ↦ (id b, id b) from rfl, ← condEntropyRVReal_def,
      show condEntropyRVReal (id : Bool → Bool) (id : Bool → Bool) μ =
        condEntropyRVReal (id ∘ id) id μ from rfl,
      condEntropyRVReal_comp_self measurable_id measurable_id.aemeasurable, sub_zero]
  have hred : brojaRedundantInfo P = Real.log 2 := by
    refine le_antisymm ((brojaRedundantInfo_le_toReal_mutualInfoRV_first P).trans_eq hmiA) ?_
    have hae : ∀ᵐ z ∂P, (id : Bool → Bool) z.2.1 = (id : Bool → Bool) z.2.2 := by
      dsimp only [P]; rw [jointLaw_def, ae_map_iff hmid.aemeasurable MeasurableSet.of_discrete]
      exact Filter.Eventually.of_forall fun _ ↦ rfl
    have hint := le_intersectionInfo_of_ae_eq P hae
    change (mutualInfoRV coordY coordA P).toReal ≤ intersectionInfo P Bool at hint
    rw [hmiA] at hint; exact hint.trans (intersectionInfo_le_brojaRedundantInfo P Bool)
  have hrig : rigObjectiveRV coordY coordA coordB P = 2 * Real.log 2 := by
    have hjl : jointLaw coordY coordA coordB P = P := by
      dsimp only [P]; rw [jointLaw_def, jointLaw_def, Measure.map_map
        (measurable_coordY.prodMk (measurable_coordA.prodMk measurable_coordB)) hmid]; rfl
    rw [rigObjectiveRV_def, rigObjective_def, hjl, hmiA, hred]; ring
  refine ⟨P, inferInstance, qUnif, hCE_unif, hCE_unif ▸ Real.log_pos one_lt_two,
    by rw [step0CrossEntropyLoss_def]; exact hCE_pureA, hrig, by rw [hrig]; positivity, ?_⟩
  rw [hH_Y, hCE_pureA, hCE_pureB, hrig]; ring

/-- Concrete `Bool` non-vacuity witness for `conditionalInfoNCE_le_condMutualInfoRVReal`. -/
theorem exists_bool_conditionalInfoNCE_witness :
    ∃ (pY : PMF Bool) (pCond : Bool → PMF (Bool × Bool)) (phi : Bool → Bool → ℝ),
      0 < Real.log ((1 : ℕ) + 1 : ℝ) +
          expectedConditionalContrastiveLogRatio pY pCond phi id 1 ∧
        Real.log ((1 : ℕ) + 1 : ℝ) +
            expectedConditionalContrastiveLogRatio pY pCond phi id 1 <
          condMutualInfoRVReal coordA coordB coordY
            (conditionalJointPMF pY pCond).toMeasure ∧
        condMutualInfoRVReal coordA coordB coordY
          (conditionalJointPMF pY pCond).toMeasure = Real.log 2 := by
  let pY : PMF Bool := PMF.uniformFintype Bool
  let pCond : Bool → PMF (Bool × Bool) := fun _ ↦ (PMF.uniformFintype Bool).map fun b ↦ (b, b)
  let phi : Bool → Bool → ℝ := fun a b ↦ if a = b then 1 else 0
  have hp1 (y₀) : (pCond y₀).map Prod.fst = PMF.uniformFintype Bool := by
    dsimp only [pCond]; rw [PMF.map_comp]; exact PMF.map_id _
  have hp2 (y₀) : (pCond y₀).map Prod.snd = PMF.uniformFintype Bool := by
    dsimp only [pCond]; rw [PMF.map_comp]; exact PMF.map_id _
  have hcm : condMutualInfoRVReal coordA coordB coordY
      (conditionalJointPMF pY pCond).toMeasure = Real.log 2 := by
    rw [condMutualInfoRVReal_conditionalJointPMF]
    have hterm (y₀ : Bool) : pmfShannonEntropyReal ((pCond y₀).map Prod.fst) +
        pmfShannonEntropyReal ((pCond y₀).map Prod.snd) -
        pmfShannonEntropyReal (pCond y₀) = Real.log 2 := by
      rw [hp1 y₀, hp2 y₀, pmfShannonEntropyReal_map_of_injective _
        (fun _ _ h ↦ (Prod.ext_iff.1 h).1),
        (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl,
        Fintype.card_bool]; norm_num
    simp_rw [hterm, ← Finset.sum_mul, pY.sum_toReal_eq_one, one_mul]
  have hgp (y₀ a b : Bool) : (pCond y₀ (a, b)).toReal = if a = b then (2 : ℝ)⁻¹ else 0 := by
    dsimp only [pCond]; rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    cases a <;> cases b <;> simp [PMF.uniformFintype_apply]
  have hexp_val : expectedConditionalContrastiveLogRatio pY pCond phi id 1 =
      (2 : ℝ)⁻¹ * (-Real.log 2 + Real.log (Real.exp 1 / (Real.exp 1 + 1))) := by
    rw [expectedConditionalContrastiveLogRatio_def]
    have hinner (y₀ : Bool) : ∑ gp : Bool × Bool, (pCond y₀ gp).toReal *
          ∑ gNegs : Fin 1 → Bool, (∏ i : Fin 1, ((pCond y₀).map Prod.snd (gNegs i)).toReal) *
            conditionalContrastiveLogRatio phi id gp.1 gp.2 gNegs =
        (2 : ℝ)⁻¹ * (-Real.log 2 + Real.log (Real.exp 1 / (Real.exp 1 + 1))) := by
      rw [Fintype.sum_prod_type]
      simp_rw [hp2 y₀, PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
        Fin.prod_univ_one]
      have hsub (b : Bool) : ∑ gNegs : Fin 1 → Bool,
            (2 : ℝ)⁻¹ * conditionalContrastiveLogRatio phi id b b gNegs =
            (2 : ℝ)⁻¹ * (-Real.log 2 + Real.log (Real.exp 1 / (Real.exp 1 + 1))) := by
        let e : (Fin 1 → Bool) ≃ Bool := ⟨fun f ↦ f 0, fun x _ ↦ x,
          fun f ↦ by ext i; fin_cases i; rfl, fun _ ↦ rfl⟩
        rw [Fintype.sum_equiv e _ (fun c : Bool ↦ (2 : ℝ)⁻¹ *
            contrastiveLogRatio (phi b b) (fun _ : Fin 1 ↦ phi b c)) (fun f ↦ by
          have heq : (fun i : Fin 1 ↦ phi b (f i)) = fun _ ↦ phi b (f 0) :=
            funext fun i ↦ by fin_cases i; rfl
          simp [e, conditionalContrastiveLogRatio_def, heq])]
        have hhalf : Real.exp 1 / (Real.exp 1 + Real.exp 1) = (2 : ℝ)⁻¹ := by
          have := Real.exp_ne_zero 1; field_simp; ring
        have hcalc : ∑ c : Bool, (2 : ℝ)⁻¹ *
            contrastiveLogRatio (phi b b) (fun _ : Fin 1 ↦ phi b c) =
            (2 : ℝ)⁻¹ * Real.log (Real.exp 1 / (Real.exp 1 + 1)) +
              (2 : ℝ)⁻¹ * Real.log (Real.exp 1 / (Real.exp 1 + Real.exp 1)) := by
          cases b <;> simp [phi, contrastiveLogRatio_def]; ring
        rw [hcalc, hhalf, Real.log_inv]; ring
      simp_rw [Fintype.sum_bool, hgp y₀]; simp only [↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, zero_mul, add_zero, zero_add, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      rw [hsub false, hsub true]; ring
    simp_rw [hinner, ← Finset.sum_mul, pY.sum_toReal_eq_one, one_mul]
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 zero_lt_one
  refine ⟨pY, pCond, phi, ?_, ?_, hcm⟩
  · rw [hexp_val, Nat.cast_one, show Real.log (1 + 1 : ℝ) +
        (2 : ℝ)⁻¹ * (-Real.log 2 + Real.log (Real.exp 1 / (Real.exp 1 + 1))) =
        (2 : ℝ)⁻¹ * Real.log (2 * Real.exp 1 / (Real.exp 1 + 1)) by
      rw [show (1 + 1 : ℝ) = 2 by norm_num,
        Real.log_div (mul_pos two_pos (Real.exp_pos 1)).ne' (by positivity),
        Real.log_mul two_pos.ne' (Real.exp_pos 1).ne',
        Real.log_div (Real.exp_pos 1).ne' (by positivity)]; ring]
    exact mul_pos (by norm_num) (Real.log_pos (by rw [one_lt_div (by positivity)]; linarith))
  · rw [hexp_val, hcm, Nat.cast_one]
    have hlog_neg : Real.log (Real.exp 1 / (Real.exp 1 + 1)) < 0 :=
      Real.log_neg (div_pos (Real.exp_pos 1) (by positivity))
        ((div_lt_one (by positivity)).2 (by linarith))
    have h12 : Real.log (1 + 1 : ℝ) = Real.log 2 := by norm_num
    linarith [Real.log_pos one_lt_two]

end Witnesses

end Papers.arxiv_2512_06154

end
