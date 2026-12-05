module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław M. S. Halkiewicz, "Compatibility
   and Exclusivity of Loss Functions under Statistical Optimality", arXiv:2507.12447v5,
   https://arxiv.org/abs/2507.12447. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Decision.Risk.Basic

/-!
# Decision-Theoretic Setup: Models, Rules, Losses, Risks, and Optimality Operators

Section 2 (`\label{sec:setup}`) of Halkiewicz (`arXiv:2507.12447v5`,
`metrika-manuscript.tex`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): `DominatedModel` (`law`, `kernel`),
`DecisionRule`, `DecisionRuleAE`, `Loss`, risk functionals (`risk`, `riskReal`, `worstCaseRisk`)
with Mathlib `ProbabilityTheory.{avgRisk,bayesRisk,minimaxRisk}` bridges, optimality operators
(`OptimalityOperator`, `posteriorRisk`, `posteriorBayesOptimality`, `fixedLawBayesOptimality`,
`oracleOptimality`, `minimaxOptimality`), and `exists_dominatedModel_and_loss_witness`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2507_12447

/-! ### Dominated statistical model (`\label{sec:setup}`) -/

/-- A statistical model $\{P_\theta : \theta \in \Theta\}$ on $(\mathcal{X}, \mathcal{F})$
dominated by a $\sigma$-finite measure $\mu$ with jointly measurable densities $f(x; \theta)$. -/
structure DominatedModel where
  /-- Parameter space $\Theta$. -/
  Θ : Type*
  /-- Measurable space on $\Theta$. -/
  [mΘ : MeasurableSpace Θ]
  /-- Sample space $\mathcal{X}$. -/
  𝒳 : Type*
  /-- Measurable space on $\mathcal{X}$. -/
  [m𝒳 : MeasurableSpace 𝒳]
  /-- Dominating $\sigma$-finite measure $\mu$ on $\mathcal{X}$. -/
  μ : Measure 𝒳
  [hμ : SigmaFinite μ]
  /-- Jointly measurable density family $f(x; \theta)$. -/
  density : 𝒳 → Θ → ℝ
  measurable_density : Measurable (Function.uncurry density)
  nonneg_density : ∀ x : 𝒳, ∀ θ : Θ, 0 ≤ density x θ
  isProbabilityMeasure_law :
    ∀ θ : Θ, IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (density x θ)))

instance instMeasurableSpaceDominatedModelParam (M : DominatedModel) : MeasurableSpace M.Θ :=
  M.mΘ
instance instMeasurableSpaceDominatedModel (M : DominatedModel) : MeasurableSpace M.𝒳 := M.m𝒳
instance instSigmaFiniteDominatedModel (M : DominatedModel) : SigmaFinite M.μ := M.hμ

/-- The sampling distribution $P_\theta$ induced by a dominated statistical model at $\theta$. -/
noncomputable def DominatedModel.law (M : DominatedModel) (θ : M.Θ) : Measure M.𝒳 :=
  M.μ.withDensity (fun x ↦ ENNReal.ofReal (M.density x θ))
theorem DominatedModel.law_def (M : DominatedModel) (θ : M.Θ) :
    M.law θ = M.μ.withDensity (fun x ↦ ENNReal.ofReal (M.density x θ)) := by
  unfold DominatedModel.law; rfl

instance instIsProbabilityMeasureDominatedModelLaw (M : DominatedModel) (θ : M.Θ) :
    IsProbabilityMeasure (M.law θ) := by
  rw [DominatedModel.law_def]; exact M.isProbabilityMeasure_law θ

/-- Markov kernel $\theta \mapsto P_\theta$ associated to a dominated statistical model. -/
noncomputable def DominatedModel.kernel (M : DominatedModel) :
    ProbabilityTheory.Kernel M.Θ M.𝒳 where
  toFun θ := M.law θ
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hfun : (fun θ : M.Θ ↦ M.law θ s) = fun θ : M.Θ ↦
        ∫⁻ x : M.𝒳, s.indicator (fun x ↦ ENNReal.ofReal (M.density x θ)) x ∂M.μ := by
      ext θ; rw [DominatedModel.law_def, withDensity_apply _ hs, lintegral_indicator hs]
    have hker : (fun θ : M.Θ ↦
        ∫⁻ x : M.𝒳, s.indicator (fun x ↦ ENNReal.ofReal (M.density x θ)) x ∂M.μ) =
        fun θ : M.Θ ↦ ∫⁻ x : M.𝒳, (Set.univ ×ˢ s).indicator
          (fun p : M.Θ × M.𝒳 ↦ ENNReal.ofReal (M.density p.2 p.1)) (θ, x) ∂M.μ := by
      ext θ; refine lintegral_congr fun x ↦ ?_; by_cases hx : x ∈ s <;> simp [hx]
    rw [hfun, hker]
    have hdens : Measurable (fun p : M.Θ × M.𝒳 ↦ ENNReal.ofReal (M.density p.2 p.1)) :=
      (M.measurable_density.comp (measurable_snd.prodMk measurable_fst)).ennreal_ofReal
    exact (hdens.indicator (MeasurableSet.univ.prod hs)).lintegral_prod_right'
@[simp]
theorem DominatedModel.kernel_apply (M : DominatedModel) (θ : M.Θ) :
    M.kernel θ = M.law θ := by unfold DominatedModel.kernel; rfl

instance instIsMarkovKernelDominatedModel (M : DominatedModel) :
    ProbabilityTheory.IsMarkovKernel M.kernel := ⟨fun θ ↦ M.isProbabilityMeasure_law θ⟩

/-! ### Decision rules and almost-everywhere classes (`\label{sec:setup}`) -/

/-- A measurable decision rule $\delta : \mathcal{X} \to \mathcal{A}$ (`\label{sec:setup}`). -/
@[ext]
structure DecisionRule (𝒳 : Type*) [MeasurableSpace 𝒳] (𝓐 : Type*) [MeasurableSpace 𝓐] where
  /-- Underlying measurable map $\mathcal{X} \to \mathcal{A}$. -/
  toFun : 𝒳 → 𝓐
  measurable_toFun : Measurable toFun

instance {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓐 : Type*} [MeasurableSpace 𝓐] :
    CoeFun (DecisionRule 𝒳 𝓐) (fun _ ↦ 𝒳 → 𝓐) where coe := DecisionRule.toFun

/-- Constant decision rule $\delta(x) \equiv a$. -/
def DecisionRule.const (𝒳 : Type*) [MeasurableSpace 𝒳] {𝓐 : Type*} [MeasurableSpace 𝓐]
    (a : 𝓐) : DecisionRule 𝒳 𝓐 :=
  ⟨fun _ ↦ a, measurable_const⟩
@[simp]
theorem DecisionRule.const_apply (𝒳 : Type*) [MeasurableSpace 𝒳] {𝓐 : Type*}
    [MeasurableSpace 𝓐] (a : 𝓐) (x : 𝒳) :
    DecisionRule.const 𝒳 a x = a := by unfold DecisionRule.const; rfl

/-- Post-composition of a decision rule with a measurable map $\pi : \mathcal{A} \to
\mathcal{B}$. -/
def DecisionRule.comp {𝒳 𝓐 𝓑 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝓐]
    [MeasurableSpace 𝓑] (δ : DecisionRule 𝒳 𝓐) (π : 𝓐 → 𝓑) (hπ : Measurable π) :
    DecisionRule 𝒳 𝓑 :=
  ⟨fun x ↦ π (δ x), hπ.comp δ.measurable_toFun⟩
@[simp]
theorem DecisionRule.comp_apply {𝒳 𝓐 𝓑 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝓐]
    [MeasurableSpace 𝓑] (δ : DecisionRule 𝒳 𝓐) (π : 𝓐 → 𝓑) (hπ : Measurable π) (x : 𝒳) :
    δ.comp π hπ x = π (δ x) := by unfold DecisionRule.comp; rfl

section DecisionRules

variable {𝒳 𝓐 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝓐]

@[simp]
theorem DecisionRule.coe_mk (f : 𝒳 → 𝓐) (hf : Measurable f) :
    ((⟨f, hf⟩ : DecisionRule 𝒳 𝓐) : 𝒳 → 𝓐) = f := rfl

/-- The $P$-almost-everywhere equality setoid on decision rules $\mathcal{X} \to \mathcal{A}$. -/
def DecisionRule.aeSetoid (P : Measure 𝒳) : Setoid (DecisionRule 𝒳 𝓐) where
  r δ₁ δ₂ := (δ₁ : 𝒳 → 𝓐) =ᵐ[P] δ₂
  iseqv := ⟨fun _ ↦ EventuallyEq.rfl, fun h ↦ h.symm, fun h₁₂ h₂₃ ↦ h₁₂.trans h₂₃⟩
theorem DecisionRule.aeSetoid_iff {P : Measure 𝒳} {δ₁ δ₂ : DecisionRule 𝒳 𝓐} :
    (DecisionRule.aeSetoid P).r δ₁ δ₂ ↔ (δ₁ : 𝒳 → 𝓐) =ᵐ[P] δ₂ := by
  unfold DecisionRule.aeSetoid; rfl

end DecisionRules

/-- Decision rules $\mathcal{X} \to \mathcal{A}$ identified up to $P$-a.e. equality. -/
abbrev DecisionRuleAE {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    (𝓐 : Type*) [MeasurableSpace 𝓐] :=
  Quotient (DecisionRule.aeSetoid (𝓐 := 𝓐) P)

section DecisionRulesAE

variable {𝒳 𝓐 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝓐]

/-- Quotient projection of a measurable decision rule into `DecisionRuleAE P 𝓐`. -/
def DecisionRule.toAE (P : Measure 𝒳) (δ : DecisionRule 𝒳 𝓐) : DecisionRuleAE P 𝓐 :=
  Quotient.mk _ δ
theorem DecisionRule.toAE_def (P : Measure 𝒳) (δ : DecisionRule 𝒳 𝓐) :
    δ.toAE P = Quotient.mk (DecisionRule.aeSetoid (𝓐 := 𝓐) P) δ := by
  unfold DecisionRule.toAE; rfl

theorem DecisionRule.toAE_eq_iff {P : Measure 𝒳} {δ₁ δ₂ : DecisionRule 𝒳 𝓐} :
    δ₁.toAE P = δ₂.toAE P ↔ (δ₁ : 𝒳 → 𝓐) =ᵐ[P] δ₂ := by
  rw [DecisionRule.toAE_def, DecisionRule.toAE_def, Quotient.eq, DecisionRule.aeSetoid_iff]

@[elab_as_elim]
theorem DecisionRuleAE.inductionOn {P : Measure 𝒳} {motive : DecisionRuleAE P 𝓐 → Prop}
    (d : DecisionRuleAE P 𝓐) (h : ∀ δ : DecisionRule 𝒳 𝓐, motive (δ.toAE P)) : motive d :=
  Quotient.inductionOn d fun δ ↦ by simpa only [DecisionRule.toAE_def] using h δ

end DecisionRulesAE

/-- Post-composition of an a.e. decision-rule class with a measurable map $\pi : \mathcal{A} \to
\mathcal{B}$. -/
def DecisionRuleAE.comp {𝒳 𝓐 𝓑 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝓐]
    [MeasurableSpace 𝓑] {P : Measure 𝒳} (π : 𝓐 → 𝓑) (hπ : Measurable π)
    (d : DecisionRuleAE P 𝓐) : DecisionRuleAE (𝓐 := 𝓑) P :=
  Quotient.liftOn d (fun δ ↦ (δ.comp π hπ).toAE P) fun δ₁ δ₂ h ↦ by
    rw [DecisionRule.toAE_eq_iff]
    filter_upwards [DecisionRule.aeSetoid_iff.mp h] with x hx; simp [hx]
@[simp]
theorem DecisionRuleAE.comp_toAE {𝒳 𝓐 𝓑 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝓐]
    [MeasurableSpace 𝓑] (P : Measure 𝒳) (π : 𝓐 → 𝓑) (hπ : Measurable π)
    (δ : DecisionRule 𝒳 𝓐) : DecisionRuleAE.comp π hπ (δ.toAE P) = (δ.comp π hπ).toAE P := by
  unfold DecisionRuleAE.comp DecisionRule.toAE; rfl

/-! ### Loss functions (`\label{sec:setup}`) -/

/-- A loss $L : \Theta \times \mathcal{A} \to [0, \infty)$ that is jointly measurable,
non-negative, and continuous in the action argument $a$ for every $\theta$ (`\label{sec:setup}`). -/
@[ext]
structure Loss (Θ : Type*) [MeasurableSpace Θ]
    (𝓐 : Type*) [MeasurableSpace 𝓐] [TopologicalSpace 𝓐] where
  /-- Evaluation map $L(\theta, a)$ on $\Theta \times \mathcal{A}$. -/
  toFun : Θ → 𝓐 → ℝ
  measurable_toFun : Measurable (Function.uncurry toFun)
  nonneg : ∀ θ : Θ, ∀ a : 𝓐, 0 ≤ toFun θ a
  continuous_snd : ∀ θ : Θ, Continuous (toFun θ)

instance {Θ : Type*} [MeasurableSpace Θ] {𝓐 : Type*} [MeasurableSpace 𝓐]
    [TopologicalSpace 𝓐] : CoeFun (Loss Θ 𝓐) (fun _ ↦ Θ → 𝓐 → ℝ) where coe := Loss.toFun

section LossOperations

variable {Θ : Type*} [MeasurableSpace Θ]
variable {𝓐 : Type*} [MeasurableSpace 𝓐] [TopologicalSpace 𝓐]

@[simp]
theorem Loss.coe_mk (f : Θ → 𝓐 → ℝ) (hm : Measurable (Function.uncurry f))
    (hnn : ∀ θ a, 0 ≤ f θ a) (hc : ∀ θ, Continuous (f θ)) :
    ((⟨f, hm, hnn, hc⟩ : Loss Θ 𝓐) : Θ → 𝓐 → ℝ) = f := rfl

theorem Loss.measurable_eval (L : Loss Θ 𝓐) (θ : Θ) : Measurable (L θ) :=
  L.measurable_toFun.comp (measurable_const.prodMk measurable_id)

theorem Loss.measurable_fst_eval (L : Loss Θ 𝓐) (a : 𝓐) : Measurable (fun θ : Θ ↦ L θ a) :=
  L.measurable_toFun.comp (measurable_id.prodMk measurable_const)

/-- Positive scalar multiplication $c \cdot L$ ($c > 0$) on loss functions. -/
def Loss.smulPos (c : ℝ) (hc : 0 < c) (L : Loss Θ 𝓐) : Loss Θ 𝓐 :=
  ⟨fun θ a ↦ c * L θ a, L.measurable_toFun.const_mul c,
    fun θ a ↦ mul_nonneg hc.le (L.nonneg θ a), fun θ ↦ continuous_const.mul (L.continuous_snd θ)⟩
@[simp]
theorem Loss.smulPos_apply (c : ℝ) (hc : 0 < c) (L : Loss Θ 𝓐) (θ : Θ) (a : 𝓐) :
    L.smulPos c hc θ a = c * L θ a := by unfold Loss.smulPos; rfl

/-- Pointwise addition $L_1 + L_2$ of loss functions. -/
def Loss.addLoss (L₁ L₂ : Loss Θ 𝓐) : Loss Θ 𝓐 :=
  ⟨fun θ a ↦ L₁ θ a + L₂ θ a, L₁.measurable_toFun.add L₂.measurable_toFun,
    fun θ a ↦ add_nonneg (L₁.nonneg θ a) (L₂.nonneg θ a),
    fun θ ↦ (L₁.continuous_snd θ).add (L₂.continuous_snd θ)⟩
@[simp]
theorem Loss.addLoss_apply (L₁ L₂ : Loss Θ 𝓐) (θ : Θ) (a : 𝓐) :
    L₁.addLoss L₂ θ a = L₁ θ a + L₂ θ a := by unfold Loss.addLoss; rfl

/-- Convex combination $(1 - \alpha) L_0 + \alpha L_1$ ($\alpha \in [0, 1]$) of losses. -/
def Loss.convexComb (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (L₀ L₁ : Loss Θ 𝓐) : Loss Θ 𝓐 :=
  ⟨fun θ a ↦ (1 - α) * L₀ θ a + α * L₁ θ a,
    (L₀.measurable_toFun.const_mul (1 - α)).add (L₁.measurable_toFun.const_mul α),
    fun θ a ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr hα₁) (L₀.nonneg θ a))
      (mul_nonneg hα₀ (L₁.nonneg θ a)),
    fun θ ↦ (continuous_const.mul (L₀.continuous_snd θ)).add
      (continuous_const.mul (L₁.continuous_snd θ))⟩
@[simp]
theorem Loss.convexComb_apply (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (L₀ L₁ : Loss Θ 𝓐)
    (θ : Θ) (a : 𝓐) : Loss.convexComb α hα₀ hα₁ L₀ L₁ θ a = (1 - α) * L₀ θ a + α * L₁ θ a := by
  unfold Loss.convexComb; rfl

/-- Non-negative parameter-dependent shift $L(\theta, a) + h(\theta)$ of a loss function. -/
def Loss.addShift (L : Loss Θ 𝓐) (h : Θ → ℝ) (hm : Measurable h) (hnn : ∀ θ, 0 ≤ h θ) :
    Loss Θ 𝓐 :=
  ⟨fun θ a ↦ L θ a + h θ, L.measurable_toFun.add (hm.comp measurable_fst),
    fun θ a ↦ add_nonneg (L.nonneg θ a) (hnn θ), fun θ ↦ (L.continuous_snd θ).add continuous_const⟩
@[simp]
theorem Loss.addShift_apply (L : Loss Θ 𝓐) (h : Θ → ℝ) (hm : Measurable h)
    (hnn : ∀ θ, 0 ≤ h θ) (θ : Θ) (a : 𝓐) :
    L.addShift h hm hnn θ a = L θ a + h θ := by unfold Loss.addShift; rfl

end LossOperations

/-! ### Risk functionals and Mathlib decision-theoretic bridges -/

section Risk

variable {Θ 𝒳 𝓐 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
variable [MeasurableSpace 𝓐] [TopologicalSpace 𝓐]

/-- Frequentist risk $R_L(\theta, \delta) := \mathbb{E}_\theta[L(\theta, \delta(X))] \in
[0, \infty]$ (`\label{sec:setup}`). -/
noncomputable def risk (P : Θ → Measure 𝒳) (L : Loss Θ 𝓐) (δ : DecisionRule 𝒳 𝓐)
    (θ : Θ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (L θ (δ x)) ∂(P θ)
theorem risk_def (P : Θ → Measure 𝒳) (L : Loss Θ 𝓐) (δ : DecisionRule 𝒳 𝓐) (θ : Θ) :
    risk P L δ θ = ∫⁻ x, ENNReal.ofReal (L θ (δ x)) ∂(P θ) := by unfold risk; rfl

@[simp]
theorem risk_smulPos (P : Θ → Measure 𝒳) (c : ℝ) (hc : 0 < c) (L : Loss Θ 𝓐)
    (δ : DecisionRule 𝒳 𝓐) (θ : Θ) :
    risk P (L.smulPos c hc) δ θ = ENNReal.ofReal c * risk P L δ θ := by
  rw [risk_def, risk_def]; simp only [Loss.smulPos_apply, ENNReal.ofReal_mul hc.le]
  exact lintegral_const_mul (ENNReal.ofReal c)
    ((L.measurable_eval θ).comp δ.measurable_toFun).ennreal_ofReal

theorem risk_addShift (P : Θ → Measure 𝒳) (hP : ∀ θ, IsProbabilityMeasure (P θ))
    (L : Loss Θ 𝓐) (h : Θ → ℝ) (hm : Measurable h) (hnn : ∀ θ, 0 ≤ h θ)
    (δ : DecisionRule 𝒳 𝓐) (θ : Θ) :
    risk P (L.addShift h hm hnn) δ θ = risk P L δ θ + ENNReal.ofReal (h θ) := by
  have hprob := hP θ; rw [risk_def, risk_def]
  have hadd : (fun x : 𝒳 ↦ ENNReal.ofReal ((L.addShift h hm hnn) θ (δ x))) =
      fun x : 𝒳 ↦ ENNReal.ofReal (L θ (δ x)) + ENNReal.ofReal (h θ) := by
    ext x; simp only [Loss.addShift_apply]; exact ENNReal.ofReal_add (L.nonneg θ (δ x)) (hnn θ)
  rw [hadd, lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- Real-valued Bochner risk functional $\int L(\theta, \delta(x))\, dP_\theta(x)$. -/
noncomputable def riskReal (P : Θ → Measure 𝒳) (L : Loss Θ 𝓐) (δ : DecisionRule 𝒳 𝓐)
    (θ : Θ) : ℝ := ∫ x, L θ (δ x) ∂(P θ)
theorem riskReal_def (P : Θ → Measure 𝒳) (L : Loss Θ 𝓐) (δ : DecisionRule 𝒳 𝓐) (θ : Θ) :
    riskReal P L δ θ = ∫ x, L θ (δ x) ∂(P θ) := by unfold riskReal; rfl

theorem risk_eq_ofReal_riskReal (P : Θ → Measure 𝒳) (L : Loss Θ 𝓐) (δ : DecisionRule 𝒳 𝓐)
    (θ : Θ) (hint : Integrable (fun x ↦ L θ (δ x)) (P θ)) :
    risk P L δ θ = ENNReal.ofReal (riskReal P L δ θ) := by
  rw [risk_def, riskReal_def, ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x ↦ L.nonneg θ (δ x))]

/-- Worst-case risk $\sup_{\theta \in \Theta} R_L(\theta, \delta) \in [0, \infty]$. -/
noncomputable def worstCaseRisk (P : Θ → Measure 𝒳) (L : Loss Θ 𝓐)
    (δ : DecisionRule 𝒳 𝓐) : ℝ≥0∞ := ⨆ θ : Θ, risk P L δ θ
theorem worstCaseRisk_def (P : Θ → Measure 𝒳) (L : Loss Θ 𝓐) (δ : DecisionRule 𝒳 𝓐) :
    worstCaseRisk P L δ = ⨆ θ : Θ, risk P L δ θ := by unfold worstCaseRisk; rfl

theorem worstCaseRisk_smulPos (P : Θ → Measure 𝒳) (c : ℝ) (hc : 0 < c)
    (L : Loss Θ 𝓐) (δ : DecisionRule 𝒳 𝓐) :
    worstCaseRisk P (L.smulPos c hc) δ = ENNReal.ofReal c * worstCaseRisk P L δ := by
  rw [worstCaseRisk_def, worstCaseRisk_def, ENNReal.mul_iSup]; simp only [risk_smulPos]

/-- Bridge from `ProbabilityTheory.avgRisk` for `Kernel.deterministic δ` to
$\int_\Theta R_L(\theta, \delta)\, d\pi(\theta)$. -/
theorem avgRisk_eq_lintegral_risk (P : ProbabilityTheory.Kernel Θ 𝒳)
    (π : Measure Θ) (L : Loss Θ 𝓐) (δ : DecisionRule 𝒳 𝓐) :
    ProbabilityTheory.avgRisk (fun θ a ↦ ENNReal.ofReal (L θ a)) P
        (ProbabilityTheory.Kernel.deterministic δ δ.measurable_toFun) π =
      ∫⁻ θ, risk (fun θ ↦ P θ) L δ θ ∂π := by
  rw [ProbabilityTheory.avgRisk]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_); dsimp only
  rw [ProbabilityTheory.Kernel.deterministic_comp_eq_map,
    ProbabilityTheory.Kernel.map_apply _ δ.measurable_toFun,
    lintegral_map (f := fun a : 𝓐 ↦ ENNReal.ofReal (L θ a))
      (L.measurable_eval θ).ennreal_ofReal δ.measurable_toFun, risk_def]

/-- Bridge from `ProbabilityTheory.bayesRisk` to the integrated frequentist risk of $\delta$. -/
theorem bayesRisk_le_lintegral_risk (P : ProbabilityTheory.Kernel Θ 𝒳)
    (π : Measure Θ) (L : Loss Θ 𝓐) (δ : DecisionRule 𝒳 𝓐) :
    ProbabilityTheory.bayesRisk (fun θ a ↦ ENNReal.ofReal (L θ a)) P π ≤
      ∫⁻ θ, risk (fun θ ↦ P θ) L δ θ ∂π := by
  rw [← avgRisk_eq_lintegral_risk]; exact ProbabilityTheory.bayesRisk_le_avgRisk _ P _ π

/-- Bridge from `ProbabilityTheory.minimaxRisk` to `worstCaseRisk` for a rule $\delta$. -/
theorem minimaxRisk_le_worstCaseRisk (P : ProbabilityTheory.Kernel Θ 𝒳)
    (L : Loss Θ 𝓐) (δ : DecisionRule 𝒳 𝓐) :
    ProbabilityTheory.minimaxRisk (fun θ a ↦ ENNReal.ofReal (L θ a)) P ≤
      worstCaseRisk (fun θ ↦ P θ) L δ := by
  let κ : ProbabilityTheory.Kernel 𝒳 𝓐 :=
    ProbabilityTheory.Kernel.deterministic δ δ.measurable_toFun
  have hκ : ProbabilityTheory.IsMarkovKernel κ := inferInstance
  refine (iInf₂_le κ hκ).trans (iSup_le fun θ ↦ ?_)
  rw [ProbabilityTheory.Kernel.deterministic_comp_eq_map,
    ProbabilityTheory.Kernel.map_apply _ δ.measurable_toFun,
    lintegral_map (f := fun a : 𝓐 ↦ ENNReal.ofReal (L θ a))
      (L.measurable_eval θ).ennreal_ofReal δ.measurable_toFun, ← risk_def, worstCaseRisk_def]
  exact le_iSup (fun t ↦ risk (fun u ↦ P u) L δ t) θ

end Risk

/-! ### Optimality operators (`\label{def:optimality}`, `\label{eq:posterior-bayes}`) -/

/-- An abstract optimality operator $\mathcal{O} : \mathscr{L} \to 2^{\mathscr{D}}$
(`\label{def:optimality}`). -/
abbrev OptimalityOperator (LType DType : Type*) : Type _ := LType → Set DType

section Optimality

variable {Θ 𝓐 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓐] [TopologicalSpace 𝓐]

/-- Posterior expected loss $\int_\Theta L(\theta, a)\, \Pi_x(d\theta) \in [0, \infty]$
(`\label{eq:posterior-bayes}`). -/
noncomputable def posteriorRisk {𝒳 : Type*} (π_post : 𝒳 → Measure Θ) (L : Loss Θ 𝓐)
    (x : 𝒳) (a : 𝓐) : ℝ≥0∞ := ∫⁻ θ, ENNReal.ofReal (L θ a) ∂(π_post x)
theorem posteriorRisk_def {𝒳 : Type*} (π_post : 𝒳 → Measure Θ) (L : Loss Θ 𝓐) (x : 𝒳)
    (a : 𝓐) : posteriorRisk π_post L x a = ∫⁻ θ, ENNReal.ofReal (L θ a) ∂(π_post x) := by
  unfold posteriorRisk; rfl

@[simp]
theorem posteriorRisk_smulPos {𝒳 : Type*} (π_post : 𝒳 → Measure Θ) (c : ℝ) (hc : 0 < c)
    (L : Loss Θ 𝓐) (x : 𝒳) (a : 𝓐) :
    posteriorRisk π_post (L.smulPos c hc) x a = ENNReal.ofReal c * posteriorRisk π_post L x a := by
  rw [posteriorRisk_def, posteriorRisk_def]; simp only [Loss.smulPos_apply,
    ENNReal.ofReal_mul hc.le]
  exact lintegral_const_mul (ENNReal.ofReal c) (L.measurable_fst_eval a).ennreal_ofReal

theorem posteriorRisk_addShift {𝒳 : Type*} (π_post : 𝒳 → Measure Θ) (L : Loss Θ 𝓐)
    (h : Θ → ℝ) (hm : Measurable h) (hnn : ∀ θ, 0 ≤ h θ) (x : 𝒳) (a : 𝓐) :
    posteriorRisk π_post (L.addShift h hm hnn) x a =
      posteriorRisk π_post L x a + ∫⁻ θ, ENNReal.ofReal (h θ) ∂(π_post x) := by
  rw [posteriorRisk_def, posteriorRisk_def]
  have hadd : (fun θ : Θ ↦ ENNReal.ofReal ((L.addShift h hm hnn) θ a)) =
      fun θ : Θ ↦ ENNReal.ofReal (L θ a) + ENNReal.ofReal (h θ) := by
    ext θ; simp only [Loss.addShift_apply]; exact ENNReal.ofReal_add (L.nonneg θ a) (hnn θ)
  rw [hadd, lintegral_add_right _ hm.ennreal_ofReal]

theorem posteriorRisk_addLoss {𝒳 : Type*} (π_post : 𝒳 → Measure Θ) (L₁ L₂ : Loss Θ 𝓐)
    (x : 𝒳) (a : 𝓐) :
    posteriorRisk π_post (L₁.addLoss L₂) x a =
      posteriorRisk π_post L₁ x a + posteriorRisk π_post L₂ x a := by
  rw [posteriorRisk_def, posteriorRisk_def, posteriorRisk_def]
  have hadd : (fun θ : Θ ↦ ENNReal.ofReal ((L₁.addLoss L₂) θ a)) =
      fun θ : Θ ↦ ENNReal.ofReal (L₁ θ a) + ENNReal.ofReal (L₂ θ a) := by
    ext θ; simp only [Loss.addLoss_apply]; exact ENNReal.ofReal_add (L₁.nonneg θ a) (L₂.nonneg θ a)
  rw [hadd, lintegral_add_right _ (L₂.measurable_fst_eval a).ennreal_ofReal]

/-- Fixed-law Bayes optimality $\mathcal{O}_Q(L) = \arg\min_{a \in S} \int L(\theta, a)\,Q(d\theta)$
for uninformative observations (`\label{sec:setup}`). -/
noncomputable def fixedLawBayesOptimality (Q : Measure Θ) (S : Set 𝓐) :
    OptimalityOperator (Loss Θ 𝓐) 𝓐 :=
  fun L ↦ {a ∈ S | ∀ a' ∈ S, (∫⁻ θ, ENNReal.ofReal (L θ a) ∂Q) ≤ ∫⁻ θ, ENNReal.ofReal (L θ a') ∂Q}
theorem mem_fixedLawBayesOptimality_iff {Q : Measure Θ} {S : Set 𝓐} {L : Loss Θ 𝓐} {a : 𝓐} :
    a ∈ fixedLawBayesOptimality Q S L ↔
      a ∈ S ∧ ∀ a' ∈ S, (∫⁻ θ, ENNReal.ofReal (L θ a) ∂Q) ≤ ∫⁻ θ, ENNReal.ofReal (L θ a') ∂Q := by
  unfold fixedLawBayesOptimality; rfl

section WithSampleSpace

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Posterior Bayes optimality $\mathcal{O}_\Pi$ (`\label{eq:posterior-bayes}`): $P_X$-a.e.
classes $\delta \in \mathscr{D}$ minimizing $\int L(\theta, a)\,\Pi_x(d\theta)$ over $a \in
\mathcal{A}$ for $P_X$-a.e. $x$. -/
noncomputable def posteriorBayesOptimality (P_X : Measure 𝒳) (π_post : 𝒳 → Measure Θ)
    (D : Set (DecisionRuleAE P_X 𝓐)) : OptimalityOperator (Loss Θ 𝓐) (DecisionRuleAE P_X 𝓐) :=
  fun L ↦ {d ∈ D | ∃ δ : DecisionRule 𝒳 𝓐, δ.toAE P_X = d ∧
    ∀ᵐ x ∂P_X, ∀ a : 𝓐, posteriorRisk π_post L x (δ x) ≤ posteriorRisk π_post L x a}
theorem mem_posteriorBayesOptimality_iff {P_X : Measure 𝒳} {π_post : 𝒳 → Measure Θ}
    {D : Set (DecisionRuleAE P_X 𝓐)} {L : Loss Θ 𝓐} {d : DecisionRuleAE P_X 𝓐} :
    d ∈ posteriorBayesOptimality P_X π_post D L ↔ d ∈ D ∧ ∃ δ : DecisionRule 𝒳 𝓐,
      δ.toAE P_X = d ∧
        ∀ᵐ x ∂P_X, ∀ a : 𝓐, posteriorRisk π_post L x (δ x) ≤ posteriorRisk π_post L x a := by
  unfold posteriorBayesOptimality; rfl

theorem toAE_mem_posteriorBayesOptimality_iff {P_X : Measure 𝒳} {π_post : 𝒳 → Measure Θ}
    {D : Set (DecisionRuleAE P_X 𝓐)} {L : Loss Θ 𝓐} {δ : DecisionRule 𝒳 𝓐} :
    δ.toAE P_X ∈ posteriorBayesOptimality P_X π_post D L ↔ δ.toAE P_X ∈ D ∧
      ∀ᵐ x ∂P_X, ∀ a : 𝓐, posteriorRisk π_post L x (δ x) ≤ posteriorRisk π_post L x a := by
  rw [mem_posteriorBayesOptimality_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨δ, rfl, h⟩⟩
  rintro ⟨δ', hEq, hmin⟩
  have hae : (δ' : 𝒳 → 𝓐) =ᵐ[P_X] δ := DecisionRule.toAE_eq_iff.mp hEq
  filter_upwards [hae, hmin] with x hx hminx a; rw [← hx]; exact hminx a

/-- Oracle optimality over $\mathscr{D}_0 \subseteq \mathscr{D}$: $\delta \in \mathscr{D}_0$
with $R_L(\theta, \delta) \le R_L(\theta, \delta')$ for all $\theta, \delta'$. -/
noncomputable def oracleOptimality (P : Θ → Measure 𝒳) (D₀ : Set (DecisionRule 𝒳 𝓐)) :
    OptimalityOperator (Loss Θ 𝓐) (DecisionRule 𝒳 𝓐) :=
  fun L ↦ {δ ∈ D₀ | ∀ δ' ∈ D₀, ∀ θ : Θ, risk P L δ θ ≤ risk P L δ' θ}
theorem mem_oracleOptimality_iff {P : Θ → Measure 𝒳} {D₀ : Set (DecisionRule 𝒳 𝓐)}
    {L : Loss Θ 𝓐} {δ : DecisionRule 𝒳 𝓐} :
    δ ∈ oracleOptimality P D₀ L ↔
      δ ∈ D₀ ∧ ∀ δ' ∈ D₀, ∀ θ : Θ, risk P L δ θ ≤ risk P L δ' θ := by
  unfold oracleOptimality; rfl

/-- Minimax optimality over $\mathscr{D}_0 \subseteq \mathscr{D}$: minimizers of
$\sup_{\theta \in \Theta} R_L(\theta, \delta)$. -/
noncomputable def minimaxOptimality (P : Θ → Measure 𝒳) (D₀ : Set (DecisionRule 𝒳 𝓐)) :
    OptimalityOperator (Loss Θ 𝓐) (DecisionRule 𝒳 𝓐) :=
  fun L ↦ {δ ∈ D₀ | ∀ δ' ∈ D₀, worstCaseRisk P L δ ≤ worstCaseRisk P L δ'}
theorem mem_minimaxOptimality_iff {P : Θ → Measure 𝒳} {D₀ : Set (DecisionRule 𝒳 𝓐)}
    {L : Loss Θ 𝓐} {δ : DecisionRule 𝒳 𝓐} :
    δ ∈ minimaxOptimality P D₀ L ↔
      δ ∈ D₀ ∧ ∀ δ' ∈ D₀, worstCaseRisk P L δ ≤ worstCaseRisk P L δ' := by
  unfold minimaxOptimality; rfl

end WithSampleSpace

end Optimality

/-! ### Non-vacuity witness for the decision-theoretic setup -/

/-- Unconditional non-vacuity witness showing that `DominatedModel.{u, u}`, `Loss`,
`DecisionRule`, `oracleOptimality`, and `fixedLawBayesOptimality` are jointly inhabited on a
nontrivial (`Nontrivial M.Θ`) model. -/
theorem exists_dominatedModel_and_loss_witness.{u} :
    ∃ (M : DominatedModel.{u, u}) (L : Loss M.Θ ℝ) (δ : DecisionRule M.𝒳 ℝ)
      (Q : Measure M.Θ) (a₀ : ℝ), Nontrivial M.Θ ∧ IsProbabilityMeasure Q ∧
      δ ∈ oracleOptimality (fun θ : M.Θ ↦ M.law θ) Set.univ L ∧
      a₀ ∈ fixedLawBayesOptimality Q Set.univ L := by
  classical
  let tTrue : ULift.{u} Bool := ULift.up true
  let tFalse : ULift.{u} Bool := ULift.up false
  let μ₀ : Measure (ULift.{u} Bool) := Measure.dirac tFalse + Measure.dirac tTrue
  have hμ₀ : SigmaFinite μ₀ := by have : IsFiniteMeasure μ₀ := ⟨by simp [μ₀]⟩; infer_instance
  have hlaw : ∀ θ : ULift.{u} Bool,
      μ₀.withDensity (fun x ↦ ENNReal.ofReal (if x.down = θ.down then 1 else 0)) =
        Measure.dirac θ := by
    intro θ
    have hf : Measurable (fun x : ULift.{u} Bool ↦
        ENNReal.ofReal (if x.down = θ.down then 1 else 0)) :=
      (Measurable.of_discrete (f := fun b : Bool ↦
        ENNReal.ofReal (if b = θ.down then 1 else 0))).comp measurable_down
    ext s hs
    rw [withDensity_add_measure, add_apply, withDensity_apply _ hs, withDensity_apply _ hs,
      setLIntegral_dirac' hf hs, setLIntegral_dirac' hf hs, Measure.dirac_apply' _ hs]
    dsimp only [tFalse, tTrue]
    rcases θ with ⟨_ | _⟩
    · by_cases h : (⟨false⟩ : ULift.{u} Bool) ∈ s <;> simp [h]
    · by_cases h : (⟨true⟩ : ULift.{u} Bool) ∈ s <;> simp [h]
  let M : DominatedModel.{u, u} :=
    { Θ := ULift.{u} Bool, 𝒳 := ULift.{u} Bool, μ := μ₀, hμ := hμ₀,
      density := fun x θ ↦ if x.down = θ.down then 1 else 0,
      measurable_density := (Measurable.of_discrete (f := fun p : Bool × Bool ↦
        if p.1 = p.2 then (1 : ℝ) else 0)).comp (measurable_down.prodMap measurable_down),
      nonneg_density := fun _ _ ↦ by split_ifs <;> norm_num,
      isProbabilityMeasure_law := fun θ ↦ by rw [hlaw θ]; exact Measure.dirac.isProbabilityMeasure }
  have hnt : Nontrivial M.Θ := ⟨⟨tTrue, tFalse, fun h ↦ Bool.noConfusion (congr_arg ULift.down h)⟩⟩
  let embed : M.Θ → ℝ := fun θ ↦ if θ.down then 1 else 0
  have hm_embed : Measurable embed :=
    (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp measurable_down
  let L : Loss M.Θ ℝ :=
    { toFun := fun θ a ↦ |a - embed θ|,
      measurable_toFun :=
        continuous_abs.measurable.comp (measurable_snd.sub (hm_embed.comp measurable_fst)),
      nonneg := fun _ _ ↦ abs_nonneg _,
      continuous_snd := fun _ ↦ continuous_abs.comp (continuous_id.sub continuous_const) }
  let δ : DecisionRule M.𝒳 ℝ := ⟨fun x ↦ if x.down then 1 else 0, hm_embed⟩
  have horacle : δ ∈ oracleOptimality (fun θ : M.Θ ↦ M.law θ) Set.univ L := by
    rw [mem_oracleOptimality_iff]
    refine ⟨Set.mem_univ _, fun δ' _ θ ↦ ?_⟩
    have hmδ : Measurable (fun x : M.𝒳 ↦ ENNReal.ofReal (L θ (δ x))) :=
      ((L.measurable_eval θ).comp δ.measurable_toFun).ennreal_ofReal
    rw [risk_def, risk_def, show M.law θ = Measure.dirac θ by rw [DominatedModel.law_def, hlaw θ],
      lintegral_dirac' θ hmδ, show L θ (δ θ) = 0 by simp [L, δ, embed], ENNReal.ofReal_zero]
    exact zero_le
  let Q : Measure M.Θ := Measure.dirac tTrue
  have hbayes : (1 : ℝ) ∈ fixedLawBayesOptimality Q Set.univ L := by
    rw [mem_fixedLawBayesOptimality_iff]
    refine ⟨Set.mem_univ _, fun a' _ ↦ ?_⟩
    have hm1 : Measurable (fun θ : M.Θ ↦ ENNReal.ofReal (L θ 1)) :=
      (L.measurable_fst_eval 1).ennreal_ofReal
    rw [show Q = Measure.dirac tTrue from rfl, lintegral_dirac' tTrue hm1,
      show L tTrue 1 = 0 by simp [L, embed, tTrue], ENNReal.ofReal_zero]
    exact zero_le
  exact ⟨M, L, δ, Q, 1, hnt, Measure.dirac.isProbabilityMeasure, horacle, hbayes⟩

end Papers.arxiv_2507_12447
