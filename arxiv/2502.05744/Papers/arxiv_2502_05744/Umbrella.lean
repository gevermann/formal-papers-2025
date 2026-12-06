module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Faruk Saz, Siheng Xiong, Faramarz
   Fekri, "DISCD: Distributed Lossy Semantic Communication for Logical Deduction of Hypothesis",
   arXiv:2502.05744 (v1), https://arxiv.org/abs/2502.05744. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05744.Convergence
public import Papers.arxiv_2502_05744.ConvergenceCounterexamples
public import Papers.arxiv_2502_05744.Effectiveness
public import Papers.arxiv_2502_05744.FiniteWorld
public import Papers.arxiv_2502_05744.InductiveProbability
public import Papers.arxiv_2502_05744.InfiniteWorld

/-!
# DISCD: Distributed Lossy Semantic Communication for Logical Deduction of Hypothesis

Umbrella module for the Lean 4 formalization of Ahmet Faruk Saz, Siheng Xiong, and Faramarz Fekri,
*"DISCD: Distributed Lossy Semantic Communication for Logical Deduction of Hypothesis"*
(`arXiv:2502.05744v1`), formalized under standard Lean axioms.

## Module Structure and Section Correspondence

- `Papers.arxiv_2502_05744.FiniteWorld` (Section II.A, Finite World):
  First-order world languages $\mathcal{L}(\mathbf{P}, \mathbf{E})$, Carnap state descriptions
  $\mathbf{s}_i$ in a finite world $\mathbf{W}_F$ ($n = 2^{|\mathbf{P}| \times |\mathbf{E}|^2}$),
  finite-world disjunctive normal form representation over state descriptions (Theorem 1, eq. (2)),
  and the reversed-entailment counterexample.
- `Papers.arxiv_2502_05744.InfiniteWorld` (Section II.A, Infinite World):
  Unconditional Theorem 2 (Hintikka's distributive normal form in arbitrary / infinite worlds over
  any finite relational first-order language via canonical `FirstOrder.Language.HintikkaCode`),
  Definitions 2–4 (Q-sentences $Q_i(a, b)$, attributive constituents $C_t(x)$, and constituents
  $C^w$ of width $w$), binomial width counting, counterexamples for reversed entailment, missing
  universal closure, and fixed-depth-2 insufficiency, and the worked example
  $\forall x (\mathrm{Person}(x) \to \exists y (\mathrm{Book}(y) \land \mathrm{Owns}(x, y)))$
  (eqs. (7)–(9)) on a genuine unary/binary signature with countably infinite model realization.
- `Papers.arxiv_2502_05744.InductiveProbability` (Sections II.B–C and III.A–C):
  Carnap–Hintikka inductive logical probability (Definition 5, eq. (10))
  $c(S_i, e) = \frac{l_{S_i} + \lambda(w_{S_i})/w_{S_i}}{l + \lambda(w_{S_i})}$, simplex
  normalization and `PMF` construction, cont-information (Definition 6, eq. (11)), distributed
  uplink and downlink FOL message selection under communication budget $|m| \le B$ and
  transmission-history exclusion, FOL semantic entailment Bayesian updating with multi-round
  sequential-to-batch equivalence, and terminal hypothesis deduction via state-space entailment
  expansion.
- `Papers.arxiv_2502_05744.GammaRatioAux` (Section III.D, Analytic Helper):
  Digamma difference bound and monotonicity `antitoneOn_gamma_add_div_rpow_mul_gamma` for real
  $\alpha \ge 1$.
- `Papers.arxiv_2502_05744.Convergence` and `Papers.arxiv_2502_05744.ConvergenceCounterexamples`
  (Section III.D):
  Hintikka's Gamma prior (eq. (16)) and power prior on constituents, Dirichlet-multinomial Gamma
  likelihood (eq. (17)) with Pochhammer closed form and exact $\lambda \to +\infty$ limit to
  uniform sampling likelihood $w^{-l}$, single-step Carnap confirmation recurrence, constituent
  posterior (eq. (18)), Hintikka's PAC error bound (Theorem 3, eq. (19)) proved on both the power
  prior and the eq. (16) Gamma prior (for all $\alpha \in \mathbb{N}$ and all real
  $\alpha \in \{0\} \cup [1, \infty)$), PAC sample-complexity existence, asymptotic concentration
  $P(C^c \mid e_l^c) \to 1$ under both uniform sampling and finite-$\lambda$ linear Gamma
  likelihood, and sharpness counterexamples (slack $\epsilon$, fractional $\alpha = 1/2$, and
  finite $\lambda$).
- `Papers.arxiv_2502_05744.Effectiveness` (Sections III.E–F and IV):
  Theorem 4 (eqs. (20)–(22)) with direct inhabitation of `IsMoreDiscriminativeLikelihood` on
  eq. (17) `constituentGammaLikelihood`, counterexample on normalized eq. (16)
  `constituentGammaPrior 1 3` with strictly contingent messages, semantic uncertainty and Bayes
  risk dominance (for uniform non-minimal loss under `IsMoreDiscriminativeLikelihood`, arbitrary
  non-negative loss under pointwise non-target dominance, and arbitrary monotone non-decreasing
  width losses including $|w - c|$ under MLRP on eq. (17) linear Gamma likelihood and uniform
  sampling, plus the non-uniform metric counterexample under bare `IsMoreDiscriminativeLikelihood`),
  finite-$\lambda$ Gamma Bayes risk convergence to $0$, and Table I communication-cost savings
  verification.

## Main declarations

- `Papers.arxiv_2502_05744.constituentGammaLikelihood_update_eq_mul_carnapConfirmation`:
  End-to-end bridge connecting the single-observation ratio of the Section III.D Gamma likelihood
  `constituentGammaLikelihood` directly to Section II.B `carnapConfirmation`.
- `Papers.arxiv_2502_05744.minimalConstituentContInfo_cont_le_rand`:
  Under `IsMoreDiscriminativeLikelihood`, DISCD message selection achieves lower or equal
  cont-information $\mathrm{cont}(C^c; e_{j, \mathrm{cont}}) \le
  \mathrm{cont}(C^c; e_{j, \mathrm{rand}})$ on the true minimal constituent $C^c$.
- `Papers.arxiv_2502_05744.gammaPrior_gammaLikelihood_discd_dominance`:
  End-to-end integration of eq. (16) `constituentGammaPrior`, eq. (17) `constituentGammaLikelihood`,
  Theorem 4 (`minimalConstituentPosterior_cont_ge_rand`, `posteriorErrorOdds_cont_le_rand`), and
  Section III.F Bayes risk (`constituentBayesRisk_cont_le_rand`) on the concrete Gamma model.
- `Papers.arxiv_2502_05744.finiteWorld_carnapPMF_hypothesisConfirmation_le_one`:
  End-to-end integration of finite-world `StateDescription.ModelsSentence` with `carnapPMF` and
  `hypothesisConfirmation`, together with existence of an optimal deduced hypothesis in any
  nonempty finite hypothesis set $\mathcal{H}_j$.

## Source correspondence

- Formalized version: `arXiv:2502.05744v1` (`main.tex`).
- Section II.A (Definitions 1–4, Theorems 1–2, eqs. (1)–(9)):
  `Papers.arxiv_2502_05744.FiniteWorld` and `Papers.arxiv_2502_05744.InfiniteWorld`.
- Sections II.B–C and III.A–C (Definitions 5–6, eqs. (10)–(14)):
  `Papers.arxiv_2502_05744.InductiveProbability`.
- Section III.D (Equations (15)–(19), Theorem 3):
  `Papers.arxiv_2502_05744.GammaRatioAux`, `Papers.arxiv_2502_05744.Convergence`, and
  `Papers.arxiv_2502_05744.ConvergenceCounterexamples`.
- Sections III.E–F and IV (Theorem 4, eqs. (20)–(22), Table I):
  `Papers.arxiv_2502_05744.Effectiveness`.
-/

public section

namespace Papers.arxiv_2502_05744

open scoped BigOperators

/-- End-to-end identity connecting Section III.D `constituentGammaLikelihood` to Section II.B
`carnapConfirmation`: incrementing the confirming observation count $l_{z_0}$ of attributive
constituent $z_0$ multiplies the Gamma likelihood of a width-$w$ constituent by Carnap's degree of
confirmation `carnapConfirmation`. -/
theorem constituentGammaLikelihood_update_eq_mul_carnapConfirmation
    {lam : ℕ → ℝ} {c : ℕ} (lCounts : Fin c → ℕ) (z₀ : Fin c) {w : ℕ}
    (hw : 1 ≤ w) (hlam : 0 < lam w) :
    constituentGammaLikelihood lam c (Function.update lCounts z₀ (lCounts z₀ + 1)) w =
      constituentGammaLikelihood lam c lCounts w *
        carnapConfirmation (lCounts z₀ : ℝ) (∑ z : Fin c, (lCounts z : ℝ)) (w : ℝ) (lam w) := by
  rw [constituentGammaLikelihood_update_succ lCounts z₀ hw hlam, carnapConfirmation_def]

/-- Under `IsMoreDiscriminativeLikelihood`, DISCD message selection yields lower or equal remaining
semantic uncertainty (`contInfo`) on the minimal constituent $C^c$ than random message selection,
and its zero-one Bayes risk on compatible constituents coincides with that `contInfo`. -/
theorem minimalConstituentContInfo_cont_le_rand
    {prior likCont likRand : ℕ → ℝ} {K c : ℕ}
    (hc : c ≤ K) (hprior_nonneg : ∀ w, 0 ≤ prior w) (hprior_c : 0 < prior c)
    (hdisc : IsMoreDiscriminativeLikelihood likCont likRand K c) :
    contInfo (minimalConstituentPosterior prior likCont K c) ≤
      contInfo (minimalConstituentPosterior prior likRand K c) := by
  rw [contInfo_le_contInfo_iff]
  exact minimalConstituentPosterior_cont_ge_rand hc hprior_nonneg hprior_c hdisc

/-- End-to-end Theorem 4 and Section III.F dominance on the paper's concrete eq. (16) Gamma prior
and eq. (17) linear-strength Gamma likelihood ($\lambda(w) = \lambda_0 w$): whenever DISCD gathers
at least as many total confirming observations ($\sum_z l_{\mathrm{rand}, z} \le
\sum_z l_{\mathrm{cont}, z}$), DISCD simultaneously achieves higher minimal-constituent posterior
confirmation, lower posterior error odds, lower remaining semantic uncertainty (`contInfo`), and
lower zero-one constituent Bayes risk. -/
theorem gammaPrior_gammaLikelihood_discd_dominance
    {K c : ℕ} {α lam₀ : ℝ} (lCont lRand : Fin c → ℕ)
    (hα : 0 ≤ α) (hlam₀ : 0 < lam₀) (hc_pos : 1 ≤ c) (hcK : c ≤ K)
    (hle : ∑ z : Fin c, lRand z ≤ ∑ z : Fin c, lCont z) :
    let prior := constituentGammaPrior α K
    let likCont := constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c lCont
    let likRand := constituentGammaLikelihood (fun w ↦ lam₀ * (w : ℝ)) c lRand
    minimalConstituentPosterior prior likRand K c ≤
      minimalConstituentPosterior prior likCont K c ∧
    posteriorErrorOdds prior likCont K c ≤ posteriorErrorOdds prior likRand K c ∧
    contInfo (minimalConstituentPosterior prior likCont K c) ≤
      contInfo (minimalConstituentPosterior prior likRand K c) ∧
    constituentBayesRisk prior likCont zeroOneLoss K c ≤
      constituentBayesRisk prior likRand zeroOneLoss K c := by
  have hK : 1 ≤ K := le_trans hc_pos hcK
  have hprior_nonneg := constituentGammaPrior_nonneg hα hK
  have hprior_c := constituentGammaPrior_pos hα hK hc_pos
  have hdisc := constituentGammaLikelihood_linear_isMoreDiscriminative (K := K) lCont lRand
    hc_pos hlam₀ hle
  refine ⟨minimalConstituentPosterior_cont_ge_rand hcK hprior_nonneg hprior_c hdisc,
    posteriorErrorOdds_cont_le_rand hprior_nonneg hdisc,
    minimalConstituentContInfo_cont_le_rand hcK hprior_nonneg hprior_c hdisc,
    constituentBayesRisk_cont_le_rand hcK hprior_nonneg hprior_c hdisc zero_le_one
      (zeroOneLoss_self c) fun i hi ↦ by
        have hi_pos : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        exact zeroOneLoss_of_ne (by omega)⟩

/-- End-to-end integration of finite-world `StateDescription` models with Carnap inductive logical
probability and terminal hypothesis deduction: for any finite world $(\mathbf{P}, \mathbf{E})$,
observation counts `lState : StateDescription P E → ℝ` summing to `l`, and nonempty finite
hypothesis set $\mathcal{H} \subseteq \mathcal{L}(\mathbf{P}, \mathbf{E})$, every hypothesis has
confirmation in $[0, 1]$ under the Carnap posterior and an optimal deduced hypothesis
$h^* \in \mathcal{H}$ exists. -/
theorem finiteWorld_carnapPMF_hypothesisConfirmation_le_one
    {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
    (lState : StateDescription P E → ℝ) (l lam : ℝ)
    (hlState : ∀ s, 0 ≤ lState s) (hsum : ∑ s : StateDescription P E, lState s = l)
    (hlam : 0 < lam) (H : Finset (worldLanguage P E).Sentence) (hH : H.Nonempty) :
    (∀ h : (worldLanguage P E).Sentence,
      0 ≤ hypothesisConfirmation StateDescription.ModelsSentence
        (fun s ↦ carnapConfirmation (lState s) l (Fintype.card (StateDescription P E) : ℝ) lam) h ∧
      hypothesisConfirmation StateDescription.ModelsSentence
        (fun s ↦ carnapConfirmation (lState s) l (Fintype.card (StateDescription P E) : ℝ) lam) h ≤
        1) ∧
    ∃ hStar, IsDeducedHypothesis StateDescription.ModelsSentence
      (fun s ↦ carnapConfirmation (lState s) l (Fintype.card (StateDescription P E) : ℝ) lam)
      H hStar := by
  have hne : Nonempty (StateDescription P E) := ⟨fun _ _ _ ↦ true⟩
  have hl : 0 ≤ l := by
    rw [← hsum]
    exact Finset.sum_nonneg (fun s _ ↦ hlState s)
  have hcard_pos : (0 : ℝ) < (Fintype.card (StateDescription P E) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hpost_nonneg : ∀ s : StateDescription P E,
      0 ≤ carnapConfirmation (lState s) l (Fintype.card (StateDescription P E) : ℝ) lam :=
    fun s ↦ carnapConfirmation_nonneg (hlState s) hcard_pos hl (le_of_lt hlam)
  have hpost_sum : ∑ s : StateDescription P E,
      carnapConfirmation (lState s) l (Fintype.card (StateDescription P E) : ℝ) lam = 1 :=
    sum_carnapConfirmation_eq_one lState l lam hsum hl hlam
  refine ⟨fun h ↦ ⟨hypothesisConfirmation_nonneg StateDescription.ModelsSentence hpost_nonneg h,
    hypothesisConfirmation_le_one StateDescription.ModelsSentence hpost_nonneg hpost_sum h⟩, ?_⟩
  exact exists_isDeducedHypothesis StateDescription.ModelsSentence
    (fun s ↦ carnapConfirmation (lState s) l (Fintype.card (StateDescription P E) : ℝ) lam) hH

end Papers.arxiv_2502_05744
