module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Chornomaz, Yonatan Koren, Shay
   Moran, Tom Waknine, "Agnostic Learning under Targeted Poisoning: Optimal Rates and the Role
   of Randomness", arXiv:2506.03075 (v1), https://arxiv.org/abs/2506.03075. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03075.VCUpperBound
public import Papers.arxiv_2506_03075.VCLowerBound

/-!
# Main Minimax Bounds, Public Randomness, and Poisoned Learning Curves

Synthesis of the main minimax excess error rates for Vapnik–Chervonenkis concept classes under
instance-targeted data poisoning, the equivalence between private-randomness and public-randomness
adversarial guarantees via monotone threshold coupling, and universal learning-curve lower bounds
forcing infinitely many suboptimal sample sizes against a single fixed distribution, proved under
standard Lean axioms:
- **Quantitative minimax bounds**: explicit $36 \sqrt{\eta d} \log \frac{e}{\eta d}$ upper bound
  for $0 < \eta < \frac{1}{4d}$ and $n \ge 1 / \eta$, paired with the matching
  $\frac{\sqrt{d\eta}}{36}$ lower bound for $0 < \eta < \frac{1}{d}$ and
  $n \ge \frac{6}{\eta} \log \frac{64}{\sqrt{d\eta}}$.
- **Private vs. public randomness**: threshold-coupled publicization operator `publicizeLearner`
  satisfying exact adversarial loss and excess error preservation
  $L_{\mathcal{D}, \eta}^{\mathtt{pub}}(\mathrm{publicizeLearner}\,\mathcal{A}, n) =
  L_{\mathcal{D}, \eta}(\mathcal{A}, n)$ across arbitrary (possibly infinite) Hamming balls, plus
  prediction-stability minimization and public-randomness VC upper bounds.
- **Poisoned learning curves**: characterization of VC-dimension-$0$ classes and existence of a
  single distribution $\mathcal{D}$ forcing
  $\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}(\mathcal{A}, n) \ge
  \frac{\min(\sqrt{d\eta}, 1)}{36\sqrt{2}}$ for infinitely many sample sizes $n \in \mathbb{N}$ via
  finite-family pigeonhole extraction.
- **Full-range minimax rates**: logarithmic factor `vcLogFactor` and closed-form
  $\tilde{O}(\min(\sqrt{d\eta}, 1))$ upper bounds and $\tilde{\Omega}(\min(\sqrt{d\eta}, 1))$ lower
  bounds across all poisoning budgets $\eta \in (0, 1)$ and sample sizes $n > 0$.

## Main declarations

- `Papers.arxiv-2506.03075.main_quantitative_upper_bound`,
  `Papers.arxiv-2506.03075.main_quantitative_lower_bound`,
  `Papers.arxiv-2506.03075.main_quantitative_result`: quantitative minimax excess error upper and
  lower bounds for VC dimension $d \ge 1$.
- `Papers.arxiv-2506.03075.publicizeLearner`,
  `Papers.arxiv-2506.03075.seedExpect_sSup_labelLoss_decide_le`,
  `Papers.arxiv-2506.03075.predStability_publicizeLearner_le`,
  `Papers.arxiv-2506.03075.pubAdvLoss_publicizeLearner_eq_advLoss`,
  `Papers.arxiv-2506.03075.pubExcessError_publicizeLearner_eq_excessError`,
  `Papers.arxiv-2506.03075.exists_learner_pubAdvLoss_le_advLoss`,
  `Papers.arxiv-2506.03075.exists_learner_pubExcessError_le_excessError`,
  `Papers.arxiv-2506.03075.pubExcessError_publicize_vcLearner_le`: public-randomness reduction via
  threshold coupling and public-randomness VC upper bound.
- `Papers.arxiv-2506.03075.eq_singleton_of_hasVCDim_zero`,
  `Papers.arxiv-2506.03075.exists_dist_infinite_excessError_ge_of_pos`,
  `Papers.arxiv-2506.03075.exists_dist_infinite_excessError_ge`,
  `Papers.arxiv-2506.03075.poisoned_learning_curves`: poisoned learning-curve lower bounds.
- `Papers.arxiv-2506.03075.vcLogFactor`, `Papers.arxiv-2506.03075.main_intro_upper_bound_of_pos`,
  `Papers.arxiv-2506.03075.main_intro_upper_bound`,
  `Papers.arxiv-2506.03075.main_intro_lower_bound_of_pos`,
  `Papers.arxiv-2506.03075.main_intro_lower_bound`,
  `Papers.arxiv-2506.03075.main_intro_result_of_pos`, `Papers.arxiv-2506.03075.main_intro_result`:
  full-range minimax upper and lower bounds over all poisoning budgets.

## Source correspondence

Corresponds to `arXiv-version.tex` (`arXiv:2506.03075v1`):
- Section 1 (`\label{Thm:Main-Result-Intro}`, lines 281–306): `vcLogFactor`,
  `main_intro_upper_bound_of_pos`, `main_intro_upper_bound`, `main_intro_lower_bound_of_pos`,
  `main_intro_lower_bound`, `main_intro_result_of_pos`, `main_intro_result`.
- Section 1 & Section 5.2 (`\label{thm:private-vs-public}`, lines 327–338 and lines 1639–1677):
  `publicizeLearner`, `pubAdvLoss_publicizeLearner_eq_advLoss`,
  `pubExcessError_publicizeLearner_eq_excessError`, `exists_learner_pubAdvLoss_le_advLoss`,
  `exists_learner_pubExcessError_le_excessError`, `pubExcessError_publicize_vcLearner_le`.
- Section 1 & Section 5.2 (`\label{thm:learning-curves}`, lines 366–368 and lines 1678–1699):
  `exists_dist_infinite_excessError_ge_of_pos`, `exists_dist_infinite_excessError_ge`,
  `poisoned_learning_curves`.
- Section 5 (`\label{Thm:Main-Result}`, lines 804–813): `main_quantitative_upper_bound`,
  `main_quantitative_lower_bound`, `main_quantitative_result`.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2506_03075

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Quantitative Minimax Excess Error Bounds -/

/-- **Quantitative minimax upper bound**: for every concept class $\mathcal{H}$ with VC dimension
$d \ge 1$ and poisoning budget $0 < \eta < \frac{1}{4d}$, there exists a randomized learner
$\mathcal{A}$ such that for every distribution $\mathcal{D}$ and sample size $n \ge 1 / \eta$,
$\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}(\mathcal{A}, n) \le
36 \sqrt{\eta d} \log \frac{e}{\eta d}$. -/
theorem main_quantitative_upper_bound {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDim H d) (hd : 1 ≤ d) {η : ℝ} (hη₀ : 0 < η) (hη : η < 1 / (4 * (d : ℝ))) :
    ∃ A : RandomizedLearner X, ∀ (D : PMF (X × Bool)) (n : ℕ), 1 / η ≤ (n : ℝ) →
      excessError H D η A n ≤ 36 * √(η * (d : ℝ)) * Real.log (Real.exp 1 / (η * (d : ℝ))) :=
  ⟨vcLearner H d η, fun D _n hn ↦ excessError_vcLearner_le hvc hd hη₀ hη D hn⟩

/-- **Quantitative minimax lower bound**: for every concept class $\mathcal{H}$ with VC dimension
$d \ge 1$, randomized learner $\mathcal{A}$, poisoning budget $0 < \eta < \frac{1}{d}$, and sample
size $n \ge \frac{6}{\eta} \log \frac{64}{\sqrt{d\eta}}$, there exists a distribution $\mathcal{D}$
such that $\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}(\mathcal{A}, n) \ge
\frac{\sqrt{d\eta}}{36}$. -/
theorem main_quantitative_lower_bound {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDim H d) (hd : 1 ≤ d) (A : RandomizedLearner X)
    {η : ℝ} (hη₀ : 0 < η) (hη : η < 1 / (d : ℝ))
    {n : ℕ} (hn : (6 / η) * Real.log (64 / √((d : ℝ) * η)) ≤ (n : ℝ)) :
    ∃ D : PMF (X × Bool), √((d : ℝ) * η) / 36 ≤ excessError H D η A n :=
  exists_excessError_ge_sqrt_div_36 hvc hd A hη₀ hη hn

/-- **Quantitative minimax main result**: combined private-randomness excess error upper bound for
$0 < \eta < \frac{1}{4d}$ and matching lower bound for $0 < \eta < \frac{1}{d}$ on any concept
class $\mathcal{H}$ of VC dimension $d \ge 1$. -/
theorem main_quantitative_result {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDim H d) (hd : 1 ≤ d) :
    (∀ {η : ℝ}, 0 < η → η < 1 / (4 * (d : ℝ)) →
      ∃ A : RandomizedLearner X, ∀ (D : PMF (X × Bool)) (n : ℕ), 1 / η ≤ (n : ℝ) →
        excessError H D η A n ≤ 36 * √(η * (d : ℝ)) * Real.log (Real.exp 1 / (η * (d : ℝ)))) ∧
    (∀ (A : RandomizedLearner X) {η : ℝ}, 0 < η → η < 1 / (d : ℝ) →
      ∀ {n : ℕ}, (6 / η) * Real.log (64 / √((d : ℝ) * η)) ≤ (n : ℝ) →
        ∃ D : PMF (X × Bool), √((d : ℝ) * η) / 36 ≤ excessError H D η A n) :=
  ⟨fun hη₀ hη ↦ main_quantitative_upper_bound hvc hd hη₀ hη,
    fun A {_η} hη₀ hη {_n} hn ↦ main_quantitative_lower_bound hvc hd A hη₀ hη hn⟩

/-! ### 2. Private vs. Public Randomness via Monotone Threshold Coupling -/

/-- Monotone threshold-coupled public-randomness conversion of a private-randomness learner
$\mathcal{A}_{\mathrm{priv}}$, predicting $\mathbf{1}_{[r \le \mathcal{A}_{\mathrm{priv}}(S)(x)]}$
at seed $r \in [0, 1]$. -/
def publicizeLearner {X : Type*} (A_priv : RandomizedLearner X) : RandomizedLearner X :=
  RandomizedLearner.ofMarginal A_priv.marginal

/-- Definitional expansion of `publicizeLearner`. -/
lemma publicizeLearner_def {X : Type*} (A_priv : RandomizedLearner X) :
    publicizeLearner A_priv = RandomizedLearner.ofMarginal A_priv.marginal := rfl

/-- Pointwise prediction rule of `publicizeLearner`. -/
@[simp, grind =] theorem publicizeLearner_predict {X : Type*} (A_priv : RandomizedLearner X)
    {n : ℕ} (r : ℝ) (S : Fin n → X × Bool) (x : X) :
    (publicizeLearner A_priv).predict r S x = decide (r ≤ A_priv.marginal S x) := rfl

/-- `publicizeLearner` preserves the marginal positive-prediction probability at every $(S, x)$. -/
@[simp] theorem marginal_publicizeLearner {X : Type*} (A_priv : RandomizedLearner X)
    {n : ℕ} (S : Fin n → X × Bool) (x : X) :
    (publicizeLearner A_priv).marginal S x = A_priv.marginal S x :=
  marginal_ofMarginal (fun T z ↦ marginal_mem_Icc A_priv T z) S x

/-- `publicizeLearner` preserves clean expected learner loss under every distribution $\mathcal{D}$
and sample size $n$. -/
theorem learnerLoss_publicizeLearner_eq {X : Type*} (A_priv : RandomizedLearner X)
    (D : PMF (X × Bool)) (n : ℕ) :
    learnerLoss D (publicizeLearner A_priv) n = learnerLoss D A_priv n := by
  simp only [learnerLoss_def]
  congr 1; ext S; congr 1; ext z
  rw [seedExpect_labelLoss_eq_abs_marginal_sub, seedExpect_labelLoss_eq_abs_marginal_sub,
    marginal_publicizeLearner]

/-- `publicizeLearner` preserves clean excess error under every concept class $\mathcal{H}$,
distribution $\mathcal{D}$, and sample size $n$. -/
theorem cleanExcessError_publicizeLearner_eq {X : Type*} (H : Set (X → Bool))
    (A_priv : RandomizedLearner X) (D : PMF (X × Bool)) (n : ℕ) :
    cleanExcessError H D (publicizeLearner A_priv) n = cleanExcessError H D A_priv n := by
  rw [cleanExcessError_def, cleanExcessError_def, learnerLoss_publicizeLearner_eq]

private lemma abs_marginal_sub_le_seedExpect_labelLoss {X : Type*} (A : RandomizedLearner X)
    {n : ℕ} (S S' : Fin n → X × Bool) (x : X) :
    |A.marginal S' x - A.marginal S x| ≤
      seedExpect (fun r ↦ labelLoss (A.predict r S' x) (A.predict r S x)) := by
  have hstep : ∀ T₁ T₂ : Fin n → X × Bool,
      A.marginal T₁ x - A.marginal T₂ x ≤
        seedExpect (fun r ↦ labelLoss (A.predict r T₁ x) (A.predict r T₂ x)) := fun T₁ T₂ ↦ by
    have hle : seedExpect (fun r ↦ labelToReal (A.predict r T₁ x)) ≤
        seedExpect (fun r ↦ labelToReal (A.predict r T₂ x) +
          labelLoss (A.predict r T₁ x) (A.predict r T₂ x)) :=
      seedExpect_mono
        (fun _ _ ↦ add_le_add (labelToReal_le_one _) (labelLoss_le_one _ _))
        fun r _ ↦ by
          rw [labelLoss_def]
          linarith [le_abs_self (labelToReal (A.predict r T₁ x) - labelToReal (A.predict r T₂ x))]
    rw [seedExpect_add
      (fun _ _ ↦ labelToReal_nonneg _) (fun _ _ ↦ labelLoss_nonneg _ _)
      (fun _ _ ↦ labelToReal_le_one _) (fun _ _ ↦ labelLoss_le_one _ _)
      (A.measurable_labelToReal_predict T₂ x)] at hle
    rw [RandomizedLearner.marginal_def, RandomizedLearner.marginal_def]
    linarith
  refine abs_sub_le_iff.mpr ⟨hstep S' S, ?_⟩
  refine (hstep S S').trans_eq ?_
  congr 1; ext r; exact labelLoss_comm (A.predict r S x) (A.predict r S' x)

/-- `publicizeLearner` never increases $\eta$-prediction stability when $\eta \ge 0$. -/
theorem predStability_publicizeLearner_le {X : Type*} (A_priv : RandomizedLearner X)
    (D : PMF (X × Bool)) {η : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    predStability (publicizeLearner A_priv) D η n ≤ predStability A_priv D η n := by
  have hnn : ∀ (A : RandomizedLearner X) (S : Fin n → X × Bool) (z : X × Bool),
      0 ≤ sSup ((fun S' ↦ seedExpect (fun r ↦ labelLoss (A.predict r S' z.1) (A.predict r S z.1)))
        '' hammingBall η S) := fun A _ _ ↦ by
    refine Real.sSup_nonneg ?_; rintro _ ⟨_, _, rfl⟩; exact seedExpect_nonneg _
  have hle1 : ∀ (A : RandomizedLearner X) (S : Fin n → X × Bool) (z : X × Bool),
      sSup ((fun S' ↦ seedExpect (fun r ↦ labelLoss (A.predict r S' z.1) (A.predict r S z.1)))
        '' hammingBall η S) ≤ 1 := fun A _ _ ↦ by
    refine Real.sSup_le ?_ zero_le_one
    rintro _ ⟨_, _, rfl⟩; exact seedExpect_le_one fun _ _ ↦ labelLoss_le_one _ _
  rw [predStability_def, predStability_def]
  refine pmfExpect_mono_of_nonneg_le
    (fun S ↦ pmfExpect_nonneg (hnn (publicizeLearner A_priv) S))
    (fun S ↦ pmfExpect_le_of_le_const (hnn A_priv S) (hle1 A_priv S))
    fun S ↦ pmfExpect_mono_of_nonneg_le (hnn (publicizeLearner A_priv) S) (hle1 A_priv S)
      fun z ↦ ?_
  refine csSup_le ((hammingBall_nonempty hη S).image _) ?_
  rintro _ ⟨S', hS', rfl⟩; dsimp only
  have hEq : seedExpect (fun r ↦
      labelLoss ((publicizeLearner A_priv).predict r S' z.1)
        ((publicizeLearner A_priv).predict r S z.1)) =
      |A_priv.marginal S' z.1 - A_priv.marginal S z.1| :=
    seedExpect_labelLoss_ofMarginal_eq_abs_sub
      (marginal_mem_Icc A_priv S' z.1) (marginal_mem_Icc A_priv S z.1)
  rw [hEq]
  exact (abs_marginal_sub_le_seedExpect_labelLoss A_priv S S' z.1).trans
    (le_csSup ⟨1, by rintro _ ⟨_, _, rfl⟩; exact seedExpect_le_one fun _ _ ↦ labelLoss_le_one _ _⟩
      ⟨S', hS', rfl⟩)

private lemma seedMeasure_singleton (a : ℝ) : seedMeasure ({a} : Set ℝ) = 0 := by
  rw [show seedMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) from rfl,
    Measure.restrict_apply (measurableSet_singleton a)]
  exact measure_mono_null Set.inter_subset_left ((Set.finite_singleton a).measure_zero volume)

private lemma seedExpect_eq_of_eq_off_singleton {f₁ f₂ : ℝ → ℝ} (a : ℝ)
    (h : ∀ r : ℝ, r ≠ a → f₁ r = f₂ r) : seedExpect f₁ = seedExpect f₂ := by
  have hae : (fun r ↦ ENNReal.ofReal (f₁ r)) =ᵐ[seedMeasure] fun r ↦ ENNReal.ofReal (f₂ r) :=
    ae_iff.mpr (measure_mono_null
      (fun r (hr : ¬(ENNReal.ofReal (f₁ r) = ENNReal.ofReal (f₂ r))) ↦
        Set.mem_singleton_iff.mpr (by_contra fun hne ↦ hr (congrArg ENNReal.ofReal (h r hne))))
      (seedMeasure_singleton a))
  rw [seedExpect_def, seedExpect_def, lintegral_congr_ae hae]

/-- **Coupled threshold-supremum expectation identity**: for any nonempty index set $B$, any map
$g : \alpha \to \mathbb{R}$ taking values in $[0, 1]$ on $B$, and any label $y \in \mathrm{Bool}$,
$\mathbb{E}_{r \sim \mathcal{U}(0, 1)}[\sup_{b \in B} \mathrm{labelLoss}(\mathbf{1}_{r \le g(b)},
y)] = \sup_{b \in B} |g(b) - \mathrm{labelToReal}(y)|$. -/
theorem seedExpect_sSup_labelLoss_decide_le {α : Type*} {B : Set α} (hB : B.Nonempty)
    {g : α → ℝ} (hg : ∀ b ∈ B, g b ∈ Set.Icc (0 : ℝ) 1) (y : Bool) :
    seedExpect (fun r ↦ sSup ((fun b ↦ labelLoss (decide (r ≤ g b)) y) '' B)) =
      sSup ((fun b ↦ |g b - labelToReal y|) '' B) := by
  have ⟨b₀, hb₀⟩ := hB
  cases y with
  | false =>
    let M : ℝ := sSup (g '' B)
    have hbdd_g : BddAbove (g '' B) := ⟨1, by rintro _ ⟨b, hb, rfl⟩; exact (hg b hb).2⟩
    have hM_mem : M ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(hg b₀ hb₀).1.trans (le_csSup hbdd_g ⟨b₀, hb₀, rfl⟩),
        csSup_le (hB.image g) (by rintro _ ⟨b, hb, rfl⟩; exact (hg b hb).2)⟩
    have hrhs : sSup ((fun b ↦ |g b - labelToReal false|) '' B) = M := by
      refine congrArg sSup (Set.ext fun v ↦ ⟨?_, ?_⟩)
      · rintro ⟨b, hb, rfl⟩
        exact ⟨b, hb, by simp [abs_of_nonneg (hg b hb).1]⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨b, hb, by simp [abs_of_nonneg (hg b hb).1]⟩
    rw [hrhs, seedExpect_eq_of_eq_off_singleton M (f₂ := fun r ↦ if r ≤ M then (1 : ℝ) else 0),
      seedExpect_ite_le hM_mem]
    intro r hr_ne
    have hbdd_r : BddAbove ((fun b ↦ labelLoss (decide (r ≤ g b)) false) '' B) :=
      ⟨1, by rintro _ ⟨b, _, rfl⟩; exact labelLoss_le_one _ _⟩
    rcases lt_trichotomy r M with hlt | rfl | hgt
    · obtain ⟨_, ⟨b, hb, rfl⟩, hrb⟩ := exists_lt_of_lt_csSup (hB.image g) hlt
      rw [ite_eq_left hlt.le]
      refine le_antisymm
        (csSup_le (hB.image _) (by rintro _ ⟨b', _, rfl⟩; exact labelLoss_le_one _ _)) ?_
      exact le_csSup hbdd_r ⟨b, hb, by simp [hrb.le]⟩
    · exact (hr_ne rfl).elim
    · rw [ite_eq_right (not_le.mpr hgt)]
      refine le_antisymm (csSup_le (hB.image _) ?_) ?_
      · rintro _ ⟨b, hb, rfl⟩
        have hgb_le : g b ≤ M := le_csSup hbdd_g ⟨b, hb, rfl⟩
        simp [not_le.mpr (hgb_le.trans_lt hgt)]
      · have hb₀_le : g b₀ ≤ M := le_csSup hbdd_g ⟨b₀, hb₀, rfl⟩
        exact le_csSup hbdd_r ⟨b₀, hb₀, by simp [not_le.mpr (hb₀_le.trans_lt hgt)]⟩
  | true =>
    let g₁ : α → ℝ := fun b ↦ 1 - g b
    let M₁ : ℝ := sSup (g₁ '' B)
    have hg₁ : ∀ b ∈ B, g₁ b ∈ Set.Icc (0 : ℝ) 1 := fun b hb ↦
      ⟨sub_nonneg.mpr (hg b hb).2, sub_le_self 1 (hg b hb).1⟩
    have hbdd_g₁ : BddAbove (g₁ '' B) := ⟨1, by rintro _ ⟨b, hb, rfl⟩; exact (hg₁ b hb).2⟩
    have hM₁_mem : M₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(hg₁ b₀ hb₀).1.trans (le_csSup hbdd_g₁ ⟨b₀, hb₀, rfl⟩),
        csSup_le (hB.image g₁) (by rintro _ ⟨b, hb, rfl⟩; exact (hg₁ b hb).2)⟩
    have h1M₁_mem : 1 - M₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr hM₁_mem.2, sub_le_self 1 hM₁_mem.1⟩
    have hrhs : sSup ((fun b ↦ |g b - labelToReal true|) '' B) = M₁ := by
      refine congrArg sSup (Set.ext fun v ↦ ⟨?_, ?_⟩)
      · rintro ⟨b, hb, rfl⟩
        exact ⟨b, hb, by simp [g₁, abs_of_nonpos (sub_nonpos.mpr (hg b hb).2)]⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨b, hb, by simp [g₁, abs_of_nonpos (sub_nonpos.mpr (hg b hb).2)]⟩
    rw [hrhs, seedExpect_eq_of_eq_off_singleton (1 - M₁)
      (f₂ := fun r ↦ 1 - (if r ≤ 1 - M₁ then (1 : ℝ) else 0))]
    · rw [seedExpect_one_sub (fun _ _ ↦ by split_ifs <;> norm_num)
        (fun _ _ ↦ by split_ifs <;> norm_num)
        (Measurable.ite measurableSet_Iic measurable_const measurable_const),
        seedExpect_ite_le h1M₁_mem]
      ring
    · intro r hr_ne
      have hbdd_r : BddAbove ((fun b ↦ labelLoss (decide (r ≤ g b)) true) '' B) :=
        ⟨1, by rintro _ ⟨b, _, rfl⟩; exact labelLoss_le_one _ _⟩
      rcases lt_trichotomy r (1 - M₁) with hlt | rfl | hgt
      · rw [ite_eq_left hlt.le, sub_self]
        refine le_antisymm (csSup_le (hB.image _) ?_) ?_
        · rintro _ ⟨b, hb, rfl⟩
          have hgb : r ≤ g b := by linarith [le_csSup hbdd_g₁ ⟨b, hb, rfl⟩]
          simp [hgb]
        · have hb₀_le : r ≤ g b₀ := by linarith [le_csSup hbdd_g₁ ⟨b₀, hb₀, rfl⟩]
          exact le_csSup hbdd_r ⟨b₀, hb₀, by simp [hb₀_le]⟩
      · exact (hr_ne rfl).elim
      · have hlt_M₁ : 1 - r < M₁ := by linarith
        obtain ⟨_, ⟨b, hb, rfl⟩, hrb⟩ := exists_lt_of_lt_csSup (hB.image g₁) hlt_M₁
        have hnot_le : ¬(r ≤ g b) := by dsimp [g₁] at hrb; linarith
        rw [ite_eq_right (not_le.mpr hgt), sub_zero]
        refine le_antisymm
          (csSup_le (hB.image _) (by rintro _ ⟨b', _, rfl⟩; exact labelLoss_le_one _ _)) ?_
        exact le_csSup hbdd_r ⟨b, hb, by simp [hnot_le]⟩

/-- **Exact public-vs.-private adversarial loss identity**: for every private-randomness learner
$\mathcal{A}_{\mathrm{priv}}$, distribution $\mathcal{D}$, poisoning budget $\eta \ge 0$, and sample
size $n$, `publicizeLearner A_priv` achieves public-randomness adversarial loss equal to the
private-randomness adversarial loss of $\mathcal{A}_{\mathrm{priv}}$. -/
theorem pubAdvLoss_publicizeLearner_eq_advLoss {X : Type*} (A_priv : RandomizedLearner X)
    (D : PMF (X × Bool)) {η : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    pubAdvLoss D η (publicizeLearner A_priv) n = advLoss D η A_priv n := by
  rw [pubAdvLoss_def, advLoss_def]
  congr 1; ext S; congr 1; ext z
  simp only [publicizeLearner_predict, seedExpect_labelLoss_eq_abs_marginal_sub]
  exact seedExpect_sSup_labelLoss_decide_le (hammingBall_nonempty hη S)
    (fun S' _ ↦ marginal_mem_Icc A_priv S' z.1) z.2

/-- **Exact public-vs.-private excess error identity**: for every concept class $\mathcal{H}$,
private-randomness learner $\mathcal{A}_{\mathrm{priv}}$, distribution $\mathcal{D}$, poisoning
budget $\eta \ge 0$, and sample size $n$,
$\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}^{\mathtt{pub}}(\mathrm{publicizeLearner}\,
\mathcal{A}_{\mathrm{priv}}, n) = \mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}
(\mathcal{A}_{\mathrm{priv}}, n)$. -/
theorem pubExcessError_publicizeLearner_eq_excessError {X : Type*} (H : Set (X → Bool))
    (A_priv : RandomizedLearner X) (D : PMF (X × Bool)) {η : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    pubExcessError H D η (publicizeLearner A_priv) n = excessError H D η A_priv n := by
  rw [pubExcessError_def, excessError_def, pubAdvLoss_publicizeLearner_eq_advLoss A_priv D hη n]

/-- **Private-to-public randomness reduction (adversarial loss)**: for every learning rule
$\mathcal{A}_{\mathrm{priv}}$, there exists a learning rule $\mathcal{A}_{\mathrm{pub}}$ whose
public-randomness adversarial loss never exceeds the private-randomness adversarial loss of
$\mathcal{A}_{\mathrm{priv}}$ across all distributions $\mathcal{D}$, sample sizes $n$, and
poisoning budgets $\eta \in (0, 1)$. -/
theorem exists_learner_pubAdvLoss_le_advLoss {X : Type*} (A_priv : RandomizedLearner X) :
    ∃ A_pub : RandomizedLearner X, ∀ (D : PMF (X × Bool)) (n : ℕ) {η : ℝ},
      0 < η → η < 1 → pubAdvLoss D η A_pub n ≤ advLoss D η A_priv n :=
  ⟨publicizeLearner A_priv,
    fun D n {_η} hη₀ _hη₁ ↦ (pubAdvLoss_publicizeLearner_eq_advLoss A_priv D hη₀.le n).le⟩

/-- **Private-to-public randomness reduction (excess error)**: for every learning rule
$\mathcal{A}_{\mathrm{priv}}$, there exists a learning rule $\mathcal{A}_{\mathrm{pub}}$ whose
public-randomness excess error never exceeds the private-randomness excess error of
$\mathcal{A}_{\mathrm{priv}}$ across all concept classes $\mathcal{H}$, distributions
$\mathcal{D}$, sample sizes $n$, and poisoning budgets $\eta \in (0, 1)$. -/
theorem exists_learner_pubExcessError_le_excessError {X : Type*} (A_priv : RandomizedLearner X) :
    ∃ A_pub : RandomizedLearner X,
      ∀ (H : Set (X → Bool)) (D : PMF (X × Bool)) (n : ℕ) {η : ℝ},
        0 < η → η < 1 → pubExcessError H D η A_pub n ≤ excessError H D η A_priv n :=
  ⟨publicizeLearner A_priv, fun H D n {_η} hη₀ _hη₁ ↦
    (pubExcessError_publicizeLearner_eq_excessError H A_priv D hη₀.le n).le⟩

/-- **Public-randomness VC excess error upper bound**: publicizing `vcLearner H d η` achieves
public-randomness excess error at most $36 \sqrt{\eta d} \log \frac{e}{\eta d}$ for VC dimension
$d \ge 1$, $0 < \eta < \frac{1}{4d}$, and $n \ge 1 / \eta$. -/
theorem pubExcessError_publicize_vcLearner_le {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDim H d) (hd : 1 ≤ d) {η : ℝ} (hη₀ : 0 < η) (hη : η < 1 / (4 * (d : ℝ)))
    (D : PMF (X × Bool)) {n : ℕ} (hn : 1 / η ≤ (n : ℝ)) :
    pubExcessError H D η (publicizeLearner (vcLearner H d η)) n ≤
      36 * √(η * (d : ℝ)) * Real.log (Real.exp 1 / (η * (d : ℝ))) := by
  rw [pubExcessError_publicizeLearner_eq_excessError H (vcLearner H d η) D hη₀.le n]
  exact excessError_vcLearner_le hvc hd hη₀ hη D hn

/-! ### 3. Poisoned Learning Curves -/

/-- Every concept class $\mathcal{H}$ of VC dimension $0$ is a singleton $\{h_0\}$. -/
theorem eq_singleton_of_hasVCDim_zero {X : Type*} {H : Set (X → Bool)}
    (hvc : HasVCDim H 0) : ∃ h₀ : X → Bool, H = {h₀} := by
  obtain ⟨h₀, hh₀⟩ := hvc.nonempty
  refine ⟨h₀, Set.Subset.antisymm (fun h hh ↦ ?_) (Set.singleton_subset_iff.mpr hh₀)⟩
  rw [Set.mem_singleton_iff]
  by_contra hne
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  have hshat : Shatters H (({x} : Finset X) : Set X) := fun f ↦ by
    let x₀ : (({x} : Finset X) : Set X) := ⟨x, Finset.mem_coe.mpr (Finset.mem_singleton_self x)⟩
    have hsub : ∀ y : (({x} : Finset X) : Set X), y = x₀ := fun y ↦
      Subtype.ext (Finset.mem_singleton.mp (Finset.mem_coe.mp y.2))
    by_cases hfx : h x = f x₀
    · exact ⟨h, hh, fun y ↦ by rw [hsub y]; exact hfx⟩
    · have hh₀x : h₀ x = f x₀ := by
        cases hb : f x₀ <;> cases hhx : h x <;> cases hh₀_val : h₀ x <;> simp_all
      exact ⟨h₀, hh₀, fun y ↦ by rw [hsub y]; exact hh₀x⟩
  have hcard := hvc.hasVCDimLe {x} hshat
  simp at hcard

private lemma optLoss_singleton {X : Type*} (h₀ : X → Bool) (D : PMF (X × Bool)) :
    optLoss {h₀} D = popLoss D h₀ := by
  rw [optLoss_def, Set.image_singleton, csInf_singleton]

private lemma excessError_singleton_ofDeterministic_le_zero {X : Type*} (h₀ : X → Bool)
    (D : PMF (X × Bool)) (η : ℝ) (n : ℕ) :
    excessError {h₀} D η (RandomizedLearner.ofDeterministic (fun _ ↦ h₀)) n ≤ 0 := by
  rw [excessError_def, optLoss_singleton, sub_nonpos, advLoss_def, popLoss_def]
  have hpt : ∀ (S : Fin n → X × Bool) (z : X × Bool),
      sSup ((fun S' ↦ seedExpect (fun r ↦
        labelLoss ((RandomizedLearner.ofDeterministic (fun _ ↦ h₀)).predict r S' z.1) z.2)) ''
        hammingBall η S) ≤ labelLoss (h₀ z.1) z.2 := fun _ z ↦ by
    refine Real.sSup_le ?_ (labelLoss_nonneg (h₀ z.1) z.2)
    rintro _ ⟨_, _, rfl⟩
    exact (seedExpect_const (labelLoss_nonneg (h₀ z.1) z.2)).le
  have hD : ∀ S : Fin n → X × Bool,
      pmfExpect D (fun z ↦ sSup ((fun S' ↦ seedExpect (fun r ↦
        labelLoss ((RandomizedLearner.ofDeterministic (fun _ ↦ h₀)).predict r S' z.1) z.2)) ''
        hammingBall η S)) ≤ pmfExpect D (fun z ↦ labelLoss (h₀ z.1) z.2) := fun S ↦
    pmfExpect_mono_of_nonneg_le
      (fun _ ↦ Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact seedExpect_nonneg _))
      (fun z ↦ labelLoss_le_one (h₀ z.1) z.2) (hpt S)
  exact pmfExpect_le_of_le_const
    (fun _ ↦ pmfExpect_nonneg fun _ ↦
      Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact seedExpect_nonneg _))
    hD

private lemma excessError_singleton_pure_nonneg {X : Type*} (x₀ : X) (h₀ : X → Bool)
    (η : ℝ) (A : RandomizedLearner X) (n : ℕ) :
    0 ≤ excessError {h₀} (PMF.pure (x₀, h₀ x₀)) η A n := by
  have hopt : optLoss {h₀} (PMF.pure (x₀, h₀ x₀)) = 0 := by
    rw [optLoss_singleton, popLoss_def, pmfExpect_pure, labelLoss_self]
  rw [excessError_def, hopt, sub_zero]
  exact advLoss_nonneg (PMF.pure (x₀, h₀ x₀)) η A n

private def clampedBudget (d : ℕ) (η : ℝ) : ℝ :=
  if η < 1 / (d : ℝ) then η else 1 / (2 * (d : ℝ))

private lemma clampedBudget_spec {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη₀ : 0 < η) :
    0 < clampedBudget d η ∧ clampedBudget d η ≤ η ∧ clampedBudget d η < 1 / (d : ℝ) ∧
      min (√((d : ℝ) * η)) 1 / √2 ≤ √((d : ℝ) * clampedBudget d η) ∧
      1 / ((d : ℝ) * clampedBudget d η) ≤ 2 * max 1 (1 / ((d : ℝ) * η)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1_le_sqrt2 : (1 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  dsimp [clampedBudget]; split_ifs with hlt
  · have hdη_lt : (d : ℝ) * η < 1 :=
      (mul_lt_mul_of_pos_left hlt hd_pos).trans_eq (mul_one_div_cancel hd_pos.ne')
    refine ⟨hη₀, le_rfl, hlt, ?_, ?_⟩
    · rw [min_eq_left (Real.sqrt_le_one.mpr hdη_lt.le)]
      exact div_le_self (Real.sqrt_nonneg _) h1_le_sqrt2
    · linarith [le_max_left (1 : ℝ) (1 / ((d : ℝ) * η)),
        le_max_right (1 : ℝ) (1 / ((d : ℝ) * η))]
  · have hhalf_lt : 1 / (2 * (d : ℝ)) < 1 / (d : ℝ) :=
      one_div_lt_one_div_of_lt hd_pos (by linarith)
    have hprod : (d : ℝ) * (1 / (2 * (d : ℝ))) = 1 / 2 := by field_simp [hd_pos.ne']
    refine ⟨by positivity, hhalf_lt.le.trans (not_lt.mp hlt), hhalf_lt, ?_, ?_⟩
    · rw [hprod, Real.sqrt_div zero_le_one, Real.sqrt_one]
      exact div_le_div_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg 2)
    · rw [hprod, show (1 : ℝ) / (1 / 2) = 2 by norm_num]
      linarith [le_max_left (1 : ℝ) (1 / ((d : ℝ) * η))]

private lemma sqrt_div_36_le_sqrt_sub_exp {d : ℕ} (hd : 1 ≤ d) {η' : ℝ} (hη'₀ : 0 < η')
    {n : ℕ} (hn : (6 / η') * Real.log (64 / √((d : ℝ) * η')) ≤ (n : ℝ)) :
    √((d : ℝ) * η') / 36 ≤ √((d : ℝ) * η') / (16 * √2) - Real.exp (-η' * (n : ℝ) / 6) := by
  have hsqrt_pos : 0 < √((d : ℝ) * η') := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hd) hη'₀)
  have hlog_le : Real.log (64 / √((d : ℝ) * η')) ≤ η' * (n : ℝ) / 6 := by
    have hmul := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ η' / 6)
    have hc : (η' / 6) * ((6 / η') * Real.log (64 / √((d : ℝ) * η'))) =
        Real.log (64 / √((d : ℝ) * η')) := by field_simp [hη'₀.ne']
    linarith
  have hexp_le : Real.exp (-η' * (n : ℝ) / 6) ≤ √((d : ℝ) * η') / 64 :=
    (Real.exp_le_exp.mpr (by linarith : -η' * (n : ℝ) / 6 ≤
      -Real.log (64 / √((d : ℝ) * η')))).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 64 / √((d : ℝ) * η')), inv_div])
  have h25 : 25 * √2 ≤ 36 := by
    nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2), Real.sqrt_pos.mpr zero_lt_two]
  have hconst : (1 : ℝ) / 36 ≤ 1 / (16 * √2) - 1 / 64 := by
    have hiff : (25 : ℝ) / 576 ≤ 1 / (16 * √2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith
  have hmain : √((d : ℝ) * η') / 36 ≤ √((d : ℝ) * η') / (16 * √2) - √((d : ℝ) * η') / 64 := by
    simpa only [div_eq_mul_inv, mul_sub, one_mul] using
      mul_le_mul_of_nonneg_left hconst hsqrt_pos.le
  linarith

/-- **Poisoned learning-curve lower bound for positive VC dimension**: for every concept class
$\mathcal{H}$ with VC dimension $d \ge 1$, poisoning budget $\eta > 0$, and randomized learner
$\mathcal{A}$, there exists a single distribution $\mathcal{D}$ forcing
$\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}(\mathcal{A}, n) \ge
\frac{\min(\sqrt{d\eta}, 1)}{36\sqrt{2}}$ for infinitely many sample sizes $n \in \mathbb{N}$. -/
theorem exists_dist_infinite_excessError_ge_of_pos {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDim H d) (hd : 1 ≤ d) {η : ℝ} (hη₀ : 0 < η) (A : RandomizedLearner X) :
    ∃ D : PMF (X × Bool),
      {n : ℕ | min (√((d : ℝ) * η)) 1 / (36 * √2) ≤ excessError H D η A n}.Infinite := by
  obtain ⟨hη'₀, hη'_le, hη'_lt, hmin_le, _⟩ := clampedBudget_spec hd hη₀
  set η' := clampedBudget d η
  obtain ⟨D_set, _hD_ne, hD_all⟩ :=
    exists_finite_support_excessError_ge_sqrt_sub_exp hvc hd hη'₀ hη'_lt
  let T : ℝ := (6 / η') * Real.log (64 / √((d : ℝ) * η'))
  let N₀ : ℕ := ⌈T⌉₊ + 1
  let badSet (D : PMF (X × Bool)) : Set ℕ :=
    {n : ℕ | min (√((d : ℝ) * η)) 1 / (36 * √2) ≤ excessError H D η A n}
  have hsub : Set.Ici N₀ ⊆ ⋃ D ∈ (D_set : Set (PMF (X × Bool))), badSet D := fun n hn_ge ↦ by
    have hn_pos : 0 < n := lt_of_lt_of_le (Nat.succ_pos ⌈T⌉₊) hn_ge
    have hTn : T ≤ (n : ℝ) := (Nat.le_ceil T).trans
      ((by exact_mod_cast Nat.le_succ ⌈T⌉₊ : (⌈T⌉₊ : ℝ) ≤ N₀).trans (by exact_mod_cast hn_ge))
    obtain ⟨D, hD_mem, hD_err⟩ := hD_all A hn_pos
    have h1 : min (√((d : ℝ) * η)) 1 / (36 * √2) ≤ √((d : ℝ) * η') / 36 := by
      rw [show (36 : ℝ) * √2 = √2 * 36 by ring, ← div_div]
      exact div_le_div_of_nonneg_right hmin_le (by norm_num)
    have h2 : √((d : ℝ) * η') / 36 ≤ excessError H D η' A n :=
      (sqrt_div_36_le_sqrt_sub_exp hd hη'₀ hTn).trans hD_err
    have h3 : excessError H D η' A n ≤ excessError H D η A n :=
      excessError_mono_budget H D hη'₀.le hη'_le A n
    exact Set.mem_biUnion (Finset.mem_coe.mpr hD_mem) (h1.trans (h2.trans h3))
  by_contra hnone
  push Not at hnone
  have hfin : (⋃ D ∈ (D_set : Set (PMF (X × Bool))), badSet D).Finite :=
    D_set.finite_toSet.biUnion fun D _ ↦ hnone D
  exact Set.Ici_infinite N₀ (hfin.subset hsub)

/-- **Poisoned learning-curve lower bound for arbitrary VC dimension**: on any nonempty domain $X$,
for every concept class $\mathcal{H}$ with VC dimension $d \in \mathbb{N}$, poisoning budget
$\eta > 0$, and randomized learner $\mathcal{A}$, some distribution $\mathcal{D}$ forces
$\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}(\mathcal{A}, n) \ge
\frac{\min(\sqrt{d\eta}, 1)}{36\sqrt{2}}$ for infinitely many sample sizes $n \in \mathbb{N}$. -/
theorem exists_dist_infinite_excessError_ge {X : Type*} [Nonempty X] {H : Set (X → Bool)}
    {d : ℕ} (hvc : HasVCDim H d) {η : ℝ} (hη₀ : 0 < η) (A : RandomizedLearner X) :
    ∃ D : PMF (X × Bool),
      {n : ℕ | min (√((d : ℝ) * η)) 1 / (36 * √2) ≤ excessError H D η A n}.Infinite := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨h₀, rfl⟩ := eq_singleton_of_hasVCDim_zero hvc
    refine ⟨PMF.pure (x₀, h₀ x₀), Set.infinite_univ.mono fun n _ ↦ ?_⟩
    simpa using excessError_singleton_pure_nonneg x₀ h₀ η A n
  · exact exists_dist_infinite_excessError_ge_of_pos hvc hd hη₀ A

/-- **Poisoned learning curves**: on any nonempty domain $X$, for every concept class $\mathcal{H}$
with VC dimension $d \in \mathbb{N}$, poisoning budget $\eta \in (0, 1)$, and learning rule
$\mathcal{A}$, there exists a distribution $\mathcal{D}$ forcing excess error at least
$\frac{\min(\sqrt{d\eta}, 1)}{36\sqrt{2}}$ for infinitely many sample sizes $n \in \mathbb{N}$. -/
theorem poisoned_learning_curves {X : Type*} [Nonempty X] {H : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDim H d) {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) (A : RandomizedLearner X) :
    ∃ D : PMF (X × Bool),
      {n : ℕ | min (√((d : ℝ) * η)) 1 / (36 * √2) ≤ excessError H D η A n}.Infinite :=
  exists_dist_infinite_excessError_ge hvc hη.1 A

/-! ### 4. Full-Range Minimax Excess Error Rates -/

/-- Logarithmic factor $1 + \log \max(1, \frac{1}{d\eta})$ governing the minimax excess error rate
across all poisoning budgets $\eta > 0$. -/
def vcLogFactor (d : ℕ) (η : ℝ) : ℝ :=
  1 + Real.log (max 1 (1 / ((d : ℝ) * η)))

/-- Definitional expansion of `vcLogFactor`. -/
lemma vcLogFactor_def (d : ℕ) (η : ℝ) :
    vcLogFactor d η = 1 + Real.log (max 1 (1 / ((d : ℝ) * η))) := rfl

/-- `vcLogFactor d η` is bounded below by $1$ for all $d \in \mathbb{N}$ and
$\eta \in \mathbb{R}$. -/
theorem one_le_vcLogFactor (d : ℕ) (η : ℝ) : 1 ≤ vcLogFactor d η := by
  have hnn : 0 ≤ Real.log (max 1 (1 / ((d : ℝ) * η))) := Real.log_nonneg (le_max_left _ _)
  rw [vcLogFactor_def]; linarith

/-- Positivity of `vcLogFactor d η`. -/
theorem vcLogFactor_pos (d : ℕ) (η : ℝ) : 0 < vcLogFactor d η :=
  lt_of_lt_of_le zero_lt_one (one_le_vcLogFactor d η)

/-- At VC dimension $d = 0$, `vcLogFactor 0 η = 1`. -/
@[simp] theorem vcLogFactor_zero_left (η : ℝ) : vcLogFactor 0 η = 1 := by simp [vcLogFactor]

/-- When $d \ge 1$, $\eta > 0$, and $d\eta \le 1$, `vcLogFactor d η` equals
$\log \frac{e}{\eta d}$. -/
theorem vcLogFactor_eq_log_exp_div {d : ℕ} {η : ℝ} (hd : 1 ≤ d) (hη₀ : 0 < η)
    (hle : (d : ℝ) * η ≤ 1) :
    vcLogFactor d η = Real.log (Real.exp 1 / (η * (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdη_pos : 0 < (d : ℝ) * η := mul_pos hd_pos hη₀
  have h1_le : 1 ≤ 1 / ((d : ℝ) * η) := (one_le_div hdη_pos).mpr hle
  rw [vcLogFactor_def, max_eq_right h1_le,
    show 1 + Real.log (1 / ((d : ℝ) * η)) =
      Real.log (Real.exp 1) + Real.log (1 / ((d : ℝ) * η)) by rw [Real.log_exp],
    ← Real.log_mul (Real.exp_pos 1).ne' (one_div_pos.mpr hdη_pos).ne',
    mul_one_div, mul_comm (d : ℝ) η]

/-- **Full-range minimax upper bound for positive VC dimension**: for every concept class
$\mathcal{H}$ with VC dimension $d \ge 1$ and poisoning budget $\eta > 0$, there exists a
randomized learner $\mathcal{A}$ achieving
$\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}(\mathcal{A}, n) \le
36 \min(\sqrt{d\eta}, 1)\,\mathrm{vcLogFactor}(d, \eta)$ for all distributions $\mathcal{D}$ and
sample sizes $n \ge 1 / \eta$. -/
theorem main_intro_upper_bound_of_pos {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDim H d) (hd : 1 ≤ d) {η : ℝ} (hη₀ : 0 < η) :
    ∃ A : RandomizedLearner X, ∀ (D : PMF (X × Bool)) (n : ℕ), 1 / η ≤ (n : ℝ) →
      excessError H D η A n ≤ 36 * min (√((d : ℝ) * η)) 1 * vcLogFactor d η := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  by_cases hη : η < 1 / (4 * (d : ℝ))
  · have hdη_lt : (d : ℝ) * η < 1 / 4 := by
      have := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hd_pos)).mp hη
      linarith
    have hsqrt_le : √((d : ℝ) * η) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    refine ⟨vcLearner H d η, fun D n hn ↦ ?_⟩
    rw [min_eq_left hsqrt_le, vcLogFactor_eq_log_exp_div hd hη₀ (by linarith), mul_comm (d : ℝ) η]
    exact excessError_vcLearner_le hvc hd hη₀ hη D hn
  · have hge : 1 / (4 * (d : ℝ)) ≤ η := not_lt.mp hη
    have hdη_ge : 1 / 4 ≤ (d : ℝ) * η := by
      have := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hd_pos)).mp hge
      linarith
    have hmin_ge : 1 / 2 ≤ min (√((d : ℝ) * η)) 1 :=
      le_min (Real.le_sqrt_of_sq_le (by linarith)) (by norm_num)
    refine ⟨vcLearner H d η, fun D n _hn ↦ (excessError_le_one H D η _ n).trans ?_⟩
    nlinarith [one_le_vcLogFactor d η]

/-- **Full-range minimax upper bound**: for every concept class $\mathcal{H}$ with VC dimension
$d \in \mathbb{N}$ and poisoning budget $\eta > 0$, there exists a randomized learner $\mathcal{A}$
achieving $\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}(\mathcal{A}, n) \le
36 \min(\sqrt{d\eta}, 1)\,\mathrm{vcLogFactor}(d, \eta)$ for all distributions $\mathcal{D}$ and
sample sizes $n \ge 1 / \eta$. -/
theorem main_intro_upper_bound {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDim H d) {η : ℝ} (hη₀ : 0 < η) :
    ∃ A : RandomizedLearner X, ∀ (D : PMF (X × Bool)) (n : ℕ), 1 / η ≤ (n : ℝ) →
      excessError H D η A n ≤ 36 * min (√((d : ℝ) * η)) 1 * vcLogFactor d η := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨h₀, rfl⟩ := eq_singleton_of_hasVCDim_zero hvc
    refine ⟨RandomizedLearner.ofDeterministic (fun _ ↦ h₀), fun D n _hn ↦ ?_⟩
    refine (excessError_singleton_ofDeterministic_le_zero h₀ D η n).trans ?_
    exact mul_nonneg (mul_nonneg (by norm_num) (le_min (Real.sqrt_nonneg _) zero_le_one))
      (vcLogFactor_pos 0 η).le
  · exact main_intro_upper_bound_of_pos hvc hd hη₀

private lemma six_mul_log_64_div_sqrt_le {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη₀ : 0 < η) :
    6 * Real.log (64 / √((d : ℝ) * clampedBudget d η)) ≤ 39 * vcLogFactor d η := by
  obtain ⟨hη'₀, _, _, _, hinv_le⟩ := clampedBudget_spec hd hη₀
  set η' := clampedBudget d η
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let u : ℝ := (d : ℝ) * η'
  have hu_pos : 0 < u := mul_pos hd_pos hη'₀
  let K : ℝ := max 1 (1 / ((d : ℝ) * η))
  have hK_ge : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge
  have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK_ge
  have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h8192_le : (8192 : ℝ) ≤ Real.exp 13 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2_le_exp 13
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    exact hpow
  have hsq_le : (64 / √u) ^ 2 ≤ Real.exp 13 * K := by
    have hsq_eq : (64 / √u) ^ 2 = 4096 * (1 / u) := by
      rw [div_pow, Real.sq_sqrt hu_pos.le]; norm_num; ring
    have h1 : 4096 * (1 / u) ≤ 8192 * K := by dsimp [u, K]; linarith
    have h2 : 8192 * K ≤ Real.exp 13 * K := mul_le_mul_of_nonneg_right h8192_le hK_pos.le
    linarith
  have harg_pos : 0 < 64 / √u := div_pos (by norm_num) (Real.sqrt_pos.mpr hu_pos)
  have hlog_sq := Real.log_le_log (sq_pos_of_pos harg_pos) hsq_le
  rw [Real.log_pow, Real.log_mul (Real.exp_pos 13).ne' hK_pos.ne', Real.log_exp] at hlog_sq
  have hL_eq : vcLogFactor d η = 1 + Real.log K := rfl
  linarith

/-- **Full-range minimax lower bound for positive VC dimension**: for every concept class
$\mathcal{H}$ with VC dimension $d \ge 1$, randomized learner $\mathcal{A}$, poisoning budget
$\eta > 0$, and sample size $n > 0$, some distribution $\mathcal{D}$ forces
$\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}(\mathcal{A}, n) \ge
\frac{\min(\sqrt{d\eta}, 1)}{192 \sqrt{\mathrm{vcLogFactor}(d, \eta)}}$. -/
theorem main_intro_lower_bound_of_pos {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDim H d) (hd : 1 ≤ d) (A : RandomizedLearner X)
    {η : ℝ} (hη₀ : 0 < η) {n : ℕ} (hn : 0 < n) :
    ∃ D : PMF (X × Bool),
      min (√((d : ℝ) * η)) 1 / (192 * √(vcLogFactor d η)) ≤ excessError H D η A n := by
  obtain ⟨hη'₀, hη'_le, hη'_lt, hM_le, _⟩ := clampedBudget_spec hd hη₀
  set η' := clampedBudget d η
  let L : ℝ := vcLogFactor d η
  let M : ℝ := min (√((d : ℝ) * η)) 1
  have hL_ge_one : 1 ≤ L := one_le_vcLogFactor d η
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge_one
  have hsqrtL_ge_one : 1 ≤ √L := Real.le_sqrt_of_sq_le (by linarith)
  have hM_nn : 0 ≤ M := le_min (Real.sqrt_nonneg _) zero_le_one
  have hM_le_one : M ≤ 1 := min_le_right _ _
  let T : ℝ := (6 / η') * Real.log (64 / √((d : ℝ) * η'))
  rcases le_or_gt T (n : ℝ) with hTn | hTn
  · obtain ⟨D, hD⟩ := exists_excessError_ge_sqrt_div_36 hvc hd A hη'₀ hη'_lt hTn
    refine ⟨D, ?_⟩
    have hsqrt2_le : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hdenom : 36 * √2 ≤ 192 * √L := by linarith
    have h1 : M / (192 * √L) ≤ M / (36 * √2) :=
      div_le_div_of_nonneg_left hM_nn (by positivity) hdenom
    have h2 : M / (36 * √2) ≤ √((d : ℝ) * η') / 36 := by
      rw [show (36 : ℝ) * √2 = √2 * 36 by ring, ← div_div]
      exact div_le_div_of_nonneg_right hM_le (by norm_num)
    exact (h1.trans (h2.trans hD)).trans (excessError_mono_budget H D hη'₀.le hη'_le A n)
  · obtain ⟨D, hD⟩ := exists_excessError_ge_min_sqrt_div hvc hd A hη₀.le hn
    refine ⟨D, ?_⟩
    rcases le_or_gt 1 (√((d : ℝ) / (n : ℝ))) with hbig | hsmall
    · rw [min_eq_right hbig] at hD
      have h1 : M / (192 * √L) ≤ 1 / 16 := by
        refine (div_le_div_of_nonneg_right hM_le_one (by positivity)).trans ?_
        exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      exact h1.trans hD
    · rw [min_eq_left hsmall.le] at hD
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hlog_bound := six_mul_log_64_div_sqrt_le hd hη₀
      have hT_le : T ≤ 39 * L / η' := by
        dsimp [T]
        rw [div_mul_eq_mul_div, mul_comm 6 _]
        exact div_le_div_of_nonneg_right
          (by simpa [mul_comm] using hlog_bound) hη'₀.le
      have hn_le : (n : ℝ) ≤ 39 * L / η' := hTn.le.trans hT_le
      have hdn_ge : ((d : ℝ) * η') / (39 * L) ≤ (d : ℝ) / (n : ℝ) := by
        refine (le_of_eq ?_).trans (div_le_div_of_nonneg_left hd_pos.le hn_pos hn_le)
        field_simp [hη'₀.ne', hL_pos.ne']
      have hM_sq : M ^ 2 / 2 ≤ (d : ℝ) * η' := by
        have hsq := pow_le_pow_left₀ (by positivity) hM_le 2
        rwa [div_pow, Real.sq_sqrt zero_le_two,
          Real.sq_sqrt (mul_pos hd_pos hη'₀).le] at hsq
      have hlhs_le : M / (192 * √L) ≤ √((d : ℝ) / (n : ℝ)) / 16 := by
        refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
        have hlhs_sq : (M / (192 * √L)) ^ 2 = M ^ 2 / (36864 * L) := by
          rw [div_pow, mul_pow, Real.sq_sqrt hL_pos.le]; ring
        have hrhs_sq : (√((d : ℝ) / (n : ℝ)) / 16) ^ 2 = ((d : ℝ) / (n : ℝ)) / 256 := by
          rw [div_pow, Real.sq_sqrt (div_nonneg hd_pos.le hn_pos.le)]; ring
        rw [hlhs_sq, hrhs_sq]
        have hstep1 : M ^ 2 / (36864 * L) ≤ M ^ 2 / (19968 * L) :=
          div_le_div_of_nonneg_left (sq_nonneg M) (by positivity) (by linarith)
        have hstep2 : M ^ 2 / (19968 * L) ≤ (((d : ℝ) * η') / (39 * L)) / 256 := by
          rw [div_div, show (39 : ℝ) * L * 256 = 9984 * L by ring]
          have := div_le_div_of_nonneg_right hM_sq (by positivity : 0 ≤ 9984 * L)
          rwa [div_div, show (2 : ℝ) * (9984 * L) = 19968 * L by ring] at this
        exact hstep1.trans (hstep2.trans (div_le_div_of_nonneg_right hdn_ge (by norm_num)))
      exact hlhs_le.trans hD

/-- **Full-range minimax lower bound**: on any nonempty domain $X$, for every concept class
$\mathcal{H}$ with VC dimension $d \in \mathbb{N}$, randomized learner $\mathcal{A}$, poisoning
budget $\eta > 0$, and sample size $n > 0$, some distribution $\mathcal{D}$ forces
$\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}(\mathcal{A}, n) \ge
\frac{\min(\sqrt{d\eta}, 1)}{192 \sqrt{\mathrm{vcLogFactor}(d, \eta)}}$. -/
theorem main_intro_lower_bound {X : Type*} [Nonempty X] {H : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDim H d) (A : RandomizedLearner X) {η : ℝ} (hη₀ : 0 < η)
    {n : ℕ} (hn : 0 < n) :
    ∃ D : PMF (X × Bool),
      min (√((d : ℝ) * η)) 1 / (192 * √(vcLogFactor d η)) ≤ excessError H D η A n := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨h₀, rfl⟩ := eq_singleton_of_hasVCDim_zero hvc
    refine ⟨PMF.pure (x₀, h₀ x₀), ?_⟩
    simpa using excessError_singleton_pure_nonneg x₀ h₀ η A n
  · exact main_intro_lower_bound_of_pos hvc hd A hη₀ hn

/-- **Full-range minimax main result for positive VC dimension**: combined upper and lower excess
error bounds for any concept class $\mathcal{H}$ of VC dimension $d \ge 1$ and poisoning budget
$\eta \in (0, 1)$. -/
theorem main_intro_result_of_pos {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDim H d) (hd : 1 ≤ d) {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ A : RandomizedLearner X, ∀ (D : PMF (X × Bool)) (n : ℕ), 1 / η ≤ (n : ℝ) →
      excessError H D η A n ≤ 36 * min (√((d : ℝ) * η)) 1 * vcLogFactor d η) ∧
    (∀ (A : RandomizedLearner X) {n : ℕ}, 0 < n →
      ∃ D : PMF (X × Bool),
        min (√((d : ℝ) * η)) 1 / (192 * √(vcLogFactor d η)) ≤ excessError H D η A n) :=
  ⟨main_intro_upper_bound_of_pos hvc hd hη.1,
    fun A {_n} hn ↦ main_intro_lower_bound_of_pos hvc hd A hη.1 hn⟩

/-- **Full-range minimax main result**: on any nonempty domain $X$, for every concept class
$\mathcal{H}$ of VC dimension $d \in \mathbb{N}$ and poisoning budget $\eta \in (0, 1)$, there
exists a randomized learner achieving excess error at most
$36 \min(\sqrt{d\eta}, 1)\,\mathrm{vcLogFactor}(d, \eta)$ for all $n \ge 1 / \eta$, and every
randomized learner incurs excess error at least
$\frac{\min(\sqrt{d\eta}, 1)}{192 \sqrt{\mathrm{vcLogFactor}(d, \eta)}}$ on some distribution for
every $n > 0$. -/
theorem main_intro_result {X : Type*} [Nonempty X] {H : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDim H d) {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ A : RandomizedLearner X, ∀ (D : PMF (X × Bool)) (n : ℕ), 1 / η ≤ (n : ℝ) →
      excessError H D η A n ≤ 36 * min (√((d : ℝ) * η)) 1 * vcLogFactor d η) ∧
    (∀ (A : RandomizedLearner X) {n : ℕ}, 0 < n →
      ∃ D : PMF (X × Bool),
        min (√((d : ℝ) * η)) 1 / (192 * √(vcLogFactor d η)) ≤ excessError H D η A n) :=
  ⟨main_intro_upper_bound hvc hη.1, fun A {_n} hn ↦ main_intro_lower_bound hvc A hη.1 hn⟩

end Papers.arxiv_2506_03075
