module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Noarov, Riccardo Fogliato, Martin
   Bertran, Aaron Roth, "Stronger Neyman Regret Guarantees for Adaptive Experimental Design",
   arXiv:2502.17427 (v1), https://arxiv.org/abs/2502.17427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17427.AdaptiveDesigns

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ClipOGD Algorithm and $\mathrm{ClipOGD}^{\mathrm{SC}}$ Adaptive Design

This module formalizes the ClipOGD meta-algorithm (`\label{alg:strong}`, Algorithm 1) of Dai et
al. (2023) and the strongly convex instantiation $\mathrm{ClipOGD}^{\mathrm{SC}}$ from Section
3.1 of *Stronger Neyman Regret Guarantees for Adaptive Experimental
Design* (`arXiv:2502.17427v1`, `arxiv_version.tex`), together with
its clipping, measurability, and adaptive design protocol properties under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_17427.clipToInterval`: symmetric interval projection
  $\Pi_{[\delta, 1 - \delta]}$.
- `Papers.arxiv_2502_17427.abs_clipToInterval_sub_le`: projection non-expansiveness bound
  with boundary clipping slack.
- `Papers.arxiv_2502_17427.clipOgdGradient`, `Papers.arxiv_2502_17427.clipOgdStep`,
  `Papers.arxiv_2502_17427.clipOgdIterates`, `Papers.arxiv_2502_17427.clipOgdSC`:
  ClipOGD gradient estimator, projected gradient update, general iterate sequence, and the
  $\mathrm{ClipOGD}^{\mathrm{SC}}$ propensity schedule.
- `Papers.arxiv_2502_17427.clipOgdSC_isClipped`,
  `Papers.arxiv_2502_17427.clipOgdSC_stronglyMeasurable`,
  `Papers.arxiv_2502_17427.clipOgdSC_isAdaptiveDesign`: clipping, adaptedness, and sequential
  adaptive design packaging for $\mathrm{ClipOGD}^{\mathrm{SC}}$.

## Source correspondence

Corresponds to `arxiv_version.tex` (Section 3.1, Algorithm 1
`\label{alg:strong}`, and $\mathrm{ClipOGD}^{\mathrm{SC}}$).
-/

public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_17427

/-! ### ClipOGD Algorithm and $\mathrm{ClipOGD}^{\mathrm{SC}}$ Instantiation -/

section ClipOgdDefinitions

/-- Orthogonal projection $\Pi_{[\delta, 1 - \delta]}(x) = \max\{\delta, \min\{1 - \delta, x\}\}$
onto the symmetric clipped interval $[\delta, 1 - \delta]$. -/
def clipToInterval (δ x : ℝ) : ℝ :=
  max δ (min (1 - δ) x)

/-- Definitional unfolding of `clipToInterval`. -/
lemma clipToInterval_def (δ x : ℝ) : clipToInterval δ x = max δ (min (1 - δ) x) := by
  rfl

lemma clipToInterval_mem_Icc {δ : ℝ} (hδ : δ ≤ 1 - δ) (x : ℝ) :
    clipToInterval δ x ∈ Set.Icc δ (1 - δ) := by
  refine ⟨le_max_left δ _, max_le hδ (min_le_left (1 - δ) x)⟩

lemma clipToInterval_eq_self {δ x : ℝ} (hx : x ∈ Set.Icc δ (1 - δ)) :
    clipToInterval δ x = x := by
  simp only [clipToInterval, min_eq_right hx.2, max_eq_right hx.1]

/-- Projection distance bound (Lemma C.1 of Dai et al., 2023): for $0 \le \delta \le 1 - \delta$
and $p^* \in [0, 1]$,
$$
  |\Pi_{[\delta, 1 - \delta]}(x) - p^*|
  \le |x - p^*| + \delta \cdot \mathbf{1}_{p^* \notin [\delta, 1 - \delta]}.
$$ -/
lemma abs_clipToInterval_sub_le {δ pStar : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 - δ)
    (hp : pStar ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    |clipToInterval δ x - pStar| ≤
      |x - pStar| + (if pStar ∈ Set.Icc δ (1 - δ) then 0 else δ) := by
  by_cases hx_lo : x < δ
  · have hclip : clipToInterval δ x = δ := by
      have hmin : min (1 - δ) x = x := min_eq_right (le_of_lt (lt_of_lt_of_le hx_lo hδ))
      simp [clipToInterval, hmin, le_of_lt hx_lo]
    rw [hclip]
    by_cases hp_in : pStar ∈ Set.Icc δ (1 - δ)
    · simp only [hp_in, ↓reduceIte, add_zero]
      rw [abs_of_nonpos (sub_nonpos.mpr hp_in.1), abs_of_nonpos (by linarith [hp_in.1])]
      linarith
    · simp only [hp_in, ↓reduceIte]
      by_cases hp_lt : pStar < δ
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hp_lt))]
        have habs : 0 ≤ |x - pStar| := abs_nonneg _
        linarith [hp.1]
      · push Not at hp_lt
        have hp_gt : 1 - δ < pStar := by
          by_contra hle
          push Not at hle
          exact hp_in ⟨hp_lt, hle⟩
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
  · push Not at hx_lo
    by_cases hx_hi : 1 - δ < x
    · have hclip : clipToInterval δ x = 1 - δ := by
        have hmin : min (1 - δ) x = 1 - δ := min_eq_left (le_of_lt hx_hi)
        simp [clipToInterval, hmin, hδ]
      rw [hclip]
      by_cases hp_in : pStar ∈ Set.Icc δ (1 - δ)
      · simp only [hp_in, ↓reduceIte, add_zero]
        rw [abs_of_nonneg (sub_nonneg.mpr hp_in.2), abs_of_nonneg (by linarith [hp_in.2])]
        linarith
      · simp only [hp_in, ↓reduceIte]
        by_cases hp_gt : 1 - δ < pStar
        · rw [abs_of_nonpos (by linarith)]
          have habs : 0 ≤ |x - pStar| := abs_nonneg _
          linarith [hp.2]
        · push Not at hp_gt
          have hp_lt : pStar < δ := by
            by_contra hge
            push Not at hge
            exact hp_in ⟨hge, hp_gt⟩
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
    · push Not at hx_hi
      rw [clipToInterval_eq_self ⟨hx_lo, hx_hi⟩]
      split_ifs <;> linarith

/-- Unbiased single-round Neyman gradient estimator (`\label{alg:strong}`, Algorithm 1)
$$
  g_t = Y_t^2 \left(-\frac{Z_t}{p_t^3} + \frac{1 - Z_t}{(1 - p_t)^3}\right)
$$
evaluated at round $t \in \mathbb{N}$ where $Y_t = y_t(Z_t)$. -/
noncomputable def clipOgdGradient (y : ℕ → Bool → ℝ) (p : ℕ → ℝ) (Z : ℕ → Bool) (t : ℕ) : ℝ :=
  if Z t then -(y t true ^ 2 / p t ^ 3) else y t false ^ 2 / (1 - p t) ^ 3

/-- Definitional unfolding of `clipOgdGradient`. -/
lemma clipOgdGradient_def (y : ℕ → Bool → ℝ) (p : ℕ → ℝ) (Z : ℕ → Bool) (t : ℕ) :
    clipOgdGradient y p Z t =
      if Z t then -(y t true ^ 2 / p t ^ 3) else y t false ^ 2 / (1 - p t) ^ 3 := by
  rfl

/-- Single projected gradient step $\Pi_{[\delta, 1 - \delta]}(p - \eta g)$. -/
def clipOgdStep (η δ p g : ℝ) : ℝ :=
  clipToInterval δ (p - η * g)

/-- Definitional unfolding of `clipOgdStep`. -/
lemma clipOgdStep_def (η δ p g : ℝ) : clipOgdStep η δ p g = clipToInterval δ (p - η * g) := by
  rfl

/-- General ClipOGD iterate sequence (`\label{alg:strong}`, Algorithm 1): initializes
$p_0 = \Pi_{[\delta_1, 1 - \delta_1]}(1/2)$ and updates
$p_{t+1} = \Pi_{[\delta_{t+2}, 1 - \delta_{t+2}]}(p_t - \eta_{t+2} g_t)$ for $t \in \mathbb{N}$
(aligning 0-indexed round $t$ with 1-indexed round $t + 1$). -/
noncomputable def clipOgdIterates (y : ℕ → Bool → ℝ) (η δ : ℕ → ℝ) (Z : ℕ → Bool) : ℕ → ℝ
  | 0 => clipToInterval (δ 1) (1 / 2)
  | t + 1 =>
      let pt := clipOgdIterates y η δ Z t
      let gt := if Z t then -(y t true ^ 2 / pt ^ 3) else y t false ^ 2 / (1 - pt) ^ 3
      clipOgdStep (η (t + 2)) (δ (t + 2)) pt gt

@[simp]
lemma clipOgdIterates_zero (y : ℕ → Bool → ℝ) (η δ : ℕ → ℝ) (Z : ℕ → Bool) :
    clipOgdIterates y η δ Z 0 = clipToInterval (δ 1) (1 / 2) := by
  rfl

lemma clipOgdIterates_succ (y : ℕ → Bool → ℝ) (η δ : ℕ → ℝ) (Z : ℕ → Bool) (t : ℕ) :
    clipOgdIterates y η δ Z (t + 1) =
      clipOgdStep (η (t + 2)) (δ (t + 2)) (clipOgdIterates y η δ Z t)
        (clipOgdGradient y (clipOgdIterates y η δ Z) Z t) := by
  rfl

/-- $\mathrm{ClipOGD}^{\mathrm{SC}}$ propensity sequence (`\label{thm:regret}`, Theorem 1),
instantiating `clipOgdIterates` with step size $\eta_s = \frac{1}{2 c^2 s}$ and clipping rate
$\delta_s = \frac{1}{h(s)}$. -/
noncomputable def clipOgdSC (y : ℕ → Bool → ℝ) (c : ℝ) (h : ℝ → ℝ) (Z : ℕ → Bool) (t : ℕ) : ℝ :=
  clipOgdIterates y (fun s ↦ 1 / (2 * c ^ 2 * (s : ℝ))) (fun s ↦ 1 / h (s : ℝ)) Z t

/-- Definitional unfolding of `clipOgdSC`. -/
lemma clipOgdSC_def (y : ℕ → Bool → ℝ) (c : ℝ) (h : ℝ → ℝ) (Z : ℕ → Bool) (t : ℕ) :
    clipOgdSC y c h Z t =
      clipOgdIterates y (fun s ↦ 1 / (2 * c ^ 2 * (s : ℝ))) (fun s ↦ 1 / h (s : ℝ)) Z t := by
  rfl

lemma clipOgdIterates_mem_clipped (y : ℕ → Bool → ℝ) (η δ : ℕ → ℝ) (Z : ℕ → Bool)
    (hδ : ∀ s : ℕ, δ (s + 1) ≤ 1 - δ (s + 1)) (t : ℕ) :
    clipOgdIterates y η δ Z t ∈ Set.Icc (δ (t + 1)) (1 - δ (t + 1)) := by
  cases t with
  | zero => exact clipToInterval_mem_Icc (hδ 0) (1 / 2)
  | succ n => exact clipToInterval_mem_Icc (hδ (n + 1)) _

lemma clipOgdSC_isClipped {Ω : Type*} (y : ℕ → Bool → ℝ) (c : ℝ) {h : ℝ → ℝ}
    (hh : ∀ t : ℕ, 2 ≤ h ((t : ℝ) + 1)) (Z : ℕ → Ω → Bool) :
    IsClippedDesign h (fun t ω ↦ clipOgdSC y c h (fun s ↦ Z s ω) t) := by
  rw [isClippedDesign_def]
  intro t ω
  have hδ : ∀ s : ℕ, 1 / h ((s + 1 : ℕ) : ℝ) ≤ 1 - 1 / h ((s + 1 : ℕ) : ℝ) := by
    intro s
    have hs2 : 2 ≤ h ((s : ℝ) + 1) := hh s
    have hs_pos : 0 < h ((s : ℝ) + 1) := by linarith
    have hle_half : 1 / h ((s : ℝ) + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hs2
    push_cast
    linarith
  rw [clipOgdSC_def]
  have hmem := clipOgdIterates_mem_clipped y (fun s ↦ 1 / (2 * c ^ 2 * (s : ℝ)))
    (fun s ↦ 1 / h (s : ℝ)) (fun s ↦ Z s ω) hδ t
  push_cast at hmem
  exact ⟨hmem.1, hmem.2⟩

lemma clipOgdIterates_stronglyMeasurable_of_outcomes {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {y : Ω → ℕ → Bool → ℝ}
    (hy : ∀ (t : ℕ) (b : Bool), StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ y ω t b))
    (η δ : ℕ → ℝ) {Z : ℕ → Ω → Bool} (hZ : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t)) (t : ℕ) :
    StronglyMeasurable[ℱ t] (fun ω ↦ clipOgdIterates (y ω) η δ (fun s ↦ Z s ω) t) := by
  induction t with
  | zero =>
      exact stronglyMeasurable_const
  | succ n ih =>
      have hp_meas : StronglyMeasurable[ℱ (n + 1)]
          (fun ω ↦ clipOgdIterates (y ω) η δ (fun s ↦ Z s ω) n) :=
        ih.mono (ℱ.mono (Nat.le_succ n))
      have hg_meas : StronglyMeasurable[ℱ (n + 1)]
          (fun ω ↦ clipOgdGradient (y ω) (clipOgdIterates (y ω) η δ (fun s ↦ Z s ω))
            (fun s ↦ Z s ω) n) := by
        let _ : MeasurableSpace Ω := ℱ (n + 1)
        exact StronglyMeasurable.ite
          (hZ n (measurableSet_singleton true))
          (((hy n true).pow 2).div (hp_meas.pow 3)).neg
          (((hy n false).pow 2).div ((stronglyMeasurable_const.sub hp_meas).pow 3))
      have harg_meas : StronglyMeasurable[ℱ (n + 1)]
          (fun ω ↦ clipOgdIterates (y ω) η δ (fun s ↦ Z s ω) n -
            η (n + 2) * clipOgdGradient (y ω) (clipOgdIterates (y ω) η δ (fun s ↦ Z s ω))
              (fun s ↦ Z s ω) n) :=
        hp_meas.sub (stronglyMeasurable_const.mul hg_meas)
      have hsup : StronglyMeasurable[ℱ (n + 1)]
          (fun ω ↦ max (δ (n + 2)) (min (1 - δ (n + 2))
            (clipOgdIterates (y ω) η δ (fun s ↦ Z s ω) n -
              η (n + 2) * clipOgdGradient (y ω) (clipOgdIterates (y ω) η δ (fun s ↦ Z s ω))
                (fun s ↦ Z s ω) n))) := by
        let _ : MeasurableSpace Ω := ℱ (n + 1)
        exact stronglyMeasurable_const.sup (stronglyMeasurable_const.inf harg_meas)
      exact hsup

lemma clipOgdIterates_stronglyMeasurable {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} (y : ℕ → Bool → ℝ) (η δ : ℕ → ℝ) {Z : ℕ → Ω → Bool}
    (hZ : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t)) (t : ℕ) :
    StronglyMeasurable[ℱ t] (fun ω ↦ clipOgdIterates y η δ (fun s ↦ Z s ω) t) :=
  clipOgdIterates_stronglyMeasurable_of_outcomes (y := fun _ ↦ y)
    (fun _ _ ↦ stronglyMeasurable_const) η δ hZ t

/-- $\mathcal{F}_t$-strong measurability of $\mathrm{ClipOGD}^{\mathrm{SC}}$ propensities for
$\mathcal{F}_{t+1}$-measurable outcomes. -/
lemma clipOgdSC_stronglyMeasurable_of_outcomes {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {y : Ω → ℕ → Bool → ℝ}
    (hy : ∀ (t : ℕ) (b : Bool), StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ y ω t b))
    (c : ℝ) (h : ℝ → ℝ) {Z : ℕ → Ω → Bool}
    (hZ : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t)) (t : ℕ) :
    StronglyMeasurable[ℱ t] (fun ω ↦ clipOgdSC (y ω) c h (fun s ↦ Z s ω) t) := by
  simpa only [clipOgdSC_def] using
    clipOgdIterates_stronglyMeasurable_of_outcomes hy (fun s ↦ 1 / (2 * c ^ 2 * (s : ℝ)))
      (fun s ↦ 1 / h (s : ℝ)) hZ t

/-- $\mathcal{F}_t$-strong measurability of $\mathrm{ClipOGD}^{\mathrm{SC}}$ propensities. -/
lemma clipOgdSC_stronglyMeasurable {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} (y : ℕ → Bool → ℝ) (c : ℝ) (h : ℝ → ℝ) {Z : ℕ → Ω → Bool}
    (hZ : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t)) (t : ℕ) :
    StronglyMeasurable[ℱ t] (fun ω ↦ clipOgdSC y c h (fun s ↦ Z s ω) t) :=
  clipOgdSC_stronglyMeasurable_of_outcomes (y := fun _ ↦ y)
    (fun _ _ ↦ stronglyMeasurable_const) c h hZ t

/-- Packaging $\mathrm{ClipOGD}^{\mathrm{SC}}$ as an `IsAdaptiveDesign` whenever $h(t+1) \ge 2$
and each treatment indicator $Z_t$ has conditional expectation $p_t$ given $\mathcal{F}_t$. -/
theorem clipOgdSC_isAdaptiveDesign {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} (y : ℕ → Bool → ℝ) (c : ℝ) {h : ℝ → ℝ}
    (hh : ∀ t : ℕ, 2 ≤ h ((t : ℝ) + 1)) {Z : ℕ → Ω → Bool}
    (hZ : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t))
    (hcond : ∀ t : ℕ,
      P[{ω | Z t ω = true}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P]
        fun ω ↦ clipOgdSC y c h (fun s ↦ Z s ω) t) :
    IsAdaptiveDesign ℱ P (fun t ω ↦ clipOgdSC y c h (fun s ↦ Z s ω) t) Z := by
  have hclip := clipOgdSC_isClipped y c hh Z
  rw [isClippedDesign_def] at hclip
  refine ⟨clipOgdSC_stronglyMeasurable y c h hZ, ?_, hZ, hcond⟩
  intro t ω
  have hh2 : 2 ≤ h ((t : ℝ) + 1) := hh t
  have hh_pos : 0 < h ((t : ℝ) + 1) := by linarith
  have hinv_pos : 0 < 1 / h ((t : ℝ) + 1) := one_div_pos.mpr hh_pos
  have hbounds := hclip t ω
  exact ⟨lt_of_lt_of_le hinv_pos hbounds.1, lt_of_le_of_lt hbounds.2 (by linarith)⟩

end ClipOgdDefinitions

end Papers.arxiv_2502_17427
