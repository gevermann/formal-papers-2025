module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zineb Sabbagh, Ahmad Z. Fino, Mokhtar
   Kirane, "The Fujita exponent for a heat equation with mixed local and nonlocal nonlinearities
   on the Heisenberg group", arXiv:2507.16411, https://arxiv.org/abs/2507.16411. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_16411/README.md.
-/

public import Papers.arxiv_2507_16411.MildSolution
public import Papers.arxiv_2507_16411.ComparisonPrinciple
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Maximal Mild Solutions, Blow-Up Alternative, Positivity, and $L^r$ Persistence

Formalizes the maximal existence time $T_{\max} > 0$, gluing of the canonical maximal mild
solution on $[0, T_{\max})$, the finite-time blow-up alternative, strict positivity for
nontrivial nonnegative initial data, and persistence of $L^r(\mathbf{H}_n)$ regularity for the
semilinear heat equation with mixed local and nonlocal nonlinearities on the $n$-dimensional
Heisenberg group (`arXiv:2507.16411`, Theorem 1.2 `\label{Local}` and Remark 1.1(c)).

## Main declarations

* `Papers.arxiv_2507_16411.validExistenceTimes`,
  `Papers.arxiv_2507_16411.maximalExistenceTime`,
  `Papers.arxiv_2507_16411.maximalExistenceTime_pos`.
* `Papers.arxiv_2507_16411.maximalGeneralMildSolution`,
  `Papers.arxiv_2507_16411.maximalMildSolution`,
  `Papers.arxiv_2507_16411.eqOn_maximalGeneralMildSolution`,
  `Papers.arxiv_2507_16411.isGeneralMildSolutionOn_maximalGeneralMildSolution`,
  `Papers.arxiv_2507_16411.continuousOn_maximalGeneralMildSolution`.
* `Papers.arxiv_2507_16411.blowup_alternative_maximalGeneralMildSolution`,
  `Papers.arxiv_2507_16411.pos_maximalGeneralMildSolution`,
  `Papers.arxiv_2507_16411.memLp_and_continuousOn_lp_maximalGeneralMildSolution`.
* `Papers.arxiv_2507_16411.general_local_existence_theorem`,
  `Papers.arxiv_2507_16411.local_existence_theorem`.

## Source correspondence

Source file: `FK22072025.tex` (`arXiv:2507.16411`):
* Theorem 1.2 (`\label{Local}`, lines 190–201) & Remark 1.1(c) (line 228):
  `maximalExistenceTime`, `maximalGeneralMildSolution`, `maximalMildSolution`,
  `blowup_alternative_maximalGeneralMildSolution`, `pos_maximalGeneralMildSolution`,
  `memLp_and_continuousOn_lp_maximalGeneralMildSolution`,
  `general_local_existence_theorem`, `local_existence_theorem`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2507_16411

open HeisenbergGroupN HeisenbergMixedHeat

/-! ### 4. Maximal Existence Time, Blow-Up Alternative, Positivity, and $L^r$ Persistence -/

section MaximalSolutionAndPersistence

variable {n : ℕ}

/-- Set of positive times $T > 0$ on which a generalized mild solution exists (`FK22072025.tex`,
Theorem 1.2 `\label{Local}`). -/
def validExistenceTimes (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    (γ : ℝ) (u₀ : C₀(HeisenbergGroupN n, ℝ)) : Set ℝ :=
  {T : ℝ | 0 < T ∧ ∃ u : ℝ → C₀(HeisenbergGroupN n, ℝ),
    IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T u}

/-- Maximal existence time $T_{\max} \in (0, \infty]$ of the generalized mild solution starting
from $u_0 \in C_0(\mathbf{H}_n, \mathbb{R})$ (`FK22072025.tex`, Theorem 1.2 `\label{Local}`). -/
noncomputable def maximalExistenceTime (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    (γ : ℝ) (u₀ : C₀(HeisenbergGroupN n, ℝ)) : ℝ≥0∞ :=
  sSup ((fun T : ℝ ↦ ENNReal.ofReal T) '' validExistenceTimes hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀)

/-- Strict positivity $T_{\max} > 0$ of the maximal existence time. -/
theorem maximalExistenceTime_pos (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ : ℝ} (hγ : γ < 1) (u₀ : C₀(HeisenbergGroupN n, ℝ)) :
    0 < maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ := by
  obtain ⟨T₀, hT₀, u, hu, -⟩ :=
    existsUnique_isGeneralMildSolutionOn_small_time hn hf hp₁ hf₀ hg hp₂ hg₀ hγ u₀
  exact (ENNReal.ofReal_pos.mpr hT₀).trans_le (le_sSup ⟨T₀, ⟨hT₀, u, hu⟩, rfl⟩)

private lemma exists_solution_of_lt_maximalExistenceTime (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ}
    {f g : ℝ → ℝ} (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    (γ : ℝ) (u₀ : C₀(HeisenbergGroupN n, ℝ)) {T : ℝ} (_hT : 0 < T)
    (hTmax : ENNReal.ofReal T < maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀) :
    ∃ u : ℝ → C₀(HeisenbergGroupN n, ℝ),
      IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T u := by
  obtain ⟨_, ⟨T₁, ⟨hT₁, u₁, hu₁⟩, rfl⟩, hlt⟩ := lt_sSup_iff.mp hTmax
  have hTT₁ : T ≤ T₁ := ((ENNReal.ofReal_lt_ofReal_iff hT₁).mp hlt).le
  exact ⟨u₁, hu₁.1.mono (Icc_subset_Icc_right hTT₁), fun t ht ↦ hu₁.2 t ⟨ht.1, ht.2.trans hTT₁⟩⟩

private lemma exists_strict_sup_time (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    (γ : ℝ) (u₀ : C₀(HeisenbergGroupN n, ℝ)) {t : ℝ} (_ht : 0 ≤ t)
    (htmax : ENNReal.ofReal t < maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀) :
    ∃ T₁ : ℝ, t < T₁ ∧
      ENNReal.ofReal T₁ < maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ := by
  obtain ⟨_, ⟨T₂, ⟨hT₂, u₂, hu₂⟩, rfl⟩, hlt⟩ := lt_sSup_iff.mp htmax
  have htT₂ : t < T₂ := (ENNReal.ofReal_lt_ofReal_iff hT₂).mp hlt
  exact ⟨(t + T₂) / 2, by linarith,
    ((ENNReal.ofReal_lt_ofReal_iff hT₂).mpr (by linarith)).trans_le
      (le_sSup ⟨T₂, ⟨hT₂, u₂, hu₂⟩, rfl⟩)⟩

/-- Canonical maximal generalized mild solution on $[0, T_{\max})$ constructed by gluing the
unique local mild solutions on $[0, T]$ for all $0 < T < T_{\max}$. -/
noncomputable def maximalGeneralMildSolution (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    (γ : ℝ) (u₀ : C₀(HeisenbergGroupN n, ℝ)) (t : ℝ) : C₀(HeisenbergGroupN n, ℝ) :=
  if h : 0 ≤ t ∧ ENNReal.ofReal t < maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ then
    have hT₁ := (exists_strict_sup_time hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ h.1 h.2).choose_spec
    (exists_solution_of_lt_maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀
      (h.1.trans_lt hT₁.1) hT₁.2).choose t
  else 0

/-- Pure-power specialization of `maximalGeneralMildSolution` for `signedPower p₁` and
`signedPower p₂` (`FK22072025.tex`, Theorem 1.2 `\label{Local}`). -/
noncomputable def maximalMildSolution (hn : 1 ≤ n) {p₁ p₂ : ℝ}
    (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (γ : ℝ) (u₀ : C₀(HeisenbergGroupN n, ℝ)) :
    ℝ → C₀(HeisenbergGroupN n, ℝ) :=
  maximalGeneralMildSolution hn
    (isPowerLipschitz_signedPower hp₁) hp₁ (signedPower_zero p₁)
    (isPowerLipschitz_signedPower hp₂) hp₂ (signedPower_zero p₂) γ u₀

/-- `maximalGeneralMildSolution` agrees on $[0, T]$ with any generalized mild solution on $[0, T]$
whenever $0 < T$ and $T < T_{\max}$. -/
theorem eqOn_maximalGeneralMildSolution (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ T : ℝ} (hγ : γ < 1) (hT : 0 < T) (u₀ : C₀(HeisenbergGroupN n, ℝ))
    (hTmax : ENNReal.ofReal T < maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀)
    {v : ℝ → C₀(HeisenbergGroupN n, ℝ)}
    (hv : IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T v) :
    EqOn (maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀) v (Icc 0 T) := by
  intro t ht
  have htmax : ENNReal.ofReal t < maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ :=
    (ENNReal.ofReal_le_ofReal ht.2).trans_lt hTmax
  simp only [maximalGeneralMildSolution, ht.1, htmax, and_self, ↓reduceDIte]
  have hT₁ := (exists_strict_sup_time hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ ht.1 htmax).choose_spec
  have hu₁ := (exists_solution_of_lt_maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀
    (ht.1.trans_lt hT₁.1) hT₁.2).choose_spec
  exact eq_on_of_isGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ hγ
    (lt_min hT (ht.1.trans_lt hT₁.1)) u₀
    ⟨hu₁.1.mono (Icc_subset_Icc_right (min_le_right _ _)),
      fun s hs ↦ hu₁.2 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩⟩
    ⟨hv.1.mono (Icc_subset_Icc_right (min_le_left _ _)),
      fun s hs ↦ hv.2 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩
    ⟨ht.1, le_min ht.2 hT₁.1.le⟩

/-- `maximalGeneralMildSolution` is a generalized mild solution on $[0, T]$ for every
$0 < T < T_{\max}$. -/
theorem isGeneralMildSolutionOn_maximalGeneralMildSolution (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ}
    {f g : ℝ → ℝ} (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ T : ℝ} (hγ : γ < 1) (hT : 0 < T) (u₀ : C₀(HeisenbergGroupN n, ℝ))
    (hTmax : ENNReal.ofReal T < maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀) :
    IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T
      (maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀) := by
  obtain ⟨v, hv⟩ :=
    exists_solution_of_lt_maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ hT hTmax
  have heq := eqOn_maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ hγ hT u₀ hTmax hv
  refine ⟨hv.1.congr heq, fun t ht ↦ ?_⟩
  rw [heq ht, hv.2 t ht, duhamelOperator_def, duhamelOperator_def]
  congr 1
  · congr 1; refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.1] at hs; congr 1; rw [memoryTerm_def, memoryTerm_def]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun σ hσ ↦ ?_)
    rw [uIoc_of_le hs.1.le] at hσ; rw [heq ⟨hσ.1.le, (hσ.2.trans hs.2).trans ht.2⟩]
  · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.1] at hs; rw [heq ⟨hs.1.le, hs.2.trans ht.2⟩]

/-- Continuity of `maximalGeneralMildSolution` on $[0, T_{\max})$. -/
theorem continuousOn_maximalGeneralMildSolution (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ : ℝ} (hγ : γ < 1) (u₀ : C₀(HeisenbergGroupN n, ℝ)) :
    ContinuousOn (maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀)
      {t : ℝ | 0 ≤ t ∧
        ENNReal.ofReal t < maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀} := by
  intro t₀ ht₀
  obtain ⟨T₁, ht₀T₁, hT₁max⟩ :=
    exists_strict_sup_time hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ ht₀.1 ht₀.2
  have hsol := isGeneralMildSolutionOn_maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ hγ
    (ht₀.1.trans_lt ht₀T₁) u₀ hT₁max
  exact (((hsol.1.mono
    (fun (_ : ℝ) (ht : _ ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < _} ∩ Iio T₁) ↦
      (⟨ht.1.1, ht.2.le⟩ : _ ∈ Icc 0 T₁))).continuousWithinAt ⟨ht₀, ht₀T₁⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (Iio_mem_nhds ht₀T₁)))

/-- **Theorem 1.2 (Finite-time blow-up alternative)**: either $T_{\max} = \infty$
(global generalized mild solution), or $T_{\max} < \infty$ and
$\liminf_{t \to T_{\max}^-} \|u\|_{L^\infty((0, t), L^\infty(\mathbf{H}_n))} = \infty$
(`FK22072025.tex`, lines 193–198). -/
theorem blowup_alternative_maximalGeneralMildSolution (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ}
    {f g : ℝ → ℝ} (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ : ℝ} (hγ : γ < 1) (u₀ : C₀(HeisenbergGroupN n, ℝ)) :
    (maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ = ⊤ ∧
      ∀ T > 0, IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T
        (maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀)) ∨
    (maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ < ⊤ ∧
      Tendsto (fun t : ℝ ↦ sSup ((fun s : ℝ ↦
          ‖maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ s‖) '' Ioo 0 t))
        (𝓝[<] (maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀).toReal) atTop ∧
      liminf (fun t : ℝ ↦ ENNReal.ofReal (sSup ((fun s : ℝ ↦
          ‖maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ s‖) '' Ioo 0 t)))
        (𝓝[<] (maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀).toReal) = ⊤) := by
  set Tmax := maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀
  set u := maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀
  rcases eq_or_lt_of_le (le_top : Tmax ≤ ⊤) with htop | hlt_top
  · exact Or.inl ⟨htop, fun T hT ↦
      isGeneralMildSolutionOn_maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ hγ hT u₀
        (by dsimp only [Tmax] at htop; rw [htop]; exact ENNReal.ofReal_lt_top)⟩
  · have hTr_pos : 0 < Tmax.toReal :=
      ENNReal.toReal_pos (maximalExistenceTime_pos hn hf hp₁ hf₀ hg hp₂ hg₀ hγ u₀).ne' hlt_top.ne
    have ht_lim : Tendsto (fun t : ℝ ↦ sSup ((fun s : ℝ ↦ ‖u s‖) '' Ioo 0 t))
        (𝓝[<] Tmax.toReal) atTop := by
      rw [Filter.tendsto_atTop]; intro B
      let R : ℝ := max B 0 + 1; have hR : 0 < R := by dsimp [R]; linarith [le_max_right B (0 : ℝ)]
      obtain ⟨δ, hδ, hex⟩ := exists_extension_isGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀
        hγ hR.le hTr_pos.le
      let a₀ : ℝ := max 0 (Tmax.toReal - δ / 2); let t₀ : ℝ := (a₀ + Tmax.toReal) / 2
      have ht₀_pos : 0 < t₀ := by have : 0 ≤ a₀ := le_max_left _ _; dsimp [t₀]; linarith
      have ht₀_lt : t₀ < Tmax.toReal := by
        have : a₀ < Tmax.toReal := max_lt hTr_pos (by linarith); dsimp [t₀]; linarith
      have hsol_t₀ := isGeneralMildSolutionOn_maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀
        hγ ht₀_pos u₀ ((ENNReal.ofReal_lt_iff_lt_toReal ht₀_pos.le hlt_top.ne).mpr ht₀_lt)
      have hnot_bdd : ¬ ∀ s ∈ Icc 0 t₀, ‖u s‖ ≤ R := fun hbdd ↦ by
        obtain ⟨uExt, -, hsol_ext⟩ := hex ht₀_pos.le ht₀_lt.le hsol_t₀ hbdd
        have hle := (ENNReal.ofReal_le_iff_le_toReal hlt_top.ne).mp
          (le_sSup ⟨t₀ + δ, ⟨by linarith, uExt, hsol_ext⟩, rfl⟩)
        have : Tmax.toReal - δ / 2 ≤ a₀ := le_max_right _ _; dsimp [t₀] at hle; linarith
      push Not at hnot_bdd; obtain ⟨s₀, hs₀, hs₀_gt⟩ := hnot_bdd
      have hex_s₁ : ∃ s₁ ∈ Ioo 0 t₀, R < ‖u s₁‖ := by
        rcases hs₀.1.eq_or_lt with rfl | hs₀_pos
        · obtain ⟨η, hη, hη_lt⟩ := Metric.continuousWithinAt_iff.mp
            (hsol_t₀.1.norm.continuousWithinAt ⟨le_rfl, ht₀_pos.le⟩) (‖u 0‖ - R) (by linarith)
          let s₁ : ℝ := min (t₀ / 2) (η / 2)
          have hs₁_mem : s₁ ∈ Ioo 0 t₀ := ⟨lt_min (half_pos ht₀_pos) (half_pos hη),
            (min_le_left _ _).trans_lt (half_lt_self ht₀_pos)⟩
          have h1 := hη_lt ⟨hs₁_mem.1.le, hs₁_mem.2.le⟩ (by
            rw [Real.dist_eq, sub_zero, abs_of_pos hs₁_mem.1]
            exact (min_le_right _ _).trans_lt (half_lt_self hη))
          rw [Real.dist_eq] at h1; exact ⟨s₁, hs₁_mem, by linarith [(abs_lt.mp h1).1]⟩
        · rcases hs₀.2.eq_or_lt with rfl | hs₀_lt
          · obtain ⟨η, hη, hη_lt⟩ := Metric.continuousWithinAt_iff.mp
              (hsol_t₀.1.norm.continuousWithinAt ⟨ht₀_pos.le, le_rfl⟩)
              (‖u t₀‖ - R) (by linarith)
            let s₁ : ℝ := max (t₀ / 2) (t₀ - η / 2)
            have hs₁_mem : s₁ ∈ Ioo 0 t₀ :=
              ⟨lt_of_lt_of_le (half_pos ht₀_pos) (le_max_left _ _),
                max_lt (half_lt_self ht₀_pos) (by linarith)⟩
            have h1 := hη_lt ⟨hs₁_mem.1.le, hs₁_mem.2.le⟩ (by
              rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hs₁_mem.2)]
              have : t₀ - η / 2 ≤ s₁ := le_max_right _ _; linarith)
            rw [Real.dist_eq] at h1; exact ⟨s₁, hs₁_mem, by linarith [(abs_lt.mp h1).1]⟩
          · exact ⟨s₀, ⟨hs₀_pos, hs₀_lt⟩, hs₀_gt⟩
      obtain ⟨s₁, hs₁, hs₁_gt⟩ := hex_s₁
      filter_upwards [Ioo_mem_nhdsLT (hs₁.2.trans ht₀_lt)] with t ht
      have ht_pos : 0 < t := hs₁.1.trans ht.1
      obtain ⟨Mt, hMt⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (isGeneralMildSolutionOn_maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀
          hγ ht_pos u₀ ((ENNReal.ofReal_lt_iff_lt_toReal ht_pos.le hlt_top.ne).mpr ht.2)).1
      calc B ≤ R := (le_max_left B 0).trans (by dsimp [R]; linarith)
        _ ≤ ‖u s₁‖ := hs₁_gt.le
        _ ≤ sSup ((fun s : ℝ ↦ ‖u s‖) '' Ioo 0 t) :=
            le_csSup ⟨Mt, by rintro _ ⟨s, hs, rfl⟩; simpa using hMt s ⟨hs.1.le, hs.2.le⟩⟩
              ⟨s₁, ⟨hs₁.1, ht.1⟩, rfl⟩
    have : NeBot (𝓝[<] Tmax.toReal) := nhdsLT_neBot Tmax.toReal
    exact Or.inr ⟨hlt_top, ht_lim, (ENNReal.tendsto_ofReal_atTop.comp ht_lim).liminf_eq⟩

/-- **Theorem 1.2 (Strict positivity)**: if $u_0 \ge 0$ and $u_0 \not\equiv 0$,
then the maximal solution satisfies $u(t, \eta) > 0$ for all $0 < t < T_{\max}$ and
$\eta \in \mathbf{H}_n$ (`FK22072025.tex`, line 199). -/
theorem pos_maximalGeneralMildSolution (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ : ℝ} (hγ : γ < 1) {u₀ : C₀(HeisenbergGroupN n, ℝ)}
    (hu₀_nn : ∀ η, 0 ≤ u₀ η) (hu₀_ne : ∃ η₀, u₀ η₀ ≠ 0)
    (hf_nn : ∀ a, 0 ≤ a → 0 ≤ f a) (hg_nn : ∀ a, 0 ≤ a → 0 ≤ g a)
    {t : ℝ} (ht : 0 < t)
    (htmax : ENNReal.ofReal t < maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀)
    (η : HeisenbergGroupN n) :
    0 < maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ t η := by
  have hsol :=
    isGeneralMildSolutionOn_maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ hγ ht u₀ htmax
  obtain ⟨η₀, hη₀⟩ := hu₀_ne
  rw [hsol.2 t ⟨ht.le, le_rfl⟩]
  exact (heisenbergHeatSemigroupZeroAtInfty_pos hn ht hu₀_nn ⟨η₀, hη₀⟩ η).trans_le
    (heatSemigroup_le_duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ hγ ht.le le_rfl u₀ hsol.1
      (nonneg_of_isGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ hγ ht hu₀_nn hf_nn hg_nn hsol)
      hf_nn hg_nn η)

private instance instSigmaFiniteVolume (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) :=
  haarMeasure_eq_volume (n := n) ▸ inferInstance

private lemma memLp_comp_of_norm_le {c p r Mc : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c p f) (hp : 1 < p) (hf₀ : f 0 = 0)
    (_hr : 1 ≤ r) (_hMc : 0 ≤ Mc) {v : C₀H n} (hv : ‖v‖ ≤ Mc)
    (hv_mem : MemLp (v : HeisenbergGroupN n → ℝ) (ENNReal.ofReal r) volume) :
    MemLp (fun η : HeisenbergGroupN n ↦ f (v η)) (ENNReal.ofReal r) volume := by
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  refine (hv_mem.norm.const_mul (c * Mc ^ (p - 1))).mono'
    ((hf.continuous hp).comp (map_continuous v)).aestronglyMeasurable
    (Eventually.of_forall fun η ↦ ?_)
  have hvη : |v η| ≤ Mc := (abs_zeroAtInfty_le_norm v η).trans hv
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  calc |f (v η)| ≤ c * |v η| ^ p := hf.abs_apply_le hp hf₀ (v η)
    _ = c * (|v η| ^ (p - 1) * |v η|) := by
        rw [← Real.rpow_add_one' (abs_nonneg _) (by linarith : p - 1 + 1 ≠ 0), sub_add_cancel]
    _ ≤ c * (Mc ^ (p - 1) * |v η|) := by gcongr; exact hf.1
    _ = c * Mc ^ (p - 1) * |v η| := by ring

private noncomputable def compLpOfBound {c p r Mc : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c p f) (hp : 1 < p) (hf₀ : f 0 = 0)
    (hr : 1 ≤ r) (hMc : 0 ≤ Mc) (v : C₀H n) (hv : ‖v‖ ≤ Mc)
    (φ : LpH n r) (hvφ : (v : HeisenbergGroupN n → ℝ) =ᵐ[volume] φ) : LpH n r :=
  (memLp_comp_of_norm_le hf hp hf₀ hr hMc hv ((Lp.memLp φ).ae_eq hvφ.symm)).toLp
    (fun η : HeisenbergGroupN n ↦ f (v η))

private lemma compLpOfBound_ae {c p r Mc : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c p f) (hp : 1 < p) (hf₀ : f 0 = 0)
    (hr : 1 ≤ r) (hMc : 0 ≤ Mc) (v : C₀H n) (hv : ‖v‖ ≤ Mc)
    (φ : LpH n r) (hvφ : (v : HeisenbergGroupN n → ℝ) =ᵐ[volume] φ) :
    (compLpOfBound hf hp hf₀ hr hMc v hv φ hvφ : HeisenbergGroupN n → ℝ) =ᵐ[volume]
      fun η : HeisenbergGroupN n ↦ f (v η) :=
  (memLp_comp_of_norm_le hf hp hf₀ hr hMc hv ((Lp.memLp φ).ae_eq hvφ.symm)).coeFn_toLp

private lemma norm_compLpOfBound_sub_le {c p r Mc : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c p f) (hp : 1 < p) (hf₀ : f 0 = 0)
    (hr : 1 ≤ r) (hMc : 0 ≤ Mc)
    (v₁ v₂ : C₀H n) (hv₁ : ‖v₁‖ ≤ Mc) (hv₂ : ‖v₂‖ ≤ Mc)
    (φ₁ φ₂ : LpH n r) (hvφ₁ : (v₁ : HeisenbergGroupN n → ℝ) =ᵐ[volume] φ₁)
    (hvφ₂ : (v₂ : HeisenbergGroupN n → ℝ) =ᵐ[volume] φ₂) :
    ‖compLpOfBound hf hp hf₀ hr hMc v₁ hv₁ φ₁ hvφ₁ -
        compLpOfBound hf hp hf₀ hr hMc v₂ hv₂ φ₂ hvφ₂‖ ≤
      2 * c * Mc ^ (p - 1) * ‖φ₁ - φ₂‖ := by
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  have h2cMc : 0 ≤ 2 * c * Mc ^ (p - 1) := by have := hf.1; positivity
  have hae : ∀ᵐ η ∂(volume : Measure (HeisenbergGroupN n)),
      ‖((compLpOfBound hf hp hf₀ hr hMc v₁ hv₁ φ₁ hvφ₁ -
          compLpOfBound hf hp hf₀ hr hMc v₂ hv₂ φ₂ hvφ₂ : LpH n r) :
          HeisenbergGroupN n → ℝ) η‖ ≤
        (2 * c * Mc ^ (p - 1)) * ‖((φ₁ - φ₂ : LpH n r) : HeisenbergGroupN n → ℝ) η‖ := by
    filter_upwards [Lp.coeFn_sub (compLpOfBound hf hp hf₀ hr hMc v₁ hv₁ φ₁ hvφ₁)
        (compLpOfBound hf hp hf₀ hr hMc v₂ hv₂ φ₂ hvφ₂),
      compLpOfBound_ae hf hp hf₀ hr hMc v₁ hv₁ φ₁ hvφ₁,
      compLpOfBound_ae hf hp hf₀ hr hMc v₂ hv₂ φ₂ hvφ₂,
      Lp.coeFn_sub φ₁ φ₂, hvφ₁, hvφ₂] with η hsub h1 h2 hφsub hv1 hv2
    have hv1η : |v₁ η| ≤ Mc := (abs_zeroAtInfty_le_norm v₁ η).trans hv₁
    have hv2η : |v₂ η| ≤ Mc := (abs_zeroAtInfty_le_norm v₂ η).trans hv₂
    rw [hsub, Pi.sub_apply, h1, h2, hφsub, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs,
      ← hv1, ← hv2]
    calc |f (v₁ η) - f (v₂ η)| ≤ c * |v₁ η - v₂ η| * (|v₁ η| ^ (p - 1) + |v₂ η| ^ (p - 1)) :=
          hf.2 (v₁ η) (v₂ η)
      _ ≤ c * |v₁ η - v₂ η| * (Mc ^ (p - 1) + Mc ^ (p - 1)) := by have := hf.1; gcongr
      _ = (2 * c * Mc ^ (p - 1)) * |v₁ η - v₂ η| := by ring
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal h2cMc, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) ?_
  calc eLpNorm _ (ENNReal.ofReal r) volume
      ≤ eLpNorm ((2 * c * Mc ^ (p - 1)) • ((φ₁ - φ₂ : LpH n r) : HeisenbergGroupN n → ℝ))
          (ENNReal.ofReal r) volume :=
        eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
          (hae.mono fun η h ↦ by simpa [Real.norm_of_nonneg h2cMc, abs_mul] using h)
    _ = ENNReal.ofReal (2 * c * Mc ^ (p - 1)) * eLpNorm (φ₁ - φ₂) (ENNReal.ofReal r) volume := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal h2cMc]

private lemma ae_eq_heisenbergHeatSemigroupLp (hn : 1 ≤ n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (t : ℝ)
    (v : C₀H n) (φ : Lp ℝ p (volume : Measure (HeisenbergGroupN n)))
    (hvφ : (v : HeisenbergGroupN n → ℝ) =ᵐ[volume] φ) :
    (S₀ n hn t v : HeisenbergGroupN n → ℝ) =ᵐ[volume] heisenbergHeatSemigroupLp n hn p t φ := by
  rcases le_or_gt t 0 with ht | ht
  · simpa [heisenbergHeatSemigroupZeroAtInfty_of_nonpos hn ht,
      heisenbergHeatSemigroupLp_of_nonpos hn p ht] using hvφ
  · filter_upwards [coeFn_heisenbergHeatSemigroupLp hn t φ] with η hη
    rw [hη, heisenbergHeatSemigroupZeroAtInfty_apply, heisenbergHeatSemigroup_of_pos ht,
      heisenbergHeatSemigroup_of_pos ht]
    exact integral_congr_ae (hvφ.mono fun ζ hζ ↦ by dsimp only; rw [hζ])

private lemma c0_integrableOn_of_fin {A : Set (HeisenbergGroupN n)} (hA : MeasurableSet A)
    (hA_fin : volume A < ⊤) (ψ : C₀H n) :
    IntegrableOn (ψ : HeisenbergGroupN n → ℝ) A volume := by
  have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA_fin⟩
  exact (integrableOn_const (hs := hA_fin.ne) (C := ‖ψ‖)).mono'
    ψ.continuous.aestronglyMeasurable (ae_restrict_of_forall_mem hA fun η _ ↦ by
      rw [Real.norm_eq_abs]; exact abs_zeroAtInfty_le_norm ψ η)

private noncomputable def c0SetIntegralCLM (A : Set (HeisenbergGroupN n)) (hA : MeasurableSet A)
    (hA_fin : volume A < ⊤) : C₀H n →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ∫ η in A, ψ η
      map_add' := fun ψ₁ ψ₂ ↦
        integral_add (c0_integrableOn_of_fin hA hA_fin ψ₁) (c0_integrableOn_of_fin hA hA_fin ψ₂)
      map_smul' := fun c ψ ↦ by simpa using integral_smul c (ψ : HeisenbergGroupN n → ℝ) }
    (volume A).toReal fun ψ ↦ by
      have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA_fin⟩
      rw [Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le (integrableOn_const (hs := hA_fin.ne))
        (ae_restrict_of_forall_mem hA fun η _ ↦
          (Real.norm_eq_abs _).trans_le (abs_zeroAtInfty_le_norm ψ η))).trans_eq
        (by simp [Measure.real])

private lemma lp_setIntegral_clm (A : Set (HeisenbergGroupN n)) (hA : MeasurableSet A)
    (hA_fin : volume A < ⊤) {r : ℝ} (hr : 1 ≤ r) [Fact (1 ≤ ENNReal.ofReal r)] :
    ∃ Γ : LpH n r →L[ℝ] ℝ, ∀ φ, Γ φ = ∫ η in A, φ η := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hp1 : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA_fin⟩
  have h_int : ∀ φ : LpH n r, IntegrableOn (φ : HeisenbergGroupN n → ℝ) A volume :=
    fun φ ↦ MeasureTheory.MemLp.integrable hp1 ((Lp.memLp φ).restrict A)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun φ ↦ ∫ η in A, φ η
      map_add' := fun φ₁ φ₂ ↦
        (setIntegral_congr_ae hA ((Lp.coeFn_add φ₁ φ₂).mono fun _ h _ ↦ h)).trans
          (integral_add (h_int φ₁) (h_int φ₂))
      map_smul' := fun c φ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact (setIntegral_congr_ae hA ((Lp.coeFn_smul c φ).mono fun _ h _ ↦ h)).trans
          (by simpa using integral_smul c (φ : HeisenbergGroupN n → ℝ)) }
    ((volume A).toReal ^ (1 - 1 / r)) fun φ ↦ ?_, fun _ ↦ rfl⟩
  rw [Real.norm_eq_abs]
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := (φ : HeisenbergGroupN n → ℝ))
    (μ := volume.restrict A) hp1 zero_lt_one
  have hexp_nn : 0 ≤ 1 - 1 / r := by linarith [one_div_le_one_div_of_le zero_lt_one hr]
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ne_top_of_le_ne_top (Lp.eLpNorm_ne_top φ) (eLpNorm_mono_measure _ Measure.restrict_le_self))
    (ENNReal.rpow_ne_top_of_nonneg (by
      rw [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hr₀.le]; exact hexp_nn)
      (by simpa using hA_fin.ne))) h1
  have h_lhs : (eLpNorm (φ : HeisenbergGroupN n → ℝ) 1 (volume.restrict A)).toReal =
      ∫ η in A, ‖φ η‖ := by
    rw [eLpNorm_one_eq_lintegral_eNorm]
    · exact (integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable φ).restrict).symm
    · exact (Lp.aestronglyMeasurable φ).restrict
  have h_rhs : (eLpNorm (φ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal r) (volume.restrict A) *
      (volume.restrict A) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal r).toReal)).toReal ≤
      (volume A).toReal ^ (1 - 1 / r) * ‖φ‖ := by
    simp only [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one,
      ENNReal.toReal_ofReal hr₀.le,
      ENNReal.toReal_mul, ENNReal.toReal_rpow]
    rw [mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top φ)
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  calc |∫ η in A, φ η| ≤ ∫ η in A, ‖φ η‖ :=
        norm_integral_le_integral_norm (fun η ↦ (φ : HeisenbergGroupN n → ℝ) η)
    _ = (eLpNorm (φ : HeisenbergGroupN n → ℝ) 1 (volume.restrict A)).toReal := h_lhs.symm
    _ ≤ _ := h2.trans h_rhs

private lemma ae_eq_setIntegral_c0_lp {r : ℝ} (hr : 1 ≤ r) [Fact (1 ≤ ENNReal.ofReal r)]
    {E : Set ℝ} (hE : MeasurableSet E) {a : ℝ → C₀H n} (ha : IntegrableOn a E)
    {b : ℝ → LpH n r} (hb : IntegrableOn b E)
    (hab : ∀ s ∈ E, (a s : HeisenbergGroupN n → ℝ) =ᵐ[volume] b s) :
    ((∫ s in E, a s : C₀H n) : HeisenbergGroupN n → ℝ) =ᵐ[volume]
      (∫ s in E, b s : LpH n r) := by
  have hp1 : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun A hA hA_fin ↦ c0_integrableOn_of_fin hA hA_fin _)
    (fun A _ hA_fin ↦ by
      have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA_fin⟩
      exact MeasureTheory.MemLp.integrable hp1 ((Lp.memLp _).restrict A))
    fun A hA hA_fin ↦ ?_
  obtain ⟨Γ, hΓ⟩ := lp_setIntegral_clm A hA hA_fin hr
  let Λ := c0SetIntegralCLM (n := n) A hA hA_fin
  calc (∫ η in A, ((∫ s in E, a s : C₀H n) : HeisenbergGroupN n → ℝ) η)
      = Λ (∫ s in E, a s) := rfl
    _ = ∫ s in E, Λ (a s) := (Λ.integral_comp_comm ha).symm
    _ = ∫ s in E, Γ (b s) := setIntegral_congr_fun hE fun s hs ↦ by
        rw [hΓ]; exact setIntegral_congr_ae hA ((hab s hs).mono fun _ h _ ↦ h)
    _ = Γ (∫ s in E, b s) := Γ.integral_comp_comm hb
    _ = ∫ η in A, (∫ s in E, b s : LpH n r) η := hΓ _

private lemma ae_eq_intervalIntegral_c0_lp {r τ : ℝ} (hr : 1 ≤ r) [Fact (1 ≤ ENNReal.ofReal r)]
    (hτ : 0 ≤ τ) {a : ℝ → C₀H n} (ha : IntervalIntegrable a volume 0 τ)
    {b : ℝ → LpH n r} (hb : IntegrableOn b (Ioo 0 τ))
    (hab : ∀ s ∈ Ioo 0 τ, (a s : HeisenbergGroupN n → ℝ) =ᵐ[volume] b s) :
    ((∫ s in (0 : ℝ)..τ, a s : C₀H n) : HeisenbergGroupN n → ℝ) =ᵐ[volume]
      (∫ s in (0 : ℝ)..τ, b s : LpH n r) := by
  rw [intervalIntegral.integral_of_le hτ, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hτ, integral_Ioc_eq_integral_Ioo]
  exact ae_eq_setIntegral_c0_lp hr measurableSet_Ioo
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ).mp ha) hb hab

private lemma continuous_uncurry_heisenbergHeatSemigroupLp (hn : 1 ≤ n) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hptop : p ≠ ⊤) :
    Continuous (fun q : ℝ × Lp ℝ p (volume : Measure (HeisenbergGroupN n)) ↦
      heisenbergHeatSemigroupLp n hn p q.1 q.2) := by
  let S_lp := heisenbergHeatSemigroupLp n hn p
  rw [continuous_iff_continuousAt]; rintro ⟨t', φ'⟩; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, ht_c⟩ := Metric.continuousAt_iff.mp
    ((continuous_heisenbergHeatSemigroupLp hn hptop φ').continuousAt (x := t'))
    (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), fun ⟨t, φ⟩ hd ↦ ?_⟩
  simp only [Prod.dist_eq, max_lt_iff] at hd
  rw [dist_eq_norm, show S_lp t φ - S_lp t' φ' = S_lp t (φ - φ') + (S_lp t φ' - S_lp t' φ') by
    rw [map_sub]; abel]
  calc _ ≤ ‖S_lp t (φ - φ')‖ + ‖S_lp t φ' - S_lp t' φ'‖ := norm_add_le _ _
    _ ≤ ‖φ - φ'‖ + dist (S_lp t φ') (S_lp t' φ') :=
        add_le_add ((ContinuousLinearMap.le_opNorm (S_lp t) (φ - φ')).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_heisenbergHeatSemigroupLp_le hn _ t)))
          (dist_eq_norm _ _).symm.le
    _ < ε / 2 + ε / 2 := add_lt_add
        (by rw [← dist_eq_norm]; exact hd.2.trans_le (min_le_right _ _))
        (ht_c (hd.1.trans_le (min_le_left _ _)))
    _ = ε := add_halves ε

private lemma continuousOn_lpDuhamel (hn : 1 ≤ n) {r δ : ℝ} (hptop : ENNReal.ofReal r ≠ ⊤)
    [Fact (1 ≤ ENNReal.ofReal r)] (hδ : 0 < δ)
    {h : ℝ → LpH n r} (hh : ContinuousOn h (Icc 0 δ)) :
    ContinuousOn (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..τ, SLp n hn r (τ - s) (h s)) (Icc 0 δ) := by
  obtain ⟨Mh₀, hMh₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  let Mh : ℝ := max Mh₀ 0
  have hMh_bdd : ∀ s ∈ Icc 0 δ, ‖h s‖ ≤ Mh := fun s hs ↦ (hMh₀ s hs).trans (le_max_left _ _)
  have hint_lp : ∀ {a b τ : ℝ}, 0 ≤ a → a ≤ b → b ≤ τ → τ ≤ δ →
      IntervalIntegrable (fun s : ℝ ↦ SLp n hn r (τ - s) (h s)) volume a b := by
    intro a b τ ha hab hbτ hτδ; refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hab]
    exact (continuous_uncurry_heisenbergHeatSemigroupLp hn hptop).comp_continuousOn
      ((continuous_const.sub continuous_id).continuousOn.prodMk
        (hh.mono (Icc_subset_Icc ha (hbτ.trans hτδ))))
  rw [Metric.continuousOn_iff]; intro τ₀ hτ₀ ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_Icc (a := (0 : ℝ)) (b := δ)).prod
        (isCompact_Icc.image_of_continuousOn hh)).uniformContinuousOn_of_continuous
      ((continuous_uncurry_heisenbergHeatSemigroupLp hn hptop).continuousOn.mono (subset_univ _)))
    (ε / (3 * (δ + 1))) (by positivity)
  refine ⟨min δ₁ (ε / (3 * (Mh + 1))), lt_min hδ₁ (by positivity), fun τ hτ hd ↦ ?_⟩
  have hstep_c : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ δ → dist a b < min δ₁ (ε / (3 * (Mh + 1))) →
      ‖(∫ s in (0 : ℝ)..b, SLp n hn r (b - s) (h s)) -
        (∫ s in (0 : ℝ)..a, SLp n hn r (a - s) (h s))‖ < ε := by
    intro a b ha hab hbδ hdab
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_lp le_rfl ha hab hbδ) (hint_lp ha hab le_rfl hbδ),
      add_sub_right_comm, ← intervalIntegral.integral_sub
        (hint_lp le_rfl ha hab hbδ) (hint_lp le_rfl ha le_rfl (hab.trans hbδ))]
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at hdab
    have hhead : ‖∫ s in (0 : ℝ)..a, (SLp n hn r (b - s) (h s) - SLp n hn r (a - s) (h s))‖ ≤
        ε / 3 := by
      calc _ ≤ ∫ _ in (0 : ℝ)..a, (ε / (3 * (δ + 1))) :=
            intervalIntegral.norm_integral_le_of_norm_le ha (Eventually.of_forall fun s hs ↦ by
              rw [SLp_def]
              rw [show b - s = (a - s) + (b - a) by ring,
                heisenbergHeatSemigroupLp_add hn _ (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hab),
                ContinuousLinearMap.comp_apply, ← map_sub]
              refine (ContinuousLinearMap.le_opNorm _ _).trans
                ((mul_le_of_le_one_left (norm_nonneg _)
                  (norm_heisenbergHeatSemigroupLp_le hn _ _)).trans ?_)
              have h0s : h s = SLp n hn r 0 (h s) := by rw [SLp_def]; simp
              conv_lhs => arg 1; arg 2; rw [h0s]
              rw [← dist_eq_norm]
              refine (hδ₁_lt (b - a, h s) ⟨⟨sub_nonneg.mpr hab, by linarith⟩,
                  ⟨s, ⟨hs.1.le, hs.2.trans (hab.trans hbδ)⟩, rfl⟩⟩
                (0, h s) ⟨⟨le_rfl, hδ.le⟩,
                  ⟨s, ⟨hs.1.le, hs.2.trans (hab.trans hbδ)⟩, rfl⟩⟩ ?_).le
              refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hdab (min_le_left _ _))
              rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero,
                abs_of_nonneg (sub_nonneg.mpr hab), max_eq_left (sub_nonneg.mpr hab)])
              intervalIntegrable_const
        _ ≤ (δ + 1) * (ε / (3 * (δ + 1))) := by
            simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
            exact mul_le_mul_of_nonneg_right (by linarith [hab.trans hbδ]) (by positivity)
        _ = ε / 3 := by field_simp [(by positivity : δ + 1 ≠ 0)]
    have htail : ‖∫ s in a..b, SLp n hn r (b - s) (h s)‖ < ε / 3 := by
      calc _ ≤ ∫ _ in a..b, Mh :=
            intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall fun s hs ↦
              (ContinuousLinearMap.le_opNorm _ _).trans
                ((mul_le_of_le_one_left (norm_nonneg _)
                  (norm_heisenbergHeatSemigroupLp_le hn _ _)).trans
                  (hMh_bdd s ⟨ha.trans hs.1.le, hs.2.trans hbδ⟩))) intervalIntegrable_const
        _ ≤ (b - a) * (Mh + 1) := by
            simp only [intervalIntegral.integral_const, smul_eq_mul]
            exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hab)
        _ < (ε / (3 * (Mh + 1))) * (Mh + 1) :=
            mul_lt_mul_of_pos_right (lt_of_lt_of_le hdab (min_le_right _ _)) (by positivity)
        _ = ε / 3 := by field_simp [(by positivity : Mh + 1 ≠ 0)]
    calc _ ≤ ‖∫ s in (0 : ℝ)..a, _‖ + ‖∫ s in a..b, _‖ := norm_add_le _ _
      _ < ε / 3 + ε / 3 := by linarith
      _ < ε := by linarith
  rw [dist_eq_norm]; rcases le_total τ₀ τ with hle | hle
  · exact hstep_c hτ₀.1 hle hτ.2 (by rwa [dist_comm])
  · rw [norm_sub_rev]; exact hstep_c hτ.1 hle hτ₀.2 hd

private lemma continuousOn_compLpOfBound {c p r Mc T : ℝ} {φ : ℝ → ℝ}
    (hφ : IsPowerLipschitz c p φ) (hp : 1 < p) (hφ₀ : φ 0 = 0)
    (hr : 1 ≤ r) (hMc : 0 ≤ Mc) (hT : 0 ≤ T) [Fact (1 ≤ ENNReal.ofReal r)]
    {vc : ℝ → C₀H n} (hvc : ∀ s ∈ Icc 0 T, ‖vc s‖ ≤ Mc)
    {vlp : ℝ → LpH n r} (hvlp : ContinuousOn vlp (Icc 0 T))
    (hvae : ∀ s ∈ Icc 0 T, (vc s : HeisenbergGroupN n → ℝ) =ᵐ[volume] vlp s) :
    ContinuousOn (fun s ↦ compLpOfBound hφ hp hφ₀ hr hMc
      (vc (clampIcc hT s)) (hvc _ (clampIcc hT s).2)
      (vlp (clampIcc hT s)) (hvae _ (clampIcc hT s).2)) (Icc 0 T) := by
  rw [Metric.continuousOn_iff]; intro s₀ hs₀ ε hε
  let L := 2 * c * Mc ^ (p - 1) + 1
  have hL : 0 < L := by have := hφ.1; dsimp [L]; positivity
  obtain ⟨η, hη, hη_lt⟩ := Metric.continuousOn_iff.mp hvlp s₀ hs₀ (ε / L) (by positivity)
  refine ⟨η, hη, fun s hs hd ↦ ?_⟩
  rw [dist_eq_norm] at hd ⊢
  calc _ ≤ 2 * c * Mc ^ (p - 1) * ‖vlp s - vlp s₀‖ := by
        rw [clampIcc_of_mem hs, clampIcc_of_mem hs₀]
        exact norm_compLpOfBound_sub_le hφ hp hφ₀ hr hMc _ _
          (hvc s hs) (hvc s₀ hs₀) _ _ (hvae s hs) (hvae s₀ hs₀)
    _ ≤ L * ‖vlp s - vlp s₀‖ :=
        mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _)
    _ < ε := (mul_lt_mul_of_pos_left (by rw [← dist_eq_norm]; exact hη_lt s hs hd) hL).trans_eq
        (mul_div_cancel₀ ε hL.ne')

private lemma ae_eq_lpDuhamel (hn : 1 ≤ n) {r T τ : ℝ} (hr : 1 ≤ r) (hptop : ENNReal.ofReal r ≠ ⊤)
    [Fact (1 ≤ ENNReal.ofReal r)] (hτ₀ : 0 ≤ τ) (hτT : τ ≤ T)
    {a : ℝ → C₀H n} (ha : ContinuousOn a (Icc 0 T))
    {b : ℝ → LpH n r} (hb : ContinuousOn b (Icc 0 T))
    (hab : ∀ s ∈ Icc 0 τ, (a s : HeisenbergGroupN n → ℝ) =ᵐ[volume] b s) :
    ((∫ s in (0 : ℝ)..τ, S₀ n hn (τ - s) (a s) : C₀H n) : HeisenbergGroupN n → ℝ) =ᵐ[volume]
      ((∫ s in (0 : ℝ)..τ, SLp n hn r (τ - s) (b s) : LpH n r) : HeisenbergGroupN n → ℝ) := by
  have hbc : ContinuousOn (fun s ↦ SLp n hn r (τ - s) (b s)) (Icc 0 τ) :=
    (continuous_uncurry_heisenbergHeatSemigroupLp hn hptop).comp_continuousOn
      ((continuous_const.sub continuous_id).continuousOn.prodMk (hb.mono
        (Icc_subset_Icc_right hτT)))
  exact ae_eq_intervalIntegral_c0_lp hr hτ₀
    (intervalIntegrable_heisenbergHeatSemigroupZeroAtInfty hn hτ₀ hτT ha)
    (hbc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    fun s hs ↦ ae_eq_heisenbergHeatSemigroupLp hn (p := ENNReal.ofReal r) (τ - s) _ _
      (hab s ⟨hs.1.le, hs.2.le⟩)

private lemma norm_lpDuhamel_sub_le (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ r Mc γ δ₁ τ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    (hr : 1 ≤ r) (hMc : 0 ≤ Mc) (hγ : γ < 1) (hτ₀ : 0 ≤ τ) (hτδ : τ ≤ δ₁)
    (hptop : ENNReal.ofReal r ≠ ⊤) [Fact (1 ≤ ENNReal.ofReal r)]
    {vc₁ vc₂ : ℝ → C₀H n} (hvc₁ : ∀ s ∈ Icc 0 δ₁, ‖vc₁ s‖ ≤ Mc) (hvc₂ : ∀ s ∈ Icc 0 δ₁,
      ‖vc₂ s‖ ≤ Mc)
    {vlp₁ vlp₂ : ℝ → LpH n r}
    (hvlp₁ : ContinuousOn vlp₁ (Icc 0 δ₁)) (hvlp₂ : ContinuousOn vlp₂ (Icc 0 δ₁))
    (hvae₁ : ∀ s ∈ Icc 0 δ₁, (vc₁ s : HeisenbergGroupN n → ℝ) =ᵐ[volume] vlp₁ s)
    (hvae₂ : ∀ s ∈ Icc 0 δ₁, (vc₂ s : HeisenbergGroupN n → ℝ) =ᵐ[volume] vlp₂ s)
    {D : ℝ} (hdist : ∀ s ∈ Icc 0 δ₁, ‖vlp₁ s - vlp₂ s‖ ≤ D) :
    let hδ₁ : 0 ≤ δ₁ := hτ₀.trans hτδ
    let nl := fun {c p : ℝ} {φ : ℝ → ℝ} (hφ : IsPowerLipschitz c p φ) (hp : 1 < p)
      (hφ₀ : φ 0 = 0) (vc : ℝ → C₀H n) (hvc : ∀ s ∈ Icc 0 δ₁, ‖vc s‖ ≤ Mc)
      (vlp : ℝ → LpH n r)
      (hvae : ∀ s ∈ Icc 0 δ₁, (vc s : HeisenbergGroupN n → ℝ) =ᵐ[volume] vlp s)
      (s : ℝ) ↦ compLpOfBound hφ hp hφ₀ hr hMc
        (vc (clampIcc hδ₁ s)) (hvc _ (clampIcc hδ₁ s).2)
        (vlp (clampIcc hδ₁ s)) (hvae _ (clampIcc hδ₁ s).2)
    ‖((∫ s in (0 : ℝ)..τ, SLp n hn r (τ - s) (∫ ρ in (0 : ℝ)..s, ((s - ρ) ^ (-γ)) •
          nl hf hp₁ hf₀ vc₁ hvc₁ vlp₁ hvae₁ ρ)) +
        (∫ s in (0 : ℝ)..τ, SLp n hn r (τ - s) (nl hg hp₂ hg₀ vc₁ hvc₁ vlp₁ hvae₁ s))) -
      ((∫ s in (0 : ℝ)..τ, SLp n hn r (τ - s) (∫ ρ in (0 : ℝ)..s, ((s - ρ) ^ (-γ)) •
          nl hf hp₁ hf₀ vc₂ hvc₂ vlp₂ hvae₂ ρ)) +
        (∫ s in (0 : ℝ)..τ, SLp n hn r (τ - s) (nl hg hp₂ hg₀ vc₂ hvc₂ vlp₂ hvae₂ s)))‖ ≤
      (2 * c₁ * (τ ^ (2 - γ) / ((1 - γ) * (2 - γ))) * Mc ^ (p₁ - 1) +
        2 * c₂ * τ * Mc ^ (p₂ - 1)) * D := by
  intro hδ₁ nl
  have hb := norm_volterraPlusLinearDuhamel_sub_le (SLp n hn r)
    (fun r x ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_heisenbergHeatSemigroupLp_le hn _ r)))
    hγ hτ₀ hτδ
    (continuousOn_compLpOfBound hf hp₁ hf₀ hr hMc hδ₁ hvc₁ hvlp₁ hvae₁)
    (continuousOn_compLpOfBound hf hp₁ hf₀ hr hMc hδ₁ hvc₂ hvlp₂ hvae₂)
    (continuousOn_compLpOfBound hg hp₂ hg₀ hr hMc hδ₁ hvc₁ hvlp₁ hvae₁)
    (continuousOn_compLpOfBound hg hp₂ hg₀ hr hMc hδ₁ hvc₂ hvlp₂ hvae₂)
    (fun hh ↦ ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hτ₀]
      exact (continuous_uncurry_heisenbergHeatSemigroupLp hn hptop).comp_continuousOn
        ((continuous_const.sub continuous_id).continuousOn.prodMk
          (hh.mono (Icc_subset_Icc_right hτδ)))))
    (fun ρ _ ↦ have hρ' := (clampIcc hδ₁ ρ).2; (norm_compLpOfBound_sub_le hf hp₁ hf₀ hr hMc _ _
      (hvc₁ _ hρ') (hvc₂ _ hρ') _ _ (hvae₁ _ hρ') (hvae₂ _ hρ')).trans
      (mul_le_mul_of_nonneg_left (hdist _ hρ') (by have := hf.1; positivity)))
    (fun s _ ↦ have hs' := (clampIcc hδ₁ s).2; (norm_compLpOfBound_sub_le hg hp₂ hg₀ hr hMc _ _
      (hvc₁ _ hs') (hvc₂ _ hs') _ _ (hvae₁ _ hs') (hvae₂ _ hs')).trans
      (mul_le_mul_of_nonneg_left (hdist _ hs') (by have := hg.1; positivity)))
  exact hb.trans_eq (by ring)

private lemma continuousOn_fHistLp_and_ae_eq {c₁ p₁ r Mc T t₀ δ₁ γ : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hr : 1 ≤ r) (hMc : 0 < Mc) (hγ : γ < 1) (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hδ₁ : 0 < δ₁)
    [Fact (1 ≤ ENNReal.ofReal r)]
    {u : ℝ → C₀H n} (hu : ContinuousOn u (Icc 0 T)) (hu_mc : ∀ s ∈ Icc 0 t₀, ‖u s‖ ≤ Mc)
    {wLp₀ : ℝ → LpH n r} (hwLp₀_cont : ContinuousOn wLp₀ (Icc 0 t₀))
    (hwLp₀_ae : ∀ s ∈ Icc 0 t₀, (u s : HeisenbergGroupN n → ℝ) =ᵐ[volume] wLp₀ s) :
    let nlHistLp : ℝ → LpH n r := fun σ ↦ compLpOfBound hf hp₁ hf₀ hr hMc.le
      (u (clampIcc ht₀ σ)) (hu_mc _ (clampIcc ht₀ σ).2)
      (wLp₀ (clampIcc ht₀ σ)) (hwLp₀_ae _ (clampIcc ht₀ σ).2)
    let fHistLp : ℝ → LpH n r := fun τ ↦ ∫ σ in (0 : ℝ)..t₀, ((t₀ + τ - σ) ^ (-γ)) • nlHistLp σ
    ContinuousOn fHistLp (Icc 0 δ₁) ∧
    ∀ τ ∈ Icc 0 δ₁, ∀ r₀ ∈ Icc 0 τ,
      (historyMemoryTerm hf hp₁ hf₀ γ t₀ u r₀ : HeisenbergGroupN n → ℝ) =ᵐ[volume]
        fHistLp r₀ := by
  intro nlHistLp fHistLp
  have hnlHist_cont : ContinuousOn nlHistLp (Icc 0 t₀) :=
    continuousOn_compLpOfBound hf hp₁ hf₀ hr hMc.le ht₀ hu_mc hwLp₀_cont hwLp₀_ae
  refine ⟨continuousOn_shiftedVolterra hγ ht₀ hδ₁.le hnlHist_cont, fun τ _ r₀ hr₀ ↦ ?_⟩
  have hb_i : IntervalIntegrable (fun σ ↦ ((t₀ + r₀ - σ) ^ (-γ)) • nlHistLp σ) volume 0 t₀ := by
    rcases ht₀.eq_or_lt with rfl | _
    · exact IntervalIntegrable.refl
    · have hsh := intervalIntegrable_volterra hγ (by linarith [hr₀.1] : 0 ≤ t₀ + r₀) le_rfl
        (hnlHist_cont.comp
          (continuous_const.max (continuous_id.min continuous_const)).continuousOn
          fun s _ ↦ ⟨le_max_left _ _, max_le ht₀ (min_le_right _ _)⟩)
      exact (hsh.mono_set (by
        rw [uIcc_of_le ht₀, uIcc_of_le (by linarith [hr₀.1])]
        exact Icc_subset_Icc_right (by linarith [hr₀.1]))).congr fun σ hσ ↦ by
        rw [uIoc_of_le ht₀] at hσ; dsimp only [Function.comp_def, id_eq]
        rw [min_eq_left hσ.2, max_eq_right hσ.1.le]
  rw [historyMemoryTerm_def]; dsimp only [fHistLp]
  refine ae_eq_intervalIntegral_c0_lp hr ht₀
    (intervalIntegrable_historyMemory_integrand hf hp₁ hf₀ hγ ht₀ hr₀.1
      (hu.mono (Icc_subset_Icc_right ht₀T)))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht₀).mp hb_i) fun σ hσ ↦ ?_
  filter_upwards [Lp.coeFn_smul ((t₀ + r₀ - σ) ^ (-γ)) (nlHistLp σ),
    compLpOfBound_ae hf hp₁ hf₀ hr hMc.le
      (u (clampIcc ht₀ σ)) (hu_mc _ (clampIcc ht₀ σ).2)
      (wLp₀ (clampIcc ht₀ σ)) (hwLp₀_ae _ (clampIcc ht₀ σ).2)] with η hsm hto
  dsimp only [nlHistLp] at hsm
  rw [smul_apply, hsm, Pi.smul_apply, hto, clampIcc_of_mem ⟨hσ.1.le, hσ.2.le⟩]; rfl

private lemma exists_lp_step_of_solution (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ r R M_c T t₀ δ₁ γ : ℝ}
    {f g : ℝ → ℝ} (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    (hr : 1 ≤ r) (hMc : M_c = 2 * (R + 1) + 1) (hMc_pos : 0 < M_c)
    (hγ : γ < 1) (ht₀ : 0 ≤ t₀) (_ht₀T : t₀ ≤ T) (hδ₁ : 0 < δ₁) (ht₀δ : t₀ + δ₁ ≤ T)
    (hp_r_top : ENNReal.ofReal r ≠ ⊤) [Fact (1 ≤ ENNReal.ofReal r)]
    (hgrow_τ : ∀ τ ∈ Icc 0 δ₁,
      c₁ * (τ ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M_c ^ p₁ + c₂ * τ * M_c ^ p₂ ≤ M_c / 2)
    (hlip_τ : ∀ τ ∈ Icc 0 δ₁,
      2 * c₁ * (τ ^ (2 - γ) / ((1 - γ) * (2 - γ))) * M_c ^ (p₁ - 1) +
        2 * c₂ * τ * M_c ^ (p₂ - 1) ≤ 1 / 2)
    {u₀ : C₀H n} {u : ℝ → C₀H n}
    (hu_sol : IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T u)
    (hu_mc : ∀ s ∈ Icc 0 (t₀ + δ₁), ‖u s‖ ≤ M_c)
    {wLp₀ : ℝ → LpH n r} (hwLp₀_cont : ContinuousOn wLp₀ (Icc 0 t₀))
    (hwLp₀_ae : ∀ s ∈ Icc 0 t₀, (u s : HeisenbergGroupN n → ℝ) =ᵐ[volume] wLp₀ s)
    {forcing_c : ℝ → C₀H n} {forcing_lp : ℝ → LpH n r}
    (hfc_cont : ContinuousOn forcing_c (Icc 0 δ₁))
    (hflp_cont : ContinuousOn forcing_lp (Icc 0 δ₁))
    (hfc_le : ∀ τ ∈ Icc 0 δ₁, ‖forcing_c τ‖ ≤ R + 1)
    (hf_ae : ∀ τ ∈ Icc 0 δ₁, (forcing_c τ : HeisenbergGroupN n → ℝ) =ᵐ[volume] forcing_lp τ)
    (hu_shift_fix : ∀ τ ∈ Icc 0 δ₁, u (t₀ + τ) =
      forcing_c τ + duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ 0 (fun s ↦ u (t₀ + s)) τ) :
    ∃ wLp₁ : ℝ → LpH n r, ContinuousOn wLp₁ (Icc 0 (t₀ + δ₁)) ∧
      ∀ s ∈ Icc 0 (t₀ + δ₁), (u s : HeisenbergGroupN n → ℝ) =ᵐ[volume] wLp₁ s := by
  classical
  have : CompactSpace (Icc (0 : ℝ) δ₁) := isCompact_iff_compactSpace.mp isCompact_Icc
  let Ec := C(Icc (0 : ℝ) δ₁, C₀H n); let Elp := C(Icc (0 : ℝ) δ₁, LpH n r)
  let s_joint : Set (Ec × Elp) :=
    {p | ‖p.1‖ ≤ M_c ∧ ∀ τ : Icc (0 : ℝ) δ₁, (p.1 τ : HeisenbergGroupN n → ℝ) =ᵐ[volume] p.2 τ}
  have hs_closed : IsClosed s_joint := by
    have hp1_r : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
    let Γ := fun (A : Set (HeisenbergGroupN n)) (hA : MeasurableSet A) (hA_fin : volume A < ⊤) ↦
      (@lp_setIntegral_clm n A hA hA_fin r hr _).choose
    have hΓ : ∀ A hA hA_fin φ, Γ A hA hA_fin φ = ∫ η in A, φ η :=
      fun A hA hA_fin φ ↦ (@lp_setIntegral_clm n A hA hA_fin r hr _).choose_spec φ
    have hs_eq : s_joint = {p : Ec × Elp | ‖p.1‖ ≤ M_c} ∩
        ⋂ (τ : Icc (0 : ℝ) δ₁) (A : Set (HeisenbergGroupN n))
          (hA : MeasurableSet A) (hA_fin : volume A < ⊤),
          {p : Ec × Elp | ∫ η in A, (p.1 τ : HeisenbergGroupN n → ℝ) η = Γ A hA hA_fin (p.2 τ)} :=
            by
      ext p; simp only [s_joint, mem_ofPred_eq, mem_inter_iff, mem_iInter, and_congr_right_iff]
      refine fun _ ↦ ⟨fun hae τ A hA hA_fin ↦
        (setIntegral_congr_ae hA ((hae τ).mono fun _ h _ ↦ h)).trans
          (hΓ A hA hA_fin (p.2 τ)).symm,
        fun hint τ ↦ ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
          (fun A hA hA_fin ↦ c0_integrableOn_of_fin hA hA_fin _)
          (fun A _ hA_fin ↦ by
            have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA_fin⟩
            exact MeasureTheory.MemLp.integrable hp1_r ((Lp.memLp _).restrict A))
          fun A hA hA_fin ↦ (hint τ A hA hA_fin).trans (hΓ A hA hA_fin (p.2 τ))⟩
    rw [hs_eq]
    exact (isClosed_le ((continuous_norm (E := Ec)).comp continuous_fst) continuous_const).inter
      (isClosed_iInter fun τ ↦ isClosed_iInter fun A ↦ isClosed_iInter fun hA ↦
        isClosed_iInter fun hA_fin ↦ isClosed_eq
          ((c0SetIntegralCLM A hA hA_fin).continuous.comp
            ((continuous_eval_const τ).comp continuous_fst))
          ((Γ A hA hA_fin).continuous.comp ((continuous_eval_const τ).comp continuous_snd)))
  let extC := fun (q : Ec × Elp) ↦ extendIcc hδ₁.le q.1
  let extLp := fun (q : Ec × Elp) ↦ extendIcc hδ₁.le q.2
  have hext_ae : ∀ (q : Ec × Elp), q ∈ s_joint → ∀ s : ℝ,
      (extC q s : HeisenbergGroupN n → ℝ) =ᵐ[volume] extLp q s := fun q hq s ↦ by
    dsimp only [extC, extLp]; rw [extendIcc_apply, extendIcc_apply]; exact hq.2 _
  let nlOf := fun {c p : ℝ} {φ : ℝ → ℝ} (hφ : IsPowerLipschitz c p φ) (hp : 1 < p)
    (hφ₀ : φ 0 = 0) (q : Ec × Elp) (hq : q ∈ s_joint) (s : ℝ) ↦
    compLpOfBound hφ hp hφ₀ hr hMc_pos.le
      (extC q (clampIcc hδ₁.le s)) ((norm_extendIcc_le hδ₁.le q.1 _).trans hq.1)
      (extLp q (clampIcc hδ₁.le s)) (hext_ae q hq _)
  have hnl_ae : ∀ {c p : ℝ} {φ : ℝ → ℝ} (hφ : IsPowerLipschitz c p φ) (hp : 1 < p)
      (hφ₀ : φ 0 = 0) (q : Ec × Elp) (hq : q ∈ s_joint) (s : ℝ),
      (nlOf hφ hp hφ₀ q hq s : HeisenbergGroupN n → ℝ) =ᵐ[volume]
        hφ.compZeroAtInfty hp hφ₀ (extC q s) := fun hφ hp hφ₀ q hq s ↦
    (compLpOfBound_ae hφ hp hφ₀ hr hMc_pos.le _ _ _ _).trans
      (Eventually.of_forall fun η ↦ by
        simp [extC, clampIcc_of_mem (clampIcc hδ₁.le s).2])
  let h_comp_cont := fun {c p : ℝ} {φ : ℝ → ℝ} (hφ : IsPowerLipschitz c p φ) (hp : 1 < p)
    (hφ₀ : φ 0 = 0) (q : Ec × Elp) (hq : q ∈ s_joint) ↦
    continuousOn_compLpOfBound hφ hp hφ₀ hr hMc_pos.le hδ₁.le
      (fun s _ ↦ (norm_extendIcc_le hδ₁.le q.1 s).trans hq.1)
      (continuous_extendIcc hδ₁.le q.2).continuousOn (fun s _ ↦ hext_ae q hq s)
  let stepC : Ec × Elp → Ec := fun q ↦ restrictIcc δ₁
    (hfc_cont.add (continuousOn_duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ hγ 0
      (continuous_extendIcc hδ₁.le q.1).continuousOn))
  let lpStep : ∀ (q : Ec × Elp) (hq : q ∈ s_joint), Elp := fun q hq ↦ restrictIcc δ₁
    ((hflp_cont.add (continuousOn_lpDuhamel hn hp_r_top hδ₁
      (continuousOn_volterraIntegral hγ hδ₁.le (h_comp_cont hf hp₁ hf₀ q hq)))).add
      (continuousOn_lpDuhamel hn hp_r_top hδ₁ (h_comp_cont hg hp₂ hg₀ q hq)))
  let Ψ : Ec × Elp → Ec × Elp := fun q ↦ if hq : q ∈ s_joint then (stepC q, lpStep q hq) else 0
  have hmaps : MapsTo Ψ s_joint s_joint := by
    intro q hq; simp only [Ψ, hq, ↓reduceDIte]; refine ⟨?_, fun ⟨τ, hτ⟩ ↦ ?_⟩
    · rw [ContinuousMap.norm_le _ hMc_pos.le]; rintro ⟨τ, hτ⟩
      have hdu := norm_duhamelOperator_le hn hf hp₁ hf₀ hg hp₂ hg₀ hγ hτ.1 hτ.2 hMc_pos.le 0
        (fun s _ ↦ (norm_extendIcc_le hδ₁.le q.1 s).trans hq.1)
      rw [norm_zero, zero_add] at hdu
      dsimp only [stepC]; rw [restrictIcc_apply]
      calc _ ≤ ‖forcing_c τ‖ + ‖duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ 0 _ τ‖ :=
            norm_add_le _ _
        _ ≤ (R + 1) + M_c / 2 :=
            add_le_add (hfc_le τ hτ) (hdu.trans (hgrow_τ δ₁ ⟨hδ₁.le, le_rfl⟩))
        _ ≤ M_c := by linarith
    · let I₁ : LpH n r := ∫ s in (0 : ℝ)..τ, SLp n hn r (τ - s)
        (∫ ρ in (0 : ℝ)..s, ((s - ρ) ^ (-γ)) • nlOf hf hp₁ hf₀ q hq ρ)
      let I₂ : LpH n r := ∫ s in (0 : ℝ)..τ, SLp n hn r (τ - s) (nlOf hg hp₂ hg₀ q hq s)
      dsimp only [stepC, lpStep]; rw [restrictIcc_apply, restrictIcc_apply]
      change ((forcing_c τ + duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ 0 (extC q) τ :
          C₀H n) : HeisenbergGroupN n → ℝ) =ᵐ[volume]
        (((forcing_lp τ + I₁) + I₂ : LpH n r) : HeisenbergGroupN n → ℝ)
      rw [duhamelOperator_def, map_zero, zero_add]
      have hmem_ae : ∀ s ∈ Icc 0 τ,
          (memoryTerm hf hp₁ hf₀ γ (extC q) s : HeisenbergGroupN n → ℝ) =ᵐ[volume]
            ((∫ ρ in (0 : ℝ)..s, ((s - ρ) ^ (-γ)) • nlOf hf hp₁ hf₀ q hq ρ : LpH n r) :
              HeisenbergGroupN n → ℝ) := fun s hs ↦ by
        rw [memoryTerm_def]
        refine ae_eq_intervalIntegral_c0_lp hr hs.1
          (intervalIntegrable_memory_integrand hf hp₁ hf₀ hγ hs.1 (hs.2.trans hτ.2)
            (continuous_extendIcc hδ₁.le q.1).continuousOn)
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mp
            (intervalIntegrable_volterra hγ hs.1 (hs.2.trans hτ.2) (h_comp_cont hf hp₁ hf₀ q hq)))
          fun ρ _ ↦ ?_
        filter_upwards [Lp.coeFn_smul ((s - ρ) ^ (-γ)) (nlOf hf hp₁ hf₀ q hq ρ),
          hnl_ae hf hp₁ hf₀ q hq ρ] with η hsm hto
        rw [smul_apply, hsm, Pi.smul_apply, hto]
      have hint1_ae := ae_eq_lpDuhamel hn hr hp_r_top hτ.1 hτ.2
        (continuousOn_memoryTerm (T := δ₁) hf hp₁ hf₀ hγ
          (continuous_extendIcc hδ₁.le q.1).continuousOn)
        (continuousOn_volterraIntegral hγ hδ₁.le (h_comp_cont hf hp₁ hf₀ q hq)) hmem_ae
      have hint2_ae := ae_eq_lpDuhamel hn hr hp_r_top hτ.1 hτ.2
        ((continuous_compZeroAtInfty' hg hp₂ hg₀).comp_continuousOn
          (continuous_extendIcc hδ₁.le q.1).continuousOn)
        (h_comp_cont hg hp₂ hg₀ q hq) fun s _ ↦ (hnl_ae hg hp₂ hg₀ q hq s).symm
      dsimp only [Function.comp_def] at hint2_ae
      filter_upwards [hf_ae τ hτ, hint1_ae, hint2_ae,
        Lp.coeFn_add (forcing_lp τ + I₁) I₂,
          Lp.coeFn_add (forcing_lp τ) I₁] with η hfa h1a h2a ha1 ha2
      dsimp only [I₁, I₂, nlOf] at ha1 ha2 ⊢
      rw [add_apply, add_apply, hfa, h1a, h2a, ha1, Pi.add_apply, ha2, Pi.add_apply]; ring
  have hcontract : ContractingWith ⟨(1 / 2 : ℝ), by norm_num⟩ hmaps.restrict := by
    refine ⟨by change ((1 / 2 : ℝ) : ℝ) < 1; norm_num,
      LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_⟩
    change dist (Ψ p₁.1) (Ψ p₂.1) ≤ (1 / 2 : ℝ) * dist p₁.1 p₂.1
    dsimp only [Ψ]; rw [dite_eq_left p₁.2, dite_eq_left p₂.2, Prod.dist_eq, max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [dist_eq_norm (_ : Ec) (_ : Ec),
        ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (dist_nonneg))]
      rintro ⟨τ, hτ⟩; rw [ContinuousMap.sub_apply]
      dsimp only [stepC]; rw [restrictIcc_apply, restrictIcc_apply]; dsimp only [Pi.add_apply]
      rw [add_sub_add_left_eq_sub]
      exact ((norm_duhamelOperator_sub_le hn hf hp₁ hf₀ hg hp₂ hg₀ hγ hτ.1 hτ.2 hMc_pos.le
        (norm_nonneg _) 0 (continuous_extendIcc hδ₁.le p₁.1.1).continuousOn
        (continuous_extendIcc hδ₁.le p₂.1.1).continuousOn
        (fun s _ ↦ (norm_extendIcc_le hδ₁.le p₁.1.1 s).trans p₁.2.1)
        (fun s _ ↦ (norm_extendIcc_le hδ₁.le p₂.1.1 s).trans p₂.2.1)
        (fun s _ ↦ by
          rw [extendIcc_apply, extendIcc_apply]
          exact ContinuousMap.norm_coe_le_norm (p₁.1.1 - p₂.1.1) _)).trans
        (mul_le_mul_of_nonneg_right (hlip_τ δ₁ ⟨hδ₁.le, le_rfl⟩) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left
          ((dist_eq_norm p₁.1.1 p₂.1.1).symm.le.trans (le_max_left _ _)) (by norm_num))
    · rw [dist_eq_norm (_ : Elp) (_ : Elp),
        ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (dist_nonneg))]
      rintro ⟨τ, hτ⟩; rw [ContinuousMap.sub_apply]
      dsimp only [lpStep]; rw [restrictIcc_apply, restrictIcc_apply]; dsimp only [Pi.add_apply]
      rw [add_assoc (forcing_lp τ), add_assoc (forcing_lp τ), add_sub_add_left_eq_sub]
      exact ((norm_lpDuhamel_sub_le hn hf hp₁ hf₀ hg hp₂ hg₀ hr hMc_pos.le hγ hτ.1 hτ.2 hp_r_top
        (fun s _ ↦ (norm_extendIcc_le hδ₁.le p₁.1.1 s).trans p₁.2.1)
        (fun s _ ↦ (norm_extendIcc_le hδ₁.le p₂.1.1 s).trans p₂.2.1)
        (continuous_extendIcc hδ₁.le p₁.1.2).continuousOn
        (continuous_extendIcc hδ₁.le p₂.1.2).continuousOn
        (fun s _ ↦ hext_ae p₁.1 p₁.2 s) (fun s _ ↦ hext_ae p₂.1 p₂.2 s)
        (fun s _ ↦ by
          rw [extendIcc_apply, extendIcc_apply]
          exact ContinuousMap.norm_coe_le_norm (p₁.1.2 - p₂.1.2) _)).trans
        (mul_le_mul_of_nonneg_right (hlip_τ τ hτ) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left
          ((dist_eq_norm p₁.1.2 p₂.1.2).symm.le.trans (le_max_right _ _)) (by norm_num))
  have h0_mem : (0 : Ec × Elp) ∈ s_joint :=
    ⟨(ContinuousMap.norm_le (0 : Ec) hMc_pos.le).mpr fun _ ↦ by simp [hMc_pos.le],
     fun _ ↦ (Lp.coeFn_zero ℝ (ENNReal.ofReal r) volume).symm⟩
  obtain ⟨pStar, hpStar_mem, hpStar_fix, -, -⟩ :=
    hcontract.exists_fixedPoint' hs_closed.isComplete hmaps h0_mem (edist_ne_top _ _)
  have hwc_fix : ∀ τ ∈ Icc 0 δ₁, extC pStar τ =
      forcing_c τ + duhamelOperator hn hf hp₁ hf₀ hg hp₂ hg₀ γ 0 (extC pStar) τ := fun τ hτ ↦ by
    have hpt := congrArg (fun z : Ec × Elp ↦ z.1 ⟨τ, hτ⟩) hpStar_fix
    simp only [Ψ, hpStar_mem, ↓reduceDIte, stepC] at hpt
    rw [restrictIcc_apply] at hpt
    calc extC pStar τ = pStar.1 ⟨τ, hτ⟩ := by simp [extC, clampIcc_of_mem hτ]
      _ = _ := hpt.symm
  have hu_eq_wc : ∀ τ ∈ Icc 0 δ₁, u (t₀ + τ) = extC pStar τ := by
    have hsc : ContinuousOn (fun s ↦ u (t₀ + s)) (Icc 0 δ₁) :=
      hu_sol.1.comp (continuous_const.add continuous_id).continuousOn
        fun s hs ↦ ⟨by linarith [hs.1, ht₀], by linarith [hs.2, ht₀δ]⟩
    let D : ℝ := sSup ((fun τ ↦ ‖u (t₀ + τ) - extC pStar τ‖) '' Icc 0 δ₁)
    have hD_bdd : BddAbove ((fun τ ↦ ‖u (t₀ + τ) - extC pStar τ‖) '' Icc 0 δ₁) :=
      (isCompact_Icc.image_of_continuousOn
        ((hsc.sub (continuous_extendIcc hδ₁.le pStar.1).continuousOn).norm)).bddAbove
    have hD_nn : 0 ≤ D := le_csSup_of_le hD_bdd ⟨0, ⟨le_rfl, hδ₁.le⟩, rfl⟩ (norm_nonneg _)
    have hD_le : D ≤ (1 / 2 : ℝ) * D := Real.sSup_le (by
      rintro _ ⟨τ, hτ, rfl⟩; dsimp only; rw [hu_shift_fix τ hτ, hwc_fix τ hτ,
        show ∀ a b c : C₀H n, (a + b) - (a + c) = b - c by intros; abel]
      exact (norm_duhamelOperator_sub_le hn hf hp₁ hf₀ hg hp₂ hg₀ hγ hτ.1 hτ.2 hMc_pos.le hD_nn 0
        hsc (continuous_extendIcc hδ₁.le pStar.1).continuousOn
        (fun s hs ↦ hu_mc (t₀ + s) ⟨by linarith [hs.1, ht₀], by linarith [hs.2, hτ.2]⟩)
        (fun s _ ↦ (norm_extendIcc_le hδ₁.le pStar.1 s).trans hpStar_mem.1)
        (fun s hs ↦ le_csSup hD_bdd ⟨s, hs, rfl⟩)).trans
        (mul_le_mul_of_nonneg_right (hlip_τ δ₁ ⟨hδ₁.le, le_rfl⟩) hD_nn)) (by positivity)
    intro τ hτ; have hle := le_csSup hD_bdd ⟨τ, hτ, rfl⟩
    change ‖u (t₀ + τ) - extC pStar τ‖ ≤ D at hle; rw [show D = 0 by linarith] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  let wLp₁ : ℝ → LpH n r := fun s ↦ if s ≤ t₀ then wLp₀ s else extLp pStar (s - t₀)
  have hwLp₁_left : EqOn wLp₁ wLp₀ (Icc 0 t₀) :=
    fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ (h hs.2).elim
  have hwLp₁_right : ∀ τ ∈ Icc 0 δ₁, wLp₁ (t₀ + τ) = extLp pStar τ := fun τ hτ ↦ by
    rcases hτ.1.eq_or_lt with rfl | _
    · simp only [add_zero, wLp₁, le_rfl, ↓reduceIte]; apply Lp.ext
      have heq0 := hu_eq_wc 0 ⟨le_rfl, hδ₁.le⟩; rw [add_zero] at heq0
      refine (hwLp₀_ae t₀ ⟨ht₀, le_rfl⟩).symm.trans (heq0 ▸ ?_)
      simpa [extC, extLp, clampIcc_of_mem (⟨le_rfl, hδ₁.le⟩ : (0 : ℝ) ∈ Icc 0 δ₁)] using
        hpStar_mem.2 ⟨0, ⟨le_rfl, hδ₁.le⟩⟩
    · dsimp [wLp₁]; rw [ite_eq_right (by linarith), add_sub_cancel_left]
  refine ⟨wLp₁, continuousOn_glue_Icc ht₀ hδ₁.le hwLp₀_cont
    (continuous_extendIcc hδ₁.le pStar.2).continuousOn
    ((hwLp₁_right 0 ⟨le_rfl, hδ₁.le⟩).symm.trans (by simp [wLp₁])), fun s hs ↦ ?_⟩
  rcases le_total s t₀ with hst₀ | ht₀s
  · rw [hwLp₁_left ⟨hs.1, hst₀⟩]; exact hwLp₀_ae s ⟨hs.1, hst₀⟩
  · rw [show s = t₀ + (s - t₀) by ring,
      hwLp₁_right (s - t₀) ⟨sub_nonneg.mpr ht₀s, by linarith [hs.2]⟩,
      hu_eq_wc (s - t₀) ⟨sub_nonneg.mpr ht₀s, by linarith [hs.2]⟩]
    simpa [extC, extLp] using hpStar_mem.2 (clampIcc hδ₁.le (s - t₀))

/-- **Theorem 1.2 ($L^r$ persistence)**: if $u_0 \in L^r(\mathbf{H}_n)$ for some
$1 \le r < \infty$, then $u(t) \in L^r(\mathbf{H}_n)$ for every $t \in [0, T_{\max})$ and the
induced curve $[0, T_{\max}) \to L^r(\mathbf{H}_n)$ is continuous (`FK22072025.tex`, line 200). -/
theorem memLp_and_continuousOn_lp_maximalGeneralMildSolution (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ}
    {f g : ℝ → ℝ} (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ r : ℝ} (hγ : γ < 1) (hr : 1 ≤ r)
    {u₀ : C₀(HeisenbergGroupN n, ℝ)}
    (hu₀_lp : MemLp (u₀ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal r) volume) :
    (∀ t : ℝ, 0 ≤ t →
      ENNReal.ofReal t < maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ →
      MemLp (maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ t : HeisenbergGroupN n → ℝ)
        (ENNReal.ofReal r) volume) ∧
    ∃ uLp : ℝ → Lp ℝ (ENNReal.ofReal r) (volume : Measure (HeisenbergGroupN n)),
      (let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
       ContinuousOn uLp
         {t : ℝ | 0 ≤ t ∧
           ENNReal.ofReal t < maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀}) ∧
      ∀ t : ℝ, 0 ≤ t →
        ENNReal.ofReal t < maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ →
        (maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ t :
          HeisenbergGroupN n → ℝ) =ᵐ[volume] uLp t := by
  have hp_r1 : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  have hp_r_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨hp_r1⟩
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  let Tmax := maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀
  let u := maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀
  have hex_Icc : ∀ {T : ℝ}, 0 < T → ENNReal.ofReal T < Tmax →
      ∃ wLp : ℝ → LpH n r, ContinuousOn wLp (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, (u t : HeisenbergGroupN n → ℝ) =ᵐ[volume] wLp t := by
    intro T hT hTmax
    have hu_sol :=
      isGeneralMildSolutionOn_maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ hγ hT u₀ hTmax
    obtain ⟨Mu₀, hMu₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_sol.1
    let R : ℝ := max Mu₀ 0; have hR : 0 ≤ R := le_max_right _ _
    have hub : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ R := fun t ht ↦ (hMu₀ t ht).trans (le_max_left _ _)
    let M_c : ℝ := 2 * (R + 1) + 1; have hMc : 0 < M_c := by dsimp [M_c]; linarith
    let C_hist : ℝ := c₁ * ((T + 1) ^ (1 - γ) / (1 - γ)) * R ^ p₁ + 1
    have hChist : 0 < C_hist := by have := hf.1; dsimp [C_hist]; positivity
    let δ : ℝ := min (smallStepOfBound c₁ p₁ c₂ p₂ γ M_c) (1 / C_hist)
    have hδ : 0 < δ := lt_min (smallStepOfBound_pos hf.1 hg.1 hγ hMc) (by positivity)
    have hδ_step : δ ≤ smallStepOfBound c₁ p₁ c₂ p₂ γ M_c := min_le_left _ _
    have hδ_one : δ ≤ 1 := hδ_step.trans (smallStepOfBound_le_one _ _ _ _ _ _)
    have hδ_hist : δ * C_hist ≤ 1 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hChist.le).trans_eq
        (one_div_mul_cancel hChist.ne')
    refine step_induction_Icc
      (P := fun b ↦ ∃ wLp : ℝ → LpH n r, ContinuousOn wLp (Icc 0 b) ∧
        ∀ s ∈ Icc 0 b, (u s : HeisenbergGroupN n → ℝ) =ᵐ[volume] wLp s)
      hT hδ
      ⟨fun _ ↦ hu₀_lp.toLp u₀, continuousOn_const, fun s hs ↦ by
        have hs0 : s = 0 := by linarith [hs.1, hs.2]
        subst hs0
        have h0 : u 0 = u₀ := by simpa [duhamelOperator_def] using hu_sol.2 0 ⟨le_rfl, hT.le⟩
        rw [h0]; exact hu₀_lp.coeFn_toLp.symm⟩
      (fun t₀ ht₀ ht₀T ⟨wLp₀, hwLp₀_cont, hwLp₀_ae⟩ ↦ ?_)
    let δ₁ : ℝ := min (t₀ + δ) T - t₀
    rcases le_or_gt δ₁ 0 with hδ₁_le | hδ₁
    · have heq : min (t₀ + δ) T = t₀ :=
        le_antisymm (by dsimp [δ₁] at hδ₁_le; linarith) (le_min (by linarith) ht₀T)
      rw [heq]; exact ⟨wLp₀, hwLp₀_cont, hwLp₀_ae⟩
    · have hδ₁_δ : δ₁ ≤ δ := by dsimp [δ₁]; linarith [min_le_left (t₀ + δ) T]
      have hδ₁_T : t₀ + δ₁ = min (t₀ + δ) T := by dsimp [δ₁]; ring
      have hu_mc_all : ∀ s ∈ Icc 0 (t₀ + δ₁), ‖u s‖ ≤ M_c := fun s hs ↦ by
        have := hub s ⟨hs.1, hs.2.trans (by linarith [hδ₁_T, min_le_right (t₀ + δ) T])⟩
        dsimp [M_c]; linarith
      have hu_mc : ∀ s ∈ Icc 0 t₀, ‖u s‖ ≤ M_c :=
        fun s hs ↦ hu_mc_all s ⟨hs.1, hs.2.trans (by linarith)⟩
      obtain ⟨hfHist_cont, hhist_ae⟩ := continuousOn_fHistLp_and_ae_eq hf hp₁ hf₀ hr hMc hγ
        ht₀ ht₀T hδ₁ hu_sol.1 hu_mc hwLp₀_cont hwLp₀_ae
      let fHistLp : ℝ → LpH n r := fun τ ↦ ∫ σ in (0 : ℝ)..t₀, ((t₀ + τ - σ) ^ (-γ)) •
        compLpOfBound hf hp₁ hf₀ hr hMc.le
          (u (clampIcc ht₀ σ)) (hu_mc _ (clampIcc ht₀ σ).2)
          (wLp₀ (clampIcc ht₀ σ)) (hwLp₀_ae _ (clampIcc ht₀ σ).2)
      rw [← hδ₁_T]
      refine exists_lp_step_of_solution hn hf hp₁ hf₀ hg hp₂ hg₀ hr rfl hMc hγ ht₀ ht₀T
        hδ₁ (by linarith [min_le_right (t₀ + δ) T]) hp_r_top
        (fun τ hτ ↦ (smallStepOfBound_le_bounds hf.1 hg.1 hγ hMc hτ.1
          (hτ.2.trans (hδ₁_δ.trans hδ_step))).1)
        (fun τ hτ ↦ (smallStepOfBound_le_bounds hf.1 hg.1 hγ hMc hτ.1
          (hτ.2.trans (hδ₁_δ.trans hδ_step))).2)
        hu_sol hu_mc_all hwLp₀_cont hwLp₀_ae
        ((continuous_heisenbergHeatSemigroupZeroAtInfty n hn (u t₀)).continuousOn.add
          (continuousOn_heatDuhamel hn
            (continuousOn_historyMemoryTerm hf hp₁ hf₀ hγ ht₀ hδ₁.le
              (hu_sol.1.mono (Icc_subset_Icc_right ht₀T)))))
        ((continuous_heisenbergHeatSemigroupLp hn hp_r_top (wLp₀ t₀)).continuousOn.add
          (continuousOn_lpDuhamel hn hp_r_top hδ₁ hfHist_cont))
        (fun τ hτ ↦ (norm_add_le _ _).trans (add_le_add
          ((norm_heisenbergHeatSemigroupZeroAtInfty_le n hn τ (u t₀)).trans (hub t₀ ⟨ht₀, ht₀T⟩))
          ((intervalIntegral.norm_integral_le_of_norm_le hτ.1 (Eventually.of_forall fun r₀ hr₀ ↦
            (norm_heisenbergHeatSemigroupZeroAtInfty_le n hn (τ - r₀) _).trans
              ((norm_historyMemoryTerm_le hf hp₁ hf₀ hγ ht₀ ht₀T hr₀.1.le
                ((hr₀.2.trans hτ.2).trans (hδ₁_δ.trans hδ_one)) hR
                fun s hs ↦ hub s ⟨hs.1, hs.2.trans ht₀T⟩).trans
                (by change _ ≤ C_hist; dsimp [C_hist]; linarith)))
            intervalIntegrable_const).trans
            (by simpa using (mul_le_mul_of_nonneg_right
              (hτ.2.trans hδ₁_δ) hChist.le).trans hδ_hist))))
        (fun τ hτ ↦ by
          have h1 := ae_eq_heisenbergHeatSemigroupLp hn τ (u t₀) (wLp₀ t₀) (hwLp₀_ae t₀ ⟨ht₀,
            le_rfl⟩)
          have h2 := ae_eq_lpDuhamel hn hr hp_r_top hτ.1 hτ.2
            (continuousOn_historyMemoryTerm hf hp₁ hf₀ hγ ht₀ hδ₁.le
              (hu_sol.1.mono (Icc_subset_Icc_right ht₀T))) hfHist_cont (hhist_ae τ hτ)
          filter_upwards [h1, h2,
            Lp.coeFn_add (SLp n hn r τ (wLp₀ t₀)) (∫ s in (0 : ℝ)..τ,
              SLp n hn r (τ - s) (fHistLp s))]
            with η h1η h2η hadd
          change (S₀ n hn τ (u t₀) + _) η =
            ((SLp n hn r τ (wLp₀ t₀) + _ : LpH n r) : HeisenbergGroupN n → ℝ) η
          rw [add_apply, h1η, h2η, hadd, Pi.add_apply])
        (fun τ hτ ↦ by
          have hd := duhamelOperator_add_eq hn hf hp₁ hf₀ hg hp₂ hg₀ hγ ht₀ hτ.1 u₀
            ⟨hu_sol.1.mono (Icc_subset_Icc_right ht₀T),
              fun s hs ↦ hu_sol.2 s ⟨hs.1, hs.2.trans ht₀T⟩⟩
            (hu_sol.1.comp (continuous_const.add continuous_id).continuousOn
              fun ρ (hρ : ρ ∈ Icc 0 τ) ↦ by
                change t₀ + ρ ∈ Icc 0 T
                exact ⟨by linarith [hρ.1, ht₀],
                  by linarith [hρ.2, hτ.2, hδ₁_T, min_le_right (t₀ + δ) T]⟩)
            (hu_sol.1.mono (Icc_subset_Icc_right
              (by linarith [hτ.2, hδ₁_T, min_le_right (t₀ + δ) T])))
            (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
          dsimp only [u] at hd ⊢
          rw [hu_sol.2 (t₀ + τ) ⟨by linarith [hτ.1, ht₀],
            by linarith [hτ.2, hδ₁_T, min_le_right (t₀ + δ) T]⟩]
          exact hd)
  let D : Set ℝ := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Tmax}
  let uLp : ℝ → LpH n r := fun t ↦
    if h : 0 ≤ t ∧ ENNReal.ofReal t < Tmax then
      have hT₁ := (exists_strict_sup_time hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ h.1 h.2).choose_spec
      (hex_Icc (h.1.trans_lt hT₁.1) hT₁.2).choose t
    else 0
  have huLp_ae : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax →
      (u t : HeisenbergGroupN n → ℝ) =ᵐ[volume] uLp t := fun t ht htmax ↦ by
    simp only [uLp, ht, htmax, and_self, ↓reduceDIte]
    have hT₁ := (exists_strict_sup_time hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ ht htmax).choose_spec
    exact (hex_Icc (ht.trans_lt hT₁.1) hT₁.2).choose_spec.2 t ⟨ht, hT₁.1.le⟩
  have huLp_cont : ContinuousOn uLp D := by
    intro t₀ ht₀
    obtain ⟨T₁, ht₀T₁, hT₁max⟩ := exists_strict_sup_time hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ ht₀.1 ht₀.2
    obtain ⟨wLp₁, hwLp₁_cont, hwLp₁_ae⟩ := hex_Icc (ht₀.1.trans_lt ht₀T₁) hT₁max
    have heq : EqOn uLp wLp₁ (Icc 0 T₁) := fun s hs ↦ Lp.ext
      ((huLp_ae s hs.1 ((ENNReal.ofReal_le_ofReal hs.2).trans_lt hT₁max)).symm.trans
        (hwLp₁_ae s hs))
    exact (((hwLp₁_cont.congr heq).mono
      (fun (_ : ℝ) (ht : _ ∈ D ∩ Iio T₁) ↦ (⟨ht.1.1, ht.2.le⟩ : _ ∈ Icc 0 T₁))).continuousWithinAt
      ⟨ht₀, ht₀T₁⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (Iio_mem_nhds ht₀T₁))
  exact ⟨fun t ht htmax ↦ (Lp.memLp (uLp t)).ae_eq (huLp_ae t ht htmax).symm,
    uLp, huLp_cont, huLp_ae⟩

/-- **Theorem 1.2 & Remark 1.1(c) (General local well-posedness)**: for any
$u_0 \in C_0(\mathbf{H}_n, \mathbb{R})$ and power-Lipschitz nonlinearities $f, g$ with
$f(0) = g(0) = 0$, there exists a maximal existence time $T_{\max} > 0$ and a unique maximal
generalized mild solution $u \in C([0, T_{\max}), C_0(\mathbf{H}_n, \mathbb{R}))$, satisfying the
finite-time blow-up alternative, strict positivity for nontrivial nonnegative initial data, and
persistence of $L^r(\mathbf{H}_n)$ regularity (`FK22072025.tex`, Theorem 1.2 & Remark 1.1(c)). -/
theorem general_local_existence_theorem (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    {γ : ℝ} (hγ : γ < 1) (u₀ : C₀(HeisenbergGroupN n, ℝ)) :
    let Tmax := maximalExistenceTime hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀
    let u := maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀
    0 < Tmax ∧
    ContinuousOn u {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Tmax} ∧
    (∀ T > 0, ENNReal.ofReal T < Tmax →
      IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T u) ∧
    (∀ T > 0, ENNReal.ofReal T < Tmax → ∀ v : ℝ → C₀(HeisenbergGroupN n, ℝ),
      IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T v → EqOn v u (Icc 0 T)) ∧
    ((Tmax = ⊤ ∧ ∀ T > 0, IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T u) ∨
      (Tmax < ⊤ ∧
        Tendsto (fun t : ℝ ↦ sSup ((fun s : ℝ ↦ ‖u s‖) '' Ioo 0 t))
          (𝓝[<] Tmax.toReal) atTop ∧
        liminf (fun t : ℝ ↦ ENNReal.ofReal (sSup ((fun s : ℝ ↦ ‖u s‖) '' Ioo 0 t)))
          (𝓝[<] Tmax.toReal) = ⊤)) ∧
    ((∀ η, 0 ≤ u₀ η) → (∃ η₀, u₀ η₀ ≠ 0) →
      (∀ a, 0 ≤ a → 0 ≤ f a) → (∀ a, 0 ≤ a → 0 ≤ g a) →
      ∀ t : ℝ, 0 < t → ENNReal.ofReal t < Tmax → ∀ η : HeisenbergGroupN n, 0 < u t η) ∧
    (∀ (r : ℝ) (hr : 1 ≤ r), MemLp (u₀ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal r) volume →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax →
        MemLp (u t : HeisenbergGroupN n → ℝ) (ENNReal.ofReal r) volume) ∧
      ∃ uLp : ℝ → Lp ℝ (ENNReal.ofReal r) (volume : Measure (HeisenbergGroupN n)),
        (let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
         ContinuousOn uLp
           {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Tmax}) ∧
        ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax →
          (u t : HeisenbergGroupN n → ℝ) =ᵐ[volume] uLp t) :=
  ⟨maximalExistenceTime_pos hn hf hp₁ hf₀ hg hp₂ hg₀ hγ u₀,
   continuousOn_maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ hγ u₀,
   fun _ hT hTmax ↦ isGeneralMildSolutionOn_maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀
     hγ hT u₀ hTmax,
   fun _ hT hTmax _ hv ↦ (eqOn_maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀
     hγ hT u₀ hTmax hv).symm,
   blowup_alternative_maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ hγ u₀,
   fun hu₀_nn hu₀_ne hf_nn hg_nn _ ht htmax η ↦
     pos_maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ hγ hu₀_nn hu₀_ne hf_nn hg_nn
       ht htmax η,
   fun _ hr hu₀_lp ↦
     memLp_and_continuousOn_lp_maximalGeneralMildSolution hn hf hp₁ hf₀ hg hp₂ hg₀ hγ hr hu₀_lp⟩

/-- **Theorem 1.2 (Local existence and uniqueness)**: pure-power specialization
of `general_local_existence_theorem` for `signedPower p₁` and `signedPower p₂`
(`FK22072025.tex`, Theorem 1.2, lines 190–201). -/
theorem local_existence_theorem (hn : 1 ≤ n) {p₁ p₂ γ : ℝ}
    (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hγ : γ < 1) (u₀ : C₀(HeisenbergGroupN n, ℝ)) :
    let Tmax := maximalExistenceTime hn
      (isPowerLipschitz_signedPower hp₁) hp₁ (signedPower_zero p₁)
      (isPowerLipschitz_signedPower hp₂) hp₂ (signedPower_zero p₂) γ u₀
    let u := maximalMildSolution hn hp₁ hp₂ γ u₀
    0 < Tmax ∧
    ContinuousOn u {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Tmax} ∧
    (∀ T > 0, ENNReal.ofReal T < Tmax → IsMildSolutionOn hn hp₁ hp₂ γ u₀ T u) ∧
    (∀ T > 0, ENNReal.ofReal T < Tmax → ∀ v : ℝ → C₀(HeisenbergGroupN n, ℝ),
      IsMildSolutionOn hn hp₁ hp₂ γ u₀ T v → EqOn v u (Icc 0 T)) ∧
    ((Tmax = ⊤ ∧ IsGlobalMildSolution hn hp₁ hp₂ γ u₀ u) ∨
      (Tmax < ⊤ ∧
        Tendsto (fun t : ℝ ↦ sSup ((fun s : ℝ ↦ ‖u s‖) '' Ioo 0 t))
          (𝓝[<] Tmax.toReal) atTop ∧
        liminf (fun t : ℝ ↦ ENNReal.ofReal (sSup ((fun s : ℝ ↦ ‖u s‖) '' Ioo 0 t)))
          (𝓝[<] Tmax.toReal) = ⊤)) ∧
    ((∀ η, 0 ≤ u₀ η) → (∃ η₀, u₀ η₀ ≠ 0) →
      ∀ t : ℝ, 0 < t → ENNReal.ofReal t < Tmax → ∀ η : HeisenbergGroupN n, 0 < u t η) ∧
    (∀ (r : ℝ) (hr : 1 ≤ r), MemLp (u₀ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal r) volume →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax →
        MemLp (u t : HeisenbergGroupN n → ℝ) (ENNReal.ofReal r) volume) ∧
      ∃ uLp : ℝ → Lp ℝ (ENNReal.ofReal r) (volume : Measure (HeisenbergGroupN n)),
        (let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
         ContinuousOn uLp
           {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Tmax}) ∧
        ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax →
          (u t : HeisenbergGroupN n → ℝ) =ᵐ[volume] uLp t) := by
  have hg := general_local_existence_theorem hn
    (isPowerLipschitz_signedPower hp₁) hp₁ (signedPower_zero p₁)
    (isPowerLipschitz_signedPower hp₂) hp₂ (signedPower_zero p₂) hγ u₀
  exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1,
    hg.2.2.2.2.1.elim
      (fun ⟨hTmax, hglob⟩ ↦ Or.inl ⟨hTmax, ⟨hg.2.1.mono fun t (ht : 0 ≤ t) ↦
        ⟨ht, by rw [hTmax]; exact ENNReal.ofReal_lt_top⟩, hglob⟩⟩)
      Or.inr,
    fun hu₀_nn hu₀_ne t ht htmax η ↦ hg.2.2.2.2.2.1 hu₀_nn hu₀_ne
      (fun _ ha ↦ signedPower_of_nonneg (zero_lt_one.trans hp₁) ha ▸ Real.rpow_nonneg ha _)
      (fun _ ha ↦ signedPower_of_nonneg (zero_lt_one.trans hp₂) ha ▸ Real.rpow_nonneg ha _)
      t ht htmax η,
    hg.2.2.2.2.2.2⟩

end MaximalSolutionAndPersistence

end Papers.arxiv_2507_16411
