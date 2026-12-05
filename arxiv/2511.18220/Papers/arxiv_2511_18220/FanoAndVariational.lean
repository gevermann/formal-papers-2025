module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Prystawski, Dilip Arumugam, Noah D.
   Goodman, "Lossy communication constrains iterated learning", arXiv:2511.18220 (v1),
   https://arxiv.org/abs/2511.18220. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18220.Preliminaries

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Data-Processing Inequalities, Fano's Inequalities, and Variational Blahut–Arimoto Updates

Markov-chain data-processing inequalities (Facts 1 and 2), uniform and non-uniform Fano's
inequalities and conditional Fano's inequalities with explicit errata counterexamples (Facts 3
and 4), and Donsker–Varadhan / Gibbs variational principles for the Blahut–Arimoto algorithm from
Appendix A of Prystawski, Arumugam, and Goodman, *"Lossy communication constrains iterated
learning"* (`arXiv:2511.18220v1`), formalized under standard Lean axioms.

## Main declarations

- **Markov chains and numbered Facts 1–4**: `condMutualInfoRV_eq_zero_of_condIndepFun`,
  `data_processing_inequality_emutualInfoBitsRV` (Fact 1),
  `data_processing_inequality_four_rv_emutualInfoBitsRV` (Fact 2),
  `econdMutualInfoBitsRV_four_rv_le`, `condMutualInfoBitsRV_four_rv_le`,
  `fano_inequality_uniform`, `maxMarginalProb`, `exists_counterexample_fano_pmax_le_typo`,
  `fano_inequality_pmax` (Fact 3), `exists_counterexample_cond_fano_without_indep`,
  `cond_fano_inequality_general`, `cond_fano_inequality_of_indep` (Fact 4).
- **Donsker–Varadhan, Gibbs variational principle, and Blahut–Arimoto**:
  `klDiv_eq_donskerVaradhan`, `klDivBits_eq_donskerVaradhan_base_two`,
  `exists_donskerVaradhan_base_two_exp_base_e_diverges`,
  `gibbs_variational_channel_update_nat`, `gibbs_variational_channel_update_bits`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Function ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2511_18220

private lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma log_two_ne_zero' : Real.log 2 ≠ 0 := log_two_pos'.ne'

private lemma ofReal_log_two_ne_zero' : ENNReal.ofReal (Real.log 2) ≠ 0 :=
  (ENNReal.ofReal_pos.mpr log_two_pos').ne'

private lemma ofReal_log_two_ne_top' : ENNReal.ofReal (Real.log 2) ≠ ∞ :=
  ENNReal.ofReal_ne_top

/-! ### 3. Markov Chains and Numbered Facts 1–4 (`appendices.tex:22-55`) -/

section MarkovChainsAndFacts

/-- **Conditional independence implies zero conditional mutual information** on general standard
Borel spaces: if $X \perp_P Z \mid Y$, then $I_P(X; Z \mid Y) = 0$. -/
theorem condMutualInfoRV_eq_zero_of_condIndepFun {Ω α β γ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hind : X ⟂ᵢ[Y, hY; P] Z) :
    InformationTheory.condMutualInfoRV X Z Y P = 0 := by
  have hmap :=
    (ProbabilityTheory.condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib
      hX hZ hY).1 hind
  let ρ := P.map fun ω ↦ (Y ω, (X ω, Z ω))
  have hfst : ρ.fst = P.map Y := Measure.fst_map_prodMk hY (hX.prodMk hZ)
  have hcomp : ρ = ρ.fst ⊗ₘ (condDistrib X Y P ×ₖ condDistrib Z Y P) := by
    rw [hfst, Measure.compProd_eq_comp_prod]; exact hmap
  have hae := eq_condKernel_of_measure_eq_compProd (condDistrib X Y P ×ₖ condDistrib Z Y P) hcomp
  rw [InformationTheory.condMutualInfoRV_def]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hae] with y hy
  rw [← hy, ProbabilityTheory.Kernel.prod_apply, InformationTheory.mutualInfo_prod, Pi.zero_apply]

theorem econdMutualInfoBitsRV_eq_zero_of_condIndepFun {Ω α β γ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hind : X ⟂ᵢ[Y, hY; P] Z) :
    econdMutualInfoBitsRV X Z Y P = 0 := by
  rw [econdMutualInfoBitsRV_def, condMutualInfoRV_eq_zero_of_condIndepFun hX hY hZ hind,
    ENNReal.zero_div]

theorem condMutualInfoBitsRV_eq_zero_of_condIndepFun {Ω α β γ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hind : X ⟂ᵢ[Y, hY; P] Z) :
    condMutualInfoBitsRV X Z Y P = 0 := by
  rw [condMutualInfoBitsRV_def, condMutualInfoRV_eq_zero_of_condIndepFun hX hY hZ hind,
    ENNReal.toReal_zero, zero_div]

/-- **Fact 1 (Data-Processing Inequality, `fact:dpi`, `appendices.tex:22-25`)**, extended form:
for any Markov chain $X - Y - Z$, $\mathbb{I}_2(X; Z) \le \mathbb{I}_2(X; Y)$. -/
theorem data_processing_inequality_emutualInfoBitsRV {Ω α β γ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hmarkov : X ⟂ᵢ[Y, hY; P] Z) :
    emutualInfoBitsRV X Z P ≤ emutualInfoBitsRV X Y P := by
  have hproj : emutualInfoBitsRV X Z P ≤ emutualInfoBitsRV X (fun ω ↦ (Y ω, Z ω)) P := by
    rw [emutualInfoBitsRV_def, emutualInfoBitsRV_def]; gcongr
    rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def]
    have hmap : (P.map fun ω ↦ (X ω, Z ω)) =
        (P.map fun ω ↦ (X ω, (Y ω, Z ω))).map (Prod.map id Prod.snd) := by
      rw [Measure.map_map (measurable_id.prodMap measurable_snd)
        (hX.prodMk (hY.prodMk hZ))]
      rfl
    rw [hmap]
    exact InformationTheory.mutualInfo_map_prodMap_le _ measurable_id measurable_snd
  rw [emutualInfoBitsRV_prod_right_eq_add' hX.aemeasurable hY.aemeasurable hZ.aemeasurable,
    econdMutualInfoBitsRV_eq_zero_of_condIndepFun hX hY hZ hmarkov, add_zero] at hproj
  exact hproj

/-- **Fact 1 (Data-Processing Inequality, `fact:dpi`, `appendices.tex:22-25`)**, real-valued form:
for any Markov chain $X - Y - Z$ with $\mathbb{I}(X; Y) < \infty$,
$\mathbb{I}_2(X; Z) \le \mathbb{I}_2(X; Y)$. -/
theorem data_processing_inequality_mutualInfoBitsRV {Ω α β γ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hmarkov : X ⟂ᵢ[Y, hY; P] Z)
    (hfin : InformationTheory.mutualInfoRV X Y P ≠ ∞) :
    mutualInfoBitsRV X Z P ≤ mutualInfoBitsRV X Y P := by
  have hle := data_processing_inequality_emutualInfoBitsRV hX hY hZ hmarkov
  have hfin_bits : emutualInfoBitsRV X Y P ≠ ∞ :=
    ENNReal.div_ne_top hfin ofReal_log_two_ne_zero'
  rw [← toReal_emutualInfoBitsRV, ← toReal_emutualInfoBitsRV]
  exact ENNReal.toReal_mono hfin_bits hle

/-- Conditional Data-Processing Inequality on standard Borel spaces: if $X - Y - Z$ forms a
conditional Markov chain given $W$ (i.e., $X \perp_P Z \mid (Y, W)$), then
$\mathbb{I}_2(X; Z \mid W) \le \mathbb{I}_2(X; Y \mid W)$. -/
theorem econdMutualInfoBitsRV_le_of_condIndepFun {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    [MeasurableSpace δ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {W : Ω → δ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (hW : Measurable W)
    (hmarkov : X ⟂ᵢ[(fun ω ↦ (Y ω, W ω)), hY.prodMk hW; P] Z) :
    econdMutualInfoBitsRV X Z W P ≤ econdMutualInfoBitsRV X Y W P := by
  have hproj : econdMutualInfoBitsRV X Z W P ≤
      econdMutualInfoBitsRV X (fun ω ↦ (Y ω, Z ω)) W P := by
    rw [econdMutualInfoBitsRV_def, econdMutualInfoBitsRV_def]; gcongr
    have hcomp : Z = fun ω ↦ ((Y ω, Z ω), W ω).1.2 := rfl
    rw [hcomp]
    exact InformationTheory.condMutualInfoRV_comp_right_le hX.aemeasurable
      (hY.prodMk hZ).aemeasurable hW.aemeasurable (measurable_snd.comp measurable_fst)
  rw [econdMutualInfoBitsRV_prod_right_eq_add hX.aemeasurable hY.aemeasurable
      hZ.aemeasurable hW.aemeasurable,
    econdMutualInfoBitsRV_eq_zero_of_condIndepFun hX (hY.prodMk hW) hZ hmarkov,
    add_zero] at hproj
  exact hproj

/-- Real-valued conditional Data-Processing Inequality under finiteness. -/
theorem condMutualInfoBitsRV_le_of_condIndepFun {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    [MeasurableSpace δ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {W : Ω → δ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (hW : Measurable W)
    (hmarkov : X ⟂ᵢ[(fun ω ↦ (Y ω, W ω)), hY.prodMk hW; P] Z)
    (hfin : InformationTheory.condMutualInfoRV X Y W P ≠ ∞) :
    condMutualInfoBitsRV X Z W P ≤ condMutualInfoBitsRV X Y W P := by
  have hle := econdMutualInfoBitsRV_le_of_condIndepFun hX hY hZ hW hmarkov
  have hfin_bits : econdMutualInfoBitsRV X Y W P ≠ ∞ :=
    ENNReal.div_ne_top hfin ofReal_log_two_ne_zero'
  rw [← toReal_econdMutualInfoBitsRV, ← toReal_econdMutualInfoBitsRV]
  exact ENNReal.toReal_mono hfin_bits hle

/-- **Fact 2 (Data-Processing Inequality on Four Random Variables, `fact:dpi_4rv`,
`appendices.tex:27-33`)**, extended form: for any Markov chain $U - X - Y - Z$
(modeled via $U \perp (Y, Z) \mid X$ and $X \perp Z \mid Y$),
$\mathbb{I}_2(U; Z) \le \mathbb{I}_2(U, X; Y, Z) = \mathbb{I}_2(X; Y)$. -/
theorem data_processing_inequality_four_rv_emutualInfoBitsRV {Ω α β γ δ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
    {U : Ω → α} {X : Ω → β} {Y : Ω → γ} {Z : Ω → δ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hm_UX_YZ : U ⟂ᵢ[X, hX; P] (fun ω ↦ (Y ω, Z ω)))
    (hm_XY_Z : X ⟂ᵢ[Y, hY; P] Z) :
    emutualInfoBitsRV U Z P ≤ emutualInfoBitsRV (fun ω ↦ (U ω, X ω)) (fun ω ↦ (Y ω, Z ω)) P ∧
      emutualInfoBitsRV (fun ω ↦ (U ω, X ω)) (fun ω ↦ (Y ω, Z ω)) P =
        emutualInfoBitsRV X Y P := by
  have h1 : emutualInfoBitsRV U Z P ≤
      emutualInfoBitsRV (fun ω ↦ (U ω, X ω)) (fun ω ↦ (Y ω, Z ω)) P := by
    rw [emutualInfoBitsRV_def, emutualInfoBitsRV_def]; gcongr
    rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def]
    have hmap : (P.map fun ω ↦ (U ω, Z ω)) =
        (P.map fun ω ↦ ((U ω, X ω), (Y ω, Z ω))).map (Prod.map Prod.fst Prod.snd) := by
      rw [Measure.map_map (measurable_fst.prodMap measurable_snd)
        ((hU.prodMk hX).prodMk (hY.prodMk hZ))]
      rfl
    rw [hmap]
    exact InformationTheory.mutualInfo_map_prodMap_le _ measurable_fst measurable_snd
  have h2 : emutualInfoBitsRV (fun ω ↦ (U ω, X ω)) (fun ω ↦ (Y ω, Z ω)) P =
      emutualInfoBitsRV X Y P := by
    rw [emutualInfoBitsRV_comm (hU.prodMk hX).aemeasurable (hY.prodMk hZ).aemeasurable,
      emutualInfoBitsRV_prod_right_eq_add (hY.prodMk hZ).aemeasurable
        hU.aemeasurable hX.aemeasurable,
      emutualInfoBitsRV_comm (hY.prodMk hZ).aemeasurable hX.aemeasurable,
      econdMutualInfoBitsRV_comm (hY.prodMk hZ).aemeasurable
        hU.aemeasurable hX.aemeasurable,
      econdMutualInfoBitsRV_eq_zero_of_condIndepFun hU hX (hY.prodMk hZ) hm_UX_YZ,
      add_zero,
      emutualInfoBitsRV_prod_right_eq_add' hX.aemeasurable hY.aemeasurable hZ.aemeasurable,
      econdMutualInfoBitsRV_eq_zero_of_condIndepFun hX hY hZ hm_XY_Z, add_zero]
  exact ⟨h1, h2⟩

/-- **Fact 2 (Data-Processing Inequality on Four Random Variables, `fact:dpi_4rv`,
`appendices.tex:27-33`)**, real-valued form: for any Markov chain $U - X - Y - Z$ with
$\mathbb{I}(X; Y) < \infty$, $\mathbb{I}_2(U; Z) \le \mathbb{I}_2(X; Y)$. -/
theorem data_processing_inequality_four_rv_mutualInfoBitsRV {Ω α β γ δ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
    {U : Ω → α} {X : Ω → β} {Y : Ω → γ} {Z : Ω → δ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hm_UX_YZ : U ⟂ᵢ[X, hX; P] (fun ω ↦ (Y ω, Z ω)))
    (hm_XY_Z : X ⟂ᵢ[Y, hY; P] Z)
    (hfin : InformationTheory.mutualInfoRV X Y P ≠ ∞) :
    mutualInfoBitsRV U Z P ≤ mutualInfoBitsRV X Y P := by
  obtain ⟨h1, h2⟩ := data_processing_inequality_four_rv_emutualInfoBitsRV
    hU hX hY hZ hm_UX_YZ hm_XY_Z
  have hle : emutualInfoBitsRV U Z P ≤ emutualInfoBitsRV X Y P := h1.trans_eq h2
  have hfin_bits : emutualInfoBitsRV X Y P ≠ ∞ :=
    ENNReal.div_ne_top hfin ofReal_log_two_ne_zero'
  rw [← toReal_emutualInfoBitsRV, ← toReal_emutualInfoBitsRV]
  exact ENNReal.toReal_mono hfin_bits hle

/-- Conditional four-variable Data-Processing Inequality on standard Borel spaces: if
$U - X - Y - Z$ forms a conditional Markov chain given $W$ (modeled via
$U \perp (Y, Z) \mid (X, W)$ and $X \perp Z \mid (Y, W)$), then
$\mathbb{I}_2(U; Z \mid W) \le \mathbb{I}_2(X; Y \mid W)$. -/
theorem econdMutualInfoBitsRV_four_rv_le {Ω α β γ δ ε : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
    [MeasurableSpace ε]
    {U : Ω → α} {X : Ω → β} {Y : Ω → γ} {Z : Ω → δ} {W : Ω → ε} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hU : Measurable U) (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hW : Measurable W)
    (hm_UX_YZ : U ⟂ᵢ[(fun ω ↦ (X ω, W ω)), hX.prodMk hW; P] (fun ω ↦ (Y ω, Z ω)))
    (hm_XY_Z : X ⟂ᵢ[(fun ω ↦ (Y ω, W ω)), hY.prodMk hW; P] Z) :
    econdMutualInfoBitsRV U Z W P ≤ econdMutualInfoBitsRV X Y W P := by
  have h1 : econdMutualInfoBitsRV U Z W P ≤
      econdMutualInfoBitsRV (fun ω ↦ (U ω, X ω)) (fun ω ↦ (Y ω, Z ω)) W P := by
    have hstep1 : econdMutualInfoBitsRV U Z W P ≤
        econdMutualInfoBitsRV U (fun ω ↦ (Y ω, Z ω)) W P := by
      rw [econdMutualInfoBitsRV_def, econdMutualInfoBitsRV_def]; gcongr
      have hcomp : Z = fun ω ↦ ((Y ω, Z ω), W ω).1.2 := rfl
      rw [hcomp]
      exact InformationTheory.condMutualInfoRV_comp_right_le hU.aemeasurable
        (hY.prodMk hZ).aemeasurable hW.aemeasurable (measurable_snd.comp measurable_fst)
    have hstep2 : econdMutualInfoBitsRV U (fun ω ↦ (Y ω, Z ω)) W P ≤
        econdMutualInfoBitsRV (fun ω ↦ (U ω, X ω)) (fun ω ↦ (Y ω, Z ω)) W P := by
      rw [econdMutualInfoBitsRV_comm hU.aemeasurable (hY.prodMk hZ).aemeasurable hW.aemeasurable,
        econdMutualInfoBitsRV_comm (hU.prodMk hX).aemeasurable (hY.prodMk hZ).aemeasurable
          hW.aemeasurable,
        econdMutualInfoBitsRV_prod_right_eq_add (hY.prodMk hZ).aemeasurable
          hU.aemeasurable hX.aemeasurable hW.aemeasurable]
      exact le_self_add
    exact hstep1.trans hstep2
  have hswapUX : econdMutualInfoBitsRV (fun ω ↦ (Y ω, Z ω)) (fun ω ↦ (U ω, X ω)) W P =
      econdMutualInfoBitsRV (fun ω ↦ (Y ω, Z ω)) (fun ω ↦ (X ω, U ω)) W P := by
    rw [econdMutualInfoBitsRV_def, econdMutualInfoBitsRV_def]; congr 1
    refine le_antisymm ?_ ?_
    · exact InformationTheory.condMutualInfoRV_comp_right_le (hY.prodMk hZ).aemeasurable
        (hX.prodMk hU).aemeasurable hW.aemeasurable (measurable_swap.comp measurable_fst)
    · exact InformationTheory.condMutualInfoRV_comp_right_le (hY.prodMk hZ).aemeasurable
        (hU.prodMk hX).aemeasurable hW.aemeasurable (measurable_swap.comp measurable_fst)
  have h2 : econdMutualInfoBitsRV (fun ω ↦ (U ω, X ω)) (fun ω ↦ (Y ω, Z ω)) W P =
      econdMutualInfoBitsRV X Y W P := by
    rw [econdMutualInfoBitsRV_comm (hU.prodMk hX).aemeasurable (hY.prodMk hZ).aemeasurable
        hW.aemeasurable,
      hswapUX,
      econdMutualInfoBitsRV_prod_right_eq_add (hY.prodMk hZ).aemeasurable
        hX.aemeasurable hU.aemeasurable hW.aemeasurable,
      econdMutualInfoBitsRV_comm (hY.prodMk hZ).aemeasurable hX.aemeasurable hW.aemeasurable,
      econdMutualInfoBitsRV_comm (hY.prodMk hZ).aemeasurable
        hU.aemeasurable (hX.prodMk hW).aemeasurable,
      econdMutualInfoBitsRV_eq_zero_of_condIndepFun hU (hX.prodMk hW) (hY.prodMk hZ) hm_UX_YZ,
      add_zero,
      econdMutualInfoBitsRV_prod_right_eq_add hX.aemeasurable hY.aemeasurable
        hZ.aemeasurable hW.aemeasurable,
      econdMutualInfoBitsRV_eq_zero_of_condIndepFun hX (hY.prodMk hW) hZ hm_XY_Z, add_zero]
  exact h1.trans_eq h2

/-- Real-valued conditional four-variable Data-Processing Inequality under finiteness. -/
theorem condMutualInfoBitsRV_four_rv_le {Ω α β γ δ ε : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
    [MeasurableSpace ε]
    {U : Ω → α} {X : Ω → β} {Y : Ω → γ} {Z : Ω → δ} {W : Ω → ε} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hU : Measurable U) (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hW : Measurable W)
    (hm_UX_YZ : U ⟂ᵢ[(fun ω ↦ (X ω, W ω)), hX.prodMk hW; P] (fun ω ↦ (Y ω, Z ω)))
    (hm_XY_Z : X ⟂ᵢ[(fun ω ↦ (Y ω, W ω)), hY.prodMk hW; P] Z)
    (hfin : InformationTheory.condMutualInfoRV X Y W P ≠ ∞) :
    condMutualInfoBitsRV U Z W P ≤ condMutualInfoBitsRV X Y W P := by
  have hle := econdMutualInfoBitsRV_four_rv_le hU hX hY hZ hW hm_UX_YZ hm_XY_Z
  have hfin_bits : econdMutualInfoBitsRV X Y W P ≠ ∞ :=
    ENNReal.div_ne_top hfin ofReal_log_two_ne_zero'
  rw [← toReal_econdMutualInfoBitsRV, ← toReal_econdMutualInfoBitsRV]
  exact ENNReal.toReal_mono hfin_bits hle

private lemma fano_estimator_bound {Ω 𝒱 β : Type*} [MeasurableSpace Ω]
    [Fintype 𝒱] [Nonempty 𝒱] [MeasurableSpace 𝒱] [MeasurableSingletonClass 𝒱]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (hcard : 2 ≤ Fintype.card 𝒱)
    {V : Ω → 𝒱} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hV : AEMeasurable V P) (hY : AEMeasurable Y P)
    (hunif : ∀ v : 𝒱, (P.map V) {v} = (Fintype.card 𝒱 : ℝ≥0∞)⁻¹)
    {gHat : β → 𝒱} (hgHat : Measurable gHat) :
    1 - (mutualInfoBitsRV V Y P + Real.logb 2 2) / Real.logb 2 (Fintype.card 𝒱) ≤
      P.real {ω | V ω ≠ gHat (Y ω)} := by
  have hcard_gt_one : (1 : ℝ) < Fintype.card 𝒱 := by
    have : (2 : ℝ) ≤ Fintype.card 𝒱 := by exact_mod_cast hcard
    linarith
  have hlogb_pos : 0 < Real.logb 2 (Fintype.card 𝒱) := Real.logb_pos (by norm_num) hcard_gt_one
  have hfano_nat := InformationTheory.condEntropyRVReal_le_binEntropy_add_mul_log
    (X := 𝒱) (Y := 𝒱) (U := V) (V := gHat ∘ Y) (gHat := id)
    hcard hV (hgHat.comp_aemeasurable hY) measurable_id
  have hset : {ω | id ((gHat ∘ Y) ω) ≠ V ω} = {ω | V ω ≠ gHat (Y ω)} := by
    ext ω; simp [ne_comm]
  rw [hset] at hfano_nat
  have hmi_eq : (InformationTheory.mutualInfoRV V (gHat ∘ Y) P).toReal =
      Real.log (Fintype.card 𝒱) -
        InformationTheory.condEntropyRVReal V (gHat ∘ Y) P := by
    rw [InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hV
        (hgHat.comp_aemeasurable hY),
      InformationTheory.shannonEntropyRVReal_def,
      (InformationTheory.shannonEntropyReal_eq_log_card_iff (P.map V)).2 hunif]
  have hmi_le : (InformationTheory.mutualInfoRV V (gHat ∘ Y) P).toReal ≤
      (InformationTheory.mutualInfoRV V Y P).toReal := by
    refine ENNReal.toReal_mono (mutualInfoRV_ne_top_of_finite_left (P := P) hV hY) ?_
    rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def]
    have hmap : (P.map fun ω ↦ (V ω, (gHat ∘ Y) ω)) =
        (P.map fun ω ↦ (V ω, Y ω)).map (Prod.map id gHat) := by
      rw [AEMeasurable.map_map_of_aemeasurable
        (measurable_id.prodMap hgHat).aemeasurable (hV.prodMk hY)]
      rfl
    rw [hmap]
    exact InformationTheory.mutualInfo_map_prodMap_le _ measurable_id hgHat
  have hbin_le : Real.binEntropy (P.real {ω | V ω ≠ gHat (Y ω)}) ≤ Real.log 2 :=
    Real.binEntropy_le_log_two
  have hsub_le : Real.log ((Fintype.card 𝒱 : ℝ) - 1) ≤ Real.log (Fintype.card 𝒱) :=
    Real.log_le_log (by linarith) (by linarith)
  have hprod_le : P.real {ω | V ω ≠ gHat (Y ω)} * Real.log ((Fintype.card 𝒱 : ℝ) - 1) ≤
      P.real {ω | V ω ≠ gHat (Y ω)} * Real.log (Fintype.card 𝒱) :=
    mul_le_mul_of_nonneg_left hsub_le measureReal_nonneg
  have hnat_bound : Real.log (Fintype.card 𝒱) -
      P.real {ω | V ω ≠ gHat (Y ω)} * Real.log (Fintype.card 𝒱) ≤
      (InformationTheory.mutualInfoRV V Y P).toReal + Real.log 2 := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hnat_bound log_two_pos'.le
  rw [sub_div, mul_div_assoc, add_div, ← Real.logb, ← Real.logb,
    ← mutualInfoBitsRV_def] at hdiv
  have hdiv2 := div_le_div_of_nonneg_right hdiv hlogb_pos.le
  rw [sub_div, mul_div_cancel_right₀ _ hlogb_pos.ne', div_self hlogb_pos.ne'] at hdiv2
  linarith

/-- **Fact 3(a) (Uniform-Prior Fano's Inequality, `fact:fano`, `appendices.tex:35-40`)**:
for $V \sim \mathrm{Uniform}(\mathcal{V})$ ($2 \le |\mathcal{V}|$) and any Markov chain
$V - X - \widehat{V}$,
$\mathbb{P}(V \neq \widehat{V}) \ge
1 - \frac{\mathbb{I}_2(V; \widehat{V}) + \log_2 2}{\log_2 |\mathcal{V}|}
\ge 1 - \frac{\mathbb{I}_2(V; X) + \log_2 2}{\log_2 |\mathcal{V}|}$. -/
theorem fano_inequality_uniform {Ω 𝒱 α : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Fintype 𝒱] [Nonempty 𝒱] [MeasurableSpace 𝒱] [MeasurableSingletonClass 𝒱]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    (hcard : 2 ≤ Fintype.card 𝒱)
    {V : Ω → 𝒱} {X : Ω → α} {Vhat : Ω → 𝒱} {P : Measure Ω} [IsProbabilityMeasure P]
    (hV : Measurable V) (hX : Measurable X) (hVhat : Measurable Vhat)
    (hunif : ∀ v : 𝒱, (P.map V) {v} = (Fintype.card 𝒱 : ℝ≥0∞)⁻¹)
    (hmarkov : V ⟂ᵢ[X, hX; P] Vhat) :
    1 - (mutualInfoBitsRV V X P + Real.logb 2 2) / Real.logb 2 (Fintype.card 𝒱) ≤
      1 - (mutualInfoBitsRV V Vhat P + Real.logb 2 2) / Real.logb 2 (Fintype.card 𝒱) ∧
    1 - (mutualInfoBitsRV V Vhat P + Real.logb 2 2) / Real.logb 2 (Fintype.card 𝒱) ≤
      P.real {ω | V ω ≠ Vhat ω} := by
  have hcard_gt_one : (1 : ℝ) < Fintype.card 𝒱 := by
    have : (2 : ℝ) ≤ Fintype.card 𝒱 := by exact_mod_cast hcard
    linarith
  have hlogb_pos : 0 < Real.logb 2 (Fintype.card 𝒱) := Real.logb_pos (by norm_num) hcard_gt_one
  have hdpi : mutualInfoBitsRV V Vhat P ≤ mutualInfoBitsRV V X P :=
    data_processing_inequality_mutualInfoBitsRV hV hX hVhat hmarkov
      (mutualInfoRV_ne_top_of_finite_left hV.aemeasurable hX.aemeasurable)
  refine ⟨by gcongr, ?_⟩
  simpa using fano_estimator_bound hcard hV.aemeasurable hVhat.aemeasurable hunif
    (gHat := id) measurable_id

/-- Maximum marginal probability $P_{\max}(V) = \max_{v \in \mathcal{V}} \mathbb{P}(V = v)$. -/
@[expose] def maxMarginalProb {Ω 𝒱 : Type*} [MeasurableSpace Ω] [Fintype 𝒱] [Nonempty 𝒱]
    [MeasurableSpace 𝒱] (V : Ω → 𝒱) (P : Measure Ω) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun v ↦ (P.map V).real {v}

theorem maxMarginalProb_def {Ω 𝒱 : Type*} [MeasurableSpace Ω] [Fintype 𝒱] [Nonempty 𝒱]
    [MeasurableSpace 𝒱] (V : Ω → 𝒱) (P : Measure Ω) :
    maxMarginalProb V P =
      Finset.sup' Finset.univ Finset.univ_nonempty fun v ↦ (P.map V).real {v} := rfl

private lemma le_maxMarginalProb {Ω 𝒱 : Type*} [MeasurableSpace Ω] [Fintype 𝒱] [Nonempty 𝒱]
    [MeasurableSpace 𝒱] (V : Ω → 𝒱) (P : Measure Ω) (v : 𝒱) :
    (P.map V).real {v} ≤ maxMarginalProb V P :=
  Finset.le_sup' (fun u ↦ (P.map V).real {u}) (Finset.mem_univ v)

/-- **Counterexample to the reversed inequality direction in `fact:fano` (`appendices.tex:41`)**:
for $V \sim \mathrm{Uniform}(\mathrm{Fin}\,4)$, constant $X$, and $\widehat{V} \equiv 0$,
$P_{\max} = 1/4$, $\mathbb{I}_2(V; X) = 0$, $\mathbb{P}(V \neq \widehat{V}) = 3/4$, and
$1 - \frac{\mathbb{I}_2(V; X) + \log_2 2}{\log_2(1/P_{\max})} = 1 - \frac{1}{2} = \frac{1}{2} <
\frac{3}{4}$. -/
theorem exists_counterexample_fano_pmax_le_typo :
    ∃ (Ω 𝒱 : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (_ : Fintype 𝒱) (_ : Nonempty 𝒱)
      (_ : MeasurableSpace 𝒱) (_ : MeasurableSingletonClass 𝒱)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (V : Ω → 𝒱) (X : Ω → Unit) (Vhat : Ω → 𝒱)
      (_ : Measurable V) (hX : Measurable X) (_ : Measurable Vhat),
      V ⟂ᵢ[X, hX; P] Vhat ∧
      0 < maxMarginalProb V P ∧ maxMarginalProb V P < 1 ∧
      1 - (mutualInfoBitsRV V X P + Real.logb 2 2) / Real.logb 2 (1 / maxMarginalProb V P) <
        P.real {ω | V ω ≠ Vhat ω} := by
  let P0 : Measure (Fin 4) := (PMF.uniformFintype (Fin 4)).toMeasure
  refine ⟨Fin 4, Fin 4, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, P0, inferInstance, id, fun _ ↦ (), fun _ ↦ (0 : Fin 4),
    measurable_id, measurable_const, measurable_const, ?_, ?_, ?_, ?_⟩
  · exact ProbabilityTheory.condIndepFun_const_right id (0 : Fin 4)
  · have hpmax : maxMarginalProb id P0 = 1 / 4 := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun v _ ↦ ?_
        simp [P0, Measure.real]
      · have h0 := le_maxMarginalProb id P0 (0 : Fin 4)
        have hval : (P0.map id).real {(0 : Fin 4)} = 1 / 4 := by simp [P0, Measure.real]
        linarith
    linarith
  · have hpmax : maxMarginalProb id P0 = 1 / 4 := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun v _ ↦ ?_
        simp [P0, Measure.real]
      · have h0 := le_maxMarginalProb id P0 (0 : Fin 4)
        have hval : (P0.map id).real {(0 : Fin 4)} = 1 / 4 := by simp [P0, Measure.real]
        linarith
    linarith
  · have hpmax : maxMarginalProb id P0 = 1 / 4 := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun v _ ↦ ?_
        simp [P0, Measure.real]
      · have h0 := le_maxMarginalProb id P0 (0 : Fin 4)
        have hval : (P0.map id).real {(0 : Fin 4)} = 1 / 4 := by simp [P0, Measure.real]
        linarith
    have hmi : mutualInfoBitsRV id (fun _ : Fin 4 ↦ ()) P0 = 0 := by
      rw [mutualInfoBitsRV_eq_zero_iff_indepFun aemeasurable_id aemeasurable_const
        (mutualInfoRV_ne_top_of_finite_left aemeasurable_id aemeasurable_const)]
      exact ProbabilityTheory.indepFun_const_right id ()
    have herr : P0.real {ω : Fin 4 | id ω ≠ (fun _ : Fin 4 ↦ (0 : Fin 4)) ω} = 3 / 4 := by
      have hcompl : ({ω : Fin 4 | id ω ≠ (fun _ : Fin 4 ↦ (0 : Fin 4)) ω} : Set (Fin 4)) =
          ({(0 : Fin 4)} : Set (Fin 4))ᶜ := by
        ext x; simp
      rw [hcompl, probReal_compl_eq_one_sub (measurableSet_singleton _)]
      have h0 : P0.real {(0 : Fin 4)} = 1 / 4 := by simp [P0, Measure.real]
      linarith
    rw [hpmax, hmi, herr, Real.logb_self_eq_one (by norm_num)]
    have hlog4 : Real.logb 2 (1 / (1 / 4 : ℝ)) = 2 := by
      norm_num
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
    rw [hlog4]
    norm_num

/-- **Fact 3(b) (Repaired Non-Uniform $P_{\mathrm{max}}$ Fano's Inequality, `fact:fano`,
`appendices.tex:41`)**: for any Markov chain $V - X - \widehat{V}$ with
$0 < P_{\mathrm{max}}(V) < 1$,
$\mathbb{P}(V \neq \widehat{V}) \ge
1 - \frac{\mathbb{I}_2(V; \widehat{V}) + \log_2 2}{\log_2(1/P_{\mathrm{max}})}
\ge 1 - \frac{\mathbb{I}_2(V; X) + \log_2 2}{\log_2(1/P_{\mathrm{max}})}$. -/
theorem fano_inequality_pmax {Ω 𝒱 α : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Fintype 𝒱] [Nonempty 𝒱] [MeasurableSpace 𝒱] [MeasurableSingletonClass 𝒱]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    {V : Ω → 𝒱} {X : Ω → α} {Vhat : Ω → 𝒱} {P : Measure Ω} [IsProbabilityMeasure P]
    (hV : Measurable V) (hX : Measurable X) (hVhat : Measurable Vhat)
    (hmarkov : V ⟂ᵢ[X, hX; P] Vhat)
    (hpmax_pos : 0 < maxMarginalProb V P) (hpmax_lt_one : maxMarginalProb V P < 1) :
    1 - (mutualInfoBitsRV V X P + Real.logb 2 2) / Real.logb 2 (1 / maxMarginalProb V P) ≤
      1 - (mutualInfoBitsRV V Vhat P + Real.logb 2 2) / Real.logb 2 (1 / maxMarginalProb V P) ∧
    1 - (mutualInfoBitsRV V Vhat P + Real.logb 2 2) / Real.logb 2 (1 / maxMarginalProb V P) ≤
      P.real {ω | V ω ≠ Vhat ω} := by
  classical
  have hinv_gt_one : 1 < 1 / maxMarginalProb V P := one_lt_one_div hpmax_pos hpmax_lt_one
  have hlogb_pos : 0 < Real.logb 2 (1 / maxMarginalProb V P) :=
    Real.logb_pos (by norm_num) hinv_gt_one
  have hdpi : mutualInfoBitsRV V Vhat P ≤ mutualInfoBitsRV V X P :=
    data_processing_inequality_mutualInfoBitsRV hV hX hVhat hmarkov
      (mutualInfoRV_ne_top_of_finite_left hV.aemeasurable hX.aemeasurable)
  refine ⟨by gcongr, ?_⟩
  let Q : Measure (𝒱 × 𝒱) := P.map fun ω ↦ (V ω, Vhat ω)
  have hQ_prob : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply (hV.prodMk hVhat) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  let Qprod : Measure (𝒱 × 𝒱) := Q.fst.prod Q.snd
  let eqInd : 𝒱 × 𝒱 → Bool := fun p ↦ decide (p.1 = p.2)
  have heqInd_meas : Measurable eqInd := Measurable.of_discrete
  have hkl_le : InformationTheory.klDiv (Q.map eqInd) (Qprod.map eqInd) ≤
      InformationTheory.mutualInfoRV V Vhat P := by
    rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfo_def]
    exact InformationTheory.klDiv_map_le (μ := Q) (ν := Qprod) heqInd_meas
  let pe : ℝ := P.real {ω | V ω ≠ Vhat ω}
  have hpe_nonneg : 0 ≤ pe := measureReal_nonneg
  have hpe_le_one : pe ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hQ_true : (Q.map eqInd).real {true} = 1 - pe := by
    have hset : eqInd ⁻¹' {true} = {p : 𝒱 × 𝒱 | p.1 = p.2} := by ext ⟨a, b⟩; simp [eqInd]
    rw [Measure.real, Measure.map_apply heqInd_meas (measurableSet_singleton true), hset,
      ← Measure.real]
    have hmap_eq : Q.real {p : 𝒱 × 𝒱 | p.1 = p.2} = P.real {ω | V ω = Vhat ω} := by
      rw [Measure.real, Measure.real,
        Measure.map_apply (hV.prodMk hVhat) MeasurableSet.of_discrete]
      rfl
    have hcompl : ({ω | V ω = Vhat ω} : Set Ω) = ({ω | V ω ≠ Vhat ω} : Set Ω)ᶜ := by ext ω; simp
    have hmeas_ne : MeasurableSet {ω | V ω ≠ Vhat ω} :=
      (hV.prodMk hVhat) (MeasurableSet.of_discrete (s := {p : 𝒱 × 𝒱 | p.1 ≠ p.2}))
    rw [hmap_eq, hcompl, probReal_compl_eq_one_sub hmeas_ne]
  have hQ_false : (Q.map eqInd).real {false} = pe := by
    have hset : eqInd ⁻¹' {false} = {p : 𝒱 × 𝒱 | p.1 ≠ p.2} := by ext ⟨a, b⟩; simp [eqInd]
    rw [Measure.real, Measure.map_apply heqInd_meas (measurableSet_singleton false), hset]
    change Q.real {p : 𝒱 × 𝒱 | p.1 ≠ p.2} = P.real {ω | V ω ≠ Vhat ω}
    rw [Measure.real, Measure.real,
      Measure.map_apply (hV.prodMk hVhat) MeasurableSet.of_discrete]
    rfl
  let q : ℝ := (Qprod.map eqInd).real {true}
  have hq_nonneg : 0 ≤ q := measureReal_nonneg
  have hq_false : (Qprod.map eqInd).real {false} = 1 - q := by
    have hcompl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
    rw [hcompl, probReal_compl_eq_one_sub (measurableSet_singleton true)]
  have hq_le_pmax : q ≤ maxMarginalProb V P := by
    have hset : eqInd ⁻¹' {true} = {p : 𝒱 × 𝒱 | p.1 = p.2} := by ext ⟨a, b⟩; simp [eqInd]
    rw [show q = (Qprod.map eqInd).real {true} from rfl, Measure.real,
      Measure.map_apply heqInd_meas (measurableSet_singleton true), hset, ← Measure.real]
    have hunion_diag : {p : 𝒱 × 𝒱 | p.1 = p.2} =
        ⋃ v ∈ (Finset.univ : Finset 𝒱), ({v} ×ˢ {v} : Set (𝒱 × 𝒱)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    have hdisj_diag : Set.PairwiseDisjoint (↑(Finset.univ : Finset 𝒱) : Set 𝒱)
        (fun v : 𝒱 ↦ ({v} ×ˢ {v} : Set (𝒱 × 𝒱))) := fun v₁ _ v₂ _ hne ↦
      Set.disjoint_left.mpr fun ⟨a, b⟩ ⟨h1, _⟩ ⟨h2, _⟩ ↦ hne (h1.symm.trans h2)
    have hdiag : Qprod.real {p : 𝒱 × 𝒱 | p.1 = p.2} =
        ∑ v : 𝒱, Q.fst.real {v} * Q.snd.real {v} := by
      rw [hunion_diag, measureReal_biUnion_finset hdisj_diag fun _ _ ↦ MeasurableSet.of_discrete]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
    rw [hdiag]
    have hfst_eq : Q.fst = P.map V := Measure.fst_map_prodMk hV hVhat
    have hunion_univ : (Set.univ : Set 𝒱) =
        ⋃ v ∈ (Finset.univ : Finset 𝒱), ({v} : Set 𝒱) := by ext v; simp
    have hdisj_univ : Set.PairwiseDisjoint (↑(Finset.univ : Finset 𝒱) : Set 𝒱)
        (fun v : 𝒱 ↦ ({v} : Set 𝒱)) := fun v₁ _ v₂ _ hne ↦
      Set.disjoint_left.mpr fun x h1 h2 ↦ hne (h1.symm.trans h2)
    have hsum_snd : ∑ v : 𝒱, Q.snd.real {v} = 1 := by
      rw [← measureReal_biUnion_finset hdisj_univ fun v _ ↦ measurableSet_singleton v,
        ← hunion_univ, probReal_univ]
    calc ∑ v : 𝒱, Q.fst.real {v} * Q.snd.real {v}
      _ ≤ ∑ v : 𝒱, maxMarginalProb V P * Q.snd.real {v} := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [hfst_eq]
          exact mul_le_mul_of_nonneg_right (le_maxMarginalProb V P v) measureReal_nonneg
      _ = maxMarginalProb V P * ∑ v : 𝒱, Q.snd.real {v} := by rw [← Finset.mul_sum]
      _ = maxMarginalProb V P := by rw [hsum_snd, mul_one]
  by_cases hq0 : q = 0
  · by_cases hpe1 : pe = 1
    · have hnum_pos : 0 < mutualInfoBitsRV V Vhat P + Real.logb 2 2 := by
        rw [Real.logb_self_eq_one (by norm_num)]
        linarith [mutualInfoBitsRV_nonneg V Vhat P]
      have hdiv_pos : 0 < (mutualInfoBitsRV V Vhat P + Real.logb 2 2) /
          Real.logb 2 (1 / maxMarginalProb V P) := div_pos hnum_pos hlogb_pos
      linarith
    · exfalso
      have htrue_pos : 0 < (Q.map eqInd).real {true} := by
        rw [hQ_true]; linarith [show pe < 1 from lt_of_le_of_ne hpe_le_one hpe1]
      have htrue_ne : (Q.map eqInd) {true} ≠ 0 := fun h0 ↦ by
        simp [Measure.real, h0] at htrue_pos
      have hq_meas_zero : (Qprod.map eqInd) {true} = 0 := by
        by_contra hne
        exact hq0.not_gt (ENNReal.toReal_pos hne (measure_ne_top _ _))
      have hnot_ac : ¬ (Q.map eqInd) ≪ (Qprod.map eqInd) := fun hac ↦
        htrue_ne (hac hq_meas_zero)
      rw [InformationTheory.klDiv_of_not_ac hnot_ac, top_le_iff] at hkl_le
      exact mutualInfoRV_ne_top_of_finite_left hV.aemeasurable hVhat.aemeasurable hkl_le
  · have hq_pos : 0 < q := lt_of_le_of_ne hq_nonneg (Ne.symm hq0)
    have h1q_pos : 0 < 1 - q := by linarith
    have hnu_ne : ∀ b : Bool, (Qprod.map eqInd) {b} ≠ 0 := by
      intro b; cases b
      · intro h0; have : (Qprod.map eqInd).real {false} = 0 := by simp [Measure.real, h0]
        linarith
      · intro h0; have : (Qprod.map eqInd).real {true} = 0 := by simp [Measure.real, h0]
        linarith
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hnu_ne, Fintype.sum_bool,
      probReal_univ, probReal_univ, add_sub_cancel_right, hQ_true, hQ_false, hq_false] at hkl_le
    have hterm1 : (1 - pe) * Real.log ((1 - pe) / q) =
        -Real.negMulLog (1 - pe) + (1 - pe) * (-Real.log q) := by
      rcases (sub_nonneg.mpr hpe_le_one).eq_or_lt with h0 | hpos
      · rw [← h0]; simp [Real.negMulLog]
      · rw [Real.log_div hpos.ne' hq_pos.ne', Real.negMulLog]; ring
    have hterm2 : pe * Real.log (pe / (1 - q)) =
        -Real.negMulLog pe + pe * (-Real.log (1 - q)) := by
      rcases hpe_nonneg.eq_or_lt with h0 | hpos
      · rw [← h0]; simp [Real.negMulLog]
      · rw [Real.log_div hpos.ne' h1q_pos.ne', Real.negMulLog]; ring
    have hbin_eq : Real.negMulLog (1 - pe) + Real.negMulLog pe = Real.binEntropy pe := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]
    have hlog_inv_q : Real.log (1 / maxMarginalProb V P) ≤ -Real.log q := by
      rw [← Real.log_inv, one_div]
      exact Real.log_le_log (inv_pos.mpr hpmax_pos) (inv_anti₀ hq_pos hq_le_pmax)
    have hlog_inv_1q : 0 ≤ -Real.log (1 - q) :=
      neg_nonneg.mpr (Real.log_nonpos h1q_pos.le (by linarith))
    have hlower : -Real.log 2 + (1 - pe) * Real.log (1 / maxMarginalProb V P) ≤
        (1 - pe) * Real.log ((1 - pe) / q) + pe * Real.log (pe / (1 - q)) := by
      rw [hterm1, hterm2]
      have h1 : -Real.binEntropy pe ≥ -Real.log 2 := neg_le_neg Real.binEntropy_le_log_two
      have h2 : (1 - pe) * Real.log (1 / maxMarginalProb V P) ≤ (1 - pe) * (-Real.log q) :=
        mul_le_mul_of_nonneg_left hlog_inv_q (sub_nonneg.mpr hpe_le_one)
      have h3 : 0 ≤ pe * (-Real.log (1 - q)) := mul_nonneg hpe_nonneg hlog_inv_1q
      linarith [hbin_eq]
    have hfin := mutualInfoRV_ne_top_of_finite_left (P := P) hV.aemeasurable hVhat.aemeasurable
    have hnat : -Real.log 2 + (1 - pe) * Real.log (1 / maxMarginalProb V P) ≤
        (InformationTheory.mutualInfoRV V Vhat P).toReal :=
      hlower.trans ((ENNReal.ofReal_le_iff_le_toReal hfin).1 hkl_le)
    have hdiv := div_le_div_of_nonneg_right hnat log_two_pos'.le
    rw [add_div, neg_div, div_self log_two_ne_zero', mul_div_assoc, ← Real.logb,
      ← mutualInfoBitsRV_def] at hdiv
    have hmul : (1 - pe) * Real.logb 2 (1 / maxMarginalProb V P) ≤
        mutualInfoBitsRV V Vhat P + 1 := by linarith
    rw [Real.logb_self_eq_one (by norm_num), sub_le_comm]
    exact (le_div_iff₀ hlogb_pos).mpr hmul

/-- **Counterexample showing Fact 4 (`fact:cond_fano`, `appendices.tex:48-55`) requires
$V \perp Z$**: on $\mathcal{V} = \mathcal{Z} = \mathrm{Fin}\,4$ with $V \sim \mathrm{Uniform}$,
$Z = V$, constant $X$, and $\widehat{V} = V$, $\mathbb{P}(V \neq \widehat{V}) = 0 < 1/2$. -/
theorem exists_counterexample_cond_fano_without_indep :
    ∃ (Ω 𝒱 : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (_ : Fintype 𝒱) (_ : Nonempty 𝒱)
      (_ : MeasurableSpace 𝒱) (_ : MeasurableSingletonClass 𝒱)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (V : Ω → 𝒱) (X : Ω → Unit) (Vhat : Ω → 𝒱) (Z : Ω → 𝒱)
      (_ : Measurable V) (hX : Measurable X) (_ : Measurable Vhat) (hZ : Measurable Z),
      2 ≤ Fintype.card 𝒱 ∧
      (∀ v : 𝒱, (P.map V) {v} = (Fintype.card 𝒱 : ℝ≥0∞)⁻¹) ∧
      V ⟂ᵢ[(fun ω ↦ (X ω, Z ω)), hX.prodMk hZ; P] Vhat ∧
      P.real {ω | V ω ≠ Vhat ω} <
        1 - (condMutualInfoBitsRV V Vhat Z P + Real.logb 2 2) / Real.logb 2 (Fintype.card 𝒱) := by
  let P0 : Measure (Fin 4) := (PMF.uniformFintype (Fin 4)).toMeasure
  refine ⟨Fin 4, Fin 4, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, P0, inferInstance, id, fun _ ↦ (), id, id,
    measurable_id, measurable_const, measurable_id, measurable_id, by decide, ?_, ?_, ?_⟩
  · intro v; simp [P0]
  · exact ProbabilityTheory.condIndepFun_of_measurable_right measurable_id
      (measurable_snd.comp (Measurable.of_comap_le le_rfl))
  · have hcmi : condMutualInfoBitsRV id id id P0 = 0 := by
      rw [condMutualInfoBitsRV_eq_condEntropyBitsRV_sub aemeasurable_id aemeasurable_id
        aemeasurable_id, condEntropyBitsRV_def, condEntropyBitsRV_def]
      have h1 : InformationTheory.condEntropyRVReal id id P0 = 0 := by
        simpa using InformationTheory.condEntropyRVReal_comp_self measurable_id
          (aemeasurable_id (μ := P0))
      have h2 : InformationTheory.condEntropyRVReal id (fun ω : Fin 4 ↦ (id ω, id ω)) P0 = 0 := by
        have hcomp : (id : Fin 4 → Fin 4) = Prod.fst ∘ (fun ω : Fin 4 ↦ (id ω, id ω)) := rfl
        rw [hcomp]
        exact InformationTheory.condEntropyRVReal_comp_self measurable_fst
          (aemeasurable_id.prodMk aemeasurable_id)
      rw [h1, h2]; norm_num
    have herr : P0.real {ω : Fin 4 | id ω ≠ id ω} = 0 := by simp
    have hlog4 : Real.logb 2 (Fintype.card (Fin 4)) = 2 := by
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
    rw [hcmi, herr, hlog4, Real.logb_self_eq_one (by norm_num)]
    norm_num

/-- **Fact 4 (General-`Z` Repaired Conditional Fano's Inequality, `fact:cond_fano`,
`appendices.tex:48-55`)**: for $V \sim \mathrm{Uniform}(\mathcal{V})$ ($2 \le |\mathcal{V}|$),
arbitrary finite conditioning variable $Z$, and conditional Markov chain $V - X - \widehat{V}$
given $Z$,
$\mathbb{P}(V \neq \widehat{V}) \ge
1 - \frac{\mathbb{I}_2(V; Z) + \mathbb{I}_2(V; \widehat{V} \mid Z) + \log_2 2}{\log_2 |\mathcal{V}|}
\ge 1 - \frac{\mathbb{I}_2(V; Z) + \mathbb{I}_2(V; X \mid Z) + \log_2 2}{\log_2 |\mathcal{V}|}$. -/
theorem cond_fano_inequality_general {Ω 𝒱 α γ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Fintype 𝒱] [Nonempty 𝒱] [MeasurableSpace 𝒱] [MeasurableSingletonClass 𝒱]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [Finite γ] [Nonempty γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (hcard : 2 ≤ Fintype.card 𝒱)
    {V : Ω → 𝒱} {X : Ω → α} {Vhat : Ω → 𝒱} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hV : Measurable V) (hX : Measurable X) (hVhat : Measurable Vhat) (hZ : Measurable Z)
    (hunif : ∀ v : 𝒱, (P.map V) {v} = (Fintype.card 𝒱 : ℝ≥0∞)⁻¹)
    (hmarkov : V ⟂ᵢ[(fun ω ↦ (X ω, Z ω)), hX.prodMk hZ; P] Vhat) :
    1 - (mutualInfoBitsRV V Z P + condMutualInfoBitsRV V X Z P + Real.logb 2 2) /
          Real.logb 2 (Fintype.card 𝒱) ≤
      1 - (mutualInfoBitsRV V Z P + condMutualInfoBitsRV V Vhat Z P + Real.logb 2 2) /
          Real.logb 2 (Fintype.card 𝒱) ∧
    1 - (mutualInfoBitsRV V Z P + condMutualInfoBitsRV V Vhat Z P + Real.logb 2 2) /
          Real.logb 2 (Fintype.card 𝒱) ≤
      P.real {ω | V ω ≠ Vhat ω} := by
  have hcard_gt_one : (1 : ℝ) < Fintype.card 𝒱 := by
    have : (2 : ℝ) ≤ Fintype.card 𝒱 := by exact_mod_cast hcard
    linarith
  have hlogb_pos : 0 < Real.logb 2 (Fintype.card 𝒱) := Real.logb_pos (by norm_num) hcard_gt_one
  have hdpi : condMutualInfoBitsRV V Vhat Z P ≤ condMutualInfoBitsRV V X Z P :=
    condMutualInfoBitsRV_le_of_condIndepFun hV hX hVhat hZ hmarkov
      (condMutualInfoRV_ne_top_of_finite_left hV.aemeasurable hX.aemeasurable hZ.aemeasurable)
  refine ⟨by gcongr, ?_⟩
  have hchain : mutualInfoBitsRV V (fun ω ↦ (Vhat ω, Z ω)) P =
      mutualInfoBitsRV V Z P + condMutualInfoBitsRV V Vhat Z P :=
    mutualInfoBitsRV_prod_right_eq_add hV.aemeasurable hVhat.aemeasurable hZ.aemeasurable
      (mutualInfoRV_ne_top_of_finite_left hV.aemeasurable (hVhat.prodMk hZ).aemeasurable)
  have hfano := fano_estimator_bound hcard hV.aemeasurable (hVhat.prodMk hZ).aemeasurable hunif
    (gHat := Prod.fst) measurable_fst
  rwa [hchain] at hfano

/-- **Fact 4 (Conditional Fano's Inequality under $V \perp Z$, `fact:cond_fano`,
`appendices.tex:48-55`)**: when $V \sim \mathrm{Uniform}(\mathcal{V})$ is independent of $Z$ and
$V - X - \widehat{V}$ forms a conditional Markov chain given $Z$,
$\mathbb{P}(V \neq \widehat{V}) \ge
1 - \frac{\mathbb{I}_2(V; \widehat{V} \mid Z) + \log_2 2}{\log_2 |\mathcal{V}|}
\ge 1 - \frac{\mathbb{I}_2(V; X \mid Z) + \log_2 2}{\log_2 |\mathcal{V}|}$. -/
theorem cond_fano_inequality_of_indep {Ω 𝒱 α γ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Fintype 𝒱] [Nonempty 𝒱] [MeasurableSpace 𝒱] [MeasurableSingletonClass 𝒱]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [Finite γ] [Nonempty γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (hcard : 2 ≤ Fintype.card 𝒱)
    {V : Ω → 𝒱} {X : Ω → α} {Vhat : Ω → 𝒱} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hV : Measurable V) (hX : Measurable X) (hVhat : Measurable Vhat) (hZ : Measurable Z)
    (hunif : ∀ v : 𝒱, (P.map V) {v} = (Fintype.card 𝒱 : ℝ≥0∞)⁻¹)
    (hind : V ⟂ᵢ[P] Z)
    (hmarkov : V ⟂ᵢ[(fun ω ↦ (X ω, Z ω)), hX.prodMk hZ; P] Vhat) :
    1 - (condMutualInfoBitsRV V X Z P + Real.logb 2 2) / Real.logb 2 (Fintype.card 𝒱) ≤
      1 - (condMutualInfoBitsRV V Vhat Z P + Real.logb 2 2) / Real.logb 2 (Fintype.card 𝒱) ∧
    1 - (condMutualInfoBitsRV V Vhat Z P + Real.logb 2 2) / Real.logb 2 (Fintype.card 𝒱) ≤
      P.real {ω | V ω ≠ Vhat ω} := by
  have hmi0 : mutualInfoBitsRV V Z P = 0 :=
    (mutualInfoBitsRV_eq_zero_iff_indepFun hV.aemeasurable hZ.aemeasurable
      (mutualInfoRV_ne_top_of_finite_left hV.aemeasurable hZ.aemeasurable)).2 hind
  simpa [hmi0] using cond_fano_inequality_general hcard hV hX hVhat hZ hunif hmarkov

end MarkovChainsAndFacts

/-! ### 4. Donsker–Varadhan, Gibbs Variational Principle, and Blahut–Arimoto -/

section BlahutArimotoVariational

/-- **Donsker–Varadhan variational representation** (`appendices.tex:72`) in natural units:
$D_{\mathrm{KL}}(\mu \Vert \nu) =
\sup_{g} \left(\mathbb{E}_\mu[g] - \ln \mathbb{E}_\nu[\exp g]\right)$. -/
theorem klDiv_eq_donskerVaradhan {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    InformationTheory.klDiv μ ν =
      ⨆ (g : α → ℝ) (_ : Measurable g) (_ : ∃ C, ∀ x, |g x| ≤ C),
        ENNReal.ofReal (∫ x, g x ∂μ - Real.log (∫ x, Real.exp (g x) ∂ν)) :=
  TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp

/-- **Base-2 Donsker–Varadhan variational representation** (`appendices.tex:72`):
$D_{\mathrm{KL},2}(\mu \Vert \nu) =
\sup_{g} \left(\mathbb{E}_\mu[g] - \log_2 \mathbb{E}_\nu[2^{g}]\right)$. -/
theorem klDivBits_eq_donskerVaradhan_base_two {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDivBits μ ν =
      ⨆ (g : α → ℝ) (_ : Measurable g) (_ : ∃ C, ∀ x, |g x| ≤ C),
        ENNReal.ofReal (∫ x, g x ∂μ - Real.logb 2 (∫ x, (2 : ℝ) ^ (g x) ∂ν)) := by
  have hscale : ∀ g : α → ℝ,
      ENNReal.ofReal (∫ x, g x ∂μ - Real.logb 2 (∫ x, (2 : ℝ) ^ (g x) ∂ν)) =
        ENNReal.ofReal (∫ x, g x * Real.log 2 ∂μ -
          Real.log (∫ x, Real.exp (g x * Real.log 2) ∂ν)) / ENNReal.ofReal (Real.log 2) := by
    intro g
    have hrpow : (fun x ↦ (2 : ℝ) ^ (g x)) = fun x ↦ Real.exp (g x * Real.log 2) := by
      ext x; rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    have hint_mul : ∫ x, g x * Real.log 2 ∂μ = (∫ x, g x ∂μ) * Real.log 2 :=
      integral_mul_const _ _
    rw [hrpow, Real.logb, hint_mul, ← ENNReal.ofReal_div_of_pos log_two_pos', sub_div,
      mul_div_cancel_right₀ _ log_two_ne_zero']
  let F : (α → ℝ) → ℝ≥0∞ := fun g ↦
    ENNReal.ofReal (∫ x, g x * Real.log 2 ∂μ - Real.log (∫ x, Real.exp (g x * Real.log 2) ∂ν))
  let G : (α → ℝ) → ℝ≥0∞ := fun g ↦
    ENNReal.ofReal (∫ x, g x ∂μ - Real.log (∫ x, Real.exp (g x) ∂ν))
  have hsup :
      (⨆ (g : α → ℝ) (_ : Measurable g) (_ : ∃ C, ∀ x, |g x| ≤ C), F g) =
      (⨆ (g : α → ℝ) (_ : Measurable g) (_ : ∃ C, ∀ x, |g x| ≤ C), G g) := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun g hg ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
      let g' : α → ℝ := fun x ↦ g x * Real.log 2
      have hg' : Measurable g' := hg.mul_const _
      have hgbdd : ∃ C', ∀ x, |g' x| ≤ C' := ⟨C * Real.log 2, fun x ↦ by
        simp only [g', abs_mul, abs_of_pos log_two_pos']
        exact mul_le_mul_of_nonneg_right (hC x) log_two_pos'.le⟩
      have hFG : F g = G g' := rfl
      rw [hFG]
      exact (le_iSup (fun (_ : ∃ C, ∀ x, |g' x| ≤ C) ↦ G g') hgbdd).trans
        ((le_iSup (fun (_ : Measurable g') ↦ ⨆ (_ : ∃ C, ∀ x, |g' x| ≤ C), G g') hg').trans
          (le_iSup (fun h : α → ℝ ↦
            ⨆ (_ : Measurable h) (_ : ∃ C, ∀ x, |h x| ≤ C), G h) g'))
    · refine iSup₂_le fun f hf ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
      let g : α → ℝ := fun x ↦ f x / Real.log 2
      have hg : Measurable g := hf.div_const _
      have hgbdd : ∃ C', ∀ x, |g x| ≤ C' := ⟨C / Real.log 2, fun x ↦ by
        simp only [g, abs_div, abs_of_pos log_two_pos']
        exact div_le_div_of_nonneg_right (hC x) log_two_pos'.le⟩
      have hfg : (fun x ↦ g x * Real.log 2) = f := by
        ext x; simp [g, div_mul_cancel₀ _ log_two_ne_zero']
      have hGF : G f = F g := by
        change ENNReal.ofReal (∫ x, f x ∂μ - Real.log (∫ x, Real.exp (f x) ∂ν)) =
          ENNReal.ofReal (∫ x, (fun y ↦ g y * Real.log 2) x ∂μ -
            Real.log (∫ x, Real.exp ((fun y ↦ g y * Real.log 2) x) ∂ν))
        rw [hfg]
      rw [hGF]
      exact (le_iSup (fun (_ : ∃ C, ∀ x, |g x| ≤ C) ↦ F g) hgbdd).trans
        ((le_iSup (fun (_ : Measurable g) ↦ ⨆ (_ : ∃ C, ∀ x, |g x| ≤ C), F g) hg).trans
          (le_iSup (fun h : α → ℝ ↦
            ⨆ (_ : Measurable h) (_ : ∃ C, ∀ x, |h x| ≤ C), F h) g))
  simp_rw [hscale, div_eq_mul_inv, mul_comm _ (ENNReal.ofReal (Real.log 2))⁻¹]
  rw [klDivBits_def, klDiv_eq_donskerVaradhan, ← hsup, div_eq_mul_inv,
    mul_comm _ (ENNReal.ofReal (Real.log 2))⁻¹, ENNReal.mul_iSup]
  congr 1; ext g
  rw [ENNReal.mul_iSup]
  congr 1; ext hg
  rw [ENNReal.mul_iSup]

/-- **Unit-scaling remark for Donsker–Varadhan (`appendices.tex:72-99`)**: pairing base-2
$\log_2$ directly with base-$e$ $\exp$ on $g(x) = -M$ yields $M((\ln 2)^{-1} - 1) \to +\infty$
even when $\mu = \nu$ ($D_{\mathrm{KL},2}(\mu \Vert \mu) = 0$). -/
theorem exists_donskerVaradhan_base_two_exp_base_e_diverges {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (B : ℝ) :
    ∃ g : α → ℝ, Measurable g ∧ (∃ C, ∀ x, |g x| ≤ C) ∧
      B < ∫ x, g x ∂μ - Real.logb 2 (∫ x, Real.exp (g x) ∂μ) := by
  have hlog2_lt_one : Real.log 2 < 1 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
    have := Real.log_lt_log (by norm_num) h2
    rwa [Real.log_exp] at this
  have hslope_pos : 0 < (Real.log 2)⁻¹ - 1 := by
    rw [sub_pos, one_lt_inv₀ log_two_pos']; exact hlog2_lt_one
  let M : ℝ := max 1 ((|B| + 1) / ((Real.log 2)⁻¹ - 1))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨fun _ ↦ -M, measurable_const, ⟨M, fun _ ↦ by simp [abs_of_pos hM_pos]⟩, ?_⟩
  rw [integral_const, integral_const, probReal_univ, one_smul, one_smul,
    Real.logb, Real.log_exp, neg_div, sub_neg_eq_add]
  have hval : -M + M / Real.log 2 = M * ((Real.log 2)⁻¹ - 1) := by ring
  rw [hval]
  have hprod : |B| + 1 ≤ M * ((Real.log 2)⁻¹ - 1) := by
    rw [← div_le_iff₀ hslope_pos]; exact le_max_right _ _
  linarith [le_abs_self B]

/-- **Gibbs Variational Principle / Blahut–Arimoto Channel Update (`appendices.tex:81-99`)**,
natural-logarithm form. -/
theorem gibbs_variational_channel_update_nat {β : Type*} [MeasurableSpace β]
    (q : Measure β) [IsProbabilityMeasure q] {c : β → ℝ}
    (hc : AEMeasurable c q) (hbdd : ∃ M : ℝ, ∀ᵐ y ∂q, M ≤ c y) :
    (InformationTheory.klDiv (ProbabilityTheory.gibbsPosterior q c) q).toReal +
        ∫ y, c y ∂(ProbabilityTheory.gibbsPosterior q c) =
      -Real.log (ProbabilityTheory.gibbsPartition q c) ∧
    ∀ w : Measure β, ∀ [IsProbabilityMeasure w],
      InformationTheory.klDiv w q ≠ ∞ → Integrable c w →
        -Real.log (ProbabilityTheory.gibbsPartition q c) ≤
          (InformationTheory.klDiv w q).toReal + ∫ y, c y ∂w :=
  ⟨InformationTheory.toReal_klDiv_gibbsPosterior_add_integral hc hbdd,
    fun _ _ hkl hc_int ↦
      InformationTheory.neg_log_gibbsPartition_le_toReal_klDiv_add_integral hc hbdd hc_int hkl⟩

/-- **Gibbs Variational Principle / Blahut–Arimoto Channel Update (`appendices.tex:81-99`)**,
base-2 bits form with scaled cost $c_\beta(y) = (\beta \ln 2) d(x, y)$. -/
theorem gibbs_variational_channel_update_bits {β : Type*} [MeasurableSpace β]
    (q : Measure β) [IsProbabilityMeasure q] {d_x : β → ℝ} (β_param : ℝ)
    (hd : AEMeasurable d_x q) (hbdd : ∃ M : ℝ, ∀ᵐ y ∂q, M ≤ (β_param * Real.log 2) * d_x y) :
    let c : β → ℝ := fun y ↦ (β_param * Real.log 2) * d_x y
    klDivBitsReal (ProbabilityTheory.gibbsPosterior q c) q +
        β_param * ∫ y, d_x y ∂(ProbabilityTheory.gibbsPosterior q c) =
      -Real.logb 2 (ProbabilityTheory.gibbsPartition q c) ∧
    ∀ w : Measure β, ∀ [IsProbabilityMeasure w],
      InformationTheory.klDiv w q ≠ ∞ → Integrable d_x w →
        -Real.logb 2 (ProbabilityTheory.gibbsPartition q c) ≤
          klDivBitsReal w q + β_param * ∫ y, d_x y ∂w := by
  let c : β → ℝ := fun y ↦ (β_param * Real.log 2) * d_x y
  have hc : AEMeasurable c q := hd.const_mul _
  refine ⟨?_, ?_⟩
  · have hnat := InformationTheory.toReal_klDiv_gibbsPosterior_add_integral hc hbdd
    have hdiv := congrArg (fun r : ℝ ↦ r / Real.log 2) hnat
    rw [add_div, integral_const_mul,
      show (β_param * Real.log 2 * ∫ y, d_x y ∂ProbabilityTheory.gibbsPosterior q c) /
        Real.log 2 = β_param * ∫ y, d_x y ∂ProbabilityTheory.gibbsPosterior q c by
        rw [mul_assoc, mul_comm (Real.log 2), ← mul_assoc,
          mul_div_cancel_right₀ _ log_two_ne_zero'],
      neg_div, ← Real.logb, ← klDivBitsReal_def] at hdiv
    exact hdiv
  · intro _ _ hkl hd_int
    have hnat := InformationTheory.neg_log_gibbsPartition_le_toReal_klDiv_add_integral
      hc hbdd (hd_int.const_mul _) hkl
    have hdiv := div_le_div_of_nonneg_right hnat log_two_pos'.le
    rw [add_div, integral_const_mul,
      show (β_param * Real.log 2 * ∫ y, d_x y ∂_) / Real.log 2 =
        β_param * ∫ y, d_x y ∂_ by
        rw [mul_assoc, mul_comm (Real.log 2), ← mul_assoc,
          mul_div_cancel_right₀ _ log_two_ne_zero'],
      neg_div, ← Real.logb, ← klDivBitsReal_def] at hdiv
    exact hdiv

end BlahutArimotoVariational

end Papers.arxiv_2511_18220
end
