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

public import Papers.arxiv_2512_06154.CausalModels

import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# General Standard-Borel FIIF/PIIF Causal Models and Noisy PIIF SCMs

Measure-theoretic extension of the Fully Informative Invariant Features (FIIF) and Partially
Informative Invariant Features (PIIF) Structural Causal Models (SCMs) to arbitrary standard Borel
measurable spaces, covering:

1. **Standard-Borel FIIF and PIIF definitions and finite-alphabet bridges**:
   `IsFIIFMeas`, `IsFIIFRVMeas`, `IsPIIFMeas`, `IsPIIFRVMeas`, joint-law reductions, mutual
   exclusion/dichotomy, and equivalence with the finite discrete definitions `IsFIIF`/`IsPIIF`
   from `Papers.arxiv_2512_06154.CausalModels`.
2. **General SCM sufficiency and subgraph-generator preservation**:
   measurable label sufficiency (`isFIIFRVMeas_comp_left`, `isFIIFRVMeas_of_scm_eq`), general
   conditional data processing (`condMutualInfoRV_comp_second_le`), and FIIF preservation under
   causal subgraph generators admitting a measurable left inverse
   (`isFIIFRVMeas_subgraph_of_leftInverse`).
3. **General-space Lemma 1 and Lemma 2 PID characterizations**:
   FIIF PID identities (`lemma1_fiif_meas`, `lemma1_fiif_meas_rv`), PIIF unique-information
   difference identity and regime equivalences (`brojaUniqueInfoSecond_sub_brojaUniqueInfo_meas`,
   `brojaUniqueInfo_lt_brojaUniqueInfoSecond_iff_meas`), and sufficiency of positive spurious
   unique information (`isPIIFMeas_of_brojaUniqueInfoSecond_pos`,
   `isPIIFMeas_of_mutualInfo_first_lt_second`).
4. **Noiseless vs. noisy PIIF SCM clarification**:
   proof that deterministic labeling $y = f_{\mathrm{inv}} \circ c$ can never satisfy PIIF
   (`not_isPIIFRV_of_eq_comp`, `not_isPIIFRVMeas_of_eq_comp`), together with a concrete noisy
   SCM witness (`exists_noisy_piif_scm_witness`) incorporating exogenous label noise $N_Y$.

## Main declarations

- `IsFIIFMeas`, `IsFIIFRVMeas`, `IsPIIFMeas`, `IsPIIFRVMeas`, `isFIIFMeas_iff_isFIIF`,
  `isPIIFMeas_iff_isPIIF`, `isFIIFRVMeas_iff_isFIIFRV`, `isPIIFRVMeas_iff_isPIIFRV`.
- `isFIIFRVMeas_comp_left`, `isFIIFRVMeas_of_scm_eq`, `condMutualInfoRV_comp_second_le`,
  `isFIIFRVMeas_subgraph_of_inv_subgraph`, `isFIIFRVMeas_subgraph_of_leftInverse`.
- `brojaUniqueInfoSecond_eq_zero_of_isFIIFMeas`,
  `brojaRedundantInfo_eq_mutualInfo_of_isFIIFMeas`,
  `brojaSynergyInfo_eq_zero_of_isFIIFMeas`, `lemma1_fiif_meas`, `lemma1_fiif_meas_rv`.
- `brojaUniqueInfoSecond_sub_brojaUniqueInfo_meas`,
  `brojaUniqueInfo_lt_brojaUniqueInfoSecond_iff_meas`,
  `brojaUniqueInfoSecond_eq_brojaUniqueInfo_iff_meas`,
  `brojaUniqueInfoSecond_lt_brojaUniqueInfo_iff_meas`,
  `isPIIFMeas_of_brojaUniqueInfoSecond_pos`, `isPIIFMeas_of_mutualInfo_first_lt_second`.
- `not_isPIIFRV_of_eq_comp`, `not_isPIIFRVMeas_of_eq_comp`, `exists_noisy_piif_scm_witness`.

## Source correspondence

In `main.tex`:
- Section 2 and Figure 3: `IsFIIFMeas`, `IsFIIFRVMeas`, `IsPIIFMeas`, `IsPIIFRVMeas`,
  `isFIIFRVMeas_of_scm_eq`, `isFIIFRVMeas_subgraph_of_leftInverse`,
  `not_isPIIFRV_of_eq_comp`, `not_isPIIFRVMeas_of_eq_comp`, `exists_noisy_piif_scm_witness`.
- Section 3, Lemma 1 (`\label{lemma:FIIF}`, lines 268–282):
  `lemma1_fiif_meas`, `lemma1_fiif_meas_rv`.
- Section 3, Lemma 2 (`\label{lemma:PIIF}`, lines 284–294):
  `brojaUniqueInfoSecond_sub_brojaUniqueInfo_meas`,
  `brojaUniqueInfo_lt_brojaUniqueInfoSecond_iff_meas`,
  `brojaUniqueInfoSecond_eq_brojaUniqueInfo_iff_meas`,
  `brojaUniqueInfoSecond_lt_brojaUniqueInfo_iff_meas`,
  `isPIIFMeas_of_brojaUniqueInfoSecond_pos`.

## Formalization notes

In `main.tex:214` (Section 2, Fig. 3(c)), the deterministic
structural equation $Y = f_{\mathrm{inv}}(C)$ forces $Y \perp S \mid C$ (FIIF) rather than PIIF
(`not_isPIIFRV_of_eq_comp`, `not_isPIIFRVMeas_of_eq_comp`); realizing PIIF requires exogenous label
noise $N_Y$ in $Y = f_{\mathrm{inv}}(C, N_Y)$, witnessed by `exists_noisy_piif_scm_witness`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2512_06154

/-! ### 1. General Standard-Borel FIIF and PIIF Causal Models -/

section GeneralCausalModelDefinitions

variable {Ω Y C S : Type*} [MeasurableSpace Ω]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace C]
  [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]

/-- Measure-theoretic **Fully Informative Invariant Features (FIIF)** on a general joint measure $P$
over $Y \times C \times S$: $I_P(Y; S \mid C) = 0$. -/
def IsFIIFMeas (P : Measure (Y × C × S)) [IsProbabilityMeasure P] : Prop :=
  condMutualInfoRV coordY coordB coordA P = 0

/-- Definitional unfolding of `IsFIIFMeas`. -/
theorem isFIIFMeas_def (P : Measure (Y × C × S)) [IsProbabilityMeasure P] :
    IsFIIFMeas P = (condMutualInfoRV coordY coordB coordA P = 0) := by rfl

/-- Characterization of `IsFIIFMeas` as vanishing conditional mutual information
$I_P(Y; S \mid C) = 0$. -/
@[simp, grind =] theorem isFIIFMeas_iff (P : Measure (Y × C × S)) [IsProbabilityMeasure P] :
    IsFIIFMeas P ↔ condMutualInfoRV coordY coordB coordA P = 0 := by rfl

/-- Random-variable formulation of measure-theoretic **FIIF**: $I_P(y; s \mid c) = 0$. -/
def IsFIIFRVMeas (y : Ω → Y) (c : Ω → C) (s : Ω → S) (P : Measure Ω)
    [IsProbabilityMeasure P] : Prop :=
  condMutualInfoRV y s c P = 0

/-- Definitional unfolding of `IsFIIFRVMeas`. -/
theorem isFIIFRVMeas_def (y : Ω → Y) (c : Ω → C) (s : Ω → S) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsFIIFRVMeas y c s P = (condMutualInfoRV y s c P = 0) := by rfl

/-- Characterization of `IsFIIFRVMeas` as vanishing conditional mutual information
$I_P(y; s \mid c) = 0$. -/
@[simp, grind =] theorem isFIIFRVMeas_iff (y : Ω → Y) (c : Ω → C) (s : Ω → S) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsFIIFRVMeas y c s P ↔ condMutualInfoRV y s c P = 0 := by rfl

/-- Measure-theoretic **Partially Informative Invariant Features (PIIF)** on a general joint measure
$P$ over $Y \times C \times S$: $I_P(Y; S \mid C) > 0$. -/
def IsPIIFMeas (P : Measure (Y × C × S)) [IsProbabilityMeasure P] : Prop :=
  0 < condMutualInfoRV coordY coordB coordA P

/-- Definitional unfolding of `IsPIIFMeas`. -/
theorem isPIIFMeas_def (P : Measure (Y × C × S)) [IsProbabilityMeasure P] :
    IsPIIFMeas P = (0 < condMutualInfoRV coordY coordB coordA P) := by rfl

/-- Characterization of `IsPIIFMeas` as strictly positive conditional mutual information
$I_P(Y; S \mid C) > 0$. -/
@[simp, grind =] theorem isPIIFMeas_iff (P : Measure (Y × C × S)) [IsProbabilityMeasure P] :
    IsPIIFMeas P ↔ 0 < condMutualInfoRV coordY coordB coordA P := by rfl

/-- Random-variable formulation of measure-theoretic **PIIF**: $I_P(y; s \mid c) > 0$. -/
def IsPIIFRVMeas (y : Ω → Y) (c : Ω → C) (s : Ω → S) (P : Measure Ω)
    [IsProbabilityMeasure P] : Prop :=
  0 < condMutualInfoRV y s c P

/-- Definitional unfolding of `IsPIIFRVMeas`. -/
theorem isPIIFRVMeas_def (y : Ω → Y) (c : Ω → C) (s : Ω → S) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsPIIFRVMeas y c s P = (0 < condMutualInfoRV y s c P) := by rfl

/-- Characterization of `IsPIIFRVMeas` as strictly positive conditional mutual information
$I_P(y; s \mid c) > 0$. -/
@[simp, grind =] theorem isPIIFRVMeas_iff (y : Ω → Y) (c : Ω → C) (s : Ω → S) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsPIIFRVMeas y c s P ↔ 0 < condMutualInfoRV y s c P := by rfl

private lemma lintegral_mutualInfo_condKernel_congr {α β γ : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSpace γ]
    {ρ₁ ρ₂ : Measure (γ × (α × β))} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h : ρ₁ = ρ₂) :
    ∫⁻ z, mutualInfo (ρ₁.condKernel z) ∂ρ₁.fst =
      ∫⁻ z, mutualInfo (ρ₂.condKernel z) ∂ρ₂.fst := by
  subst h; rfl

/-- Kernel-disintegrated conditional mutual information $I(Y; S \mid C)$ under `jointLaw y c s P`
equals `condMutualInfoRV y s c P`. -/
theorem condMutualInfoRV_coordY_coordB_coordA_jointLaw
    {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω} [IsFiniteMeasure P]
    (hy : AEMeasurable y P) (hc : AEMeasurable c P) (hs : AEMeasurable s P) :
    condMutualInfoRV coordY coordB coordA (jointLaw y c s P) = condMutualInfoRV y s c P := by
  rw [condMutualInfoRV_def, condMutualInfoRV_def]
  refine lintegral_mutualInfo_condKernel_congr ?_
  rw [jointLaw_def, AEMeasurable.map_map_of_aemeasurable
    (measurable_coordA.prodMk (measurable_coordY.prodMk measurable_coordB)).aemeasurable
    (hy.prodMk (hc.prodMk hs))]
  rfl

omit [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace S] [Nonempty S] in
/-- Kernel-disintegrated conditional mutual information $I(Y; C \mid S)$ under `jointLaw y c s P`
equals `condMutualInfoRV y c s P`. -/
theorem condMutualInfoRV_coordY_coordA_coordB_jointLaw
    [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace C] [Nonempty C]
    {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω} [IsFiniteMeasure P]
    (hy : AEMeasurable y P) (hc : AEMeasurable c P) (hs : AEMeasurable s P) :
    condMutualInfoRV coordY coordA coordB (jointLaw y c s P) = condMutualInfoRV y c s P := by
  rw [condMutualInfoRV_def, condMutualInfoRV_def]
  refine lintegral_mutualInfo_condKernel_congr ?_
  rw [jointLaw_def, AEMeasurable.map_map_of_aemeasurable
    (measurable_coordB.prodMk (measurable_coordY.prodMk measurable_coordA)).aemeasurable
    (hy.prodMk (hc.prodMk hs))]
  rfl

/-- Equivalence between `IsFIIFRVMeas y c s P` and `IsFIIFMeas (jointLaw y c s P)`. -/
theorem isFIIFRVMeas_iff_jointLaw {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] (hy : AEMeasurable y P) (hc : AEMeasurable c P)
    (hs : AEMeasurable s P) :
    IsFIIFRVMeas y c s P ↔ IsFIIFMeas (jointLaw y c s P) := by
  rw [isFIIFRVMeas_iff, isFIIFMeas_iff, condMutualInfoRV_coordY_coordB_coordA_jointLaw hy hc hs]

/-- Equivalence between `IsPIIFRVMeas y c s P` and `IsPIIFMeas (jointLaw y c s P)`. -/
theorem isPIIFRVMeas_iff_jointLaw {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] (hy : AEMeasurable y P) (hc : AEMeasurable c P)
    (hs : AEMeasurable s P) :
    IsPIIFRVMeas y c s P ↔ IsPIIFMeas (jointLaw y c s P) := by
  rw [isPIIFRVMeas_iff, isPIIFMeas_iff, condMutualInfoRV_coordY_coordB_coordA_jointLaw hy hc hs]

/-- Mutual exclusion of `IsFIIFMeas` and `IsPIIFMeas`. -/
theorem not_isPIIFMeas_of_isFIIFMeas {P : Measure (Y × C × S)} [IsProbabilityMeasure P]
    (h : IsFIIFMeas P) : ¬ IsPIIFMeas P := by
  rw [isPIIFMeas_iff, (isFIIFMeas_iff P).1 h]; exact lt_irrefl 0

/-- Mutual exclusion of `IsPIIFMeas` and `IsFIIFMeas`. -/
theorem not_isFIIFMeas_of_isPIIFMeas {P : Measure (Y × C × S)} [IsProbabilityMeasure P]
    (h : IsPIIFMeas P) : ¬ IsFIIFMeas P :=
  fun hF ↦ not_isPIIFMeas_of_isFIIFMeas hF h

/-- Random-variable mutual exclusion of `IsFIIFRVMeas` and `IsPIIFRVMeas`. -/
theorem not_isPIIFRVMeas_of_isFIIFRVMeas {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : IsFIIFRVMeas y c s P) : ¬ IsPIIFRVMeas y c s P := by
  rw [isPIIFRVMeas_iff, (isFIIFRVMeas_iff y c s P).1 h]; exact lt_irrefl 0

/-- Complement characterization `IsPIIFMeas P ↔ ¬ IsFIIFMeas P`. -/
theorem isPIIFMeas_iff_not_isFIIFMeas (P : Measure (Y × C × S)) [IsProbabilityMeasure P] :
    IsPIIFMeas P ↔ ¬ IsFIIFMeas P := by
  rw [isPIIFMeas_iff, isFIIFMeas_iff, pos_iff_ne_zero]

/-- Exhaustive dichotomy `IsFIIFMeas P ∨ IsPIIFMeas P` on any probability space. -/
theorem isFIIFMeas_or_isPIIFMeas (P : Measure (Y × C × S)) [IsProbabilityMeasure P] :
    IsFIIFMeas P ∨ IsPIIFMeas P := by
  by_cases h : IsFIIFMeas P
  · exact Or.inl h
  · exact Or.inr ((isPIIFMeas_iff_not_isFIIFMeas P).2 h)

/-- Random-variable complement characterization `IsPIIFRVMeas ↔ ¬ IsFIIFRVMeas`. -/
theorem isPIIFRVMeas_iff_not_isFIIFRVMeas (y : Ω → Y) (c : Ω → C) (s : Ω → S) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsPIIFRVMeas y c s P ↔ ¬ IsFIIFRVMeas y c s P := by
  rw [isPIIFRVMeas_iff, isFIIFRVMeas_iff, pos_iff_ne_zero]

end GeneralCausalModelDefinitions

section FiniteSpaceEquivalences

variable {Ω Y C S : Type*} [MeasurableSpace Ω]
  [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
  [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Equivalence between `IsFIIFMeas` and finite discrete `IsFIIF`. -/
theorem isFIIFMeas_iff_isFIIF (P : Measure (Y × C × S)) [IsProbabilityMeasure P] :
    IsFIIFMeas P ↔ IsFIIF P := by
  rw [isFIIFMeas_iff, isFIIF_iff, condMutualInfoRV_eq_ofReal_condMutualInfoRVReal
    measurable_coordY.aemeasurable measurable_coordB.aemeasurable measurable_coordA.aemeasurable,
    ENNReal.ofReal_eq_zero]
  have hnn := condMutualInfoRVReal_nonneg (P := P) measurable_coordY.aemeasurable
    measurable_coordB.aemeasurable measurable_coordA.aemeasurable
  exact ⟨fun h ↦ le_antisymm h hnn, fun h ↦ h.le⟩

/-- Equivalence between `IsPIIFMeas` and finite discrete `IsPIIF`. -/
theorem isPIIFMeas_iff_isPIIF (P : Measure (Y × C × S)) [IsProbabilityMeasure P] :
    IsPIIFMeas P ↔ IsPIIF P := by
  rw [isPIIFMeas_iff, isPIIF_iff, condMutualInfoRV_eq_ofReal_condMutualInfoRVReal
    measurable_coordY.aemeasurable measurable_coordB.aemeasurable measurable_coordA.aemeasurable,
    ENNReal.ofReal_pos]

/-- Equivalence between `IsFIIFRVMeas` and finite discrete `IsFIIFRV`. -/
theorem isFIIFRVMeas_iff_isFIIFRV {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] (hy : AEMeasurable y P) (hc : AEMeasurable c P)
    (hs : AEMeasurable s P) :
    IsFIIFRVMeas y c s P ↔ IsFIIFRV y c s P := by
  rw [isFIIFRVMeas_iff, isFIIFRV_iff, condMutualInfoRV_eq_ofReal_condMutualInfoRVReal hy hs hc,
    ENNReal.ofReal_eq_zero]
  have hnn := condMutualInfoRVReal_nonneg hy hs hc
  exact ⟨fun h ↦ le_antisymm h hnn, fun h ↦ h.le⟩

/-- Equivalence between `IsPIIFRVMeas` and finite discrete `IsPIIFRV`. -/
theorem isPIIFRVMeas_iff_isPIIFRV {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] (hy : AEMeasurable y P) (hc : AEMeasurable c P)
    (hs : AEMeasurable s P) :
    IsPIIFRVMeas y c s P ↔ IsPIIFRV y c s P := by
  rw [isPIIFRVMeas_iff, isPIIFRV_iff, condMutualInfoRV_eq_ofReal_condMutualInfoRVReal hy hs hc,
    ENNReal.ofReal_pos]

end FiniteSpaceEquivalences

/-! ### 2. General SCM Sufficiency and Subgraph Preservation -/

section GeneralCausalModelEquations

variable {Ω Y C S E Gc Gs : Type*} [MeasurableSpace Ω]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace C]
  [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace E] [MeasurableSpace Gc]
  [MeasurableSpace Gs] [StandardBorelSpace Gs] [Nonempty Gs]

/-- **General-space FIIF SCM sufficiency**: whenever $y = f_{\mathrm{inv}} \circ c$ for a
measurable map $f_{\mathrm{inv}} : C \to Y$, $(y, c, s)$ satisfies `IsFIIFRVMeas`. -/
theorem isFIIFRVMeas_comp_left {c : Ω → C} {s : Ω → S} {P : Measure Ω} [IsProbabilityMeasure P]
    (fInv : C → Y) (hfInv : Measurable fInv) (hc : AEMeasurable c P) (hs : AEMeasurable s P) :
    IsFIIFRVMeas (fInv ∘ c) c s P := by
  have h0 := condMutualInfoRV_eq_zero_of_indepFun_of_comp hs hc measurable_const.aemeasurable
    (g := fun p : C × Unit ↦ fInv p.1) (hfInv.comp measurable_fst)
    (indepFun_const_left () (fun ω ↦ (s ω, c ω)))
  rw [isFIIFRVMeas_iff, condMutualInfoRV_comm (hfInv.comp_aemeasurable hc) hs hc]
  exact h0

/-- **General-space FIIF SCM theorem**: if $y = f_{\mathrm{inv}} \circ c$ and
$s(\omega) = f_{\mathrm{spu}}(c(\omega), e(\omega))$, then `IsFIIFRVMeas y c s P`. -/
theorem isFIIFRVMeas_of_scm_eq {y : Ω → Y} {c : Ω → C} {s : Ω → S} {e : Ω → E} {P : Measure Ω}
    [IsProbabilityMeasure P] {fInv : C → Y} {fSpu : C → E → S}
    (hfInv : Measurable fInv) (hfSpu : Measurable (Function.uncurry fSpu))
    (hc : AEMeasurable c P) (he : AEMeasurable e P)
    (hy_eq : y = fInv ∘ c) (hs_eq : s = fun ω ↦ fSpu (c ω) (e ω)) :
    IsFIIFRVMeas y c s P := by
  subst hy_eq hs_eq
  exact isFIIFRVMeas_comp_left fInv hfInv hc (hfSpu.comp_aemeasurable (hc.prodMk he))

/-- **General-space conditional data-processing inequality**: for measurable $f : S \to G_s$,
$I_P(y; f \circ s \mid c) \le I_P(y; s \mid c)$. -/
theorem condMutualInfoRV_comp_second_le {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω}
    [IsFiniteMeasure P] (f : S → Gs) (hf : Measurable f)
    (hy : AEMeasurable y P) (hc : AEMeasurable c P) (hs : AEMeasurable s P) :
    condMutualInfoRV y (f ∘ s) c P ≤ condMutualInfoRV y s c P :=
  condMutualInfoRV_comp_right_le hy hs hc (g := fun p : S × C ↦ f p.1) (hf.comp measurable_fst)

omit [StandardBorelSpace S] [Nonempty S] in
/-- If $y$ is a measurable function of the causal subgraph $G_c = f_{\mathrm{gen}}^{G_c} \circ c$,
then $(y, G_c, f_{\mathrm{gen}}^{G_s} \circ s)$ satisfies `IsFIIFRVMeas`. -/
theorem isFIIFRVMeas_subgraph_of_inv_subgraph {c : Ω → C} {s : Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] (fGenC : C → Gc) (fGenS : S → Gs) (fInvGc : Gc → Y)
    (hfGenC : Measurable fGenC) (hfGenS : Measurable fGenS) (hfInvGc : Measurable fInvGc)
    (hc : AEMeasurable c P) (hs : AEMeasurable s P) :
    IsFIIFRVMeas (fInvGc ∘ (fGenC ∘ c)) (fGenC ∘ c) (fGenS ∘ s) P :=
  isFIIFRVMeas_comp_left fInvGc hfInvGc (hfGenC.comp_aemeasurable hc)
    (hfGenS.comp_aemeasurable hs)

omit [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace S] [Nonempty S]
  [StandardBorelSpace Gs] [Nonempty Gs] in
private lemma measurable_mutualInfo_kernel' {α β γ : Type*}
    [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] [MeasurableSpace γ]
    (κ : Kernel γ (α × β)) [IsFiniteKernel κ] :
    Measurable fun z ↦ mutualInfo (κ z) := by
  have heq : (fun z ↦ mutualInfo (κ z)) =
      fun z ↦ klDiv (κ z) (Kernel.prod (Kernel.fst κ) (Kernel.snd κ) z) := by
    ext z; rw [mutualInfo_def, Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply]; rfl
  rw [heq]
  exact Kernel.measurable_klDiv κ (Kernel.prod (Kernel.fst κ) (Kernel.snd κ))

/-- **General-space FIIF preservation under subgraph generators with a measurable left inverse**:
if `IsFIIFRVMeas y c s P` and $f_{\mathrm{gen}}^{G_c} : C \to G_c$ admits a measurable left inverse
$g : G_c \to C$, then $(y, f_{\mathrm{gen}}^{G_c} \circ c, f_{\mathrm{gen}}^{G_s} \circ s)$
satisfies `IsFIIFRVMeas`. -/
theorem isFIIFRVMeas_subgraph_of_leftInverse {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] (fGenC : C → Gc) (g : Gc → C) (fGenS : S → Gs)
    (hfGenC : Measurable fGenC) (hg : Measurable g) (hfGenS : Measurable fGenS)
    (hinv : g ∘ fGenC = id)
    (hy : AEMeasurable y P) (hc : AEMeasurable c P) (hs : AEMeasurable s P)
    (hFIIF : IsFIIFRVMeas y c s P) :
    IsFIIFRVMeas y (fGenC ∘ c) (fGenS ∘ s) P := by
  let s' : Ω → Gs := fGenS ∘ s
  have hs' : AEMeasurable s' P := hfGenS.comp_aemeasurable hs
  let ρ₁ : Measure (C × (Y × Gs)) := P.map fun ω ↦ (c ω, (y ω, s' ω))
  let ρ₂ : Measure (Gc × (Y × Gs)) := P.map fun ω ↦ ((fGenC ∘ c) ω, (y ω, s' ω))
  have : IsFiniteMeasure ρ₁ := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ρ₂ := Measure.isFiniteMeasure_map _ _
  have hρ₂ : ρ₂ = ρ₁.map (Prod.map fGenC id) := by
    rw [AEMeasurable.map_map_of_aemeasurable (hfGenC.prodMap measurable_id).aemeasurable
      (hc.prodMk (hy.prodMk hs'))]
    rfl
  have hfst' : (ρ₁.map (Prod.map fGenC id)).fst = ρ₁.fst.map fGenC := by
    rw [Measure.fst, Measure.map_map measurable_fst (hfGenC.prodMap measurable_id), Measure.fst]
    exact (Measure.map_map hfGenC measurable_fst).symm
  have hfst : ρ₂.fst = ρ₁.fst.map fGenC := hρ₂ ▸ hfst'
  let κ₂ : Kernel Gc (Y × Gs) := Kernel.comap ρ₁.condKernel g hg
  have hcomp : ρ₂ = ρ₂.fst ⊗ₘ κ₂ := by
    rw [hρ₂]
    conv_lhs => rw [← ρ₁.disintegrate ρ₁.condKernel]
    ext u hu
    rw [Measure.map_apply (hfGenC.prodMap measurable_id) hu,
      Measure.compProd_apply ((hfGenC.prodMap measurable_id) hu),
      Measure.compProd_apply hu, hfst',
      lintegral_map (Kernel.measurable_kernel_prodMk_left hu) hfGenC]
    refine lintegral_congr fun c₀ ↦ ?_
    rw [Kernel.comap_apply]
    have hc₀ : g (fGenC c₀) = c₀ := congrFun hinv c₀
    rw [hc₀]
    rfl
  have hae := eq_condKernel_of_measure_eq_compProd κ₂ hcomp
  have heq : condMutualInfoRV y s' (fGenC ∘ c) P = condMutualInfoRV y s' c P := by
    rw [condMutualInfoRV_def, condMutualInfoRV_def]
    change ∫⁻ z, mutualInfo (ρ₂.condKernel z) ∂ρ₂.fst =
      ∫⁻ c₀, mutualInfo (ρ₁.condKernel c₀) ∂ρ₁.fst
    rw [← lintegral_congr_ae (hae.mono fun z hz ↦ congrArg mutualInfo hz), hfst,
      lintegral_map (measurable_mutualInfo_kernel' κ₂) hfGenC]
    refine lintegral_congr fun c₀ ↦ ?_
    rw [Kernel.comap_apply]
    change mutualInfo (ρ₁.condKernel ((g ∘ fGenC) c₀)) = _
    rw [congrFun hinv c₀]
    rfl
  rw [isFIIFRVMeas_iff] at hFIIF ⊢
  exact le_antisymm
    ((heq.trans_le (condMutualInfoRV_comp_second_le fGenS hfGenS hy hc hs)).trans_eq hFIIF)
    bot_le

end GeneralCausalModelEquations

/-! ### 3. General-Space Lemma 1 and Lemma 2 Characterizations -/

section GeneralFIIFPIDCharacterization

variable {Ω Y C S : Type*} [MeasurableSpace Ω]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
  [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]

omit [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace C] [Nonempty C]
  [StandardBorelSpace S] [Nonempty S] in
private lemma mutualInfoRV_coordY_coordA_ne_top_of_pair' {P : Measure (Y × C × S)}
    [IsProbabilityMeasure P]
    (hfin : mutualInfoRV coordY (fun z ↦ (coordA z, coordB z)) P ≠ ∞) :
    mutualInfoRV coordY coordA P ≠ ∞ :=
  ne_top_of_le_ne_top hfin <| mutualInfoRV_comp_le measurable_coordY.aemeasurable
    (measurable_coordA.prodMk measurable_coordB).aemeasurable measurable_id measurable_fst

omit [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace C] [Nonempty C]
  [StandardBorelSpace S] [Nonempty S] in
private lemma mutualInfoRV_coordY_coordB_ne_top_of_pair' {P : Measure (Y × C × S)}
    [IsProbabilityMeasure P]
    (hfin : mutualInfoRV coordY (fun z ↦ (coordA z, coordB z)) P ≠ ∞) :
    mutualInfoRV coordY coordB P ≠ ∞ :=
  ne_top_of_le_ne_top hfin <| mutualInfoRV_comp_le measurable_coordY.aemeasurable
    (measurable_coordA.prodMk measurable_coordB).aemeasurable measurable_id measurable_snd

omit [StandardBorelSpace C] [Nonempty C] in
/-- Under general-space FIIF (`IsFIIFMeas P`), $\mathrm{Uni}_P(Y : S \mid C) = 0$. -/
theorem brojaUniqueInfoSecond_eq_zero_of_isFIIFMeas {P : Measure (Y × C × S)}
    [IsProbabilityMeasure P] (hFIIF : IsFIIFMeas P) :
    brojaUniqueInfoSecond P = 0 := by
  have h0 : brojaUniqueInfoENN (P.map swapAB) = 0 :=
    le_zero_iff.mp ((brojaUniqueInfo_le_condMutualInfoMeasure (P.map swapAB)).trans_eq
      ((condMutualInfoRV_coordY_coordB_coordA_eq P).symm.trans ((isFIIFMeas_iff P).1 hFIIF)))
  rw [brojaUniqueInfoSecond_def, brojaUniqueInfo_def, h0, ENNReal.toReal_zero]

/-- Under general-space FIIF (`IsFIIFMeas P`) with finite marginal mutual informations,
$\mathrm{Red}_P(Y : C, S) = I_P(Y; S)$. -/
theorem brojaRedundantInfo_eq_mutualInfo_of_isFIIFMeas {P : Measure (Y × C × S)}
    [IsProbabilityMeasure P]
    (hA_fin : mutualInfoRV coordY coordA P ≠ ∞)
    (hB_fin : mutualInfoRV coordY coordB P ≠ ∞)
    (hFIIF : IsFIIFMeas P) :
    brojaRedundantInfo P = (mutualInfoRV coordY coordB P).toReal := by
  rw [brojaRedundantInfo_eq_sub_second P hA_fin hB_fin,
    brojaUniqueInfoSecond_eq_zero_of_isFIIFMeas hFIIF, sub_zero]

/-- Under general-space FIIF (`IsFIIFMeas P`) with $I_P(Y; (C, S)) < \infty$,
$\mathrm{Syn}_P(Y : C, S) = 0$. -/
theorem brojaSynergyInfo_eq_zero_of_isFIIFMeas {P : Measure (Y × C × S)}
    [IsProbabilityMeasure P]
    (hfin : mutualInfoRV coordY (fun z ↦ (coordA z, coordB z)) P ≠ ∞)
    (hFIIF : IsFIIFMeas P) :
    brojaSynergyInfo P = 0 := by
  rw [brojaSynergyInfo_eq_sub_second P hfin, (isFIIFMeas_iff P).1 hFIIF, ENNReal.toReal_zero,
    brojaUniqueInfoSecond_eq_zero_of_isFIIFMeas hFIIF, sub_self]

/-- Under general-space FIIF (`IsFIIFMeas P`) with finite marginal mutual informations,
$\mathrm{Uni}_P(Y : C \mid S) = I_P(Y; C) - I_P(Y; S)$. -/
theorem brojaUniqueInfo_eq_sub_of_isFIIFMeas {P : Measure (Y × C × S)}
    [IsProbabilityMeasure P]
    (hA_fin : mutualInfoRV coordY coordA P ≠ ∞)
    (hB_fin : mutualInfoRV coordY coordB P ≠ ∞)
    (hFIIF : IsFIIFMeas P) :
    brojaUniqueInfo P =
      (mutualInfoRV coordY coordA P).toReal - (mutualInfoRV coordY coordB P).toReal := by
  linarith [toReal_mutualInfoRV_coordY_coordA_eq P,
    brojaRedundantInfo_eq_mutualInfo_of_isFIIFMeas hA_fin hB_fin hFIIF]

/-- Under general-space FIIF (`IsFIIFMeas P`) with finite marginal mutual informations,
$I_P(Y; S) \le I_P(Y; C)$. -/
theorem toReal_mutualInfoRV_second_le_first_of_isFIIFMeas {P : Measure (Y × C × S)}
    [IsProbabilityMeasure P]
    (hA_fin : mutualInfoRV coordY coordA P ≠ ∞)
    (hB_fin : mutualInfoRV coordY coordB P ≠ ∞)
    (hFIIF : IsFIIFMeas P) :
    (mutualInfoRV coordY coordB P).toReal ≤ (mutualInfoRV coordY coordA P).toReal := by
  linarith [brojaUniqueInfo_nonneg P,
    brojaUniqueInfo_eq_sub_of_isFIIFMeas hA_fin hB_fin hFIIF]

/-- Under general-space FIIF (`IsFIIFMeas P`) with finite marginal mutual informations,
$\mathrm{Red}_P(Y : C, S) > 0 \iff \neg (Y \perp_P S)$. -/
theorem brojaRedundantInfo_pos_iff_of_isFIIFMeas {P : Measure (Y × C × S)}
    [IsProbabilityMeasure P]
    (hA_fin : mutualInfoRV coordY coordA P ≠ ∞)
    (hB_fin : mutualInfoRV coordY coordB P ≠ ∞)
    (hFIIF : IsFIIFMeas P) :
    0 < brojaRedundantInfo P ↔ ¬ (coordY ⟂ᵢ[P] coordB) := by
  rw [brojaRedundantInfo_eq_mutualInfo_of_isFIIFMeas hA_fin hB_fin hFIIF,
    ← mutualInfoRV_eq_zero_iff_indepFun measurable_coordY.aemeasurable
      measurable_coordB.aemeasurable]
  exact ⟨fun hpos h0 ↦ by simp [h0] at hpos, fun hne ↦ ENNReal.toReal_pos hne hB_fin⟩

/-- **Combined general-space FIIF PID characterization**: under
`IsFIIFMeas P` and $I_P(Y; (C, S)) < \infty$, $\mathrm{Uni}_P(Y : S \mid C) = 0$,
$\mathrm{Red}_P(Y : C, S) = I_P(Y; S)$, $\mathrm{Syn}_P(Y : C, S) = 0$,
$I_P(Y; S) \le I_P(Y; C)$, and $\mathrm{Red}_P(Y : C, S) > 0 \iff \neg(Y \perp_P S)$. -/
theorem lemma1_fiif_meas {P : Measure (Y × C × S)} [IsProbabilityMeasure P]
    (hfin : mutualInfoRV coordY (fun z ↦ (coordA z, coordB z)) P ≠ ∞)
    (hFIIF : IsFIIFMeas P) :
    brojaUniqueInfoSecond P = 0 ∧
      brojaRedundantInfo P = (mutualInfoRV coordY coordB P).toReal ∧
      brojaSynergyInfo P = 0 ∧
      (mutualInfoRV coordY coordB P).toReal ≤ (mutualInfoRV coordY coordA P).toReal ∧
      (0 < brojaRedundantInfo P ↔ ¬ (coordY ⟂ᵢ[P] coordB)) :=
  have hA_fin := mutualInfoRV_coordY_coordA_ne_top_of_pair' hfin
  have hB_fin := mutualInfoRV_coordY_coordB_ne_top_of_pair' hfin
  ⟨brojaUniqueInfoSecond_eq_zero_of_isFIIFMeas hFIIF,
    brojaRedundantInfo_eq_mutualInfo_of_isFIIFMeas hA_fin hB_fin hFIIF,
    brojaSynergyInfo_eq_zero_of_isFIIFMeas hfin hFIIF,
    toReal_mutualInfoRV_second_le_first_of_isFIIFMeas hA_fin hB_fin hFIIF,
    brojaRedundantInfo_pos_iff_of_isFIIFMeas hA_fin hB_fin hFIIF⟩

/-- Random-variable formulation of general-space **Lemma 1**: under
`IsFIIFRVMeas y c s P` and $I_P(y; (c, s)) < \infty$, $\mathrm{Uni}_P(y : s \mid c) = 0$,
$\mathrm{Red}_P(y : c, s) = I_P(y; s)$, and $\mathrm{Syn}_P(y : c, s) = 0$. -/
theorem lemma1_fiif_meas_rv {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] (hy : AEMeasurable y P) (hc : AEMeasurable c P)
    (hs : AEMeasurable s P) (hfin : mutualInfoRV y (fun ω ↦ (c ω, s ω)) P ≠ ∞)
    (hFIIF : IsFIIFRVMeas y c s P) :
    brojaUniqueInfoSecondRV y c s P = 0 ∧
      brojaRedundantInfoRV y c s P = (mutualInfoRV y s P).toReal ∧
      brojaSynergyInfoRV y c s P = 0 := by
  have _ : IsProbabilityMeasure (jointLaw y c s P) := by rw [jointLaw_def]; infer_instance
  have hF : IsFIIFMeas (jointLaw y c s P) := (isFIIFRVMeas_iff_jointLaw hy hc hs).1 hFIIF
  have hpair : mutualInfoRV coordY (fun z ↦ (coordA z, coordB z)) (jointLaw y c s P) =
      mutualInfoRV y (fun ω ↦ (c ω, s ω)) P := by
    rw [mutualInfoRV_def, mutualInfoRV_def, jointLaw_def,
      AEMeasurable.map_map_of_aemeasurable
        (measurable_coordY.prodMk (measurable_coordA.prodMk measurable_coordB)).aemeasurable
        (hy.prodMk (hc.prodMk hs))]
    rfl
  have hmiB : mutualInfoRV coordY coordB (jointLaw y c s P) = mutualInfoRV y s P := by
    rw [mutualInfoRV_def, mutualInfoRV_def, jointLaw_def,
      AEMeasurable.map_map_of_aemeasurable (measurable_coordY.prodMk measurable_coordB).aemeasurable
        (hy.prodMk (hc.prodMk hs))]
    rfl
  obtain ⟨hU2, hRed, hSyn, _, _⟩ := lemma1_fiif_meas (hpair ▸ hfin) hF
  rw [brojaUniqueInfoSecondRV_eq_brojaUniqueInfoSecond_jointLaw hy hc hs,
    brojaRedundantInfoRV_def, brojaSynergyInfoRV_def]
  exact ⟨hU2, hRed.trans (congrArg ENNReal.toReal hmiB), hSyn⟩

end GeneralFIIFPIDCharacterization

section GeneralPIIFUniqueOrdering

variable {Ω Y C S : Type*} [MeasurableSpace Ω]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
  [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]

omit [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace C] [Nonempty C]
  [StandardBorelSpace S] [Nonempty S] in
private lemma mutualInfoRV_coordY_coordA_jointLaw {y : Ω → Y} {c : Ω → C} {s : Ω → S}
    {P : Measure Ω} (hy : AEMeasurable y P) (hc : AEMeasurable c P) (hs : AEMeasurable s P) :
    mutualInfoRV coordY coordA (jointLaw y c s P) = mutualInfoRV y c P := by
  rw [mutualInfoRV_def, mutualInfoRV_def, jointLaw_def,
    AEMeasurable.map_map_of_aemeasurable (measurable_coordY.prodMk measurable_coordA).aemeasurable
      (hy.prodMk (hc.prodMk hs))]
  rfl

omit [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace C] [Nonempty C]
  [StandardBorelSpace S] [Nonempty S] in
private lemma mutualInfoRV_coordY_coordB_jointLaw {y : Ω → Y} {c : Ω → C} {s : Ω → S}
    {P : Measure Ω} (hy : AEMeasurable y P) (hc : AEMeasurable c P) (hs : AEMeasurable s P) :
    mutualInfoRV coordY coordB (jointLaw y c s P) = mutualInfoRV y s P := by
  rw [mutualInfoRV_def, mutualInfoRV_def, jointLaw_def,
    AEMeasurable.map_map_of_aemeasurable (measurable_coordY.prodMk measurable_coordB).aemeasurable
      (hy.prodMk (hc.prodMk hs))]
  rfl

/-- General-space exact difference identity:
$\mathrm{Uni}_P(Y : S \mid C) - \mathrm{Uni}_P(Y : C \mid S) = I_P(Y; S) - I_P(Y; C)$. -/
theorem brojaUniqueInfoSecond_sub_brojaUniqueInfo_meas (P : Measure (Y × C × S))
    [IsProbabilityMeasure P]
    (hA_fin : mutualInfoRV coordY coordA P ≠ ∞)
    (hB_fin : mutualInfoRV coordY coordB P ≠ ∞) :
    brojaUniqueInfoSecond P - brojaUniqueInfo P =
      (mutualInfoRV coordY coordB P).toReal - (mutualInfoRV coordY coordA P).toReal := by
  linarith [toReal_mutualInfoRV_coordY_coordA_eq P,
    toReal_mutualInfoRV_coordY_coordB_eq P hA_fin hB_fin]

/-- General-space spurious-dominant unique information equivalence. -/
theorem brojaUniqueInfo_lt_brojaUniqueInfoSecond_iff_meas (P : Measure (Y × C × S))
    [IsProbabilityMeasure P]
    (hA_fin : mutualInfoRV coordY coordA P ≠ ∞)
    (hB_fin : mutualInfoRV coordY coordB P ≠ ∞) :
    brojaUniqueInfo P < brojaUniqueInfoSecond P ↔
      (mutualInfoRV coordY coordA P).toReal < (mutualInfoRV coordY coordB P).toReal := by
  constructor <;> intro h <;>
    linarith [brojaUniqueInfoSecond_sub_brojaUniqueInfo_meas P hA_fin hB_fin]

/-- General-space balanced unique information equivalence. -/
theorem brojaUniqueInfoSecond_eq_brojaUniqueInfo_iff_meas (P : Measure (Y × C × S))
    [IsProbabilityMeasure P]
    (hA_fin : mutualInfoRV coordY coordA P ≠ ∞)
    (hB_fin : mutualInfoRV coordY coordB P ≠ ∞) :
    brojaUniqueInfoSecond P = brojaUniqueInfo P ↔
      (mutualInfoRV coordY coordB P).toReal = (mutualInfoRV coordY coordA P).toReal := by
  constructor <;> intro h <;>
    linarith [brojaUniqueInfoSecond_sub_brojaUniqueInfo_meas P hA_fin hB_fin]

/-- General-space causal-dominant unique information equivalence. -/
theorem brojaUniqueInfoSecond_lt_brojaUniqueInfo_iff_meas (P : Measure (Y × C × S))
    [IsProbabilityMeasure P]
    (hA_fin : mutualInfoRV coordY coordA P ≠ ∞)
    (hB_fin : mutualInfoRV coordY coordB P ≠ ∞) :
    brojaUniqueInfoSecond P < brojaUniqueInfo P ↔
      (mutualInfoRV coordY coordB P).toReal < (mutualInfoRV coordY coordA P).toReal := by
  constructor <;> intro h <;>
    linarith [brojaUniqueInfoSecond_sub_brojaUniqueInfo_meas P hA_fin hB_fin]

/-- Random-variable general-space difference identity. -/
theorem brojaUniqueInfoSecondRV_sub_brojaUniqueInfoRV_meas
    {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hc : AEMeasurable c P) (hs : AEMeasurable s P)
    (hC_fin : mutualInfoRV y c P ≠ ∞) (hS_fin : mutualInfoRV y s P ≠ ∞) :
    brojaUniqueInfoSecondRV y c s P - brojaUniqueInfoRV y c s P =
      (mutualInfoRV y s P).toReal - (mutualInfoRV y c P).toReal := by
  have _ : IsProbabilityMeasure (jointLaw y c s P) := by rw [jointLaw_def]; infer_instance
  have hA := mutualInfoRV_coordY_coordA_jointLaw hy hc hs
  have hB := mutualInfoRV_coordY_coordB_jointLaw hy hc hs
  rw [brojaUniqueInfoSecondRV_eq_brojaUniqueInfoSecond_jointLaw hy hc hs,
    brojaUniqueInfoRV_def,
    brojaUniqueInfoSecond_sub_brojaUniqueInfo_meas (jointLaw y c s P)
      (hA ▸ hC_fin) (hB ▸ hS_fin), hA, hB]

/-- Random-variable general-space spurious-dominant unique information equivalence. -/
theorem brojaUniqueInfoRV_lt_brojaUniqueInfoSecondRV_iff_meas
    {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hc : AEMeasurable c P) (hs : AEMeasurable s P)
    (hC_fin : mutualInfoRV y c P ≠ ∞) (hS_fin : mutualInfoRV y s P ≠ ∞) :
    brojaUniqueInfoRV y c s P < brojaUniqueInfoSecondRV y c s P ↔
      (mutualInfoRV y c P).toReal < (mutualInfoRV y s P).toReal := by
  constructor <;> intro h <;>
    linarith [brojaUniqueInfoSecondRV_sub_brojaUniqueInfoRV_meas hy hc hs hC_fin hS_fin]

/-- Random-variable general-space balanced unique information equivalence. -/
theorem brojaUniqueInfoSecondRV_eq_brojaUniqueInfoRV_iff_meas
    {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hc : AEMeasurable c P) (hs : AEMeasurable s P)
    (hC_fin : mutualInfoRV y c P ≠ ∞) (hS_fin : mutualInfoRV y s P ≠ ∞) :
    brojaUniqueInfoSecondRV y c s P = brojaUniqueInfoRV y c s P ↔
      (mutualInfoRV y s P).toReal = (mutualInfoRV y c P).toReal := by
  constructor <;> intro h <;>
    linarith [brojaUniqueInfoSecondRV_sub_brojaUniqueInfoRV_meas hy hc hs hC_fin hS_fin]

/-- Random-variable general-space causal-dominant unique information equivalence. -/
theorem brojaUniqueInfoSecondRV_lt_brojaUniqueInfoRV_iff_meas
    {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hc : AEMeasurable c P) (hs : AEMeasurable s P)
    (hC_fin : mutualInfoRV y c P ≠ ∞) (hS_fin : mutualInfoRV y s P ≠ ∞) :
    brojaUniqueInfoSecondRV y c s P < brojaUniqueInfoRV y c s P ↔
      (mutualInfoRV y s P).toReal < (mutualInfoRV y c P).toReal := by
  constructor <;> intro h <;>
    linarith [brojaUniqueInfoSecondRV_sub_brojaUniqueInfoRV_meas hy hc hs hC_fin hS_fin]

omit [StandardBorelSpace C] [Nonempty C] in
/-- Positive spurious unique information $\mathrm{Uni}_P(Y : S \mid C) > 0$ implies
`IsPIIFMeas P` without any extra finiteness hypothesis. -/
theorem isPIIFMeas_of_brojaUniqueInfoSecond_pos {P : Measure (Y × C × S)}
    [IsProbabilityMeasure P] (hpos : 0 < brojaUniqueInfoSecond P) :
    IsPIIFMeas P := by
  have hne_enn : brojaUniqueInfoENN (P.map swapAB) ≠ 0 := fun h0 ↦ by
    rw [brojaUniqueInfoSecond_def, brojaUniqueInfo_def, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [isPIIFMeas_iff, pos_iff_ne_zero, condMutualInfoRV_coordY_coordB_coordA_eq P]
  intro h0
  exact hne_enn (le_zero_iff.mp ((brojaUniqueInfo_le_condMutualInfoMeasure (P.map swapAB)).trans_eq
    h0))

/-- Whenever $I_P(Y; C) < I_P(Y; S)$ with finite marginal mutual informations, $P$ satisfies
`IsPIIFMeas P` and $\mathrm{Uni}_P(Y : C \mid S) < \mathrm{Uni}_P(Y : S \mid C)$. -/
theorem isPIIFMeas_of_mutualInfo_first_lt_second {P : Measure (Y × C × S)}
    [IsProbabilityMeasure P]
    (hA_fin : mutualInfoRV coordY coordA P ≠ ∞)
    (hB_fin : mutualInfoRV coordY coordB P ≠ ∞)
    (hlt : (mutualInfoRV coordY coordA P).toReal < (mutualInfoRV coordY coordB P).toReal) :
    IsPIIFMeas P ∧ brojaUniqueInfo P < brojaUniqueInfoSecond P := by
  have huni := (brojaUniqueInfo_lt_brojaUniqueInfoSecond_iff_meas P hA_fin hB_fin).2 hlt
  exact ⟨isPIIFMeas_of_brojaUniqueInfoSecond_pos
    (lt_of_le_of_lt (brojaUniqueInfo_nonneg P) huni), huni⟩

end GeneralPIIFUniqueOrdering

/-! ### 4. Noiseless vs. Noisy PIIF Structural Causal Model Clarification -/

section NoiselessVsNoisyPIIFSCM

/-- A deterministic labeling equation $y = f_{\mathrm{inv}} \circ c$ can never satisfy `IsPIIFRV`
on finite discrete spaces; exogenous label noise is strictly necessary for PIIF. -/
theorem not_isPIIFRV_of_eq_comp {Ω Y C S : Type*} [MeasurableSpace Ω]
    [Fintype Y] [Fintype C] [Fintype S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω} [IsProbabilityMeasure P]
    {fInv : C → Y} (hc : AEMeasurable c P) (hs : AEMeasurable s P) (hy_eq : y = fInv ∘ c) :
    ¬ IsPIIFRV y c s P := by
  subst hy_eq
  exact not_isPIIFRV_of_isFIIFRV (isFIIFRV_comp_left fInv hc hs)

/-- A measurable deterministic labeling equation $y = f_{\mathrm{inv}} \circ c$ can never satisfy
`IsPIIFRVMeas` on general standard Borel spaces; exogenous label noise is strictly necessary for
PIIF. -/
theorem not_isPIIFRVMeas_of_eq_comp {Ω Y C S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace C] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω} [IsProbabilityMeasure P]
    {fInv : C → Y} (hfInv : Measurable fInv) (hc : AEMeasurable c P) (hs : AEMeasurable s P)
    (hy_eq : y = fInv ∘ c) :
    ¬ IsPIIFRVMeas y c s P := by
  subst hy_eq
  exact not_isPIIFRVMeas_of_isFIIFRVMeas (isFIIFRVMeas_comp_left fInv hfInv hc hs)

/-- **Noisy PIIF SCM witness**: when exogenous label noise $N_Y$ is included via
$Y = f_{\mathrm{inv}}(C, N_Y) = C \oplus N_Y$ and $S = f_{\mathrm{spu}}(Y, E) = Y \land E$ with
mutually independent uniform coins $(C, N_Y, E)$ on $\mathrm{Fin}\,3 \to \mathrm{Bool}$, the
resulting SCM satisfies `IsPIIFRV Y C S P` ($I_P(Y; S \mid C) > 0$). -/
theorem exists_noisy_piif_scm_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (C N_Y E Y S : Ω → Bool) (fInv fSpu : Bool → Bool → Bool),
      Measurable C ∧ Measurable N_Y ∧ Measurable E ∧
        iIndepFun ![C, N_Y, E] P ∧
        (∀ ω, Y ω = fInv (C ω) (N_Y ω)) ∧ (∀ ω, S ω = fSpu (Y ω) (E ω)) ∧
        IsPIIFRV Y C S P := by
  let Ω := Fin 3 → Bool
  let μ : Fin 3 → Measure Bool := fun _ ↦ (PMF.uniformFintype Bool).toMeasure
  let P : Measure Ω := Measure.pi μ
  let C : Ω → Bool := fun ω ↦ ω 0
  let N_Y : Ω → Bool := fun ω ↦ ω 1
  let E : Ω → Bool := fun ω ↦ ω 2
  let fInv : Bool → Bool → Bool := bne
  let fSpu : Bool → Bool → Bool := and
  let Y : Ω → Bool := fun ω ↦ fInv (C ω) (N_Y ω)
  let S : Ω → Bool := fun ω ↦ fSpu (Y ω) (E ω)
  have hind : iIndepFun ![C, N_Y, E] P := by
    have hpi := iIndepFun_pi (μ := μ) (X := fun _ (b : Bool) ↦ b)
      fun _ ↦ measurable_id.aemeasurable
    have heq : (![C, N_Y, E] : Fin 3 → Ω → Bool) = fun i ω ↦ ω i := by
      ext i ω; fin_cases i <;> rfl
    simpa only [heq] using hpi
  have hP_sing : ∀ ω : Ω, P.real {ω} = 8⁻¹ := fun ω ↦ by
    rw [Measure.real, Measure.pi_singleton, Fin.prod_univ_three]
    have hm : ∀ i : Fin 3, (μ i) {ω i} = 2⁻¹ := fun i ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformFintype_apply, Fintype.card_bool]
      norm_num
    rw [hm 0, hm 1, hm 2, ENNReal.toReal_mul, ENNReal.toReal_mul]
    norm_num
  have hPIIF : IsPIIFRV Y C S P := by
    rw [isPIIFRV_iff]
    refine lt_of_le_of_ne (condMutualInfoRVReal_nonneg Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable) (Ne.symm fun h0 ↦ ?_)
    have hspec := (condMutualInfoRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).1 h0
      false true true
    rw [measureReal_eq_sum_singleton, measureReal_eq_sum_singleton,
      measureReal_eq_sum_singleton, measureReal_eq_sum_singleton] at hspec
    simp only [Set.indicator, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      hP_sing] at hspec
    rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter,
      ← Finset.sum_filter] at hspec
    simp only [Finset.sum_const, nsmul_eq_mul] at hspec
    have h1 : (Finset.univ.filter fun ω : Ω ↦
        Y ω = false ∧ S ω = true ∧ C ω = true).card = 0 := by decide
    have h2 : (Finset.univ.filter fun ω : Ω ↦ C ω = true).card = 4 := by decide
    have h3 : (Finset.univ.filter fun ω : Ω ↦ Y ω = false ∧ C ω = true).card = 2 := by decide
    have h4 : (Finset.univ.filter fun ω : Ω ↦ S ω = true ∧ C ω = true).card = 1 := by decide
    rw [h1, h2, h3, h4] at hspec
    norm_num at hspec
  exact ⟨Ω, inferInstance, P, inferInstance, C, N_Y, E, Y, S, fInv, fSpu,
    Measurable.of_discrete, Measurable.of_discrete, Measurable.of_discrete, hind,
    fun _ ↦ rfl, fun _ ↦ rfl, hPIIF⟩

end NoiselessVsNoisyPIIFSCM

end Papers.arxiv_2512_06154

end
