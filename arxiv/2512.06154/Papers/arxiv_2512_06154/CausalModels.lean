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

public import Papers.arxiv_2512_06154.PID

/-!
# FIIF and PIIF Structural Causal Models and Discrete PID Characterizations

Formalization of the finite discrete Structural Causal Models (SCMs) for out-of-distribution (OOD)
graph generation under distribution shifts — Fully Informative Invariant Features (FIIF) and
Partially Informative Invariant Features (PIIF) — together with their Partial Information
Decomposition (PID) characterizations (Lemma 1 and Lemma 2), concrete `Bool` witnesses, and the
decomposition of marginal mutual information objectives from Sections 2 and 3 of Halder,
Dissanayake, and Dutta (`arXiv:2512.06154v1`).

General standard-Borel FIIF/PIIF models and noiseless-vs.-noisy PIIF SCM results are developed in
`Papers.arxiv_2512_06154.GeneralCausalModels`, and continuous Gaussian / Rademacher-Gaussian
FIIF and PIIF examples are developed in `Papers.arxiv_2512_06154.GaussianCausalExamples`.

## Main declarations

- `IsFIIF`, `IsFIIFRV`, `IsPIIF`, `IsPIIFRV`, `condMutualInfoRVReal_coordY_coordB_coordA_jointLaw`,
  `isFIIFRV_iff_jointLaw`, `isPIIFRV_iff_jointLaw`, `isPIIF_iff_not_isFIIF`, `isFIIF_or_isPIIF`:
  finite discrete FIIF/PIIF definitions, joint-law bridges, and FIIF/PIIF dichotomy.
- `isFIIFRV_comp_left`, `isFIIFRV_of_scm_eq`, `condMutualInfoRVReal_comp_second_le`,
  `isFIIFRV_subgraph_of_inv_subgraph`, `isFIIFRV_subgraph_of_injective`:
  structural causal equation sufficiency ($Y = f_{\mathrm{inv}}(C)$, $S = f_{\mathrm{spu}}(C, E)$),
  conditional data processing, and preservation under injective subgraph generators.
- `brojaUniqueInfoSecond_eq_zero_of_isFIIF`, `brojaRedundantInfo_eq_mutualInfo_of_isFIIF`,
  `brojaSynergyInfo_eq_zero_of_isFIIF`, `brojaUniqueInfo_eq_sub_of_isFIIF`,
  `toReal_mutualInfoRV_second_le_first_of_isFIIF`, `lemma1_fiif`, `lemma1_fiif_rv`,
  `mutualInfo_add_mutualInfo_eq_rig_add_uniqueSecond`, `exists_fiif_unique_zero_and_redundant_pos`:
  discrete FIIF PID characterizations (Lemma 1), CIGAv2 vs. RIG decomposition, and `Bool` witness.
- `brojaUniqueInfoSecond_sub_brojaUniqueInfo`, `brojaUniqueInfo_lt_brojaUniqueInfoSecond_iff`,
  `brojaUniqueInfoSecond_eq_brojaUniqueInfo_iff`, `brojaUniqueInfoSecond_lt_brojaUniqueInfo_iff`,
  `isPIIF_of_brojaUniqueInfoSecond_pos`, `isPIIF_of_mutualInfo_first_lt_second`,
  `exists_piif_spurious_dominant`, `exists_piif_balanced`, `exists_piif_causal_dominant`,
  `exists_piif_three_regimes`:
  discrete PIIF unique-information ordering (Lemma 2) and concrete `Bool` three-regime witnesses.

## Source correspondence

In `main.tex`:
- Section 2 (`\label{sec:preliminaries}`, lines 205–217) and Figure 3:
  `IsFIIF`, `IsFIIFRV`, `IsPIIF`, `IsPIIFRV`, `isFIIFRV_of_scm_eq`,
  `isFIIFRV_subgraph_of_injective`.
- Section 3, Lemma 1 (`\label{lemma:FIIF}`, lines 268–282):
  `lemma1_fiif`, `lemma1_fiif_rv`, `exists_fiif_unique_zero_and_redundant_pos`,
  `mutualInfo_add_mutualInfo_eq_rig_add_uniqueSecond`.
- Section 3, Lemma 2 (`\label{lemma:PIIF}`, lines 284–294):
  `brojaUniqueInfoSecond_sub_brojaUniqueInfo`, `brojaUniqueInfo_lt_brojaUniqueInfoSecond_iff`,
  `brojaUniqueInfoSecond_eq_brojaUniqueInfo_iff`, `brojaUniqueInfoSecond_lt_brojaUniqueInfo_iff`,
  `isPIIF_of_brojaUniqueInfoSecond_pos`, `exists_piif_three_regimes`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2512_06154

/-! ### 1. Structural Causal Models for OOD Graph Generation (FIIF and PIIF) -/

section CausalModelDefinitions

variable {Ω Y C S : Type*} [MeasurableSpace Ω]
  [Fintype Y] [Fintype C] [Fintype S]
  [MeasurableSpace Y] [MeasurableSpace C] [MeasurableSpace S]

/-- **Fully Informative Invariant Features (FIIF)** on a joint distribution $P$ over
$Y \times C \times S$: the invariant part $C$ is fully informative of the target $Y$, so $Y$ and
the spurious part $S$ are conditionally independent given $C$ ($I_P(Y; S \mid C) = 0$). -/
def IsFIIF (P : Measure (Y × C × S)) : Prop :=
  condMutualInfoRVReal coordY coordB coordA P = 0
/-- Definitional unfolding of `IsFIIF`. -/
lemma isFIIF_def (P : Measure (Y × C × S)) :
    IsFIIF P = (condMutualInfoRVReal coordY coordB coordA P = 0) := by rfl
/-- Characterization of `IsFIIF` as vanishing conditional mutual information
$I_P(Y; S \mid C) = 0$. -/
@[simp, grind =] theorem isFIIF_iff (P : Measure (Y × C × S)) :
    IsFIIF P ↔ condMutualInfoRVReal coordY coordB coordA P = 0 := by rfl

/-- Random-variable formulation of **Fully Informative Invariant Features (FIIF)** for target
$y : \Omega \to Y$, invariant latent variable $c : \Omega \to C$, and spurious latent variable
$s : \Omega \to S$ on $(\Omega, P)$: $I_P(y; s \mid c) = 0$. -/
def IsFIIFRV (y : Ω → Y) (c : Ω → C) (s : Ω → S) (P : Measure Ω) : Prop :=
  condMutualInfoRVReal y s c P = 0
/-- Definitional unfolding of `IsFIIFRV`. -/
lemma isFIIFRV_def (y : Ω → Y) (c : Ω → C) (s : Ω → S) (P : Measure Ω) :
    IsFIIFRV y c s P = (condMutualInfoRVReal y s c P = 0) := by rfl
/-- Characterization of `IsFIIFRV` as vanishing conditional mutual information
$I_P(y; s \mid c) = 0$. -/
@[simp, grind =] theorem isFIIFRV_iff (y : Ω → Y) (c : Ω → C) (s : Ω → S) (P : Measure Ω) :
    IsFIIFRV y c s P ↔ condMutualInfoRVReal y s c P = 0 := by rfl

/-- **Partially Informative Invariant Features (PIIF)** on a joint distribution $P$ over
$Y \times C \times S$: the target $Y$ and spurious variable $S$ are conditionally dependent given
the invariant variable $C$ ($I_P(Y; S \mid C) > 0$). -/
def IsPIIF (P : Measure (Y × C × S)) : Prop :=
  0 < condMutualInfoRVReal coordY coordB coordA P
/-- Definitional unfolding of `IsPIIF`. -/
lemma isPIIF_def (P : Measure (Y × C × S)) :
    IsPIIF P = (0 < condMutualInfoRVReal coordY coordB coordA P) := by rfl
/-- Characterization of `IsPIIF` as strictly positive conditional mutual information
$I_P(Y; S \mid C) > 0$. -/
@[simp, grind =] theorem isPIIF_iff (P : Measure (Y × C × S)) :
    IsPIIF P ↔ 0 < condMutualInfoRVReal coordY coordB coordA P := by rfl

/-- Random-variable formulation of **Partially Informative Invariant Features (PIIF)** for target
$y : \Omega \to Y$, invariant latent variable $c : \Omega \to C$, and spurious latent variable
$s : \Omega \to S$ on $(\Omega, P)$: $I_P(y; s \mid c) > 0$. -/
def IsPIIFRV (y : Ω → Y) (c : Ω → C) (s : Ω → S) (P : Measure Ω) : Prop :=
  0 < condMutualInfoRVReal y s c P
/-- Definitional unfolding of `IsPIIFRV`. -/
lemma isPIIFRV_def (y : Ω → Y) (c : Ω → C) (s : Ω → S) (P : Measure Ω) :
    IsPIIFRV y c s P = (0 < condMutualInfoRVReal y s c P) := by rfl
/-- Characterization of `IsPIIFRV` as strictly positive conditional mutual information
$I_P(y; s \mid c) > 0$. -/
@[simp, grind =] theorem isPIIFRV_iff (y : Ω → Y) (c : Ω → C) (s : Ω → S) (P : Measure Ω) :
    IsPIIFRV y c s P ↔ 0 < condMutualInfoRVReal y s c P := by rfl

/-- Conditional mutual information $I(Y; S \mid C)$ under `jointLaw y c s P` agrees with the
random-variable conditional mutual information `condMutualInfoRVReal y s c P`. -/
theorem condMutualInfoRVReal_coordY_coordB_coordA_jointLaw
    {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω}
    (hy : AEMeasurable y P) (hc : AEMeasurable c P) (hs : AEMeasurable s P) :
    condMutualInfoRVReal coordY coordB coordA (jointLaw y c s P) =
      condMutualInfoRVReal y s c P := by
  have htriple : AEMeasurable (fun ω ↦ (y ω, c ω, s ω)) P := hy.prodMk (hc.prodMk hs)
  rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def,
    condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def,
    condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def, jointLaw_def,
    AEMeasurable.map_map_of_aemeasurable
      (measurable_coordY.prodMk measurable_coordA).aemeasurable htriple,
    AEMeasurable.map_map_of_aemeasurable
      (measurable_coordB.prodMk measurable_coordA).aemeasurable htriple,
    AEMeasurable.map_map_of_aemeasurable
      ((measurable_coordY.prodMk measurable_coordB).prodMk measurable_coordA).aemeasurable
      htriple]
  rfl
/-- Conditional mutual information $I(Y; C \mid S)$ under `jointLaw y c s P` agrees with the
random-variable conditional mutual information `condMutualInfoRVReal y c s P`. -/
theorem condMutualInfoRVReal_coordY_coordA_coordB_jointLaw
    {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω}
    (hy : AEMeasurable y P) (hc : AEMeasurable c P) (hs : AEMeasurable s P) :
    condMutualInfoRVReal coordY coordA coordB (jointLaw y c s P) =
      condMutualInfoRVReal y c s P := by
  have htriple : AEMeasurable (fun ω ↦ (y ω, c ω, s ω)) P := hy.prodMk (hc.prodMk hs)
  rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def,
    condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def,
    condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def, jointLaw_def,
    AEMeasurable.map_map_of_aemeasurable
      (measurable_coordY.prodMk measurable_coordB).aemeasurable htriple,
    AEMeasurable.map_map_of_aemeasurable
      (measurable_coordA.prodMk measurable_coordB).aemeasurable htriple,
    AEMeasurable.map_map_of_aemeasurable
      ((measurable_coordY.prodMk measurable_coordA).prodMk measurable_coordB).aemeasurable
      htriple]
  rfl
/-- Equivalence between `IsFIIFRV y c s P` and `IsFIIF (jointLaw y c s P)`. -/
theorem isFIIFRV_iff_jointLaw {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω}
    (hy : AEMeasurable y P) (hc : AEMeasurable c P) (hs : AEMeasurable s P) :
    IsFIIFRV y c s P ↔ IsFIIF (jointLaw y c s P) := by
  rw [isFIIFRV_iff, isFIIF_iff, condMutualInfoRVReal_coordY_coordB_coordA_jointLaw hy hc hs]
/-- Equivalence between `IsPIIFRV y c s P` and `IsPIIF (jointLaw y c s P)`. -/
theorem isPIIFRV_iff_jointLaw {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω}
    (hy : AEMeasurable y P) (hc : AEMeasurable c P) (hs : AEMeasurable s P) :
    IsPIIFRV y c s P ↔ IsPIIF (jointLaw y c s P) := by
  rw [isPIIFRV_iff, isPIIF_iff, condMutualInfoRVReal_coordY_coordB_coordA_jointLaw hy hc hs]
/-- Mutual exclusion of FIIF and PIIF: a joint distribution satisfying `IsFIIF` cannot satisfy
`IsPIIF`. -/
theorem not_isPIIF_of_isFIIF {P : Measure (Y × C × S)} (h : IsFIIF P) : ¬ IsPIIF P := by
  rw [isPIIF_iff, (isFIIF_iff P).1 h]; exact lt_irrefl 0
/-- Mutual exclusion of PIIF and FIIF: a joint distribution satisfying `IsPIIF` cannot satisfy
`IsFIIF`. -/
theorem not_isFIIF_of_isPIIF {P : Measure (Y × C × S)} (h : IsPIIF P) : ¬ IsFIIF P :=
  fun hF ↦ not_isPIIF_of_isFIIF hF h
/-- Random-variable mutual exclusion of FIIF and PIIF. -/
theorem not_isPIIFRV_of_isFIIFRV {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω}
    (h : IsFIIFRV y c s P) : ¬ IsPIIFRV y c s P := by
  rw [isPIIFRV_iff, (isFIIFRV_iff y c s P).1 h]; exact lt_irrefl 0

end CausalModelDefinitions

section CausalModelEquationsAndDichotomy

variable {Ω Y C S E Gc Gs : Type*} [MeasurableSpace Ω]
  [Fintype Y] [Fintype C] [Fintype S] [Fintype E] [Fintype Gc] [Fintype Gs]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace E] [MeasurableSingletonClass E]
  [MeasurableSpace Gc] [MeasurableSingletonClass Gc]
  [MeasurableSpace Gs] [MeasurableSingletonClass Gs]

/-- On any probability space, `IsPIIF P` holds if and only if `¬ IsFIIF P`. -/
theorem isPIIF_iff_not_isFIIF (P : Measure (Y × C × S)) [IsProbabilityMeasure P] :
    IsPIIF P ↔ ¬ IsFIIF P := by
  rw [isPIIF_iff, isFIIF_iff]
  have hnn : 0 ≤ condMutualInfoRVReal coordY coordB coordA P :=
    condMutualInfoRVReal_nonneg measurable_coordY.aemeasurable
      measurable_coordB.aemeasurable measurable_coordA.aemeasurable
  exact ⟨fun h h0 ↦ lt_irrefl 0 (h0 ▸ h), fun hne ↦ lt_of_le_of_ne hnn (Ne.symm hne)⟩
/-- Exhaustive dichotomy between FIIF and PIIF for any joint probability distribution on
$Y \times C \times S$. -/
theorem isFIIF_or_isPIIF (P : Measure (Y × C × S)) [IsProbabilityMeasure P] :
    IsFIIF P ∨ IsPIIF P := by
  by_cases h : IsFIIF P <;> [exact Or.inl h; exact Or.inr ((isPIIF_iff_not_isFIIF P).2 h)]
/-- Random-variable PIIF/FIIF complement equivalence on a probability space. -/
theorem isPIIFRV_iff_not_isFIIFRV {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] (hy : AEMeasurable y P) (hc : AEMeasurable c P)
    (hs : AEMeasurable s P) :
    IsPIIFRV y c s P ↔ ¬ IsFIIFRV y c s P := by
  have _ : IsProbabilityMeasure (jointLaw y c s P) := by rw [jointLaw_def]; infer_instance
  rw [isPIIFRV_iff_jointLaw hy hc hs, isFIIFRV_iff_jointLaw hy hc hs,
    isPIIF_iff_not_isFIIF (jointLaw y c s P)]

/-- **Structural causal equation sufficiency for FIIF**: whenever the target label is determined by
the invariant latent variable via $Y = f_{\mathrm{inv}}(C)$, the conditional mutual information
$I_P(f_{\mathrm{inv}}(c); s \mid c)$ vanishes for every spurious variable $s : \Omega \to S$. -/
theorem isFIIFRV_comp_left {c : Ω → C} {s : Ω → S} {P : Measure Ω} [IsProbabilityMeasure P]
    (fInv : C → Y) (hc : AEMeasurable c P) (hs : AEMeasurable s P) :
    IsFIIFRV (fInv ∘ c) c s P := by
  rw [isFIIFRV_iff]
  have hfInv : Measurable fInv := Measurable.of_discrete
  have hy : AEMeasurable (fInv ∘ c) P := hfInv.comp_aemeasurable hc
  have h1 : condEntropyRVReal (fInv ∘ c) c P = 0 := condEntropyRVReal_comp_self hfInv hc
  have h2 : condEntropyRVReal (fInv ∘ c) (fun ω ↦ (s ω, c ω)) P = 0 :=
    le_antisymm ((condEntropyRVReal_prod_right_le hy hs hc).trans_eq h1)
      (condEntropyRVReal_nonneg _ _ _)
  rw [condMutualInfoRVReal_eq_cond_sub hy hs hc, h1, h2, sub_self]

omit [Fintype E] in
/-- **FIIF Structural Causal Model theorem**: if $y(\omega) = f_{\mathrm{inv}}(c(\omega))$ and
$s(\omega) = f_{\mathrm{spu}}(c(\omega), e(\omega))$ for a latent invariant variable $c$ and
environment variable $e$, then $(y, c, s)$ satisfies `IsFIIFRV y c s P`. -/
theorem isFIIFRV_of_scm_eq [Finite E] {y : Ω → Y} {c : Ω → C} {s : Ω → S} {e : Ω → E}
    {P : Measure Ω} [IsProbabilityMeasure P] {fInv : C → Y} {fSpu : C → E → S}
    (hc : AEMeasurable c P) (he : AEMeasurable e P)
    (hy_eq : y = fInv ∘ c) (hs_eq : s = fun ω ↦ fSpu (c ω) (e ω)) :
    IsFIIFRV y c s P := by
  subst hy_eq hs_eq
  have hs : AEMeasurable (fun ω ↦ fSpu (c ω) (e ω)) P :=
    (Measurable.of_discrete (f := Function.uncurry fSpu)).comp_aemeasurable (hc.prodMk he)
  exact isFIIFRV_comp_left fInv hc hs

/-- **Conditional data-processing inequality** for conditional mutual information along a
deterministic transformation $f : S \to G_s$ of the second variable:
$I_P(y; f \circ s \mid c) \le I_P(y; s \mid c)$. -/
theorem condMutualInfoRVReal_comp_second_le {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] (f : S → Gs) (hy : AEMeasurable y P) (hc : AEMeasurable c P)
    (hs : AEMeasurable s P) :
    condMutualInfoRVReal y (f ∘ s) c P ≤ condMutualInfoRVReal y s c P := by
  have hf : Measurable f := Measurable.of_discrete
  rw [condMutualInfoRVReal_eq_cond_sub hy (hf.comp_aemeasurable hs) hc,
    condMutualInfoRVReal_eq_cond_sub hy hs hc]
  have hcomp : (fun ω ↦ ((f ∘ s) ω, c ω)) = (Prod.map f id) ∘ (fun ω ↦ (s ω, c ω)) := rfl
  have hle : condEntropyRVReal y (fun ω ↦ (s ω, c ω)) P ≤
      condEntropyRVReal y (fun ω ↦ ((f ∘ s) ω, c ω)) P := by
    rw [hcomp]; exact condEntropyRVReal_le_comp_right hy (hs.prodMk hc) Measurable.of_discrete
  linarith

omit [Fintype C] [Fintype S] in
/-- If the target $y$ is a deterministic function of the generated causal subgraph
$G_c = f_{\mathrm{gen}}^{G_c} \circ c$, then $(y, G_c, G_s)$ satisfies `IsFIIFRV` for any
spurious subgraph generator $G_s = f_{\mathrm{gen}}^{G_s} \circ s$. -/
theorem isFIIFRV_subgraph_of_inv_subgraph [Finite C] [Finite S] {c : Ω → C} {s : Ω → S}
    {P : Measure Ω} [IsProbabilityMeasure P] (fGenC : C → Gc) (fGenS : S → Gs) (fInvGc : Gc → Y)
    (hc : AEMeasurable c P) (hs : AEMeasurable s P) :
    IsFIIFRV (fInvGc ∘ (fGenC ∘ c)) (fGenC ∘ c) (fGenS ∘ s) P :=
  isFIIFRV_comp_left fInvGc (Measurable.of_discrete.comp_aemeasurable hc)
    (Measurable.of_discrete.comp_aemeasurable hs)

/-- **Preservation of FIIF under subgraph generation**: if $(y, c, s)$ satisfies `IsFIIFRV y c s P`
and the causal subgraph generator $f_{\mathrm{gen}}^{G_c} : C \to G_c$ is injective, then
$(y, f_{\mathrm{gen}}^{G_c} \circ c, f_{\mathrm{gen}}^{G_s} \circ s)$ satisfies `IsFIIFRV` for any
spurious subgraph generator $f_{\mathrm{gen}}^{G_s} : S \to G_s$. -/
theorem isFIIFRV_subgraph_of_injective {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] {fGenC : C → Gc} (hfGenC : Function.Injective fGenC) (fGenS : S → Gs)
    (hy : AEMeasurable y P) (hc : AEMeasurable c P) (hs : AEMeasurable s P)
    (hFIIF : IsFIIFRV y c s P) :
    IsFIIFRV y (fGenC ∘ c) (fGenS ∘ s) P := by
  classical
  have hneΩ : Nonempty Ω := by
    by_contra hempty
    have : IsEmpty Ω := not_nonempty_iff.1 hempty
    have h0 : P Set.univ = 0 := by
      rw [show (Set.univ : Set Ω) = ∅ from Set.eq_empty_of_isEmpty Set.univ, measure_empty]
    exact one_ne_zero (measure_univ (μ := P) ▸ h0)
  have : Nonempty C := ⟨c (Classical.arbitrary Ω)⟩
  let g : Gc → C := Function.invFun fGenC
  have hg : g ∘ fGenC = id := funext (Function.leftInverse_invFun hfGenC)
  have hfC : Measurable fGenC := Measurable.of_discrete
  have hfS : Measurable fGenS := Measurable.of_discrete
  have hgM : Measurable g := Measurable.of_discrete
  have hGc : AEMeasurable (fGenC ∘ c) P := hfC.comp_aemeasurable hc
  have hGs : AEMeasurable (fGenS ∘ s) P := hfS.comp_aemeasurable hs
  have h1 : condEntropyRVReal y (fGenC ∘ c) P = condEntropyRVReal y c P := by
    refine le_antisymm ?_ (condEntropyRVReal_le_comp_right hy hc hfC)
    have hgc : g ∘ (fGenC ∘ c) = c := by rw [← Function.comp_assoc, hg, Function.id_comp]
    simpa only [hgc] using condEntropyRVReal_le_comp_right hy hGc hgM
  have h2 : condEntropyRVReal y (fun ω ↦ ((fGenS ∘ s) ω, (fGenC ∘ c) ω)) P =
      condEntropyRVReal y (fun ω ↦ ((fGenS ∘ s) ω, c ω)) P := by
    refine le_antisymm ?_ ?_
    · have hgc : (Prod.map id g) ∘ (fun ω ↦ ((fGenS ∘ s) ω, (fGenC ∘ c) ω)) =
          fun ω ↦ ((fGenS ∘ s) ω, c ω) := by
        ext ω <;> [rfl; exact congrFun hg (c ω)]
      rw [← hgc]
      exact condEntropyRVReal_le_comp_right hy (hGs.prodMk hGc) Measurable.of_discrete
    · have hfc : (Prod.map id fGenC) ∘ (fun ω ↦ ((fGenS ∘ s) ω, c ω)) =
          fun ω ↦ ((fGenS ∘ s) ω, (fGenC ∘ c) ω) := rfl
      rw [← hfc]
      exact condEntropyRVReal_le_comp_right hy (hGs.prodMk hc) Measurable.of_discrete
  have heq : condMutualInfoRVReal y (fGenS ∘ s) (fGenC ∘ c) P =
      condMutualInfoRVReal y (fGenS ∘ s) c P := by
    rw [condMutualInfoRVReal_eq_cond_sub hy hGs hGc,
      condMutualInfoRVReal_eq_cond_sub hy hGs hc, h1, h2]
  rw [isFIIFRV_iff] at hFIIF ⊢
  exact le_antisymm
    ((heq.trans_le (condMutualInfoRVReal_comp_second_le fGenS hy hc hs)).trans_eq hFIIF)
    (condMutualInfoRVReal_nonneg hy hGs hGc)

end CausalModelEquationsAndDichotomy

/-! ### 2. FIIF PID Characterization and Redundancy Dominance -/

section FIIFPIDCharacterization

variable {Ω Y C S : Type*} [MeasurableSpace Ω]
  [Fintype Y] [Fintype C] [Fintype S]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma brojaUniqueInfoSecond_eq_zero_of_condMutualInfoRVReal_eq_zero'
    [Nonempty Y] [Nonempty S] {P : Measure (Y × C × S)} [IsProbabilityMeasure P]
    (h0 : condMutualInfoRVReal coordY coordB coordA P = 0) :
    brojaUniqueInfoSecond P = 0 := by
  refine le_antisymm ?_ (brojaUniqueInfoSecond_nonneg P)
  have hle := brojaUniqueInfoSecond_le_condMutualInfoRVReal P
  linarith

/-- Under FIIF ($I_P(Y; S \mid C) = 0$), the spurious variable $S$ has zero unique information
about the target $Y$: $\mathrm{Uni}_P(Y : S \mid C) = 0$. -/
theorem brojaUniqueInfoSecond_eq_zero_of_isFIIF [Nonempty Y] [Nonempty S]
    {P : Measure (Y × C × S)} [IsProbabilityMeasure P] (hFIIF : IsFIIF P) :
    brojaUniqueInfoSecond P = 0 :=
  brojaUniqueInfoSecond_eq_zero_of_condMutualInfoRVReal_eq_zero' hFIIF

/-- Under FIIF ($I_P(Y; S \mid C) = 0$), the redundant information shared between $C$ and $S$ about
$Y$ equals the full marginal mutual information $I_P(Y; S)$:
$\mathrm{Red}_P(Y : C, S) = I_P(Y; S)$. -/
theorem brojaRedundantInfo_eq_mutualInfo_of_isFIIF [Nonempty Y] [Nonempty C] [Nonempty S]
    {P : Measure (Y × C × S)} [IsProbabilityMeasure P] (hFIIF : IsFIIF P) :
    brojaRedundantInfo P = (mutualInfoRV coordY coordB P).toReal := by
  rw [brojaRedundantInfo_eq_sub_second P (mutualInfoRV_ne_top_of_fintype _ _ _)
    (mutualInfoRV_ne_top_of_fintype _ _ _), brojaUniqueInfoSecond_eq_zero_of_isFIIF hFIIF, sub_zero]

/-- Under FIIF ($I_P(Y; S \mid C) = 0$), the synergistic information vanishes:
$\mathrm{Syn}_P(Y : C, S) = 0$. -/
theorem brojaSynergyInfo_eq_zero_of_isFIIF [Nonempty Y] [Nonempty C] [Nonempty S]
    {P : Measure (Y × C × S)} [IsProbabilityMeasure P] (hFIIF : IsFIIF P) :
    brojaSynergyInfo P = 0 := by
  have hfin : mutualInfoRV coordY (fun z ↦ (coordA z, coordB z)) P ≠ ∞ :=
    mutualInfoRV_ne_top_of_fintype _ _ _
  have hcmi : (condMutualInfoRV coordY coordB coordA P).toReal = 0 := by
    rw [toReal_condMutualInfoRV_eq_condMutualInfoRVReal measurable_coordY.aemeasurable
      measurable_coordB.aemeasurable measurable_coordA.aemeasurable, (isFIIF_iff P).1 hFIIF]
  rw [brojaSynergyInfo_eq_sub_second P hfin, hcmi, brojaUniqueInfoSecond_eq_zero_of_isFIIF hFIIF,
    sub_self]

/-- Under FIIF ($I_P(Y; S \mid C) = 0$), the unique information in the invariant variable $C$
equals the difference of marginal mutual informations:
$\mathrm{Uni}_P(Y : C \mid S) = I_P(Y; C) - I_P(Y; S)$. -/
theorem brojaUniqueInfo_eq_sub_of_isFIIF [Nonempty Y] [Nonempty C] [Nonempty S]
    {P : Measure (Y × C × S)} [IsProbabilityMeasure P] (hFIIF : IsFIIF P) :
    brojaUniqueInfo P =
      (mutualInfoRV coordY coordA P).toReal - (mutualInfoRV coordY coordB P).toReal := by
  linarith [toReal_mutualInfoRV_coordY_coordA_eq P,
    brojaRedundantInfo_eq_mutualInfo_of_isFIIF hFIIF]

/-- Under FIIF ($I_P(Y; S \mid C) = 0$), the spurious mutual information $I_P(Y; S)$ never exceeds
the invariant mutual information $I_P(Y; C)$: $I_P(Y; S) \le I_P(Y; C)$. -/
theorem toReal_mutualInfoRV_second_le_first_of_isFIIF [Nonempty Y] [Nonempty C] [Nonempty S]
    {P : Measure (Y × C × S)} [IsProbabilityMeasure P] (hFIIF : IsFIIF P) :
    (mutualInfoRV coordY coordB P).toReal ≤ (mutualInfoRV coordY coordA P).toReal := by
  linarith [brojaUniqueInfo_nonneg P, brojaUniqueInfo_eq_sub_of_isFIIF hFIIF]

/-- Under FIIF ($I_P(Y; S \mid C) = 0$), the joint mutual information $I_P(Y; (C, S))$ equals
$I_P(Y; C)$. -/
theorem toReal_mutualInfoRV_pair_eq_first_of_isFIIF {P : Measure (Y × C × S)}
    [IsProbabilityMeasure P] (hFIIF : IsFIIF P) :
    (mutualInfoRV coordY (fun z ↦ (coordA z, coordB z)) P).toReal =
      (mutualInfoRV coordY coordA P).toReal := by
  rw [toReal_mutualInfoRV_coordY_pair_eq_left P, (isFIIF_iff P).1 hFIIF, add_zero]

/-- Under FIIF ($I_P(Y; S \mid C) = 0$), redundant information $\mathrm{Red}_P(Y : C, S)$ is
strictly positive if and only if $Y$ and $S$ are statistically dependent ($\neg(Y \perp_P S)$). -/
theorem brojaRedundantInfo_pos_iff_of_isFIIF [Nonempty Y] [Nonempty C] [Nonempty S]
    {P : Measure (Y × C × S)} [IsProbabilityMeasure P] (hFIIF : IsFIIF P) :
    0 < brojaRedundantInfo P ↔ ¬ (coordY ⟂ᵢ[P] coordB) := by
  rw [brojaRedundantInfo_eq_mutualInfo_of_isFIIF hFIIF,
    ← mutualInfoRV_eq_zero_iff_indepFun measurable_coordY.aemeasurable
      measurable_coordB.aemeasurable]
  exact ⟨fun hpos h0 ↦ by simp [h0] at hpos,
    fun hne ↦ ENNReal.toReal_pos hne (mutualInfoRV_ne_top_of_fintype coordY coordB P)⟩

/-- **Combined FIIF PID characterization**: under `IsFIIF P`,
$\mathrm{Uni}_P(Y : S \mid C) = 0$, $\mathrm{Red}_P(Y : C, S) = I_P(Y; S)$,
$\mathrm{Syn}_P(Y : C, S) = 0$, $I_P(Y; S) \le I_P(Y; C)$, and
$\mathrm{Red}_P(Y : C, S) > 0 \iff \neg(Y \perp_P S)$. -/
theorem lemma1_fiif [Nonempty Y] [Nonempty C] [Nonempty S]
    {P : Measure (Y × C × S)} [IsProbabilityMeasure P] (hFIIF : IsFIIF P) :
    brojaUniqueInfoSecond P = 0 ∧
      brojaRedundantInfo P = (mutualInfoRV coordY coordB P).toReal ∧
      brojaSynergyInfo P = 0 ∧
      (mutualInfoRV coordY coordB P).toReal ≤ (mutualInfoRV coordY coordA P).toReal ∧
      (0 < brojaRedundantInfo P ↔ ¬ (coordY ⟂ᵢ[P] coordB)) :=
  ⟨brojaUniqueInfoSecond_eq_zero_of_isFIIF hFIIF,
    brojaRedundantInfo_eq_mutualInfo_of_isFIIF hFIIF,
    brojaSynergyInfo_eq_zero_of_isFIIF hFIIF,
    toReal_mutualInfoRV_second_le_first_of_isFIIF hFIIF,
    brojaRedundantInfo_pos_iff_of_isFIIF hFIIF⟩

/-- Random-variable FIIF PID characterization for target $y$, invariant variable $c$, and spurious
variable $s$: under `IsFIIFRV y c s P`,
$\mathrm{Uni}_P(y : s \mid c) = 0$, $\mathrm{Red}_P(y : c, s) = I_P(y; s)$, and
$\mathrm{Syn}_P(y : c, s) = 0$. -/
theorem lemma1_fiif_rv [Nonempty Y] [Nonempty C] [Nonempty S]
    {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω}
    [IsProbabilityMeasure P] (hy : AEMeasurable y P) (hc : AEMeasurable c P)
    (hs : AEMeasurable s P) (hFIIF : IsFIIFRV y c s P) :
    brojaUniqueInfoSecondRV y c s P = 0 ∧
      brojaRedundantInfoRV y c s P = (mutualInfoRV y s P).toReal ∧
      brojaSynergyInfoRV y c s P = 0 := by
  have _ : IsProbabilityMeasure (jointLaw y c s P) := by
    have _ := hy.prodMk (hc.prodMk hs)
    rw [jointLaw_def]
    infer_instance
  have hF : IsFIIF (jointLaw y c s P) := (isFIIFRV_iff_jointLaw hy hc hs).1 hFIIF
  have hmi : mutualInfoRV coordY coordB (jointLaw y c s P) = mutualInfoRV y s P := by
    rw [mutualInfoRV_def, mutualInfoRV_def, jointLaw_def,
      AEMeasurable.map_map_of_aemeasurable
        (measurable_coordY.prodMk measurable_coordB).aemeasurable
        (hy.prodMk (hc.prodMk hs))]; rfl
  rw [brojaUniqueInfoSecondRV_eq_brojaUniqueInfoSecond_jointLaw hy hc hs,
    brojaRedundantInfoRV_def, brojaSynergyInfoRV_def]
  exact ⟨brojaUniqueInfoSecond_eq_zero_of_isFIIF hF,
    (brojaRedundantInfo_eq_mutualInfo_of_isFIIF hF).trans (congrArg ENNReal.toReal hmi),
    brojaSynergyInfo_eq_zero_of_isFIIF hF⟩

omit [Fintype Y] [Fintype C] [Fintype S] in
/-- **Decomposition of the sum of marginal mutual informations**: for any candidate subgraph pair
$(A, B)$, $I_P(Y; A) + I_P(Y; B) =
\bigl(I_P(Y; A) + \mathrm{Red}_P(Y : A, B)\bigr) + \mathrm{Uni}_P(Y : B \mid A)$, showing that
maximizing $I_P(Y; \hat{G}_c) + I_P(Y; \hat{G}_s)$ differs from the redundancy-guided objective
$I_P(Y; \hat{G}_c) + \mathrm{Red}_P(Y : \hat{G}_c, \hat{G}_s)$ by the spurious unique information
term $\mathrm{Uni}_P(Y : \hat{G}_s \mid \hat{G}_c)$. -/
theorem mutualInfo_add_mutualInfo_eq_rig_add_uniqueSecond
    [Finite Y] [Nonempty Y] [Finite C] [Nonempty C] [Finite S] [Nonempty S]
    (P : Measure (Y × C × S)) [IsProbabilityMeasure P] :
    (mutualInfoRV coordY coordA P).toReal + (mutualInfoRV coordY coordB P).toReal =
      ((mutualInfoRV coordY coordA P).toReal + brojaRedundantInfo P) +
        brojaUniqueInfoSecond P := by
  linarith [toReal_mutualInfoRV_coordY_coordB_eq P
    (mutualInfoRV_ne_top_of_fintype _ _ _) (mutualInfoRV_ne_top_of_fintype _ _ _)]

end FIIFPIDCharacterization

section FIIFWitnesses

/-- **Discrete FIIF non-vacuity witness on `Bool`**: there exists a probability distribution $P$ on
$\mathrm{Bool} \times \mathrm{Bool} \times \mathrm{Bool}$ satisfying `IsFIIF P` such that
$\mathrm{Uni}_P(Y : S \mid C) = 0$ while $\mathrm{Red}_P(Y : C, S) = \log 2 > 0$. -/
theorem exists_fiif_unique_zero_and_redundant_pos :
    ∃ (P : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure P),
      IsFIIF P ∧ brojaUniqueInfoSecond P = 0 ∧
        brojaRedundantInfo P = Real.log 2 ∧ 0 < brojaRedundantInfo P ∧
        brojaSynergyInfo P = 0 := by
  let μ : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let P : Measure (Bool × Bool × Bool) := jointLaw id id id μ
  have _ : IsProbabilityMeasure P := by dsimp only [P]; rw [jointLaw_def]; infer_instance
  have hFIIFRV : IsFIIFRV (id : Bool → Bool) id id μ :=
    isFIIFRV_comp_left id measurable_id.aemeasurable measurable_id.aemeasurable
  have hFIIF : IsFIIF P :=
    (isFIIFRV_iff_jointLaw measurable_id.aemeasurable measurable_id.aemeasurable
      measurable_id.aemeasurable).1 hFIIFRV
  have hmiB : (mutualInfoRV coordY coordB P).toReal = Real.log 2 := by
    have heq : mutualInfoRV coordY coordB P = mutualInfoRV id id μ := by
      rw [mutualInfoRV_def, mutualInfoRV_def]; dsimp only [P]; rw [jointLaw_def,
        Measure.map_map (measurable_coordY.prodMk measurable_coordB)
          (measurable_id.prodMk (measurable_id.prodMk measurable_id))]; rfl
    have hlog : shannonEntropyReal μ = Real.log 2 := by
      have h := (shannonEntropyReal_eq_log_card_iff μ).2 fun x ↦ by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
          PMF.uniformFintype_apply, Fintype.card_bool]
      simpa [Fintype.card_bool] using h
    rw [heq, toReal_mutualInfoRV_eq_sub_condEntropyRVReal measurable_id.aemeasurable
      measurable_id.aemeasurable,
      show condEntropyRVReal (id : Bool → Bool) (id : Bool → Bool) μ =
        condEntropyRVReal (id ∘ id) id μ from rfl,
      condEntropyRVReal_comp_self measurable_id measurable_id.aemeasurable, sub_zero,
      shannonEntropyRVReal_def, Measure.map_id, hlog]
  have hred : brojaRedundantInfo P = Real.log 2 :=
    (brojaRedundantInfo_eq_mutualInfo_of_isFIIF hFIIF).trans hmiB
  exact ⟨P, inferInstance, hFIIF, brojaUniqueInfoSecond_eq_zero_of_isFIIF hFIIF, hred,
    hred ▸ Real.log_pos one_lt_two, brojaSynergyInfo_eq_zero_of_isFIIF hFIIF⟩

end FIIFWitnesses

/-! ### 3. PIIF Mutual Information and Unique Information Ordering -/

section PIIFUniqueOrdering

section FinitePIDOrdering

variable {Ω Y C S : Type*} [MeasurableSpace Ω]
  [Finite Y] [Nonempty Y] [Finite C] [Nonempty C] [Finite S] [Nonempty S]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Exact difference identity between unique informations and marginal mutual informations**:
for any joint probability distribution $P$ on $Y \times C \times S$,
$\mathrm{Uni}_P(Y : S \mid C) - \mathrm{Uni}_P(Y : C \mid S) = I_P(Y; S) - I_P(Y; C)$. -/
theorem brojaUniqueInfoSecond_sub_brojaUniqueInfo (P : Measure (Y × C × S))
    [IsProbabilityMeasure P] :
    brojaUniqueInfoSecond P - brojaUniqueInfo P =
      (mutualInfoRV coordY coordB P).toReal - (mutualInfoRV coordY coordA P).toReal := by
  linarith [toReal_mutualInfoRV_coordY_coordA_eq P,
    toReal_mutualInfoRV_coordY_coordB_eq P
      (mutualInfoRV_ne_top_of_fintype _ _ _) (mutualInfoRV_ne_top_of_fintype _ _ _)]

/-- Symmetric difference identity:
$\mathrm{Uni}_P(Y : C \mid S) - \mathrm{Uni}_P(Y : S \mid C) = I_P(Y; C) - I_P(Y; S)$. -/
theorem brojaUniqueInfo_sub_brojaUniqueInfoSecond (P : Measure (Y × C × S))
    [IsProbabilityMeasure P] :
    brojaUniqueInfo P - brojaUniqueInfoSecond P =
      (mutualInfoRV coordY coordA P).toReal - (mutualInfoRV coordY coordB P).toReal := by
  linarith [brojaUniqueInfoSecond_sub_brojaUniqueInfo P]

/-- Random-variable difference identity between unique informations and marginal mutual
informations:
$\mathrm{Uni}_P(y : s \mid c) - \mathrm{Uni}_P(y : c \mid s) = I_P(y; s) - I_P(y; c)$. -/
theorem brojaUniqueInfoSecondRV_sub_brojaUniqueInfoRV
    {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hc : AEMeasurable c P) (hs : AEMeasurable s P) :
    brojaUniqueInfoSecondRV y c s P - brojaUniqueInfoRV y c s P =
      (mutualInfoRV y s P).toReal - (mutualInfoRV y c P).toReal := by
  linarith [toReal_mutualInfoRV_first_pid_rv hy hc hs,
    toReal_mutualInfoRV_second_pid_rv hy hc hs
      (mutualInfoRV_ne_top_of_fintype _ _ _) (mutualInfoRV_ne_top_of_fintype _ _ _)]

/-- **Spurious-dominant unique information equivalence**:
$\mathrm{Uni}_P(Y : C \mid S) < \mathrm{Uni}_P(Y : S \mid C) \iff I_P(Y; C) < I_P(Y; S)$. -/
theorem brojaUniqueInfo_lt_brojaUniqueInfoSecond_iff (P : Measure (Y × C × S))
    [IsProbabilityMeasure P] :
    brojaUniqueInfo P < brojaUniqueInfoSecond P ↔
      (mutualInfoRV coordY coordA P).toReal < (mutualInfoRV coordY coordB P).toReal := by
  constructor <;> intro h <;> linarith [brojaUniqueInfoSecond_sub_brojaUniqueInfo P]

/-- **Balanced unique information equivalence**:
$\mathrm{Uni}_P(Y : S \mid C) = \mathrm{Uni}_P(Y : C \mid S) \iff I_P(Y; S) = I_P(Y; C)$. -/
theorem brojaUniqueInfoSecond_eq_brojaUniqueInfo_iff (P : Measure (Y × C × S))
    [IsProbabilityMeasure P] :
    brojaUniqueInfoSecond P = brojaUniqueInfo P ↔
      (mutualInfoRV coordY coordB P).toReal = (mutualInfoRV coordY coordA P).toReal := by
  constructor <;> intro h <;> linarith [brojaUniqueInfoSecond_sub_brojaUniqueInfo P]

/-- **Causal-dominant unique information equivalence**:
$\mathrm{Uni}_P(Y : S \mid C) < \mathrm{Uni}_P(Y : C \mid S) \iff I_P(Y; S) < I_P(Y; C)$. -/
theorem brojaUniqueInfoSecond_lt_brojaUniqueInfo_iff (P : Measure (Y × C × S))
    [IsProbabilityMeasure P] :
    brojaUniqueInfoSecond P < brojaUniqueInfo P ↔
      (mutualInfoRV coordY coordB P).toReal < (mutualInfoRV coordY coordA P).toReal := by
  constructor <;> intro h <;> linarith [brojaUniqueInfoSecond_sub_brojaUniqueInfo P]

/-- Weak inequality equivalence:
$\mathrm{Uni}_P(Y : S \mid C) \le \mathrm{Uni}_P(Y : C \mid S) \iff I_P(Y; S) \le I_P(Y; C)$. -/
theorem brojaUniqueInfoSecond_le_brojaUniqueInfo_iff (P : Measure (Y × C × S))
    [IsProbabilityMeasure P] :
    brojaUniqueInfoSecond P ≤ brojaUniqueInfo P ↔
      (mutualInfoRV coordY coordB P).toReal ≤ (mutualInfoRV coordY coordA P).toReal := by
  constructor <;> intro h <;> linarith [brojaUniqueInfoSecond_sub_brojaUniqueInfo P]

/-- Random-variable spurious-dominant ordering equivalence:
$\mathrm{Uni}_P(y : c \mid s) < \mathrm{Uni}_P(y : s \mid c) \iff I_P(y; c) < I_P(y; s)$. -/
theorem brojaUniqueInfoRV_lt_brojaUniqueInfoSecondRV_iff
    {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hc : AEMeasurable c P) (hs : AEMeasurable s P) :
    brojaUniqueInfoRV y c s P < brojaUniqueInfoSecondRV y c s P ↔
      (mutualInfoRV y c P).toReal < (mutualInfoRV y s P).toReal := by
  constructor <;> intro h <;> linarith [brojaUniqueInfoSecondRV_sub_brojaUniqueInfoRV hy hc hs]

/-- Random-variable balanced ordering equivalence:
$\mathrm{Uni}_P(y : s \mid c) = \mathrm{Uni}_P(y : c \mid s) \iff I_P(y; s) = I_P(y; c)$. -/
theorem brojaUniqueInfoSecondRV_eq_brojaUniqueInfoRV_iff
    {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hc : AEMeasurable c P) (hs : AEMeasurable s P) :
    brojaUniqueInfoSecondRV y c s P = brojaUniqueInfoRV y c s P ↔
      (mutualInfoRV y s P).toReal = (mutualInfoRV y c P).toReal := by
  constructor <;> intro h <;> linarith [brojaUniqueInfoSecondRV_sub_brojaUniqueInfoRV hy hc hs]

/-- Random-variable causal-dominant ordering equivalence:
$\mathrm{Uni}_P(y : s \mid c) < \mathrm{Uni}_P(y : c \mid s) \iff I_P(y; s) < I_P(y; c)$. -/
theorem brojaUniqueInfoSecondRV_lt_brojaUniqueInfoRV_iff
    {y : Ω → Y} {c : Ω → C} {s : Ω → S} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hc : AEMeasurable c P) (hs : AEMeasurable s P) :
    brojaUniqueInfoSecondRV y c s P < brojaUniqueInfoRV y c s P ↔
      (mutualInfoRV y s P).toReal < (mutualInfoRV y c P).toReal := by
  constructor <;> intro h <;> linarith [brojaUniqueInfoSecondRV_sub_brojaUniqueInfoRV hy hc hs]

end FinitePIDOrdering

section FintypePIIFImplies

variable {Y C S : Type*}
  [Fintype Y] [Nonempty Y] [Fintype C] [Fintype S] [Nonempty S]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Positive spurious unique information $\mathrm{Uni}_P(Y : S \mid C) > 0$ implies `IsPIIF P`
($I_P(Y; S \mid C) > 0$). -/
theorem isPIIF_of_brojaUniqueInfoSecond_pos {P : Measure (Y × C × S)} [IsProbabilityMeasure P]
    (hpos : 0 < brojaUniqueInfoSecond P) : IsPIIF P :=
  (isPIIF_iff P).2 (hpos.trans_le (brojaUniqueInfoSecond_le_condMutualInfoRVReal P))

/-- Whenever $I_P(Y; C) < I_P(Y; S)$, the joint distribution $P$ automatically satisfies `IsPIIF P`
and $\mathrm{Uni}_P(Y : C \mid S) < \mathrm{Uni}_P(Y : S \mid C)$. -/
theorem isPIIF_of_mutualInfo_first_lt_second [Nonempty C] {P : Measure (Y × C × S)}
    [IsProbabilityMeasure P]
    (hlt : (mutualInfoRV coordY coordA P).toReal < (mutualInfoRV coordY coordB P).toReal) :
    IsPIIF P ∧ brojaUniqueInfo P < brojaUniqueInfoSecond P := by
  have huni := (brojaUniqueInfo_lt_brojaUniqueInfoSecond_iff P).2 hlt
  exact ⟨isPIIF_of_brojaUniqueInfoSecond_pos (lt_of_le_of_lt (brojaUniqueInfo_nonneg P) huni), huni⟩

end FintypePIIFImplies

end PIIFUniqueOrdering

/-! ### 4. PIIF Three-Regime Realizability Witnesses -/

section PIIFThreeRegimeWitnesses

/-- Product uniform probability measure on $\mathrm{Bool} \times \mathrm{Bool}$. -/
private def uniformBoolProd : Measure (Bool × Bool) :=
  (PMF.uniformFintype Bool).toMeasure.prod (PMF.uniformFintype Bool).toMeasure
private instance isProbabilityMeasure_uniformBoolProd :
    IsProbabilityMeasure uniformBoolProd := by dsimp [uniformBoolProd]; infer_instance

private lemma uniformBoolProd_real_singleton (z : Bool × Bool) :
    uniformBoolProd.real {z} = 4⁻¹ := by
  rcases z with ⟨a, b⟩
  rw [uniformBoolProd, Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod,
    ENNReal.toReal_mul, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_bool]; norm_num

private lemma uniformBoolProd_map_fst_real_singleton (b : Bool) :
    (uniformBoolProd.map Prod.fst).real {b} = 2⁻¹ := by
  rw [map_real_singleton_eq_sum uniformBoolProd measurable_fst b, Fintype.sum_prod_type]
  cases b <;> simp [uniformBoolProd_real_singleton] <;> norm_num

private lemma uniformBoolProd_fst_indep_snd :
    (Prod.fst : Bool × Bool → Bool) ⟂ᵢ[uniformBoolProd] (Prod.snd : Bool × Bool → Bool) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable,
    show uniformBoolProd.map (fun z : Bool × Bool ↦ (z.1, z.2)) = uniformBoolProd from
      Measure.map_id,
    ← Measure.fst, ← Measure.snd, uniformBoolProd, Measure.fst_prod, Measure.snd_prod]

private lemma toReal_mutualInfoRV_fst_snd_uniformBoolProd :
    (mutualInfoRV (Prod.fst : Bool × Bool → Bool) (Prod.snd : Bool × Bool → Bool)
      uniformBoolProd).toReal = 0 := by
  rw [(mutualInfoRV_eq_zero_iff_indepFun measurable_fst.aemeasurable
    measurable_snd.aemeasurable).2 uniformBoolProd_fst_indep_snd, ENNReal.toReal_zero]

/-- **Spurious-dominant PIIF regime witness** ($I_P(Y; C) < I_P(Y; S)$ and
$\mathrm{Uni}_P(Y : C \mid S) < \mathrm{Uni}_P(Y : S \mid C)$ under `IsPIIF P`):
on $\mathrm{Bool}^3$, taking $Y = S \sim \mathrm{Unif}(\mathrm{Bool})$ and independent
$C \sim \mathrm{Unif}(\mathrm{Bool})$ yields $I_P(Y; S \mid C) > 0$,
$0 = I_P(Y; C) < I_P(Y; S) = \log 2$, and
$0 = \mathrm{Uni}_P(Y : C \mid S) < \mathrm{Uni}_P(Y : S \mid C) = \log 2$. -/
theorem exists_piif_spurious_dominant :
    ∃ (P : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure P),
      IsPIIF P ∧
        (mutualInfoRV coordY coordA P).toReal < (mutualInfoRV coordY coordB P).toReal ∧
        brojaUniqueInfo P < brojaUniqueInfoSecond P := by
  let P : Measure (Bool × Bool × Bool) := jointLaw Prod.fst Prod.snd Prod.fst uniformBoolProd
  have _ : IsProbabilityMeasure P := by dsimp only [P]; rw [jointLaw_def]; infer_instance
  have hmiA : (mutualInfoRV coordY coordA P).toReal = 0 := by
    have heq : mutualInfoRV coordY coordA P = mutualInfoRV Prod.fst Prod.snd uniformBoolProd := by
      rw [mutualInfoRV_def, mutualInfoRV_def]; dsimp only [P]; rw [jointLaw_def,
        Measure.map_map (measurable_coordY.prodMk measurable_coordA)
          (measurable_fst.prodMk (measurable_snd.prodMk measurable_fst))]; rfl
    rw [heq, toReal_mutualInfoRV_fst_snd_uniformBoolProd]
  have hmiB_pos : 0 < (mutualInfoRV coordY coordB P).toReal := by
    have heq : mutualInfoRV coordY coordB P = mutualInfoRV Prod.fst Prod.fst uniformBoolProd := by
      rw [mutualInfoRV_def, mutualInfoRV_def]; dsimp only [P]; rw [jointLaw_def,
        Measure.map_map (measurable_coordY.prodMk measurable_coordB)
          (measurable_fst.prodMk (measurable_snd.prodMk measurable_fst))]; rfl
    rw [heq]
    have hne : mutualInfoRV Prod.fst Prod.fst uniformBoolProd ≠ 0 := by
      rw [ne_eq, mutualInfoRV_eq_zero_iff_indepFun measurable_fst.aemeasurable
        measurable_fst.aemeasurable, indepFun_iff_map_prod_eq_prod_map_map
          measurable_fst.aemeasurable measurable_fst.aemeasurable]
      intro hprod
      have hval := congrArg (fun m : Measure (Bool × Bool) ↦ m.real {(true, false)}) hprod
      have hL : (uniformBoolProd.map fun ω : Bool × Bool ↦ (ω.1, ω.1)).real {(true, false)} =
          0 := by
        rw [map_real_singleton_eq_sum uniformBoolProd Measurable.of_discrete (true, false),
          Fintype.sum_prod_type]
        simp
      have hR : ((uniformBoolProd.map Prod.fst).prod (uniformBoolProd.map Prod.fst)).real
          {(true, false)} = 4⁻¹ := by
        rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
          ← Measure.real, ← Measure.real, uniformBoolProd_map_fst_real_singleton true,
          uniformBoolProd_map_fst_real_singleton false]; norm_num
      linarith
    exact ENNReal.toReal_pos hne (mutualInfoRV_ne_top_of_fintype _ _ _)
  have hlt : (mutualInfoRV coordY coordA P).toReal < (mutualInfoRV coordY coordB P).toReal := by
    rwa [hmiA]
  obtain ⟨hPIIF, huni⟩ := isPIIF_of_mutualInfo_first_lt_second hlt
  exact ⟨P, inferInstance, hPIIF, hlt, huni⟩

/-- **Balanced PIIF regime witness** ($I_P(Y; S) = I_P(Y; C)$ and
$\mathrm{Uni}_P(Y : S \mid C) = \mathrm{Uni}_P(Y : C \mid S)$ under `IsPIIF P`):
on $\mathrm{Bool}^3$, taking independent uniform coins $(C, S)$ and XOR target $Y = C \oplus S$
yields $I_P(Y; S \mid C) > 0$ (`IsPIIF P`) while $I_P(Y; S) = I_P(Y; C)$ and
$\mathrm{Uni}_P(Y : S \mid C) = \mathrm{Uni}_P(Y : C \mid S)$. -/
theorem exists_piif_balanced :
    ∃ (P : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure P),
      IsPIIF P ∧
        (mutualInfoRV coordY coordB P).toReal = (mutualInfoRV coordY coordA P).toReal ∧
        brojaUniqueInfoSecond P = brojaUniqueInfo P := by
  let yXor : Bool × Bool → Bool := fun z ↦ bne z.1 z.2
  have hyXor : Measurable yXor := Measurable.of_discrete
  let P : Measure (Bool × Bool × Bool) := jointLaw yXor Prod.fst Prod.snd uniformBoolProd
  have _ : IsProbabilityMeasure P := by dsimp only [P]; rw [jointLaw_def]; infer_instance
  have hPIIFRV : IsPIIFRV yXor Prod.fst Prod.snd uniformBoolProd := by
    rw [isPIIFRV_iff]
    refine lt_of_le_of_ne (condMutualInfoRVReal_nonneg hyXor.aemeasurable
      measurable_snd.aemeasurable measurable_fst.aemeasurable) (Ne.symm fun h0 ↦ ?_)
    have hspec := (condMutualInfoRVReal_eq_zero_iff hyXor.aemeasurable
      measurable_snd.aemeasurable measurable_fst.aemeasurable).1 h0 false true true
    rw [measureReal_eq_sum_singleton, measureReal_eq_sum_singleton,
      measureReal_eq_sum_singleton, measureReal_eq_sum_singleton] at hspec
    simp [Fintype.sum_prod_type, uniformBoolProd_real_singleton, yXor] at hspec
  have hPIIF : IsPIIF P :=
    (isPIIFRV_iff_jointLaw hyXor.aemeasurable measurable_fst.aemeasurable
      measurable_snd.aemeasurable).1 hPIIFRV
  have hYA_eq_YB : P.map projYA = P.map projYB := by
    refine measure_ext_of_real_singleton fun ⟨y, b⟩ ↦ ?_
    dsimp only [P]
    rw [jointLaw_def,
      Measure.map_map measurable_projYA (hyXor.prodMk (measurable_fst.prodMk measurable_snd)),
      Measure.map_map measurable_projYB (hyXor.prodMk (measurable_fst.prodMk measurable_snd)),
      map_real_singleton_eq_sum uniformBoolProd Measurable.of_discrete (y, b),
      map_real_singleton_eq_sum uniformBoolProd Measurable.of_discrete (y, b),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    cases y <;> cases b <;> simp [uniformBoolProd_real_singleton, yXor]
  have hmi_eq : (mutualInfoRV coordY coordB P).toReal = (mutualInfoRV coordY coordA P).toReal := by
    have h1 : mutualInfoRV coordY coordA P = mutualInfoRV coordY coordB P := by
      rw [mutualInfoRV_def, mutualInfoRV_def]; exact congrArg mutualInfo hYA_eq_YB
    rw [h1]
  exact ⟨P, inferInstance, hPIIF, hmi_eq, (brojaUniqueInfoSecond_eq_brojaUniqueInfo_iff P).2 hmi_eq⟩

/-- **Causal-dominant PIIF regime witness** ($I_P(Y; S) < I_P(Y; C)$ and
$\mathrm{Uni}_P(Y : S \mid C) < \mathrm{Uni}_P(Y : C \mid S)$ under `IsPIIF P`):
on $\mathrm{Bool}^3$, taking independent uniform coins $(Y, S)$ and conjunctive causal feature
$C = Y \land S$ yields $I_P(Y; S \mid C) > 0$ (`IsPIIF P`),
$0 = I_P(Y; S) < I_P(Y; C)$, and $\mathrm{Uni}_P(Y : S \mid C) < \mathrm{Uni}_P(Y : C \mid S)$. -/
theorem exists_piif_causal_dominant :
    ∃ (P : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure P),
      IsPIIF P ∧
        (mutualInfoRV coordY coordB P).toReal < (mutualInfoRV coordY coordA P).toReal ∧
        brojaUniqueInfoSecond P < brojaUniqueInfo P := by
  let cAnd : Bool × Bool → Bool := fun z ↦ z.1 && z.2
  have hcAnd : Measurable cAnd := Measurable.of_discrete
  let P : Measure (Bool × Bool × Bool) := jointLaw Prod.fst cAnd Prod.snd uniformBoolProd
  have _ : IsProbabilityMeasure P := by dsimp only [P]; rw [jointLaw_def]; infer_instance
  have hPIIFRV : IsPIIFRV Prod.fst cAnd Prod.snd uniformBoolProd := by
    rw [isPIIFRV_iff]
    refine lt_of_le_of_ne (condMutualInfoRVReal_nonneg measurable_fst.aemeasurable
      measurable_snd.aemeasurable hcAnd.aemeasurable) (Ne.symm fun h0 ↦ ?_)
    have hspec := (condMutualInfoRVReal_eq_zero_iff measurable_fst.aemeasurable
      measurable_snd.aemeasurable hcAnd.aemeasurable).1 h0 true true false
    rw [measureReal_eq_sum_singleton, measureReal_eq_sum_singleton,
      measureReal_eq_sum_singleton, measureReal_eq_sum_singleton] at hspec
    simp [Fintype.sum_prod_type, uniformBoolProd_real_singleton, cAnd] at hspec
  have hPIIF : IsPIIF P :=
    (isPIIFRV_iff_jointLaw measurable_fst.aemeasurable hcAnd.aemeasurable
      measurable_snd.aemeasurable).1 hPIIFRV
  have hmiB : (mutualInfoRV coordY coordB P).toReal = 0 := by
    have heq : mutualInfoRV coordY coordB P = mutualInfoRV Prod.fst Prod.snd uniformBoolProd := by
      rw [mutualInfoRV_def, mutualInfoRV_def]; dsimp only [P]; rw [jointLaw_def,
        Measure.map_map (measurable_coordY.prodMk measurable_coordB)
          (measurable_fst.prodMk (hcAnd.prodMk measurable_snd))]; rfl
    rw [heq, toReal_mutualInfoRV_fst_snd_uniformBoolProd]
  have hmiA_pos : 0 < (mutualInfoRV coordY coordA P).toReal := by
    have heq : mutualInfoRV coordY coordA P = mutualInfoRV Prod.fst cAnd uniformBoolProd := by
      rw [mutualInfoRV_def, mutualInfoRV_def]; dsimp only [P]; rw [jointLaw_def,
        Measure.map_map (measurable_coordY.prodMk measurable_coordA)
          (measurable_fst.prodMk (hcAnd.prodMk measurable_snd))]; rfl
    rw [heq]
    have hne : mutualInfoRV Prod.fst cAnd uniformBoolProd ≠ 0 := by
      rw [ne_eq, mutualInfoRV_eq_zero_iff_indepFun measurable_fst.aemeasurable hcAnd.aemeasurable,
        indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable hcAnd.aemeasurable]
      intro hprod
      have hval := congrArg (fun m : Measure (Bool × Bool) ↦ m.real {(false, true)}) hprod
      have hL : (uniformBoolProd.map fun ω : Bool × Bool ↦ (ω.1, cAnd ω)).real {(false, true)} =
          0 := by
        rw [map_real_singleton_eq_sum uniformBoolProd Measurable.of_discrete (false, true),
          Fintype.sum_prod_type]; simp [cAnd]
      have hc_true : (uniformBoolProd.map cAnd).real {true} = 4⁻¹ := by
        rw [map_real_singleton_eq_sum uniformBoolProd hcAnd true, Fintype.sum_prod_type]
        simp [uniformBoolProd_real_singleton, cAnd]
      have hR : ((uniformBoolProd.map Prod.fst).prod (uniformBoolProd.map cAnd)).real
          {(false, true)} = 8⁻¹ := by
        rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
          ← Measure.real, ← Measure.real, uniformBoolProd_map_fst_real_singleton false, hc_true]
        norm_num
      linarith
    exact ENNReal.toReal_pos hne (mutualInfoRV_ne_top_of_fintype _ _ _)
  have hlt : (mutualInfoRV coordY coordB P).toReal < (mutualInfoRV coordY coordA P).toReal := by
    rwa [hmiB]
  exact ⟨P, inferInstance, hPIIF, hlt, (brojaUniqueInfoSecond_lt_brojaUniqueInfo_iff P).2 hlt⟩

/-- **Realizability of all three PIIF regimes**: under the PIIF condition $I_P(Y; S \mid C) > 0$,
the spurious mutual information $I_P(Y; S)$ and unique information $\mathrm{Uni}_P(Y : S \mid C)$
can be strictly greater than, equal to, or strictly less than $I_P(Y; C)$ and
$\mathrm{Uni}_P(Y : C \mid S)$, respectively. -/
theorem exists_piif_three_regimes :
    (∃ (P : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure P),
      IsPIIF P ∧
        (mutualInfoRV coordY coordA P).toReal < (mutualInfoRV coordY coordB P).toReal ∧
        brojaUniqueInfo P < brojaUniqueInfoSecond P) ∧
    (∃ (P : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure P),
      IsPIIF P ∧
        (mutualInfoRV coordY coordB P).toReal = (mutualInfoRV coordY coordA P).toReal ∧
        brojaUniqueInfoSecond P = brojaUniqueInfo P) ∧
    (∃ (P : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure P),
      IsPIIF P ∧
        (mutualInfoRV coordY coordB P).toReal < (mutualInfoRV coordY coordA P).toReal ∧
        brojaUniqueInfoSecond P < brojaUniqueInfo P) :=
  ⟨exists_piif_spurious_dominant, exists_piif_balanced, exists_piif_causal_dominant⟩

end PIIFThreeRegimeWitnesses

end Papers.arxiv_2512_06154

end
