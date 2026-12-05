module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Reza Deylam Salehi, Vijith Kumar
   Kizhakke Purakkal, Derya Malak, "Non-Linear Function Computation Broadcast", arXiv:2502.13688
   (v1), https://arxiv.org/abs/2502.13688v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.GraphEntropy.Defs
public import PaperLib.InformationTheory.Entropy.SourceCoding

/-!
# Base-$q$ Information Calculus on `PMF`

This module provides the base-$q$ discrete Shannon information calculus on `PMF` used throughout
the formalization of Deylam Salehi, Kizhakke Purakkal, and Malak, *Non-Linear Function Computation
Broadcast* (`arXiv:2502.13688v1`, Section II `\label{sec:sys-mod}` and Section IV
`\label{sec:main-resu}`).

## Main declarations

- `Papers.arxiv_2502_13688.entropyBase`, `Papers.arxiv_2502_13688.condEntropyBase`,
  `Papers.arxiv_2502_13688.mutualInfoBase`, `Papers.arxiv_2502_13688.condMutualInfoBase`
- `Papers.arxiv_2502_13688.condEntropyBase_eq_zero_iff_support`
- `Papers.arxiv_2502_13688.condMutualInfoBase_nonneg`,
  `Papers.arxiv_2502_13688.entropyBase_submodular`
- `Papers.arxiv_2502_13688.condMutualInfoBase_self_comp_eq_condEntropyBase`
  (`\label{eq-rate-mutual-convert-entropy}`, Eq. 5)
- `Papers.arxiv_2502_13688.condMutualInfoBase_eq_zero_iff_factor`
- `Papers.arxiv_2502_13688.entropyBase_pi_const_map`,
  `Papers.arxiv_2502_13688.condEntropyBase_pi_const_map`

## Source correspondence

- `main_V_online.tex`, Section II:
  - `\label{eq-rate-mutual-convert-entropy}` (Eq. 5):
    `condMutualInfoBase_self_comp_eq_condEntropyBase`

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2502_13688

section EntropyBase

variable {Ω X Y Z W : Type*}

/-- Base-$q$ discrete Shannon entropy $H_q(U) = \mathbb{E}[-\log_q P_U]$ of a random variable
`U : Ω → X` under `p : PMF Ω`. -/
def entropyBase [Fintype X] (q : ℕ) (p : PMF Ω) (U : Ω → X) : ℝ :=
  pmfEntropyBase q (p.map U)

/-- Definitional unfolding of `entropyBase`. -/
lemma entropyBase_def [Fintype X] (q : ℕ) (p : PMF Ω) (U : Ω → X) :
    entropyBase q p U = pmfEntropyBase q (p.map U) := by rfl

/-- Explicit sum representation of `entropyBase` in terms of `pmfShannonEntropyReal`. -/
theorem entropyBase_eq_pmfShannonEntropyReal_div [Fintype X] (q : ℕ) (p : PMF Ω) (U : Ω → X) :
    entropyBase q p U = pmfShannonEntropyReal (p.map U) / Real.log q := by rfl

/-- Base-$q$ Shannon entropy is always nonnegative. -/
theorem entropyBase_nonneg [Fintype X] (q : ℕ) (p : PMF Ω) (U : Ω → X) :
    0 ≤ entropyBase q p U :=
  pmfEntropyBase_nonneg q (p.map U)

/-- Base-$q$ Shannon entropy of a constant random variable vanishes. -/
@[simp] theorem entropyBase_const [Fintype X] (q : ℕ) (p : PMF Ω) (c : X) :
    entropyBase q p (fun _ : Ω ↦ c) = 0 := by
  rw [entropyBase_def, show (p.map fun _ : Ω ↦ c) = PMF.pure c by
    ext x; rw [PMF.map_apply, PMF.pure_apply]
    by_cases h : c = x
    · subst h; simp [p.tsum_coe]
    · simp [Ne.symm h], pmfEntropyBase_pure]

/-- Base-$q$ entropy of the identity random variable `id : Ω → Ω` equals `pmfEntropyBase q p`. -/
@[simp] theorem entropyBase_id [Fintype Ω] (q : ℕ) (p : PMF Ω) :
    entropyBase q p id = pmfEntropyBase q p := by
  rw [entropyBase_def, PMF.map_id]

/-- Pointwise evaluation of `((PMF.uniformFintype Ω).map U x).toReal` by fiber counting. -/
theorem uniformFintype_map_toReal [Fintype Ω] [Nonempty Ω] [DecidableEq X]
    (U : Ω → X) (x : X) :
    ((PMF.uniformFintype Ω).map U x).toReal =
      ((Finset.univ.filter fun ω : Ω ↦ U ω = x).card : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [PMF.map_apply, tsum_fintype]
  have hsum : (∑ a : Ω, @ite ℝ≥0∞ (x = U a) (Classical.propDecidable _)
      (PMF.uniformFintype Ω a) 0) =
      ((Finset.univ.filter fun ω : Ω ↦ U ω = x).card : ℝ≥0∞) *
        (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
    have hcongr : (∑ a : Ω, @ite ℝ≥0∞ (x = U a) (Classical.propDecidable _)
        (PMF.uniformFintype Ω a) 0) =
        ∑ a : Ω, if U a = x then (Fintype.card Ω : ℝ≥0∞)⁻¹ else 0 :=
      Finset.sum_congr rfl fun a _ ↦ by
        by_cases h : U a = x
        · simp [h]
        · have h' : x ≠ U a := Ne.symm h
          simp [h, h']
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Base-$q$ entropy of a uniform random variable on a finite nonempty type `X` is
$\log_q |X| = \log |X| / \log q$. -/
theorem entropyBase_uniformFintype_id [Fintype X] [Nonempty X] (q : ℕ) :
    entropyBase q (PMF.uniformFintype X) id =
      Real.log (Fintype.card X : ℝ) / Real.log q := by
  rw [entropyBase_id, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype X)).mpr rfl]

/-- Base-$q$ entropy is bounded above by $\log_q |X|$. -/
theorem entropyBase_le_log_card [Fintype X] (q : ℕ) (p : PMF Ω) (U : Ω → X) :
    entropyBase q p U ≤ Real.log (Fintype.card X : ℝ) / Real.log q := by
  rw [entropyBase_eq_pmfShannonEntropyReal_div]
  rcases eq_or_ne q 0 with rfl | _
  · simp
  · exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card (p.map U))
      (Real.log_natCast_nonneg q)

/-- Post-composing a random variable with an injective function preserves `entropyBase`. -/
theorem entropyBase_comp_of_injective [Fintype X] [Fintype Y] (q : ℕ) (p : PMF Ω)
    (U : Ω → X) {g : X → Y} (hg : Function.Injective g) :
    entropyBase q p (g ∘ U) = entropyBase q p U := by
  rw [entropyBase_eq_pmfShannonEntropyReal_div, entropyBase_eq_pmfShannonEntropyReal_div,
    ← PMF.map_comp U p g, pmfShannonEntropyReal_map_of_injective (p.map U) hg]

/-- Post-composing a random variable with an equivalence preserves `entropyBase`. -/
theorem entropyBase_comp_equiv [Fintype X] [Fintype Y] (q : ℕ) (p : PMF Ω)
    (U : Ω → X) (e : X ≃ Y) :
    entropyBase q p (e ∘ U) = entropyBase q p U :=
  entropyBase_comp_of_injective q p U e.injective

/-- Deterministic data processing for `entropyBase`: applying a function `g : X → Y` cannot
increase entropy ($H_q(g(U)) \le H_q(U)$). -/
theorem entropyBase_comp_le [Fintype X] [Fintype Y] (q : ℕ) (p : PMF Ω)
    (U : Ω → X) (g : X → Y) :
    entropyBase q p (g ∘ U) ≤ entropyBase q p U := by
  rw [entropyBase_eq_pmfShannonEntropyReal_div, entropyBase_eq_pmfShannonEntropyReal_div,
    ← PMF.map_comp U p g]
  rcases eq_or_ne q 0 with rfl | _
  · simp
  · exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_map_le (p.map U) g)
      (Real.log_natCast_nonneg q)

/-- Joint Shannon entropy of two random variables is bounded by the sum of their marginal entropies:
$H_{\mathbb{R}}((U, V)_\# p) \le H_{\mathbb{R}}(U_\# p) + H_{\mathbb{R}}(V_\# p)$. -/
theorem pmfShannonEntropyReal_prod_le_add [Fintype X] [Fintype Y] (ρ : PMF (X × Y)) :
    pmfShannonEntropyReal ρ ≤
      pmfShannonEntropyReal (ρ.map Prod.fst) + pmfShannonEntropyReal (ρ.map Prod.snd) := by
  let : MeasurableSpace X := ⊤
  let : MeasurableSpace Y := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have hfst : Measurable (Prod.fst : X × Y → X) := measurable_fst
  have hsnd : Measurable (Prod.snd : X × Y → Y) := measurable_snd
  have h1 : pmfShannonEntropyReal ρ = shannonEntropyRVReal (fun z : X × Y ↦ (z.1, z.2))
      ρ.toMeasure := by
    rw [shannonEntropyRVReal_def, show (fun z : X × Y ↦ (z.1, z.2)) = id from rfl,
      MeasureTheory.Measure.map_id, pmfShannonEntropyReal_def, shannonEntropyReal_def]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [MeasureTheory.Measure.real, PMF.toMeasure_apply_singleton ρ z (measurableSet_singleton z)]
  have h2 : pmfShannonEntropyReal (ρ.map Prod.fst) = shannonEntropyRVReal Prod.fst ρ.toMeasure := by
    rw [shannonEntropyRVReal_def, pmfShannonEntropyReal_def, shannonEntropyReal_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [MeasureTheory.Measure.real,
      MeasureTheory.Measure.map_apply hfst (measurableSet_singleton x),
      ← PMF.toMeasure_map_apply Prod.fst ρ {x} hfst (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x)]
  have h3 : pmfShannonEntropyReal (ρ.map Prod.snd) = shannonEntropyRVReal Prod.snd ρ.toMeasure := by
    rw [shannonEntropyRVReal_def, pmfShannonEntropyReal_def, shannonEntropyReal_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [MeasureTheory.Measure.real,
      MeasureTheory.Measure.map_apply hsnd (measurableSet_singleton y),
      ← PMF.toMeasure_map_apply Prod.snd ρ {y} hsnd (measurableSet_singleton y),
      PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y)]
  rw [h1, h2, h3]
  exact shannonEntropyRVReal_prod_le_add hfst.aemeasurable hsnd.aemeasurable

/-- Subadditivity of base-$q$ joint Shannon entropy:
$H_q(U, V) \le H_q(U) + H_q(V)$. -/
theorem entropyBase_prod_le_add [Fintype X] [Fintype Y]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    entropyBase q p (fun ω ↦ (U ω, V ω)) ≤ entropyBase q p U + entropyBase q p V := by
  let ρ := p.map fun ω ↦ (U ω, V ω)
  have h1 : ρ.map Prod.fst = p.map U := PMF.map_comp _ p Prod.fst
  have h2 : ρ.map Prod.snd = p.map V := PMF.map_comp _ p Prod.snd
  rw [entropyBase_eq_pmfShannonEntropyReal_div, entropyBase_eq_pmfShannonEntropyReal_div,
    entropyBase_eq_pmfShannonEntropyReal_div, ← add_div, ← h1, ← h2]
  rcases eq_or_ne q 0 with rfl | _
  · simp
  · exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_prod_le_add ρ)
      (Real.log_natCast_nonneg q)

/-- Base-$q$ conditional Shannon entropy $H_q(U \mid V) = H_q(U, V) - H_q(V)$ of `U : Ω → X`
given `V : Ω → Y` under `p : PMF Ω`. -/
def condEntropyBase [Fintype X] [Fintype Y] (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) : ℝ :=
  entropyBase q p (fun ω ↦ (U ω, V ω)) - entropyBase q p V

/-- Definitional unfolding of `condEntropyBase`. -/
lemma condEntropyBase_def [Fintype X] [Fintype Y] (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    condEntropyBase q p U V = entropyBase q p (fun ω ↦ (U ω, V ω)) - entropyBase q p V := by rfl

/-- Explicit fiber-grouping expression for `condEntropyBase`:
$H_q(U \mid V) = \sum_{y \in Y} P_V(y) H_q(U \mid V = y)$. -/
theorem condEntropyBase_eq_sum_fiberCond [Fintype X] [Fintype Y]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    let ρ := p.map fun ω ↦ (U ω, V ω)
    condEntropyBase q p U V =
      ∑ y : Y, if hy : ρ.map Prod.snd y ≠ 0 then
        (ρ.map Prod.snd y).toReal * pmfEntropyBase q (ρ.fiberCond Prod.snd y hy) else 0 := by
  intro ρ
  have hmap : ρ.map Prod.snd = p.map V := PMF.map_comp (fun ω ↦ (U ω, V ω)) p Prod.snd
  have hgrp := pmfShannonEntropyReal_grouping ρ Prod.snd
  rw [condEntropyBase_def, entropyBase_eq_pmfShannonEntropyReal_div,
    entropyBase_eq_pmfShannonEntropyReal_div, ← hmap, hgrp, ← sub_div, add_sub_cancel_left,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with hy
  · rw [pmfEntropyBase_def, ← pmfShannonEntropyReal_def, mul_div_assoc]
  · exact zero_div _

/-- Binary chain rule: $H_q(U, V) = H_q(V) + H_q(U \mid V)$. -/
theorem entropyBase_prod_eq_add_condEntropyBase [Fintype X] [Fintype Y]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    entropyBase q p (fun ω ↦ (U ω, V ω)) = entropyBase q p V + condEntropyBase q p U V := by
  rw [condEntropyBase_def]; ring

/-- Joint entropy is symmetric in the two components: $H_q(U, V) = H_q(V, U)$. -/
theorem entropyBase_prod_comm [Fintype X] [Fintype Y]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    entropyBase q p (fun ω ↦ (U ω, V ω)) = entropyBase q p (fun ω ↦ (V ω, U ω)) :=
  (entropyBase_comp_equiv q p (fun ω ↦ (U ω, V ω)) (Equiv.prodComm X Y)).symm

/-- Swapped binary chain rule: $H_q(U, V) = H_q(U) + H_q(V \mid U)$. -/
theorem entropyBase_prod_eq_left_add_condEntropyBase [Fintype X] [Fintype Y]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    entropyBase q p (fun ω ↦ (U ω, V ω)) = entropyBase q p U + condEntropyBase q p V U := by
  rw [entropyBase_prod_comm, entropyBase_prod_eq_add_condEntropyBase]

/-- Conditional Shannon entropy $H_q(U \mid V)$ is always nonnegative. -/
theorem condEntropyBase_nonneg [Fintype X] [Fintype Y]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    0 ≤ condEntropyBase q p U V := by
  rw [condEntropyBase_eq_sum_fiberCond]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs with hy
  · exact mul_nonneg ENNReal.toReal_nonneg (pmfEntropyBase_nonneg q _)
  · exact le_rfl

/-- Conditioning reduces entropy: $H_q(U \mid V) \le H_q(U)$. -/
theorem condEntropyBase_le_entropyBase [Fintype X] [Fintype Y]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    condEntropyBase q p U V ≤ entropyBase q p U := by
  linarith [condEntropyBase_def q p U V, entropyBase_prod_le_add q p U V]

/-- Conditional chain rule: $H_q(U, V \mid W) = H_q(V \mid W) + H_q(U \mid V, W)$. -/
theorem condEntropyBase_prod_left [Fintype X] [Fintype Y] [Fintype Z]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    condEntropyBase q p (fun ω ↦ (U ω, V ω)) W =
      condEntropyBase q p V W + condEntropyBase q p U (fun ω ↦ (V ω, W ω)) := by
  have hassoc : entropyBase q p (fun ω ↦ ((U ω, V ω), W ω)) =
      entropyBase q p (fun ω ↦ (U ω, (V ω, W ω))) :=
    (entropyBase_comp_equiv q p (fun ω ↦ ((U ω, V ω), W ω)) (Equiv.prodAssoc X Y Z)).symm
  simp only [condEntropyBase_def]
  linarith

/-- Conditional entropy is invariant under swapping the two conditioning variables:
$H_q(U \mid V, W) = H_q(U \mid W, V)$. -/
theorem condEntropyBase_prod_right_comm [Fintype X] [Fintype Y] [Fintype Z]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    condEntropyBase q p U (fun ω ↦ (V ω, W ω)) = condEntropyBase q p U (fun ω ↦ (W ω, V ω)) := by
  have h1 : entropyBase q p (fun ω ↦ (U ω, (V ω, W ω))) =
      entropyBase q p (fun ω ↦ (U ω, (W ω, V ω))) :=
    (entropyBase_comp_equiv q p (fun ω ↦ (U ω, (V ω, W ω)))
      ((Equiv.refl X).prodCongr (Equiv.prodComm Y Z))).symm
  rw [condEntropyBase_def, condEntropyBase_def, h1, entropyBase_prod_comm q p V W]

/-- Any deterministic function `g ∘ V` of the conditioning variable `V` has zero conditional
entropy: $H_q(g(V) \mid V) = 0$. -/
@[simp, grind =] theorem condEntropyBase_comp_self [Fintype X] [Fintype Y]
    (q : ℕ) (p : PMF Ω) (g : Y → X) (V : Ω → Y) :
    condEntropyBase q p (g ∘ V) V = 0 := by
  have hinj : Function.Injective (fun y : Y ↦ (g y, y)) := fun _ _ h ↦ (Prod.mk.injEq .. ▸ h).2
  rw [condEntropyBase_def, show (fun ω ↦ ((g ∘ V) ω, V ω)) = (fun y ↦ (g y, y)) ∘ V from rfl,
    entropyBase_comp_of_injective q p V hinj, sub_self]

/-- Conditional entropy of a constant random variable vanishes: $H_q(c \mid V) = 0$. -/
@[simp] theorem condEntropyBase_const_left [Fintype X] [Fintype Y]
    (q : ℕ) (p : PMF Ω) (c : X) (V : Ω → Y) :
    condEntropyBase q p (fun _ : Ω ↦ c) V = 0 :=
  condEntropyBase_comp_self q p (fun _ : Y ↦ c) V

/-- Conditioning on a constant leaves `entropyBase` unchanged: $H_q(U \mid c) = H_q(U)$. -/
@[simp] theorem condEntropyBase_const_right [Fintype X] [Fintype Y]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (c : Y) :
    condEntropyBase q p U (fun _ : Ω ↦ c) = entropyBase q p U := by
  have hinj : Function.Injective (fun x : X ↦ (x, c)) := fun _ _ h ↦ (Prod.mk.injEq .. ▸ h).1
  rw [condEntropyBase_def, show (fun ω ↦ (U ω, c)) = (fun x ↦ (x, c)) ∘ U from rfl,
    entropyBase_comp_of_injective q p U hinj, entropyBase_const, sub_zero]

/-- Characterization of vanishing conditional entropy $H_q(U \mid V) = 0$ (for $q \ge 2$):
$U$ is uniquely determined by $V$ on the support of `p`. -/
theorem condEntropyBase_eq_zero_iff_support [Fintype X] [Fintype Y]
    {q : ℕ} (hq : 2 ≤ q) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    condEntropyBase q p U V = 0 ↔
      ∀ ω₁ ω₂ : Ω, p ω₁ ≠ 0 → p ω₂ ≠ 0 → V ω₁ = V ω₂ → U ω₁ = U ω₂ := by
  set ρ := p.map fun ω ↦ (U ω, V ω) with hρ_def
  have hlog : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  rw [condEntropyBase_eq_sum_fiberCond, ← hρ_def, Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by
    split_ifs with hy
    · exact mul_nonneg ENNReal.toReal_nonneg (pmfEntropyBase_nonneg q _)
    · exact le_rfl]
  refine ⟨fun h ω₁ ω₂ hω₁ hω₂ hVeq ↦ ?_, fun h y _ ↦ ?_⟩
  · have hy : ρ.map Prod.snd (V ω₁) ≠ 0 := by
      rw [PMF.map_comp _ p Prod.snd, PMF.map_apply]
      intro h0
      exact hω₁ (by simpa using tsum_eq_zero_iff.mp h0 ω₁)
    have h0 := h (V ω₁) (Finset.mem_univ (V ω₁))
    rw [dite_eq_left hy, mul_eq_zero] at h0
    have hpos : (ρ.map Prod.snd (V ω₁)).toReal ≠ 0 :=
      (ENNReal.toReal_pos hy ((ρ.map Prod.snd).apply_ne_top _)).ne'
    have hent0 := h0.resolve_left hpos
    rw [pmfEntropyBase_def, ← pmfShannonEntropyReal_def, div_eq_zero_iff,
      or_iff_left hlog.ne', pmfShannonEntropyReal_eq_zero_iff] at hent0
    obtain ⟨⟨x₀, y₀⟩, hPure⟩ := hent0
    have hMem : ∀ ω : Ω, p ω ≠ 0 → V ω = V ω₁ → (U ω, V ω) = (x₀, y₀) := fun ω hω hVω ↦ by
      have hρ : ρ (U ω, V ω) ≠ 0 := by
        rw [PMF.map_apply]
        intro h0
        exact hω (by simpa using tsum_eq_zero_iff.mp h0 ω)
      have hfib : ρ.fiberCond Prod.snd (V ω₁) hy (U ω, V ω) ≠ 0 := by
        rw [PMF.fiberCond_apply, Set.indicator_of_mem (by simpa using hVω)]
        exact mul_ne_zero hρ (ENNReal.inv_ne_zero.mpr ((ρ.map Prod.snd).apply_ne_top _))
      rw [hPure, PMF.pure_apply] at hfib
      by_contra hne
      exact hfib (by simp [hne])
    have h1 := (Prod.mk.injEq .. ▸ hMem ω₁ hω₁ rfl).1
    have h2 := (Prod.mk.injEq .. ▸ hMem ω₂ hω₂ hVeq.symm).1
    exact h1.trans h2.symm
  · split_ifs with hy
    · have hmapV : ρ.map Prod.snd = p.map V := PMF.map_comp (fun ω ↦ (U ω, V ω)) p Prod.snd
      have hy' : (p.map V) y ≠ 0 := hmapV ▸ hy
      obtain ⟨ω₀, hω₀, hV₀⟩ : ∃ ω₀ : Ω, p ω₀ ≠ 0 ∧ V ω₀ = y := by
        by_contra! hall
        refine hy' ?_
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro ω
        by_cases hVω : y = V ω
        · have hp0 : p ω = 0 := by_contra fun hne ↦ hall ω hne hVω.symm
          simp [hVω, hp0]
        · simp [hVω]
      have h1 : ρ.fiberCond Prod.snd y hy (U ω₀, y) = 1 := by
        rw [PMF.fiberCond_apply, Set.indicator_of_mem rfl]
        have hρ_eq : ρ (U ω₀, y) = ρ.map Prod.snd y := by
          rw [hmapV, PMF.map_apply, PMF.map_apply]
          refine tsum_congr fun ω ↦ ?_
          by_cases hpω : p ω = 0
          · simp [hpω]
          · by_cases hVy : y = V ω
            · have hUeq : U ω₀ = U ω := h ω₀ ω hω₀ hpω (hV₀.trans hVy)
              simp [hVy, hUeq]
            · simp [hVy]
        rw [hρ_eq]
        exact ENNReal.mul_inv_cancel hy ((ρ.map Prod.snd).apply_ne_top y)
      have hsupp := ((ρ.fiberCond Prod.snd y hy).apply_eq_one_iff (U ω₀, y)).mp h1
      have hPure : ρ.fiberCond Prod.snd y hy = PMF.pure (U ω₀, y) := by
        ext z
        by_cases hz : z = (U ω₀, y)
        · subst hz; simp [h1]
        · simp [((ρ.fiberCond Prod.snd y hy).apply_eq_zero_iff z).mpr (by simp [hsupp, hz]),
            PMF.pure_apply, hz]
      rw [hPure, pmfEntropyBase_pure, mul_zero]
    · rfl

/-- If `U` is determined by `V` via a decoding map `g : Y → X` on the support of `p`, then
$H_q(U \mid V) = 0$. -/
theorem condEntropyBase_eq_zero_of_eq_on_support [Fintype X] [Fintype Y]
    (q : ℕ) (p : PMF Ω) {U : Ω → X} {V : Ω → Y} {g : Y → X}
    (h : ∀ ω : Ω, p ω ≠ 0 → U ω = g (V ω)) :
    condEntropyBase q p U V = 0 := by
  have hmap : p.map (fun ω ↦ (U ω, V ω)) = p.map (fun ω ↦ ((g ∘ V) ω, V ω)) := by
    ext ⟨x, y⟩; rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases hpω : p ω = 0
    · simp [hpω]
    · rw [Function.comp_apply, h ω hpω]
  rw [condEntropyBase_def, entropyBase_def, hmap, ← entropyBase_def, ← condEntropyBase_def,
    condEntropyBase_comp_self]

/-- Base-$q$ mutual information $I_q(U; V) = H_q(U) - H_q(U \mid V)$ of `U : Ω → X` and `V : Ω → Y`
under `p : PMF Ω`. -/
def mutualInfoBase [Fintype X] [Fintype Y] (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) : ℝ :=
  entropyBase q p U - condEntropyBase q p U V

/-- Definitional unfolding of `mutualInfoBase`. -/
lemma mutualInfoBase_def [Fintype X] [Fintype Y]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    mutualInfoBase q p U V = entropyBase q p U - condEntropyBase q p U V := by rfl

/-- Three-entropy expansion of `mutualInfoBase`:
$I_q(U; V) = H_q(U) + H_q(V) - H_q(U, V)$. -/
theorem mutualInfoBase_eq_add_sub_joint [Fintype X] [Fintype Y]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    mutualInfoBase q p U V =
      entropyBase q p U + entropyBase q p V - entropyBase q p (fun ω ↦ (U ω, V ω)) := by
  rw [mutualInfoBase_def, condEntropyBase_def]; ring

/-- Symmetry of base-$q$ mutual information: $I_q(U; V) = I_q(V; U)$. -/
theorem mutualInfoBase_comm [Fintype X] [Fintype Y]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    mutualInfoBase q p U V = mutualInfoBase q p V U := by
  rw [mutualInfoBase_eq_add_sub_joint, mutualInfoBase_eq_add_sub_joint,
    entropyBase_prod_comm]; ring

/-- Expansion of `mutualInfoBase` on the second variable:
$I_q(U; V) = H_q(V) - H_q(V \mid U)$. -/
theorem mutualInfoBase_eq_right_sub_condEntropyBase [Fintype X] [Fintype Y]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    mutualInfoBase q p U V = entropyBase q p V - condEntropyBase q p V U := by
  rw [mutualInfoBase_comm, mutualInfoBase_def]

/-- Nonnegativity of base-$q$ mutual information: $0 \le I_q(U; V)$. -/
theorem mutualInfoBase_nonneg [Fintype X] [Fintype Y]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    0 ≤ mutualInfoBase q p U V :=
  sub_nonneg.mpr (condEntropyBase_le_entropyBase q p U V)

/-- Base-$q$ conditional mutual information
$I_q(U; V \mid W) = H_q(U \mid W) - H_q(U \mid V, W)$. -/
def condMutualInfoBase [Fintype X] [Fintype Y] [Fintype Z]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) : ℝ :=
  condEntropyBase q p U W - condEntropyBase q p U (fun ω ↦ (V ω, W ω))

/-- Definitional unfolding of `condMutualInfoBase`. -/
lemma condMutualInfoBase_def [Fintype X] [Fintype Y] [Fintype Z]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    condMutualInfoBase q p U V W =
      condEntropyBase q p U W - condEntropyBase q p U (fun ω ↦ (V ω, W ω)) := by rfl

/-- Conditional three-entropy expansion of `condMutualInfoBase`:
$I_q(U; V \mid W) = H_q(U \mid W) + H_q(V \mid W) - H_q(U, V \mid W)$. -/
theorem condMutualInfoBase_eq_add_sub_joint [Fintype X] [Fintype Y] [Fintype Z]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    condMutualInfoBase q p U V W =
      condEntropyBase q p U W + condEntropyBase q p V W -
        condEntropyBase q p (fun ω ↦ (U ω, V ω)) W := by
  rw [condMutualInfoBase_def, condEntropyBase_prod_left]; ring

/-- Symmetry of base-$q$ conditional mutual information in its first two arguments:
$I_q(U; V \mid W) = I_q(V; U \mid W)$. -/
theorem condMutualInfoBase_comm [Fintype X] [Fintype Y] [Fintype Z]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    condMutualInfoBase q p U V W = condMutualInfoBase q p V U W := by
  have hcomm : condEntropyBase q p (fun ω ↦ (U ω, V ω)) W =
      condEntropyBase q p (fun ω ↦ (V ω, U ω)) W := by
    rw [condEntropyBase_def, condEntropyBase_def]
    congr 1
    exact (entropyBase_comp_equiv q p (fun ω ↦ ((U ω, V ω), W ω))
      ((Equiv.prodComm X Y).prodCongr (Equiv.refl Z))).symm
  rw [condMutualInfoBase_eq_add_sub_joint, condMutualInfoBase_eq_add_sub_joint, hcomm]; ring

/-- Expansion of `condMutualInfoBase` by conditioning the second variable on the first:
$I_q(U; V \mid W) = H_q(V \mid W) - H_q(V \mid U, W)$. -/
theorem condMutualInfoBase_eq_right_sub_condEntropyBase [Fintype X] [Fintype Y] [Fintype Z]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    condMutualInfoBase q p U V W =
      condEntropyBase q p V W - condEntropyBase q p V (fun ω ↦ (U ω, W ω)) := by
  rw [condMutualInfoBase_comm, condMutualInfoBase_def]

/-- Pushforward of `p.toMeasure` under any measurable map `f` equals `(p.map f).toMeasure`. -/
private lemma toMeasure_map_eq_map_toMeasure {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (p : PMF α) {f : α → β} (hf : Measurable f) :
    p.toMeasure.map f = (p.map f).toMeasure := by
  ext s hs
  rw [MeasureTheory.Measure.map_apply hf hs, PMF.toMeasure_map_apply f p s hf hs]

/-- Bridge between `entropyBase` on a `PMF` and `shannonEntropyRVReal` on `p.toMeasure`. -/
private theorem entropyBase_eq_shannonEntropyRVReal_div
    [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (q : ℕ) (p : PMF Ω) {U : Ω → X} (hU : Measurable U) :
    entropyBase q p U = shannonEntropyRVReal U p.toMeasure / Real.log q := by
  rw [entropyBase_eq_pmfShannonEntropyReal_div, shannonEntropyRVReal_def]
  congr 1
  rw [pmfShannonEntropyReal_def, shannonEntropyReal_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [toMeasure_map_eq_map_toMeasure p hU, MeasureTheory.Measure.real,
    PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x)]

/-- Bridge between `condEntropyBase` on a `PMF` and `condEntropyRVReal` on `p.toMeasure`. -/
private theorem condEntropyBase_eq_condEntropyRVReal_div
    [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (q : ℕ) (p : PMF Ω) {U : Ω → X} {V : Ω → Y} (hU : Measurable U) (hV : Measurable V) :
    condEntropyBase q p U V = condEntropyRVReal U V p.toMeasure / Real.log q := by
  have hprod :=
    shannonEntropyRVReal_prod_eq_right (P := p.toMeasure) hU.aemeasurable hV.aemeasurable
  rw [condEntropyBase_def, entropyBase_eq_shannonEntropyRVReal_div q p (hU.prodMk hV),
    entropyBase_eq_shannonEntropyRVReal_div q p hV, ← sub_div, hprod, add_sub_cancel_left]

/-- Bridge between `condMutualInfoBase` on a `PMF` and `condMutualInfoRVReal` on `p.toMeasure`. -/
private theorem condMutualInfoBase_eq_condMutualInfoRVReal_div
    [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (q : ℕ) (p : PMF Ω) {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    condMutualInfoBase q p U V W = condMutualInfoRVReal U V W p.toMeasure / Real.log q := by
  rw [condMutualInfoBase_def, condEntropyBase_eq_condEntropyRVReal_div q p hU hW,
    condEntropyBase_eq_condEntropyRVReal_div q p hU (hV.prodMk hW), ← sub_div,
    ← condMutualInfoRVReal_eq_cond_sub hU.aemeasurable hV.aemeasurable hW.aemeasurable]

/-- Strong subadditivity (nonnegativity of conditional mutual information):
$0 \le I_q(U; V \mid W)$. -/
theorem condMutualInfoBase_nonneg [Fintype X] [Fintype Y] [Fintype Z]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    0 ≤ condMutualInfoBase q p U V W := by
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSpace X := ⊤
  let : MeasurableSpace Y := ⊤
  let : MeasurableSpace Z := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  have hU : Measurable U := fun _ _ ↦ trivial
  have hV : Measurable V := fun _ _ ↦ trivial
  have hW : Measurable W := fun _ _ ↦ trivial
  rw [condMutualInfoBase_eq_condMutualInfoRVReal_div q p hU hV hW]
  rcases eq_or_ne q 0 with rfl | _
  · simp
  · exact div_nonneg (condMutualInfoRVReal_nonneg hU.aemeasurable hV.aemeasurable hW.aemeasurable)
      (Real.log_natCast_nonneg q)

/-- Exact conditional-independence characterization of vanishing conditional mutual information
$I_q(U; V \mid W) = 0$ for $q \ge 2$:
$$P_W(w) \cdot P_{U,V,W}(x, y, w) = P_{U,W}(x, w) \cdot P_{V,W}(y, w)$$
for all $x \in X$, $y \in Y$, and $w \in Z$. -/
theorem condMutualInfoBase_eq_zero_iff_factor [Fintype X] [Fintype Y] [Fintype Z]
    {q : ℕ} (hq : 2 ≤ q) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    condMutualInfoBase q p U V W = 0 ↔
      ∀ (x : X) (y : Y) (w : Z),
        p.map W w * p.map (fun ω ↦ ((U ω, V ω), W ω)) ((x, y), w) =
          p.map (fun ω ↦ (U ω, W ω)) (x, w) * p.map (fun ω ↦ (V ω, W ω)) (y, w) := by
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSpace X := ⊤
  let : MeasurableSpace Y := ⊤
  let : MeasurableSpace Z := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  have hlog : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hU : Measurable U := fun _ _ ↦ trivial
  have hV : Measurable V := fun _ _ ↦ trivial
  have hW : Measurable W := fun _ _ ↦ trivial
  rw [condMutualInfoBase_eq_condMutualInfoRVReal_div q p hU hV hW, div_eq_zero_iff,
    or_iff_left hlog.ne',
    condMutualInfoRVReal_eq_zero_iff hU.aemeasurable hV.aemeasurable hW.aemeasurable]
  refine forall₃_congr fun x y w ↦ ?_
  have hmapW : p.toMeasure.real (W ⁻¹' {w}) = (p.map W w).toReal := by
    rw [MeasureTheory.Measure.real,
      ← PMF.toMeasure_map_apply W p {w} hW (measurableSet_singleton w),
      PMF.toMeasure_apply_singleton _ w (measurableSet_singleton w)]
  have hmapUW : p.toMeasure.real (U ⁻¹' {x} ∩ W ⁻¹' {w}) =
      (p.map (fun ω ↦ (U ω, W ω)) (x, w)).toReal := by
    have hpre : U ⁻¹' {x} ∩ W ⁻¹' {w} = (fun ω ↦ (U ω, W ω)) ⁻¹' {(x, w)} := by ext ω; simp
    rw [hpre, MeasureTheory.Measure.real,
      ← PMF.toMeasure_map_apply _ p {(x, w)} (hU.prodMk hW) (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ (x, w) (measurableSet_singleton _)]
  have hmapVW : p.toMeasure.real (V ⁻¹' {y} ∩ W ⁻¹' {w}) =
      (p.map (fun ω ↦ (V ω, W ω)) (y, w)).toReal := by
    have hpre : V ⁻¹' {y} ∩ W ⁻¹' {w} = (fun ω ↦ (V ω, W ω)) ⁻¹' {(y, w)} := by ext ω; simp
    rw [hpre, MeasureTheory.Measure.real,
      ← PMF.toMeasure_map_apply _ p {(y, w)} (hV.prodMk hW) (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ (y, w) (measurableSet_singleton _)]
  have hmapUVW : p.toMeasure.real (U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ W ⁻¹' {w})) =
      (p.map (fun ω ↦ ((U ω, V ω), W ω)) ((x, y), w)).toReal := by
    have hpre : U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ W ⁻¹' {w}) =
        (fun ω ↦ ((U ω, V ω), W ω)) ⁻¹' {((x, y), w)} := by ext ω; simp [and_assoc]
    rw [hpre, MeasureTheory.Measure.real,
      ← PMF.toMeasure_map_apply _ p {((x, y), w)} ((hU.prodMk hV).prodMk hW)
        (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ ((x, y), w) (measurableSet_singleton _)]
  rw [hmapW, hmapUW, hmapVW, hmapUVW,
    mul_comm (p.map (fun ω ↦ ((U ω, V ω), W ω)) ((x, y), w)).toReal,
    ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top ((p.map W).apply_ne_top w) ((p.map _).apply_ne_top _))
    (ENNReal.mul_ne_top ((p.map _).apply_ne_top _) ((p.map _).apply_ne_top _))

/-- Strong subadditivity in entropy form:
$H_q(U, V, W) + H_q(W) \le H_q(U, W) + H_q(V, W)$. -/
theorem entropyBase_submodular [Fintype X] [Fintype Y] [Fintype Z]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    entropyBase q p (fun ω ↦ ((U ω, V ω), W ω)) + entropyBase q p W ≤
      entropyBase q p (fun ω ↦ (U ω, W ω)) + entropyBase q p (fun ω ↦ (V ω, W ω)) := by
  have hnn := condMutualInfoBase_nonneg q p U V W
  rw [condMutualInfoBase_eq_add_sub_joint, condEntropyBase_def, condEntropyBase_def,
    condEntropyBase_def] at hnn
  linarith

/-- Adding an observation cannot increase conditional entropy:
$H_q(U \mid V, W) \le H_q(U \mid W)$. -/
theorem condEntropyBase_prod_right_le [Fintype X] [Fintype Y] [Fintype Z]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    condEntropyBase q p U (fun ω ↦ (V ω, W ω)) ≤ condEntropyBase q p U W := by
  linarith [condMutualInfoBase_def q p U V W, condMutualInfoBase_nonneg q p U V W]

/-- Conditional data-processing inequality on the conditioning variable:
$H_q(U \mid V) \le H_q(U \mid h(V))$. -/
theorem condEntropyBase_le_comp_right [Fintype X] [Fintype Y] [Fintype Z]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (h : Y → Z) :
    condEntropyBase q p U V ≤ condEntropyBase q p U (h ∘ V) := by
  have hinj1 : Function.Injective (fun y : Y ↦ (y, h y)) := fun _ _ heq ↦ (Prod.mk.injEq .. ▸ heq).1
  have hinj2 : Function.Injective (fun a : X × Y ↦ (a.1, (a.2, h a.2))) :=
    fun ⟨_, _⟩ ⟨_, _⟩ heq ↦ Prod.ext (Prod.mk.injEq .. ▸ heq).1
      (Prod.mk.injEq .. ▸ (Prod.mk.injEq .. ▸ heq).2).1
  have heq : condEntropyBase q p U (fun ω ↦ (V ω, (h ∘ V) ω)) = condEntropyBase q p U V := by
    rw [condEntropyBase_def, condEntropyBase_def,
      show (fun ω ↦ (V ω, (h ∘ V) ω)) = (fun y ↦ (y, h y)) ∘ V from rfl,
      entropyBase_comp_of_injective q p V hinj1,
      show (fun ω ↦ (U ω, (V ω, (h ∘ V) ω))) =
        (fun xy : X × Y ↦ (xy.1, (xy.2, h xy.2))) ∘ (fun ω ↦ (U ω, V ω)) from rfl,
      entropyBase_comp_of_injective q p (fun ω ↦ (U ω, V ω)) hinj2]
  rw [← heq]
  exact condEntropyBase_prod_right_le q p U V (h ∘ V)

/-- **Equation (5)**: When $W = g(X)$ is a deterministic
function of the source $X$, its conditional mutual information with $X$ given side information $S$
equals its conditional entropy given $S$:
$$I_q(X; W \mid S) = H_q(W \mid S).$$ -/
theorem condMutualInfoBase_self_comp_eq_condEntropyBase [Fintype X] [Fintype Y] [Fintype Z]
    (q : ℕ) (p : PMF Ω) (X_rv : Ω → X) (g : X → Y) (S : Ω → Z) :
    condMutualInfoBase q p X_rv (g ∘ X_rv) S = condEntropyBase q p (g ∘ X_rv) S := by
  rw [condMutualInfoBase_eq_right_sub_condEntropyBase]
  have hzero : condEntropyBase q p (g ∘ X_rv) (fun ω ↦ (X_rv ω, S ω)) = 0 := by
    change condEntropyBase q p ((g ∘ Prod.fst) ∘ fun ω ↦ (X_rv ω, S ω)) (fun ω ↦ (X_rv ω, S ω)) = 0
    exact condEntropyBase_comp_self q p (g ∘ Prod.fst) (fun ω ↦ (X_rv ω, S ω))
  rw [hzero, sub_zero]

/-- Conditional mutual information chain rule:
$I_q((U_1, U_2); V \mid W) = I_q(U_1; V \mid W) + I_q(U_2; V \mid U_1, W)$. -/
theorem condMutualInfoBase_prod_left [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    (q : ℕ) (p : PMF Ω) (U₁ : Ω → X) (U₂ : Ω → Y) (V : Ω → Z) (S : Ω → W) :
    condMutualInfoBase q p (fun ω ↦ (U₁ ω, U₂ ω)) V S =
      condMutualInfoBase q p U₁ V S +
        condMutualInfoBase q p U₂ V (fun ω ↦ (U₁ ω, S ω)) := by
  rw [condMutualInfoBase_eq_right_sub_condEntropyBase,
    condMutualInfoBase_eq_right_sub_condEntropyBase,
    condMutualInfoBase_eq_right_sub_condEntropyBase]
  have hinj2 : Function.Injective (fun a : (X × Y) × W ↦ (a.1.2, (a.1.1, a.2))) :=
    fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦
      have h1 := (Prod.mk.injEq .. ▸ h).1
      have h2 := Prod.mk.injEq .. ▸ (Prod.mk.injEq .. ▸ h).2
      Prod.ext (Prod.ext h2.1 h1) h2.2
  have hinj1 :
      Function.Injective (fun a : Z × ((X × Y) × W) ↦ (a.1, (a.2.1.2, (a.2.1.1, a.2.2)))) :=
    fun ⟨_, a⟩ ⟨_, b⟩ h ↦ Prod.ext (Prod.mk.injEq .. ▸ h).1 (hinj2 (Prod.mk.injEq .. ▸ h).2)
  have hassoc : condEntropyBase q p V (fun ω ↦ ((U₁ ω, U₂ ω), S ω)) =
      condEntropyBase q p V (fun ω ↦ (U₂ ω, (U₁ ω, S ω))) := by
    rw [condEntropyBase_def, condEntropyBase_def,
      ← entropyBase_comp_of_injective q p (fun ω ↦ (V ω, ((U₁ ω, U₂ ω), S ω))) hinj1,
      ← entropyBase_comp_of_injective q p (fun ω ↦ ((U₁ ω, U₂ ω), S ω)) hinj2]; rfl
  rw [hassoc]; ring

/-- When $S = g(X)$ is a function of $X$, $I_q(X; W \mid S) = I_q(X; W) - I_q(W; S)$. -/
theorem condMutualInfoBase_eq_sub_mutualInfoBase_of_comp [Fintype X] [Fintype Y] [Fintype Z]
    (q : ℕ) (p : PMF Ω) (X_rv : Ω → X) (W_rv : Ω → Y) (g : X → Z) :
    condMutualInfoBase q p X_rv W_rv (g ∘ X_rv) =
      mutualInfoBase q p X_rv W_rv - mutualInfoBase q p W_rv (g ∘ X_rv) := by
  have hinj2 : Function.Injective (fun x : X ↦ (x, g x)) := fun _ _ h ↦ (Prod.mk.injEq .. ▸ h).1
  have hinj3 : Function.Injective (fun a : Y × X ↦ (a.1, (a.2, g a.2))) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (Prod.mk.injEq .. ▸ h).1
      (Prod.mk.injEq .. ▸ (Prod.mk.injEq .. ▸ h).2).1
  have hred : condEntropyBase q p W_rv (fun ω ↦ (X_rv ω, (g ∘ X_rv) ω)) =
      condEntropyBase q p W_rv X_rv := by
    rw [condEntropyBase_def, condEntropyBase_def,
      show (fun ω ↦ (X_rv ω, (g ∘ X_rv) ω)) = (fun x ↦ (x, g x)) ∘ X_rv from rfl,
      entropyBase_comp_of_injective q p X_rv hinj2,
      show (fun ω ↦ (W_rv ω, (X_rv ω, (g ∘ X_rv) ω))) =
        (fun a : Y × X ↦ (a.1, (a.2, g a.2))) ∘ (fun ω ↦ (W_rv ω, X_rv ω)) from rfl,
      entropyBase_comp_of_injective q p (fun ω ↦ (W_rv ω, X_rv ω)) hinj3]
  rw [condMutualInfoBase_eq_right_sub_condEntropyBase, hred,
    mutualInfoBase_eq_right_sub_condEntropyBase, mutualInfoBase_def]
  ring

/-- Pushing forward a product PMF `PMF.pi p` coordinatewise along `U` yields the product PMF
`PMF.pi (fun i ↦ (p i).map (U i))`. -/
theorem pmf_pi_map_coord {ι : Type*} [Fintype ι]
    {α β : ι → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (U : ∀ i, α i → β i) :
    (PMF.pi p).map (fun x i ↦ U i (x i)) = PMF.pi (fun i ↦ (p i).map (U i)) := by
  classical
  let _ : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  ext y
  rw [PMF.map_apply, tsum_fintype, PMF.pi_apply]
  have hfun : ∀ i : ι, (p i).map (U i) (y i) = ∑ a : α i, if y i = U i a then p i a else 0 := by
    intro i; rw [PMF.map_apply, tsum_fintype]
  simp_rw [hfun, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hyx : y = fun i ↦ U i (x i)
  · rw [ite_eq_left hyx, PMF.pi_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : y i = U i (x i) := congrFun hyx i
    rw [ite_eq_left hi]
  · rw [ite_eq_right hyx]
    have hex : ∃ i : ι, y i ≠ U i (x i) := by
      by_contra! hall
      exact hyx (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)

/-- Additivity of base-$q$ entropy for coordinatewise functions on a product PMF `PMF.pi p`. -/
theorem entropyBase_pi_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ i, Finite (α i)] [∀ i, Fintype (β i)]
    (q : ℕ) (p : ∀ i, PMF (α i)) (U : ∀ i, α i → β i) :
    entropyBase q (PMF.pi p) (fun x i ↦ U i (x i)) =
      ∑ i : ι, entropyBase q (p i) (U i) := by
  rw [entropyBase_def, pmf_pi_map_coord, pmfEntropyBase_pi]
  rfl

/-- Additivity of base-$q$ entropy for $n$ i.i.d. copies of a random variable `U : Ω → X`. -/
theorem entropyBase_pi_const_map [Finite Ω] [Fintype X]
    (q n : ℕ) (p : PMF Ω) (U : Ω → X) :
    entropyBase q (PMF.pi fun _ : Fin n ↦ p) (fun ω t ↦ U (ω t)) =
      (n : ℝ) * entropyBase q p U := by
  rw [entropyBase_def, pmf_pi_map_coord, pmfEntropyBase_pi_const, entropyBase_def]

/-- Additivity of base-$q$ conditional entropy for $n$ i.i.d. copies of `(U, V)`. -/
theorem condEntropyBase_pi_const_map [Finite Ω] [Fintype X] [Fintype Y]
    (q n : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    condEntropyBase q (PMF.pi fun _ : Fin n ↦ p) (fun ω t ↦ U (ω t)) (fun ω t ↦ V (ω t)) =
      (n : ℝ) * condEntropyBase q p U V := by
  let e : (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) :=
    { toFun := fun f ↦ (fun t ↦ (f t).1, fun t ↦ (f t).2)
      invFun := fun uv t ↦ (uv.1 t, uv.2 t)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have heq : entropyBase q (PMF.pi fun _ : Fin n ↦ p)
      (fun ω ↦ ((fun t ↦ U (ω t)), (fun t ↦ V (ω t)))) =
      entropyBase q (PMF.pi fun _ : Fin n ↦ p) (fun ω t ↦ (U (ω t), V (ω t))) :=
    entropyBase_comp_equiv q (PMF.pi fun _ : Fin n ↦ p) (fun ω t ↦ (U (ω t), V (ω t))) e
  rw [condEntropyBase_def, heq,
    entropyBase_pi_const_map q n p (fun ω ↦ (U ω, V ω)),
    entropyBase_pi_const_map q n p V,
    condEntropyBase_def, mul_sub]

/-- Splitting an i.i.d. product PMF `PMF.pi (fun _ : Fin n ↦ p)` into coordinate `t` and the
remaining coordinates `{s : Fin n // s ≠ t}` yields a product PMF `p.prod (PMF.pi _)`. -/
theorem pmf_pi_map_split_coord [Finite Ω] (n : ℕ) (p : PMF Ω) (t : Fin n) :
    (PMF.pi fun _ : Fin n ↦ p).map
        (fun ω ↦ (ω t, fun s : {s : Fin n // s ≠ t} ↦ ω s.1)) =
      p.prod (PMF.pi fun _ : {s : Fin n // s ≠ t} ↦ p) := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let e : (Fin n → Ω) ≃ Ω × ({s : Fin n // s ≠ t} → Ω) :=
    { toFun := fun ω ↦ (ω t, fun s ↦ ω s.1)
      invFun := fun ar s ↦ if h : s = t then ar.1 else ar.2 ⟨s, h⟩
      left_inv := fun ω ↦ by
        funext s; by_cases h : s = t
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨a, r⟩ ↦ by
        ext
        · simp
        · rename_i s
          dsimp
          rw [dite_eq_right s.2] }
  ext ⟨a, r⟩
  change (PMF.pi fun _ : Fin n ↦ p).map e (a, r) =
    p.prod (PMF.pi fun _ : {s : Fin n // s ≠ t} ↦ p) (a, r)
  rw [PMF.map_apply, tsum_eq_single (e.symm (a, r))]
  · rw [e.apply_symm_apply, ite_eq_left rfl, PMF.pi_apply, PMF.prod_apply, PMF.pi_apply,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
    congr 1
    · simp [e]
    · refine Finset.prod_bij (fun s hs ↦ ⟨s, (Finset.mem_erase.mp hs).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨s, hs⟩ _ ↦ ⟨s, Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩, rfl⟩)
        (fun s hs ↦ ?_)
      have hne : s ≠ t := (Finset.mem_erase.mp hs).1
      simp [e, hne]
  · intro ω hne
    have hne' : (a, r) ≠ e ω := fun h ↦ hne (by rw [h, e.symm_apply_apply])
    rw [ite_eq_right hne']

/-- Independence of coordinates under `PMF.pi`: for any `t : Fin n` and `g : Ω → X`,
the $t$-th coordinate `g (ω t)` is independent of all other coordinates
`fun s : {s : Fin n // s ≠ t} ↦ ω s.1`, so conditioning on them leaves its entropy unchanged. -/
theorem condEntropyBase_pi_coord_compl [Fintype Ω] [Fintype X]
    (q n : ℕ) (p : PMF Ω) (g : Ω → X) (t : Fin n) :
    condEntropyBase q (PMF.pi fun _ : Fin n ↦ p)
      (fun ω ↦ g (ω t)) (fun ω (s : {s : Fin n // s ≠ t}) ↦ ω s.1) =
      entropyBase q p g := by
  classical
  let rest : (Fin n → Ω) → ({s : Fin n // s ≠ t} → Ω) := fun ω s ↦ ω s.1
  let qRest : PMF ({s : Fin n // s ≠ t} → Ω) := PMF.pi fun _ : {s : Fin n // s ≠ t} ↦ p
  have hmap_pair :
      (PMF.pi fun _ : Fin n ↦ p).map (fun ω ↦ (g (ω t), rest ω)) =
        (p.map g).prod qRest := by
    have hcomp : (fun ω : Fin n → Ω ↦ (g (ω t), rest ω)) =
        Prod.map g id ∘ fun ω ↦ (ω t, rest ω) := rfl
    rw [hcomp, ← PMF.map_comp, pmf_pi_map_split_coord]
    ext ⟨x, r⟩
    rw [PMF.map_apply, PMF.prod_apply, PMF.map_apply, ← ENNReal.tsum_mul_right, tsum_prod']
    refine tsum_congr fun a ↦ ?_
    rw [tsum_eq_single r]
    · by_cases hgx : x = g a
      · simp [hgx, PMF.prod_apply, qRest]
      · simp [hgx]
    · intro r' hne
      have hne' : (x, r) ≠ Prod.map g id (a, r') := fun h ↦ hne (Prod.mk.injEq .. ▸ h).2.symm
      rw [ite_eq_right hne']
  have hmap_rest :
      (PMF.pi fun _ : Fin n ↦ p).map rest = qRest := by
    have hcomp : rest = Prod.snd ∘ fun ω ↦ (ω t, rest ω) := rfl
    rw [hcomp, ← PMF.map_comp, pmf_pi_map_split_coord]
    ext r
    rw [PMF.map_apply, tsum_prod']
    have hinner : ∀ a : Ω,
        (∑' r' : {s : Fin n // s ≠ t} → Ω,
          @ite ℝ≥0∞ (r = (a, r').2) (Classical.propDecidable _) (p.prod qRest (a, r')) 0) =
          p a * qRest r := fun a ↦ by
      rw [tsum_eq_single r]
      · simp [PMF.prod_apply]
      · intro r' hne; simp [Ne.symm hne]
    rw [tsum_congr hinner, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
  rw [condEntropyBase_def, entropyBase_def, entropyBase_def, hmap_pair, hmap_rest,
    pmfEntropyBase_prod, add_sub_cancel_right, entropyBase_def]

/-- Every outcome in a finite nonempty type `Ω` has strictly positive mass under
`PMF.uniformFintype Ω`. -/
theorem uniformFintype_apply_ne_zero [Fintype Ω] [Nonempty Ω] (ω : Ω) :
    PMF.uniformFintype Ω ω ≠ 0 := by
  simp [PMF.uniformFintype_apply]

/-- Fiber-sum representation of `pmfShannonEntropyReal ((PMF.uniformFintype Ω).map U)` over `Ω`:
$$H_{\mathbb{R}}(U_\# P_{\mathrm{unif}}) = \log |\Omega| -
  \frac{1}{|\Omega|} \sum_{\omega \in \Omega}
  \log |\{\omega' \in \Omega \mid U(\omega') = U(\omega)\}|.$$ -/
theorem pmfShannonEntropyReal_map_uniformFintype [Fintype Ω] [Nonempty Ω]
    [Fintype X] [DecidableEq X] (U : Ω → X) :
    pmfShannonEntropyReal ((PMF.uniformFintype Ω).map U) =
      Real.log (Fintype.card Ω : ℝ) -
        (∑ ω : Ω, Real.log ((Finset.univ.filter fun ω' : Ω ↦ U ω' = U ω).card : ℝ)) /
          (Fintype.card Ω : ℝ) := by
  rw [pmfShannonEntropyReal_def]
  simp_rw [uniformFintype_map_toReal]
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ x : X,
      Real.negMulLog (((Finset.univ.filter fun ω : Ω ↦ U ω = x).card : ℝ) /
        (Fintype.card Ω : ℝ)) =
        ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ U ω = x),
          (Real.log (Fintype.card Ω : ℝ) -
            Real.log ((Finset.univ.filter fun ω' : Ω ↦ U ω' = U ω).card : ℝ)) /
              (Fintype.card Ω : ℝ) := fun x ↦ by
    set S := Finset.univ.filter fun ω : Ω ↦ U ω = x
    by_cases hS : S.card = 0
    · have hempty : S = ∅ := Finset.card_eq_zero.mp hS
      simp [hempty, Real.negMulLog]
    · have hScard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS
      have hcongr : (∑ ω ∈ S,
          (Real.log (Fintype.card Ω : ℝ) -
            Real.log ((Finset.univ.filter fun ω' : Ω ↦ U ω' = U ω).card : ℝ)) /
              (Fintype.card Ω : ℝ)) =
          ∑ _ω ∈ S, (Real.log (Fintype.card Ω : ℝ) - Real.log (S.card : ℝ)) /
            (Fintype.card Ω : ℝ) :=
        Finset.sum_congr rfl fun ω hω ↦ by
          have hUω : U ω = x := (Finset.mem_filter.mp hω).2
          simp only [hUω, S]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, Real.negMulLog, Real.log_div hScard hN]
      ring
  simp_rw [hterm]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _), ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ hN]

/-- **Fiber-counting formula for `entropyBase` under a uniform distribution**:
$$H_q(U) = \frac{1}{\log q}\left(\log |\Omega| - \frac{1}{|\Omega|} \sum_{\omega \in \Omega}
  \log |\{\omega' \in \Omega \mid U(\omega') = U(\omega)\}|\right).$$ -/
theorem entropyBase_uniformFintype_eq [Fintype Ω] [Nonempty Ω]
    [Fintype X] [DecidableEq X] (q : ℕ) (U : Ω → X) :
    entropyBase q (PMF.uniformFintype Ω) U =
      (Real.log (Fintype.card Ω : ℝ) -
        (∑ ω : Ω, Real.log ((Finset.univ.filter fun ω' : Ω ↦ U ω' = U ω).card : ℝ)) /
          (Fintype.card Ω : ℝ)) / Real.log q := by
  rw [entropyBase_eq_pmfShannonEntropyReal_div, pmfShannonEntropyReal_map_uniformFintype]

/-- **Fiber-counting formula for `condEntropyBase` under a uniform distribution**:
$$H_q(U \mid V) = \frac{1}{|\Omega| \log q} \sum_{\omega \in \Omega}
  \left(\log |\{\omega' \mid V(\omega') = V(\omega)\}| -
    \log |\{\omega' \mid U(\omega') = U(\omega) \land V(\omega') = V(\omega)\}|\right).$$ -/
theorem condEntropyBase_uniformFintype_eq [Fintype Ω] [Nonempty Ω]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (q : ℕ) (U : Ω → X) (V : Ω → Y) :
    condEntropyBase q (PMF.uniformFintype Ω) U V =
      ((∑ ω : Ω, Real.log ((Finset.univ.filter fun ω' : Ω ↦ V ω' = V ω).card : ℝ)) -
        (∑ ω : Ω, Real.log ((Finset.univ.filter fun ω' : Ω ↦
          U ω' = U ω ∧ V ω' = V ω).card : ℝ))) /
        ((Fintype.card Ω : ℝ) * Real.log q) := by
  rw [condEntropyBase_def, entropyBase_uniformFintype_eq, entropyBase_uniformFintype_eq]
  simp only [Prod.mk.injEq]
  ring

/-- When every fiber of `U : Ω → X` has constant cardinality `c`, its base-$q$ entropy under
`PMF.uniformFintype Ω` is $(\log |\Omega| - \log c) / \log q$. -/
theorem entropyBase_uniformFintype_of_const_fiber [Fintype Ω] [Nonempty Ω]
    [Fintype X] [DecidableEq X] (q : ℕ) (U : Ω → X) (c : ℕ)
    (hc : ∀ ω : Ω, (Finset.univ.filter fun ω' : Ω ↦ U ω' = U ω).card = c) :
    entropyBase q (PMF.uniformFintype Ω) U =
      (Real.log (Fintype.card Ω : ℝ) - Real.log (c : ℝ)) / Real.log q := by
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [entropyBase_uniformFintype_eq]
  simp_rw [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hN]

/-- When every fiber of `V : Ω → Y` has cardinality `cV` and every joint fiber of `(U, V)` has
cardinality `cUV`, the conditional entropy $H_q(U \mid V)$ under `PMF.uniformFintype Ω` equals
$(\log c_V - \log c_{UV}) / \log q$. -/
theorem condEntropyBase_uniformFintype_of_const_fiber [Fintype Ω] [Nonempty Ω]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (q : ℕ) (U : Ω → X) (V : Ω → Y) (cV cUV : ℕ)
    (hcV : ∀ ω : Ω, (Finset.univ.filter fun ω' : Ω ↦ V ω' = V ω).card = cV)
    (hcUV : ∀ ω : Ω, (Finset.univ.filter fun ω' : Ω ↦ U ω' = U ω ∧ V ω' = V ω).card = cUV) :
    condEntropyBase q (PMF.uniformFintype Ω) U V =
      (Real.log (cV : ℝ) - Real.log (cUV : ℝ)) / Real.log q := by
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [condEntropyBase_uniformFintype_eq]
  simp_rw [hcV, hcUV, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_sub,
    mul_div_mul_left _ _ hN]

/-- If `e : Ω ≃ X × Y` has first projection `U`, every fiber of `U` has cardinality `|Y|`. -/
theorem card_fiber_of_equiv_prod [Fintype Ω] [DecidableEq X] [Fintype Y]
    (U : Ω → X) (e : Ω ≃ X × Y) (he : ∀ ω : Ω, (e ω).1 = U ω) (ω : Ω) :
    (Finset.univ.filter fun ω' : Ω ↦ U ω' = U ω).card = Fintype.card Y := by
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun (ω' : Ω) _ ↦ (e ω').2)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun ω₁ h₁ ω₂ h₂ h2 ↦ e.injective <| Prod.ext
      ((he ω₁).trans <| (Finset.mem_filter.mp h₁).2.trans <|
        (Finset.mem_filter.mp h₂).2.symm.trans (he ω₂).symm) h2)
    (fun y _ ↦ ⟨e.symm (U ω, y),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← he, Equiv.apply_symm_apply]⟩,
      by simp⟩)

attribute [irreducible] entropyBase

end EntropyBase

end Papers.arxiv_2502_13688
