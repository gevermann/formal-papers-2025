module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Jaure, Christopher Maulen, "Existence
   and uniqueness of Remotely Almost Periodic solutions of differential equations and
   applications", arXiv:2509.11069, https://arxiv.org/abs/2509.11069. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.Filter.IsBounded
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Remotely Almost Periodic Functions and Function-Space Foundations

This module formalizes under standard Lean axioms the function-space foundations from Section 1
of Diego Jaure and Christopher Maulén, *Existence and uniqueness of Remotely Almost Periodic
solutions of differential equations and applications* (`arXiv:2509.11069`), together with the
algebraic, analytic, and composition properties used in Sections 2 and 3.

## Main declarations

- `Papers.arxiv_2509_11069.IsRelativelyDenseOn`,
  `Papers.arxiv_2509_11069.IsRelativelyDense`: relative density on subsets of `ℝ` and on `ℝ`.
- `Papers.arxiv_2509_11069.epsPeriodSet`,
  `Papers.arxiv_2509_11069.IsBohrAlmostPeriodicOn`,
  `Papers.arxiv_2509_11069.odeIsBohrAlmostPeriodic_iff_isBohrAlmostPeriodicOn_univ`,
  `Papers.arxiv_2509_11069.odeIsBohrAlmostPeriodic_of_periodic`: Bohr almost periodic functions
  (reusing canonical `ODE.IsBohrAlmostPeriodic` on `ℝ`), bounded uniform continuity on `ℝ`, and
  Bohr almost periodicity of continuous periodic functions.
- `Papers.arxiv_2509_11069.IsBoundedUniformlyContinuous`,
  `Papers.arxiv_2509_11069.IsSlowlyOscillating`,
  `Papers.arxiv_2509_11069.remoteTranslationSet`,
  `Papers.arxiv_2509_11069.IsRemotelyAlmostPeriodic`,
  `Papers.arxiv_2509_11069.rapSubmodule`: `BUC`, `SO`, and `RAP` spaces on normed groups,
  guarded `Filter.limsup` characterization `mem_remoteTranslationSet_iff`, Euclidean
  specializations, and closed Banach submodule structure in `ℝ →ᵇ E`.
- `Papers.arxiv_2509_11069.IsBoundedUniformlyContinuous.isRemotelyAlmostPeriodic_iff_bochner`,
  `Papers.arxiv_2509_11069.isRelativelyDense_iInter_remoteTranslationSet`: Bochner asymptotic
  total-boundedness characterization, common `ε`-remote-translation vectors for finite families,
  and algebraic/analytic closure (sums, products, scalar/operator actions, shifts, nonzero time
  rescaling, uniform limits, and bounded uniformly continuous derivatives).
- `Papers.arxiv_2509_11069.IsUniformlyRAPOn`,
  `Papers.arxiv_2509_11069.IsUniformlyRAPOn.comp_rap`: uniformly remotely almost periodic
  parameterized families and Nemytskii composition.
- `Papers.arxiv_2509_11069.isSlowlyOscillating_inv_one_add_sq`,
  `Papers.arxiv_2509_11069.not_odeIsBohrAlmostPeriodic_inv_one_add_sq`,
  `Papers.arxiv_2509_11069.tentSquares`,
  `Papers.arxiv_2509_11069.not_isRemotelyAlmostPeriodic_tentSquares`: concrete separation
  witnesses for `AP ⊊ RAP ⊊ BUC`.

## Source correspondence

- Section 1, lines 149–154: Bohr `ε`-periods and almost periodic functions on `ℝ` and `[0, ∞)`.
- Section 1, lines 215–223: `BUC(ℝ : ℂ^n)` and slowly oscillating functions `SO(ℝ : ℂ^n)`.
- Section 1, Definition 1.1 (`\label{rap}`, lines 226–238): `T(f, ε)`, `RAP(ℝ : ℂ^n)`, closed
  Banach subspace of `BUC`, and relative density of common `ε`-remote-translation vectors.

## Formalization Notes

None in the scope of this module.
-/

@[expose] public section

open scoped BoundedContinuousFunction

namespace Papers.arxiv_2509_11069

/-! ### Relative density on subsets and on `ℝ` -/

/-- `S ⊆ ℝ` is relatively dense in `I ⊆ ℝ` if some `l > 0` makes `[a, a + l]` meet `S ∩ I` for
all `a ∈ I`. -/
def IsRelativelyDenseOn (I S : Set ℝ) : Prop :=
  ∃ l > 0, ∀ a ∈ I, ∃ τ ∈ S, τ ∈ I ∧ a ≤ τ ∧ τ ≤ a + l

/-- Definitional unfolding of `IsRelativelyDenseOn`. -/
lemma isRelativelyDenseOn_def (I S : Set ℝ) :
    IsRelativelyDenseOn I S = (∃ l > 0, ∀ a ∈ I, ∃ τ ∈ S, τ ∈ I ∧ a ≤ τ ∧ τ ≤ a + l) := rfl

/-- Characterization of `IsRelativelyDenseOn`. -/
@[simp, grind =]
lemma isRelativelyDenseOn_iff {I S : Set ℝ} :
    IsRelativelyDenseOn I S ↔ ∃ l > 0, ∀ a ∈ I, ∃ τ ∈ S, τ ∈ I ∧ a ≤ τ ∧ τ ≤ a + l := Iff.rfl

/-- `S ⊆ ℝ` is relatively dense in `ℝ` if some `l > 0` makes every `[a, a + l]` meet `S`. -/
def IsRelativelyDense (S : Set ℝ) : Prop :=
  ∃ l > 0, ∀ a : ℝ, ∃ τ ∈ S, a ≤ τ ∧ τ ≤ a + l

/-- Definitional unfolding of `IsRelativelyDense`. -/
lemma isRelativelyDense_def (S : Set ℝ) :
    IsRelativelyDense S = (∃ l > 0, ∀ a : ℝ, ∃ τ ∈ S, a ≤ τ ∧ τ ≤ a + l) := rfl

/-- Characterization of `IsRelativelyDense`. -/
@[simp, grind =]
lemma isRelativelyDense_iff {S : Set ℝ} :
    IsRelativelyDense S ↔ ∃ l > 0, ∀ a : ℝ, ∃ τ ∈ S, a ≤ τ ∧ τ ≤ a + l := Iff.rfl

/-- `Set.univ` is relatively dense in `ℝ`. -/
lemma isRelativelyDense_univ : IsRelativelyDense Set.univ :=
  ⟨1, zero_lt_one, fun a ↦ ⟨a, trivial, le_rfl, by linarith⟩⟩

/-- Relative density on `I` is monotone in the target set. -/
lemma IsRelativelyDenseOn.mono {I S T : Set ℝ} (hS : IsRelativelyDenseOn I S) (hST : S ⊆ T) :
    IsRelativelyDenseOn I T :=
  let ⟨l, hl, h⟩ := hS
  ⟨l, hl, fun a ha ↦ let ⟨τ, hτS, hτI, h1, h2⟩ := h a ha; ⟨τ, hST hτS, hτI, h1, h2⟩⟩

/-- Relative density on `ℝ` is monotone in the target set. -/
lemma IsRelativelyDense.mono {S T : Set ℝ} (hS : IsRelativelyDense S) (hST : S ⊆ T) :
    IsRelativelyDense T :=
  let ⟨l, hl, h⟩ := hS
  ⟨l, hl, fun a ↦ let ⟨τ, hτS, h1, h2⟩ := h a; ⟨τ, hST hτS, h1, h2⟩⟩

/-- Preimage under negation preserves relative density on `ℝ`. -/
lemma IsRelativelyDense.preimage_neg {S : Set ℝ} (hS : IsRelativelyDense S) :
    IsRelativelyDense ((-·) ⁻¹' S) := by
  rcases hS with ⟨l, hl, h⟩
  refine ⟨l, hl, fun a ↦ ?_⟩
  rcases h (-(a + l)) with ⟨τ, hτ, h1, h2⟩
  exact ⟨-τ, by simpa using hτ, by linarith, by linarith⟩

/-- Negation symmetry of relative density on `ℝ`. -/
lemma isRelativelyDense_preimage_neg_iff {S : Set ℝ} :
    IsRelativelyDense ((-·) ⁻¹' S) ↔ IsRelativelyDense S :=
  ⟨fun h ↦ by simpa using h.preimage_neg, fun h ↦ h.preimage_neg⟩

/-- Relative density on `[0, ∞)` upgrades to relative density on `ℝ` when `T` contains `0`, `S`,
and `-S` (in particular when `τ ∈ T ↔ -τ ∈ T` and `0 ∈ T`). -/
lemma IsRelativelyDenseOn.isRelativelyDense_of_zero_mem_of_neg {S T : Set ℝ}
    (hS : IsRelativelyDenseOn (Set.Ici 0) S) (h0 : (0 : ℝ) ∈ T) (hST : S ⊆ T)
    (hneg : ∀ τ ∈ S, -τ ∈ T) : IsRelativelyDense T := by
  rcases hS with ⟨l, hl, h⟩
  refine ⟨l, hl, fun a ↦ ?_⟩
  by_cases ha : 0 ≤ a
  · rcases h a (Set.mem_Ici.mpr ha) with ⟨τ, hτS, _, h1, h2⟩; exact ⟨τ, hST hτS, h1, h2⟩
  · by_cases hal : -l ≤ a
    · exact ⟨0, h0, by linarith, by linarith⟩
    · rcases h (-(a + l)) (Set.mem_Ici.mpr (by linarith)) with ⟨τ, hτS, _, h1, h2⟩
      exact ⟨-τ, hneg τ hτS, by linarith, by linarith⟩

/-- Preimage under nonzero left multiplication preserves relative density on `ℝ`. -/
lemma IsRelativelyDense.preimage_mul_left {S : Set ℝ} (hS : IsRelativelyDense S) {c : ℝ}
    (hc : c ≠ 0) : IsRelativelyDense ((c * ·) ⁻¹' S) := by
  rcases hS with ⟨l, hl, h⟩
  have habs : 0 < |c| := abs_pos.mpr hc
  refine ⟨l / |c|, div_pos hl habs, fun a ↦ ?_⟩
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · rcases h (c * a - l) with ⟨σ, hσ, h1, _⟩
    refine ⟨σ / c, by simp [mul_div_cancel₀ _ hc, hσ],
      (le_div_iff_of_neg hc_neg).mpr (by linarith), ?_⟩
    rw [abs_of_neg hc_neg, (by field_simp [hc]; ring : a + l / -c = (c * a - l) / c)]
    exact div_le_div_of_nonpos_of_le hc_neg.le h1
  · rcases h (c * a) with ⟨σ, hσ, h1, h2⟩
    refine ⟨σ / c, by simp [mul_div_cancel₀ _ hc, hσ],
      (le_div_iff₀ hc_pos).mpr (by linarith), ?_⟩
    rw [abs_of_pos hc_pos, (by field_simp [hc] : a + l / c = (c * a + l) / c)]
    exact (div_le_div_iff_of_pos_right hc_pos).mpr h2

/-! ### Bounded uniformly continuous and Bohr almost periodic functions -/

section NormedGroup

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

private lemma norm_add_three_le (a b c : E) : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)

/-- `f : ℝ → E` is bounded and uniformly continuous (`BUC`) if it is uniformly continuous on `ℝ`
and globally bounded in norm. -/
def IsBoundedUniformlyContinuous (f : ℝ → E) : Prop :=
  UniformContinuous f ∧ ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C

/-- Definitional unfolding of `IsBoundedUniformlyContinuous`. -/
lemma isBoundedUniformlyContinuous_def (f : ℝ → E) :
    IsBoundedUniformlyContinuous f = (UniformContinuous f ∧ ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) := rfl

/-- Characterization of `IsBoundedUniformlyContinuous`. -/
@[simp, grind =]
lemma isBoundedUniformlyContinuous_iff {f : ℝ → E} :
    IsBoundedUniformlyContinuous f ↔ UniformContinuous f ∧ ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C := Iff.rfl

/-- Every bounded uniformly continuous function admits a nonnegative norm bound. -/
lemma IsBoundedUniformlyContinuous.exists_nonneg_bound {f : ℝ → E}
    (hf : IsBoundedUniformlyContinuous f) : ∃ C ≥ 0, ∀ t : ℝ, ‖f t‖ ≤ C :=
  let ⟨C, hC⟩ := hf.2; ⟨max 0 C, le_max_left 0 C, fun t ↦ (hC t).trans (le_max_right 0 C)⟩

/-- Constant functions `ℝ → E` are bounded and uniformly continuous. -/
lemma isBoundedUniformlyContinuous_const (v : E) :
    IsBoundedUniformlyContinuous (fun _ : ℝ ↦ v) :=
  ⟨uniformContinuous_const, ‖v‖, fun _ ↦ le_rfl⟩

/-- Pairing of bounded uniformly continuous functions into `E × F`. -/
lemma IsBoundedUniformlyContinuous.prodMk {f : ℝ → E} {g : ℝ → F}
    (hf : IsBoundedUniformlyContinuous f) (hg : IsBoundedUniformlyContinuous g) :
    IsBoundedUniformlyContinuous (fun t ↦ (f t, g t)) :=
  let ⟨Cf, hCf⟩ := hf.2; let ⟨Cg, hCg⟩ := hg.2
  ⟨hf.1.prodMk hg.1, max Cf Cg, fun t ↦ max_le_max (hCf t) (hCg t)⟩

/-- Right time translation preserves `IsBoundedUniformlyContinuous`. -/
lemma IsBoundedUniformlyContinuous.comp_add_right {f : ℝ → E}
    (hf : IsBoundedUniformlyContinuous f) (α : ℝ) :
    IsBoundedUniformlyContinuous (fun t ↦ f (t + α)) :=
  let ⟨C, hC⟩ := hf.2
  ⟨hf.1.comp (uniformContinuous_id.add uniformContinuous_const), C, fun t ↦ hC (t + α)⟩

/-- Left time scaling `t ↦ f (c * t)` preserves `IsBoundedUniformlyContinuous`. -/
lemma IsBoundedUniformlyContinuous.comp_mul_left {f : ℝ → E}
    (hf : IsBoundedUniformlyContinuous f) (c : ℝ) :
    IsBoundedUniformlyContinuous (fun t ↦ f (c * t)) :=
  let ⟨C, hC⟩ := hf.2
  ⟨hf.1.comp (ContinuousLinearMap.mul ℝ ℝ c).uniformContinuous, C, fun t ↦ hC (c * t)⟩

/-- Canonical bundling of `f : ℝ → E` satisfying `IsBoundedUniformlyContinuous f` into `ℝ →ᵇ E`. -/
noncomputable def IsBoundedUniformlyContinuous.toBCF {f : ℝ → E}
    (hf : IsBoundedUniformlyContinuous f) : ℝ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup f hf.1.continuous hf.2.choose hf.2.choose_spec

/-- Evaluation of `IsBoundedUniformlyContinuous.toBCF` recovers `f`. -/
@[simp, grind =]
lemma IsBoundedUniformlyContinuous.toBCF_apply {f : ℝ → E}
    (hf : IsBoundedUniformlyContinuous f) (t : ℝ) : hf.toBCF t = f t := rfl

/-- The set of positive Bohr `ε`-periods of `f : ℝ → E` on `I ⊆ ℝ`. -/
def epsPeriodSet (I : Set ℝ) (f : ℝ → E) (ε : ℝ) : Set ℝ :=
  {τ : ℝ | 0 < τ ∧ ∀ t ∈ I, ‖f (t + τ) - f t‖ ≤ ε}

/-- Definitional unfolding of `epsPeriodSet`. -/
lemma epsPeriodSet_def (I : Set ℝ) (f : ℝ → E) (ε : ℝ) :
    epsPeriodSet I f ε = {τ : ℝ | 0 < τ ∧ ∀ t ∈ I, ‖f (t + τ) - f t‖ ≤ ε} := rfl

/-- Membership characterization for `epsPeriodSet`. -/
@[simp, grind =]
lemma mem_epsPeriodSet_iff {I : Set ℝ} {f : ℝ → E} {ε τ : ℝ} :
    τ ∈ epsPeriodSet I f ε ↔ 0 < τ ∧ ∀ t ∈ I, ‖f (t + τ) - f t‖ ≤ ε := Iff.rfl

/-- Bohr almost periodicity of `f : ℝ → E` on a subset `I ⊆ ℝ`. -/
def IsBohrAlmostPeriodicOn (I : Set ℝ) (f : ℝ → E) : Prop :=
  ContinuousOn f I ∧ ∀ ε > 0, IsRelativelyDenseOn (Set.Ici 0) (epsPeriodSet I f ε)

/-- Definitional unfolding of `IsBohrAlmostPeriodicOn`. -/
lemma isBohrAlmostPeriodicOn_def (I : Set ℝ) (f : ℝ → E) :
    IsBohrAlmostPeriodicOn I f =
      (ContinuousOn f I ∧ ∀ ε > 0, IsRelativelyDenseOn (Set.Ici 0) (epsPeriodSet I f ε)) := rfl

/-- Characterization of `IsBohrAlmostPeriodicOn`. -/
@[simp, grind =]
lemma isBohrAlmostPeriodicOn_iff {I : Set ℝ} {f : ℝ → E} :
    IsBohrAlmostPeriodicOn I f ↔
      ContinuousOn f I ∧ ∀ ε > 0, IsRelativelyDenseOn (Set.Ici 0) (epsPeriodSet I f ε) := Iff.rfl

/-- Canonical `ODE.IsBohrAlmostPeriodic f` on `ℝ` is equivalent to
`IsBohrAlmostPeriodicOn Set.univ f` (with positive `ε`-periods relatively dense in `[0, ∞)`). -/
theorem odeIsBohrAlmostPeriodic_iff_isBohrAlmostPeriodicOn_univ {f : ℝ → E} :
    ODE.IsBohrAlmostPeriodic f ↔ IsBohrAlmostPeriodicOn Set.univ f := by
  rw [ODE.isBohrAlmostPeriodic_iff]
  constructor
  · rintro ⟨hcont, hrel⟩
    refine ⟨hcont.continuousOn, fun ε hε ↦ ?_⟩
    rcases hrel ε hε with ⟨L, hL, hrelL⟩
    refine ⟨L + 1, by positivity, fun a (ha : 0 ≤ a) ↦ ?_⟩
    rcases hrelL (a + 1) with ⟨τ, ⟨hτ_lo, hτ_hi⟩, hτ_per⟩
    exact ⟨τ, ⟨by linarith, fun t _ ↦ hτ_per t⟩, Set.mem_Ici.mpr (by linarith),
      by linarith, by linarith⟩
  · rintro ⟨hcont, hrel⟩
    refine ⟨continuousOn_univ.mp hcont, fun ε hε ↦ ?_⟩
    rcases hrel ε hε with ⟨l, hl, hrell⟩
    refine ⟨l, hl, fun a ↦ ?_⟩
    by_cases ha : 0 ≤ a
    · rcases hrell a (Set.mem_Ici.mpr ha) with ⟨τ, ⟨_, hτ_per⟩, _, hτ_lo, hτ_hi⟩
      exact ⟨τ, ⟨hτ_lo, hτ_hi⟩, fun t ↦ hτ_per t trivial⟩
    · by_cases hal : 0 ≤ a + l
      · exact ⟨0, ⟨by linarith, hal⟩, fun t ↦ by simp [hε.le]⟩
      · rcases hrell (-(a + l)) (Set.mem_Ici.mpr (by linarith)) with
          ⟨σ, ⟨_, hσ_per⟩, _, hσ_lo, hσ_hi⟩
        refine ⟨-σ, ⟨by linarith, by linarith⟩, fun t ↦ ?_⟩
        have ht := hσ_per (t - σ) trivial
        rwa [sub_add_cancel, norm_sub_rev, sub_eq_add_neg t σ] at ht

/-- Every Bohr almost periodic function on `ℝ` is bounded and uniformly continuous. -/
theorem isBoundedUniformlyContinuous_of_odeIsBohrAlmostPeriodic {f : ℝ → E}
    (hf : ODE.IsBohrAlmostPeriodic f) : IsBoundedUniformlyContinuous f := by
  have hf_cont : Continuous f := (ODE.isBohrAlmostPeriodic_iff.mp hf).1
  have hf' := odeIsBohrAlmostPeriodic_iff_isBohrAlmostPeriodicOn_univ.mp hf
  have hshift : ∀ ε > 0, ∀ l : ℝ,
      (∀ a ∈ Set.Ici (0 : ℝ), ∃ τ ∈ epsPeriodSet Set.univ f ε,
        τ ∈ Set.Ici (0 : ℝ) ∧ a ≤ τ ∧ τ ≤ a + l) →
      ∀ x : ℝ, ∃ σ : ℝ, x + σ ∈ Set.Icc (0 : ℝ) l ∧ ∀ z : ℝ, ‖f (z + σ) - f z‖ ≤ ε := by
    intro ε hε l hper x
    by_cases hx0 : x ≤ 0
    · rcases hper (-x) (Set.mem_Ici.mpr (by linarith)) with ⟨τ, hτ, _, h1, h2⟩
      exact ⟨τ, ⟨by linarith, by linarith⟩, fun z ↦ hτ.2 z trivial⟩
    · by_cases hxl : x ≤ l
      · exact ⟨0, ⟨by linarith, by linarith⟩, fun z ↦ by simp [hε.le]⟩
      · rcases hper (x - l) (Set.mem_Ici.mpr (by linarith)) with ⟨τ, hτ, _, h1, h2⟩
        refine ⟨-τ, ⟨by linarith, by linarith⟩, fun z ↦ ?_⟩
        have hz := hτ.2 (z - τ) trivial
        rwa [sub_add_cancel, norm_sub_rev, sub_eq_add_neg z τ] at hz
  refine ⟨Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_, ?_⟩
  · rcases hf'.2 (ε / 4) (by positivity) with ⟨l, _, hper⟩
    have hucK := isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Set.Icc (-1 : ℝ) (l + 1)) hf_cont.continuousOn
    rcases Metric.uniformContinuousOn_iff.mp hucK (ε / 4) (by positivity) with ⟨δ₀, hδ₀, hK_dist⟩
    refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun x y hxy ↦ ?_⟩
    have hxy0 : dist x y < δ₀ := hxy.trans_le (min_le_left _ _)
    have hxy1 := abs_lt.mp (by simpa only [Real.dist_eq] using hxy.trans_le (min_le_right _ _))
    rcases hshift (ε / 4) (by positivity) l hper x with ⟨σ, hxK, hσ⟩
    have hmid : dist (f (x + σ)) (f (y + σ)) < ε / 4 :=
      hK_dist (x + σ) ⟨by linarith [hxK.1], by linarith [hxK.2]⟩
        (y + σ) ⟨by linarith [hxK.1], by linarith [hxK.2]⟩ (by simpa [dist_add_right] using hxy0)
    rw [dist_eq_norm] at hmid ⊢
    calc ‖f x - f y‖
        = ‖(f x - f (x + σ)) + (f (x + σ) - f (y + σ)) + (f (y + σ) - f y)‖ := by abel_nf
      _ ≤ ‖f x - f (x + σ)‖ + ‖f (x + σ) - f (y + σ)‖ + ‖f (y + σ) - f y‖ :=
          norm_add_three_le _ _ _
      _ < ε := by rw [norm_sub_rev (f x)]; linarith [hσ x, hσ y]
  · rcases hf'.2 1 zero_lt_one with ⟨l, _, hper⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc 0 l) hf_cont.continuousOn
    refine ⟨M + 1, fun t ↦ ?_⟩
    rcases hshift 1 zero_lt_one l hper t with ⟨σ, htK, hσ⟩
    calc ‖f t‖ = ‖f (t + σ) - (f (t + σ) - f t)‖ := by abel_nf
      _ ≤ ‖f (t + σ)‖ + ‖f (t + σ) - f t‖ := norm_sub_le _ _
      _ ≤ M + 1 := add_le_add (hM (t + σ) htK) (hσ t)

/-- Every continuous periodic function on `ℝ` with period `T > 0` is Bohr almost periodic. -/
theorem odeIsBohrAlmostPeriodic_of_periodic {f : ℝ → E} {T : ℝ}
    (hper : Function.Periodic f T) (hT : 0 < T) (hcont : Continuous f) :
    ODE.IsBohrAlmostPeriodic f := by
  rw [odeIsBohrAlmostPeriodic_iff_isBohrAlmostPeriodicOn_univ]
  refine ⟨hcont.continuousOn, fun ε hε ↦ ⟨T, hT, fun a (ha : 0 ≤ a) ↦ ?_⟩⟩
  let n : ℕ := ⌊a / T⌋₊ + 1
  have hn_pos : 0 < (n : ℝ) := by positivity
  refine ⟨(n : ℝ) * T, ⟨mul_pos hn_pos hT, fun t _ ↦ ?_⟩, mul_nonneg hn_pos.le hT.le,
    ((div_lt_iff₀ hT).mp (by dsimp [n]; exact_mod_cast Nat.lt_floor_add_one (a / T))).le, ?_⟩
  · rw [hper.nat_mul n t, sub_self, norm_zero]; exact hε.le
  · have hle : (⌊a / T⌋₊ : ℝ) ≤ a / T := Nat.floor_le (div_nonneg ha hT.le)
    calc (n : ℝ) * T = ((⌊a / T⌋₊ : ℝ) + 1) * T := by push_cast [n]; rfl
      _ ≤ (a / T + 1) * T := mul_le_mul_of_nonneg_right (by linarith) hT.le
      _ = a + T := by field_simp [hT.ne']

/-! ### Slowly oscillating and remotely almost periodic functions -/

private lemma eventually_cocompact_real_iff {P : ℝ → Prop} :
    (∀ᶠ t in Filter.cocompact ℝ, P t) ↔ ∃ R > 0, ∀ t : ℝ, R ≤ |t| → P t := by
  rw [cocompact_eq_atBot_atTop, Filter.eventually_sup, Filter.eventually_atBot,
    Filter.eventually_atTop]
  refine ⟨fun ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ ↦ ⟨max 1 (max (-A) B), by positivity, fun t ht ↦ ?_⟩,
    fun ⟨R, _, h⟩ ↦ ⟨⟨-R, fun t ht ↦ h t (by rw [abs_of_nonpos (by linarith)]; linarith)⟩,
      ⟨R, fun t ht ↦ h t (by rw [abs_of_nonneg (by linarith)]; exact ht)⟩⟩⟩
  have hAB : max (-A) B ≤ |t| := (le_max_right 1 _).trans ht
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at hAB; exact hB t ((le_max_right (-A) B).trans hAB)
  · rw [abs_of_neg ht0] at hAB; exact hA t (by linarith [le_max_left (-A) B])

/-- `f : ℝ → E` is slowly oscillating (`SO`) if it is bounded and uniformly continuous and
`‖f (t + a) - f t‖ → 0` along `Filter.cocompact ℝ` for every shift `a ∈ ℝ`. -/
def IsSlowlyOscillating (f : ℝ → E) : Prop :=
  IsBoundedUniformlyContinuous f ∧
    ∀ a : ℝ, Filter.Tendsto (fun t : ℝ ↦ ‖f (t + a) - f t‖) (Filter.cocompact ℝ) (nhds 0)

/-- Definitional unfolding of `IsSlowlyOscillating`. -/
lemma isSlowlyOscillating_def (f : ℝ → E) :
    IsSlowlyOscillating f =
      (IsBoundedUniformlyContinuous f ∧
        ∀ a : ℝ, Filter.Tendsto (fun t : ℝ ↦ ‖f (t + a) - f t‖) (Filter.cocompact ℝ) (nhds 0)) :=
  rfl

/-- Characterization of `IsSlowlyOscillating`. -/
@[simp, grind =]
lemma isSlowlyOscillating_iff {f : ℝ → E} :
    IsSlowlyOscillating f ↔
      IsBoundedUniformlyContinuous f ∧
        ∀ a : ℝ, Filter.Tendsto (fun t : ℝ ↦ ‖f (t + a) - f t‖) (Filter.cocompact ℝ) (nhds 0) :=
  Iff.rfl

/-- Concrete `|t| ≥ R` characterization of slowly oscillating functions on `ℝ`. -/
theorem isSlowlyOscillating_iff_forall_abs {f : ℝ → E} :
    IsSlowlyOscillating f ↔
      IsBoundedUniformlyContinuous f ∧
        ∀ a : ℝ, ∀ ε > 0, ∃ R > 0, ∀ t : ℝ, R ≤ |t| → ‖f (t + a) - f t‖ < ε := by
  refine and_congr_right fun _ ↦ forall_congr' fun a ↦ ?_
  rw [Metric.tendsto_nhds]
  refine forall₂_congr fun ε _ ↦ ?_
  rw [eventually_cocompact_real_iff]; simp only [Real.dist_eq, sub_zero, abs_norm]

/-- Any bounded uniformly continuous function converging along `Filter.cocompact ℝ` is slowly
oscillating. -/
lemma IsBoundedUniformlyContinuous.isSlowlyOscillating_of_tendsto_cocompact {f : ℝ → E} {L : E}
    (hf : IsBoundedUniformlyContinuous f)
    (hL : Filter.Tendsto f (Filter.cocompact ℝ) (nhds L)) : IsSlowlyOscillating f :=
  ⟨hf, fun a ↦ by
    have hshift : Filter.Tendsto (fun t : ℝ ↦ f (t + a)) (Filter.cocompact ℝ) (nhds L) :=
      hL.comp (le_of_eq (Homeomorph.addRight a).map_cocompact)
    simpa only [sub_self, norm_zero] using (hshift.sub hL).norm⟩

/-- The set `T(f, ε)` of `ε`-remote-translation vectors of `f : ℝ → E`. -/
def remoteTranslationSet (f : ℝ → E) (ε : ℝ) : Set ℝ :=
  {τ : ℝ | Filter.limsup (fun t : ℝ ↦ ‖f (t + τ) - f t‖) (Filter.cocompact ℝ) < ε}

/-- Definitional unfolding of `remoteTranslationSet`. -/
lemma remoteTranslationSet_def (f : ℝ → E) (ε : ℝ) :
    remoteTranslationSet f ε =
      {τ : ℝ | Filter.limsup (fun t : ℝ ↦ ‖f (t + τ) - f t‖) (Filter.cocompact ℝ) < ε} := rfl

/-- Raw `Filter.limsup` membership characterization for `remoteTranslationSet`. -/
@[simp, grind =]
lemma mem_remoteTranslationSet_limsup_iff {f : ℝ → E} {ε τ : ℝ} :
    τ ∈ remoteTranslationSet f ε ↔
      Filter.limsup (fun t : ℝ ↦ ‖f (t + τ) - f t‖) (Filter.cocompact ℝ) < ε := Iff.rfl

/-- `0` is an `ε`-remote-translation vector for every `f : ℝ → E` and `ε > 0`. -/
lemma zero_mem_remoteTranslationSet (f : ℝ → E) {ε : ℝ} (hε : 0 < ε) :
    (0 : ℝ) ∈ remoteTranslationSet f ε := by
  simpa only [mem_remoteTranslationSet_limsup_iff, add_zero, sub_self, norm_zero,
    Filter.limsup_const] using hε

/-- Negation symmetry of `remoteTranslationSet`. -/
lemma neg_mem_remoteTranslationSet_iff {f : ℝ → E} {ε τ : ℝ} :
    -τ ∈ remoteTranslationSet f ε ↔ τ ∈ remoteTranslationSet f ε := by
  simp only [mem_remoteTranslationSet_limsup_iff]
  have heq : Filter.limsup (fun t : ℝ ↦ ‖f (t + -τ) - f t‖) (Filter.cocompact ℝ) =
      Filter.limsup (fun t : ℝ ↦ ‖f (t + τ) - f t‖) (Filter.cocompact ℝ) := by
    conv_lhs => rw [← (Homeomorph.addRight τ).map_cocompact, ← Filter.limsup_comp]
    refine Filter.limsup_congr (Filter.Eventually.of_forall fun s ↦ ?_)
    change ‖f (s + τ + -τ) - f (s + τ)‖ = ‖f (s + τ) - f s‖
    rw [add_neg_cancel_right, norm_sub_rev]
  rw [heq]

/-- Guarded characterization of `remoteTranslationSet` for bounded `f : ℝ → E`, discharging both
coboundedness and boundedness of `Filter.limsup` along `Filter.cocompact ℝ`. -/
theorem mem_remoteTranslationSet_iff {f : ℝ → E} (hf : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) {ε τ : ℝ} :
    τ ∈ remoteTranslationSet f ε ↔
      ∃ ε' < ε, ∃ R > 0, ∀ t : ℝ, R ≤ |t| → ‖f (t + τ) - f t‖ ≤ ε' := by
  rcases hf with ⟨C, hC⟩
  let u : ℝ → ℝ := fun t ↦ ‖f (t + τ) - f t‖
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) (Filter.cocompact ℝ) u :=
    Filter.isCoboundedUnder_le_of_le (Filter.cocompact ℝ) fun _ ↦ norm_nonneg _
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) (Filter.cocompact ℝ) u :=
    ⟨2 * C, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun t ↦ by
      calc ‖f (t + τ) - f t‖ ≤ ‖f (t + τ)‖ + ‖f t‖ := norm_sub_le _ _
        _ ≤ C + C := add_le_add (hC (t + τ)) (hC t)
        _ = 2 * C := by ring)⟩
  rw [mem_remoteTranslationSet_limsup_iff]
  refine ⟨fun hlt ↦ ?_, fun ⟨ε', hε', R, hR, hR_le⟩ ↦ (Filter.limsup_le_of_le hcobdd
    (eventually_cocompact_real_iff.mpr ⟨R, hR, hR_le⟩)).trans_lt hε'⟩
  obtain ⟨ε', h1, h2⟩ := exists_between hlt
  rcases eventually_cocompact_real_iff.mp
      ((Filter.eventually_lt_of_limsup_lt h1 hbdd).mono fun _ ht ↦ ht.le) with ⟨R, hR, hR_le⟩
  exact ⟨ε', h2, R, hR, hR_le⟩

/-- Convenience wrapper for `mem_remoteTranslationSet_iff` under `IsBoundedUniformlyContinuous`. -/
lemma IsBoundedUniformlyContinuous.mem_remoteTranslationSet_iff {f : ℝ → E}
    (hf : IsBoundedUniformlyContinuous f) {ε τ : ℝ} :
    τ ∈ remoteTranslationSet f ε ↔
      ∃ ε' < ε, ∃ R > 0, ∀ t : ℝ, R ≤ |t| → ‖f (t + τ) - f t‖ ≤ ε' :=
  Papers.arxiv_2509_11069.mem_remoteTranslationSet_iff hf.2

/-- Monotonicity of `remoteTranslationSet` with respect to `ε`. -/
lemma remoteTranslationSet_mono {f : ℝ → E} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    remoteTranslationSet f ε₁ ⊆ remoteTranslationSet f ε₂ :=
  fun _ hτ ↦ lt_of_lt_of_le hτ hε

/-- `f : ℝ → E` is remotely almost periodic (`RAP`) if it is bounded and uniformly continuous and
for every `ε > 0`, `remoteTranslationSet f ε` is relatively dense in `ℝ`. -/
def IsRemotelyAlmostPeriodic (f : ℝ → E) : Prop :=
  IsBoundedUniformlyContinuous f ∧ ∀ ε > 0, IsRelativelyDense (remoteTranslationSet f ε)

/-- Definitional unfolding of `IsRemotelyAlmostPeriodic`. -/
lemma isRemotelyAlmostPeriodic_def (f : ℝ → E) :
    IsRemotelyAlmostPeriodic f =
      (IsBoundedUniformlyContinuous f ∧ ∀ ε > 0, IsRelativelyDense (remoteTranslationSet f ε)) :=
  rfl

/-- Characterization of `IsRemotelyAlmostPeriodic`. -/
@[simp, grind =]
lemma isRemotelyAlmostPeriodic_iff {f : ℝ → E} :
    IsRemotelyAlmostPeriodic f ↔
      IsBoundedUniformlyContinuous f ∧ ∀ ε > 0, IsRelativelyDense (remoteTranslationSet f ε) :=
  Iff.rfl

/-- Concrete specialization of `IsRemotelyAlmostPeriodic` to `EuclideanSpace ℂ (Fin n)`. -/
abbrev IsRemotelyAlmostPeriodicComplex (n : ℕ) (f : ℝ → EuclideanSpace ℂ (Fin n)) : Prop :=
  IsRemotelyAlmostPeriodic f

/-- Concrete specialization of `IsRemotelyAlmostPeriodic` to `EuclideanSpace ℝ (Fin n)`. -/
abbrev IsRemotelyAlmostPeriodicReal (n : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsRemotelyAlmostPeriodic f

/-- Constant functions `ℝ → E` are remotely almost periodic. -/
lemma isRemotelyAlmostPeriodic_const (v : E) :
    IsRemotelyAlmostPeriodic (fun _ : ℝ ↦ v) :=
  ⟨isBoundedUniformlyContinuous_const v, fun _ hε ↦ isRelativelyDense_univ.mono fun _ _ ↦ by
    simpa only [mem_remoteTranslationSet_limsup_iff, sub_self, norm_zero, Filter.limsup_const]
      using hε⟩

/-- Every slowly oscillating function is remotely almost periodic. -/
theorem IsSlowlyOscillating.isRemotelyAlmostPeriodic {f : ℝ → E} (hf : IsSlowlyOscillating f) :
    IsRemotelyAlmostPeriodic f :=
  ⟨hf.1, fun _ hε ↦ isRelativelyDense_univ.mono fun τ _ ↦ by
    rwa [mem_remoteTranslationSet_limsup_iff, (hf.2 τ).limsup_eq]⟩

/-- Every Bohr almost periodic function on `ℝ` is remotely almost periodic. -/
theorem isRemotelyAlmostPeriodic_of_odeIsBohrAlmostPeriodic {f : ℝ → E}
    (hf : ODE.IsBohrAlmostPeriodic f) : IsRemotelyAlmostPeriodic f := by
  have hf' := odeIsBohrAlmostPeriodic_iff_isBohrAlmostPeriodicOn_univ.mp hf
  have hbuc := isBoundedUniformlyContinuous_of_odeIsBohrAlmostPeriodic hf
  refine ⟨hbuc, fun ε hε ↦ ?_⟩
  have hsub : epsPeriodSet Set.univ f (ε / 2) ⊆ remoteTranslationSet f ε :=
    fun τ hτ ↦ hbuc.mem_remoteTranslationSet_iff.mpr
      ⟨ε / 2, half_lt_self hε, 1, zero_lt_one, fun t _ ↦ hτ.2 t trivial⟩
  exact (hf'.2 (ε / 2) (half_pos hε)).isRelativelyDense_of_zero_mem_of_neg
    (zero_mem_remoteTranslationSet f hε) hsub
    (fun τ hτ ↦ neg_mem_remoteTranslationSet_iff.mpr (hsub hτ))

/-! ### Bochner asymptotic total-boundedness, joint remote-translation vectors, and closure -/

/-- Bochner-type asymptotic total-boundedness characterization of remotely almost periodic
functions. -/
theorem IsBoundedUniformlyContinuous.isRemotelyAlmostPeriodic_iff_bochner {f : ℝ → E}
    (hf : IsBoundedUniformlyContinuous f) :
    IsRemotelyAlmostPeriodic f ↔
      ∀ ε > 0, ∃ S : Finset ℝ, ∀ t : ℝ, ∃ s ∈ S, ∃ ε' < ε, ∃ R > 0,
        ∀ u : ℝ, R ≤ |u| → ‖f (u + t) - f (u + s)‖ ≤ ε' := by
  constructor
  · intro hrap ε hε
    rcases hrap.2 (ε / 3) (by positivity) with ⟨l, _, hrel⟩
    rcases Metric.uniformContinuous_iff.mp hf.1 (ε / 3) (by positivity) with ⟨δ, hδ, hδ_uc⟩
    let step : ℝ := δ / 2
    have hstep : 0 < step := half_pos hδ
    let N : ℕ := ⌊l / step⌋₊ + 1
    refine ⟨(Finset.range N).image (fun k : ℕ ↦ (k : ℝ) * step), fun t ↦ ?_⟩
    rcases hrel (-t) with ⟨τ, hτ_mem, hτ1, hτ2⟩
    rcases hf.mem_remoteTranslationSet_iff.mp hτ_mem with ⟨ε₁, hε₁, R₁, hR₁, hτ_bound⟩
    let k : ℕ := ⌊(t + τ) / step⌋₊
    have hk_lt : k < N := Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith) hstep.le))
    refine ⟨(k : ℝ) * step, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, rfl⟩,
      2 * ε / 3, by linarith, R₁ + |t| + 1, by positivity, fun u hu ↦ ?_⟩
    have h1 : (k : ℝ) * step ≤ t + τ :=
      (le_div_iff₀ hstep).mp (Nat.floor_le (div_nonneg (by linarith) hstep.le))
    have h2 : t + τ < ((k : ℝ) + 1) * step :=
      (div_lt_iff₀ hstep).mp (by exact_mod_cast Nat.lt_floor_add_one ((t + τ) / step))
    have hdist_s : |(u + t + τ) - (u + ((k : ℝ) * step))| < δ := by
      dsimp only [step] at h1 h2 ⊢; rw [abs_lt]; constructor <;> linarith
    have huc_bound : ‖f (u + t + τ) - f (u + (k : ℝ) * step)‖ ≤ ε / 3 := by
      have hlt := hδ_uc (by simpa only [Real.dist_eq] using hdist_s)
      rw [dist_eq_norm] at hlt; exact hlt.le
    have hut_ge : R₁ ≤ |u + t| := by
      have h := abs_add_le (u + t) (-t); rw [add_neg_cancel_right, abs_neg] at h; linarith
    calc ‖f (u + t) - f (u + (k : ℝ) * step)‖
        = ‖(f (u + t + τ) - f (u + (k : ℝ) * step)) - (f (u + t + τ) - f (u + t))‖ := by abel_nf
      _ ≤ ‖f (u + t + τ) - f (u + (k : ℝ) * step)‖ + ‖f (u + t + τ) - f (u + t)‖ := norm_sub_le _ _
      _ ≤ 2 * ε / 3 := by linarith [hτ_bound (u + t) hut_ge]
  · intro hboch
    refine ⟨hf, fun ε hε ↦ ?_⟩
    rcases hboch ε hε with ⟨S, hS⟩
    let M : ℝ := ∑ s ∈ S, |s|
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨2 * M + 1, by positivity, fun a ↦ ?_⟩
    rcases hS (a + M) with ⟨s, hsS, ε', hε', R₁, hR₁, hs_bound⟩
    have hs_abs := abs_le.mp (Finset.single_le_sum (fun x _ ↦ abs_nonneg x) hsS)
    refine ⟨a + M - s, hf.mem_remoteTranslationSet_iff.mpr
      ⟨ε', hε', R₁ + |s| + 1, by positivity, fun v hv ↦ ?_⟩, by linarith, by linarith⟩
    have htri : |v| ≤ |v - s| + |s| := by simpa only [sub_add_cancel] using abs_add_le (v - s) s
    have h := hs_bound (v - s) (by linarith)
    rwa [(by ring : v - s + (a + M) = v + (a + M - s)), (by ring : v - s + s = v)] at h

/-- Pairing of two remotely almost periodic functions into `E × F`. -/
theorem IsRemotelyAlmostPeriodic.prodMk {f : ℝ → E} {g : ℝ → F}
    (hf : IsRemotelyAlmostPeriodic f) (hg : IsRemotelyAlmostPeriodic g) :
    IsRemotelyAlmostPeriodic (fun t ↦ (f t, g t)) := by
  classical
  have hbuc := hf.1.prodMk hg.1
  rw [hbuc.isRemotelyAlmostPeriodic_iff_bochner]
  intro ε hε
  rcases (hf.1.isRemotelyAlmostPeriodic_iff_bochner.mp hf) (ε / 2) (half_pos hε) with ⟨Sf, hSf⟩
  rcases (hg.1.isRemotelyAlmostPeriodic_iff_bochner.mp hg) (ε / 2) (half_pos hε) with ⟨Sg, hSg⟩
  let Cell : ℝ × ℝ → Set ℝ := fun p ↦
    {t : ℝ | (∃ ε₁ < ε / 2, ∃ R₁ > 0, ∀ u : ℝ, R₁ ≤ |u| → ‖f (u + t) - f (u + p.1)‖ ≤ ε₁) ∧
      (∃ ε₂ < ε / 2, ∃ R₂ > 0, ∀ u : ℝ, R₂ ≤ |u| → ‖g (u + t) - g (u + p.2)‖ ≤ ε₂)}
  have hex : ∀ p : ℝ × ℝ, ∃ r : ℝ, (Cell p).Nonempty → r ∈ Cell p := fun p ↦
    if hp : (Cell p).Nonempty then ⟨hp.some, fun _ ↦ hp.some_mem⟩ else ⟨0, fun hp' ↦ (hp hp').elim⟩
  choose rep hrep using hex
  refine ⟨(Sf ×ˢ Sg).image rep, fun t ↦ ?_⟩
  rcases hSf t with ⟨s₁, hs₁, hft⟩; rcases hSg t with ⟨s₂, hs₂, hgt⟩
  have hrep_cell : rep (s₁, s₂) ∈ Cell (s₁, s₂) := hrep (s₁, s₂) ⟨t, hft, hgt⟩
  rcases hft with ⟨ε₁, hε₁, R₁, hR₁, hb₁⟩; rcases hgt with ⟨ε₂, hε₂, R₂, hR₂, hb₂⟩
  rcases hrep_cell with ⟨⟨ε₁', hε₁', R₁', hR₁', hb₁'⟩, ⟨ε₂', hε₂', R₂', hR₂', hb₂'⟩⟩
  refine ⟨rep (s₁, s₂), Finset.mem_image.mpr ⟨(s₁, s₂), Finset.mem_product.mpr ⟨hs₁, hs₂⟩, rfl⟩,
    max (ε₁ + ε₁') (ε₂ + ε₂'), max_lt (by linarith) (by linarith),
    max (max R₁ R₁') (max R₂ R₂'), by positivity, fun u hu ↦ ?_⟩
  change max ‖f (u + t) - f (u + rep (s₁, s₂))‖ ‖g (u + t) - g (u + rep (s₁, s₂))‖ ≤ _
  refine max_le_max ?_ ?_
  · calc ‖f (u + t) - f (u + rep (s₁, s₂))‖
        = ‖(f (u + t) - f (u + s₁)) - (f (u + rep (s₁, s₂)) - f (u + s₁))‖ := by abel_nf
      _ ≤ ‖f (u + t) - f (u + s₁)‖ + ‖f (u + rep (s₁, s₂)) - f (u + s₁)‖ := norm_sub_le _ _
      _ ≤ ε₁ + ε₁' := add_le_add (hb₁ u (((le_max_left R₁ R₁').trans (le_max_left _ _)).trans hu))
          (hb₁' u (((le_max_right R₁ R₁').trans (le_max_left _ _)).trans hu))
  · calc ‖g (u + t) - g (u + rep (s₁, s₂))‖
        = ‖(g (u + t) - g (u + s₂)) - (g (u + rep (s₁, s₂)) - g (u + s₂))‖ := by abel_nf
      _ ≤ ‖g (u + t) - g (u + s₂)‖ + ‖g (u + rep (s₁, s₂)) - g (u + s₂)‖ := norm_sub_le _ _
      _ ≤ ε₂ + ε₂' := add_le_add (hb₂ u (((le_max_left R₂ R₂').trans (le_max_right _ _)).trans hu))
          (hb₂' u (((le_max_right R₂ R₂').trans (le_max_right _ _)).trans hu))

/-- Common `ε`-remote-translation vectors of two remotely almost periodic functions form a
relatively dense set in `ℝ`. -/
theorem IsRemotelyAlmostPeriodic.isRelativelyDense_inter_remoteTranslationSet
    {f : ℝ → E} {g : ℝ → F} (hf : IsRemotelyAlmostPeriodic f) (hg : IsRemotelyAlmostPeriodic g)
    {ε : ℝ} (hε : 0 < ε) :
    IsRelativelyDense (remoteTranslationSet f ε ∩ remoteTranslationSet g ε) := by
  have hprod := hf.prodMk hg
  refine (hprod.2 ε hε).mono fun τ hτ ↦ ?_
  rcases hprod.1.mem_remoteTranslationSet_iff.mp hτ with ⟨ε', hε', R, hR, hbound⟩
  exact ⟨hf.1.mem_remoteTranslationSet_iff.mpr
      ⟨ε', hε', R, hR, fun t ht ↦ (le_max_left _ _).trans (hbound t ht)⟩,
    hg.1.mem_remoteTranslationSet_iff.mpr
      ⟨ε', hε', R, hR, fun t ht ↦ (le_max_right _ _).trans (hbound t ht)⟩⟩

/-- Post-composition of a remotely almost periodic function `f : ℝ → E` with a map `Φ : E → F`
that is bounded and uniformly continuous on a set containing the range of `f`. -/
theorem IsRemotelyAlmostPeriodic.comp_uniformContinuousOn {f : ℝ → E} {Φ : E → F} {S : Set E}
    (hf : IsRemotelyAlmostPeriodic f) (hfS : ∀ t : ℝ, f t ∈ S)
    (hΦ_uc : UniformContinuousOn Φ S) (hΦ_bdd : ∃ M : ℝ, ∀ x ∈ S, ‖Φ x‖ ≤ M) :
    IsRemotelyAlmostPeriodic (fun t ↦ Φ (f t)) := by
  rcases hΦ_bdd with ⟨M, hM⟩
  have hbuc : IsBoundedUniformlyContinuous (fun t ↦ Φ (f t)) := by
    refine ⟨Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_, M, fun t ↦ hM (f t) (hfS t)⟩
    rcases Metric.uniformContinuousOn_iff.mp hΦ_uc ε hε with ⟨δ, hδ, hδ_Φ⟩
    rcases Metric.uniformContinuous_iff.mp hf.1.1 δ hδ with ⟨η, hη, hη_f⟩
    exact ⟨η, hη, fun x y hxy ↦ hδ_Φ (f x) (hfS x) (f y) (hfS y) (hη_f hxy)⟩
  refine ⟨hbuc, fun ε hε ↦ ?_⟩
  rcases Metric.uniformContinuousOn_iff.mp hΦ_uc (ε / 2) (half_pos hε) with ⟨δ, hδ, hδ_Φ⟩
  refine (hf.2 δ hδ).mono fun τ hτ ↦ ?_
  rcases hf.1.mem_remoteTranslationSet_iff.mp hτ with ⟨δ', hδ', R, hR, hbound⟩
  refine hbuc.mem_remoteTranslationSet_iff.mpr ⟨ε / 2, half_lt_self hε, R, hR, fun t ht ↦ ?_⟩
  have hlt := hδ_Φ (f (t + τ)) (hfS (t + τ)) (f t) (hfS t)
    (by rw [dist_eq_norm]; exact (hbound t ht).trans_lt hδ')
  rw [dist_eq_norm] at hlt; exact hlt.le

/-- Pointwise sum of remotely almost periodic functions. -/
theorem IsRemotelyAlmostPeriodic.add {f g : ℝ → E}
    (hf : IsRemotelyAlmostPeriodic f) (hg : IsRemotelyAlmostPeriodic g) :
    IsRemotelyAlmostPeriodic (fun t ↦ f t + g t) :=
  let ⟨Cf, hCf⟩ := hf.1.2; let ⟨Cg, hCg⟩ := hg.1.2
  (hf.prodMk hg).comp_uniformContinuousOn
    (S := {p : E × E | ‖p.1‖ ≤ Cf ∧ ‖p.2‖ ≤ Cg}) (fun t ↦ ⟨hCf t, hCg t⟩)
    uniformContinuous_add.uniformContinuousOn
    ⟨Cf + Cg, fun _ hp ↦ (norm_add_le _ _).trans (add_le_add hp.1 hp.2)⟩

/-- Pointwise negation of a remotely almost periodic function. -/
theorem IsRemotelyAlmostPeriodic.neg {f : ℝ → E} (hf : IsRemotelyAlmostPeriodic f) :
    IsRemotelyAlmostPeriodic (fun t ↦ -f t) :=
  let ⟨C, hC⟩ := hf.1.2
  hf.comp_uniformContinuousOn (S := {x : E | ‖x‖ ≤ C}) hC
    uniformContinuous_neg.uniformContinuousOn ⟨C, fun x hx ↦ (norm_neg x).trans_le hx⟩

/-- Pointwise difference of remotely almost periodic functions. -/
theorem IsRemotelyAlmostPeriodic.sub {f g : ℝ → E}
    (hf : IsRemotelyAlmostPeriodic f) (hg : IsRemotelyAlmostPeriodic g) :
    IsRemotelyAlmostPeriodic (fun t ↦ f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private lemma IsRemotelyAlmostPeriodic.bilinear {G : Type*} [NormedAddCommGroup G]
    {B : E → F → G} (hB_norm : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖)
    (hB_diff : ∀ x₁ x₂ y₁ y₂, ‖B x₁ y₁ - B x₂ y₂‖ ≤ ‖x₁ - x₂‖ * ‖y₁‖ + ‖x₂‖ * ‖y₁ - y₂‖)
    {f : ℝ → E} {g : ℝ → F}
    (hf : IsRemotelyAlmostPeriodic f) (hg : IsRemotelyAlmostPeriodic g) :
    IsRemotelyAlmostPeriodic (fun t ↦ B (f t) (g t)) := by
  rcases hf.1.exists_nonneg_bound with ⟨Cf, hCf0, hCf⟩
  rcases hg.1.exists_nonneg_bound with ⟨Cg, _, hCg⟩
  refine (hf.prodMk hg).comp_uniformContinuousOn
    (S := {p : E × F | ‖p.1‖ ≤ Cf ∧ ‖p.2‖ ≤ Cg}) (fun t ↦ ⟨hCf t, hCg t⟩) ?_
    ⟨Cf * Cg, fun p hp ↦ (hB_norm p.1 p.2).trans (mul_le_mul hp.1 hp.2 (norm_nonneg _) hCf0)⟩
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  have hK : 0 < Cf + Cg + 1 := by positivity
  refine ⟨ε / (Cf + Cg + 1), div_pos hε hK, fun p hp q hq hpq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hpq
  simp only [dist_eq_norm] at hpq ⊢
  calc ‖B p.1 p.2 - B q.1 q.2‖
      ≤ ‖p.1 - q.1‖ * ‖p.2‖ + ‖q.1‖ * ‖p.2 - q.2‖ := hB_diff p.1 q.1 p.2 q.2
    _ ≤ (ε / (Cf + Cg + 1)) * Cg + Cf * (ε / (Cf + Cg + 1)) :=
        add_le_add (mul_le_mul hpq.1.le hp.2 (norm_nonneg _) (div_pos hε hK).le)
          (mul_le_mul hq.1 hpq.2.le (norm_nonneg _) hCf0)
    _ < (ε / (Cf + Cg + 1)) * (Cf + Cg + 1) := by linarith [div_pos hε hK]
    _ = ε := div_mul_cancel₀ ε hK.ne'

/-- Pointwise scalar action of a remotely almost periodic scalar function on a remotely almost
periodic vector function. -/
theorem IsRemotelyAlmostPeriodic.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {c : ℝ → 𝕜} {f : ℝ → E}
    (hc : IsRemotelyAlmostPeriodic c) (hf : IsRemotelyAlmostPeriodic f) :
    IsRemotelyAlmostPeriodic (fun t ↦ c t • f t) :=
  IsRemotelyAlmostPeriodic.bilinear norm_smul_le (fun a₁ a₂ x₁ x₂ ↦ by
    rw [(by rw [sub_smul, smul_sub, sub_add_sub_cancel] :
      a₁ • x₁ - a₂ • x₂ = (a₁ - a₂) • x₁ + a₂ • (x₁ - x₂))]
    exact (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) (norm_smul_le _ _))) hc hf

/-- Constant scalar multiplication preserves `IsRemotelyAlmostPeriodic`. -/
theorem IsRemotelyAlmostPeriodic.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {f : ℝ → E} (hf : IsRemotelyAlmostPeriodic f) (c : 𝕜) :
    IsRemotelyAlmostPeriodic (fun t ↦ c • f t) :=
  (isRemotelyAlmostPeriodic_const c).smul hf

/-- Pointwise multiplication in a normed ring preserves `IsRemotelyAlmostPeriodic`. -/
theorem IsRemotelyAlmostPeriodic.mul {R : Type*} [NormedRing R] {f g : ℝ → R}
    (hf : IsRemotelyAlmostPeriodic f) (hg : IsRemotelyAlmostPeriodic g) :
    IsRemotelyAlmostPeriodic (fun t ↦ f t * g t) :=
  IsRemotelyAlmostPeriodic.bilinear norm_mul_le (fun a₁ a₂ b₁ b₂ ↦ by
    rw [(by noncomm_ring : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂))]
    exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) hf hg

/-- Pointwise evaluation `t ↦ A t (x t)` of a remotely almost periodic continuous linear operator
family on a remotely almost periodic vector function. -/
theorem IsRemotelyAlmostPeriodic.clm_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] {A : ℝ → E →L[𝕜] F} {x : ℝ → E}
    (hA : IsRemotelyAlmostPeriodic A) (hx : IsRemotelyAlmostPeriodic x) :
    IsRemotelyAlmostPeriodic (fun t ↦ A t (x t)) :=
  IsRemotelyAlmostPeriodic.bilinear (fun T v ↦ T.le_opNorm v) (fun T₁ T₂ v₁ v₂ ↦ by
    rw [(by rw [sub_apply, map_sub, sub_add_sub_cancel] :
      T₁ v₁ - T₂ v₂ = (T₁ - T₂) v₁ + T₂ (v₁ - v₂))]
    exact (norm_add_le _ _).trans (add_le_add ((T₁ - T₂).le_opNorm v₁) (T₂.le_opNorm _))) hA hx

/-- Coordinatewise finite product `t ↦ (fun i ↦ F i t)` of remotely almost periodic functions. -/
theorem isRemotelyAlmostPeriodic_pi {ι : Type*} [Fintype ι] {F : ι → ℝ → E}
    (hF : ∀ i, IsRemotelyAlmostPeriodic (F i)) :
    IsRemotelyAlmostPeriodic (fun t i ↦ F i t) := by
  classical
  have hsingle : ∀ a : ι,
      IsRemotelyAlmostPeriodic (fun t ↦ (Pi.single a (F a t) : ι → E)) := fun a ↦ by
    rcases (hF a).1.exists_nonneg_bound with ⟨C, hC0, hC⟩
    refine (hF a).comp_uniformContinuousOn (Φ := fun x : E ↦ (Pi.single a x : ι → E))
      (S := {x : E | ‖x‖ ≤ C}) hC (Metric.uniformContinuousOn_iff.mpr fun ε hε ↦
        ⟨ε, hε, fun x _ y _ hxy ↦ ?_⟩)
      ⟨C, fun x (hx : ‖x‖ ≤ C) ↦ (pi_norm_le_iff_of_nonneg hC0).mpr fun j ↦ by
        rcases eq_or_ne j a with rfl | hj
        · simpa only [Pi.single_eq_same] using hx
        · simpa only [Pi.single_eq_of_ne hj, norm_zero] using hC0⟩
    rw [dist_eq_norm] at hxy ⊢
    refine ((pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mpr fun j ↦ ?_).trans_lt hxy
    rcases eq_or_ne j a with rfl | hj
    · simp only [Pi.sub_apply, Pi.single_eq_same, le_rfl]
    · simp only [Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero, norm_zero, norm_nonneg]
  have hfin : ∀ s : Finset ι,
      IsRemotelyAlmostPeriodic (fun t (i : ι) ↦ if i ∈ s then F i t else 0) := fun s ↦ by
    induction s using Finset.induction with
    | empty =>
      have heq : (fun t (i : ι) ↦ if i ∈ (∅ : Finset ι) then F i t else 0) =
          fun _ ↦ (0 : ι → E) := by ext; simp
      rw [heq]; exact isRemotelyAlmostPeriodic_const (0 : ι → E)
    | @insert a s ha ih =>
      have heq : (fun t (i : ι) ↦ if i ∈ insert a s then F i t else 0) =
          fun t ↦ (Pi.single a (F a t) : ι → E) + fun i ↦ if i ∈ s then F i t else 0 := by
        ext t i; rcases eq_or_ne i a with rfl | hia
        · simp [ha]
        · simp [hia]
      rw [heq]; exact (hsingle a).add ih
  simpa only [Finset.mem_univ, ↓reduceIte] using hfin Finset.univ

/-- Common `ε`-remote-translation vectors `⋂ i, remoteTranslationSet (F i) ε` of any finite family
of remotely almost periodic functions are relatively dense in `ℝ`. -/
theorem isRelativelyDense_iInter_remoteTranslationSet {ι : Type*} [Finite ι] {F : ι → ℝ → E}
    (hF : ∀ i, IsRemotelyAlmostPeriodic (F i)) {ε : ℝ} (hε : 0 < ε) :
    IsRelativelyDense (⋂ i, remoteTranslationSet (F i) ε) := by
  cases nonempty_fintype ι
  have hpi := isRemotelyAlmostPeriodic_pi hF
  refine (hpi.2 ε hε).mono fun τ hτ ↦ Set.mem_iInter.mpr fun i ↦ ?_
  rcases hpi.1.mem_remoteTranslationSet_iff.mp hτ with ⟨ε', hε', R, hR, hbound⟩
  exact (hF i).1.mem_remoteTranslationSet_iff.mpr ⟨ε', hε', R, hR, fun t ht ↦
    (norm_le_pi_norm ((fun j ↦ F j (t + τ)) - fun j ↦ F j t) i).trans (hbound t ht)⟩

/-- Right time shift `t ↦ f (t + α)` preserves `IsRemotelyAlmostPeriodic`. -/
theorem IsRemotelyAlmostPeriodic.comp_add_right {f : ℝ → E}
    (hf : IsRemotelyAlmostPeriodic f) (α : ℝ) :
    IsRemotelyAlmostPeriodic (fun t ↦ f (t + α)) := by
  have hbuc := hf.1.comp_add_right α
  refine ⟨hbuc, fun ε hε ↦ (hf.2 ε hε).mono fun τ hτ ↦ ?_⟩
  rcases hf.1.mem_remoteTranslationSet_iff.mp hτ with ⟨ε', hε', R, hR, hbound⟩
  refine hbuc.mem_remoteTranslationSet_iff.mpr ⟨ε', hε', R + |α| + 1, by positivity, fun t ht ↦ ?_⟩
  have h := abs_add_le (t + α) (-α)
  rw [add_neg_cancel_right, abs_neg] at h
  rw [(by ring : t + τ + α = (t + α) + τ)]
  exact hbound (t + α) (by linarith)

/-- Time delay `t ↦ f (t - α)` preserves `IsRemotelyAlmostPeriodic`. -/
theorem IsRemotelyAlmostPeriodic.comp_sub_right {f : ℝ → E}
    (hf : IsRemotelyAlmostPeriodic f) (α : ℝ) :
    IsRemotelyAlmostPeriodic (fun t ↦ f (t - α)) := by
  simpa only [sub_eq_add_neg] using hf.comp_add_right (-α)

/-- Alias for `IsRemotelyAlmostPeriodic.comp_sub_right` (`t ↦ f (t - α)`). -/
theorem IsRemotelyAlmostPeriodic.shift {f : ℝ → E}
    (hf : IsRemotelyAlmostPeriodic f) (α : ℝ) :
    IsRemotelyAlmostPeriodic (fun t ↦ f (t - α)) :=
  hf.comp_sub_right α

/-- Nonzero time rescaling `t ↦ f (c * t)` (`c ≠ 0`) preserves `IsRemotelyAlmostPeriodic`. -/
theorem IsRemotelyAlmostPeriodic.comp_mul_left {f : ℝ → E}
    (hf : IsRemotelyAlmostPeriodic f) {c : ℝ} (hc : c ≠ 0) :
    IsRemotelyAlmostPeriodic (fun t ↦ f (c * t)) := by
  have hbuc := hf.1.comp_mul_left c
  have habs : 0 < |c| := abs_pos.mpr hc
  refine ⟨hbuc, fun ε hε ↦ ((hf.2 ε hε).preimage_mul_left hc).mono fun τ hτ ↦ ?_⟩
  rcases hf.1.mem_remoteTranslationSet_iff.mp hτ with ⟨ε', hε', R₁, hR₁, hbound⟩
  refine hbuc.mem_remoteTranslationSet_iff.mpr
    ⟨ε', hε', R₁ / |c|, div_pos hR₁ habs, fun t ht ↦ ?_⟩
  simpa only [mul_add] using hbound (c * t) (by rw [abs_mul]; exact (div_le_iff₀' habs).mp ht)

/-- Uniform limits of remotely almost periodic functions along any nontrivial filter are remotely
almost periodic. -/
theorem IsRemotelyAlmostPeriodic.of_tendstoUniformly {ι : Type*} {F : ι → ℝ → E} {f : ℝ → E}
    {l : Filter ι} [l.NeBot] (hlim : TendstoUniformly F f l)
    (hF : ∀ᶠ n in l, IsRemotelyAlmostPeriodic (F n)) :
    IsRemotelyAlmostPeriodic f := by
  have hunif : ∀ ε > 0, ∀ᶠ n in l, ∀ t : ℝ, ‖F n t - f t‖ < ε := fun ε hε ↦ by
    simpa only [dist_eq_norm'] using Metric.tendstoUniformly_iff.mp hlim ε hε
  have hbuc : IsBoundedUniformlyContinuous f := by
    refine ⟨Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_, ?_⟩
    · obtain ⟨n, hn_rap, hn_dist⟩ := (hF.and (hunif (ε / 3) (by positivity))).exists
      rcases Metric.uniformContinuous_iff.mp hn_rap.1.1 (ε / 3) (by positivity) with ⟨δ, hδ, huc⟩
      refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
      have hmid := huc hxy; rw [dist_eq_norm] at hmid ⊢
      calc ‖f x - f y‖
          = ‖(f x - F n x) + (F n x - F n y) + (F n y - f y)‖ := by abel_nf
        _ ≤ ‖f x - F n x‖ + ‖F n x - F n y‖ + ‖F n y - f y‖ := norm_add_three_le _ _ _
        _ < ε := by rw [norm_sub_rev (f x)]; linarith [hn_dist x, hn_dist y]
    · obtain ⟨n, hn_rap, hn_dist⟩ := (hF.and (hunif 1 zero_lt_one)).exists
      rcases hn_rap.1.2 with ⟨C, hC⟩
      exact ⟨C + 1, fun t ↦ by
        calc ‖f t‖ = ‖F n t - (F n t - f t)‖ := by abel_nf
          _ ≤ ‖F n t‖ + ‖F n t - f t‖ := norm_sub_le _ _
          _ ≤ C + 1 := add_le_add (hC t) (hn_dist t).le⟩
  refine ⟨hbuc, fun ε hε ↦ ?_⟩
  obtain ⟨n, hn_rap, hn_dist⟩ := (hF.and (hunif (ε / 4) (by positivity))).exists
  refine (hn_rap.2 (ε / 4) (by positivity)).mono fun τ hτ ↦ ?_
  rcases hn_rap.1.mem_remoteTranslationSet_iff.mp hτ with ⟨ε₁, hε₁, R, hR, hbound⟩
  refine hbuc.mem_remoteTranslationSet_iff.mpr ⟨3 * ε / 4, by linarith, R, hR, fun t ht ↦ ?_⟩
  calc ‖f (t + τ) - f t‖
      = ‖(f (t + τ) - F n (t + τ)) + (F n (t + τ) - F n t) + (F n t - f t)‖ := by abel_nf
    _ ≤ ‖f (t + τ) - F n (t + τ)‖ + ‖F n (t + τ) - F n t‖ + ‖F n t - f t‖ :=
        norm_add_three_le _ _ _
    _ ≤ 3 * ε / 4 := by
        rw [norm_sub_rev (f (t + τ))]
        linarith [(hn_dist (t + τ)).le, (hn_dist t).le, hbound t ht]

/-- If `f : ℝ → E` is remotely almost periodic, everywhere differentiable with derivative `f'`,
and `f'` is bounded and uniformly continuous on `ℝ`, then `f'` is remotely almost periodic. -/
theorem IsRemotelyAlmostPeriodic.deriv_of_isBoundedUniformlyContinuous [NormedSpace ℝ E]
    {f f' : ℝ → E} (hf : IsRemotelyAlmostPeriodic f) (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf' : IsBoundedUniformlyContinuous f') :
    IsRemotelyAlmostPeriodic f' := by
  let D : ℕ → ℝ → E := fun n t ↦ ((n + 1 : ℕ) : ℝ) • (f (t + ((n + 1 : ℕ) : ℝ)⁻¹) - f t)
  have hD_rap : ∀ n : ℕ, IsRemotelyAlmostPeriodic (D n) := fun n ↦
    ((hf.comp_add_right (((n + 1 : ℕ) : ℝ)⁻¹)).sub hf).const_smul ((n + 1 : ℕ) : ℝ)
  have hlim : TendstoUniformly D f' Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    rcases Metric.uniformContinuous_iff.mp hf'.1 (ε / 2) (half_pos hε) with ⟨δ, hδ, hδ_uc⟩
    rw [Filter.eventually_atTop]
    refine ⟨⌊δ⁻¹⌋₊ + 1, fun n hn t ↦ ?_⟩
    let h : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hh_pos : 0 < h := inv_pos.mpr hn_pos
    have hh_lt : h < δ := (inv_lt_comm₀ hδ hn_pos).mp <|
      calc δ⁻¹ < (⌊δ⁻¹⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        _ ≤ (n : ℝ) := by exact_mod_cast hn
        _ < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    let g : ℝ → E := fun s ↦ f s - (s - t) • f' t
    have hg_deriv : ∀ s ∈ Set.Icc t (t + h),
        HasDerivWithinAt g (f' s - f' t) (Set.Icc t (t + h)) s := fun s _ ↦ by
      have hd1 : HasDerivAt (fun u : ℝ ↦ (u - t) • f' t) (f' t) s := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id s).sub_const t).smul_const (f' t)
      exact ((hderiv s).sub hd1).hasDerivWithinAt
    have hg_bound : ∀ s ∈ Set.Icc t (t + h), ‖f' s - f' t‖ ≤ ε / 2 := fun s hs ↦ by
      have hlt := hδ_uc (a := s) (b := t) (by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2])
      rw [dist_eq_norm] at hlt; exact hlt.le
    have hmvt := (convex_Icc t (t + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hg_deriv hg_bound ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    have hgt_eq : g (t + h) - g t = f (t + h) - f t - h • f' t := by
      dsimp only [g]; rw [add_sub_cancel_left, sub_self, zero_smul, sub_zero, sub_right_comm]
    have hdiff_eq : f' t - D n t = -(h⁻¹ • (g (t + h) - g t)) := by
      have hD_eq : D n t = h⁻¹ • (f (t + h) - f t) := by dsimp [D, h]; rw [inv_inv]
      rw [hD_eq, hgt_eq, smul_sub h⁻¹ (f (t + h) - f t), inv_smul_smul₀ hh_pos.ne', neg_sub]
    have hinv_pos : 0 ≤ h⁻¹ := inv_nonneg.mpr hh_pos.le
    rw [dist_eq_norm, hdiff_eq, norm_neg, norm_smul, Real.norm_of_nonneg hinv_pos]
    rw [add_sub_cancel_left, Real.norm_of_nonneg hh_pos.le] at hmvt
    calc h⁻¹ * ‖g (t + h) - g t‖
        ≤ h⁻¹ * (ε / 2 * h) := mul_le_mul_of_nonneg_left hmvt hinv_pos
      _ = ε / 2 := by field_simp [hh_pos.ne']
      _ < ε := half_lt_self hε
  exact IsRemotelyAlmostPeriodic.of_tendstoUniformly hlim (Filter.Eventually.of_forall hD_rap)

end NormedGroup

/-! ### Closed Banach submodule `rapSubmodule` -/

section BanachSubmodule

/-- The `𝕜`-submodule of `ℝ →ᵇ E` consisting of remotely almost periodic functions. -/
def rapSubmodule (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    Submodule 𝕜 (ℝ →ᵇ E) where
  carrier := {f : ℝ →ᵇ E | IsRemotelyAlmostPeriodic f}
  zero_mem' := by exact isRemotelyAlmostPeriodic_const 0
  add_mem' hf hg := by exact hf.add hg
  smul_mem' c _ hf := by exact hf.const_smul c

/-- Membership characterization for `rapSubmodule`. -/
@[simp, grind =]
lemma mem_rapSubmodule_iff {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : ℝ →ᵇ E} :
    f ∈ rapSubmodule 𝕜 E ↔ IsRemotelyAlmostPeriodic (f : ℝ → E) := Iff.rfl

/-- `rapSubmodule 𝕜 E` is a closed subspace of `ℝ →ᵇ E` in the supremum norm topology. -/
theorem isClosed_rapSubmodule (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsClosed (rapSubmodule 𝕜 E : Set (ℝ →ᵇ E)) := by
  refine isClosed_of_closure_subset fun f hf ↦ ?_
  have hex : ∀ n : ℕ, ∃ g : ℝ →ᵇ E, g ∈ rapSubmodule 𝕜 E ∧ dist f g < (((n + 1 : ℕ) : ℝ))⁻¹ :=
    fun n ↦ Metric.mem_closure_iff.mp hf (((n + 1 : ℕ) : ℝ))⁻¹ (by positivity)
  choose F hF_mem hF_dist using hex
  have hlim : TendstoUniformly (fun n t ↦ F n t) f Filter.atTop :=
    Metric.tendstoUniformly_iff.mpr fun ε hε ↦ Filter.eventually_atTop.mpr ⟨⌊ε⁻¹⌋₊ + 1,
      fun n hn t ↦ ((BoundedContinuousFunction.dist_coe_le_dist t).trans_lt (hF_dist n)).trans <|
        (inv_lt_comm₀ hε (by positivity : (0 : ℝ) < (n + 1 : ℕ))).mp <|
          calc ε⁻¹ < (⌊ε⁻¹⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
            _ ≤ (n : ℝ) := by exact_mod_cast hn
            _ < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith⟩
  exact IsRemotelyAlmostPeriodic.of_tendstoUniformly hlim (Filter.Eventually.of_forall hF_mem)

/-- When `E` is complete, `rapSubmodule 𝕜 E` is a complete metric space (Banach space). -/
instance instCompleteSpaceRapSubmodule {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] : CompleteSpace (rapSubmodule 𝕜 E) :=
  (isClosed_rapSubmodule 𝕜 E).completeSpace_coe

/-- Concrete Banach submodule `RAP(ℝ : ℂ^n)` on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable abbrev rapComplexSubmodule (n : ℕ) : Submodule ℂ (ℝ →ᵇ EuclideanSpace ℂ (Fin n)) :=
  rapSubmodule ℂ (EuclideanSpace ℂ (Fin n))

/-- Concrete Banach submodule `RAP(ℝ : ℝ^n)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable abbrev rapRealSubmodule (n : ℕ) : Submodule ℝ (ℝ →ᵇ EuclideanSpace ℝ (Fin n)) :=
  rapSubmodule ℝ (EuclideanSpace ℝ (Fin n))

/-- Canonical lift of `f : ℝ → E` satisfying `IsRemotelyAlmostPeriodic f` into
`rapSubmodule 𝕜 E`. -/
noncomputable def IsRemotelyAlmostPeriodic.toRapSubmodule (𝕜 : Type*) {E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : ℝ → E}
    (hf : IsRemotelyAlmostPeriodic f) : rapSubmodule 𝕜 E :=
  ⟨hf.1.toBCF, hf⟩

/-- Evaluating `IsRemotelyAlmostPeriodic.toRapSubmodule` at `t` recovers `f t`. -/
@[simp, grind =]
lemma IsRemotelyAlmostPeriodic.coe_toRapSubmodule_apply (𝕜 : Type*) {E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : ℝ → E}
    (hf : IsRemotelyAlmostPeriodic f) (t : ℝ) :
    ((hf.toRapSubmodule 𝕜 : ℝ →ᵇ E) t) = f t := rfl

end BanachSubmodule

/-! ### Uniformly remotely almost periodic families and Nemytskii composition -/

section UniformlyRAP

variable {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]

/-- A parameterized family `f : ℝ → X → E` is remotely almost periodic in `t` uniformly for
`x ∈ K` if it is uniformly bounded on `ℝ × K`, jointly uniformly continuous on `ℝ × K`, and for
every `ε > 0` admits a relatively dense set of uniform `ε`-remote-translation vectors on `K`. -/
def IsUniformlyRAPOn (K : Set X) (f : ℝ → X → E) : Prop :=
  (∃ C : ℝ, ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ C) ∧
    UniformContinuous (fun p : ℝ × K ↦ f p.1 p.2.1) ∧
    ∀ ε > 0, IsRelativelyDense
      {τ : ℝ | ∃ ε' < ε, ∃ R > 0, ∀ t : ℝ, R ≤ |t| → ∀ x ∈ K, ‖f (t + τ) x - f t x‖ ≤ ε'}

/-- Definitional unfolding of `IsUniformlyRAPOn`. -/
lemma isUniformlyRAPOn_def (K : Set X) (f : ℝ → X → E) :
    IsUniformlyRAPOn K f =
      ((∃ C : ℝ, ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ C) ∧
        UniformContinuous (fun p : ℝ × K ↦ f p.1 p.2.1) ∧
        ∀ ε > 0, IsRelativelyDense
          {τ : ℝ | ∃ ε' < ε, ∃ R > 0, ∀ t : ℝ, R ≤ |t| → ∀ x ∈ K, ‖f (t + τ) x - f t x‖ ≤ ε'}) :=
  rfl

/-- Characterization of `IsUniformlyRAPOn`. -/
@[simp, grind =]
lemma isUniformlyRAPOn_iff {K : Set X} {f : ℝ → X → E} :
    IsUniformlyRAPOn K f ↔
      (∃ C : ℝ, ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ C) ∧
        UniformContinuous (fun p : ℝ × K ↦ f p.1 p.2.1) ∧
        ∀ ε > 0, IsRelativelyDense
          {τ : ℝ | ∃ ε' < ε, ∃ R > 0, ∀ t : ℝ, R ≤ |t| → ∀ x ∈ K, ‖f (t + τ) x - f t x‖ ≤ ε'} :=
  Iff.rfl

/-- Restricting the parameter set `K₁ ⊆ K₂` preserves `IsUniformlyRAPOn`. -/
lemma IsUniformlyRAPOn.mono {K₁ K₂ : Set X} {f : ℝ → X → E}
    (hf : IsUniformlyRAPOn K₂ f) (hK : K₁ ⊆ K₂) : IsUniformlyRAPOn K₁ f := by
  rcases hf with ⟨⟨C, hC⟩, huc, hrel⟩
  refine ⟨⟨C, fun t x hx ↦ hC t x (hK hx)⟩,
    huc.comp (uniformContinuous_fst.prodMk
      ((uniformContinuous_subtype_val.comp uniformContinuous_snd).subtype_mk fun p ↦ hK p.2.2)),
    fun ε hε ↦ (hrel ε hε).mono ?_⟩
  rintro τ ⟨ε', hε', R, hR, hbound⟩
  exact ⟨ε', hε', R, hR, fun t ht x hx ↦ hbound t ht x (hK hx)⟩

/-- Fixing any parameter `x ∈ K` in `IsUniformlyRAPOn K f` yields a remotely almost periodic
function `t ↦ f t x`. -/
theorem IsUniformlyRAPOn.isRemotelyAlmostPeriodic_eval {K : Set X} {f : ℝ → X → E}
    (hf : IsUniformlyRAPOn K f) {x : X} (hx : x ∈ K) :
    IsRemotelyAlmostPeriodic (fun t ↦ f t x) := by
  rcases hf with ⟨⟨C, hC⟩, huc, hrel⟩
  have hbuc : IsBoundedUniformlyContinuous (fun t ↦ f t x) :=
    ⟨huc.comp (uniformContinuous_id.prodMk
      (uniformContinuous_const : UniformContinuous fun _ : ℝ ↦ (⟨x, hx⟩ : K))),
      C, fun t ↦ hC t x hx⟩
  refine ⟨hbuc, fun ε hε ↦ (hrel ε hε).mono ?_⟩
  rintro τ ⟨ε', hε', R, hR, hbound⟩
  exact hbuc.mem_remoteTranslationSet_iff.mpr ⟨ε', hε', R, hR, fun t ht ↦ hbound t ht x hx⟩

/-- Embedding `t ↦ (x : K ↦ f t x.1)` of `IsUniformlyRAPOn K f` into `K →ᵇ E`. -/
noncomputable def IsUniformlyRAPOn.toBCF {K : Set X} {f : ℝ → X → E}
    (hf : IsUniformlyRAPOn K f) (t : ℝ) : K →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : K ↦ f t x.1)
    (hf.2.1.continuous.comp (continuous_const.prodMk continuous_id))
    (max 0 hf.1.choose) (fun x ↦ (hf.1.choose_spec t x.1 x.2).trans (le_max_right 0 _))

/-- Evaluation of `IsUniformlyRAPOn.toBCF`. -/
@[simp, grind =]
lemma IsUniformlyRAPOn.toBCF_apply {K : Set X} {f : ℝ → X → E}
    (hf : IsUniformlyRAPOn K f) (t : ℝ) (x : K) :
    hf.toBCF t x = f t x.1 := rfl

/-- The `K →ᵇ E`-valued curve `hf.toBCF : ℝ → (K →ᵇ E)` is remotely almost periodic. -/
theorem IsUniformlyRAPOn.isRemotelyAlmostPeriodic_toBCF {K : Set X} {f : ℝ → X → E}
    (hf : IsUniformlyRAPOn K f) :
    IsRemotelyAlmostPeriodic hf.toBCF := by
  have hbuc : IsBoundedUniformlyContinuous hf.toBCF := by
    refine ⟨Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_, max 0 hf.1.choose,
      fun _ ↦ BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (le_max_left 0 _) _⟩
    rcases Metric.uniformContinuous_iff.mp hf.2.1 (ε / 2) (half_pos hε) with ⟨δ, hδ, hδ_uc⟩
    refine ⟨δ, hδ, fun t₁ t₂ ht ↦ ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr
      fun x ↦ ?_).trans_lt (half_lt_self hε)⟩
    exact (hδ_uc (a := (t₁, x)) (b := (t₂, x))
      (by simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using ht)).le
  refine ⟨hbuc, fun ε hε ↦ (hf.2.2 ε hε).mono ?_⟩
  rintro τ ⟨ε', hε', R, hR, hbound⟩
  refine hbuc.mem_remoteTranslationSet_iff.mpr ⟨max 0 ε', max_lt hε hε', R, hR, fun t ht ↦ ?_⟩
  exact (BoundedContinuousFunction.norm_le (le_max_left 0 ε')).mpr fun x ↦
    (hbound t ht x.1 x.2).trans (le_max_right 0 ε')

/-- Parameter-independent `RAP` functions define uniformly `RAP` families on any `K ⊆ X`. -/
lemma IsRemotelyAlmostPeriodic.isUniformlyRAPOn_const_snd {h : ℝ → E}
    (hh : IsRemotelyAlmostPeriodic h) (K : Set X) :
    IsUniformlyRAPOn K (fun t _ ↦ h t) :=
  let ⟨C, hC⟩ := hh.1.2
  ⟨⟨C, fun t _ _ ↦ hC t⟩, hh.1.1.comp uniformContinuous_fst, fun ε hε ↦
    (hh.2 ε hε).mono fun _ hτ ↦
      let ⟨ε', hε', R, hR, hb⟩ := hh.1.mem_remoteTranslationSet_iff.mp hτ
      ⟨ε', hε', R, hR, fun t ht _ _ ↦ hb t ht⟩⟩

/-- Pointwise sum of uniformly remotely almost periodic families on `K`. -/
theorem IsUniformlyRAPOn.add {K : Set X} {f g : ℝ → X → E}
    (hf : IsUniformlyRAPOn K f) (hg : IsUniformlyRAPOn K g) :
    IsUniformlyRAPOn K (fun t x ↦ f t x + g t x) := by
  have hsum := hf.isRemotelyAlmostPeriodic_toBCF.add hg.isRemotelyAlmostPeriodic_toBCF
  rcases hf.1 with ⟨Cf, hCf⟩; rcases hg.1 with ⟨Cg, hCg⟩
  refine ⟨⟨Cf + Cg, fun t x hx ↦ (norm_add_le _ _).trans (add_le_add (hCf t x hx) (hCg t x hx))⟩,
    hf.2.1.add hg.2.1, fun ε hε ↦ (hsum.2 ε hε).mono fun τ hτ ↦ ?_⟩
  rcases hsum.1.mem_remoteTranslationSet_iff.mp hτ with ⟨ε', hε', R, hR, hbound⟩
  refine ⟨ε', hε', R, hR, fun t ht x hx ↦ ?_⟩
  have hle := (BoundedContinuousFunction.norm_coe_le_norm
    ((hf.toBCF (t + τ) + hg.toBCF (t + τ)) - (hf.toBCF t + hg.toBCF t)) ⟨x, hx⟩).trans (hbound t ht)
  simpa only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply, toBCF_apply] using hle

/-- Pointwise negation of a uniformly remotely almost periodic family on `K`. -/
theorem IsUniformlyRAPOn.neg {K : Set X} {f : ℝ → X → E}
    (hf : IsUniformlyRAPOn K f) :
    IsUniformlyRAPOn K (fun t x ↦ -f t x) := by
  rcases hf.1 with ⟨C, hC⟩
  refine ⟨⟨C, fun t x hx ↦ (norm_neg _).trans_le (hC t x hx)⟩, hf.2.1.neg,
    fun ε hε ↦ (hf.2.2 ε hε).mono ?_⟩
  rintro τ ⟨ε', hε', R, hR, hbound⟩
  refine ⟨ε', hε', R, hR, fun t ht x hx ↦ ?_⟩
  rw [(by abel : -f (t + τ) x - -f t x = -(f (t + τ) x - f t x)), norm_neg]
  exact hbound t ht x hx

/-- Pointwise difference of uniformly remotely almost periodic families on `K`. -/
theorem IsUniformlyRAPOn.sub {K : Set X} {f g : ℝ → X → E}
    (hf : IsUniformlyRAPOn K f) (hg : IsUniformlyRAPOn K g) :
    IsUniformlyRAPOn K (fun t x ↦ f t x - g t x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Constant scalar multiplication preserves `IsUniformlyRAPOn`. -/
theorem IsUniformlyRAPOn.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {K : Set X} {f : ℝ → X → E} (hf : IsUniformlyRAPOn K f) (c : 𝕜) :
    IsUniformlyRAPOn K (fun t x ↦ c • f t x) := by
  have hc_smul := hf.isRemotelyAlmostPeriodic_toBCF.const_smul c
  rcases hf.1 with ⟨C, hC⟩
  refine ⟨⟨‖c‖ * max 0 C, fun t x hx ↦ (norm_smul_le c _).trans
    (mul_le_mul_of_nonneg_left ((hC t x hx).trans (le_max_right 0 C)) (norm_nonneg c))⟩,
    hf.2.1.const_smul c, fun ε hε ↦ (hc_smul.2 ε hε).mono fun τ hτ ↦ ?_⟩
  rcases hc_smul.1.mem_remoteTranslationSet_iff.mp hτ with ⟨ε', hε', R, hR, hbound⟩
  refine ⟨ε', hε', R, hR, fun t ht x hx ↦ ?_⟩
  have hle := (BoundedContinuousFunction.norm_coe_le_norm
    (c • hf.toBCF (t + τ) - c • hf.toBCF t) ⟨x, hx⟩).trans (hbound t ht)
  simpa only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, toBCF_apply]
    using hle

/-- Nemytskii composition theorem: if `f : ℝ → Y → E` satisfies `IsUniformlyRAPOn K f` and
`φ : ℝ → Y` is remotely almost periodic with `∀ t, φ t ∈ K`, then `t ↦ f t (φ t)` is remotely
almost periodic. -/
theorem IsUniformlyRAPOn.comp_rap {Y : Type*} [NormedAddCommGroup Y] {K : Set Y}
    {f : ℝ → Y → E} {φ : ℝ → Y}
    (hf : IsUniformlyRAPOn K f) (hφ : IsRemotelyAlmostPeriodic φ) (hφK : ∀ t : ℝ, φ t ∈ K) :
    IsRemotelyAlmostPeriodic (fun t ↦ f t (φ t)) := by
  have hF_rap := hf.isRemotelyAlmostPeriodic_toBCF
  rcases hf.1 with ⟨C, hC⟩
  have hbuc : IsBoundedUniformlyContinuous (fun t ↦ f t (φ t)) :=
    ⟨hf.2.1.comp (uniformContinuous_id.prodMk (hφ.1.1.subtype_mk hφK)),
      C, fun t ↦ hC t (φ t) (hφK t)⟩
  refine ⟨hbuc, fun ε hε ↦ ?_⟩
  rcases Metric.uniformContinuous_iff.mp hf.2.1 (ε / 3) (by positivity) with ⟨δ, hδ, hδ_uc⟩
  refine (hF_rap.isRelativelyDense_inter_remoteTranslationSet hφ
    (by positivity : 0 < min (ε / 3) δ)).mono fun τ ⟨hτF, hτφ⟩ ↦ ?_
  rcases hF_rap.1.mem_remoteTranslationSet_iff.mp
      (remoteTranslationSet_mono (min_le_left (ε / 3) δ) hτF) with ⟨ε₁, hε₁, R₁, hR₁, hbF⟩
  rcases hφ.1.mem_remoteTranslationSet_iff.mp
      (remoteTranslationSet_mono (min_le_right (ε / 3) δ) hτφ) with ⟨δ₁, hδ₁, R₂, hR₂, hbφ⟩
  refine hbuc.mem_remoteTranslationSet_iff.mpr
    ⟨2 * ε / 3, by linarith, max R₁ R₂, by positivity, fun t ht ↦ ?_⟩
  have h1 : ‖f (t + τ) (φ (t + τ)) - f t (φ (t + τ))‖ ≤ ε₁ := by
    have hle := (BoundedContinuousFunction.norm_coe_le_norm (hf.toBCF (t + τ) - hf.toBCF t)
      ⟨φ (t + τ), hφK (t + τ)⟩).trans (hbF t ((le_max_left R₁ R₂).trans ht))
    simpa only [FunLike.coe_sub, Pi.sub_apply, toBCF_apply] using hle
  have h2 : ‖f t (φ (t + τ)) - f t (φ t)‖ ≤ ε / 3 := by
    have hlt := hδ_uc (a := (t, ⟨φ (t + τ), hφK (t + τ)⟩)) (b := (t, ⟨φ t, hφK t⟩)) (by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, dist_eq_norm]
      exact (hbφ t ((le_max_right R₁ R₂).trans ht)).trans_lt hδ₁)
    rw [dist_eq_norm] at hlt; exact hlt.le
  calc ‖f (t + τ) (φ (t + τ)) - f t (φ t)‖
      = ‖(f (t + τ) (φ (t + τ)) - f t (φ (t + τ))) + (f t (φ (t + τ)) - f t (φ t))‖ := by abel_nf
    _ ≤ ‖f (t + τ) (φ (t + τ)) - f t (φ (t + τ))‖ + ‖f t (φ (t + τ)) - f t (φ t)‖ :=
        norm_add_le _ _
    _ ≤ 2 * ε / 3 := by linarith

end UniformlyRAP

/-! ### Concrete benchmark separation witnesses -/

/-- `t ↦ (1 + t ^ 2)⁻¹ : ℝ → ℝ` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_inv_one_add_sq : LipschitzWith 1 (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have hx : 0 < 1 + x ^ 2 := by positivity
  have hy : 0 < 1 + y ^ 2 := by positivity
  have hxy : 0 < (1 + x ^ 2) * (1 + y ^ 2) := mul_pos hx hy
  rw [(by field_simp [hx.ne', hy.ne']; ring : (1 + x ^ 2)⁻¹ - (1 + y ^ 2)⁻¹ =
      (y - x) * (x + y) / ((1 + x ^ 2) * (1 + y ^ 2))),
    abs_div, abs_mul, abs_of_pos hxy, div_le_iff₀ hxy, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨by nlinarith [sq_nonneg (x + 1 / 2), sq_nonneg (y + 1 / 2), sq_nonneg (x * y)],
     by nlinarith [sq_nonneg (x - 1 / 2), sq_nonneg (y - 1 / 2), sq_nonneg (x * y)]⟩)
    (abs_nonneg (x - y))

/-- `t ↦ (1 + t ^ 2)⁻¹` is slowly oscillating on `ℝ`. -/
theorem isSlowlyOscillating_inv_one_add_sq :
    IsSlowlyOscillating (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) := by
  have hbuc : IsBoundedUniformlyContinuous (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) :=
    ⟨lipschitzWith_inv_one_add_sq.uniformContinuous, 1, fun t ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])⟩
  refine hbuc.isSlowlyOscillating_of_tendsto_cocompact (L := 0) (Metric.tendsto_nhds.mpr ?_)
  intro ε hε
  refine eventually_cocompact_real_iff.mpr ⟨max 1 ε⁻¹, by positivity, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ |t| := (le_max_left 1 ε⁻¹).trans ht
  have htε : ε⁻¹ ≤ |t| := (le_max_right 1 ε⁻¹).trans ht
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  exact (inv_lt_comm₀ (by positivity) hε).mpr (by nlinarith [sq_abs t])

/-- `t ↦ (1 + t ^ 2)⁻¹` is remotely almost periodic on `ℝ`. -/
theorem isRemotelyAlmostPeriodic_inv_one_add_sq :
    IsRemotelyAlmostPeriodic (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) :=
  isSlowlyOscillating_inv_one_add_sq.isRemotelyAlmostPeriodic

/-- `t ↦ (1 + t ^ 2)⁻¹` is not Bohr almost periodic on `ℝ`. -/
theorem not_odeIsBohrAlmostPeriodic_inv_one_add_sq :
    ¬ ODE.IsBohrAlmostPeriodic (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) := by
  rw [odeIsBohrAlmostPeriodic_iff_isBohrAlmostPeriodicOn_univ]
  intro hap
  rcases hap.2 (1 / 2) (by norm_num) with ⟨l, _, hper⟩
  rcases hper 2 (by norm_num : (2 : ℝ) ∈ Set.Ici 0) with ⟨τ, hτ, _, hτ2, _⟩
  have h0 := hτ.2 0 trivial
  simp only [zero_add, sq, mul_zero, add_zero, inv_one, Real.norm_eq_abs] at h0
  have hle := (inv_le_inv₀ (by positivity : (0 : ℝ) < 1 + τ * τ) (by norm_num : (0 : ℝ) < 5)).mpr
    (by nlinarith : (5 : ℝ) ≤ 1 + τ * τ)
  rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h0
  linarith

/-- Spike-train benchmark function placing unit-height tents of half-width `1 / 4` at positive
integer squares `(k + 1) ^ 2`, separating `BUC(ℝ, ℝ)` from `RAP(ℝ, ℝ)`. -/
noncomputable def tentSquares (t : ℝ) : ℝ :=
  ∑' k : ℕ, max 0 (1 - 4 * |t - ((k + 1 : ℕ) : ℝ) ^ 2|)

/-- Definitional unfolding of `tentSquares`. -/
lemma tentSquares_def (t : ℝ) :
    tentSquares t = ∑' k : ℕ, max 0 (1 - 4 * |t - ((k + 1 : ℕ) : ℝ) ^ 2|) := rfl

private def tentPiece (k : ℕ) (t : ℝ) : ℝ :=
  max 0 (1 - 4 * |t - ((k + 1 : ℕ) : ℝ) ^ 2|)

private lemma tentPiece_support_lt {k : ℕ} {t : ℝ} (h : tentPiece k t ≠ 0) :
    |t - ((k + 1 : ℕ) : ℝ) ^ 2| < 1 / 4 := by
  dsimp [tentPiece] at h; by_contra hge; push Not at hge; exact h (max_eq_left (by linarith))

private lemma sq_succ_gap_ge_three {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    (3 : ℝ) ≤ |(((k₁ + 1 : ℕ) : ℝ) ^ 2) - (((k₂ + 1 : ℕ) : ℝ) ^ 2)| := by
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · rw [abs_sub_comm]; exact this hne.symm (Nat.lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hk0 : (0 : ℝ) ≤ k₁ := Nat.cast_nonneg k₁
  have hdiff : (3 : ℝ) ≤ (((k₂ + 1 : ℕ) : ℝ) ^ 2) - (((k₁ + 1 : ℕ) : ℝ) ^ 2) := by
    push_cast; nlinarith
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact hdiff

private lemma tentPiece_eq_zero_of_ne_of_close {k₁ k₂ : ℕ} {x y : ℝ}
    (hxy : |x - y| < 1 / 4) (hx : tentPiece k₁ x ≠ 0) (hne : k₂ ≠ k₁) :
    tentPiece k₂ y = 0 := by
  by_contra hy
  have hx_lt := tentPiece_support_lt hx; have hy_lt := tentPiece_support_lt hy
  have hgap := sq_succ_gap_ge_three hne.symm
  have h1 := abs_add_le ((((k₁ + 1 : ℕ) : ℝ) ^ 2) - x) (x - (((k₂ + 1 : ℕ) : ℝ) ^ 2))
  have h2 := abs_add_le (x - y) (y - (((k₂ + 1 : ℕ) : ℝ) ^ 2))
  rw [sub_add_sub_cancel, abs_sub_comm (((k₁ + 1 : ℕ) : ℝ) ^ 2) x] at h1
  rw [sub_add_sub_cancel] at h2; linarith

private lemma exists_tentSquares_eq_tentPiece (t : ℝ) :
    ∃ k₀ : ℕ, tentSquares t = tentPiece k₀ t := by
  by_cases hex : ∃ k : ℕ, tentPiece k t ≠ 0
  · rcases hex with ⟨k₀, hk₀⟩
    exact ⟨k₀, tsum_eq_single k₀ fun _ hk ↦
      tentPiece_eq_zero_of_ne_of_close (by norm_num [sub_self]) hk₀ hk⟩
  · push Not at hex; exact ⟨0, tsum_eq_single 0 fun k _ ↦ hex k⟩

/-- `tentSquares` is pointwise nonnegative on `ℝ`. -/
theorem tentSquares_nonneg (t : ℝ) : 0 ≤ tentSquares t := by
  rcases exists_tentSquares_eq_tentPiece t with ⟨k₀, hk₀⟩; rw [hk₀]; exact le_max_left 0 _

/-- `tentSquares` is bounded above by `1` on `ℝ`. -/
theorem tentSquares_le_one (t : ℝ) : tentSquares t ≤ 1 := by
  rcases exists_tentSquares_eq_tentPiece t with ⟨k₀, hk₀⟩
  rw [hk₀]; exact max_le zero_le_one (by linarith [abs_nonneg (t - ((k₀ + 1 : ℕ) : ℝ) ^ 2)])

/-- `tentSquares` attains `1` at every positive integer square `(k + 1) ^ 2`. -/
theorem tentSquares_nat_add_one_sq (k : ℕ) :
    tentSquares (((k + 1 : ℕ) : ℝ) ^ 2) = 1 := by
  have hk : tentPiece k (((k + 1 : ℕ) : ℝ) ^ 2) = 1 := by simp [tentPiece]
  have hnz : tentPiece k (((k + 1 : ℕ) : ℝ) ^ 2) ≠ 0 := by rw [hk]; exact one_ne_zero
  exact (tsum_eq_single k fun _ hm ↦
    tentPiece_eq_zero_of_ne_of_close (by norm_num [sub_self]) hnz hm).trans hk

/-- `tentSquares t = 0` whenever `t` is at distance at least `1 / 4` from every `(k + 1) ^ 2`. -/
theorem tentSquares_eq_zero_of_forall_le_abs {t : ℝ}
    (h : ∀ k : ℕ, 1 / 4 ≤ |t - ((k + 1 : ℕ) : ℝ) ^ 2|) :
    tentSquares t = 0 := by
  have hzero : ∀ k : ℕ, tentPiece k t = 0 := fun k ↦ max_eq_left (by linarith [h k])
  change ∑' k : ℕ, tentPiece k t = 0; simp [hzero]

/-- `tentSquares` is globally `4`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_tentSquares : LipschitzWith 4 tentSquares := by
  have hpiece_lip : ∀ k : ℕ, ∀ x y : ℝ, |tentPiece k x - tentPiece k y| ≤ 4 * |x - y| := by
    intro k x y; dsimp [tentPiece]; set c : ℝ := ((k + 1 : ℕ) : ℝ) ^ 2
    have hmax : |max (0 : ℝ) (1 - 4 * |x - c|) - max 0 (1 - 4 * |y - c|)| ≤
        |(1 - 4 * |x - c|) - (1 - 4 * |y - c|)| := by
      rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ 0
    have habs : |(|y - c| - |x - c|)| ≤ |x - y| := by
      rw [abs_sub_comm (|y - c|)]
      exact (abs_abs_sub_abs_le_abs_sub (x - c) (y - c)).trans_eq (by ring_nf)
    refine hmax.trans ?_
    rw [(by ring : (1 - 4 * |x - c|) - (1 - 4 * |y - c|) = 4 * (|y - c| - |x - c|)),
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact mul_le_mul_of_nonneg_left habs (by norm_num)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_ofNat, Real.dist_eq]
  by_cases hxy : 1 / 4 ≤ |x - y|
  · rw [abs_le]
    constructor <;> linarith [tentSquares_nonneg x, tentSquares_le_one x,
      tentSquares_nonneg y, tentSquares_le_one y]
  · push Not at hxy
    have hsingle : ∀ z : ℝ, ∀ k₀ : ℕ, (∀ k ≠ k₀, tentPiece k z = 0) →
        tentSquares z = tentPiece k₀ z := fun _ k₀ h ↦ tsum_eq_single k₀ h
    by_cases hx_nz : ∃ k : ℕ, tentPiece k x ≠ 0
    · rcases hx_nz with ⟨k₀, hk₀⟩
      rw [hsingle x k₀ fun _ hk ↦
          tentPiece_eq_zero_of_ne_of_close (by norm_num [sub_self]) hk₀ hk,
        hsingle y k₀ fun _ hk ↦ tentPiece_eq_zero_of_ne_of_close hxy hk₀ hk]
      exact hpiece_lip k₀ x y
    · push Not at hx_nz
      by_cases hy_nz : ∃ k : ℕ, tentPiece k y ≠ 0
      · rcases hy_nz with ⟨k₀, hk₀⟩
        rw [hsingle x k₀ fun k _ ↦ hx_nz k,
          hsingle y k₀ fun _ hk ↦
            tentPiece_eq_zero_of_ne_of_close (by norm_num [sub_self]) hk₀ hk]
        exact hpiece_lip k₀ x y
      · push Not at hy_nz
        rw [hsingle x 0 fun k _ ↦ hx_nz k, hsingle y 0 fun k _ ↦ hy_nz k]
        exact hpiece_lip 0 x y

/-- `tentSquares` is bounded and uniformly continuous on `ℝ`. -/
theorem isBoundedUniformlyContinuous_tentSquares : IsBoundedUniformlyContinuous tentSquares :=
  ⟨lipschitzWith_tentSquares.uniformContinuous, 1, fun t ↦ by
    rw [Real.norm_of_nonneg (tentSquares_nonneg t)]; exact tentSquares_le_one t⟩

/-- Every `(1 / 2)`-remote-translation vector of `tentSquares` lies in `(-1 / 2, 1 / 2)`. -/
theorem remoteTranslationSet_tentSquares_subset :
    remoteTranslationSet tentSquares (1 / 2) ⊆ Set.Ioo (-1 / 2) (1 / 2) := by
  intro τ hτ
  rcases isBoundedUniformlyContinuous_tentSquares.mem_remoteTranslationSet_iff.mp hτ with
    ⟨ε', hε', R, hR, hbound⟩
  rw [Set.mem_Ioo]
  have habs_lt : |τ| < 1 / 2 := by
    by_contra hge; push Not at hge
    let k : ℕ := ⌊R⌋₊ + ⌊|τ|⌋₊ + 2
    let t : ℝ := ((k + 1 : ℕ) : ℝ) ^ 2
    have hk_R : R < ((k + 1 : ℕ) : ℝ) := by
      have h2 : (⌊R⌋₊ : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by
        dsimp [k]; push_cast; linarith [(Nat.cast_nonneg ⌊|τ|⌋₊ : (0 : ℝ) ≤ _)]
      linarith [Nat.lt_floor_add_one R]
    have hk_τ : |τ| + 2 < ((k + 1 : ℕ) : ℝ) := by
      have h2 : (⌊|τ|⌋₊ : ℝ) + 3 ≤ ((k + 1 : ℕ) : ℝ) := by
        dsimp [k]; push_cast; linarith [(Nat.cast_nonneg ⌊R⌋₊ : (0 : ℝ) ≤ _)]
      linarith [Nat.lt_floor_add_one |τ|]
    have ht_ge_R : R ≤ |t| := by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have ht_pos : ((k + 1 : ℕ) : ℝ) ≤ t := by dsimp [t]; nlinarith
      rw [abs_of_nonneg (by linarith)]; linarith
    have htτ_val : tentSquares (t + τ) = 0 := by
      refine tentSquares_eq_zero_of_forall_le_abs fun m ↦ ?_
      rcases lt_trichotomy m k with hlt | rfl | hgt
      · have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hm_pos : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
        have hsq_diff : 2 * ((k + 1 : ℕ) : ℝ) - 1 ≤ t - ((m + 1 : ℕ) : ℝ) ^ 2 := by
          dsimp [t]; have : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith
          push_cast at *; nlinarith
        exact (by linarith [neg_abs_le τ] : 1 / 4 ≤ (t + τ) - ((m + 1 : ℕ) : ℝ) ^ 2).trans
          (le_abs_self _)
      · dsimp [t]; rw [add_sub_cancel_left]; linarith
      · have hm_ge : ((k + 1 : ℕ) : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.succ_lt_succ hgt)
        have hk_pos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
        have hsq_diff : 2 * ((k + 1 : ℕ) : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 - t := by
          dsimp [t]; nlinarith
        rw [abs_sub_comm]
        exact (by linarith [le_abs_self τ] : 1 / 4 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 - (t + τ)).trans
          (le_abs_self _)
    have hb := hbound t ht_ge_R
    rw [Real.norm_eq_abs, tentSquares_nat_add_one_sq k, htτ_val] at hb
    norm_num at hb; linarith
  rw [abs_lt] at habs_lt; exact ⟨by linarith, habs_lt.2⟩

/-- `tentSquares` is not remotely almost periodic, separating `BUC(ℝ, ℝ)` from `RAP(ℝ, ℝ)`. -/
theorem not_isRemotelyAlmostPeriodic_tentSquares : ¬ IsRemotelyAlmostPeriodic tentSquares := by
  intro hrap
  rcases (hrap.2 (1 / 2) (by norm_num)).mono remoteTranslationSet_tentSquares_subset with
    ⟨l, _, h⟩
  rcases h 1 with ⟨τ, hτ, h1, _⟩
  linarith [hτ.2]

end Papers.arxiv_2509_11069
