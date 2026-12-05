module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Nang Thieu and
   Nguyen Dong Yen, "The Hartman-Stampacchia Theorem and the Maximum
   Displacements of Nonvanishing Continuous Vector-Valued Functions",
   arXiv:2502.00746, https://arxiv.org/abs/2502.00746. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import Mathlib.Analysis.Convex.Topology

/-!
# Maximum Displacements, Compact Convex Radii, and Norm-Equivalence Constants

This module formalizes the foundational definitions and analytical APIs for maximum displacements
and generalized maximum displacements of vector-valued and dual-valued maps on normed, Hilbert,
and Euclidean spaces, together with inner-ball and outer-norm radii of compact subsets of `ℝⁿ`
and sharp norm-equivalence constants on the unit Euclidean sphere.

## Main declarations

* `NormedSpace.maxDisplacement`, `NormedSpace.globalMaxDisplacement`: extended-nonnegative-real
  maximum displacement `⨆ x : K, ‖f x - x‖₊` on a subset `K ⊆ E` and globally on `E`, together
  with `_def`, `NormedSpace.maxDisplacement_univ`, `NormedSpace.le_maxDisplacement`,
  `NormedSpace.maxDisplacement_le_iff`, `NormedSpace.le_globalMaxDisplacement`,
  `NormedSpace.globalMaxDisplacement_le_iff`, `NormedSpace.globalMaxDisplacement_lt_top_iff`,
  `NormedSpace.globalMaxDisplacement_lt_top_iff_exists_bound`,
  `NormedSpace.globalMaxDisplacement_eq_top_iff`,
  `NormedSpace.globalMaxDisplacement_eq_top_iff_forall_le`,
  `NormedSpace.maxDisplacement_eq_zero_iff`, `NormedSpace.globalMaxDisplacement_eq_zero_iff`,
  `NormedSpace.maxDisplacement_lt_top_of_isCompact`,
  `NormedSpace.toReal_maxDisplacement_eq_sSup`, and
  `NormedSpace.ofReal_sSup_eq_maxDisplacement`.
* `NormedSpace.genMaxDisplacement`, `NormedSpace.globalGenMaxDisplacement`: generalized maximum
  displacement `⨆ x, ‖φ x - ψ x‖₊` for pairs of maps into `StrongDual ℝ E`, together with
  symmetry, boundedness, and the Riesz–Fréchet Hilbert-space coincidence theorems
  `NormedSpace.genMaxDisplacement_toDual_id` and
  `NormedSpace.globalGenMaxDisplacement_toDual_id`.
* `EuclideanSpace.unitBallMaxDisplacement`, `EuclideanSpace.unitBallLowerEstimate`: the real
  maximum displacement `d_f` and lower-estimate quantity `γ_f = 1 + inf ‖f x‖` for maps on the
  closed unit ball in `EuclideanSpace ℝ (Fin n)`, together with attainment, positivity
  (`EuclideanSpace.sInf_norm_pos_of_continuous_of_ne_zero`), and `ℝ≥0∞` bridge lemmas.
* `EuclideanSpace.innerBallRadius`, `EuclideanSpace.outerNormRadius`: largest inscribed ball
  radius around the origin and outer norm radius of a subset `K ⊆ EuclideanSpace ℝ (Fin n)`,
  including `EuclideanSpace.innerBallRadius_pos`,
  `EuclideanSpace.closedBall_innerBallRadius_subset`,
  `EuclideanSpace.le_innerBallRadius_of_closedBall_subset`,
  `EuclideanSpace.innerBallRadius_le_outerNormRadius`,
  `EuclideanSpace.le_outerNormRadius_of_mem`,
  `EuclideanSpace.exists_mem_frontier_norm_eq_innerBallRadius`, and
  `EuclideanSpace.smul_notMem_of_mem_frontier`.
* `EuclideanSpace.lipschitzWith_seminorm`, `EuclideanSpace.continuous_seminorm`,
  `EuclideanSpace.normEquivLower`, `EuclideanSpace.normEquivUpper`, and
  `EuclideanSpace.forall_seminorm_bounds_iff`: Lipschitz continuity of seminorms on
  `EuclideanSpace ℝ (Fin n)` and sharp sphere-extremal constants characterizing two-sided norm
  equivalence with the Euclidean norm.

## Source correspondence

* `main.tex` (`arXiv:2502.00746`):
  * Section 1: `\label{def1}` (`NormedSpace.maxDisplacement`,
    `NormedSpace.globalMaxDisplacement`), `\label{def2}` (`NormedSpace.genMaxDisplacement`,
    `NormedSpace.globalGenMaxDisplacement`), and the Riesz–Fréchet Hilbert-space identification on
    lines 182–183 (`NormedSpace.genMaxDisplacement_toDual_id`,
    `NormedSpace.globalGenMaxDisplacement_toDual_id`).
  * Section 2: `\eqref{df}` (`EuclideanSpace.unitBallMaxDisplacement`) and `\eqref{gf}`
    (`EuclideanSpace.unitBallLowerEstimate`).
  * Section 3: `\eqref{def_r}` (`EuclideanSpace.innerBallRadius`), `\eqref{def_r1}`
    (`EuclideanSpace.outerNormRadius`), boundary norm attainment in the proof of `\label{prop_5}`
    (`EuclideanSpace.exists_mem_frontier_norm_eq_innerBallRadius`,
    `EuclideanSpace.smul_notMem_of_mem_frontier`), and `\eqref{eqv_norm}`–`\eqref{theta*_1_2}`
    (`EuclideanSpace.normEquivLower`, `EuclideanSpace.normEquivUpper`,
    `EuclideanSpace.forall_seminorm_bounds_iff`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_00746

open scoped ENNReal NNReal

namespace NormedSpace

section SeminormedAddCommGroup

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The maximum displacement `⨆ x : K, ‖f x - x‖₊` of a map `f : K → E` on a subset `K ⊆ E`,
valued in `ℝ≥0∞`. -/
noncomputable def maxDisplacement (K : Set E) (f : K → E) : ℝ≥0∞ :=
  ⨆ x : K, (‖f x - (x : E)‖₊ : ℝ≥0∞)

/-- The global maximum displacement `⨆ x : E, ‖f x - x‖₊` of a self-map `f : E → E`, valued in
`ℝ≥0∞`. -/
noncomputable def globalMaxDisplacement (f : E → E) : ℝ≥0∞ :=
  ⨆ x : E, (‖f x - x‖₊ : ℝ≥0∞)

/-- Explicit `iSup` formula for `NormedSpace.maxDisplacement`. -/
theorem maxDisplacement_def (K : Set E) (f : K → E) :
    maxDisplacement K f = ⨆ x : K, (‖f x - (x : E)‖₊ : ℝ≥0∞) :=
  rfl

/-- Explicit `iSup` formula for `NormedSpace.globalMaxDisplacement`. -/
theorem globalMaxDisplacement_def (f : E → E) :
    globalMaxDisplacement f = ⨆ x : E, (‖f x - x‖₊ : ℝ≥0∞) :=
  rfl

/-- The maximum displacement on `Set.univ` coincides with the global maximum displacement. -/
@[simp, grind =]
theorem maxDisplacement_univ (f : ↥(Set.univ : Set E) → E) :
    maxDisplacement Set.univ f = globalMaxDisplacement (fun x ↦ f ⟨x, Set.mem_univ x⟩) := by
  rw [maxDisplacement_def, globalMaxDisplacement_def]
  refine le_antisymm
    (iSup_le fun x ↦ le_iSup (fun y : E ↦ (‖f ⟨y, Set.mem_univ y⟩ - y‖₊ : ℝ≥0∞)) (x : E))
    (iSup_le fun x ↦ le_iSup (fun y : ↥(Set.univ : Set E) ↦ (‖f y - (y : E)‖₊ : ℝ≥0∞))
      ⟨x, Set.mem_univ x⟩)

/-- The maximum displacement on the empty set is `0`. -/
@[simp, grind =]
theorem maxDisplacement_empty (f : (∅ : Set E) → E) : maxDisplacement ∅ f = 0 := by
  simp [maxDisplacement_def]

/-- Pointwise lower bound for `NormedSpace.maxDisplacement`. -/
theorem le_maxDisplacement (K : Set E) (f : K → E) (x : K) :
    (‖f x - (x : E)‖₊ : ℝ≥0∞) ≤ maxDisplacement K f :=
  le_iSup (fun y : K ↦ (‖f y - (y : E)‖₊ : ℝ≥0∞)) x

/-- Pointwise lower bound for `NormedSpace.maxDisplacement` at an element `x ∈ K`. -/
theorem le_maxDisplacement_of_mem {K : Set E} {f : K → E} {x : E} (hx : x ∈ K) :
    (‖f ⟨x, hx⟩ - x‖₊ : ℝ≥0∞) ≤ maxDisplacement K f :=
  le_maxDisplacement K f ⟨x, hx⟩

/-- Upper-bound characterization of `NormedSpace.maxDisplacement`. -/
@[simp, grind =]
theorem maxDisplacement_le_iff {K : Set E} {f : K → E} {c : ℝ≥0∞} :
    maxDisplacement K f ≤ c ↔ ∀ x : K, (‖f x - (x : E)‖₊ : ℝ≥0∞) ≤ c :=
  iSup_le_iff

/-- Monotonicity of `NormedSpace.maxDisplacement` with respect to set inclusion. -/
theorem maxDisplacement_mono_set {K₁ K₂ : Set E} (h : K₁ ⊆ K₂) (f : K₂ → E) :
    maxDisplacement K₁ (fun x ↦ f ⟨x, h x.2⟩) ≤ maxDisplacement K₂ f :=
  iSup_le fun x ↦ le_maxDisplacement K₂ f ⟨x, h x.2⟩

/-- Restricting a global map `f : E → E` to `K ⊆ E` does not increase maximum displacement. -/
theorem maxDisplacement_le_globalMaxDisplacement (K : Set E) (f : E → E) :
    maxDisplacement K (fun x ↦ f x) ≤ globalMaxDisplacement f :=
  iSup_le fun x ↦ le_iSup (fun y : E ↦ (‖f y - y‖₊ : ℝ≥0∞)) x

/-- Pointwise lower bound for `NormedSpace.globalMaxDisplacement`. -/
theorem le_globalMaxDisplacement (f : E → E) (x : E) :
    (‖f x - x‖₊ : ℝ≥0∞) ≤ globalMaxDisplacement f :=
  le_iSup (fun y : E ↦ (‖f y - y‖₊ : ℝ≥0∞)) x

/-- Upper-bound characterization of `NormedSpace.globalMaxDisplacement`. -/
@[simp, grind =]
theorem globalMaxDisplacement_le_iff {f : E → E} {c : ℝ≥0∞} :
    globalMaxDisplacement f ≤ c ↔ ∀ x : E, (‖f x - x‖₊ : ℝ≥0∞) ≤ c :=
  iSup_le_iff

/-- Real upper-bound characterization of `NormedSpace.globalMaxDisplacement` via
`ENNReal.ofReal`. -/
theorem globalMaxDisplacement_le_ofReal_iff {f : E → E} {C : ℝ} (hC : 0 ≤ C) :
    globalMaxDisplacement f ≤ ENNReal.ofReal C ↔ ∀ x : E, ‖f x - x‖ ≤ C := by
  rw [globalMaxDisplacement_le_iff]
  refine forall_congr' fun x ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_le_ofReal_iff hC]

/-- Unit upper-bound characterization of `NormedSpace.globalMaxDisplacement`. -/
theorem globalMaxDisplacement_le_one_iff {f : E → E} :
    globalMaxDisplacement f ≤ 1 ↔ ∀ x : E, ‖f x - x‖ ≤ 1 := by
  simpa using globalMaxDisplacement_le_ofReal_iff (f := f) zero_le_one

/-- Pointwise displacement bound from finiteness of `NormedSpace.globalMaxDisplacement`. -/
theorem norm_sub_le_toReal_globalMaxDisplacement {f : E → E} (hf : globalMaxDisplacement f < ⊤)
    (x : E) : ‖f x - x‖ ≤ (globalMaxDisplacement f).toReal := by
  have hx := le_globalMaxDisplacement f x
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hx
  exact (ENNReal.ofReal_le_iff_le_toReal hf.ne).mp hx

/-- Finiteness of `NormedSpace.globalMaxDisplacement` is equivalent to a uniform nonnegative real
bound on `‖f x - x‖`. -/
theorem globalMaxDisplacement_lt_top_iff {f : E → E} :
    globalMaxDisplacement f < ⊤ ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖f x - x‖ ≤ C := by
  constructor
  · intro hf
    exact ⟨(globalMaxDisplacement f).toReal, ENNReal.toReal_nonneg,
      norm_sub_le_toReal_globalMaxDisplacement hf⟩
  · rintro ⟨C, hC, hbound⟩
    exact ((globalMaxDisplacement_le_ofReal_iff hC).mpr hbound).trans_lt ENNReal.ofReal_lt_top

/-- Finiteness of `NormedSpace.globalMaxDisplacement` is equivalent to the existence of a uniform
real upper bound on `‖f x - x‖`. -/
theorem globalMaxDisplacement_lt_top_iff_exists_bound {f : E → E} :
    globalMaxDisplacement f < ⊤ ↔ ∃ C : ℝ, ∀ x : E, ‖f x - x‖ ≤ C := by
  rw [globalMaxDisplacement_lt_top_iff]
  constructor
  · rintro ⟨C, _, hC⟩
    exact ⟨C, hC⟩
  · rintro ⟨C, hC⟩
    exact ⟨max C 0, le_max_right C 0, fun x ↦ (hC x).trans (le_max_left C 0)⟩

/-- Infinite `NormedSpace.globalMaxDisplacement` is equivalent to the existence of arbitrarily
large strict displacements `C < ‖f x - x‖`. -/
theorem globalMaxDisplacement_eq_top_iff {f : E → E} :
    globalMaxDisplacement f = ⊤ ↔ ∀ C : ℝ, ∃ x : E, C < ‖f x - x‖ := by
  rw [← not_lt_top_iff, globalMaxDisplacement_lt_top_iff_exists_bound]
  push Not
  rfl

/-- Infinite `NormedSpace.globalMaxDisplacement` is equivalent to the existence of arbitrarily
large displacements `C ≤ ‖f x - x‖`. -/
theorem globalMaxDisplacement_eq_top_iff_forall_le {f : E → E} :
    globalMaxDisplacement f = ⊤ ↔ ∀ C : ℝ, ∃ x : E, C ≤ ‖f x - x‖ := by
  rw [globalMaxDisplacement_eq_top_iff]
  constructor
  · intro h C
    obtain ⟨x, hx⟩ := h C
    exact ⟨x, hx.le⟩
  · intro h C
    obtain ⟨x, hx⟩ := h (C + 1)
    exact ⟨x, by linarith⟩

/-- A continuous map on a compact subset has finite maximum displacement. -/
theorem maxDisplacement_lt_top_of_isCompact {K : Set E} {f : K → E} (hK : IsCompact K)
    (hf : Continuous f) : maxDisplacement K f < ⊤ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hcont : Continuous (fun x : K ↦ ‖f x - (x : E)‖) :=
      (hf.sub continuous_subtype_val).norm
    have hK_univ : IsCompact (Set.univ : Set K) := isCompact_iff_isCompact_univ.mp hK
    obtain ⟨C, hC⟩ := (hK_univ.image hcont).bddAbove
    have hC0 : 0 ≤ C := by
      obtain ⟨x₀, hx₀⟩ := hne
      exact (norm_nonneg _).trans (hC ⟨⟨x₀, hx₀⟩, Set.mem_univ _, rfl⟩)
    refine (maxDisplacement_le_iff.mpr fun x ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := C))
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal (hC ⟨x, Set.mem_univ x, rfl⟩)

/-- For a continuous map `f` on a nonempty compact set `K`, `ENNReal.ofReal` of the real supremum
of `‖f x - x‖` equals `NormedSpace.maxDisplacement K f`. -/
theorem ofReal_sSup_eq_maxDisplacement {K : Set E} {f : K → E} (hne : K.Nonempty)
    (hK : IsCompact K) (hf : Continuous f) :
    ENNReal.ofReal (sSup (Set.range fun x : K ↦ ‖f x - (x : E)‖)) = maxDisplacement K f := by
  have hcont : Continuous (fun x : K ↦ ‖f x - (x : E)‖) :=
    (hf.sub continuous_subtype_val).norm
  have hK_univ : IsCompact (Set.univ : Set K) := isCompact_iff_isCompact_univ.mp hK
  have huniv_ne : (Set.univ : Set K).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨⟨x₀, hx₀⟩, Set.mem_univ _⟩
  obtain ⟨xₘ, _, hxₘ⟩ := hK_univ.exists_isMaxOn huniv_ne hcont.continuousOn
  have hbdd : BddAbove (Set.range fun x : K ↦ ‖f x - (x : E)‖) :=
    ⟨‖f xₘ - (xₘ : E)‖, by
      rintro _ ⟨x, rfl⟩
      exact hxₘ (Set.mem_univ x)⟩
  have hsSup : sSup (Set.range fun x : K ↦ ‖f x - (x : E)‖) = ‖f xₘ - (xₘ : E)‖ :=
    le_antisymm (csSup_le (by obtain ⟨y, _⟩ := huniv_ne; exact ⟨_, y, rfl⟩)
      (by rintro _ ⟨x, rfl⟩; exact hxₘ (Set.mem_univ x)))
      (le_csSup hbdd ⟨xₘ, rfl⟩)
  rw [hsSup, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  refine le_antisymm (le_maxDisplacement K f xₘ) (maxDisplacement_le_iff.mpr fun x ↦ ?_)
  exact ENNReal.coe_le_coe.mpr (Subtype.mk_le_mk.mpr (hxₘ (Set.mem_univ x)))

/-- For a continuous map `f` on a nonempty compact set `K`, `(maxDisplacement K f).toReal` equals
the real supremum `sSup (Set.range fun x : K ↦ ‖f x - x‖)`. -/
theorem toReal_maxDisplacement_eq_sSup {K : Set E} {f : K → E} (hne : K.Nonempty)
    (hK : IsCompact K) (hf : Continuous f) :
    (maxDisplacement K f).toReal = sSup (Set.range fun x : K ↦ ‖f x - (x : E)‖) := by
  rw [← ofReal_sSup_eq_maxDisplacement hne hK hf, ENNReal.toReal_ofReal]
  exact Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact norm_nonneg _)

end SeminormedAddCommGroup

section NormedAddCommGroup

variable {E : Type*} [NormedAddCommGroup E]

/-- `NormedSpace.maxDisplacement K f` vanishes if and only if every point of `K` is fixed by `f`. -/
@[simp, grind =]
theorem maxDisplacement_eq_zero_iff {K : Set E} {f : K → E} :
    maxDisplacement K f = 0 ↔ ∀ x : K, f x = (x : E) := by
  simp [maxDisplacement_def, sub_eq_zero]

/-- `NormedSpace.globalMaxDisplacement f` vanishes if and only if `f` fixes every point of `E`. -/
@[simp, grind =]
theorem globalMaxDisplacement_eq_zero_iff {f : E → E} :
    globalMaxDisplacement f = 0 ↔ ∀ x : E, f x = x := by
  simp [globalMaxDisplacement_def, sub_eq_zero]

end NormedAddCommGroup

section GeneralizedDisplacement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The generalized maximum displacement `⨆ x : K, ‖φ x - ψ x‖₊` of a pair of dual-valued maps
`φ ψ : K → StrongDual ℝ E` on `K ⊆ E`, valued in `ℝ≥0∞`. -/
noncomputable def genMaxDisplacement (K : Set E) (φ ψ : K → StrongDual ℝ E) : ℝ≥0∞ :=
  ⨆ x : K, (‖φ x - ψ x‖₊ : ℝ≥0∞)

/-- The global generalized maximum displacement `⨆ x : E, ‖φ x - ψ x‖₊` of a pair of dual-valued
maps `φ ψ : E → StrongDual ℝ E`, valued in `ℝ≥0∞`. -/
noncomputable def globalGenMaxDisplacement (φ ψ : E → StrongDual ℝ E) : ℝ≥0∞ :=
  ⨆ x : E, (‖φ x - ψ x‖₊ : ℝ≥0∞)

/-- Explicit `iSup` formula for `NormedSpace.genMaxDisplacement`. -/
theorem genMaxDisplacement_def (K : Set E) (φ ψ : K → StrongDual ℝ E) :
    genMaxDisplacement K φ ψ = ⨆ x : K, (‖φ x - ψ x‖₊ : ℝ≥0∞) :=
  rfl

/-- Explicit `iSup` formula for `NormedSpace.globalGenMaxDisplacement`. -/
theorem globalGenMaxDisplacement_def (φ ψ : E → StrongDual ℝ E) :
    globalGenMaxDisplacement φ ψ = ⨆ x : E, (‖φ x - ψ x‖₊ : ℝ≥0∞) :=
  rfl

/-- The generalized maximum displacement on `Set.univ` coincides with the global generalized
maximum displacement. -/
@[simp, grind =]
theorem genMaxDisplacement_univ (φ ψ : ↥(Set.univ : Set E) → StrongDual ℝ E) :
    genMaxDisplacement Set.univ φ ψ =
      globalGenMaxDisplacement (fun x ↦ φ ⟨x, Set.mem_univ x⟩)
        (fun x ↦ ψ ⟨x, Set.mem_univ x⟩) := by
  rw [genMaxDisplacement_def, globalGenMaxDisplacement_def]
  refine le_antisymm
    (iSup_le fun x ↦ le_iSup
      (fun y : E ↦ (‖φ ⟨y, Set.mem_univ y⟩ - ψ ⟨y, Set.mem_univ y⟩‖₊ : ℝ≥0∞)) (x : E))
    (iSup_le fun x ↦ le_iSup
      (fun y : ↥(Set.univ : Set E) ↦ (‖φ y - ψ y‖₊ : ℝ≥0∞)) ⟨x, Set.mem_univ x⟩)

/-- Symmetry of `NormedSpace.genMaxDisplacement`. -/
theorem genMaxDisplacement_comm (K : Set E) (φ ψ : K → StrongDual ℝ E) :
    genMaxDisplacement K φ ψ = genMaxDisplacement K ψ φ := by
  simp_rw [genMaxDisplacement_def]
  congr! 3 with x
  exact Subtype.ext (norm_sub_rev (φ x) (ψ x))

/-- Symmetry of `NormedSpace.globalGenMaxDisplacement`. -/
theorem globalGenMaxDisplacement_comm (φ ψ : E → StrongDual ℝ E) :
    globalGenMaxDisplacement φ ψ = globalGenMaxDisplacement ψ φ := by
  simp_rw [globalGenMaxDisplacement_def]
  congr! 3 with x
  exact Subtype.ext (norm_sub_rev (φ x) (ψ x))

/-- Pointwise lower bound for `NormedSpace.genMaxDisplacement`. -/
theorem le_genMaxDisplacement (K : Set E) (φ ψ : K → StrongDual ℝ E) (x : K) :
    (‖φ x - ψ x‖₊ : ℝ≥0∞) ≤ genMaxDisplacement K φ ψ :=
  le_iSup (fun y : K ↦ (‖φ y - ψ y‖₊ : ℝ≥0∞)) x

/-- Pointwise lower bound for `NormedSpace.globalGenMaxDisplacement`. -/
theorem le_globalGenMaxDisplacement (φ ψ : E → StrongDual ℝ E) (x : E) :
    (‖φ x - ψ x‖₊ : ℝ≥0∞) ≤ globalGenMaxDisplacement φ ψ :=
  le_iSup (fun y : E ↦ (‖φ y - ψ y‖₊ : ℝ≥0∞)) x

/-- Restricting dual-valued maps to `K ⊆ E` does not increase generalized maximum displacement. -/
theorem genMaxDisplacement_le_globalGenMaxDisplacement (K : Set E)
    (φ ψ : E → StrongDual ℝ E) :
    genMaxDisplacement K (fun x ↦ φ x) (fun x ↦ ψ x) ≤ globalGenMaxDisplacement φ ψ :=
  iSup_le fun x ↦ le_globalGenMaxDisplacement φ ψ x

/-- Upper-bound characterization of `NormedSpace.genMaxDisplacement`. -/
@[simp, grind =]
theorem genMaxDisplacement_le_iff {K : Set E} {φ ψ : K → StrongDual ℝ E} {c : ℝ≥0∞} :
    genMaxDisplacement K φ ψ ≤ c ↔ ∀ x : K, (‖φ x - ψ x‖₊ : ℝ≥0∞) ≤ c :=
  iSup_le_iff

/-- Upper-bound characterization of `NormedSpace.globalGenMaxDisplacement`. -/
@[simp, grind =]
theorem globalGenMaxDisplacement_le_iff {φ ψ : E → StrongDual ℝ E} {c : ℝ≥0∞} :
    globalGenMaxDisplacement φ ψ ≤ c ↔ ∀ x : E, (‖φ x - ψ x‖₊ : ℝ≥0∞) ≤ c :=
  iSup_le_iff

/-- Real upper-bound characterization of `NormedSpace.globalGenMaxDisplacement` via
`ENNReal.ofReal`. -/
theorem globalGenMaxDisplacement_le_ofReal_iff {φ ψ : E → StrongDual ℝ E} {C : ℝ} (hC : 0 ≤ C) :
    globalGenMaxDisplacement φ ψ ≤ ENNReal.ofReal C ↔ ∀ x : E, ‖φ x - ψ x‖ ≤ C := by
  rw [globalGenMaxDisplacement_le_iff]
  refine forall_congr' fun x ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_le_ofReal_iff hC]

/-- Unit upper-bound characterization of `NormedSpace.globalGenMaxDisplacement`. -/
theorem globalGenMaxDisplacement_le_one_iff {φ ψ : E → StrongDual ℝ E} :
    globalGenMaxDisplacement φ ψ ≤ 1 ↔ ∀ x : E, ‖φ x - ψ x‖ ≤ 1 := by
  simpa using globalGenMaxDisplacement_le_ofReal_iff (φ := φ) (ψ := ψ) zero_le_one

/-- Finiteness of `NormedSpace.genMaxDisplacement` is equivalent to a uniform nonnegative real
bound on `‖φ x - ψ x‖`. -/
theorem genMaxDisplacement_lt_top_iff {K : Set E} {φ ψ : K → StrongDual ℝ E} :
    genMaxDisplacement K φ ψ < ⊤ ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : K, ‖φ x - ψ x‖ ≤ C := by
  constructor
  · intro hf
    refine ⟨(genMaxDisplacement K φ ψ).toReal, ENNReal.toReal_nonneg, fun x ↦ ?_⟩
    have hx := le_genMaxDisplacement K φ ψ x
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hx
    exact (ENNReal.ofReal_le_iff_le_toReal hf.ne).mp hx
  · rintro ⟨C, hC, hbound⟩
    refine (genMaxDisplacement_le_iff.mpr fun x ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := C))
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_le_ofReal_iff hC]
    exact hbound x

/-- Finiteness of `NormedSpace.genMaxDisplacement` is equivalent to the existence of a uniform
real upper bound on `‖φ x - ψ x‖`. -/
theorem genMaxDisplacement_lt_top_iff_exists_bound {K : Set E} {φ ψ : K → StrongDual ℝ E} :
    genMaxDisplacement K φ ψ < ⊤ ↔ ∃ C : ℝ, ∀ x : K, ‖φ x - ψ x‖ ≤ C := by
  rw [genMaxDisplacement_lt_top_iff]
  constructor
  · rintro ⟨C, _, hC⟩
    exact ⟨C, hC⟩
  · rintro ⟨C, hC⟩
    exact ⟨max C 0, le_max_right C 0, fun x ↦ (hC x).trans (le_max_left C 0)⟩

/-- Finiteness of `NormedSpace.globalGenMaxDisplacement` is equivalent to a uniform nonnegative
real bound on `‖φ x - ψ x‖`. -/
theorem globalGenMaxDisplacement_lt_top_iff {φ ψ : E → StrongDual ℝ E} :
    globalGenMaxDisplacement φ ψ < ⊤ ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖φ x - ψ x‖ ≤ C := by
  constructor
  · intro hf
    refine ⟨(globalGenMaxDisplacement φ ψ).toReal, ENNReal.toReal_nonneg, fun x ↦ ?_⟩
    have hx := le_globalGenMaxDisplacement φ ψ x
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hx
    exact (ENNReal.ofReal_le_iff_le_toReal hf.ne).mp hx
  · rintro ⟨C, hC, hbound⟩
    exact ((globalGenMaxDisplacement_le_ofReal_iff hC).mpr hbound).trans_lt ENNReal.ofReal_lt_top

/-- Finiteness of `NormedSpace.globalGenMaxDisplacement` is equivalent to the existence of a
uniform real upper bound on `‖φ x - ψ x‖`. -/
theorem globalGenMaxDisplacement_lt_top_iff_exists_bound {φ ψ : E → StrongDual ℝ E} :
    globalGenMaxDisplacement φ ψ < ⊤ ↔ ∃ C : ℝ, ∀ x : E, ‖φ x - ψ x‖ ≤ C := by
  rw [globalGenMaxDisplacement_lt_top_iff]
  constructor
  · rintro ⟨C, _, hC⟩
    exact ⟨C, hC⟩
  · rintro ⟨C, hC⟩
    exact ⟨max C 0, le_max_right C 0, fun x ↦ (hC x).trans (le_max_left C 0)⟩

/-- Infinite `NormedSpace.genMaxDisplacement` is equivalent to the existence of arbitrarily large
strict dual-norm differences `C < ‖φ x - ψ x‖`. -/
theorem genMaxDisplacement_eq_top_iff {K : Set E} {φ ψ : K → StrongDual ℝ E} :
    genMaxDisplacement K φ ψ = ⊤ ↔ ∀ C : ℝ, ∃ x : K, C < ‖φ x - ψ x‖ := by
  rw [← not_lt_top_iff, genMaxDisplacement_lt_top_iff_exists_bound]
  push Not
  rfl

/-- Infinite `NormedSpace.genMaxDisplacement` is equivalent to the existence of arbitrarily large
dual-norm differences `C ≤ ‖φ x - ψ x‖`. -/
theorem genMaxDisplacement_eq_top_iff_forall_le {K : Set E} {φ ψ : K → StrongDual ℝ E} :
    genMaxDisplacement K φ ψ = ⊤ ↔ ∀ C : ℝ, ∃ x : K, C ≤ ‖φ x - ψ x‖ := by
  rw [genMaxDisplacement_eq_top_iff]
  constructor
  · intro h C
    obtain ⟨x, hx⟩ := h C
    exact ⟨x, hx.le⟩
  · intro h C
    obtain ⟨x, hx⟩ := h (C + 1)
    exact ⟨x, by linarith⟩

/-- Infinite `NormedSpace.globalGenMaxDisplacement` is equivalent to the existence of arbitrarily
large strict dual-norm differences `C < ‖φ x - ψ x‖`. -/
theorem globalGenMaxDisplacement_eq_top_iff {φ ψ : E → StrongDual ℝ E} :
    globalGenMaxDisplacement φ ψ = ⊤ ↔ ∀ C : ℝ, ∃ x : E, C < ‖φ x - ψ x‖ := by
  rw [← not_lt_top_iff, globalGenMaxDisplacement_lt_top_iff_exists_bound]
  push Not
  rfl

/-- Infinite `NormedSpace.globalGenMaxDisplacement` is equivalent to the existence of arbitrarily
large dual-norm differences `C ≤ ‖φ x - ψ x‖`. -/
theorem globalGenMaxDisplacement_eq_top_iff_forall_le {φ ψ : E → StrongDual ℝ E} :
    globalGenMaxDisplacement φ ψ = ⊤ ↔ ∀ C : ℝ, ∃ x : E, C ≤ ‖φ x - ψ x‖ := by
  rw [globalGenMaxDisplacement_eq_top_iff]
  constructor
  · intro h C
    obtain ⟨x, hx⟩ := h C
    exact ⟨x, hx.le⟩
  · intro h C
    obtain ⟨x, hx⟩ := h (C + 1)
    exact ⟨x, by linarith⟩

end GeneralizedDisplacement

section HilbertRieszFrechet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Under the Riesz–Fréchet isometric identification `InnerProductSpace.toDual ℝ H`, the
generalized maximum displacement of `(x ↦ ⟪x, ·⟫, x ↦ ⟪f x, ·⟫)` on `K ⊆ H` coincides with
`NormedSpace.maxDisplacement K f`. -/
@[simp]
theorem genMaxDisplacement_toDual_id (K : Set H) (f : K → H) :
    genMaxDisplacement K (fun x ↦ InnerProductSpace.toDual ℝ H (x : H))
      (fun x ↦ InnerProductSpace.toDual ℝ H (f x)) = maxDisplacement K f := by
  simp only [genMaxDisplacement_def, maxDisplacement_def, ← map_sub,
    LinearIsometryEquiv.nnNorm_map]
  congr! 3 with x
  exact Subtype.ext (norm_sub_rev (x : H) (f x))

/-- Under the Riesz–Fréchet isometric identification `InnerProductSpace.toDual ℝ H`, the global
generalized maximum displacement of `(x ↦ ⟪x, ·⟫, x ↦ ⟪f x, ·⟫)` coincides with
`NormedSpace.globalMaxDisplacement f`. -/
@[simp]
theorem globalGenMaxDisplacement_toDual_id (f : H → H) :
    globalGenMaxDisplacement (fun x ↦ InnerProductSpace.toDual ℝ H x)
      (fun x ↦ InnerProductSpace.toDual ℝ H (f x)) = globalMaxDisplacement f := by
  simp only [globalGenMaxDisplacement_def, globalMaxDisplacement_def, ← map_sub,
    LinearIsometryEquiv.nnNorm_map]
  congr! 3 with x
  exact Subtype.ext (norm_sub_rev x (f x))

end HilbertRieszFrechet

end NormedSpace

namespace EuclideanSpace

section UnitBall

variable {n : ℕ}

/-- The real maximum displacement `d_f = sup_{x ∈ B̄(0, 1)} ‖f x - x‖` of a map from the closed
Euclidean unit ball into `ℝⁿ`. -/
noncomputable def unitBallMaxDisplacement
    (f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup (Set.range fun x ↦ ‖f x - (x : EuclideanSpace ℝ (Fin n))‖)

/-- The lower-estimate quantity `γ_f = 1 + inf_{x ∈ B̄(0, 1)} ‖f x‖` associated with a map from
the closed Euclidean unit ball into `ℝⁿ`. -/
noncomputable def unitBallLowerEstimate
    (f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 + sInf (Set.range fun x ↦ ‖f x‖)

/-- Explicit `sSup` formula for `EuclideanSpace.unitBallMaxDisplacement`. -/
theorem unitBallMaxDisplacement_def
    (f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)) :
    unitBallMaxDisplacement f =
      sSup (Set.range fun x ↦ ‖f x - (x : EuclideanSpace ℝ (Fin n))‖) :=
  rfl

/-- Explicit `1 + sInf` formula for `EuclideanSpace.unitBallLowerEstimate`. -/
theorem unitBallLowerEstimate_def
    (f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)) :
    unitBallLowerEstimate f = 1 + sInf (Set.range fun x ↦ ‖f x‖) :=
  rfl

/-- `EuclideanSpace.unitBallMaxDisplacement f` is always nonnegative. -/
theorem unitBallMaxDisplacement_nonneg
    (f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)) :
    0 ≤ unitBallMaxDisplacement f :=
  Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact norm_nonneg _)

/-- `EuclideanSpace.unitBallLowerEstimate f` is always at least `1`. -/
theorem one_le_unitBallLowerEstimate
    (f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)) :
    1 ≤ unitBallLowerEstimate f := by
  rw [unitBallLowerEstimate_def, le_add_iff_nonneg_right]
  exact Real.sInf_nonneg (by rintro _ ⟨x, rfl⟩; exact norm_nonneg _)

/-- Pointwise upper bound `γ_f ≤ 1 + ‖f x‖` on the closed Euclidean unit ball. -/
theorem unitBallLowerEstimate_le_one_add_norm
    (f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n))
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    unitBallLowerEstimate f ≤ 1 + ‖f x‖ := by
  rw [unitBallLowerEstimate_def]
  gcongr
  exact csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ ⟨x, rfl⟩

private lemma bddAbove_range_norm_sub_of_continuous
    {f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) :
    BddAbove (Set.range fun x ↦ ‖f x - (x : EuclideanSpace ℝ (Fin n))‖) := by
  have hcomp : IsCompact (Set.univ : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    isCompact_iff_isCompact_univ.mp (isCompact_closedBall 0 1)
  have hcont : Continuous (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ‖f x - (x : EuclideanSpace ℝ (Fin n))‖) :=
    (hf.sub continuous_subtype_val).norm
  simpa [Set.image_univ] using (hcomp.image hcont).bddAbove

/-- Pointwise lower bound `‖f x - x‖ ≤ unitBallMaxDisplacement f` for continuous `f`. -/
theorem le_unitBallMaxDisplacement_of_continuous
    {f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖f x - (x : EuclideanSpace ℝ (Fin n))‖ ≤ unitBallMaxDisplacement f :=
  le_csSup (bddAbove_range_norm_sub_of_continuous hf) ⟨x, rfl⟩

/-- Upper-bound characterization of `EuclideanSpace.unitBallMaxDisplacement` for continuous `f`. -/
theorem unitBallMaxDisplacement_le_iff_of_continuous
    {f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) {c : ℝ} :
    unitBallMaxDisplacement f ≤ c ↔
      ∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖f x - (x : EuclideanSpace ℝ (Fin n))‖ ≤ c := by
  have hne : (Set.range fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ‖f x - (x : EuclideanSpace ℝ (Fin n))‖).Nonempty :=
    ⟨‖f ⟨0, Metric.mem_closedBall_self zero_le_one⟩ - 0‖,
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩, rfl⟩
  rw [unitBallMaxDisplacement_def, csSup_le_iff (bddAbove_range_norm_sub_of_continuous hf) hne]
  exact ⟨fun h x ↦ h _ ⟨x, rfl⟩, by rintro h _ ⟨x, rfl⟩; exact h x⟩

/-- A nonvanishing continuous map on the closed unit ball has strictly positive minimum norm
`0 < sInf (Set.range fun x ↦ ‖f x‖)`. -/
theorem sInf_norm_pos_of_continuous_of_ne_zero
    {f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hne : ∀ x, f x ≠ 0) :
    0 < sInf (Set.range fun x ↦ ‖f x‖) := by
  have hcomp : IsCompact (Set.univ : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    isCompact_iff_isCompact_univ.mp (isCompact_closedBall 0 1)
  have huniv :
      (Set.univ : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).Nonempty :=
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, Set.mem_univ _⟩
  obtain ⟨x₀, _, hx₀⟩ := hcomp.exists_isMinOn huniv hf.norm.continuousOn
  have hpos : 0 < ‖f x₀‖ := norm_pos_iff.mpr (hne x₀)
  have hrange_ne : (Set.range fun x ↦ ‖f x‖).Nonempty := ⟨‖f x₀‖, x₀, rfl⟩
  refine hpos.trans_le (le_csInf hrange_ne ?_)
  rintro _ ⟨x, rfl⟩
  exact hx₀ (Set.mem_univ x)

/-- For a nonvanishing continuous map on the closed unit ball, `1 < unitBallLowerEstimate f`. -/
theorem one_lt_unitBallLowerEstimate_of_continuous_of_ne_zero
    {f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hne : ∀ x, f x ≠ 0) :
    1 < unitBallLowerEstimate f := by
  rw [unitBallLowerEstimate_def, lt_add_iff_pos_right]
  exact sInf_norm_pos_of_continuous_of_ne_zero hf hne

/-- A continuous map on the closed unit ball attains its maximum displacement at some point of the
closed unit ball. -/
theorem exists_eq_unitBallMaxDisplacement_of_continuous
    {f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) :
    ∃ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖f x - (x : EuclideanSpace ℝ (Fin n))‖ = unitBallMaxDisplacement f := by
  have hcomp : IsCompact (Set.univ : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    isCompact_iff_isCompact_univ.mp (isCompact_closedBall 0 1)
  have huniv :
      (Set.univ : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).Nonempty :=
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, Set.mem_univ _⟩
  have hcont : Continuous (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ‖f x - (x : EuclideanSpace ℝ (Fin n))‖) :=
    (hf.sub continuous_subtype_val).norm
  obtain ⟨x₀, _, hx₀⟩ := hcomp.exists_isMaxOn huniv hcont.continuousOn
  refine ⟨x₀, le_antisymm (le_unitBallMaxDisplacement_of_continuous hf x₀) ?_⟩
  exact (unitBallMaxDisplacement_le_iff_of_continuous hf).mpr fun x ↦ hx₀ (Set.mem_univ x)

/-- Bridge from `EuclideanSpace.unitBallMaxDisplacement` to `NormedSpace.maxDisplacement` via
`ENNReal.ofReal` for continuous `f`. -/
theorem ofReal_unitBallMaxDisplacement_eq_maxDisplacement
    {f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) :
    ENNReal.ofReal (unitBallMaxDisplacement f) =
      NormedSpace.maxDisplacement (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) f :=
  NormedSpace.ofReal_sSup_eq_maxDisplacement ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    (isCompact_closedBall 0 1) hf

/-- Bridge from `NormedSpace.maxDisplacement` on the closed unit ball to
`EuclideanSpace.unitBallMaxDisplacement` via `ENNReal.toReal` for continuous `f`. -/
theorem toReal_maxDisplacement_eq_unitBallMaxDisplacement
    {f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) :
    (NormedSpace.maxDisplacement (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) f).toReal =
      unitBallMaxDisplacement f :=
  NormedSpace.toReal_maxDisplacement_eq_sSup ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    (isCompact_closedBall 0 1) hf

end UnitBall

section CompactConvexRadii

/-- The inner-ball radius `r = sup {ρ > 0 | B̄(0, ρ) ⊆ K}` of a subset `K ⊆ ℝⁿ` centered at the
origin. -/
noncomputable def innerBallRadius {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup {ρ : ℝ | 0 < ρ ∧ Metric.closedBall 0 ρ ⊆ K}

/-- The outer norm radius `r₁ = sup {‖x‖ | x ∈ K}` of a subset `K ⊆ ℝⁿ`. -/
noncomputable def outerNormRadius {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup ((fun x ↦ ‖x‖) '' K)

/-- Explicit `sSup` formula for `EuclideanSpace.innerBallRadius`. -/
theorem innerBallRadius_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    innerBallRadius K = sSup {ρ : ℝ | 0 < ρ ∧ Metric.closedBall 0 ρ ⊆ K} :=
  rfl

/-- Explicit `sSup` formula for `EuclideanSpace.outerNormRadius`. -/
theorem outerNormRadius_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    outerNormRadius K = sSup ((fun x ↦ ‖x‖) '' K) :=
  rfl

/-- `EuclideanSpace.innerBallRadius K` is always nonnegative. -/
theorem innerBallRadius_nonneg {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ innerBallRadius K :=
  Real.sSup_nonneg fun _ hρ ↦ hρ.1.le

/-- `EuclideanSpace.outerNormRadius K` is always nonnegative. -/
theorem outerNormRadius_nonneg {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ outerNormRadius K :=
  Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg x)

/-- Every element of a compact set `K ⊆ ℝⁿ` has norm at most `outerNormRadius K`. -/
theorem le_outerNormRadius_of_mem {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) :
    ‖x‖ ≤ outerNormRadius K :=
  le_csSup (hK.image continuous_norm).bddAbove ⟨x, hx, rfl⟩

section NeZero

variable {n : ℕ} [NeZero n]

private lemma exists_unit_vector :
    ∃ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 :=
  ⟨EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1, by simp⟩

private lemma bddAbove_innerBallRadius_set {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) :
    BddAbove {ρ : ℝ | 0 < ρ ∧ Metric.closedBall 0 ρ ⊆ K} := by
  obtain ⟨e, he⟩ := exists_unit_vector (n := n)
  refine ⟨outerNormRadius K, fun ρ hρ ↦ ?_⟩
  have hmem : ρ • e ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ.1.le, he, mul_one]
  have hnorm := le_outerNormRadius_of_mem hK (hρ.2 hmem)
  rwa [norm_smul, Real.norm_of_nonneg hρ.1.le, he, mul_one] at hnorm

/-- Any positive radius `ρ` with `B̄(0, ρ) ⊆ K` is bounded above by `innerBallRadius K` when `K`
is compact in `ℝⁿ` (`n ≥ 1`). -/
theorem le_innerBallRadius_of_closedBall_subset {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ) (hsub : Metric.closedBall 0 ρ ⊆ K) :
    ρ ≤ innerBallRadius K :=
  le_csSup (bddAbove_innerBallRadius_set hK) ⟨hρ, hsub⟩

/-- If `K ⊆ ℝⁿ` (`n ≥ 1`) is compact and `0 ∈ interior K`, then `0 < innerBallRadius K`. -/
theorem innerBallRadius_pos {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (h0 : 0 ∈ interior K) :
    0 < innerBallRadius K := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h0)
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (ε / 2) ⊆ K :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans (hball.trans interior_subset)
  exact (half_pos hε).trans_le (le_innerBallRadius_of_closedBall_subset hK (half_pos hε) hsub)

/-- If `K ⊆ ℝⁿ` (`n ≥ 1`) is compact and `0 ∈ interior K`, the closed ball of radius
`innerBallRadius K` around `0` is contained in `K`. -/
theorem closedBall_innerBallRadius_subset {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (h0 : 0 ∈ interior K) :
    Metric.closedBall 0 (innerBallRadius K) ⊆ K := by
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  have hr_pos : 0 < innerBallRadius K := innerBallRadius_pos hK h0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h0)
  have hS_ne : {ρ : ℝ | 0 < ρ ∧ Metric.closedBall 0 ρ ⊆ K}.Nonempty :=
    ⟨ε / 2, half_pos hε,
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans (hball.trans interior_subset)⟩
  have hseq_mem : ∀ k : ℕ, (((k : ℝ) / ((k : ℝ) + 1)) • x) ∈ K := fun k ↦ by
    set t : ℝ := (k : ℝ) / ((k : ℝ) + 1)
    have ht_nonneg : 0 ≤ t := div_nonneg (Nat.cast_nonneg k) (by positivity)
    have ht_lt_one : t < 1 := (div_lt_one (by positivity)).mpr (lt_add_one (k : ℝ))
    have htr_lt : t * innerBallRadius K < innerBallRadius K :=
      mul_lt_of_lt_one_left hr_pos ht_lt_one
    obtain ⟨ρ, hρ, hlt⟩ := (lt_csSup_iff (bddAbove_innerBallRadius_set hK) hS_ne).mp htr_lt
    apply hρ.2
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht_nonneg]
    exact (mul_le_mul_of_nonneg_left hx ht_nonneg).trans hlt.le
  have htend : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) / ((k : ℝ) + 1)) • x)
      Filter.atTop (nhds x) := by
    have hdiv : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ 1 - (1 : ℝ) / ((k : ℝ) + 1))
          Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at h1
      refine h1.congr fun k ↦ ?_
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk]
      ring
    simpa [one_smul] using hdiv.smul_const x
  exact hK.isClosed.mem_of_tendsto htend (Filter.Eventually.of_forall hseq_mem)

/-- For a compact set `K ⊆ ℝⁿ` (`n ≥ 1`) with `0 ∈ interior K`, the inner-ball radius does not
exceed the outer norm radius. -/
theorem innerBallRadius_le_outerNormRadius {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (h0 : 0 ∈ interior K) :
    innerBallRadius K ≤ outerNormRadius K := by
  obtain ⟨e, he⟩ := exists_unit_vector (n := n)
  have hr_nonneg : 0 ≤ innerBallRadius K := innerBallRadius_nonneg K
  have hmem : innerBallRadius K • e ∈ K := by
    apply closedBall_innerBallRadius_subset hK h0
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_nonneg, he, mul_one]
  have hle := le_outerNormRadius_of_mem hK hmem
  rwa [norm_smul, Real.norm_of_nonneg hr_nonneg, he, mul_one] at hle

/-- If `K ⊆ ℝⁿ` (`n ≥ 1`) is compact with `0 ∈ interior K`, there exists a boundary point
`x' ∈ frontier K` attaining the minimum Euclidean norm on `frontier K`, and its norm equals
`innerBallRadius K`. -/
theorem exists_mem_frontier_norm_eq_innerBallRadius {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (h0 : 0 ∈ interior K) :
    ∃ x' ∈ frontier K, ‖x'‖ = innerBallRadius K ∧ ∀ x ∈ frontier K, ‖x'‖ ≤ ‖x‖ := by
  obtain ⟨e, he⟩ := exists_unit_vector (n := n)
  have hK_ne : K.Nonempty := ⟨0, interior_subset h0⟩
  have hK_ne_univ : K ≠ Set.univ := by
    intro huniv
    have hmem : (outerNormRadius K + 1) • e ∈ K := huniv ▸ Set.mem_univ _
    have hle := le_outerNormRadius_of_mem hK hmem
    rw [norm_smul, Real.norm_of_nonneg (by linarith [outerNormRadius_nonneg K]), he,
      mul_one] at hle
    linarith
  have hfr_ne : (frontier K).Nonempty := nonempty_frontier_iff.mpr ⟨hK_ne, hK_ne_univ⟩
  have hfr_comp : IsCompact (frontier K) :=
    hK.of_isClosed_subset isClosed_frontier (frontier_subset_iff_isClosed.mpr hK.isClosed)
  obtain ⟨x', hx'_fr, hx'_min⟩ := hfr_comp.exists_isMinOn hfr_ne continuous_norm.continuousOn
  have hr_le : innerBallRadius K ≤ ‖x'‖ := by
    by_contra hlt
    push Not at hlt
    have hx'_ball : x' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (innerBallRadius K) := by
      rwa [mem_ball_zero_iff]
    have hball_int : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (innerBallRadius K) ⊆
        interior K :=
      interior_maximal
        (Metric.ball_subset_closedBall.trans (closedBall_innerBallRadius_subset hK h0))
        Metric.isOpen_ball
    exact hx'_fr.2 (hball_int hx'_ball)
  refine ⟨x', hx'_fr, le_antisymm ?_ hr_le, fun x hx ↦ hx'_min hx⟩
  have hx'_pos : 0 < ‖x'‖ := (innerBallRadius_pos hK h0).trans_le hr_le
  refine le_innerBallRadius_of_closedBall_subset hK hx'_pos fun y hy ↦ ?_
  by_contra hyK
  rw [mem_closedBall_zero_iff] at hy
  let S : Set ℝ := {t : ℝ | t ∈ Set.Icc 0 1 ∧ t • y ∈ K}
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (hK.isClosed.preimage (continuous_id.smul continuous_const))
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed fun _ ht ↦ ht.1
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using interior_subset h0⟩
  have ht₀_mem : sSup S ∈ S := hS_comp.sSup_mem hS_ne
  have ht₀_lt_one : sSup S < 1 :=
    ht₀_mem.1.2.lt_of_ne fun h1 ↦ hyK (by simpa [h1] using ht₀_mem.2)
  have hz_cl : sSup S • y ∈ closure K := subset_closure ht₀_mem.2
  have hz_not_int : sSup S • y ∉ interior K := by
    intro hz_int
    have hcont_ray : Continuous (fun t : ℝ ↦ t • y) := continuous_id.smul continuous_const
    obtain ⟨δ, hδ, hδ_sub⟩ :=
      Metric.mem_nhds_iff.mp ((isOpen_interior.preimage hcont_ray).mem_nhds hz_int)
    set t₁ : ℝ := min 1 (sSup S + δ / 2)
    have ht₁_gt : sSup S < t₁ := lt_min ht₀_lt_one (by linarith)
    have ht₁_S : t₁ ∈ S := by
      refine ⟨⟨ht₀_mem.1.1.trans ht₁_gt.le, min_le_left _ _⟩, interior_subset (hδ_sub ?_)⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₁_gt.le)]
      have hle : t₁ - sSup S ≤ δ / 2 := sub_le_iff_le_add'.mpr (min_le_right _ _)
      linarith
    exact ht₁_gt.not_ge (le_csSup hS_comp.bddAbove ht₁_S)
  have hz_fr : sSup S • y ∈ frontier K := ⟨hz_cl, hz_not_int⟩
  have hz_norm : ‖x'‖ ≤ ‖sSup S • y‖ := hx'_min hz_fr
  rw [norm_smul, Real.norm_of_nonneg ht₀_mem.1.1] at hz_norm
  have hlt_norm : sSup S * ‖y‖ < ‖x'‖ := calc
    sSup S * ‖y‖ ≤ sSup S * ‖x'‖ := mul_le_mul_of_nonneg_left hy ht₀_mem.1.1
    _ < 1 * ‖x'‖ := mul_lt_mul_of_pos_right ht₀_lt_one hx'_pos
    _ = ‖x'‖ := one_mul _
  exact hlt_norm.not_ge hz_norm

end NeZero

/-- If `K ⊆ ℝⁿ` is convex with `0 ∈ interior K`, `x' ∈ frontier K`, and `1 < c`, then `c • x' ∉ K`.
-/
theorem smul_notMem_of_mem_frontier {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ K) (h0 : 0 ∈ interior K) {x' : EuclideanSpace ℝ (Fin n)}
    (hx' : x' ∈ frontier K) {c : ℝ} (hc : 1 < c) :
    c • x' ∉ K := by
  intro hcK
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hinv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
  have hsub_pos : 0 < 1 - c⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hc)
  have hx'_int : c⁻¹ • (c • x') + (1 - c⁻¹) • (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K :=
    hconv.combo_self_interior_mem_interior hcK h0 hinv_pos.le hsub_pos (add_sub_cancel c⁻¹ 1)
  rw [smul_zero, add_zero, inv_smul_smul₀ hc_pos.ne'] at hx'_int
  exact hx'.2 hx'_int

end CompactConvexRadii

section SeminormEquivalence

/-- Every seminorm `p` on `EuclideanSpace ℝ (Fin n)` is Lipschitz with constant
`∑ i : Fin n, Real.toNNReal (p (EuclideanSpace.basisFun (Fin n) ℝ i))`. -/
theorem lipschitzWith_seminorm {n : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    LipschitzWith (∑ i : Fin n, Real.toNNReal (p (EuclideanSpace.basisFun (Fin n) ℝ i))) p := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  have hsub : |p x - p y| ≤ p (x - y) := abs_sub_map_le_sub p x y
  refine hsub.trans ?_
  set z := x - y
  have hz_exp : ∑ i : Fin n, z i • EuclideanSpace.basisFun (Fin n) ℝ i = z := by
    simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z
  calc
    p z = p (∑ i : Fin n, z i • EuclideanSpace.basisFun (Fin n) ℝ i) := by rw [hz_exp]
    _ ≤ ∑ i : Fin n, p (z i • EuclideanSpace.basisFun (Fin n) ℝ i) :=
      Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
    _ = ∑ i : Fin n, ‖z i‖ * p (EuclideanSpace.basisFun (Fin n) ℝ i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul_eq_mul]
    _ ≤ ∑ i : Fin n, ‖z‖ * p (EuclideanSpace.basisFun (Fin n) ℝ i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le z i) (apply_nonneg p _)
    _ = (∑ i : Fin n, p (EuclideanSpace.basisFun (Fin n) ℝ i)) * ‖z‖ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ = ↑(∑ i : Fin n, Real.toNNReal (p (EuclideanSpace.basisFun (Fin n) ℝ i))) * ‖z‖ := by
      congr 1
      rw [NNReal.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ (Real.coe_toNNReal _ (apply_nonneg p _)).symm

/-- Every seminorm on `EuclideanSpace ℝ (Fin n)` is continuous. -/
@[scoped fun_prop]
theorem continuous_seminorm {n : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    Continuous p :=
  (lipschitzWith_seminorm p).continuous

/-- The sharp lower norm-equivalence constant `θ₁* = inf {1 / p x | ‖x‖ = 1}` comparing a
seminorm `p` on `ℝⁿ` with the Euclidean norm. -/
noncomputable def normEquivLower {n : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf ((fun x ↦ 1 / p x) '' Metric.sphere 0 1)

/-- The sharp upper norm-equivalence constant `θ₂* = sup {1 / p x | ‖x‖ = 1}` comparing a
seminorm `p` on `ℝⁿ` with the Euclidean norm. -/
noncomputable def normEquivUpper {n : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup ((fun x ↦ 1 / p x) '' Metric.sphere 0 1)

/-- Explicit `sInf` formula for `EuclideanSpace.normEquivLower`. -/
theorem normEquivLower_def {n : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    normEquivLower p = sInf ((fun x ↦ 1 / p x) '' Metric.sphere 0 1) :=
  rfl

/-- Explicit `sSup` formula for `EuclideanSpace.normEquivUpper`. -/
theorem normEquivUpper_def {n : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    normEquivUpper p = sSup ((fun x ↦ 1 / p x) '' Metric.sphere 0 1) :=
  rfl

section DefiniteSeminorm

private lemma seminorm_pos_of_mem_sphere {n : ℕ} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (hp : ∀ x, p x = 0 → x = 0) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < p x := by
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hx
    exact zero_ne_one hx
  exact (apply_nonneg p x).lt_of_ne' (mt (hp x) hx_ne)

private lemma isCompact_inv_seminorm_image_sphere {n : ℕ}
    {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} (hp : ∀ x, p x = 0 → x = 0) :
    IsCompact ((fun x ↦ 1 / p x) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  refine (isCompact_sphere 0 1).image_of_continuousOn ?_
  exact continuousOn_const.div (continuous_seminorm p).continuousOn fun x hx ↦
    (seminorm_pos_of_mem_sphere hp hx).ne'

/-- Pointwise lower bound `normEquivLower p ≤ 1 / p x` on the Euclidean unit sphere. -/
theorem normEquivLower_le_one_div_of_mem_sphere {n : ℕ}
    {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} (hp : ∀ x, p x = 0 → x = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    normEquivLower p ≤ 1 / p x :=
  csInf_le (isCompact_inv_seminorm_image_sphere hp).bddBelow ⟨x, hx, rfl⟩

/-- Pointwise upper bound `1 / p x ≤ normEquivUpper p` on the Euclidean unit sphere. -/
theorem one_div_le_normEquivUpper_of_mem_sphere {n : ℕ}
    {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} (hp : ∀ x, p x = 0 → x = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    1 / p x ≤ normEquivUpper p :=
  le_csSup (isCompact_inv_seminorm_image_sphere hp).bddAbove ⟨x, hx, rfl⟩

/-- Lower norm-equivalence bound `normEquivLower p * p x ≤ ‖x‖` for all `x ∈ ℝⁿ`. -/
theorem normEquivLower_mul_le_norm {n : ℕ} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (hp : ∀ x, p x = 0 → x = 0) (x : EuclideanSpace ℝ (Fin n)) :
    normEquivLower p * p x ≤ ‖x‖ := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
    have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hnorm_pos.ne']
    have hpu_pos : 0 < p u := seminorm_pos_of_mem_sphere hp hu
    have hle := (le_div_iff₀ hpu_pos).mp (normEquivLower_le_one_div_of_mem_sphere hp hu)
    have hpu_eq : p u = ‖x‖⁻¹ * p x := by
      simp [u, map_smul_eq_mul]
    rw [hpu_eq, ← mul_assoc, mul_comm (normEquivLower p) ‖x‖⁻¹, mul_assoc,
      inv_mul_le_iff₀ hnorm_pos, mul_one] at hle
    exact hle

/-- Upper norm-equivalence bound `‖x‖ ≤ normEquivUpper p * p x` for all `x ∈ ℝⁿ`. -/
theorem norm_le_normEquivUpper_mul {n : ℕ} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (hp : ∀ x, p x = 0 → x = 0) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ normEquivUpper p * p x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
    have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hnorm_pos.ne']
    have hpu_pos : 0 < p u := seminorm_pos_of_mem_sphere hp hu
    have hle := (div_le_iff₀ hpu_pos).mp (one_div_le_normEquivUpper_of_mem_sphere hp hu)
    have hpu_eq : p u = ‖x‖⁻¹ * p x := by
      simp [u, map_smul_eq_mul]
    rw [hpu_eq, ← mul_assoc, mul_comm (normEquivUpper p) ‖x‖⁻¹, mul_assoc,
      le_inv_mul_iff₀ hnorm_pos, mul_one] at hle
    exact hle

variable {n : ℕ} [NeZero n] {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}

private lemma nonempty_inv_seminorm_image_sphere (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    ((fun x ↦ 1 / p x) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty := by
  refine ⟨1 / p (EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1),
    EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1, ?_, rfl⟩
  simp

/-- Attainment of `EuclideanSpace.normEquivLower` on the Euclidean unit sphere. -/
theorem exists_mem_sphere_eq_normEquivLower (hp : ∀ x, p x = 0 → x = 0) :
    ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, 1 / p x = normEquivLower p :=
  (isCompact_inv_seminorm_image_sphere hp).sInf_mem (nonempty_inv_seminorm_image_sphere p)

/-- Attainment of `EuclideanSpace.normEquivUpper` on the Euclidean unit sphere. -/
theorem exists_mem_sphere_eq_normEquivUpper (hp : ∀ x, p x = 0 → x = 0) :
    ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, 1 / p x = normEquivUpper p :=
  (isCompact_inv_seminorm_image_sphere hp).sSup_mem (nonempty_inv_seminorm_image_sphere p)

/-- For a definite seminorm `p` on `ℝⁿ` (`n ≥ 1`), `0 < normEquivLower p`. -/
theorem normEquivLower_pos (hp : ∀ x, p x = 0 → x = 0) : 0 < normEquivLower p := by
  obtain ⟨x, hx, hx_eq⟩ := exists_mem_sphere_eq_normEquivLower hp
  rw [← hx_eq]
  exact one_div_pos.mpr (seminorm_pos_of_mem_sphere hp hx)

/-- For a definite seminorm `p` on `ℝⁿ` (`n ≥ 1`), `normEquivLower p ≤ normEquivUpper p`. -/
theorem normEquivLower_le_normEquivUpper (hp : ∀ x, p x = 0 → x = 0) :
    normEquivLower p ≤ normEquivUpper p :=
  csInf_le_csSup (nonempty_inv_seminorm_image_sphere p)
    (isCompact_inv_seminorm_image_sphere hp).bddBelow
    (isCompact_inv_seminorm_image_sphere hp).bddAbove

/-- For a definite seminorm `p` on `ℝⁿ` (`n ≥ 1`), `0 < normEquivUpper p`. -/
theorem normEquivUpper_pos (hp : ∀ x, p x = 0 → x = 0) : 0 < normEquivUpper p :=
  (normEquivLower_pos hp).trans_le (normEquivLower_le_normEquivUpper hp)

/-- Exact characterization of all constant pairs `(θ₁, θ₂)` satisfying
`∀ x, θ₁ * p x ≤ ‖x‖ ∧ ‖x‖ ≤ θ₂ * p x` in terms of `normEquivLower p` and `normEquivUpper p`. -/
theorem forall_seminorm_bounds_iff (hp : ∀ x, p x = 0 → x = 0) {θ₁ θ₂ : ℝ} :
    (∀ x, θ₁ * p x ≤ ‖x‖ ∧ ‖x‖ ≤ θ₂ * p x) ↔
      θ₁ ≤ normEquivLower p ∧ normEquivUpper p ≤ θ₂ := by
  constructor
  · intro h
    obtain ⟨x₁, hx₁, hx₁_eq⟩ := exists_mem_sphere_eq_normEquivLower hp
    obtain ⟨x₂, hx₂, hx₂_eq⟩ := exists_mem_sphere_eq_normEquivUpper hp
    have hx₁_norm : ‖x₁‖ = 1 := mem_sphere_zero_iff_norm.mp hx₁
    have hx₂_norm : ‖x₂‖ = 1 := mem_sphere_zero_iff_norm.mp hx₂
    have hpx₁ : 0 < p x₁ := seminorm_pos_of_mem_sphere hp hx₁
    have hpx₂ : 0 < p x₂ := seminorm_pos_of_mem_sphere hp hx₂
    refine ⟨?_, ?_⟩
    · rw [← hx₁_eq, le_div_iff₀ hpx₁]
      simpa [hx₁_norm] using (h x₁).1
    · rw [← hx₂_eq, div_le_iff₀ hpx₂]
      simpa [hx₂_norm] using (h x₂).2
  · rintro ⟨h₁, h₂⟩ x
    refine ⟨?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right h₁ (apply_nonneg p x)).trans
        (normEquivLower_mul_le_norm hp x)
    · exact (norm_le_normEquivUpper_mul hp x).trans
        (mul_le_mul_of_nonneg_right h₂ (apply_nonneg p x))

end DefiniteSeminorm

end SeminormEquivalence

end EuclideanSpace

end Papers.arxiv_2502_00746
