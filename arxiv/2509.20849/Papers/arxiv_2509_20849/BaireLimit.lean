module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oleksandr V. Maslyuchenko, Ziemowit M. Wójcicki, "Classification of Lipschitz derivatives in terms
of semicontinuity and the Baire limit functions", arXiv:2509.20849 (v1),
https://arxiv.org/abs/2509.20849v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.Convex.LocalConvexity
public import PaperLib.Topology.Semicontinuity.Envelope
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Baire Limit Functions and Locally Convex Subsets

Upper and lower Baire limit functions on topological spaces valued in a complete linear order,
together with characterizations and examples of locally convex subsets
(`Convex.IsLocallyConvexSet`) of real normed spaces.

## Main declarations

* `Papers.arxiv_2509_20849.upperBaire`, `Papers.arxiv_2509_20849.lowerBaire`: upper and lower
  Baire limit functions `f^∨(x) = ⨅ U ∈ 𝓝 x, ⨆ u ∈ U, f u` and
  `f^∧(x) = ⨆ U ∈ 𝓝 x, ⨅ u ∈ U, f u`.
* `Papers.arxiv_2509_20849.upperSemicontinuous_upperBaire`,
  `Papers.arxiv_2509_20849.lowerSemicontinuous_lowerBaire`: semicontinuity of `upperBaire f`
  and `lowerBaire f`.
* `Papers.arxiv_2509_20849.le_upperBaire`, `Papers.arxiv_2509_20849.lowerBaire_le`,
  `Papers.arxiv_2509_20849.upperBaire_mono`, `Papers.arxiv_2509_20849.lowerBaire_mono`,
  `Papers.arxiv_2509_20849.upperBaire_le_of_upperSemicontinuous`,
  `Papers.arxiv_2509_20849.le_lowerBaire_of_lowerSemicontinuous`,
  `Papers.arxiv_2509_20849.upperBaire_eq_self_iff`,
  `Papers.arxiv_2509_20849.lowerBaire_eq_self_iff`,
  `Papers.arxiv_2509_20849.isLeast_upperBaire`,
  `Papers.arxiv_2509_20849.isGreatest_lowerBaire`,
  `Papers.arxiv_2509_20849.upperBaire_lt_iff`,
  `Papers.arxiv_2509_20849.exists_nhds_forall_lt_of_upperBaire_lt`,
  `Papers.arxiv_2509_20849.upperBaire_eq_limsup_nhds`,
  `Papers.arxiv_2509_20849.lowerBaire_eq_liminf_nhds`,
  `Papers.arxiv_2509_20849.upperBaire_coe_ennreal`,
  `Papers.arxiv_2509_20849.lowerBaire_coe_ennreal`.
* `Papers.arxiv_2509_20849.isLocallyConvexSet_iff_nhdsWithin`,
  `Papers.arxiv_2509_20849.isLocallyConvexSet_iff_subtype`,
  `Papers.arxiv_2509_20849.isLocallyConvexSet_of_convex`,
  `Papers.arxiv_2509_20849.isLocallyConvexSet_of_isOpen`: neighborhood-basis and subtype
  characterizations and basic criteria for canonical `Convex.IsLocallyConvexSet`, with positive
  and negative witnesses `Papers.arxiv_2509_20849.isLocallyConvexSet_Ico_union_Ioc` and
  `Papers.arxiv_2509_20849.not_isLocallyConvexSet_zero_union_inv_nat`.

## Source correspondence

* Source preprint: Maslyuchenko–Wójcicki, `arXiv:2509.20849v1`, Section 7
  ("Baire limit functions of Lipschitz derivatives"):
  - Definition and semicontinuity of `f^∨` and `f^∧`: `Papers.arxiv_2509_20849.upperBaire`,
    `Papers.arxiv_2509_20849.lowerBaire`,
    `Papers.arxiv_2509_20849.upperSemicontinuous_upperBaire`,
    `Papers.arxiv_2509_20849.lowerSemicontinuous_lowerBaire`.
  - Definition and basic examples of locally convex subsets: `Convex.IsLocallyConvexSet`,
    `Papers.arxiv_2509_20849.isLocallyConvexSet_iff_nhdsWithin`,
    `Papers.arxiv_2509_20849.isLocallyConvexSet_of_convex`,
    `Papers.arxiv_2509_20849.isLocallyConvexSet_of_isOpen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_20849

open Filter Set Topology
open scoped ENNReal

section BaireLimit

variable {X β : Type*} [TopologicalSpace X] [CompleteLinearOrder β]

/-- The upper Baire limit function `f^∨(x) = ⨅ U ∈ 𝓝 x, ⨆ u ∈ U, f u` of `f : X → β`. -/
noncomputable def upperBaire (f : X → β) (x : X) : β :=
  ⨅ U ∈ 𝓝 x, ⨆ u ∈ U, f u

/-- The lower Baire limit function `f^∧(x) = ⨆ U ∈ 𝓝 x, ⨅ u ∈ U, f u` of `f : X → β`. -/
noncomputable def lowerBaire (f : X → β) (x : X) : β :=
  ⨆ U ∈ 𝓝 x, ⨅ u ∈ U, f u

/-- Definitional equality for `upperBaire`. -/
theorem upperBaire_def (f : X → β) :
    upperBaire f = fun x ↦ ⨅ U ∈ 𝓝 x, ⨆ u ∈ U, f u := by
  unfold upperBaire
  rfl

/-- Definitional equality for `lowerBaire`. -/
theorem lowerBaire_def (f : X → β) :
    lowerBaire f = fun x ↦ ⨆ U ∈ 𝓝 x, ⨅ u ∈ U, f u := by
  unfold lowerBaire
  rfl

@[simp, grind =]
theorem upperBaire_apply (f : X → β) (x : X) :
    upperBaire f x = ⨅ U ∈ 𝓝 x, ⨆ u ∈ U, f u := by
  unfold upperBaire
  rfl

@[simp, grind =]
theorem lowerBaire_apply (f : X → β) (x : X) :
    lowerBaire f x = ⨆ U ∈ 𝓝 x, ⨅ u ∈ U, f u := by
  unfold lowerBaire
  rfl

/-- The upper Baire limit function `upperBaire f` is upper semicontinuous. -/
theorem upperSemicontinuous_upperBaire (f : X → β) :
    UpperSemicontinuous (upperBaire f) :=
  upperSemicontinuous_iInf_nhds (fun U ↦ ⨆ u ∈ U, f u)

/-- The lower Baire limit function `lowerBaire f` is lower semicontinuous. -/
theorem lowerSemicontinuous_lowerBaire (f : X → β) :
    LowerSemicontinuous (lowerBaire f) :=
  TauCeti.lowerSemicontinuous_iSup_nhds (fun U ↦ ⨅ u ∈ U, f u)

/-- Pointwise inequality `f x ≤ upperBaire f x`. -/
theorem le_upperBaire (f : X → β) (x : X) : f x ≤ upperBaire f x :=
  le_iInf_iSup_nhds f x

/-- Pointwise inequality `lowerBaire f x ≤ f x`. -/
theorem lowerBaire_le (f : X → β) (x : X) : lowerBaire f x ≤ f x :=
  iSup_iInf_nhds_le f x

/-- Monotonicity of `upperBaire`: if `f ≤ g`, then `upperBaire f ≤ upperBaire g`. -/
theorem upperBaire_mono {f g : X → β} (h : f ≤ g) :
    upperBaire f ≤ upperBaire g := fun _ ↦
  iInf₂_mono fun _ _ ↦ iSup₂_mono fun u _ ↦ h u

/-- Monotonicity of `lowerBaire`: if `f ≤ g`, then `lowerBaire f ≤ lowerBaire g`. -/
theorem lowerBaire_mono {f g : X → β} (h : f ≤ g) :
    lowerBaire f ≤ lowerBaire g := fun _ ↦
  iSup₂_mono fun _ _ ↦ iInf₂_mono fun u _ ↦ h u

/-- If `f ≤ g` and `g` is upper semicontinuous, then `upperBaire f ≤ g`. -/
theorem upperBaire_le_of_upperSemicontinuous {f g : X → β}
    (hg : UpperSemicontinuous g) (hfg : f ≤ g) : upperBaire f ≤ g :=
  iInf_iSup_nhds_le_of_upperSemicontinuous hg hfg

/-- If `g ≤ f` and `g` is lower semicontinuous, then `g ≤ lowerBaire f`. -/
theorem le_lowerBaire_of_lowerSemicontinuous {f g : X → β}
    (hg : LowerSemicontinuous g) (hgf : g ≤ f) : g ≤ lowerBaire f :=
  le_iSup_iInf_nhds_of_lowerSemicontinuous hg hgf

/-- An upper semicontinuous function coincides with its upper Baire limit function. -/
theorem upperBaire_eq_self_of_upperSemicontinuous {f : X → β}
    (hf : UpperSemicontinuous f) : upperBaire f = f :=
  le_antisymm (upperBaire_le_of_upperSemicontinuous hf le_rfl) (le_upperBaire f)

/-- A lower semicontinuous function coincides with its lower Baire limit function. -/
theorem lowerBaire_eq_self_of_lowerSemicontinuous {f : X → β}
    (hf : LowerSemicontinuous f) : lowerBaire f = f :=
  le_antisymm (lowerBaire_le f) (le_lowerBaire_of_lowerSemicontinuous hf le_rfl)

/-- A function equals its upper Baire limit function if and only if it is upper semicontinuous. -/
theorem upperBaire_eq_self_iff {f : X → β} :
    upperBaire f = f ↔ UpperSemicontinuous f :=
  ⟨fun h ↦ h ▸ upperSemicontinuous_upperBaire f, upperBaire_eq_self_of_upperSemicontinuous⟩

/-- A function equals its lower Baire limit function if and only if it is lower semicontinuous. -/
theorem lowerBaire_eq_self_iff {f : X → β} :
    lowerBaire f = f ↔ LowerSemicontinuous f :=
  ⟨fun h ↦ h ▸ lowerSemicontinuous_lowerBaire f, lowerBaire_eq_self_of_lowerSemicontinuous⟩

/-- `upperBaire f` is the least upper semicontinuous majorant of `f`. -/
theorem isLeast_upperBaire (f : X → β) :
    IsLeast {g : X → β | UpperSemicontinuous g ∧ f ≤ g} (upperBaire f) :=
  isLeast_iInf_iSup_nhds f

/-- `lowerBaire f` is the greatest lower semicontinuous minorant of `f`. -/
theorem isGreatest_lowerBaire (f : X → β) :
    IsGreatest {g : X → β | LowerSemicontinuous g ∧ g ≤ f} (lowerBaire f) :=
  isGreatest_iSup_iInf_nhds f

/-- Strict upper bound characterization for `upperBaire f x`. -/
theorem upperBaire_lt_iff {f : X → β} {x : X} {c : β} :
    upperBaire f x < c ↔ ∃ U ∈ 𝓝 x, ⨆ u ∈ U, f u < c := by
  simp only [upperBaire_apply, iInf_lt_iff, exists_prop]

/-- If `upperBaire f x < c`, then `f` is strictly bounded above by `c` on a neighborhood of `x`. -/
theorem exists_nhds_forall_lt_of_upperBaire_lt {f : X → β} {x : X} {c : β}
    (h : upperBaire f x < c) : ∃ U ∈ 𝓝 x, ∀ u ∈ U, f u < c := by
  obtain ⟨U, hU, hlt⟩ := upperBaire_lt_iff.mp h
  exact ⟨U, hU, fun u hu ↦ (le_iSup₂ (f := fun u (_ : u ∈ U) ↦ f u) u hu).trans_lt hlt⟩

/-- `upperBaire f x` equals the filter limit superior of `f` along `𝓝 x`. -/
theorem upperBaire_eq_limsup_nhds (f : X → β) (x : X) :
    upperBaire f x = limsup f (𝓝 x) :=
  (Filter.limsup_eq_iInf_iSup (f := 𝓝 x) (u := f)).symm

/-- `lowerBaire f x` equals the filter limit inferior of `f` along `𝓝 x`. -/
theorem lowerBaire_eq_liminf_nhds (f : X → β) (x : X) :
    lowerBaire f x = liminf f (𝓝 x) :=
  (Filter.liminf_eq_iSup_iInf (f := 𝓝 x) (u := f)).symm

end BaireLimit

section BaireLimitENNReal

variable {X : Type*} [TopologicalSpace X]

/-- Coercing an `ℝ≥0∞`-valued function to `EReal` commutes with `upperBaire`. -/
theorem upperBaire_coe_ennreal (f : X → ℝ≥0∞) (x : X) :
    upperBaire (fun u ↦ (f u : EReal)) x = ((upperBaire f x : ℝ≥0∞) : EReal) := by
  rw [upperBaire_eq_limsup_nhds, upperBaire_eq_limsup_nhds]
  exact (Monotone.map_limsup_of_continuousAt (F := 𝓝 x) EReal.coe_ennreal_strictMono.monotone f
    continuous_coe_ennreal_ereal.continuousAt).symm

/-- Coercing an `ℝ≥0∞`-valued function to `EReal` commutes with `lowerBaire`. -/
theorem lowerBaire_coe_ennreal (f : X → ℝ≥0∞) (x : X) :
    lowerBaire (fun u ↦ (f u : EReal)) x = ((lowerBaire f x : ℝ≥0∞) : EReal) := by
  rw [lowerBaire_eq_liminf_nhds, lowerBaire_eq_liminf_nhds]
  exact (Monotone.map_liminf_of_continuousAt (F := 𝓝 x) EReal.coe_ennreal_strictMono.monotone f
    continuous_coe_ennreal_ereal.continuousAt).symm

end BaireLimitENNReal

section LocallyConvexSet

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Neighborhood-basis characterization of `Convex.IsLocallyConvexSet`: a subset `D` of a real
normed space is locally convex if and only if every point `x ∈ D` admits a neighborhood basis in
`D` consisting of convex subsets of `D`. -/
theorem isLocallyConvexSet_iff_nhdsWithin {D : Set X} :
    Convex.IsLocallyConvexSet D ↔
      ∀ x ∈ D, ∀ U ∈ 𝓝[D] x, ∃ V, V ⊆ D ∧ V ∈ 𝓝[D] x ∧ Convex ℝ V ∧ V ⊆ U := by
  rw [Convex.isLocallyConvexSet_iff]
  constructor
  · intro hD x hx U hU
    obtain ⟨ε, hε, hconv⟩ := hD x hx
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let r := min ε δ
    have hr : 0 < r := lt_min hε hδ
    have heq : Metric.ball x r ∩ D = Metric.ball x r ∩ (Metric.ball x ε ∩ D) := by
      rw [← inter_assoc, inter_eq_left.mpr (Metric.ball_subset_ball (min_le_left _ _))]
    refine ⟨Metric.ball x r ∩ D, inter_subset_right, ?_, heq ▸ (convex_ball x r).inter hconv, ?_⟩
    · exact Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr)) self_mem_nhdsWithin
    · exact (inter_subset_inter_left D (Metric.ball_subset_ball (min_le_right _ _))).trans hsub
  · intro hD x hx
    obtain ⟨V, hVD, hV_nhds, hV_conv, _⟩ := hD x hx univ Filter.univ_mem
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hV_nhds
    have heq : Metric.ball x ε ∩ D = Metric.ball x ε ∩ V :=
      Subset.antisymm (subset_inter inter_subset_left hsub) (inter_subset_inter_right _ hVD)
    exact ⟨ε, hε, heq ▸ (convex_ball x ε).inter hV_conv⟩

/-- Subtype-neighborhood characterization of `Convex.IsLocallyConvexSet`: every point `x : D` and
every neighborhood `U ∈ 𝓝 x` in the subtype topology contains a neighborhood `V ∈ 𝓝 x` whose image
in `X` is convex. -/
theorem isLocallyConvexSet_iff_subtype {D : Set X} :
    Convex.IsLocallyConvexSet D ↔
      ∀ x : D, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, Convex ℝ ((Subtype.val : D → X) '' V) ∧ V ⊆ U := by
  rw [isLocallyConvexSet_iff_nhdsWithin]
  constructor
  · intro hD x U hU
    rw [nhds_subtype_eq_comap] at hU
    obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.mp hU
    obtain ⟨V, hVD, hV_nhds, hV_conv, hVW⟩ := hD x.1 x.2 W (nhdsWithin_le_nhds hW)
    refine ⟨(Subtype.val : D → X) ⁻¹' V, ?_, ?_, ?_⟩
    · rw [← map_nhds_subtype_val] at hV_nhds
      exact hV_nhds
    · rwa [Subtype.image_preimage_coe, inter_eq_right.mpr hVD]
    · exact (preimage_mono hVW).trans hWU
  · intro hD x hx U hU
    have hmap : Filter.map (Subtype.val : D → X) (𝓝 (⟨x, hx⟩ : D)) = 𝓝[D] x :=
      map_nhds_subtype_val (⟨x, hx⟩ : D)
    have hU' : (Subtype.val : D → X) ⁻¹' U ∈ 𝓝 (⟨x, hx⟩ : D) := by
      rw [← hmap] at hU
      exact hU
    obtain ⟨V, hV_nhds, hV_conv, hVU⟩ := hD ⟨x, hx⟩ _ hU'
    refine ⟨(Subtype.val : D → X) '' V, Subtype.coe_image_subset D V, ?_, hV_conv, ?_⟩
    · rw [← hmap]
      exact Filter.image_mem_map hV_nhds
    · exact image_subset_iff.mpr hVU

/-- Every convex subset of a real normed space is locally convex (`Convex.IsLocallyConvexSet`). -/
theorem isLocallyConvexSet_of_convex {D : Set X} (hD : Convex ℝ D) :
    Convex.IsLocallyConvexSet D :=
  hD.isLocallyConvexSet

/-- Every open subset of a real normed space is locally convex (`Convex.IsLocallyConvexSet`). -/
theorem isLocallyConvexSet_of_isOpen {D : Set X} (hD : IsOpen D) :
    Convex.IsLocallyConvexSet D := by
  rw [Convex.isLocallyConvexSet_iff]
  intro x hx
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hD x hx
  exact ⟨ε, hε, (inter_eq_left.mpr hsub).symm ▸ convex_ball x ε⟩

section Witnesses

/-- The disjoint union `[0, 1) ∪ (2, 3]` in `ℝ` is a locally convex subset
(`Convex.IsLocallyConvexSet`) that is neither open nor convex. -/
theorem isLocallyConvexSet_Ico_union_Ioc :
    Convex.IsLocallyConvexSet (Ico (0 : ℝ) 1 ∪ Ioc 2 3) := by
  rw [Convex.isLocallyConvexSet_iff]
  intro x hx
  rcases hx with hxL | hxR
  · refine ⟨1 / 2, by norm_num, ?_⟩
    have hball_sub : Metric.ball x (1 / 2) ∩ (Ico (0 : ℝ) 1 ∪ Ioc 2 3) =
        Metric.ball x (1 / 2) ∩ Ico (0 : ℝ) 1 := by
      ext y
      simp only [mem_inter_iff, mem_union, Metric.mem_ball, Real.dist_eq, mem_Ico, mem_Ioc]
      constructor
      · rintro ⟨hy, hyL | hyR⟩
        · exact ⟨hy, hyL⟩
        · have : y - x < 1 / 2 := (abs_lt.mp hy).2
          linarith [hxL.2, hyR.1]
      · rintro ⟨hy, hyL⟩
        exact ⟨hy, Or.inl hyL⟩
    rw [hball_sub]
    exact (convex_ball x (1 / 2)).inter (convex_Ico 0 1)
  · refine ⟨1 / 2, by norm_num, ?_⟩
    have hball_sub : Metric.ball x (1 / 2) ∩ (Ico (0 : ℝ) 1 ∪ Ioc 2 3) =
        Metric.ball x (1 / 2) ∩ Ioc (2 : ℝ) 3 := by
      ext y
      simp only [mem_inter_iff, mem_union, Metric.mem_ball, Real.dist_eq, mem_Ico, mem_Ioc]
      constructor
      · rintro ⟨hy, hyL | hyR⟩
        · have : -(1 / 2) < y - x := (abs_lt.mp hy).1
          linarith [hxR.1, hyL.2]
        · exact ⟨hy, hyR⟩
      · rintro ⟨hy, hyR⟩
        exact ⟨hy, Or.inr hyR⟩
    rw [hball_sub]
    exact (convex_ball x (1 / 2)).inter (convex_Ioc 2 3)

/-- The convergent sequence with limit `{0} ∪ {1 / (n + 1) | n : ℕ}` in `ℝ` is not locally
convex (`Convex.IsLocallyConvexSet`). -/
theorem not_isLocallyConvexSet_zero_union_inv_nat :
    ¬ Convex.IsLocallyConvexSet ({(0 : ℝ)} ∪ range (fun n : ℕ ↦ (1 : ℝ) / (n + 1))) := by
  intro hlc
  set D : Set ℝ := {(0 : ℝ)} ∪ range (fun n : ℕ ↦ (1 : ℝ) / (n + 1))
  obtain ⟨r, hr, hconv⟩ := (Convex.isLocallyConvexSet_iff.mp hlc) 0 (Or.inl rfl)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hx_lt_r : (1 : ℝ) / ((n : ℝ) + 1) < r := by
    rw [div_lt_iff₀ hn_pos]
    have h1 : 1 < r * (n : ℝ) := by
      have := (div_lt_iff₀ hr).mp hn
      linarith
    nlinarith
  have hx_mem : (1 : ℝ) / ((n : ℝ) + 1) ∈ Metric.ball (0 : ℝ) r ∩ D := by
    refine ⟨?_, Or.inr ⟨n, rfl⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact hx_lt_r
  have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r ∩ D :=
    ⟨Metric.mem_ball_self hr, Or.inl rfl⟩
  have hpt_mem : (2 : ℝ) / (2 * ((n : ℝ) + 1) + 1) ∈ Metric.ball (0 : ℝ) r ∩ D := by
    let b : ℝ := (2 * ((n : ℝ) + 1)) / (2 * ((n : ℝ) + 1) + 1)
    let a : ℝ := 1 / (2 * ((n : ℝ) + 1) + 1)
    have hden_pos : (0 : ℝ) < 2 * ((n : ℝ) + 1) + 1 := by positivity
    have hcomb := hconv h0_mem hx_mem (a := a) (b := b)
      (by positivity) (by positivity) (by dsimp only [a, b]; field_simp; ring)
    have heq : a • (0 : ℝ) + b • ((1 : ℝ) / ((n : ℝ) + 1)) =
        (2 : ℝ) / (2 * ((n : ℝ) + 1) + 1) := by
      dsimp only [a, b]
      simp only [smul_eq_mul, mul_zero, zero_add]
      field_simp [ne_of_gt hn_pos, ne_of_gt hden_pos]
    rwa [heq] at hcomb
  rcases hpt_mem.2 with hzero | ⟨m, hm⟩
  · have hpos : (0 : ℝ) < (2 : ℝ) / (2 * ((n : ℝ) + 1) + 1) := by positivity
    rw [mem_singleton_iff] at hzero
    linarith
  · have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hden_pos : (0 : ℝ) < 2 * ((n : ℝ) + 1) + 1 := by positivity
    have hmul : (2 : ℝ) * ((m : ℝ) + 1) = 2 * ((n : ℝ) + 1) + 1 := by
      have hm' := congrArg (fun t : ℝ ↦ t * ((m : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1)) hm
      dsimp only at hm'
      field_simp [ne_of_gt hm_pos, ne_of_gt hden_pos] at hm'
      linarith
    have hnat : 2 * (m + 1) = 2 * (n + 1) + 1 := by
      exact_mod_cast hmul
    omega

end Witnesses

end LocallyConvexSet

end Papers.arxiv_2509_20849
