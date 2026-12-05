module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan N. Mikhailov, "Lipschitz distance
   between clouds", arXiv:2510.22696, https://arxiv.org/abs/2510.22696. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Cloud
public import PaperLib.Topology.MetricSpace.LipschitzDistance
public import Mathlib.SetTheory.Ordinal.Univ

/-!
# Preliminaries on Gromov–Hausdorff Clouds, Lipschitz Distance, and Cloud Bijections

This module formalizes Sections 2.1–2.3 of Ivan N. Mikhailov, *Lipschitz distance between clouds*
(`arXiv:2510.22696`), connecting the paper's definitions and background results on Gromov–Hausdorff
distance, bi-Lipschitz homeomorphisms and Lipschitz distance, Gromov–Hausdorff clouds
`Metric.GHCloud`, bounded-cloud homothety contractibility, and Nesterov's proper-class
stratification and cloud bijections.

## Main declarations

* `Papers.arxiv_2510_22696.gromovHausdorff_correspondence_formula`: correspondence distortion
  formula $2 d_{\mathrm{GH}}(X, Y) = \inf_{R \in \mathcal{R}(X, Y)} \mathrm{dis}(R)$.
* `Papers.arxiv_2510_22696.IsBiLipschitzHomeomorph`,
  `Papers.arxiv_2510_22696.isBiLipschitzHomeomorph_iff`,
  `Papers.arxiv_2510_22696.bilipLogDist_lt_top_iff_exists_biLipschitzHomeomorph`,
  `Papers.arxiv_2510_22696.lipschitzEDist_eq_iInf_biLipschitzHomeomorph`: bi-Lipschitz
  homeomorphisms, finiteness characterization of logarithmic bi-Lipschitz distortion, and
  infimum formula for the extended Lipschitz distance `Metric.lipschitzEDist`.
* `Papers.arxiv_2510_22696.gromovHausdorff_pseudometric_laws`,
  `Papers.arxiv_2510_22696.gromovHausdorff_nonisometric_zero_and_top`,
  `Papers.arxiv_2510_22696.gromovHausdorff_generalised_pseudometric`: generalised pseudometric
  laws on metric spaces and non-isometric zero and infinite distance witnesses.
* `Papers.arxiv_2510_22696.cloud_equivalence_relation`: equivalence relation partitioning
  `Metric.GHZeroClass` into Gromov–Hausdorff clouds.
* `Papers.arxiv_2510_22696.boundedCloud_diameter_bounds`,
  `Papers.arxiv_2510_22696.boundedCloud_homothety_contractible`,
  `Papers.arxiv_2510_22696.boundedCloud_homothety_geodesic`,
  `Papers.arxiv_2510_22696.boundedCloud_homothety_geodesic_ray`: diameter bounds, homothety
  contractibility, and full geodesic rays in $[\Delta_1]$.
* `Papers.arxiv_2510_22696.not_small_ghCloud`,
  `Papers.arxiv_2510_22696.nontrivial_ghCloud`,
  `Papers.arxiv_2510_22696.cardinal_ghCloud_eq_univ`,
  `Papers.arxiv_2510_22696.cloud_bijection`: universe-stratified proper-class cardinality
  `Cardinal.univ.{u, u + 1}` and nontriviality of every cloud `Metric.GHCloud.{u} X₀`, and
  existence of bijections between arbitrary clouds in the same universe.

## Source correspondence

* `\label{proposition: distGHformula}` —
  `Papers.arxiv_2510_22696.gromovHausdorff_correspondence_formula`.
* `\label{def: bilip1}`, `\label{def: bilip2}` —
  `Papers.arxiv_2510_22696.IsBiLipschitzHomeomorph`,
  `Papers.arxiv_2510_22696.isBiLipschitzHomeomorph_iff`,
  `Papers.arxiv_2510_22696.bilipLogDist_lt_top_iff_exists_biLipschitzHomeomorph`,
  `Papers.arxiv_2510_22696.lipschitzEDist_eq_iInf_biLipschitzHomeomorph`.
* Unlabelled BBI theorem on $\mathcal{VGH}$ —
  `Papers.arxiv_2510_22696.gromovHausdorff_pseudometric_laws`,
  `Papers.arxiv_2510_22696.gromovHausdorff_nonisometric_zero_and_top`,
  `Papers.arxiv_2510_22696.gromovHausdorff_generalised_pseudometric`.
* Definition of clouds ($\sim_1$ on $\mathcal{GH}_0$) —
  `Papers.arxiv_2510_22696.cloud_equivalence_relation`.
* `\label{thm: boundedcloud}` — `Papers.arxiv_2510_22696.boundedCloud_diameter_bounds`,
  `Papers.arxiv_2510_22696.boundedCloud_homothety_contractible`,
  `Papers.arxiv_2510_22696.boundedCloud_homothety_geodesic`,
  `Papers.arxiv_2510_22696.boundedCloud_homothety_geodesic_ray`.
* Nesterov's proper-class theorem and `\label{cor: cloud-bijection}` —
  `Papers.arxiv_2510_22696.not_small_ghCloud`,
  `Papers.arxiv_2510_22696.nontrivial_ghCloud`,
  `Papers.arxiv_2510_22696.cardinal_ghCloud_eq_univ`,
  `Papers.arxiv_2510_22696.cloud_bijection`.

## Formalization Notes

None.
-/

universe u

public section

namespace Papers.arxiv_2510_22696

open scoped ENNReal NNReal Topology
open Set

/-! ### Section 2.1: Hausdorff and Gromov–Hausdorff Distances -/

/-- Correspondence distortion characterization of the Gromov–Hausdorff distance: for arbitrary
metric spaces `X` and `Y`, `2 * Metric.realizationEGHDist X Y` equals the infimum of
`Metric.edistortion R` over all correspondences `R` between `X` and `Y`. -/
theorem gromovHausdorff_correspondence_formula (X : Type*) (Y : Type*)
    [MetricSpace X] [MetricSpace Y] :
    2 * Metric.realizationEGHDist X Y =
      ⨅ (R : Set (X × Y)) (_ : Metric.IsCorrespondence R), Metric.edistortion R :=
  Metric.two_mul_realizationEGHDist_eq_iInf_edistortion X Y

/-! ### Section 2.2: Bi-Lipschitz Homeomorphisms and Lipschitz Distance -/

/-- A homeomorphism `f : X ≃ₜ Y` between pseudometric spaces is *bi-Lipschitz* if both `f` and
`f.symm` are Lipschitz (`Metric.IsLipschitz`). -/
def IsBiLipschitzHomeomorph {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X ≃ₜ Y) : Prop :=
  Metric.IsLipschitz f ∧ Metric.IsLipschitz f.symm

/-- Unfolding characterization of `IsBiLipschitzHomeomorph`. -/
@[simp]
theorem isBiLipschitzHomeomorph_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X ≃ₜ Y) :
    IsBiLipschitzHomeomorph f ↔ Metric.IsLipschitz f ∧ Metric.IsLipschitz f.symm :=
  Iff.rfl

/-- A bijection `e : X ≃ Y` between pseudometric spaces has finite logarithmic bi-Lipschitz
distortion (`Metric.bilipLogDist e < ⊤`) if and only if it underlies a bi-Lipschitz
homeomorphism `f : X ≃ₜ Y`. -/
theorem bilipLogDist_lt_top_iff_exists_biLipschitzHomeomorph {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (e : X ≃ Y) :
    Metric.bilipLogDist e < ⊤ ↔
      ∃ f : X ≃ₜ Y, f.toEquiv = e ∧ IsBiLipschitzHomeomorph f := by
  constructor
  · intro hlt
    rw [Metric.bilipLogDist_def, iInf_lt_iff] at hlt
    obtain ⟨δ, hlt⟩ := hlt
    rw [iInf_lt_iff] at hlt
    obtain ⟨hδ, hlt⟩ := hlt
    rw [iInf_lt_iff] at hlt
    obtain ⟨he, _⟩ := hlt
    have hlip₁ : Metric.IsLipschitz e :=
      Metric.isLipschitz_iff_exists_real.mpr
        ⟨Real.exp δ, Real.exp_nonneg δ, fun x x' ↦ (he x x').2⟩
    have hlip₂ : Metric.IsLipschitz e.symm := by
      refine Metric.isLipschitz_iff_exists_real.mpr
        ⟨Real.exp δ, Real.exp_nonneg δ, fun y y' ↦ ?_⟩
      have hlo := (he (e.symm y) (e.symm y')).1
      simp only [Equiv.apply_symm_apply] at hlo
      calc dist (e.symm y) (e.symm y')
        _ = (Real.exp δ * Real.exp (-δ)) * dist (e.symm y) (e.symm y') := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ = Real.exp δ * (Real.exp (-δ) * dist (e.symm y) (e.symm y')) := mul_assoc _ _ _
        _ ≤ Real.exp δ * dist y y' := mul_le_mul_of_nonneg_left hlo (Real.exp_nonneg _)
    let f : X ≃ₜ Y :=
      { toEquiv := e
        continuous_toFun := hlip₁.continuous
        continuous_invFun := hlip₂.continuous }
    exact ⟨f, rfl, hlip₁, hlip₂⟩
  · rintro ⟨f, rfl, hlip₁, hlip₂⟩
    obtain ⟨L₁, hL₁_nn, hL₁⟩ := Metric.isLipschitz_iff_exists_real.mp hlip₁
    obtain ⟨L₂, hL₂_nn, hL₂⟩ := Metric.isLipschitz_iff_exists_real.mp hlip₂
    set M := max (max L₁ L₂) 1
    have h1M : 1 ≤ M := le_max_right _ _
    have hM_pos : 0 < M := zero_lt_one.trans_le h1M
    set δ := Real.log M
    have hδ_nn : 0 ≤ δ := Real.log_nonneg h1M
    have hexp : Real.exp δ = M := Real.exp_log hM_pos
    refine lt_of_le_of_lt (Metric.bilipLogDist_le_ofReal hδ_nn fun x x' ↦ ?_) ENNReal.ofReal_lt_top
    have hhi : dist (f x) (f x') ≤ Real.exp δ * dist x x' := by
      calc dist (f x) (f x')
        _ ≤ L₁ * dist x x' := hL₁ x x'
        _ ≤ M * dist x x' :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) dist_nonneg
        _ = Real.exp δ * dist x x' := by rw [hexp]
    have hinv : dist x x' ≤ Real.exp δ * dist (f x) (f x') := by
      calc dist x x'
        _ = dist (f.symm (f x)) (f.symm (f x')) := by simp
        _ ≤ L₂ * dist (f x) (f x') := hL₂ (f x) (f x')
        _ ≤ M * dist (f x) (f x') :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) dist_nonneg
        _ = Real.exp δ * dist (f x) (f x') := by rw [hexp]
    refine ⟨?_, hhi⟩
    calc Real.exp (-δ) * dist x x'
      _ ≤ Real.exp (-δ) * (Real.exp δ * dist (f x) (f x')) :=
        mul_le_mul_of_nonneg_left hinv (Real.exp_nonneg _)
      _ = (Real.exp (-δ) * Real.exp δ) * dist (f x) (f x') := (mul_assoc _ _ _).symm
      _ = dist (f x) (f x') := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Infimum characterization of the extended Lipschitz distance `Metric.lipschitzEDist X Y`
over bi-Lipschitz homeomorphisms `f : X ≃ₜ Y` (Definition `\ref{def: bilip2}`): for metric spaces
with `Nontrivial X`,
$d_L(X, Y) = \inf_{f : X \simeqₜ Y} \ln(\max\{\mathrm{dil}(f), \mathrm{dil}(f^{-1})\})$. -/
theorem lipschitzEDist_eq_iInf_biLipschitzHomeomorph (X Y : Type*)
    [MetricSpace X] [Nontrivial X] [MetricSpace Y] :
    Metric.lipschitzEDist X Y =
      ⨅ (f : X ≃ₜ Y) (_ : IsBiLipschitzHomeomorph f),
        ENNReal.ofReal (Real.log (max (Metric.lipschitzSeminorm f)
          (Metric.lipschitzSeminorm f.symm))) := by
  rw [Metric.lipschitzEDist_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun f hf ↦ ?_
    obtain ⟨hf₁, hf₂⟩ := (isBiLipschitzHomeomorph_iff f).mp hf
    calc
      ⨅ e : X ≃ Y, Metric.bilipLogDist e
        ≤ Metric.bilipLogDist f.toEquiv := iInf_le _ f.toEquiv
      _ = ENNReal.ofReal (Real.log (max (Metric.lipschitzSeminorm f)
            (Metric.lipschitzSeminorm f.symm))) :=
          Metric.bilipLogDist_eq_of_nontrivial hf₁ hf₂
  · refine le_iInf fun e ↦ ?_
    by_cases h : Metric.IsLipschitz e ∧ Metric.IsLipschitz e.symm
    · have hlt : Metric.bilipLogDist e < ⊤ := by
        rw [Metric.bilipLogDist_eq_of_nontrivial h.1 h.2]
        exact ENNReal.ofReal_lt_top
      obtain ⟨f, rfl, hf⟩ := (bilipLogDist_lt_top_iff_exists_biLipschitzHomeomorph e).mp hlt
      calc
        ⨅ (g : X ≃ₜ Y) (_ : IsBiLipschitzHomeomorph g),
            ENNReal.ofReal (Real.log (max (Metric.lipschitzSeminorm g)
              (Metric.lipschitzSeminorm g.symm)))
          ≤ ENNReal.ofReal (Real.log (max (Metric.lipschitzSeminorm f)
              (Metric.lipschitzSeminorm f.symm))) := iInf₂_le f hf
        _ = Metric.bilipLogDist f.toEquiv :=
            (Metric.bilipLogDist_eq_of_nontrivial h.1 h.2).symm
    · rw [not_and_or] at h
      rcases h with h₁ | h₂
      · rw [Metric.bilipLogDist_eq_top_of_not_isLipschitz h₁]
        exact le_top
      · rw [Metric.bilipLogDist_eq_top_of_not_isLipschitz_symm h₂]
        exact le_top

/-! ### Section 2.3: Geometry of the Bounded Cloud and Cloud Bijections -/

/-- Symmetry, triangle inequality, and vanishing on isometric metric spaces for the extended
Gromov–Hausdorff distance `Metric.realizationEGHDist`. -/
theorem gromovHausdorff_pseudometric_laws (X Y Z : Type*)
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] :
    Metric.realizationEGHDist X Y = Metric.realizationEGHDist Y X ∧
      Metric.realizationEGHDist X Z ≤
        Metric.realizationEGHDist X Y + Metric.realizationEGHDist Y Z ∧
      (Nonempty (X ≃ᵢ Y) → Metric.realizationEGHDist X Y = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.realizationEGHDist_eq_correspondenceEGHDist,
      Metric.realizationEGHDist_eq_correspondenceEGHDist]
    exact Metric.correspondenceEGHDist_comm X Y
  · rw [Metric.realizationEGHDist_eq_correspondenceEGHDist,
      Metric.realizationEGHDist_eq_correspondenceEGHDist,
      Metric.realizationEGHDist_eq_correspondenceEGHDist]
    exact Metric.correspondenceEGHDist_triangle X Y Z
  · rintro ⟨e⟩
    rw [Metric.realizationEGHDist_eq_correspondenceEGHDist]
    exact Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv e

/-- Explicit pairs of non-isometric metric spaces with zero and infinite extended
Gromov–Hausdorff distance, respectively: $d_{\mathrm{GH}}((0, 1), [0, 1]) = 0$ and
$d_{\mathrm{GH}}(\Delta_1, \mathbb{R}) = \infty$. -/
theorem gromovHausdorff_nonisometric_zero_and_top :
    (Metric.realizationEGHDist (Set.Ioo (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) = 0 ∧
      IsEmpty (Set.Ioo (0 : ℝ) 1 ≃ᵢ Set.Icc (0 : ℝ) 1)) ∧
      Metric.realizationEGHDist PUnit.{1} ℝ = ⊤ :=
  ⟨⟨(Metric.realizationEGHDist_eq_correspondenceEGHDist _ _).trans
      Metric.correspondenceEGHDist_Ioo_Icc_zero_one,
    Metric.isEmpty_isometryEquiv_Ioo_Icc_zero_one⟩,
   (Metric.realizationEGHDist_eq_correspondenceEGHDist PUnit.{1} ℝ).trans
     Metric.correspondenceEGHDist_punit_real.{0}⟩

/-- Unlabelled Burago–Burago–Ivanov theorem in Section 2.3: the Gromov–Hausdorff distance is a
generalised pseudometric on metric spaces, vanishing on pairs of isometric metric spaces, while
vanishing between the non-isometric spaces $(0, 1)$ and $[0, 1]$ and taking the value $\infty$
between $\Delta_1$ and $\mathbb{R}$. -/
theorem gromovHausdorff_generalised_pseudometric (X Y Z : Type*)
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] :
    (Metric.realizationEGHDist X Y = Metric.realizationEGHDist Y X ∧
      Metric.realizationEGHDist X Z ≤
        Metric.realizationEGHDist X Y + Metric.realizationEGHDist Y Z ∧
      (Nonempty (X ≃ᵢ Y) → Metric.realizationEGHDist X Y = 0)) ∧
    ((Metric.realizationEGHDist (Set.Ioo (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) = 0 ∧
      IsEmpty (Set.Ioo (0 : ℝ) 1 ≃ᵢ Set.Icc (0 : ℝ) 1)) ∧
      Metric.realizationEGHDist PUnit.{1} ℝ = ⊤) :=
  ⟨gromovHausdorff_pseudometric_laws X Y Z, gromovHausdorff_nonisometric_zero_and_top⟩

/-- The relation $X \sim_1 Y \iff d_{\mathrm{GH}}(X, Y) < \infty$ on zero-distance equivalence
classes `Metric.GHZeroClass.{u}` is an equivalence relation whose equivalence classes are the
Gromov–Hausdorff clouds. -/
theorem cloud_equivalence_relation : Equivalence Metric.ghCloudRel.{u} :=
  Metric.equivalence_ghCloudRel.{u}

/-- Diameter and basepoint distance inequalities on the bounded cloud $[\Delta_1]$
(Burago--Burago--Ivanov): for nonempty bounded metric spaces `X` and `Y`,
$\frac{1}{2}|\mathrm{diam}\,X - \mathrm{diam}\,Y| \le d_{\mathrm{GH}}(X, Y) \le
\max\{d_{\mathrm{GH}}(X, \Delta_1), d_{\mathrm{GH}}(Y, \Delta_1)\} =
\frac{1}{2}\max\{\mathrm{diam}\,X, \mathrm{diam}\,Y\}$. -/
theorem boundedCloud_diameter_bounds (X Y : Type*) [PseudoMetricSpace X] [Nonempty X]
    [BoundedSpace X] [PseudoMetricSpace Y] [Nonempty Y] [BoundedSpace Y] :
    ENNReal.ofReal (|Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)| / 2) ≤
        Metric.correspondenceEGHDist X Y ∧
      Metric.correspondenceEGHDist X Y ≤
        max (Metric.correspondenceEGHDist X PUnit) (Metric.correspondenceEGHDist Y PUnit) ∧
      max (Metric.correspondenceEGHDist X PUnit) (Metric.correspondenceEGHDist Y PUnit) =
        ENNReal.ofReal
          (max (Metric.diam (Set.univ : Set X)) (Metric.diam (Set.univ : Set Y)) / 2) :=
  ⟨Metric.ofReal_abs_diam_sub_div_two_le_correspondenceEGHDist,
   Metric.correspondenceEGHDist_le_max_punit,
   Metric.max_correspondenceEGHDist_punit_eq⟩

/-- Joint continuity of homothety $\Phi([X], \lambda) = [\lambda X]$ on `Metric.BoundedGHCloud`
and contraction to `Metric.GHCloud.basepoint` as $\lambda \to 0$. -/
theorem boundedCloud_homothety_contractible (A : Metric.BoundedGHCloud.{u}) :
    Continuous (Metric.BoundedGHCloud.homothety : Metric.BoundedGHCloud.{u} × ℝ≥0 → _) ∧
      Filter.Tendsto (fun a : ℝ≥0 ↦ Metric.BoundedGHCloud.homothety (A, a))
        (𝓝 0) (𝓝 Metric.GHCloud.basepoint) ∧
      Nonempty (ContractibleSpace Metric.BoundedGHCloud.{u}) :=
  ⟨Metric.BoundedGHCloud.continuous_homothety,
   Metric.BoundedGHCloud.tendsto_homothety_zero A,
   ⟨Metric.BoundedGHCloud.instContractibleSpace⟩⟩

/-- For every element `A` of `Metric.BoundedGHCloud`, the homothety ray
$t \mapsto t A$ on $[0, 1]$ is a geodesic segment from `Metric.GHCloud.basepoint` to `A`. -/
theorem boundedCloud_homothety_geodesic (A : Metric.BoundedGHCloud.{u}) :
    TauCeti.IsGeodesicSegment
      (fun t : ℝ ↦ Metric.BoundedGHCloud.homothety (A, t.toNNReal))
      Metric.GHCloud.basepoint A :=
  Metric.BoundedGHCloud.isGeodesicSegment_homothety A

/-- For every element `A` of `Metric.BoundedGHCloud`, the full homothety ray
$\lambda \mapsto \lambda A$ for $\lambda \in [0, +\infty)$ is an isometric geodesic ray in
$[\Delta_1]$: `dist (a A) (b A) = |a - b| * dist A Δ₁`, and every pair of points `a A`, `b A` is
joined by the affine homothety geodesic segment (Bullet 3 of Theorem `\ref{thm: boundedcloud}`). -/
theorem boundedCloud_homothety_geodesic_ray (A : Metric.BoundedGHCloud.{u}) :
    (∀ a b : ℝ≥0,
      dist (Metric.BoundedGHCloud.homothety (A, a))
        (Metric.BoundedGHCloud.homothety (A, b)) =
        |(a : ℝ) - (b : ℝ)| * dist A Metric.GHCloud.basepoint) ∧
    (∀ a b : ℝ≥0,
      TauCeti.IsGeodesicSegment
        (fun t : ℝ ↦ Metric.BoundedGHCloud.homothety
          (A, ((1 - t) * (a : ℝ) + t * (b : ℝ)).toNNReal))
        (Metric.BoundedGHCloud.homothety (A, a))
        (Metric.BoundedGHCloud.homothety (A, b))) :=
  ⟨Metric.BoundedGHCloud.dist_homothety_eq A,
   Metric.BoundedGHCloud.isGeodesicSegment_homothety_of_scales A⟩

section CloudCardinality

private def attachDiscreteDist {X₀ : Type u} [MetricSpace X₀] (x₀ : X₀) {α : Type u}
    [DecidableEq α] : X₀ ⊕ α → X₀ ⊕ α → ℝ
  | .inl x, .inl x' => dist x x'
  | .inl x, .inr _ => dist x x₀ + 1
  | .inr _, .inl x' => dist x' x₀ + 1
  | .inr a, .inr a' => if a = a' then 0 else 1

private lemma attachDiscreteDist_self {X₀ : Type u} [MetricSpace X₀] (x₀ : X₀) {α : Type u}
    [DecidableEq α] (p : X₀ ⊕ α) : attachDiscreteDist x₀ p p = 0 := by
  cases p <;> simp [attachDiscreteDist]

private lemma attachDiscreteDist_comm {X₀ : Type u} [MetricSpace X₀] (x₀ : X₀) {α : Type u}
    [DecidableEq α] (p q : X₀ ⊕ α) :
    attachDiscreteDist x₀ p q = attachDiscreteDist x₀ q p := by
  cases p <;> cases q <;> simp [attachDiscreteDist, dist_comm, eq_comm]

private lemma attachDiscreteDist_triangle {X₀ : Type u} [MetricSpace X₀] (x₀ : X₀) {α : Type u}
    [DecidableEq α] (p q r : X₀ ⊕ α) :
    attachDiscreteDist x₀ p r ≤ attachDiscreteDist x₀ p q + attachDiscreteDist x₀ q r := by
  cases p with
  | inl x =>
    cases q with
    | inl y =>
      cases r with
      | inl z => exact dist_triangle x y z
      | inr c =>
        simp only [attachDiscreteDist]
        linarith [dist_triangle x y x₀]
    | inr b =>
      cases r with
      | inl z =>
        simp only [attachDiscreteDist]
        linarith [dist_triangle x x₀ z, dist_comm z x₀]
      | inr c =>
        simp only [attachDiscreteDist]
        split_ifs <;> linarith
  | inr a =>
    cases q with
    | inl y =>
      cases r with
      | inl z =>
        simp only [attachDiscreteDist]
        linarith [dist_triangle x₀ y z, dist_comm x₀ y, dist_comm x₀ z]
      | inr c =>
        simp only [attachDiscreteDist]
        split_ifs <;> linarith [dist_nonneg (x := y) (y := x₀)]
    | inr b =>
      cases r with
      | inl z =>
        simp only [attachDiscreteDist]
        split_ifs <;> linarith
      | inr c =>
        simp only [attachDiscreteDist]
        split_ifs <;> simp_all

private lemma eq_of_attachDiscreteDist_eq_zero {X₀ : Type u} [MetricSpace X₀] (x₀ : X₀)
    {α : Type u} [DecidableEq α] {p q : X₀ ⊕ α} (h : attachDiscreteDist x₀ p q = 0) :
    p = q := by
  cases p with
  | inl x =>
    cases q with
    | inl y => exact congrArg Sum.inl (dist_eq_zero.mp h)
    | inr b =>
      simp only [attachDiscreteDist] at h
      linarith [dist_nonneg (x := x) (y := x₀)]
  | inr a =>
    cases q with
    | inl y =>
      simp only [attachDiscreteDist] at h
      linarith [dist_nonneg (x := y) (y := x₀)]
    | inr b =>
      simp only [attachDiscreteDist] at h
      split_ifs at h with hab
      · exact congrArg Sum.inr hab
      · norm_num at h

@[instance_reducible]
private noncomputable def attachDiscreteMetricSpace {X₀ : Type u} [MetricSpace X₀] (x₀ : X₀)
    (α : Type u) : MetricSpace (X₀ ⊕ α) := by
  classical
  exact
    { dist := attachDiscreteDist x₀
      dist_self := attachDiscreteDist_self x₀
      dist_comm := attachDiscreteDist_comm x₀
      dist_triangle := attachDiscreteDist_triangle x₀
      eq_of_dist_eq_zero := eq_of_attachDiscreteDist_eq_zero x₀
      edist_dist := fun _ _ ↦ rfl }

private lemma correspondenceEGHDist_attachDiscrete_lt_top {X₀ : Type u} [MetricSpace X₀]
    (x₀ : X₀) (α : Type u) :
    @Metric.correspondenceEGHDist (X₀ ⊕ α) X₀
      (attachDiscreteMetricSpace x₀ α).toPseudoMetricSpace inferInstance < ⊤ := by
  classical
  let instM : MetricSpace (X₀ ⊕ α) := attachDiscreteMetricSpace x₀ α
  let R : Set ((X₀ ⊕ α) × X₀) :=
    {p | (∃ x : X₀, p = (.inl x, x)) ∨ (∃ a : α, p = (.inr a, x₀))}
  have hR : Metric.IsCorrespondence R := by
    rw [Metric.isCorrespondence_iff]
    refine ⟨fun p ↦ ?_, fun x ↦ ⟨.inl x, Or.inl ⟨x, rfl⟩⟩⟩
    cases p with
    | inl x => exact ⟨x, Or.inl ⟨x, rfl⟩⟩
    | inr a => exact ⟨x₀, Or.inr ⟨a, rfl⟩⟩
  have hed : @Metric.edistortion (X₀ ⊕ α) X₀ instM.toPseudoMetricSpace inferInstance R ≤ 1 := by
    rw [Metric.edistortion_le_iff]
    rintro q₁ hq₁ q₂ hq₂
    rcases hq₁ with ⟨x₁, rfl⟩ | ⟨a₁, rfl⟩ <;> rcases hq₂ with ⟨x₂, rfl⟩ | ⟨a₂, rfl⟩
    · have hd : @dist (X₀ ⊕ α) instM.toDist (.inl x₁) (.inl x₂) = dist x₁ x₂ := rfl
      rw [hd, edist_self]
      exact zero_le_one
    · have hd : @dist (X₀ ⊕ α) instM.toDist (.inl x₁) (.inr a₂) = dist x₁ x₀ + 1 := rfl
      rw [edist_dist, Real.dist_eq, hd,
        show dist x₁ x₀ + 1 - dist x₁ x₀ = 1 by ring, abs_one, ENNReal.ofReal_one]
    · have hd : @dist (X₀ ⊕ α) instM.toDist (.inr a₁) (.inl x₂) = dist x₂ x₀ + 1 := rfl
      rw [edist_dist, Real.dist_eq, hd, dist_comm x₀ x₂,
        show dist x₂ x₀ + 1 - dist x₂ x₀ = 1 by ring, abs_one, ENNReal.ofReal_one]
    · have hd : @dist (X₀ ⊕ α) instM.toDist (.inr a₁) (.inr a₂) = if a₁ = a₂ then 0 else 1 := rfl
      rw [edist_dist, Real.dist_eq, hd, dist_self, sub_zero]
      split_ifs <;> simp
  rw [Metric.correspondenceEGHDist_def]
  calc
    (⨅ (S : Set ((X₀ ⊕ α) × X₀)) (_ : Metric.IsCorrespondence S),
        @Metric.edistortion (X₀ ⊕ α) X₀ instM.toPseudoMetricSpace inferInstance S) / 2
      ≤ @Metric.edistortion (X₀ ⊕ α) X₀ instM.toPseudoMetricSpace inferInstance R / 2 :=
        ENNReal.div_le_div_right (iInf₂_le R hR) 2
    _ ≤ 1 / 2 := ENNReal.div_le_div_right hed 2
    _ < ⊤ := by norm_num

private lemma exists_inj_nat_fun_of_correspondenceEGHDist_eq_zero {M₁ M₂ : Type*}
    [PseudoMetricSpace M₁] [MetricSpace M₂] (h : Metric.correspondenceEGHDist M₁ M₂ = 0) :
    ∃ f : M₂ → (ℕ → M₁), Function.Injective f := by
  have hex : ∀ n : ℕ, ∃ R : Set (M₁ × M₂),
      Metric.IsCorrespondence R ∧ Metric.edistortion R < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) / 2 := by
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact ENNReal.div_pos (ENNReal.ofReal_pos.mpr this).ne' ENNReal.ofNat_ne_top
    have hlt : Metric.correspondenceEGHDist M₁ M₂ <
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) / 2 := by
      rw [h]; exact hpos
    rw [Metric.correspondenceEGHDist_def, ENNReal.div_lt_iff (by norm_num) (by norm_num),
      ENNReal.div_mul_cancel (by norm_num) (by norm_num), iInf_lt_iff] at hlt
    obtain ⟨R, hR⟩ := hlt
    rw [iInf_lt_iff] at hR
    obtain ⟨hRcorr, hRed⟩ := hR
    exact ⟨R, hRcorr, hRed⟩
  choose R hRcorr hRed using hex
  let f : M₂ → (ℕ → M₁) := fun y n ↦ (hRcorr n |>.exists_left y).choose
  have hf : ∀ (n : ℕ) (y : M₂), (f y n, y) ∈ R n :=
    fun n y ↦ (hRcorr n |>.exists_left y).choose_spec
  refine ⟨f, fun y₁ y₂ heq ↦ ?_⟩
  refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hn1 : 1 / ((n : ℝ) + 1) < ε := by
    have hn_pos : 0 < (n : ℝ) := lt_trans (one_div_pos.mpr hε) hn
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
    nlinarith
  have hfin : Metric.edistortion (R n) ≠ ⊤ := ne_top_of_lt (hRed n)
  have hdist_le : dist y₁ y₂ ≤ Metric.distortion (R n) := by
    have h1 : dist (f y₁ n) (f y₂ n) = 0 := by rw [congrFun heq n, dist_self]
    have habs := abs_le.mp (Metric.abs_dist_sub_le_distortion hfin (hf n y₁) (hf n y₂))
    linarith [habs.1]
  have hdis_lt : Metric.distortion (R n) < 1 / ((n : ℝ) + 1) := by
    have h1 : ENNReal.ofReal (Metric.distortion (R n)) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [Metric.ofReal_distortion hfin]
      exact hRed n
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h1
  linarith

private noncomputable def attachDiscreteCloud {X₀ : Type u} [MetricSpace X₀]
    (x₀ : X₀) (α : Type u) : Metric.GHCloud.{u} X₀ :=
  @Metric.GHCloud.mkOfFinite X₀ _ (X₀ ⊕ α) (attachDiscreteMetricSpace x₀ α) ⟨.inl x₀⟩
    (correspondenceEGHDist_attachDiscrete_lt_top x₀ α)

/-- Universe-stratified proper-class property (Nesterov): for every nonempty metric space
`X₀ : Type u`, the cloud `Metric.GHCloud.{u} X₀` is not `u`-small (`¬ Small.{u} (GHCloud.{u} X₀)`).
-/
theorem not_small_ghCloud (X₀ : Type u) [MetricSpace X₀] [Nonempty X₀] :
    ¬ Small.{u} (Metric.GHCloud.{u} X₀) := by
  rintro ⟨I, ⟨e⟩⟩
  let rep : I →
      {M : Metric.NonemptyMetricSpace.{u} // Metric.correspondenceEGHDist M.Carrier X₀ < ⊤} :=
    fun i ↦ Quotient.out (e.symm i)
  have hrep : ∀ i : I, Quotient.mk (Metric.ghCloudSetoid X₀) (rep i) = e.symm i :=
    fun i ↦ Quotient.out_eq (e.symm i)
  let S : Type u := Σ i : I, (ℕ → (rep i).1.Carrier)
  let α : Type u := Set S
  obtain ⟨x₀⟩ := ‹Nonempty X₀›
  let instM : MetricSpace (X₀ ⊕ α) := attachDiscreteMetricSpace x₀ α
  let c : Metric.GHCloud.{u} X₀ := attachDiscreteCloud x₀ α
  let i₀ : I := e c
  have hzero : @Metric.correspondenceEGHDist (X₀ ⊕ α) (rep i₀).1.Carrier
      instM.toPseudoMetricSpace inferInstance = 0 := by
    have hmk : @Metric.GHCloud.mkOfFinite X₀ _ (X₀ ⊕ α) instM ⟨.inl x₀⟩
        (correspondenceEGHDist_attachDiscrete_lt_top x₀ α) =
        Metric.GHCloud.mkOfFinite (rep i₀).1.Carrier (rep i₀).2 := by
      exact (e.symm_apply_apply c).symm.trans (hrep i₀).symm
    exact (@Metric.GHCloud.mkOfFinite_eq_iff X₀ _ (X₀ ⊕ α) (rep i₀).1.Carrier
      instM ⟨.inl x₀⟩ _ _ _ _).mp hmk
  obtain ⟨g, hg⟩ := @exists_inj_nat_fun_of_correspondenceEGHDist_eq_zero (rep i₀).1.Carrier (X₀ ⊕ α)
    inferInstance instM
    ((@Metric.correspondenceEGHDist_comm (rep i₀).1.Carrier (X₀ ⊕ α)
      inferInstance instM.toPseudoMetricSpace).trans hzero)
  let emb : α → S := fun s ↦ ⟨i₀, g (.inr s)⟩
  have hemb : Function.Injective emb := fun s₁ s₂ h ↦ by
    have h1 : g (.inr s₁) = g (.inr s₂) := eq_of_heq (Sigma.mk.inj h).2
    exact Sum.inr.inj (hg h1)
  exact Function.cantor_injective emb hemb

/-- Every Gromov–Hausdorff cloud `Metric.GHCloud.{u} X₀` of a nonempty metric space `X₀` is
nontrivial (`Nontrivial`), so `lipschitzEDist_eq_iInf_biLipschitzHomeomorph` applies directly to
clouds. -/
theorem nontrivial_ghCloud (X₀ : Type u) [MetricSpace X₀] [Nonempty X₀] :
    Nontrivial (Metric.GHCloud.{u} X₀) := by
  by_contra! hsub
  exact not_small_ghCloud X₀
    ⟨PUnit.{u + 1}, ⟨⟨fun _ ↦ PUnit.unit, fun _ ↦ Metric.GHCloud.basepoint,
      fun _ ↦ Subsingleton.elim _ _, fun ⟨⟩ ↦ rfl⟩⟩⟩

private noncomputable def ghCloudToOrdinalMetric {X₀ : Type u} [MetricSpace X₀]
    (c : Metric.GHCloud.{u} X₀) : Σ α : Ordinal.{u}, (α.ToType → α.ToType → ℝ) :=
  let M := (Quotient.out c).1.Carrier
  let α := (Cardinal.mk M).ord
  let e : α.ToType ≃ M := (Cardinal.eq.mp ((Cardinal.mk_toType α).trans (Cardinal.card_ord _))).some
  ⟨α, fun x y ↦ dist (e x) (e y)⟩

private lemma sigma_ordinal_metric_eq {α₁ α₂ : Ordinal.{u}}
    {f₁ : α₁.ToType → α₁.ToType → ℝ} {f₂ : α₂.ToType → α₂.ToType → ℝ}
    (h : (⟨α₁, f₁⟩ : Σ α : Ordinal.{u}, (α.ToType → α.ToType → ℝ)) = ⟨α₂, f₂⟩) :
    ∃ ec : α₁.ToType ≃ α₂.ToType, ∀ x y, f₂ (ec x) (ec y) = f₁ x y := by
  cases h
  exact ⟨Equiv.refl _, fun _ _ ↦ rfl⟩

private lemma injective_ghCloudToOrdinalMetric {X₀ : Type u} [MetricSpace X₀] :
    Function.Injective (ghCloudToOrdinalMetric (X₀ := X₀)) := by
  intro c₁ c₂ h
  dsimp only [ghCloudToOrdinalMetric] at h
  obtain ⟨ec, hec⟩ := sigma_ordinal_metric_eq h
  let e₁ : (Cardinal.mk (Quotient.out c₁).1.Carrier).ord.ToType ≃ (Quotient.out c₁).1.Carrier :=
    (Cardinal.eq.mp ((Cardinal.mk_toType _).trans (Cardinal.card_ord _))).some
  let e₂ : (Cardinal.mk (Quotient.out c₂).1.Carrier).ord.ToType ≃ (Quotient.out c₂).1.Carrier :=
    (Cardinal.eq.mp ((Cardinal.mk_toType _).trans (Cardinal.card_ord _))).some
  let iso : (Quotient.out c₁).1.Carrier ≃ᵢ (Quotient.out c₂).1.Carrier :=
    ⟨e₁.symm.trans (ec.trans e₂), Isometry.of_dist_eq fun x y ↦ by
      change dist (e₂ (ec (e₁.symm x))) (e₂ (ec (e₁.symm y))) = dist x y
      have hxy := hec (e₁.symm x) (e₁.symm y)
      rw [e₁.apply_symm_apply, e₁.apply_symm_apply] at hxy
      exact hxy⟩
  have hzero : Metric.correspondenceEGHDist (Quotient.out c₁).1.Carrier
      (Quotient.out c₂).1.Carrier = 0 :=
    Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv iso
  rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
  exact Quotient.sound (s := Metric.ghCloudSetoid X₀) hzero

/-- Cardinality of every Gromov–Hausdorff cloud in universe `u`: for every nonempty metric space
`X₀ : Type u`, `Cardinal.mk (Metric.GHCloud.{u} X₀) = Cardinal.univ.{u, u + 1}`. -/
theorem cardinal_ghCloud_eq_univ (X₀ : Type u) [MetricSpace X₀] [Nonempty X₀] :
    Cardinal.mk (Metric.GHCloud.{u} X₀) = Cardinal.univ.{u, u + 1} := by
  refine le_antisymm ?_ ?_
  · have haleph : Cardinal.aleph0.{u + 1} ≤ Cardinal.univ.{u, u + 1} := by
      have hlt := (Cardinal.lt_univ.mpr ⟨Cardinal.aleph0.{u}, rfl⟩).le
      rwa [Cardinal.lift_aleph0] at hlt
    calc Cardinal.mk (Metric.GHCloud.{u} X₀)
      _ ≤ Cardinal.mk (Σ α : Ordinal.{u}, (α.ToType → α.ToType → ℝ)) :=
        Cardinal.mk_le_of_injective injective_ghCloudToOrdinalMetric
      _ = Cardinal.sum.{u + 1, u + 1} fun α : Ordinal.{u} ↦
            Cardinal.lift.{u + 1, u} (Cardinal.mk (Ordinal.ToType α → Ordinal.ToType α → ℝ)) := by
        rw [Cardinal.mk_sigma.{u, u + 1}, ← Cardinal.lift_sum, Cardinal.lift_id]
      _ ≤ Cardinal.sum.{u + 1, u + 1} fun _ : Ordinal.{u} ↦ Cardinal.univ.{u, u + 1} :=
        Cardinal.sum_le_sum.{u + 1, u + 1}
          (fun α : Ordinal.{u} ↦
            Cardinal.lift.{u + 1, u} (Cardinal.mk (Ordinal.ToType α → Ordinal.ToType α → ℝ)))
          (fun _ : Ordinal.{u} ↦ Cardinal.univ.{u, u + 1}) fun α ↦
          (Cardinal.lt_univ.mpr ⟨Cardinal.mk (Ordinal.ToType α → Ordinal.ToType α → ℝ), rfl⟩).le
      _ = Cardinal.lift.{u + 1, u + 1} (Cardinal.mk Ordinal.{u}) *
            Cardinal.lift.{u + 1, u + 1} Cardinal.univ.{u, u + 1} := Cardinal.sum_const _ _
      _ = Cardinal.univ.{u, u + 1} * Cardinal.univ.{u, u + 1} := by
        rw [Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_ordinal]
      _ = Cardinal.univ.{u, u + 1} := Cardinal.mul_eq_self haleph
  · by_contra! hlt
    obtain ⟨c', hc'⟩ := Cardinal.lt_univ.mp hlt
    have hmk : Cardinal.mk (Metric.GHCloud.{u} X₀) = Cardinal.mk (ULift.{u + 1} c'.out) := by
      rw [Cardinal.mk_uLift, Cardinal.mk_out, hc']
    obtain ⟨e⟩ := Cardinal.eq.mp hmk
    exact not_small_ghCloud X₀ ⟨c'.out, ⟨e.trans Equiv.ulift⟩⟩

/-- Existence of a bijection between any two Gromov–Hausdorff clouds in the same universe
(Corollary `\ref{cor: cloud-bijection}`). -/
theorem cloud_bijection (X₀ Y₀ : Type u) [MetricSpace X₀] [Nonempty X₀]
    [MetricSpace Y₀] [Nonempty Y₀] :
    Nonempty (Metric.GHCloud.{u} X₀ ≃ Metric.GHCloud.{u} Y₀) :=
  Cardinal.eq.mp ((cardinal_ghCloud_eq_univ X₀).trans (cardinal_ghCloud_eq_univ Y₀).symm)

end CloudCardinality

end Papers.arxiv_2510_22696
