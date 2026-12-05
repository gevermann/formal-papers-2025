module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosio Beshkov, "A Quotient Homology Theory
   of Representation in Neural Networks", arXiv:2502.01360 (v4),
   https://arxiv.org/abs/2502.01360. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Topology.Homotopy.Contractible
public import Papers.arxiv_2502_01360.Defs

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.Topology.Homotopy.Cube.Basic
import TauCeti.Topology.MappingSpace.Sphere.LoopFamily
import TauCeti.Topology.Sphere.StandardCircle

/-!
# Disproofs of the Convex and Contractible Overlap Homology Theorems

Formal disproofs (under standard Lean axioms) of `Theorem \ref{Convex homology theorem}`
(`main.tex:219-222`), `Theorem \ref{Convex homology proof}` (`main.tex:531-534`), the Vietoris-Begle
compact-metric and contractible-intersection heuristic (`main.tex:587`), and the coarse-overlap
homotopy claim (`\label{coarse overlap decomp}`, `main.tex:593-600`) for `arXiv:2502.01360v4`.
Note that in `v4` (`main.tex:533`), the authors removed `(or more generally - contractible)` from
`Theorem \ref{Convex homology proof}`, while retaining the Vietoris-Begle / contractible-fiber
heuristic at `main.tex:587`.

## Mathematical counterexamples

1. **1D piecewise-linear fold (`foldParams2` on `foldInterval = [-1, 2]`)**:
   - `M = [-1, 2] ⊂ ℝ¹` is a compact 1-manifold with boundary (`IsCompact`, `M ≃ₜ Set.Icc (-1) 2`,
     `IsManifold (𝓡∂ 1) ⊤ (Set.Icc (-1) 2)`).
   - The two-layer `[1, 2, 1]` ReLU MLP `Φ(x) = max 0 (-x) + max 0 (x - 1)` has supporting
     hyperplanes `H = {{x = 0}, {x = 1}}` in general position (`IsGeneralPosition H`) and convex,
     contractible intersections `M ∩ G^2_J` for every global codeword `J`.
   - Yet `Φ(M) ≃ₜ [0, 1]` is contractible (`H₁(Φ(M); k) = 0`), whereas `M / O_Φ` (identifying
     `x ∈ [-1, 0)` with `1 - x ∈ (1, 2]` while keeping `[0, 1]` uncollapsed) admits a continuous
     retract pair `S¹ → M / O_Φ → S¹` homotopic to `id_{S¹}`, forcing `H₁(M / O_Φ; k) ≠ 0` for
     every nontrivial commutative ring `k` (`convex_homology_theorem_refuted`), refuting both
     `Theorem \ref{Convex homology theorem}` and `v4`'s `Theorem \ref{Convex homology proof}`.
   - Moreover, `M / O_Φ` is not Hausdorff (`not_t2Space_foldInterval_quotient`), refuting the
     compact-metric assumption in the Vietoris-Begle heuristic (`main.tex:587`).
   - Replacing `L = 2` with a 3-layer network `foldParams3` (`[1, 2, 1, 1]`) at hidden ReLU layer
     `l = 2 < 3` yields the same counterexample (`convex_homology_hidden_layer_refuted`), and
     passing to the coarser overlap `coarseOverlapSetoid` refutes the coarse-overlap homology
     claim (`coarse_overlap_homology_refuted`).
2. **2D closed halfspaces with contractible intersections (`closedFoldDomain`)**:
   - Even when the half-open global codeword partition `G^l_J` is replaced by closed
     H-representation halfspaces `P₀ = {p | p 0 ≤ 0}` and `P₁ = {p | 0 ≤ p 0}` (hyperplane
     `{p 0 = 0}` in general position) intersecting a compact domain `M₂ ⊂ ℝ²` in two closed
     contractible U-regions `M₂ ∩ P₀` and `M₂ ∩ P₁`, the ReLU MLP `Φ(p) = max 0 (p 0)` maps `M₂`
     onto `[0, 2]` (`H₁ = 0`) while `M₂ / O_Φ` retracts onto `S¹`
     (`convex_homology_closed_contractible_refuted`), refuting the closed-polyhedra /
     contractible-intersection heuristic (`main.tex:587`).

## Source correspondence

Compiled `main.tex`:
- Standing hypothesis non-vacuity: `convex_overlap_standing_nonvacuity`.
- `Theorem \ref{Convex homology theorem}` (`main.tex:219-222`) & `Theorem \ref{Convex homology
  proof}` (`main.tex:531-534`, with `(or more generally - contractible)` removed in `v4`):
  `convex_homology_theorem_refuted`, `convex_homology_hidden_layer_refuted`.
- Vietoris-Begle compact-metric & contractible-intersection heuristic (`main.tex:587`):
  `not_t2Space_foldInterval_quotient`, `convex_homology_closed_contractible_refuted`.
- Coarse overlap homotopy/homology claim (`\label{coarse overlap decomp}`,
  `main.tex:593-600`): `coarse_overlap_homology_refuted`.

## Source notes

- Theorems `Convex homology theorem` (`main.tex:219-222`), `Convex homology proof`
  (`main.tex:531-534`, where `v4` removed `(or more generally - contractible)` at `main.tex:533`),
  the Vietoris-Begle compact-metric / contractible-fiber heuristic (`main.tex:587`), and the
  coarse-overlap claim (`\label{coarse overlap decomp}`, `main.tex:593-600`) are irreparably
  false under all standing hypotheses: `M / O_Φ` need not be Hausdorff, and the piecewise
  deformation retraction `F` (`main.tex:572-579`) need not be continuous where rank-deficient
  regions border overlaps.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Matrix Metric Set Topology
open scoped Manifold unitInterval

namespace Papers.arxiv_2502_01360

open TauCeti.Neuromanifold

/-! ### 1. Shared Topological Contraction & Homology Contradiction Helpers -/

private theorem isEmpty_homology_iso_of_retract_and_contractible
    {k : Type} [CommRing k] [Nontrivial k]
    {Q Y : Type} [TopologicalSpace Q] [TopologicalSpace Y]
    (s : C(TauCeti.Sphere1, Q)) (r : C(Q, TauCeti.Sphere1))
    (H : (r.comp s).Homotopic (.id TauCeti.Sphere1))
    [ContractibleSpace Y] :
    IsEmpty (((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
        (TopCat.of Y) ≅
      ((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
        (TopCat.of Q)) := by
  refine ⟨fun iso ↦ ?_⟩
  have hzero : IsZero
      (((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
        (TopCat.of Y)) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of k k) (TopCat.of Y)
      one_ne_zero
  have hsub : Subsingleton
      (((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
        (TopCat.of Y)) :=
    ModuleCat.isZero_iff_subsingleton.mp hzero
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1 := finrank_euclideanSpace_fin
  have hfin : Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
        (TopCat.of TauCeti.Sphere1)) = 1 := by
    have h := ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ
      (k := k) (M := ModuleCat.of k k) hE 1
    simpa [Module.finrank_self] using h
  have hntS : Nontrivial
      (((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
        (TopCat.of TauCeti.Sphere1)) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsubS
    rw [Module.finrank_zero_of_subsingleton] at hfin
    exact zero_ne_one hfin
  have hinj : Function.Injective (ContinuousMap.singularHomologyMap k 1 s) :=
    ContinuousMap.injective_singularHomologyMap_of_homotopic_comp_id k 1 H
  have hntS' :
      Nontrivial (((TauCeti.singularChains k).obj (TopCat.of TauCeti.Sphere1)).homology 1) :=
    hntS
  have hntQ : Nontrivial
      (((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
        (TopCat.of Q)) :=
    @Function.Injective.nontrivial _ _ hntS' _ hinj
  have hntY : Nontrivial
      (((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
        (TopCat.of Y)) :=
    @Function.Injective.nontrivial _ _ hntQ _ iso.toLinearEquiv.symm.injective
  obtain ⟨a, b, hab⟩ := hntY
  exact hab (Subsingleton.elim a b)

private theorem isGeneralPosition_foldHyperplanes_aux
    (H : Fin 2 → Set (Fin 1 → ℝ))
    (h0 : ∀ x, x ∈ H 0 ↔ x 0 = 0)
    (h1 : ∀ x, x ∈ H 1 ↔ x 0 = 1) :
    IsGeneralPosition H := by
  rw [isGeneralPosition_def]
  intro s
  constructor
  · intro hs
    have hsub : s = ∅ ∨ s = {0} ∨ s = {1} := by
      have hcard : s.card ≤ 1 := hs
      rcases Finset.card_le_one_iff_subset_singleton.mp hcard with ⟨a, ha⟩
      fin_cases a
      · exact (Finset.subset_singleton_iff.mp ha).imp id Or.inl
      · rcases Finset.subset_singleton_iff.mp ha with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
    rcases hsub with rfl | rfl | rfl
    · refine ⟨0, by simp, ?_⟩
      have hv : vectorSpan ℝ (⋂ i ∈ (∅ : Finset (Fin 2)), H i) = ⊤ := by
        rw [eq_top_iff]
        intro v _
        rw [vectorSpan_def]
        exact Submodule.subset_span ⟨v, by simp, 0, by simp, by simp⟩
      rw [hv, finrank_top]
      simp
    · refine ⟨fun _ ↦ 0, ?_, ?_⟩
      · simp [h0]
      · have heq : (⋂ i ∈ ({0} : Finset (Fin 2)), H i) = {fun _ ↦ (0 : ℝ)} := by
          ext x
          simp only [Finset.mem_singleton, iInter_iInter_eq_left, h0, mem_singleton_iff]
          exact ⟨fun hx ↦ funext fun i ↦ by fin_cases i; exact hx, fun hx ↦ by simp [hx]⟩
        rw [heq]
        simp [vectorSpan_singleton]
    · refine ⟨fun _ ↦ 1, ?_, ?_⟩
      · simp [h1]
      · have heq : (⋂ i ∈ ({1} : Finset (Fin 2)), H i) = {fun _ ↦ (1 : ℝ)} := by
          ext x
          simp only [Finset.mem_singleton, iInter_iInter_eq_left, h1, mem_singleton_iff]
          exact ⟨fun hx ↦ funext fun i ↦ by fin_cases i; exact hx, fun hx ↦ by simp [hx]⟩
        rw [heq]
        simp [vectorSpan_singleton]
  · intro hs
    have hm0 : (0 : Fin 2) ∈ s := by
      by_contra hn
      have hsub : s ⊆ {1} := fun i hi ↦ by fin_cases i <;> simp_all
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hle
      omega
    have hm1 : (1 : Fin 2) ∈ s := by
      by_contra hn
      have hsub : s ⊆ {0} := fun i hi ↦ by fin_cases i <;> simp_all
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hle
      omega
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro hx
    have hx0 := (h0 x).mp (hx 0 hm0)
    have hx1 := (h1 x).mp (hx 1 hm1)
    linarith

/-! ### 2. Main 1D Fold Counterexample (`[-1, 2]` with `max 0 (-x) + max 0 (x - 1)`) -/

/-- Compact 1-manifold with boundary `M = [-1, 2] ⊂ ℝ¹` used in the overlap-homology refutations. -/
def foldInterval : Set (Fin 1 → ℝ) :=
  {x | x 0 ∈ Set.Icc (-1 : ℝ) 2}

theorem foldInterval_def : foldInterval = {x | x 0 ∈ Set.Icc (-1 : ℝ) 2} := by rfl

@[simp] theorem mem_foldInterval_iff {x : Fin 1 → ℝ} :
    x ∈ foldInterval ↔ x 0 ∈ Set.Icc (-1 : ℝ) 2 := by rfl

/-- Layer-width specification `[1, 2, 1]` for `x ↦ max 0 (-x) + max 0 (x - 1)`. -/
abbrev foldWidth2 : Fin 3 → ℕ :=
  fun i ↦ (if i.val = 1 then 1 else 0) + 1

/-- Parameters implementing `Φ(x) = max 0 (-x) + max 0 (x - 1)` on `ℝ¹`. -/
def foldParams2 : (reluSpec foldWidth2).Parameters
  | ⟨0, _⟩ => (Matrix.of ![![(-1 : ℝ)], ![1]], ![0, -1])
  | ⟨1, _⟩ => (Matrix.of ![![(1 : ℝ), 1]], ![0])

/-- Supporting hyperplanes `{x | -x 0 = 0}` and `{x | x 0 = 1}` of `foldParams2`. -/
def foldHyperplanes : Fin 2 → Set (Fin 1 → ℝ) :=
  fun i ↦ if i = 0 then affineHyperplane ![-1] 0 else affineHyperplane ![1] 1

theorem foldHyperplanes_def :
    foldHyperplanes =
      fun i : Fin 2 ↦ if i = 0 then affineHyperplane ![-1] 0 else affineHyperplane ![1] 1 := by
  rfl

private theorem fold2_evalPrefix_one (x : Fin 1 → ℝ) :
    (reluSpec foldWidth2).evalPrefix foldParams2 x 1 = ![max 0 (-x 0), max 0 (x 0 - 1)] := by
  have hact0 : (reluSpec foldWidth2).layerActivation 0 = fun t ↦ max 0 t :=
    reluSpec_layerActivation_of_lt foldWidth2 0 (by decide)
  change (reluSpec foldWidth2).evalPrefix foldParams2 x (0 : Fin 2).succ = _
  rw [MLPSpec.evalPrefix_succ, hact0]
  simp only [Fin.castSucc_zero, MLPSpec.evalPrefix_zero]
  ext r
  fin_cases r <;>
    simp [foldParams2, foldWidth2, Matrix.mulVec, dotProduct, sub_eq_add_neg]

private theorem fold2_realize_apply (x : Fin 1 → ℝ) :
    (reluSpec foldWidth2).realize foldParams2 x 0 = max 0 (-x 0) + max 0 (x 0 - 1) := by
  rw [MLPSpec.realize_succ]
  have h1 := fold2_evalPrefix_one x
  change ((foldParams2 1).1 *ᵥ
    (reluSpec foldWidth2).evalPrefix foldParams2 x 1 + (foldParams2 1).2) 0 = _
  rw [h1]
  simp [foldParams2]

private theorem foldInterval_isCompact : IsCompact foldInterval := by
  have heq : foldInterval = (fun t : ℝ ↦ fun _ ↦ t) '' Set.Icc (-1 : ℝ) 2 := by
    ext x
    simp only [mem_foldInterval_iff, mem_image]
    constructor
    · intro hx; exact ⟨x 0, hx, funext fun i ↦ by fin_cases i; rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ht
  rw [heq]
  exact isCompact_Icc.image (by fun_prop)

private theorem foldInterval_homeo_Icc : Nonempty (foldInterval ≃ₜ Set.Icc (-1 : ℝ) 2) :=
  ⟨{ toFun := fun x ↦ ⟨x.1 0, x.2⟩
     invFun := fun t ↦ ⟨fun _ ↦ t.1, t.2⟩
     left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
     right_inv := fun t ↦ Subtype.ext rfl
     continuous_toFun := (continuous_apply 0).comp continuous_subtype_val |>.subtype_mk _
     continuous_invFun := Continuous.subtype_mk (by fun_prop) _ }⟩

private theorem foldInterval_convex : Convex ℝ foldInterval :=
  fun _ hx _ hy _ _ ha hb hab ↦ (convex_Icc (-1 : ℝ) 2) hx hy ha hb hab

private theorem isGeneralPosition_foldHyperplanes : IsGeneralPosition foldHyperplanes := by
  refine isGeneralPosition_foldHyperplanes_aux foldHyperplanes ?_ ?_
  · intro x
    simp [foldHyperplanes, mem_affineHyperplane_iff, dotProduct]
  · intro x
    simp [foldHyperplanes, mem_affineHyperplane_iff, dotProduct]

private theorem fold2_realize_mem_Icc {x : foldInterval} :
    (reluSpec foldWidth2).realize foldParams2 x.1 0 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [fold2_realize_apply]
  have hx0 := x.2.1
  have hx1 := x.2.2
  constructor
  · positivity
  · rcases le_total (x.1 0) 0 with hle | hge
    · have h1 : max 0 (-x.1 0) = -x.1 0 := max_eq_right (by linarith)
      have h2 : max 0 (x.1 0 - 1) = 0 := max_eq_left (by linarith)
      linarith
    · have h1 : max 0 (-x.1 0) = 0 := max_eq_left (by linarith)
      have h2 : max 0 (x.1 0 - 1) ≤ 1 := max_le (by norm_num) (by linarith)
      linarith

private theorem fold2_range_contractible :
    ContractibleSpace
      (Set.range fun x : foldInterval ↦ (reluSpec foldWidth2).realize foldParams2 x.1) := by
  let f : foldInterval → Fin 1 → ℝ := fun x ↦ (reluSpec foldWidth2).realize foldParams2 x.1
  let hto : ∀ y : Set.range f, y.1 0 ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ by
    rcases y.2 with ⟨x, hx⟩
    rw [← hx]
    exact fold2_realize_mem_Icc
  let hinv : ∀ t : Set.Icc (0 : ℝ) 1, (fun _ : Fin 1 ↦ t.1) ∈ Set.range f := fun t ↦ by
    refine ⟨⟨fun _ ↦ -t.1, ?_⟩, ?_⟩
    · simp only [mem_foldInterval_iff, Set.mem_Icc]
      constructor <;> linarith [t.2.1, t.2.2]
    · ext r
      fin_cases r
      change (reluSpec foldWidth2).realize foldParams2 (fun _ ↦ -t.1) 0 = t.1
      rw [fold2_realize_apply, neg_neg, max_eq_right t.2.1, max_eq_left (by linarith [t.2.1]),
        add_zero]
  let e : Set.range f ≃ₜ Set.Icc (0 : ℝ) 1 :=
    { toFun := fun y ↦ ⟨y.1 0, hto y⟩
      invFun := fun t ↦ ⟨fun _ ↦ t.1, hinv t⟩
      left_inv := fun y ↦ by ext r; fin_cases r; rfl
      right_inv := fun t ↦ by ext; rfl
      continuous_toFun := Continuous.subtype_mk
        ((continuous_apply 0).comp continuous_subtype_val) hto
      continuous_invFun := Continuous.subtype_mk
        (continuous_pi fun _ ↦ continuous_subtype_val) hinv }
  have hIcc : ContractibleSpace (Set.Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  exact e.contractibleSpace

private theorem fold2_realize_eq_zero_iff (x : foldInterval) :
    (reluSpec foldWidth2).realize foldParams2 x.1 0 = 0 ↔ 0 ≤ x.1 0 ∧ x.1 0 ≤ 1 := by
  rw [fold2_realize_apply]
  have h1 : 0 ≤ max 0 (-x.1 0) := le_max_left _ _
  have h2 : 0 ≤ max 0 (x.1 0 - 1) := le_max_left _ _
  constructor
  · intro hsum
    have ha : max 0 (-x.1 0) = 0 := by linarith
    have hb : max 0 (x.1 0 - 1) = 0 := by linarith
    have ha' : -x.1 0 ≤ 0 := max_eq_left_iff.mp ha
    have hb' : x.1 0 - 1 ≤ 0 := max_eq_left_iff.mp hb
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1'⟩
    rw [max_eq_left (by linarith), max_eq_left (by linarith), add_zero]

private theorem fold2_not_Icc_of_multi_image {x : foldInterval}
    {S : Finset ((j : Fin 2) → Fin (foldWidth2 ⟨j.val + 1, by omega⟩) → Bool)}
    (hc : 1 < S.card)
    (hm : ∀ i ∈ S, (reluSpec foldWidth2).realize foldParams2 x.1 ∈
      (fun y : foldInterval ↦ (reluSpec foldWidth2).realize foldParams2 y.1) ''
        {y : foldInterval | y.1 ∈ globalCodewordSet (reluSpec foldWidth2) foldParams2 2 le_rfl
          foldInterval i}) :
    ¬ (0 ≤ x.1 0 ∧ x.1 0 ≤ 1) := by
  intro hx01
  have hfx0 : (reluSpec foldWidth2).realize foldParams2 x.1 0 = 0 :=
    (fold2_realize_eq_zero_iff x).mpr hx01
  have heq_code : ∀ J ∈ S, J = globalCodeword (reluSpec foldWidth2) foldParams2 2 le_rfl x.1 := by
    intro J hJ
    obtain ⟨y, hyG, hyf⟩ := hm J hJ
    have hfy0 : (reluSpec foldWidth2).realize foldParams2 y.1 0 = 0 := by
      rw [← hfx0]
      exact congrFun hyf 0
    have hy01 := (fold2_realize_eq_zero_iff y).mp hfy0
    have hyG' : y.1 ∈ globalCodewordSet (reluSpec foldWidth2) foldParams2 2 le_rfl foldInterval J :=
      hyG
    rw [mem_globalCodewordSet_iff] at hyG'
    rw [← hyG'.2]
    funext j r
    fin_cases j
    · simp only [globalCodeword_apply, localCodeword_apply]
      change codewordSign ((reluSpec foldWidth2).evalPrefix foldParams2 y.1 1 r) =
        codewordSign ((reluSpec foldWidth2).evalPrefix foldParams2 x.1 1 r)
      rw [fold2_evalPrefix_one, fold2_evalPrefix_one]
      fin_cases r
      · change codewordSign (max 0 (-y.1 0)) = codewordSign (max 0 (-x.1 0))
        rw [codewordSign_max_zero, codewordSign_max_zero,
          codewordSign_eq_false.mpr (by linarith), codewordSign_eq_false.mpr (by linarith)]
      · change codewordSign (max 0 (y.1 0 - 1)) = codewordSign (max 0 (x.1 0 - 1))
        rw [codewordSign_max_zero, codewordSign_max_zero,
          codewordSign_eq_false.mpr (by linarith), codewordSign_eq_false.mpr (by linarith)]
    · fin_cases r
      simp only [globalCodeword_apply, localCodeword_apply]
      change codewordSign ((reluSpec foldWidth2).evalPrefix foldParams2 y.1 (Fin.last 2) 0) =
        codewordSign ((reluSpec foldWidth2).evalPrefix foldParams2 x.1 (Fin.last 2) 0)
      rw [← MLPSpec.realize_def, ← MLPSpec.realize_def, hfx0, hfy0]
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hc
  exact hne ((heq_code i₁ hi₁).trans (heq_code i₂ hi₂).symm)

private def gFold : C(foldInterval, TauCeti.Sphere1) :=
  TauCeti.circleLoop.comp
    ⟨fun x _ ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (x.1 0), by
      refine continuous_pi fun _ ↦ ?_
      exact continuous_projIcc.comp ((continuous_apply 0).comp continuous_subtype_val)⟩

private theorem gFold_eq_east_of_not_Icc {x : foldInterval} (hx : ¬ (0 ≤ x.1 0 ∧ x.1 0 ≤ 1)) :
    gFold x = TauCeti.Sphere1.east := by
  dsimp only [gFold, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [TauCeti.circleLoop_eq_east_iff, Cube.boundary_fin_one_iff]
  rcases lt_or_ge (x.1 0) 0 with hlt | hge
  · left
    exact Set.projIcc_of_le_left zero_le_one hlt.le
  · right
    have hgt : 1 < x.1 0 := by
      by_contra hle
      exact hx ⟨hge, not_lt.mp hle⟩
    exact Set.projIcc_of_right_le zero_le_one hgt.le

private def sFoldPath : C(Unit × I, foldInterval) where
  toFun p := ⟨fun _ ↦ -1 + 3 * (p.2 : ℝ), by
    simp only [mem_foldInterval_iff, Set.mem_Icc]
    have h0 := p.2.2.1
    have h1 := p.2.2.2
    constructor <;> linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun _ ↦ ?_) _
    fun_prop

private theorem fold2_endpoints_overlap :
    (overlapSetoid (fun x : foldInterval ↦ (reluSpec foldWidth2).realize foldParams2 x.1)
      (fun J ↦ {x : foldInterval | x.1 ∈ globalCodewordSet (reluSpec foldWidth2) foldParams2 2
        le_rfl foldInterval J})).r (sFoldPath ((), 0)) (sFoldPath ((), 1)) := by
  let f : foldInterval → Fin 1 → ℝ := fun x ↦ (reluSpec foldWidth2).realize foldParams2 x.1
  let G : ((j : Fin 2) → Fin (foldWidth2 ⟨j.val + 1, by omega⟩) → Bool) → Set foldInterval :=
    fun J ↦ {x : foldInterval | x.1 ∈ globalCodewordSet (reluSpec foldWidth2) foldParams2 2
      le_rfl foldInterval J}
  rw [overlapSetoid_iff]
  right
  have hf_eq : f (sFoldPath ((), 0)) = f (sFoldPath ((), 1)) := by
    ext r
    fin_cases r
    change (reluSpec foldWidth2).realize foldParams2 (fun _ ↦ -1 + 3 * ((0 : I) : ℝ)) 0 =
      (reluSpec foldWidth2).realize foldParams2 (fun _ ↦ -1 + 3 * ((1 : I) : ℝ)) 0
    rw [fold2_realize_apply, fold2_realize_apply]
    norm_num
  refine ⟨hf_eq, (isOverlapPoint_iff_exists_ne f G _).mpr ?_⟩
  let Jneg := globalCodeword (reluSpec foldWidth2) foldParams2 2 le_rfl (sFoldPath ((), 0)).1
  let Jpos := globalCodeword (reluSpec foldWidth2) foldParams2 2 le_rfl (sFoldPath ((), 1)).1
  have hne : Jneg ≠ Jpos := by
    intro h
    have hc := congrFun (congrFun h 0) 0
    simp only [Jneg, Jpos, globalCodeword_apply, localCodeword_apply, sFoldPath,
      ContinuousMap.coe_mk] at hc
    change codewordSign ((reluSpec foldWidth2).evalPrefix foldParams2 _ 1 0) =
      codewordSign ((reluSpec foldWidth2).evalPrefix foldParams2 _ 1 0) at hc
    rw [fold2_evalPrefix_one, fold2_evalPrefix_one] at hc
    norm_num at hc
    rw [codewordSign_eq_true.mpr (by norm_num), codewordSign_eq_false.mpr (by norm_num)] at hc
    exact Bool.false_ne_true hc.symm
  refine ⟨Jneg, Jpos, hne, ?_, ?_⟩
  · refine ⟨sFoldPath ((), 0), ?_, rfl⟩
    change (sFoldPath ((), 0)).1 ∈ globalCodewordSet (reluSpec foldWidth2) foldParams2 2 le_rfl
      foldInterval Jneg
    rw [mem_globalCodewordSet_iff]
    exact ⟨(sFoldPath ((), 0)).2, rfl⟩
  · refine ⟨sFoldPath ((), 1), ?_, hf_eq.symm⟩
    change (sFoldPath ((), 1)).1 ∈ globalCodewordSet (reluSpec foldWidth2) foldParams2 2 le_rfl
      foldInterval Jpos
    rw [mem_globalCodewordSet_iff]
    exact ⟨(sFoldPath ((), 1)).2, rfl⟩

private def retractHomotopyGrid : C(I × I, TauCeti.Sphere1) where
  toFun p := TauCeti.circleLoop fun _ ↦
    Set.Icc.convexComb (Set.projIcc (0 : ℝ) 1 zero_le_one (-1 + 3 * (p.2 : ℝ))) p.2 p.1
  continuous_toFun := by
    refine TauCeti.circleLoop.continuous.comp (continuous_pi fun _ ↦ ?_)
    refine Continuous.subtype_mk ?_ _
    have hproj : Continuous fun p : I × I ↦
        (Set.projIcc (0 : ℝ) 1 zero_le_one (-1 + 3 * (p.2 : ℝ)) : ℝ) :=
      continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
    fun_prop

private theorem retractHomotopyGrid_endpoints (τ : I) :
    retractHomotopyGrid (τ, 0) = retractHomotopyGrid (τ, 1) := by
  have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one (-1 + 3 * ((0 : I) : ℝ)) = 0 := by
    apply Set.projIcc_of_le_left zero_le_one
    norm_num
  have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (-1 + 3 * ((1 : I) : ℝ)) = 1 := by
    apply Set.projIcc_of_right_le zero_le_one
    norm_num
  have hlhs : retractHomotopyGrid (τ, 0) = TauCeti.Sphere1.east := by
    dsimp only [retractHomotopyGrid, ContinuousMap.coe_mk]
    rw [h0, Set.Icc.convexComb_eq, TauCeti.circleLoop_eq_east_iff,
      Cube.boundary_fin_one_iff]
    left
    rfl
  have hrhs : retractHomotopyGrid (τ, 1) = TauCeti.Sphere1.east := by
    dsimp only [retractHomotopyGrid, ContinuousMap.coe_mk]
    rw [h1, Set.Icc.convexComb_eq, TauCeti.circleLoop_eq_east_iff,
      Cube.boundary_fin_one_iff]
    right
    rfl
  exact hlhs.trans hrhs.symm

private theorem fold_quotient_retract_homotopic
    (s_rel : Setoid foldInterval)
    (hs_end : s_rel.r (sFoldPath ((), 0)) (sFoldPath ((), 1)))
    (hg_resp : ∀ x y : foldInterval, s_rel.r x y → gFold x = gFold y) :
    ∃ (s : C(TauCeti.Sphere1, Quotient s_rel)) (r : C(Quotient s_rel, TauCeti.Sphere1)),
      (r.comp s).Homotopic (.id TauCeti.Sphere1) := by
  let sPre : C(Unit × I, Quotient s_rel) :=
    ⟨fun p ↦ Quotient.mk s_rel (sFoldPath p),
      continuous_quotient_mk'.comp sFoldPath.continuous⟩
  have hsPre_end : ∀ u : Unit, sPre (u, 0) = sPre (u, 1) := fun _ ↦ Quotient.sound hs_end
  let s : C(TauCeti.Sphere1, Quotient s_rel) :=
    (TauCeti.circleFamilyLift sPre hsPre_end).comp ⟨fun z ↦ ((), z), by fun_prop⟩
  let r : C(Quotient s_rel, TauCeti.Sphere1) :=
    ⟨Quotient.lift gFold hg_resp, gFold.continuous.quotient_lift hg_resp⟩
  let Hmap := TauCeti.circleFamilyLift retractHomotopyGrid retractHomotopyGrid_endpoints
  refine ⟨s, r, ⟨{ toContinuousMap := Hmap, map_zero_left := ?_, map_one_left := ?_ }⟩⟩
  · intro z
    obtain ⟨t, rfl⟩ := TauCeti.circleLoop_surjective z
    dsimp only [Hmap, r, s, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    change (TauCeti.circleFamilyLift retractHomotopyGrid retractHomotopyGrid_endpoints)
        (0, TauCeti.circleLoop t) =
      Quotient.lift (⇑gFold) hg_resp
        ((TauCeti.circleFamilyLift sPre hsPre_end) ((), TauCeti.circleLoop t))
    rw [TauCeti.circleFamilyLift_apply_circleLoop, TauCeti.circleFamilyLift_apply_circleLoop]
    change retractHomotopyGrid (0, t 0) = gFold (sFoldPath ((), t 0))
    dsimp only [retractHomotopyGrid, ContinuousMap.coe_mk]
    rw [Set.Icc.convexComb_zero]
    rfl
  · intro z
    obtain ⟨t, rfl⟩ := TauCeti.circleLoop_surjective z
    dsimp only [Hmap, ContinuousMap.coe_mk, ContinuousMap.id_apply]
    change (TauCeti.circleFamilyLift retractHomotopyGrid retractHomotopyGrid_endpoints)
        (1, TauCeti.circleLoop t) = TauCeti.circleLoop t
    rw [TauCeti.circleFamilyLift_apply_circleLoop]
    dsimp only [retractHomotopyGrid, ContinuousMap.coe_mk]
    rw [Set.Icc.convexComb_one]
    congr 1
    funext i
    fin_cases i
    rfl

/-- Non-vacuity witness confirming that a compact 1-manifold with boundary `M = [-1, 2]`, the
ReLU MLP `foldParams2`, its supporting hyperplane arrangement `foldHyperplanes` in general
position (`IsGeneralPosition`), and convex/contractible intersections `M ∩ G^2_J` for every global
codeword `J` exist jointly without contradiction. -/
theorem convex_overlap_standing_nonvacuity :
    IsCompact foldInterval ∧
      Nonempty (foldInterval ≃ₜ Set.Icc (-1 : ℝ) 2) ∧
      (let _ : Fact ((-1 : ℝ) < 2) := ⟨by norm_num⟩
       IsManifold (𝓡∂ 1) ⊤ (Set.Icc (-1 : ℝ) 2)) ∧
      IsGeneralPosition foldHyperplanes ∧
      (∀ J : (j : Fin 2) → Fin (foldWidth2 ⟨j.val + 1, by omega⟩) → Bool,
        Convex ℝ (foldInterval ∩
          globalCodewordSet (reluSpec foldWidth2) foldParams2 2 le_rfl Set.univ J)) ∧
      (∀ J : (j : Fin 2) → Fin (foldWidth2 ⟨j.val + 1, by omega⟩) → Bool,
        (foldInterval ∩
          globalCodewordSet (reluSpec foldWidth2) foldParams2 2 le_rfl Set.univ J).Nonempty →
          ContractibleSpace ↥(foldInterval ∩
            globalCodewordSet (reluSpec foldWidth2) foldParams2 2 le_rfl Set.univ J)) := by
  have : Fact ((-1 : ℝ) < 2) := ⟨by norm_num⟩
  have hconv : ∀ J, Convex ℝ (foldInterval ∩
      globalCodewordSet (reluSpec foldWidth2) foldParams2 2 le_rfl Set.univ J) := fun J ↦
    foldInterval_convex.inter (convex_globalCodewordSet_univ foldWidth2 foldParams2 2 le_rfl J)
  exact ⟨foldInterval_isCompact, foldInterval_homeo_Icc, inferInstance,
    isGeneralPosition_foldHyperplanes, hconv, fun J hne ↦ (hconv J).contractibleSpace hne⟩

/-- Refutation of `Theorem \ref{Convex homology theorem}` (`main.tex:219-222`) and `v4`'s
`Theorem \ref{Convex homology proof}` (`main.tex:531-534`, where `v4` removed `(or more
generally - contractible)` at `main.tex:533`): on the compact 1-manifold with boundary
`foldInterval = [-1, 2]` with general-position hyperplanes `foldHyperplanes` and convex (and
nonempty-contractible) intersections `foldInterval ∩ G^2_J` for every global codeword `J`, the
output-layer ReLU MLP `foldParams2` yields `H₁(Φ(M); k) = 0` while `H₁(M / O_Φ; k) ≠ 0` for
every nontrivial commutative ring `k`. -/
theorem convex_homology_theorem_refuted (k : Type) [CommRing k] [Nontrivial k] :
    let f : foldInterval → Fin 1 → ℝ := fun x ↦ (reluSpec foldWidth2).realize foldParams2 x.1
    let G : ((j : Fin 2) → Fin (foldWidth2 ⟨j.val + 1, by omega⟩) → Bool) → Set foldInterval :=
      fun J ↦ {x : foldInterval |
        x.1 ∈ globalCodewordSet (reluSpec foldWidth2) foldParams2 2 le_rfl foldInterval J}
    IsCompact foldInterval ∧
      Nonempty (foldInterval ≃ₜ Set.Icc (-1 : ℝ) 2) ∧
      (let _ : Fact ((-1 : ℝ) < 2) := ⟨by norm_num⟩
       IsManifold (𝓡∂ 1) ⊤ (Set.Icc (-1 : ℝ) 2)) ∧
      IsGeneralPosition foldHyperplanes ∧
      (∀ J, Convex ℝ (foldInterval ∩
        globalCodewordSet (reluSpec foldWidth2) foldParams2 2 le_rfl Set.univ J)) ∧
      IsEmpty (((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
          (TopCat.of (Set.range f)) ≅
        ((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
          (TopCat.of (Quotient (overlapSetoid f G)))) := by
  intro f G
  have hstand := convex_overlap_standing_nonvacuity
  have _ : ContractibleSpace (Set.range f) := fold2_range_contractible
  have hresp : ∀ x y : foldInterval, (overlapSetoid f G).r x y → gFold x = gFold y := by
    intro x y hxy
    rw [overlapSetoid_iff] at hxy
    rcases hxy with rfl | ⟨hfxy, hov⟩
    · rfl
    · rw [isOverlapPoint_def] at hov
      obtain ⟨S, hc, hm⟩ := hov
      have hx : ¬ (0 ≤ x.1 0 ∧ x.1 0 ≤ 1) := fold2_not_Icc_of_multi_image hc hm
      have hy : ¬ (0 ≤ y.1 0 ∧ y.1 0 ≤ 1) := by
        intro hy01
        apply hx
        have hy0 := (fold2_realize_eq_zero_iff y).mpr hy01
        exact (fold2_realize_eq_zero_iff x).mp (by rw [← hy0]; exact congrFun hfxy 0)
      rw [gFold_eq_east_of_not_Icc hx, gFold_eq_east_of_not_Icc hy]
  obtain ⟨s, r, H⟩ :=
    fold_quotient_retract_homotopic (overlapSetoid f G) fold2_endpoints_overlap hresp
  exact ⟨hstand.1, hstand.2.1, hstand.2.2.1, hstand.2.2.2.1, hstand.2.2.2.2.1,
    isEmpty_homology_iso_of_retract_and_contractible s r H⟩

/-- Refutation of the compact-metric claim in the Vietoris-Begle heuristic (`main.tex:587`) on
`foldInterval = [-1, 2]`: `[0]` and `[1]` are distinct in `Quotient (overlapSetoid f G)` (since
`[0, 1]` contains no overlap points), yet every neighborhood of `[0]` contains `[-ε]` and every
neighborhood of `[1]` contains `[1 + ε]` for small `0 < ε < 1`, which are identified because
`Φ(-ε) = ε = Φ(1 + ε)` across distinct regions; hence `Quotient (overlapSetoid f G)` is not
Hausdorff (`¬ T2Space`). -/
theorem not_t2Space_foldInterval_quotient :
    let f : foldInterval → Fin 1 → ℝ := fun x ↦ (reluSpec foldWidth2).realize foldParams2 x.1
    let G : ((j : Fin 2) → Fin (foldWidth2 ⟨j.val + 1, by omega⟩) → Bool) → Set foldInterval :=
      fun J ↦ {x : foldInterval |
        x.1 ∈ globalCodewordSet (reluSpec foldWidth2) foldParams2 2 le_rfl foldInterval J}
    ¬ T2Space (Quotient (overlapSetoid f G)) := by
  intro f G hT2
  let x₀ : foldInterval := ⟨fun _ ↦ 0, by simp [Set.mem_Icc]⟩
  let x₁ : foldInterval := ⟨fun _ ↦ 1, by simp [Set.mem_Icc]⟩
  have hne : Quotient.mk (overlapSetoid f G) x₀ ≠ Quotient.mk (overlapSetoid f G) x₁ := by
    intro heq
    have hrel : (overlapSetoid f G).r x₀ x₁ := Quotient.exact heq
    rw [overlapSetoid_iff] at hrel
    rcases hrel with hx | ⟨_, hov⟩
    · have h01 : x₀.1 0 = x₁.1 0 := congrArg (fun x : foldInterval ↦ x.1 0) hx
      norm_num [x₀, x₁] at h01
    · rw [isOverlapPoint_def] at hov
      obtain ⟨S, hc, hm⟩ := hov
      exact fold2_not_Icc_of_multi_image hc hm (by norm_num [x₀])
  obtain ⟨U, V, hU_open, hV_open, hxU, hxV, hUV⟩ := @t2_separation _ _ hT2 _ _ hne
  let hφ_mem : ∀ t : ℝ, (fun _ : Fin 1 ↦ max (-1 : ℝ) (min 2 t)) ∈ foldInterval := fun t ↦ by
    simp only [mem_foldInterval_iff, Set.mem_Icc]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let φ : C(ℝ, foldInterval) :=
    ⟨fun t ↦ ⟨fun _ ↦ max (-1 : ℝ) (min 2 t), hφ_mem t⟩,
      Continuous.subtype_mk (continuous_pi fun _ ↦ by fun_prop) hφ_mem⟩
  have hcont : Continuous (fun t : ℝ ↦ Quotient.mk (overlapSetoid f G) (φ t)) :=
    (@continuous_coinduced_rng _ _ (Quotient.mk (overlapSetoid f G)) _).comp φ.continuous
  have hpreU : IsOpen ((fun t : ℝ ↦ Quotient.mk (overlapSetoid f G) (φ t)) ⁻¹' U) :=
    hU_open.preimage hcont
  have hpreV : IsOpen ((fun t : ℝ ↦ Quotient.mk (overlapSetoid f G) (φ t)) ⁻¹' V) :=
    hV_open.preimage hcont
  have h0_eq : φ 0 = x₀ := Subtype.ext (funext fun _ ↦ by
    change max (-1 : ℝ) (min 2 0) = 0
    norm_num)
  have h1_eq : φ 1 = x₁ := Subtype.ext (funext fun _ ↦ by
    change max (-1 : ℝ) (min 2 1) = 1
    norm_num)
  have h0U : (0 : ℝ) ∈ (fun t : ℝ ↦ Quotient.mk (overlapSetoid f G) (φ t)) ⁻¹' U := by
    simpa [h0_eq] using hxU
  have h1V : (1 : ℝ) ∈ (fun t : ℝ ↦ Quotient.mk (overlapSetoid f G) (φ t)) ⁻¹' V := by
    simpa [h1_eq] using hxV
  obtain ⟨a, b, h0ab, habU⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hpreU.mem_nhds h0U)
  obtain ⟨c, d, h1cd, hcdV⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hpreV.mem_nhds h1V)
  let ε : ℝ := min (min (-a) (d - 1)) 1 / 2
  have hε_pos : 0 < ε := by
    have ha : 0 < -a := neg_pos.mpr h0ab.1
    have hd : 0 < d - 1 := sub_pos.mpr h1cd.2
    positivity
  have hε_lt_one : ε < 1 := by
    have : min (min (-a) (d - 1)) 1 ≤ 1 := min_le_right _ _
    dsimp only [ε]
    linarith
  have hε_lt_neg_a : ε < -a := by
    have : min (min (-a) (d - 1)) 1 ≤ -a := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [ε]
    linarith [h0ab.1]
  have hε_lt_d_sub : ε < d - 1 := by
    have : min (min (-a) (d - 1)) 1 ≤ d - 1 := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [ε]
    linarith [h1cd.2]
  have hy₀_mem : Quotient.mk (overlapSetoid f G) (φ (-ε)) ∈ U :=
    habU ⟨by linarith, by linarith [h0ab.2]⟩
  have hy₁_mem : Quotient.mk (overlapSetoid f G) (φ (1 + ε)) ∈ V :=
    hcdV ⟨by linarith [h1cd.1], by linarith⟩
  have hy₀_val : (φ (-ε)).1 = fun _ ↦ -ε := funext fun _ ↦ by
    change max (-1 : ℝ) (min 2 (-ε)) = -ε
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hy₁_val : (φ (1 + ε)).1 = fun _ ↦ 1 + ε := funext fun _ ↦ by
    change max (-1 : ℝ) (min 2 (1 + ε)) = 1 + ε
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hf_eq : f (φ (-ε)) = f (φ (1 + ε)) := by
    ext r
    fin_cases r
    change (reluSpec foldWidth2).realize foldParams2 (φ (-ε)).1 0 =
      (reluSpec foldWidth2).realize foldParams2 (φ (1 + ε)).1 0
    rw [hy₀_val, hy₁_val, fold2_realize_apply, fold2_realize_apply]
    rw [neg_neg, max_eq_right hε_pos.le, max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  have hy_rel : (overlapSetoid f G).r (φ (-ε)) (φ (1 + ε)) := by
    rw [overlapSetoid_iff]
    right
    refine ⟨hf_eq, (isOverlapPoint_iff_exists_ne f G (φ (-ε))).mpr ?_⟩
    let J₀ := globalCodeword (reluSpec foldWidth2) foldParams2 2 le_rfl (φ (-ε)).1
    let J₁ := globalCodeword (reluSpec foldWidth2) foldParams2 2 le_rfl (φ (1 + ε)).1
    have hJ_ne : J₀ ≠ J₁ := by
      intro h
      have hc := congrFun (congrFun h 0) 0
      simp only [J₀, J₁, globalCodeword_apply, localCodeword_apply] at hc
      change codewordSign ((reluSpec foldWidth2).evalPrefix foldParams2 (φ (-ε)).1 1 0) =
        codewordSign ((reluSpec foldWidth2).evalPrefix foldParams2 (φ (1 + ε)).1 1 0) at hc
      rw [hy₀_val, hy₁_val, fold2_evalPrefix_one, fold2_evalPrefix_one] at hc
      simp only [Matrix.cons_val_zero, neg_neg] at hc
      rw [max_eq_right hε_pos.le, max_eq_left (by linarith),
        codewordSign_eq_true.mpr hε_pos, codewordSign_eq_false.mpr le_rfl] at hc
      exact Bool.false_ne_true hc.symm
    refine ⟨J₀, J₁, hJ_ne, ?_, ?_⟩
    · refine ⟨φ (-ε), ?_, rfl⟩
      change (φ (-ε)).1 ∈ globalCodewordSet (reluSpec foldWidth2) foldParams2 2 le_rfl
        foldInterval J₀
      rw [mem_globalCodewordSet_iff]
      exact ⟨(φ (-ε)).2, rfl⟩
    · refine ⟨φ (1 + ε), ?_, hf_eq.symm⟩
      change (φ (1 + ε)).1 ∈ globalCodewordSet (reluSpec foldWidth2) foldParams2 2 le_rfl
        foldInterval J₁
      rw [mem_globalCodewordSet_iff]
      exact ⟨(φ (1 + ε)).2, rfl⟩
  have hq_eq : Quotient.mk (overlapSetoid f G) (φ (-ε)) =
      Quotient.mk (overlapSetoid f G) (φ (1 + ε)) :=
    Quotient.sound hy_rel
  exact Set.disjoint_left.mp hUV hy₀_mem (hq_eq ▸ hy₁_mem)

/-! ### 3. Hidden-Layer Refutation (`L = 3, l = 2 < 3`) and Coarse-Overlap Refutation -/

/-- Layer-width specification `[1, 2, 1, 1]` for the 3-layer hidden-layer refutation. -/
abbrev foldWidth3 : Fin 4 → ℕ :=
  fun i ↦ (if i.val = 1 then 1 else 0) + 1

/-- 3-layer ReLU parameters whose hidden layer `l = 2 < 3` computes `max 0 (-x) + max 0 (x - 1)`. -/
def foldParams3 : (reluSpec foldWidth3).Parameters
  | ⟨0, _⟩ => (Matrix.of ![![(-1 : ℝ)], ![1]], ![0, -1])
  | ⟨1, _⟩ => (Matrix.of ![![(1 : ℝ), 1]], ![0])
  | ⟨2, _⟩ => ((1 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Fin 1 → ℝ))

private theorem fold3_evalPrefix_one (x : Fin 1 → ℝ) :
    (reluSpec foldWidth3).evalPrefix foldParams3 x 1 = ![max 0 (-x 0), max 0 (x 0 - 1)] := by
  have hact0 : (reluSpec foldWidth3).layerActivation 0 = fun t ↦ max 0 t :=
    reluSpec_layerActivation_of_lt foldWidth3 0 (by decide)
  change (reluSpec foldWidth3).evalPrefix foldParams3 x (0 : Fin 3).succ = _
  rw [MLPSpec.evalPrefix_succ, hact0]
  simp only [Fin.castSucc_zero, MLPSpec.evalPrefix_zero]
  ext r
  fin_cases r <;>
    simp [foldParams3, foldWidth3, Matrix.mulVec, dotProduct, sub_eq_add_neg]

private theorem fold3_evalPrefix_two (x : Fin 1 → ℝ) :
    (reluSpec foldWidth3).evalPrefix foldParams3 x ⟨2, by decide⟩ =
      (reluSpec foldWidth2).realize foldParams2 x := by
  have hact1 : (reluSpec foldWidth3).layerActivation 1 = fun t ↦ max 0 t :=
    reluSpec_layerActivation_of_lt foldWidth3 1 (by decide)
  change (reluSpec foldWidth3).evalPrefix foldParams3 x (1 : Fin 3).succ = _
  rw [MLPSpec.evalPrefix_succ, hact1]
  have h1 : (reluSpec foldWidth3).evalPrefix foldParams3 x (1 : Fin 3).castSucc =
      ![max 0 (-x 0), max 0 (x 0 - 1)] :=
    fold3_evalPrefix_one x
  rw [h1]
  ext r
  fin_cases r
  change (fun t ↦ max 0 t)
      (((foldParams3 1).1 *ᵥ ![max 0 (-x 0), max 0 (x 0 - 1)]) 0 + (foldParams3 1).2 0) =
    (reluSpec foldWidth2).realize foldParams2 x 0
  rw [fold2_realize_apply]
  have hnonneg : 0 ≤ max 0 (-x 0) + max 0 (x 0 - 1) := by positivity
  simp [foldParams3, max_eq_right hnonneg]

private theorem fold3_globalCodeword_eq (x : Fin 1 → ℝ) :
    globalCodeword (reluSpec foldWidth3) foldParams3 2 (by decide) x =
      globalCodeword (reluSpec foldWidth2) foldParams2 2 le_rfl x := by
  funext j r
  fin_cases j
  · simp only [globalCodeword_apply, localCodeword_apply]
    change codewordSign ((reluSpec foldWidth3).evalPrefix foldParams3 x 1 r) =
      codewordSign ((reluSpec foldWidth2).evalPrefix foldParams2 x 1 r)
    rw [fold3_evalPrefix_one, fold2_evalPrefix_one]
  · fin_cases r
    simp only [globalCodeword_apply, localCodeword_apply]
    change codewordSign ((reluSpec foldWidth3).evalPrefix foldParams3 x ⟨2, by decide⟩ 0) =
      codewordSign ((reluSpec foldWidth2).evalPrefix foldParams2 x (Fin.last 2) 0)
    rw [fold3_evalPrefix_two, ← MLPSpec.realize_def]

/-- Hidden-layer refutation of `Theorem \ref{Convex homology theorem}` (`main.tex:219-222`)
and `v4`'s `Theorem \ref{Convex homology proof}` (`main.tex:531-534`): because `foldInterval` and
all `foldInterval ∩ G^2_J` are convex, the same failure persists at a strictly hidden ReLU layer
`l = 2 < 3 = L` (not just the linear output layer). -/
theorem convex_homology_hidden_layer_refuted (k : Type) [CommRing k] [Nontrivial k] :
    let f : foldInterval → Fin (foldWidth3 ⟨2, by decide⟩) → ℝ :=
      fun x ↦ (reluSpec foldWidth3).evalPrefix foldParams3 x.1 ⟨2, by decide⟩
    let G : ((j : Fin 2) → Fin (foldWidth3 ⟨j.val + 1, by omega⟩) → Bool) → Set foldInterval :=
      fun J ↦ {x : foldInterval |
        x.1 ∈ globalCodewordSet (reluSpec foldWidth3) foldParams3 2 (by decide) foldInterval J}
    IsCompact foldInterval ∧
      IsGeneralPosition foldHyperplanes ∧
      (∀ J, Convex ℝ (foldInterval ∩
        globalCodewordSet (reluSpec foldWidth3) foldParams3 2 (by decide) Set.univ J)) ∧
      IsEmpty (((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
          (TopCat.of (Set.range f)) ≅
        ((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
          (TopCat.of (Quotient (overlapSetoid f G)))) := by
  intro f G
  let f₂ : foldInterval → Fin 1 → ℝ := fun x ↦ (reluSpec foldWidth2).realize foldParams2 x.1
  let G₂ : ((j : Fin 2) → Fin (foldWidth2 ⟨j.val + 1, by omega⟩) → Bool) → Set foldInterval :=
    fun J ↦ {x : foldInterval |
      x.1 ∈ globalCodewordSet (reluSpec foldWidth2) foldParams2 2 le_rfl foldInterval J}
  have hf_eq : f = f₂ := funext fun x ↦ fold3_evalPrefix_two x.1
  have hG_eq : G = G₂ := by
    funext J
    ext x
    change x.1 ∈ globalCodewordSet (reluSpec foldWidth3) foldParams3 2 (by decide) foldInterval J ↔
      x.1 ∈ globalCodewordSet (reluSpec foldWidth2) foldParams2 2 le_rfl foldInterval J
    rw [mem_globalCodewordSet_iff, mem_globalCodewordSet_iff, fold3_globalCodeword_eq]
  have href := convex_homology_theorem_refuted k
  have hcov : ∀ J, Convex ℝ (foldInterval ∩
      globalCodewordSet (reluSpec foldWidth3) foldParams3 2 (by decide) Set.univ J) := fun J ↦
    foldInterval_convex.inter (convex_globalCodewordSet_univ foldWidth3 foldParams3 2 (by decide) J)
  refine ⟨foldInterval_isCompact, isGeneralPosition_foldHyperplanes, hcov, ?_⟩
  rw [hf_eq, hG_eq]
  exact href.2.2.2.2.2

/-- Refutation of the coarse-overlap homotopy and homology claim (`\label{coarse overlap decomp}`,
`main.tex:593-600`): even after replacing `overlapSetoid` by `coarseOverlapSetoid` (`\hat{O}_Φ`),
`H₁(Φ(M); k) = 0` while `H₁(M / \hat{O}_Φ; k) ≠ 0` on `foldInterval = [-1, 2]`. -/
theorem coarse_overlap_homology_refuted (k : Type) [CommRing k] [Nontrivial k] :
    let f : foldInterval → Fin 1 → ℝ := fun x ↦ (reluSpec foldWidth2).realize foldParams2 x.1
    let G : ((j : Fin 2) → Fin (foldWidth2 ⟨j.val + 1, by omega⟩) → Bool) → Set foldInterval :=
      fun J ↦ {x : foldInterval |
        x.1 ∈ globalCodewordSet (reluSpec foldWidth2) foldParams2 2 le_rfl foldInterval J}
    IsEmpty (((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
        (TopCat.of (Set.range f)) ≅
      ((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
        (TopCat.of (Quotient (coarseOverlapSetoid f G)))) := by
  intro f G
  have _ : ContractibleSpace (Set.range f) := fold2_range_contractible
  have hs_end : (coarseOverlapSetoid f G).r (sFoldPath ((), 0)) (sFoldPath ((), 1)) :=
    overlapSetoid_le_coarseOverlapSetoid f G fold2_endpoints_overlap
  have hresp : ∀ x y : foldInterval, (coarseOverlapSetoid f G).r x y → gFold x = gFold y := by
    intro x y hxy
    rw [coarseOverlapSetoid_iff, coarseOverlapRel_def, isOverlapPoint_def] at hxy
    rcases hxy with rfl | ⟨hC, S, hc, hx1⟩
    · rfl
    · have hy1 : ∀ i ∈ S, f y ∈ f '' G i := ((coarseFiberSetoid_iff f G).mp hC S).mp hx1
      have hx : ¬ (0 ≤ x.1 0 ∧ x.1 0 ≤ 1) := fold2_not_Icc_of_multi_image hc hx1
      have hy : ¬ (0 ≤ y.1 0 ∧ y.1 0 ≤ 1) := fold2_not_Icc_of_multi_image hc hy1
      rw [gFold_eq_east_of_not_Icc hx, gFold_eq_east_of_not_Icc hy]
  obtain ⟨s, r, H⟩ := fold_quotient_retract_homotopic (coarseOverlapSetoid f G) hs_end hresp
  exact isEmpty_homology_iso_of_retract_and_contractible s r H

/-! ### 4. Closed Contractible Polyhedra Refutation (`M₂ ⊂ ℝ²`) -/

/-- Compact 2D square annulus `M₂ = [-2, 2]² \ (-1, 1)²` (under the standard sup-norm on
`Fin 2 → ℝ`). -/
def closedFoldDomain : Set (Fin 2 → ℝ) :=
  {p | 1 ≤ ‖p‖ ∧ ‖p‖ ≤ 2}

theorem closedFoldDomain_def :
    closedFoldDomain = {p : Fin 2 → ℝ | 1 ≤ ‖p‖ ∧ ‖p‖ ≤ 2} := by rfl

@[simp] theorem mem_closedFoldDomain_iff {p : Fin 2 → ℝ} :
    p ∈ closedFoldDomain ↔ 1 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 := by rfl

/-- Closed H-representation halfspace `P₀ = {p | p 0 ≤ 0}`. -/
def closedHalfspaceNeg : Set (Fin 2 → ℝ) :=
  hPolyhedron (Matrix.of ![![(1 : ℝ), 0]]) ![0]

/-- Closed H-representation halfspace `P₁ = {p | 0 ≤ p 0}`. -/
def closedHalfspacePos : Set (Fin 2 → ℝ) :=
  hPolyhedron (Matrix.of ![![(-1 : ℝ), 0]]) ![0]

/-- Separating hyperplane `{p | p 0 = 0}` between `closedHalfspaceNeg` and `closedHalfspacePos`. -/
def closedFoldHyperplane : Fin 1 → Set (Fin 2 → ℝ) :=
  fun _ ↦ affineHyperplane ![1, 0] 0

/-- Layer-width specification `[2, 1, 1]` for `p ↦ max 0 (p 0)`. -/
abbrev closedFoldWidth : Fin 3 → ℕ :=
  fun i ↦ (if i.val = 0 then 1 else 0) + 1

/-- ReLU MLP parameters realizing `Φ(p) = ![max 0 (p 0)]` on `ℝ²`. -/
def closedFoldParams : (reluSpec closedFoldWidth).Parameters
  | ⟨0, _⟩ => (Matrix.of ![![(1 : ℝ), 0]], ![0])
  | ⟨1, _⟩ => ((1 : Matrix (Fin 1) (Fin 1) ℝ), ![0])

private theorem mem_closedHalfspaceNeg_iff {p : Fin 2 → ℝ} :
    p ∈ closedHalfspaceNeg ↔ p 0 ≤ 0 := by
  simp [closedHalfspaceNeg, hPolyhedron_eq_iInter_halfSpace, dotProduct, Fin.sum_univ_two]

private theorem mem_closedHalfspacePos_iff {p : Fin 2 → ℝ} :
    p ∈ closedHalfspacePos ↔ 0 ≤ p 0 := by
  simp [closedHalfspacePos, hPolyhedron_eq_iInter_halfSpace, dotProduct, Fin.sum_univ_two]

private theorem closedFold_realize_apply (p : Fin 2 → ℝ) :
    (reluSpec closedFoldWidth).realize closedFoldParams p 0 = max 0 (p 0) := by
  have hact0 : (reluSpec closedFoldWidth).layerActivation 0 = fun t ↦ max 0 t :=
    reluSpec_layerActivation_of_lt closedFoldWidth 0 (by decide)
  rw [MLPSpec.realize_succ]
  change ((closedFoldParams 1).1 *ᵥ
      (reluSpec closedFoldWidth).evalPrefix closedFoldParams p (0 : Fin 2).succ +
      (closedFoldParams 1).2) 0 = _
  rw [MLPSpec.evalPrefix_succ, hact0]
  simp only [Fin.castSucc_zero, MLPSpec.evalPrefix_zero]
  simp [closedFoldParams, closedFoldWidth, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem closedFoldDomain_isCompact : IsCompact closedFoldDomain := by
  have hclosed : IsClosed closedFoldDomain :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hsub : closedFoldDomain ⊆ Metric.closedBall (0 : Fin 2 → ℝ) 2 := by
    intro p hp
    simpa [Metric.mem_closedBall, dist_zero_right] using hp.2
  exact (isCompact_closedBall (0 : Fin 2 → ℝ) 2).of_isClosed_subset hclosed hsub

private theorem isGeneralPosition_closedFoldHyperplane :
    IsGeneralPosition closedFoldHyperplane := by
  rw [isGeneralPosition_def]
  intro s
  constructor
  · intro _
    have hsub : s = ∅ ∨ s = {0} := by
      rcases Finset.eq_empty_or_nonempty s with rfl | ⟨a, ha⟩
      · exact Or.inl rfl
      · right
        ext x
        constructor
        · intro _
          exact Finset.mem_singleton.mpr (Subsingleton.elim x 0)
        · intro hx
          rw [Finset.mem_singleton] at hx
          subst hx
          rwa [Subsingleton.elim a 0] at ha
    rcases hsub with rfl | rfl
    · refine ⟨0, by simp, ?_⟩
      have hv : vectorSpan ℝ (⋂ i ∈ (∅ : Finset (Fin 1)), closedFoldHyperplane i) = ⊤ := by
        rw [eq_top_iff]
        intro v _
        rw [vectorSpan_def]
        exact Submodule.subset_span ⟨v, by simp, 0, by simp, by simp⟩
      rw [hv, finrank_top]
      simp
    · refine ⟨0, ?_, ?_⟩
      · simp [closedFoldHyperplane, mem_affineHyperplane_iff, dotProduct]
      · let K : Submodule ℝ (Fin 2 → ℝ) := LinearMap.ker (LinearMap.proj (R := ℝ) (0 : Fin 2))
        have heqK : (⋂ i ∈ ({0} : Finset (Fin 1)), closedFoldHyperplane i) = (K : Set _) := by
          ext p
          simp [K, closedFoldHyperplane, mem_affineHyperplane_iff, dotProduct, Fin.sum_univ_two]
        have hvecK : vectorSpan ℝ (K : Set (Fin 2 → ℝ)) = K := by
          rw [vectorSpan_def]
          exact le_antisymm
            (Submodule.span_le.mpr fun _ ⟨a, ha, b, hb, h⟩ ↦ by
              change a - b = _ at h; rw [← h]; exact K.sub_mem ha hb)
            (fun v hv ↦ Submodule.subset_span ⟨v, hv, 0, K.zero_mem, by
              change v - 0 = v; exact sub_zero v⟩)
        rw [heqK, hvecK]
        let e : K ≃ₗ[ℝ] ℝ :=
          { toFun := fun p ↦ p.1 1
            invFun := fun t ↦ ⟨![0, t], by simp [K]⟩
            map_add' := fun p q ↦ rfl
            map_smul' := fun c p ↦ rfl
            left_inv := fun p ↦ Subtype.ext (by
              ext i
              fin_cases i
              · exact (show p.1 0 = 0 from p.2).symm
              · rfl)
            right_inv := fun t ↦ rfl }
        rw [e.finrank_eq, Module.finrank_self]
        rfl
  · intro hs
    exfalso
    have hle : s.card ≤ 1 := by simpa using Finset.card_le_univ s
    omega

private theorem closedFoldDomain_inter_pos_contractible :
    ContractibleSpace ↥(closedFoldDomain ∩ closedHalfspacePos) := by
  let S := closedFoldDomain ∩ closedHalfspacePos
  have hmemS : ∀ p : Fin 2 → ℝ, p ∈ S ↔ 0 ≤ p 0 ∧ 1 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 := fun p ↦ by
    simp only [S, mem_inter_iff, mem_closedFoldDomain_iff, mem_closedHalfspacePos_iff]
    tauto
  have hcoord : ∀ p : Fin 2 → ℝ, p ∈ S → |p 0| ≤ 2 ∧ |p 1| ≤ 2 := fun p hp ↦ by
    have h2 : ‖p‖ ≤ 2 := (hmemS p).mp hp |>.2.2
    have hi : ∀ i : Fin 2, ‖p i‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mp h2
    exact ⟨by simpa [Real.norm_eq_abs] using hi 0, by simpa [Real.norm_eq_abs] using hi 1⟩
  let step1 : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ :=
    fun t p ↦ ![(1 - 2 * t) * p 0 + 2 * t * 2, p 1]
  let step2 : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ :=
    fun t p ↦ ![2, (1 - (2 * t - 1)) * p 1]
  have hmem_step1 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ p ∈ S, step1 t p ∈ S := by
    intro t ht p hp
    rcases (hmemS p).mp hp with ⟨hp0, h1, h2⟩
    obtain ⟨ha0, ha1⟩ := hcoord p hp
    have hx0 : 0 ≤ p 0 := hp0
    have hx2 : p 0 ≤ 2 := (abs_le.mp ha0).2
    have hs0 : 0 ≤ 2 * t := by linarith [ht.1]
    have hs1 : 2 * t ≤ 1 := by linarith [ht.2]
    have hnew0_ge : p 0 ≤ (1 - 2 * t) * p 0 + 2 * t * 2 := by nlinarith
    have hnew0_le : (1 - 2 * t) * p 0 + 2 * t * 2 ≤ 2 := by nlinarith
    have hnew0_nonneg : 0 ≤ (1 - 2 * t) * p 0 + 2 * t * 2 := by linarith
    refine (hmemS _).mpr ⟨hnew0_nonneg, ?_, ?_⟩
    · have hle_norm : ‖p‖ ≤ ‖step1 t p‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro i
        fin_cases i
        · have h0 : ‖p 0‖ ≤ ‖step1 t p 0‖ := by
            simp only [step1, Real.norm_eq_abs, Matrix.cons_val_zero]
            rw [abs_of_nonneg hp0, abs_of_nonneg hnew0_nonneg]
            exact hnew0_ge
          exact h0.trans (norm_le_pi_norm (step1 t p) 0)
        · exact (le_refl _).trans (norm_le_pi_norm (step1 t p) 1)
      linarith
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      fin_cases i
      · change ‖step1 t p 0‖ ≤ 2
        rw [Real.norm_eq_abs]
        change |(1 - 2 * t) * p 0 + 2 * t * 2| ≤ 2
        rw [abs_of_nonneg hnew0_nonneg]
        exact hnew0_le
      · change ‖step1 t p 1‖ ≤ 2
        rw [Real.norm_eq_abs]
        exact ha1
  have hmem_step2 : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ p ∈ S, step2 t p ∈ S := by
    intro t ht p hp
    obtain ⟨_, ha1⟩ := hcoord p hp
    have hs0 : 0 ≤ 1 - (2 * t - 1) := by linarith [ht.2]
    have hs1 : 1 - (2 * t - 1) ≤ 1 := by linarith [ht.1]
    refine (hmemS _).mpr ⟨by simp [step2], ?_, ?_⟩
    · have h2 : (2 : ℝ) ≤ ‖step2 t p‖ := by
        have := norm_le_pi_norm (step2 t p) 0
        simpa [step2, Real.norm_eq_abs] using this
      linarith
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      fin_cases i
      · change ‖step2 t p 0‖ ≤ 2
        simp [step2]
      · change ‖step2 t p 1‖ ≤ 2
        rw [Real.norm_eq_abs]
        change |(1 - (2 * t - 1)) * p 1| ≤ 2
        rw [abs_mul, abs_of_nonneg hs0]
        nlinarith [abs_nonneg (p 1)]
  let base : S := ⟨![2, 0], (hmemS _).mpr ⟨by norm_num, by
    rw [show (‖![(2 : ℝ), 0]‖) = 2 by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro i; fin_cases i <;> simp
      · simpa [Real.norm_eq_abs] using norm_le_pi_norm ![ (2 : ℝ), 0 ] 0]
    norm_num⟩⟩
  refine (contractible_iff_id_nullhomotopic S).mpr ⟨base, ⟨{
    toFun := fun q ↦ ⟨if (q.1 : ℝ) ≤ 1 / 2 then step1 q.1 q.2.1 else step2 q.1 q.2.1, by
      split_ifs with hle
      · exact hmem_step1 q.1 ⟨q.1.2.1, hle⟩ q.2.1 q.2.2
      · exact hmem_step2 q.1 ⟨(not_le.mp hle).le, q.1.2.2⟩ q.2.1 q.2.2⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_fst) continuous_const
        ?_
      · refine (continuous_pi fun i ↦ ?_)
        fin_cases i <;> fun_prop
      · refine (continuous_pi fun i ↦ ?_)
        fin_cases i <;> fun_prop
      · rintro ⟨t, p⟩ ht
        have ht' : (t : ℝ) = 1 / 2 := ht
        ext i
        fin_cases i <;> simp [step1, step2, ht']
    map_zero_left := fun p ↦ by
      ext i
      fin_cases i <;> simp [step1]
    map_one_left := fun p ↦ by
      ext i
      change (if (1 : ℝ) ≤ 1 / 2 then step1 1 p.1 else step2 1 p.1) i = base.1 i
      split_ifs with h
      · norm_num at h
      · fin_cases i
        · simp [step2, base]
        · change (1 - (2 * (1 : ℝ) - 1)) * p.1 1 = 0
          ring }⟩⟩

private theorem closedFoldDomain_inter_neg_contractible :
    ContractibleSpace ↥(closedFoldDomain ∩ closedHalfspaceNeg) := by
  have _ : ContractibleSpace ↥(closedFoldDomain ∩ closedHalfspacePos) :=
    closedFoldDomain_inter_pos_contractible
  have hnorm_refl : ∀ p : Fin 2 → ℝ, ‖![-p 0, p 1]‖ = ‖p‖ := by
    intro p
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      fin_cases i
      · simpa [Real.norm_eq_abs] using norm_le_pi_norm p 0
      · simpa [Real.norm_eq_abs] using norm_le_pi_norm p 1
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      fin_cases i
      · simpa [Real.norm_eq_abs] using norm_le_pi_norm ![-p 0, p 1] 0
      · simpa [Real.norm_eq_abs] using norm_le_pi_norm ![-p 0, p 1] 1
  let hto : ∀ p : ↥(closedFoldDomain ∩ closedHalfspaceNeg),
      ![-p.1 0, p.1 1] ∈ closedFoldDomain ∩ closedHalfspacePos := fun p ↦ by
    refine ⟨?_, ?_⟩
    · simp only [mem_closedFoldDomain_iff, hnorm_refl]
      exact p.2.1
    · rw [mem_closedHalfspacePos_iff]
      simpa using neg_nonneg.mpr (mem_closedHalfspaceNeg_iff.mp p.2.2)
  let hinv : ∀ p : ↥(closedFoldDomain ∩ closedHalfspacePos),
      ![-p.1 0, p.1 1] ∈ closedFoldDomain ∩ closedHalfspaceNeg := fun p ↦ by
    refine ⟨?_, ?_⟩
    · simp only [mem_closedFoldDomain_iff, hnorm_refl]
      exact p.2.1
    · rw [mem_closedHalfspaceNeg_iff]
      simpa using neg_nonpos.mpr (mem_closedHalfspacePos_iff.mp p.2.2)
  have hcont_to : Continuous fun p : ↥(closedFoldDomain ∩ closedHalfspaceNeg) ↦
      ![-p.1 0, p.1 1] := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · change Continuous fun p : ↥(closedFoldDomain ∩ closedHalfspaceNeg) ↦ -p.1 0
      exact ((continuous_apply 0).comp continuous_subtype_val).neg
    · change Continuous fun p : ↥(closedFoldDomain ∩ closedHalfspaceNeg) ↦ p.1 1
      exact (continuous_apply 1).comp continuous_subtype_val
  have hcont_inv : Continuous fun p : ↥(closedFoldDomain ∩ closedHalfspacePos) ↦
      ![-p.1 0, p.1 1] := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · change Continuous fun p : ↥(closedFoldDomain ∩ closedHalfspacePos) ↦ -p.1 0
      exact ((continuous_apply 0).comp continuous_subtype_val).neg
    · change Continuous fun p : ↥(closedFoldDomain ∩ closedHalfspacePos) ↦ p.1 1
      exact (continuous_apply 1).comp continuous_subtype_val
  let e : ↥(closedFoldDomain ∩ closedHalfspaceNeg) ≃ₜ
      ↥(closedFoldDomain ∩ closedHalfspacePos) :=
    { toFun := fun p ↦ ⟨![-p.1 0, p.1 1], hto p⟩
      invFun := fun p ↦ ⟨![-p.1 0, p.1 1], hinv p⟩
      left_inv := fun p ↦ Subtype.ext (by ext i; fin_cases i <;> simp)
      right_inv := fun p ↦ Subtype.ext (by ext i; fin_cases i <;> simp)
      continuous_toFun := Continuous.subtype_mk hcont_to hto
      continuous_invFun := Continuous.subtype_mk hcont_inv hinv }
  exact e.contractibleSpace

private theorem closedFold_range_contractible :
    ContractibleSpace
      (Set.range fun p : closedFoldDomain ↦
        (reluSpec closedFoldWidth).realize closedFoldParams p.1) := by
  let f : closedFoldDomain → Fin 1 → ℝ :=
    fun p ↦ (reluSpec closedFoldWidth).realize closedFoldParams p.1
  let hto : ∀ y : Set.range f, y.1 0 ∈ Set.Icc (0 : ℝ) 2 := fun y ↦ by
    rcases y.2 with ⟨p, hp⟩
    rw [← hp]
    dsimp only [f]
    rw [closedFold_realize_apply]
    have hp2 : p.1 0 ≤ 2 := by
      have := (pi_norm_le_iff_of_nonneg (by norm_num)).mp p.2.2 0
      exact (abs_le.mp (by simpa [Real.norm_eq_abs] using this)).2
    exact ⟨le_max_left _ _, max_le (by norm_num) hp2⟩
  let hinv : ∀ t : Set.Icc (0 : ℝ) 2, (fun _ : Fin 1 ↦ t.1) ∈ Set.range f := fun t ↦ by
    refine ⟨⟨![t.1, 1], ?_⟩, ?_⟩
    · simp only [mem_closedFoldDomain_iff]
      constructor
      · simpa [Real.norm_eq_abs] using norm_le_pi_norm ![t.1, 1] 1
      · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro i
        fin_cases i
        · change ‖![t.1, (1 : ℝ)] 0‖ ≤ 2
          rw [Matrix.cons_val_zero, Real.norm_eq_abs, abs_of_nonneg t.2.1]
          exact t.2.2
        · change ‖![t.1, (1 : ℝ)] 1‖ ≤ 2
          norm_num
    · ext r
      fin_cases r
      change (reluSpec closedFoldWidth).realize closedFoldParams ![t.1, 1] 0 = t.1
      rw [closedFold_realize_apply]
      simp [max_eq_right t.2.1]
  let e : Set.range f ≃ₜ Set.Icc (0 : ℝ) 2 :=
    { toFun := fun y ↦ ⟨y.1 0, hto y⟩
      invFun := fun t ↦ ⟨fun _ ↦ t.1, hinv t⟩
      left_inv := fun y ↦ by ext r; fin_cases r; rfl
      right_inv := fun t ↦ by ext; rfl
      continuous_toFun := Continuous.subtype_mk
        ((continuous_apply 0).comp continuous_subtype_val) hto
      continuous_invFun := Continuous.subtype_mk
        (continuous_pi fun _ ↦ continuous_subtype_val) hinv }
  have hIcc : ContractibleSpace (Set.Icc (0 : ℝ) 2) :=
    (convex_Icc (0 : ℝ) 2).contractibleSpace ⟨0, by norm_num⟩
  exact e.contractibleSpace

private def gClosedFold : C(closedFoldDomain, TauCeti.Sphere1) where
  toFun p :=
    let D := Real.sqrt (max 1 ((p.1 0) ^ 2 + (p.1 1) ^ 2))
    let u := max 0 (p.1 0) / D
    let v := p.1 1 / D
    ⟨!₂[1 - 2 * u ^ 2, -2 * u * v], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rcases le_or_gt (p.1 0) 0 with hle | hgt
      · have hu : u = 0 := by simp [u, max_eq_left hle]
        simp [hu]
      · have hsq_ge : 1 ≤ (p.1 0) ^ 2 + (p.1 1) ^ 2 := by
          have h1 : 1 ≤ ‖p.1‖ := p.2.1
          by_contra hlt
          push Not at hlt
          have h0sq : (p.1 0) ^ 2 < 1 := by nlinarith [sq_nonneg (p.1 1)]
          have h1sq : (p.1 1) ^ 2 < 1 := by nlinarith [sq_nonneg (p.1 0)]
          have h0 : |p.1 0| < 1 := abs_lt.mpr
            ⟨by by_contra hle; push Not at hle; nlinarith,
             by by_contra hle; push Not at hle; nlinarith⟩
          have h1' : |p.1 1| < 1 := abs_lt.mpr
            ⟨by by_contra hle; push Not at hle; nlinarith,
             by by_contra hle; push Not at hle; nlinarith⟩
          have hn : ‖p.1‖ ≤ max |p.1 0| |p.1 1| := by
            rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))]
            intro i; fin_cases i <;> simp [Real.norm_eq_abs]
          linarith [max_lt h0 h1']
        have hDsq : D ^ 2 = (p.1 0) ^ 2 + (p.1 1) ^ 2 := by
          dsimp only [D]
          rw [max_eq_right hsq_ge, Real.sq_sqrt (by positivity)]
        have hDne : D ≠ 0 := by
          dsimp only [D]
          positivity
        have huv : u ^ 2 + v ^ 2 = 1 := by
          dsimp only [u, v]
          rw [max_eq_right hgt.le]
          rw [div_pow, div_pow, ← add_div, ← hDsq, div_self (pow_ne_zero 2 hDne)]
        have hpoly : (1 - 2 * u ^ 2) ^ 2 + (-2 * u * v) ^ 2 =
            (1 - 4 * u ^ 2 + 4 * u ^ 2 * (u ^ 2 + v ^ 2)) := by ring
        rw [hpoly, huv]
        ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    have hp0 : Continuous fun p : closedFoldDomain ↦ p.1 0 :=
      (continuous_apply 0).comp continuous_subtype_val
    have hp1 : Continuous fun p : closedFoldDomain ↦ p.1 1 :=
      (continuous_apply 1).comp continuous_subtype_val
    have hD_cont : Continuous fun p : closedFoldDomain ↦
        Real.sqrt (max 1 ((p.1 0) ^ 2 + (p.1 1) ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.max ((hp0.pow 2).add (hp1.pow 2)))
    have hD_ne : ∀ p : closedFoldDomain,
        Real.sqrt (max 1 ((p.1 0) ^ 2 + (p.1 1) ^ 2)) ≠ 0 := fun p ↦ by positivity
    have hu_cont : Continuous fun p : closedFoldDomain ↦
        max 0 (p.1 0) / Real.sqrt (max 1 ((p.1 0) ^ 2 + (p.1 1) ^ 2)) :=
      (continuous_const.max hp0).div hD_cont hD_ne
    have hv_cont : Continuous fun p : closedFoldDomain ↦
        p.1 1 / Real.sqrt (max 1 ((p.1 0) ^ 2 + (p.1 1) ^ 2)) :=
      hp1.div hD_cont hD_ne
    fin_cases i
    · exact continuous_const.sub (continuous_const.mul (hu_cont.pow 2))
    · exact (continuous_const.mul hu_cont).mul hv_cont

private theorem gClosedFold_eq_east_of_nonpos {p : closedFoldDomain} (hp : p.1 0 ≤ 0) :
    gClosedFold p = TauCeti.Sphere1.east := by
  apply Subtype.ext
  ext i
  fin_cases i
  · change (gClosedFold p : EuclideanSpace ℝ (Fin 2)) 0 =
      (TauCeti.Sphere1.east : EuclideanSpace ℝ (Fin 2)) 0
    simp [gClosedFold, max_eq_left hp, TauCeti.Sphere1.coe_east]
  · change (gClosedFold p : EuclideanSpace ℝ (Fin 2)) 1 =
      (TauCeti.Sphere1.east : EuclideanSpace ℝ (Fin 2)) 1
    simp [gClosedFold, max_eq_left hp, TauCeti.Sphere1.coe_east]

private def sClosedFoldPath : C(Unit × I, closedFoldDomain) where
  toFun q := ⟨![2 * Real.sin (Real.pi * (q.2 : ℝ)), -2 * Real.cos (Real.pi * (q.2 : ℝ))], by
    have hsq : (2 * Real.sin (Real.pi * (q.2 : ℝ))) ^ 2 +
        (-2 * Real.cos (Real.pi * (q.2 : ℝ))) ^ 2 = 4 := by
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * (q.2 : ℝ))
      linarith [show (2 * Real.sin (Real.pi * (q.2 : ℝ))) ^ 2 +
        (-2 * Real.cos (Real.pi * (q.2 : ℝ))) ^ 2 =
        4 * (Real.sin (Real.pi * (q.2 : ℝ)) ^ 2 + Real.cos (Real.pi * (q.2 : ℝ)) ^ 2) by ring]
    rw [mem_closedFoldDomain_iff]
    constructor
    · by_contra hlt
      push Not at hlt
      have h0 : |2 * Real.sin (Real.pi * (q.2 : ℝ))| < 1 := by
        have hle := norm_le_pi_norm
          (![2 * Real.sin (Real.pi * (q.2 : ℝ)),
             -2 * Real.cos (Real.pi * (q.2 : ℝ))] : Fin 2 → ℝ) 0
        rw [Matrix.cons_val_zero, Real.norm_eq_abs] at hle
        exact lt_of_le_of_lt hle hlt
      have h1 : |-2 * Real.cos (Real.pi * (q.2 : ℝ))| < 1 := by
        have hle := norm_le_pi_norm
          (![2 * Real.sin (Real.pi * (q.2 : ℝ)),
             -2 * Real.cos (Real.pi * (q.2 : ℝ))] : Fin 2 → ℝ) 1
        rw [Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs] at hle
        exact lt_of_le_of_lt hle hlt
      have habs0 : 0 ≤ |2 * Real.sin (Real.pi * (q.2 : ℝ))| := abs_nonneg _
      have habs1 : 0 ≤ |-2 * Real.cos (Real.pi * (q.2 : ℝ))| := abs_nonneg _
      nlinarith [sq_abs (2 * Real.sin (Real.pi * (q.2 : ℝ))),
        sq_abs (-2 * Real.cos (Real.pi * (q.2 : ℝ)))]
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      fin_cases i
      · change ‖![2 * Real.sin (Real.pi * (q.2 : ℝ)),
          -2 * Real.cos (Real.pi * (q.2 : ℝ))] 0‖ ≤ 2
        rw [Matrix.cons_val_zero, Real.norm_eq_abs, abs_mul]
        have habs : |Real.sin (Real.pi * (q.2 : ℝ))| ≤ 1 := Real.abs_sin_le_one _
        norm_num
        linarith
      · change ‖![2 * Real.sin (Real.pi * (q.2 : ℝ)),
          -2 * Real.cos (Real.pi * (q.2 : ℝ))] 1‖ ≤ 2
        rw [Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs, abs_mul, abs_neg]
        have habs : |Real.cos (Real.pi * (q.2 : ℝ))| ≤ 1 := Real.abs_cos_le_one _
        norm_num
        linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    fin_cases i <;> fun_prop

/-- Closed-polyhedra refutation of the contractible-intersection heuristic (`main.tex:587`;
formerly part of `Theorem \ref{Convex homology proof}` before `v4` removed `(or more generally -
contractible)` at `main.tex:533`): even when replacing half-open global codeword regions `G^l_J`
with closed H-representation halfspaces `P₀ = {p | p 0 ≤ 0}` and `P₁ = {p | 0 ≤ p 0}`
intersecting a compact annulus `M₂` in closed contractible sets `M₂ ∩ P₀` and `M₂ ∩ P₁`,
`H₁(Φ(M₂); k) = 0` while `H₁(M₂ / O_Φ; k) ≠ 0`. -/
theorem convex_homology_closed_contractible_refuted (k : Type) [CommRing k] [Nontrivial k] :
    let f : closedFoldDomain → Fin 1 → ℝ :=
      fun p ↦ (reluSpec closedFoldWidth).realize closedFoldParams p.1
    let G : Bool → Set closedFoldDomain := fun b ↦
      if b then {p : closedFoldDomain | p.1 ∈ closedHalfspacePos}
      else {p : closedFoldDomain | p.1 ∈ closedHalfspaceNeg}
    IsCompact closedFoldDomain ∧
      IsGeneralPosition closedFoldHyperplane ∧
      ContractibleSpace ↥(closedFoldDomain ∩ closedHalfspaceNeg) ∧
      ContractibleSpace ↥(closedFoldDomain ∩ closedHalfspacePos) ∧
      IsEmpty (((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
          (TopCat.of (Set.range f)) ≅
        ((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
          (TopCat.of (Quotient (overlapSetoid f G)))) := by
  intro f G
  have _ : ContractibleSpace (Set.range f) := closedFold_range_contractible
  have hf_zero : ∀ p : closedFoldDomain, f p = ![0] ↔ p.1 0 ≤ 0 := fun p ↦ by
    constructor
    · intro h
      have h0 := congrFun h 0
      dsimp only [f] at h0
      rw [closedFold_realize_apply] at h0
      exact max_eq_left_iff.mp h0
    · intro hp
      ext r; fin_cases r
      change (reluSpec closedFoldWidth).realize closedFoldParams p.1 0 = ![0] 0
      rw [closedFold_realize_apply, max_eq_left hp]
      rfl
  have hs_end : (overlapSetoid f G).r (sClosedFoldPath ((), 0)) (sClosedFoldPath ((), 1)) := by
    rw [overlapSetoid_iff]
    right
    have h0neg : (sClosedFoldPath ((), 0)).1 0 = 0 := by simp [sClosedFoldPath]
    have h1neg : (sClosedFoldPath ((), 1)).1 0 = 0 := by simp [sClosedFoldPath]
    have hf0 : f (sClosedFoldPath ((), 0)) = ![0] := (hf_zero _).mpr h0neg.le
    have hf1 : f (sClosedFoldPath ((), 1)) = ![0] := (hf_zero _).mpr h1neg.le
    refine ⟨hf0.trans hf1.symm, (isOverlapPoint_iff_exists_ne f G _).mpr ?_⟩
    refine ⟨false, true, Bool.false_ne_true, ?_, ?_⟩
    · refine ⟨⟨![-1, 0], by
        rw [mem_closedFoldDomain_iff]
        have hn : ‖![(-1 : ℝ), 0]‖ = 1 := by
          apply le_antisymm
          · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
            intro i; fin_cases i <;> simp
          · simpa [Real.norm_eq_abs] using norm_le_pi_norm ![-1, (0 : ℝ)] 0
        rw [hn]; norm_num⟩, ?_, ?_⟩
      · simp [G, mem_closedHalfspaceNeg_iff]
      · rw [hf0, hf_zero]
        norm_num
    · refine ⟨⟨![0, 1], by
        rw [mem_closedFoldDomain_iff]
        have hn : ‖![(0 : ℝ), 1]‖ = 1 := by
          apply le_antisymm
          · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
            intro i; fin_cases i <;> simp
          · simpa [Real.norm_eq_abs] using norm_le_pi_norm ![0, (1 : ℝ)] 1
        rw [hn]; norm_num⟩, ?_, ?_⟩
      · simp [G, mem_closedHalfspacePos_iff]
      · rw [hf0, hf_zero]
        norm_num
  have hresp : ∀ p q : closedFoldDomain,
      (overlapSetoid f G).r p q → gClosedFold p = gClosedFold q := by
    intro p q hpq
    rw [overlapSetoid_iff] at hpq
    rcases hpq with rfl | ⟨hfpq, hov⟩
    · rfl
    · obtain ⟨b₁, b₂, hne, ⟨p₁, hp₁, hfp₁⟩, ⟨p₂, hp₂, hfp₂⟩⟩ :=
        (isOverlapPoint_iff_exists_ne f G p).mp hov
      have hfalse_mem : f p ∈ f '' G false := by
        cases b₁ <;> cases b₂
        · exact absurd rfl hne
        · exact ⟨p₁, hp₁, hfp₁⟩
        · exact ⟨p₂, hp₂, hfp₂⟩
        · exact absurd rfl hne
      obtain ⟨w, hw, hfw⟩ := hfalse_mem
      have hw0 : w.1 0 ≤ 0 := by simpa [G, mem_closedHalfspaceNeg_iff] using hw
      have hfp0 : f p = ![0] := hfw.symm.trans ((hf_zero w).mpr hw0)
      have hp0 : p.1 0 ≤ 0 := (hf_zero p).mp hfp0
      have hq0 : q.1 0 ≤ 0 := (hf_zero q).mp (hfpq.symm.trans hfp0)
      rw [gClosedFold_eq_east_of_nonpos hp0, gClosedFold_eq_east_of_nonpos hq0]
  let sPre : C(Unit × I, Quotient (overlapSetoid f G)) :=
    ⟨fun q ↦ Quotient.mk _ (sClosedFoldPath q),
      continuous_quotient_mk'.comp sClosedFoldPath.continuous⟩
  have hsPre_end : ∀ u : Unit, sPre (u, 0) = sPre (u, 1) := fun _ ↦ Quotient.sound hs_end
  let s : C(TauCeti.Sphere1, Quotient (overlapSetoid f G)) :=
    (TauCeti.circleFamilyLift sPre hsPre_end).comp ⟨fun z ↦ ((), z), by fun_prop⟩
  let r : C(Quotient (overlapSetoid f G), TauCeti.Sphere1) :=
    ⟨Quotient.lift gClosedFold hresp, gClosedFold.continuous.quotient_lift hresp⟩
  have hrs : r.comp s = .id TauCeti.Sphere1 := by
    ext z i
    obtain ⟨t, rfl⟩ := TauCeti.circleLoop_surjective z
    dsimp only [r, s, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.id_apply]
    change ((Quotient.lift (⇑gClosedFold) hresp)
        ((TauCeti.circleFamilyLift sPre hsPre_end) ((), TauCeti.circleLoop t)) :
          EuclideanSpace ℝ (Fin 2)) i =
      (TauCeti.circleLoop t : EuclideanSpace ℝ (Fin 2)) i
    rw [TauCeti.circleFamilyLift_apply_circleLoop]
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi * (t 0 : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (t 0).2.1)
        (mul_le_of_le_one_right Real.pi_pos.le (t 0).2.2)
    have hD : Real.sqrt (max 1 ((2 * Real.sin (Real.pi * (t 0 : ℝ))) ^ 2 +
        (-2 * Real.cos (Real.pi * (t 0 : ℝ))) ^ 2)) = 2 := by
      have hsc : (2 * Real.sin (Real.pi * (t 0 : ℝ))) ^ 2 +
          (-2 * Real.cos (Real.pi * (t 0 : ℝ))) ^ 2 = 4 := by
        have := Real.sin_sq_add_cos_sq (Real.pi * (t 0 : ℝ))
        linarith [show (2 * Real.sin (Real.pi * (t 0 : ℝ))) ^ 2 +
          (-2 * Real.cos (Real.pi * (t 0 : ℝ))) ^ 2 =
          4 * (Real.sin (Real.pi * (t 0 : ℝ)) ^ 2 +
            Real.cos (Real.pi * (t 0 : ℝ)) ^ 2) by ring]
      rw [hsc, max_eq_right (by norm_num)]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    fin_cases i
    · change (1 - 2 * (max 0 ((sClosedFoldPath ((), t 0)).1 0) /
          Real.sqrt (max 1 (((sClosedFoldPath ((), t 0)).1 0) ^ 2 +
            ((sClosedFoldPath ((), t 0)).1 1) ^ 2))) ^ 2) =
        (TauCeti.circleLoop t : EuclideanSpace ℝ (Fin 2)) 0
      dsimp only [sClosedFoldPath, ContinuousMap.coe_mk]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hD, max_eq_right (by linarith : 0 ≤ 2 * Real.sin (Real.pi * (t 0 : ℝ))),
        TauCeti.circleLoop_apply_zero]
      have hc := Real.cos_two_mul (Real.pi * (t 0 : ℝ))
      have hsin_sq : (2 * Real.sin (Real.pi * (t 0 : ℝ)) / 2) ^ 2 =
          Real.sin (Real.pi * (t 0 : ℝ)) ^ 2 := by ring
      rw [show 2 * Real.pi * (t 0 : ℝ) = 2 * (Real.pi * (t 0 : ℝ)) by ring, hc, hsin_sq]
      linarith [Real.sin_sq_add_cos_sq (Real.pi * (t 0 : ℝ))]
    · change (-2 * (max 0 ((sClosedFoldPath ((), t 0)).1 0) /
          Real.sqrt (max 1 (((sClosedFoldPath ((), t 0)).1 0) ^ 2 +
            ((sClosedFoldPath ((), t 0)).1 1) ^ 2))) *
          ((sClosedFoldPath ((), t 0)).1 1 /
          Real.sqrt (max 1 (((sClosedFoldPath ((), t 0)).1 0) ^ 2 +
            ((sClosedFoldPath ((), t 0)).1 1) ^ 2)))) =
        (TauCeti.circleLoop t : EuclideanSpace ℝ (Fin 2)) 1
      dsimp only [sClosedFoldPath, ContinuousMap.coe_mk]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hD, max_eq_right (by linarith : 0 ≤ 2 * Real.sin (Real.pi * (t 0 : ℝ))),
        TauCeti.circleLoop_apply_one]
      have hs := Real.sin_two_mul (Real.pi * (t 0 : ℝ))
      rw [show 2 * Real.pi * (t 0 : ℝ) = 2 * (Real.pi * (t 0 : ℝ)) by ring, hs]
      ring
  exact ⟨closedFoldDomain_isCompact, isGeneralPosition_closedFoldHyperplane,
    closedFoldDomain_inter_neg_contractible, closedFoldDomain_inter_pos_contractible,
    isEmpty_homology_iso_of_retract_and_contractible s r
      (hrs ▸ ContinuousMap.Homotopic.refl (.id TauCeti.Sphere1))⟩

end Papers.arxiv_2502_01360
