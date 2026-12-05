module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Bechihi, Aristotelis Kapnopoulos,
   "Region of Attraction Estimate Learning and Verification for Nonlinear Systems using
   Neural-Network-based Lyapunov Functions", arXiv:2511.11026 (v1),
   https://arxiv.org/abs/2511.11026. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2511_11026.Candidate
public import Papers.arxiv_2511_11026.Preliminaries

import PaperLib.Analysis.ODE.LocalStability
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Continuous Region-of-Attraction Characterization, Discrete Grid Cardinality, and Loss Design

This module formalizes Section III-A (second part: loss function design for maximizing the region
of attraction estimate) and Section III-B (neural network training for region-of-attraction
learning) of Bechihi and Kapnopoulos (`arXiv:2511.11026v1`) under standard Lean axioms:

1. **Continuous region-of-attraction estimate $\hat{\mathcal{R}}$**: `roaHat`, membership and
   sublevel-monotonicity properties, unconditional union representation over `admissibleLevelSet`,
   exact sandwich inclusion between the strict and non-strict sublevel sets at
   `maxAdmissibleLevel`, exact equality with the strict sublevel set when `maxAdmissibleLevel` is
   not attained, non-attainment of `maxAdmissibleLevel` whenever an outer sublevel set is compact,
   repaired positive invariance and `regionOfAttraction` inclusion under sublevel compactness, and
   the unconditional specialization to `neuralLyapunov` on `Set.univ`.
2. **Sharpness counterexamples for `\label{our_theorem}`**: explicit smooth systems with Hurwitz
   linearizations and positive-definite `neuralLyapunov` candidates satisfying all standing
   assumptions of the paper, demonstrating boundary exit on a bounded domain when sublevel sets
   lack compactness and non-coincidence $\hat{\mathcal{R}} \neq \Omega_{c_{\max}}$ on `Set.univ`
   when a non-zero equilibrium lies on the critical level $V = c_{\max}$.
3. **Discrete grid region-of-attraction estimate $\hat{\mathcal{R}}_{\mathcal{G}}$, cardinality
   identities, and training loss**: `discreteRoaHat`, continuous-to-discrete grid restriction,
   boolean indicators `boolIndicator` and `boolIndicatorNat`, repaired cardinality formulas via
   `Finset.sup` / `Finset.sup'` and dual `Finset.inf'` of `max`, a two-point grid witness
   illustrating the quantifier-duality discrepancy in the printed $\min_j$ expression, the loss
   functional `roaLoss`, and the margin-reinforced discrete set `discreteRoaHatMargin`.

## Main declarations

* `Papers.arxiv_2511_11026.roaHat`,
  `Papers.arxiv_2511_11026.mem_roaHat_iff`,
  `Papers.arxiv_2511_11026.sublevelSet_subset_roaHat_of_mem_roaHat`,
  `Papers.arxiv_2511_11026.sublevelSet_subset_strictDecayRegion_of_mem_roaHat`
* `Papers.arxiv_2511_11026.roaHat_eq_singleton_zero_union_biUnion`,
  `Papers.arxiv_2511_11026.strictSublevel_maxAdmissibleLevel_subset_roaHat`,
  `Papers.arxiv_2511_11026.roaHat_subset_sublevelSet_maxAdmissibleLevel`,
  `Papers.arxiv_2511_11026.roaHat_eq_strictSublevel_of_not_mem`,
  `Papers.arxiv_2511_11026.maxAdmissibleLevel_not_mem_of_isCompact_outer_sublevel`
* `Papers.arxiv_2511_11026.isPositivelyInvariant_roaHat_and_subset_roa`,
  `Papers.arxiv_2511_11026.neuralLyapunov_roaHat_invariant_and_subset_roa`
* `Papers.arxiv_2511_11026.counterexample_roaHat_bounded_domain_not_invariant`,
  `Papers.arxiv_2511_11026.counterexample_roaHat_ne_sublevelSet_maxAdmissibleLevel`
* `Papers.arxiv_2511_11026.discreteRoaHat`,
  `Papers.arxiv_2511_11026.roaHat_inter_grid_subset_discreteRoaHat`,
  `Papers.arxiv_2511_11026.boolIndicator`,
  `Papers.arxiv_2511_11026.boolIndicatorNat`,
  `Papers.arxiv_2511_11026.card_discreteRoaHat_eq_sub_sum_sup`,
  `Papers.arxiv_2511_11026.card_discreteRoaHat_real_eq_sub_sum_sup'`,
  `Papers.arxiv_2511_11026.card_discreteRoaHat_real_eq_sum_inf'_max`,
  `Papers.arxiv_2511_11026.counterexample_card_discreteRoaHat_paper_inf'`
* `Papers.arxiv_2511_11026.roaLoss`,
  `Papers.arxiv_2511_11026.roaLoss_le_iff_card_le`,
  `Papers.arxiv_2511_11026.discreteRoaHatMargin`,
  `Papers.arxiv_2511_11026.discreteRoaHatMargin_subset_discreteRoaHat`

## Source correspondence

* Source file: `root.tex` (`arXiv:2511.11026v1`), lines 182–288.
* `\label{our_theorem}` and `\label{eq:c_max}`: `roaHat`, level-set characterizations,
  `isPositivelyInvariant_roaHat_and_subset_roa`, `neuralLyapunov_roaHat_invariant_and_subset_roa`,
  `counterexample_roaHat_bounded_domain_not_invariant`, and
  `counterexample_roaHat_ne_sublevelSet_maxAdmissibleLevel`.
* Discrete grid RoA $\hat{\mathcal{R}}_{\mathcal{G}}$ and `\label{eq:loss_function}` (lines
  204–227): `discreteRoaHat`, `roaHat_inter_grid_subset_discreteRoaHat`, `boolIndicator`,
  `card_discreteRoaHat_eq_sub_sum_sup`, `card_discreteRoaHat_real_eq_sub_sum_sup'`,
  `card_discreteRoaHat_real_eq_sum_inf'_max`, `counterexample_card_discreteRoaHat_paper_inf'`, and
  `roaLoss`.
* Section III-B (lines 283–288, derivative margin $-\varepsilon_{\dot{V}}$):
  `discreteRoaHatMargin`, `discreteRoaHatMargin_anti`, and
  `discreteRoaHatMargin_subset_discreteRoaHat`.

## Formalization Notes

Two statement discrepancies in `root.tex` (`arXiv:2511.11026v1`) are
documented with constructive witnesses satisfying all standing assumptions and repaired theorems:

1. **Sublevel compactness and critical-level boundary attainment in `\label{our_theorem}`** (lines
   187–201):
   * On a general open domain $\mathcal{D} \subset \mathbb{R}^n$, forward invariance of
     $\hat{\mathcal{R}}$ and its inclusion in $\mathcal{R}$ require compactness of the sublevel
     sets $\Omega_{V_\theta(x)} \subset \mathcal{D}$ for $x \in \hat{\mathcal{R}} \setminus \{0\}$
     so trajectories cannot exit $\mathcal{D}$ through $\partial \mathcal{D}$
     (`counterexample_roaHat_bounded_domain_not_invariant`; repaired in
     `isPositivelyInvariant_roaHat_and_subset_roa`, and proved unconditionally on
     $\mathcal{D} = \mathbb{R}^n$ for `neuralLyapunov` in
     `neuralLyapunov_roaHat_invariant_and_subset_roa`).
   * Even on $\mathcal{D} = \mathbb{R}^n$ with compact sublevel sets, continuity of $\dot{V}_\theta$
     forces $\dot{V}_\theta$ to vanish somewhere on $V_\theta^{-1}(c_{\max})$ when $c_{\max}$ is
     finite (`maxAdmissibleLevel_not_mem_of_isCompact_outer_sublevel`), so $\hat{\mathcal{R}}$
     equals the strict sublevel $\{x \in \mathcal{D} \mid V_\theta(x) < c_{\max}\}$ rather than
     $\Omega_{c_{\max}} = \{x \in \mathcal{D} \mid V_\theta(x) \le c_{\max}\}$, and
     $\Omega_{c_{\max}}$ need not lie in $\mathcal{R}$
     (`counterexample_roaHat_ne_sublevelSet_maxAdmissibleLevel`; repaired in
     `roaHat_eq_strictSublevel_of_not_mem`).
2. **Quantifier duality in the discrete cardinality display** (lines 213–215): negating the
   universal condition $\forall x_j \in \mathcal{G},\, V_\theta(x_j) \le V_\theta(x_i) \Rightarrow
   \dot{V}_\theta(x_j) < 0$ yields an existential witness $\exists x_j \in \mathcal{G}$ with
   $V_\theta(x_j) \le V_\theta(x_i)$ and $\dot{V}_\theta(x_j) \ge 0$, which corresponds to an outer
   $\max_{j=1:N}$ (`Finset.sup` / `Finset.sup'`) rather than $\min_{j=1:N}$ (`Finset.inf'`)
   (`counterexample_card_discreteRoaHat_paper_inf'`; repaired in
   `card_discreteRoaHat_eq_sub_sum_sup`, `card_discreteRoaHat_real_eq_sub_sum_sup'`, and
   `card_discreteRoaHat_real_eq_sum_inf'_max`).
-/

public section

open Filter Function Metric Set
open scoped Matrix Topology

namespace Papers.arxiv_2511_11026

/-! ### 1. Continuous Region-of-Attraction Estimate `roaHat` and Level-Set Characterizations -/

/-- The continuous Lyapunov region-of-attraction estimate
$\hat{\mathcal{R}} = \{x \in D \mid \forall y \in D \setminus \{0\},\, V(y) \le V(x) \Rightarrow
\dot{V}(y) < 0\} \cup \{0\}$. -/
def roaHat {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ D | ∀ y ∈ D, y ≠ 0 → V y ≤ V x → lieDeriv V f y < 0} ∪ {0}

/-- Definitional equality for `roaHat`. -/
theorem roaHat_def {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    roaHat D V f = {x ∈ D | ∀ y ∈ D, y ≠ 0 → V y ≤ V x → lieDeriv V f y < 0} ∪ {0} := by
  rfl

/-- Membership characterization for `roaHat`. -/
@[simp, grind =]
theorem mem_roaHat_iff {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ roaHat D V f ↔
      (x ∈ D ∧ ∀ y ∈ D, y ≠ 0 → V y ≤ V x → lieDeriv V f y < 0) ∨ x = 0 := by
  simp only [roaHat, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]

/-- The origin always belongs to `roaHat D V f`. -/
theorem zero_mem_roaHat {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ roaHat D V f :=
  mem_roaHat_iff.mpr (Or.inr rfl)

/-- Whenever `0 ∈ D`, `roaHat D V f` is contained in `D`. -/
theorem roaHat_subset_domain {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ D) :
    roaHat D V f ⊆ D := by
  rintro x hx
  rcases mem_roaHat_iff.mp hx with ⟨hxD, _⟩ | rfl
  · exact hxD
  · exact h0

/-- For every non-zero state `x ∈ roaHat D V f`, the sublevel set `sublevelSet D V (V x)` is
contained in `roaHat D V f`. -/
theorem sublevelSet_subset_roaHat_of_mem_roaHat {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ roaHat D V f) (hx0 : x ≠ 0) :
    sublevelSet D V (V x) ⊆ roaHat D V f := by
  rcases mem_roaHat_iff.mp hx with ⟨_, hdot⟩ | rfl
  · exact fun z hz ↦ mem_roaHat_iff.mpr
      (Or.inl ⟨hz.1, fun y hyD hy0 hyz ↦ hdot y hyD hy0 (hyz.trans hz.2)⟩)
  · exact (hx0 rfl).elim

/-- For every non-zero state `x ∈ roaHat D V f`, the sublevel set `sublevelSet D V (V x)` lies
inside `strictDecayRegion D V f`. -/
theorem sublevelSet_subset_strictDecayRegion_of_mem_roaHat {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ roaHat D V f) (hx0 : x ≠ 0) :
    sublevelSet D V (V x) ⊆ strictDecayRegion D V f := by
  rcases mem_roaHat_iff.mp hx with ⟨_, hdot⟩ | rfl
  · intro y hy
    by_cases hy0 : y = 0
    · exact mem_strictDecayRegion_iff.mpr (Or.inr hy0)
    · exact mem_strictDecayRegion_iff.mpr (Or.inl ⟨hy.1, hdot y hy.1 hy0 hy.2⟩)
  · exact (hx0 rfl).elim

/-- Unconditional union representation: when `V` is strictly positive on `D \ {0}`, `roaHat D V f`
equals `{0}` together with the union of `sublevelSet D V c` over all `c ∈ admissibleLevelSet D V f`.
-/
theorem roaHat_eq_singleton_zero_union_biUnion {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x) :
    roaHat D V f = {0} ∪ ⋃ c ∈ admissibleLevelSet D V f, sublevelSet D V c := by
  ext x
  simp only [mem_roaHat_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
    mem_admissibleLevelSet_iff, mem_sublevelSet_iff]
  constructor
  · rintro (⟨hxD, hdot⟩ | rfl)
    · by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr ⟨V x, ⟨hVpos x hxD hx0, fun y hy hy0 ↦ hdot y hy.1 hy0 hy.2⟩, hxD, le_rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨c, ⟨_, hdot⟩, hxD, hxc⟩)
    · exact Or.inr rfl
    · exact Or.inl ⟨hxD, fun y hyD hy0 hyx ↦ hdot y ⟨hyD, hyx.trans hxc⟩ hy0⟩

/-- Every point of `D` strictly below `maxAdmissibleLevel D V f` belongs to `roaHat D V f` whenever
`admissibleLevelSet D V f` is nonempty and bounded above. -/
theorem strictSublevel_maxAdmissibleLevel_subset_roaHat {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hne : (admissibleLevelSet D V f).Nonempty)
    (hbdd : BddAbove (admissibleLevelSet D V f)) :
    {x ∈ D | V x < maxAdmissibleLevel D V f} ⊆ roaHat D V f := by
  rintro x ⟨hxD, hlt⟩
  obtain ⟨c, hc_adm, hxc⟩ := (lt_csSup_iff hbdd hne).mp hlt
  exact mem_roaHat_iff.mpr
    (Or.inl ⟨hxD, fun y hyD hy0 hyx ↦ hc_adm.2 y ⟨hyD, hyx.trans hxc.le⟩ hy0⟩)

/-- Under positive definiteness of `V` on `D`, `roaHat D V f` is contained in the closed-level
sublevel set `sublevelSet D V (maxAdmissibleLevel D V f)`. -/
theorem roaHat_subset_sublevelSet_maxAdmissibleLevel {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ D) (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x)
    (hne : (admissibleLevelSet D V f).Nonempty)
    (hbdd : BddAbove (admissibleLevelSet D V f)) :
    roaHat D V f ⊆ sublevelSet D V (maxAdmissibleLevel D V f) := by
  intro x hx
  rcases mem_roaHat_iff.mp hx with ⟨hxD, hdot⟩ | rfl
  · by_cases hx0 : x = 0
    · subst hx0
      exact ⟨h0, hV0 ▸ (maxAdmissibleLevel_pos hne hbdd).le⟩
    · have hadm : V x ∈ admissibleLevelSet D V f :=
        ⟨hVpos x hxD hx0, fun y hy hy0 ↦ hdot y hy.1 hy0 hy.2⟩
      exact ⟨hxD, le_maxAdmissibleLevel hadm hbdd⟩
  · exact ⟨h0, hV0 ▸ (maxAdmissibleLevel_pos hne hbdd).le⟩

/-- Whenever `maxAdmissibleLevel D V f` is not itself an element of `admissibleLevelSet D V f`,
`roaHat D V f` coincides exactly with the strict sublevel set
`{x ∈ D | V x < maxAdmissibleLevel D V f}`. -/
theorem roaHat_eq_strictSublevel_of_not_mem {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ D) (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x)
    (hne : (admissibleLevelSet D V f).Nonempty)
    (hbdd : BddAbove (admissibleLevelSet D V f))
    (hnot : maxAdmissibleLevel D V f ∉ admissibleLevelSet D V f) :
    roaHat D V f = {x ∈ D | V x < maxAdmissibleLevel D V f} := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_)
    (strictSublevel_maxAdmissibleLevel_subset_roaHat hne hbdd)
  have hsub := roaHat_subset_sublevelSet_maxAdmissibleLevel h0 hV0 hVpos hne hbdd hx
  refine ⟨hsub.1, lt_of_le_of_ne hsub.2 fun heq ↦ hnot ?_⟩
  have hc_pos : 0 < maxAdmissibleLevel D V f := maxAdmissibleLevel_pos hne hbdd
  have hx0 : x ≠ 0 := fun h ↦ by linarith [h ▸ heq, hV0]
  rcases mem_roaHat_iff.mp hx with ⟨_, hdot⟩ | rfl
  · rw [← heq]
    exact ⟨hVpos x hsub.1 hx0, fun y hy hy0 ↦ hdot y hy.1 hy0 hy.2⟩
  · exact (hx0 rfl).elim

/-- Continuity of `lieDeriv V f` on an open domain `D` when `V` is $C^1$ on `D` and `f` is
continuous on `D`. -/
private lemma continuousOn_lieDeriv {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hD : IsOpen D) (hV : ContDiffOn ℝ 1 V D) (hf : ContinuousOn f D) :
    ContinuousOn (lieDeriv V f) D := by
  have hfderiv : ContinuousOn (fderiv ℝ V) D :=
    (hV.continuousOn_fderivWithin hD.uniqueDiffOn le_rfl).congr
      fun x hx ↦ (fderivWithin_of_isOpen hD hx).symm
  exact isBoundedBilinearMap_apply.continuous.comp_continuousOn (hfderiv.prodMk hf)

/-- When `D` is open, `V` is $C^1$ on `D` with `V 0 = 0`, `f` is continuous on `D`, and some outer
sublevel set `sublevelSet D V (maxAdmissibleLevel D V f + η)` (`η > 0`) is compact, the supremum
`maxAdmissibleLevel D V f` cannot belong to `admissibleLevelSet D V f`. -/
theorem maxAdmissibleLevel_not_mem_of_isCompact_outer_sublevel {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hD : IsOpen D) (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0) (hf : ContinuousOn f D)
    (hne : (admissibleLevelSet D V f).Nonempty)
    (hbdd : BddAbove (admissibleLevelSet D V f))
    (hcomp : ∃ η > 0, IsCompact (sublevelSet D V (maxAdmissibleLevel D V f + η))) :
    maxAdmissibleLevel D V f ∉ admissibleLevelSet D V f := fun hmem ↦ by
  obtain ⟨η, hη, hK₀_comp⟩ := hcomp
  let cstar := maxAdmissibleLevel D V f
  have hc_pos : 0 < cstar := maxAdmissibleLevel_pos hne hbdd
  let K₀ := sublevelSet D V (cstar + η)
  have hK₀_D : K₀ ⊆ D := sublevelSet_subset_domain D V (cstar + η)
  have hV_cont : ContinuousOn V K₀ := hV.continuousOn.mono hK₀_D
  have hlie_cont : ContinuousOn (lieDeriv V f) K₀ :=
    (continuousOn_lieDeriv hD hV hf).mono hK₀_D
  let K : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m ↦
    {y ∈ K₀ | V y ≤ cstar + η / ((m : ℝ) + 1)} ∩
      ({y ∈ K₀ | cstar / 2 ≤ V y} ∩ {y ∈ K₀ | 0 ≤ lieDeriv V f y})
  have hK_closed : ∀ m, IsClosed (K m) := fun m ↦
    (hV_cont.preimage_isClosed_of_isClosed hK₀_comp.isClosed isClosed_Iic).inter
      ((hV_cont.preimage_isClosed_of_isClosed hK₀_comp.isClosed isClosed_Ici).inter
        (hlie_cont.preimage_isClosed_of_isClosed hK₀_comp.isClosed isClosed_Ici))
  have hK_comp : ∀ m, IsCompact (K m) := fun m ↦
    hK₀_comp.of_isClosed_subset (hK_closed m) fun _ hy ↦ hy.1.1
  by_cases hall : ∀ m, (K m).Nonempty
  · have hanti : Antitone K := fun m₁ m₂ hm y hy ↦ by
      refine ⟨⟨hy.1.1, hy.1.2.trans ?_⟩, hy.2⟩
      gcongr
    obtain ⟨ystar, hystar⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
        (fun m ↦ hanti (Nat.le_succ m)) hall (hK_comp 0) hK_closed
    have hy0 := Set.mem_iInter.mp hystar 0
    have hy_D : ystar ∈ D := hy0.1.1.1
    have hy_half : cstar / 2 ≤ V ystar := hy0.2.1.2
    have hy_lie : 0 ≤ lieDeriv V f ystar := hy0.2.2.2
    have hy_le : V ystar ≤ cstar := by
      have htend : Tendsto (fun m : ℕ ↦ cstar + η / ((m : ℝ) + 1)) atTop (𝓝 cstar) := by
        have hden : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
          tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
        simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
      exact ge_of_tendsto htend
        (Eventually.of_forall fun m ↦ (Set.mem_iInter.mp hystar m).1.2)
    have hy_ne : ystar ≠ 0 := fun h0y ↦ by linarith [h0y ▸ hy_half, hV0]
    exact not_lt_of_ge hy_lie (hmem.2 ystar ⟨hy_D, hy_le⟩ hy_ne)
  · push Not at hall
    obtain ⟨m, hm_empty⟩ := hall
    let c' := cstar + η / ((m : ℝ) + 1)
    have hstep_pos : 0 < η / ((m : ℝ) + 1) := div_pos hη (by positivity)
    have hstep_le : η / ((m : ℝ) + 1) ≤ η :=
      div_le_self hη.le (by exact_mod_cast Nat.le_add_left 1 m)
    have hc'_adm : c' ∈ admissibleLevelSet D V f := by
      refine ⟨by linarith, fun y hy hy_ne ↦ ?_⟩
      by_cases hle : V y ≤ cstar
      · exact hmem.2 y ⟨hy.1, hle⟩ hy_ne
      · have hgt : cstar < V y := not_le.mp hle
        by_contra hnot_neg
        have hyK₀ : y ∈ K₀ := ⟨hy.1, hy.2.trans (by linarith)⟩
        have hyKm : y ∈ K m :=
          ⟨⟨hyK₀, hy.2⟩, ⟨hyK₀, by linarith⟩, ⟨hyK₀, not_lt.mp hnot_neg⟩⟩
        exact (hm_empty ▸ hyKm : y ∈ (∅ : Set (EuclideanSpace ℝ (Fin n)))).elim
    have hc'_le : c' ≤ cstar := le_maxAdmissibleLevel hc'_adm hbdd
    linarith

/-- **Repaired continuous RoA characterization**: when `D` is open with `0 ∈ D`, `f` is locally
Lipschitz on `D` with `f 0 = 0`, `V` is $C^1$ and positive definite on `D`, and every non-zero
point `x ∈ roaHat D V f` has a compact sublevel set `sublevelSet D V (V x)`, the set `roaHat D V f`
is positively invariant and contained in `regionOfAttraction f D t₀` for every initial time `t₀`. -/
theorem isPositivelyInvariant_roaHat_and_subset_roa {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hD : IsOpen D) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ D)
    (hlip : LocallyLipschitzOn D f) (heq : f 0 = 0)
    (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x)
    (hcomp : ∀ x ∈ roaHat D V f, x ≠ 0 → IsCompact (sublevelSet D V (V x)))
    (t₀ : ℝ) :
    IsPositivelyInvariant f D (roaHat D V f) ∧
      roaHat D V f ⊆ regionOfAttraction f D t₀ := by
  refine ⟨⟨roaHat_subset_domain h0, fun x₀ hx₀ t₁ ↦ ?_⟩, fun x₀ hx₀ ↦ ?_⟩
  · by_cases hx0 : x₀ = 0
    · subst hx0
      have hconst := isSolutionFrom_const_of_eq_zero (t₀ := t₁) h0 heq
      refine ⟨⟨fun _ ↦ 0, hconst⟩, fun φ hφ t ht ↦ ?_⟩
      rw [hφ.eqOn_Ici hconst hlip ht]
      exact zero_mem_roaHat D V f
    · have hinv := isPositivelyInvariant_sublevelSet hD h0 hlip heq hV hV0 hVpos
        (hcomp x₀ hx₀ hx0) (sublevelSet_subset_strictDecayRegion_of_mem_roaHat hx₀ hx0)
      have hx₀_sub : x₀ ∈ sublevelSet D V (V x₀) := ⟨roaHat_subset_domain h0 hx₀, le_rfl⟩
      obtain ⟨hexists, hstay⟩ := hinv.2 x₀ hx₀_sub t₁
      exact ⟨hexists, fun φ hφ t ht ↦
        sublevelSet_subset_roaHat_of_mem_roaHat hx₀ hx0 (hstay φ hφ t ht)⟩
  · by_cases hx0 : x₀ = 0
    · subst hx0
      exact zero_mem_regionOfAttraction hlip h0 heq
    · have hx₀_sub : x₀ ∈ sublevelSet D V (V x₀) := ⟨roaHat_subset_domain h0 hx₀, le_rfl⟩
      exact (sublevelSet_subset_regionOfAttraction hD h0 hlip heq hV hV0 hVpos
        (hcomp x₀ hx₀ hx0) (sublevelSet_subset_strictDecayRegion_of_mem_roaHat hx₀ hx0) t₀).1
        hx₀_sub

/-- **Unconditional specialization to `neuralLyapunov` on `Set.univ`**: for any parameters
`θ : NeuralLyapunovParams n N`, positive definite matrix `P`, and locally Lipschitz vector field `f`
with `f 0 = 0`, `roaHat Set.univ (neuralLyapunov θ P) f` is positively invariant and contained in
`regionOfAttraction f Set.univ t₀` without any auxiliary compactness assumption. -/
theorem neuralLyapunov_roaHat_invariant_and_subset_roa {n N : ℕ}
    (θ : NeuralLyapunovParams n N) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hlip : LocallyLipschitzOn Set.univ f) (heq : f 0 = 0) (t₀ : ℝ) :
    IsPositivelyInvariant f Set.univ (roaHat Set.univ (neuralLyapunov θ P) f) ∧
      roaHat Set.univ (neuralLyapunov θ P) f ⊆ regionOfAttraction f Set.univ t₀ := by
  refine isPositivelyInvariant_roaHat_and_subset_roa isOpen_univ (Set.mem_univ 0) hlip heq
    ((contDiff_neuralLyapunov θ P).of_le (by simp)).contDiffOn
    (neuralLyapunov_zero θ P)
    (fun x _ hx ↦ neuralLyapunov_pos_of_posDef θ hP hx)
    (fun x _ _ ↦ ?_) t₀
  have hsub : sublevelSet Set.univ (neuralLyapunov θ P) (neuralLyapunov θ P x) =
      {y | neuralLyapunov θ P y ≤ neuralLyapunov θ P x} := by
    ext y; simp
  rw [hsub]
  exact isCompact_sublevel_neuralLyapunov θ hP (neuralLyapunov θ P x)

/-! ### 2. Counterexamples to Unrepaired Continuous RoA Claims -/

/-- Bounded-domain counterexample on `D = (-1, 1)²`: the smooth linear Hurwitz system
`f(x) = (-x₀ + 10 x₁, -x₁)` and positive-definite candidate
`V = neuralLyapunov 0 (diag(1, 100))` satisfy all standing hypotheses of the paper with
`roaHat D V f = D`, yet trajectories starting at `(1/2, 1/2) ∈ D` overshoot `|x₀| < 1` at
`t = 1/2`, so `roaHat D V f` is neither positively invariant in `D` nor contained in
`regionOfAttraction f D 0`. -/
theorem counterexample_roaHat_bounded_domain_not_invariant :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| < 1 ∧ |x 1| < 1}
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![-x 0 + 10 * x 1, -x 1]
    let V := neuralLyapunov (0 : NeuralLyapunovParams 2 1) (Matrix.diagonal ![1, 100])
    IsOpen D ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ D ∧
      ContDiff ℝ ⊤ f ∧
      LocallyLipschitzOn D f ∧
      f 0 = 0 ∧
      (jacobianMatrix f 0).IsHurwitzStable ∧
      IsAsymptoticallyStable f D 0 ∧
      (Matrix.diagonal (![1, 100] : Fin 2 → ℝ)).PosDef ∧
      ContDiffOn ℝ 1 V D ∧
      V 0 = 0 ∧
      (∀ x ∈ D, x ≠ 0 → 0 < V x) ∧
      roaHat D V f = D ∧
      ¬ IsPositivelyInvariant f D (roaHat D V f) ∧
      ¬ (roaHat D V f ⊆ regionOfAttraction f D 0) := by
  intro D f V
  have hproj0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  have hproj1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  have hD_open : IsOpen D :=
    (isOpen_lt hproj0.abs continuous_const).inter (isOpen_lt hproj1.abs continuous_const)
  have h0_D : (0 : EuclideanSpace ℝ (Fin 2)) ∈ D := by simp [D]
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(-1 : ℝ), 10; 0, -1]
  have hf_clm : f = ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) A) := by
    ext x i
    fin_cases i <;> simp [f, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hf_contDiff : ContDiff ℝ ⊤ f := by
    rw [hf_clm]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).contDiff
  have hlip_univ : LocallyLipschitzOn Set.univ f :=
    (hf_contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)).locallyLipschitz.locallyLipschitzOn
  have hlip_D : LocallyLipschitzOn D f := hlip_univ.mono (Set.subset_univ D)
  have hf0 : f 0 = 0 := by rw [hf_clm, map_zero]
  have hjac : jacobianMatrix f 0 = A := by
    rw [jacobianMatrix_def, hf_clm, (Matrix.toEuclideanCLM (𝕜 := ℝ) A).fderiv]
    exact (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).symm_apply_apply A
  have hHurwitz : (jacobianMatrix f 0).IsHurwitzStable := by
    rw [hjac, isHurwitzStable_iff_charpoly_roots_re_neg]
    intro μ hμ
    have hchar : (A.map (algebraMap ℝ ℂ)).charpoly = (Polynomial.X + 1) * (Polynomial.X + 1) := by
      rw [Matrix.charpoly, Matrix.det_fin_two]
      ext k
      simp [A, Matrix.charmatrix, Matrix.diagonal]
    rw [hchar, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      mul_eq_zero, or_self] at hμ
    have hμ_eq : μ = -1 := eq_neg_of_add_eq_zero_left hμ
    rw [hμ_eq]
    norm_num
  have hasymp : IsAsymptoticallyStable f D 0 :=
    lyapunov_indirect_method hD_open h0_D hlip_D hf0
      (hf_contDiff.differentiable (by simp) 0) hHurwitz
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 100]
  have hP : P.PosDef := by
    refine ⟨Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [P], fun x hx ↦ ?_⟩
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two,
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Fin.sum_univ_two, star_trivial, P, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add]
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (Finsupp.ext fun i ↦ by fin_cases i <;> assumption)
      have hsq : 0 < x 1 * 100 * x 1 := by nlinarith [mul_self_pos.mpr hx1]
      linarith [mul_self_nonneg (x 0)]
    · have hsq : 0 < x 0 * 1 * x 0 := by nlinarith [mul_self_pos.mpr hx0]
      linarith [mul_self_nonneg (x 1)]
  have hV_cd : ContDiffOn ℝ 1 V D :=
    ((contDiff_neuralLyapunov 0 P).of_le (by simp)).contDiffOn
  have hV0 : V 0 = 0 := neuralLyapunov_zero 0 P
  have hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x :=
    fun x _ hx ↦ neuralLyapunov_pos_of_posDef 0 hP hx
  have hlie_neg : ∀ y : EuclideanSpace ℝ (Fin 2), y ≠ 0 → lieDeriv V f y < 0 := by
    intro y hy
    rw [lieDeriv_apply, fderiv_neuralLyapunov_apply 0 (Matrix.isSymm_diagonal _) y (f y)]
    have hnet : neuralNet (0 : NeuralLyapunovParams 2 1) y -
        neuralNet (0 : NeuralLyapunovParams 2 1) 0 = 0 := by
      simp [neuralNet_def]
    have hquad : y.ofLp ⬝ᵥ P *ᵥ (f y).ofLp =
        -(y 0 - 5 * y 1) ^ 2 - 75 * (y 1) ^ 2 := by
      simp only [P, f, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hnet, zero_mul, zero_add, hquad]
    by_cases hy1 : y 1 = 0
    · have hy0 : y 0 ≠ 0 := fun h0 ↦ hy (by
        ext i; fin_cases i
        · exact h0
        · exact hy1)
      have hpos : 0 < (y 0 - 5 * y 1) ^ 2 := by rw [hy1]; simp [sq_pos_iff, hy0]
      linarith [sq_nonneg (y 1)]
    · have hpos : 0 < (y 1) ^ 2 := sq_pos_iff.mpr hy1
      linarith [sq_nonneg (y 0 - 5 * y 1)]
  have hroa_eq : roaHat D V f = D := by
    refine Set.Subset.antisymm (roaHat_subset_domain h0_D) fun x hxD ↦ ?_
    exact mem_roaHat_iff.mpr (Or.inl ⟨hxD, fun y _ hy0 _ ↦ hlie_neg y hy0⟩)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hx₀_D : x₀ ∈ D := by
    simp only [D, Set.mem_ofPred_eq, x₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hx₀_roa : x₀ ∈ roaHat D V f := by rw [hroa_eq]; exact hx₀_D
  have hno_sol : ¬ ∃ φ, IsSolutionFrom f D x₀ 0 φ := by
    rintro ⟨φ, hφ⟩
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let ψ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      ((1 / 2 + 5 * t) * Real.exp (-t)) • e₀ + ((1 / 2) * Real.exp (-t)) • e₁
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (f (ψ t)) t := fun t ↦ by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      have hg₀ : HasDerivAt (fun s : ℝ ↦ (1 / 2 + 5 * s) * Real.exp (-s))
          (5 * Real.exp (-t) + (1 / 2 + 5 * t) * (-Real.exp (-t))) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ 1 / 2 + 5 * s) 5 t := by
          simpa using ((hasDerivAt_id t).const_mul (5 : ℝ)).const_add (1 / 2 : ℝ)
        exact hlin.mul hexp
      have hg₁ : HasDerivAt (fun s : ℝ ↦ (1 / 2) * Real.exp (-s))
          ((1 / 2) * (-Real.exp (-t))) t := hexp.const_mul (1 / 2)
      refine ((hg₀.smul_const e₀).add (hg₁.smul_const e₁)).congr_deriv ?_
      ext i
      fin_cases i <;> simp [ψ, f, e₀, e₁]; ring
    have hψ_zero : ψ 0 = x₀ := by
      ext i
      fin_cases i <;> simp [ψ, x₀, e₀, e₁]
    have hψ_glob : ODE.IsGlobalForwardODESol f Set.univ x₀ ψ :=
      ⟨hψ_zero, fun _ _ ↦ Set.mem_univ _, fun t _ ↦ (hψ_deriv t).hasDerivWithinAt⟩
    have hφ_glob : ODE.IsGlobalForwardODESol f Set.univ x₀ φ :=
      (isSolutionFrom_zero_iff_isGlobalForwardODESol.mp hφ).mono_domain (Set.subset_univ D)
    have heq_half : φ (1 / 2) = ψ (1 / 2) :=
      ODE.eqOn_Ici_of_locallyLipschitzOn hlip_univ hφ_glob hψ_glob (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hφ_mem : φ (1 / 2) ∈ D := hφ.2.1 (1 / 2) (by norm_num)
    have habs_lt : |(ψ (1 / 2)) 0| < 1 := by
      rw [← heq_half]; exact hφ_mem.1
    have hψ_val : (ψ (1 / 2)) 0 = 3 * Real.exp (-(1 / 2 : ℝ)) := by
      simp [ψ, e₀, e₁]
      ring
    have hexp_half_lt : Real.exp (1 / 2 : ℝ) < 3 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 3 ^ 2 := by
        rw [sq, ← Real.exp_add]
        norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hgt_one : 1 < 3 * Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg]
      exact (lt_mul_inv_iff₀ (Real.exp_pos (1 / 2 : ℝ))).mpr (by linarith)
    linarith [le_abs_self ((ψ (1 / 2)) 0), hψ_val]
  refine ⟨hD_open, h0_D, hf_contDiff, hlip_D, hf0, hHurwitz, hasymp, hP, hV_cd, hV0, hVpos,
    hroa_eq, fun hinv ↦ hno_sol (hinv.2 x₀ hx₀_roa 0).1,
    fun hsub ↦ hno_sol (hsub hx₀_roa).2.1⟩

/-- Critical-level counterexample on `Set.univ` (`n = 1`): for the smooth bistable cubic system
`f(x) = -x₀ + x₀³` and coercive candidate `V = neuralLyapunov 0 1` (`V(x) = x₀²`), all sublevel
sets are compact and `maxAdmissibleLevel Set.univ V f = 1`, yet `roaHat Set.univ V f` is the open
unit ball `Metric.ball 0 1` whereas `sublevelSet Set.univ V 1` is `Metric.closedBall 0 1`, whose
boundary points `±1` are non-zero equilibria outside `regionOfAttraction f Set.univ 0`. -/
theorem counterexample_roaHat_ne_sublevelSet_maxAdmissibleLevel :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 ![-x 0 + (x 0) ^ 3]
    let V := neuralLyapunov (0 : NeuralLyapunovParams 1 1) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    ContDiff ℝ ⊤ f ∧
      LocallyLipschitzOn Set.univ f ∧
      f 0 = 0 ∧
      (jacobianMatrix f 0).IsHurwitzStable ∧
      IsAsymptoticallyStable f Set.univ 0 ∧
      (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      (∀ c, IsCompact (sublevelSet Set.univ V c)) ∧
      (admissibleLevelSet Set.univ V f).Nonempty ∧
      BddAbove (admissibleLevelSet Set.univ V f) ∧
      maxAdmissibleLevel Set.univ V f = 1 ∧
      roaHat Set.univ V f = Metric.ball 0 1 ∧
      sublevelSet Set.univ V (maxAdmissibleLevel Set.univ V f) = Metric.closedBall 0 1 ∧
      roaHat Set.univ V f ≠ sublevelSet Set.univ V (maxAdmissibleLevel Set.univ V f) ∧
      ¬ (sublevelSet Set.univ V (maxAdmissibleLevel Set.univ V f) ⊆
        regionOfAttraction f Set.univ 0) := by
  intro f V
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hf_repr : f = fun x ↦ (-p₀ x + (p₀ x) ^ 3) • e₀ := by
    ext x i
    fin_cases i
    simp [f, p₀, e₀]
  have hf_contDiff : ContDiff ℝ ⊤ f := by
    rw [hf_repr]
    exact ((p₀.contDiff.neg.add (p₀.contDiff.pow 3)).smul contDiff_const)
  have hlip : LocallyLipschitzOn Set.univ f :=
    (hf_contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)).locallyLipschitz.locallyLipschitzOn
  have hf0 : f 0 = 0 := by
    ext i; fin_cases i; simp [f]
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ^ 2 = (x 0) ^ 2 := fun x ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  have hf_fderiv0 : HasFDerivAt f (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    let δ : ℝ := min 1 ε
    have hδ : 0 < δ := lt_min one_pos hε
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1)) hδ] with h hh
    have hnorm_lt : ‖h‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using hh
    have hle1 : ‖h‖ ≤ 1 := hnorm_lt.le.trans (min_le_left _ _)
    have hleε : ‖h‖ ≤ ε := hnorm_lt.le.trans (min_le_right _ _)
    have hrem : f (0 + h) - f 0 -
        (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) h =
        WithLp.toLp 2 ![(h 0) ^ 3] := by
      ext i; fin_cases i; simp [f]
    rw [hrem]
    have hrem_norm : ‖(WithLp.toLp 2 ![(h 0) ^ 3] : EuclideanSpace ℝ (Fin 1))‖ = ‖h‖ ^ 3 := by
      have hsq : ‖(WithLp.toLp 2 ![(h 0) ^ 3] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
          (‖h‖ ^ 3) ^ 2 := by
        rw [hnorm_sq]
        simp only [Matrix.cons_val_zero]
        have hh2 := hnorm_sq h
        calc ((h 0) ^ 3) ^ 2 = ((h 0) ^ 2) ^ 3 := by ring
          _ = (‖h‖ ^ 2) ^ 3 := by rw [← hh2]
          _ = (‖h‖ ^ 3) ^ 2 := by ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(h 0) ^ 3] : EuclideanSpace ℝ (Fin 1)),
        pow_nonneg (norm_nonneg h) 3]
    rw [hrem_norm]
    have hprod : ‖h‖ * ‖h‖ ≤ 1 * ε := mul_le_mul hle1 hleε (norm_nonneg h) zero_le_one
    calc ‖h‖ ^ 3 = (‖h‖ * ‖h‖) * ‖h‖ := by ring
      _ ≤ (1 * ε) * ‖h‖ := mul_le_mul_of_nonneg_right hprod (norm_nonneg h)
      _ = ε * ‖h‖ := by ring
  have hHurwitz : (jacobianMatrix f 0).IsHurwitzStable := by
    rw [← Matrix.isHurwitzStable_toEuclideanCLM_iff, toEuclideanCLM_jacobianMatrix,
      hf_fderiv0.fderiv]
    exact ContinuousLinearMap.isHurwitzStable_neg_id
  have hasymp : IsAsymptoticallyStable f Set.univ 0 :=
    lyapunov_indirect_method isOpen_univ (Set.mem_univ 0) hlip hf0
      hf_fderiv0.differentiableAt hHurwitz
  have hP1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
    refine ⟨Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; simp, fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (Finsupp.ext fun i ↦ by fin_cases i; exact h0)
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_one,
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Fin.sum_univ_one, star_trivial, Matrix.one_apply_eq, mul_one]
    exact mul_self_pos.mpr hx0
  have hcomp : ∀ c, IsCompact (sublevelSet Set.univ V c) := fun c ↦ by
    have hsub : sublevelSet Set.univ V c = {x | V x ≤ c} := by ext x; simp
    rw [hsub]
    exact isCompact_sublevel_neuralLyapunov 0 hP1 c
  have hV_eq : ∀ x : EuclideanSpace ℝ (Fin 1), V x = (x 0) ^ 2 := fun x ↦ by
    simp [V, neuralLyapunov_def, neuralNet_def, dotProduct, sq]
  have hlie_eq : ∀ x : EuclideanSpace ℝ (Fin 1),
      lieDeriv V f x = -2 * (x 0) ^ 2 * (1 - (x 0) ^ 2) := fun x ↦ by
    rw [lieDeriv_apply, fderiv_neuralLyapunov_apply 0 Matrix.isSymm_one x (f x)]
    have hnet : neuralNet (0 : NeuralLyapunovParams 1 1) x -
        neuralNet (0 : NeuralLyapunovParams 1 1) 0 = 0 := by
      simp [neuralNet_def]
    rw [hnet, zero_mul, zero_add]
    simp only [f, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
    ring
  have hadm_eq : admissibleLevelSet Set.univ V f = Set.Ioo 0 1 := by
    ext c
    simp only [mem_admissibleLevelSet_iff, mem_sublevelSet_iff, Set.mem_univ, true_and,
      Set.mem_Ioo]
    constructor
    · rintro ⟨hc_pos, hdot⟩
      refine ⟨hc_pos, ?_⟩
      by_contra hge
      have h1_le : 1 ≤ c := not_lt.mp hge
      have he₀_ne : e₀ ≠ 0 := by
        intro h
        have : (1 : ℝ) = 0 := by simpa [e₀] using congr_arg (· 0) h
        norm_num at this
      have he₀_V : V e₀ ≤ c := by
        rw [hV_eq]; simpa [e₀] using h1_le
      have hlt := hdot e₀ he₀_V he₀_ne
      rw [hlie_eq] at hlt
      simp [e₀] at hlt
    · rintro ⟨hc_pos, hc_lt⟩
      refine ⟨hc_pos, fun x hxV hx0 ↦ ?_⟩
      have hx0_coord : x 0 ≠ 0 := fun h ↦ hx0 (by ext i; fin_cases i; exact h)
      rw [hV_eq] at hxV
      rw [hlie_eq]
      have hsq_pos : 0 < (x 0) ^ 2 := sq_pos_iff.mpr hx0_coord
      have h1_pos : 0 < 1 - (x 0) ^ 2 := by linarith
      nlinarith
  have hne : (admissibleLevelSet Set.univ V f).Nonempty := by
    rw [hadm_eq]; exact ⟨1 / 2, by norm_num⟩
  have hbdd : BddAbove (admissibleLevelSet Set.univ V f) := by
    rw [hadm_eq]; exact bddAbove_Ioo
  have hmax : maxAdmissibleLevel Set.univ V f = 1 := by
    rw [maxAdmissibleLevel_def, hadm_eq]
    exact csSup_Ioo zero_lt_one
  have hnot_mem : maxAdmissibleLevel Set.univ V f ∉ admissibleLevelSet Set.univ V f := by
    rw [hmax, hadm_eq]; simp
  have hroa_ball : roaHat Set.univ V f = Metric.ball 0 1 := by
    rw [roaHat_eq_strictSublevel_of_not_mem (Set.mem_univ 0) (neuralLyapunov_zero 0 1)
      (fun x _ hx ↦ neuralLyapunov_pos_of_posDef 0 hP1 hx) hne hbdd hnot_mem, hmax]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Metric.mem_ball, dist_zero_right]
    change V x < 1 ↔ ‖x‖ < 1
    rw [hV_eq x, ← hnorm_sq x]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg x], fun h ↦ by nlinarith [norm_nonneg x]⟩
  have hsub_cball : sublevelSet Set.univ V (maxAdmissibleLevel Set.univ V f) =
      Metric.closedBall 0 1 := by
    rw [hmax]
    ext x
    simp only [mem_sublevelSet_iff, Set.mem_univ, true_and, Metric.mem_closedBall, dist_zero_right]
    rw [hV_eq x, ← hnorm_sq x]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg x], fun h ↦ by nlinarith [norm_nonneg x]⟩
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [hnorm_sq]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  have hroa_ne : roaHat Set.univ V f ≠
      sublevelSet Set.univ V (maxAdmissibleLevel Set.univ V f) := by
    rw [hroa_ball, hsub_cball]
    intro heq
    have hmem : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      simp [Metric.mem_closedBall, he₀_norm]
    rw [← heq] at hmem
    simp [Metric.mem_ball, he₀_norm] at hmem
  have hnot_sub_roa : ¬ (sublevelSet Set.univ V (maxAdmissibleLevel Set.univ V f) ⊆
      regionOfAttraction f Set.univ 0) := by
    intro hsub
    have he₀_sub : e₀ ∈ sublevelSet Set.univ V (maxAdmissibleLevel Set.univ V f) := by
      rw [hsub_cball]; simp [Metric.mem_closedBall, he₀_norm]
    have hfe₀ : f e₀ = 0 := by
      ext i; fin_cases i; simp [f, e₀]
    have hconst : IsSolutionFrom f Set.univ e₀ 0 (fun _ ↦ e₀) :=
      isSolutionFrom_const_of_eq_zero (Set.mem_univ e₀) hfe₀
    have htend := (hsub he₀_sub).2.2 (fun _ ↦ e₀) hconst
    have he₀_zero : e₀ = 0 := tendsto_nhds_unique tendsto_const_nhds htend
    rw [he₀_zero, norm_zero] at he₀_norm
    norm_num at he₀_norm
  exact ⟨hf_contDiff, hlip, hf0, hHurwitz, hasymp, hP1, hcomp, hne, hbdd, hmax, hroa_ball,
    hsub_cball, hroa_ne, hnot_sub_roa⟩

/-! ### 3. Discrete Grid RoA `discreteRoaHat`, Cardinality Identities, and Loss Function -/

/-- Discrete grid region-of-attraction inner approximation
$\hat{\mathcal{R}}_{\mathcal{G}} = \{x_i \in \mathcal{G} \mid \forall x_j \in \mathcal{G},\,
V(x_j) \le V(x_i) \Rightarrow \dot{V}(x_j) < 0\}$. -/
noncomputable def discreteRoaHat {n : ℕ} (G : Finset (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  @Finset.filter _ (fun x_i ↦ ∀ x_j ∈ G, V x_j ≤ V x_i → lieDeriv V f x_j < 0)
    (Classical.decPred _) G

/-- Definitional unfolding of `discreteRoaHat`. -/
theorem discreteRoaHat_def {n : ℕ} (G : Finset (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    discreteRoaHat G V f =
      @Finset.filter _ (fun x_i ↦ ∀ x_j ∈ G, V x_j ≤ V x_i → lieDeriv V f x_j < 0)
        (Classical.decPred _) G := by
  rfl

/-- Membership characterization for `discreteRoaHat`. -/
@[simp, grind =]
theorem mem_discreteRoaHat_iff {n : ℕ} {G : Finset (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ discreteRoaHat G V f ↔
      x ∈ G ∧ ∀ x_j ∈ G, V x_j ≤ V x → lieDeriv V f x_j < 0 := by
  simp only [discreteRoaHat, Finset.mem_filter]

/-- `discreteRoaHat G V f` is a subset of the grid `G`. -/
theorem discreteRoaHat_subset {n : ℕ} (G : Finset (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    discreteRoaHat G V f ⊆ G :=
  fun _ hx ↦ (mem_discreteRoaHat_iff.mp hx).1

/-- Every point of a grid `G ⊆ D` (with `0 ∉ G`) that belongs to the continuous set `roaHat D V f`
also belongs to the discrete grid set `discreteRoaHat G V f`. -/
theorem roaHat_inter_grid_subset_discreteRoaHat {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {G : Finset (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h0G : (0 : EuclideanSpace ℝ (Fin n)) ∉ G)
    (hGD : (G : Set (EuclideanSpace ℝ (Fin n))) ⊆ D) :
    ∀ x ∈ G, x ∈ roaHat D V f → x ∈ discreteRoaHat G V f := by
  intro x hxG hx_roa
  have hx0 : x ≠ 0 := fun h ↦ h0G (h ▸ hxG)
  rcases mem_roaHat_iff.mp hx_roa with ⟨_, hdot⟩ | rfl
  · exact mem_discreteRoaHat_iff.mpr ⟨hxG, fun x_j hxjG hle ↦
      hdot x_j (hGD hxjG) (fun h ↦ h0G (h ▸ hxjG)) hle⟩
  · exact (hx0 rfl).elim

/-- Real-valued boolean indicator $\mathbb{I}(p) \in \{0, 1\}$. -/
noncomputable def boolIndicator (p : Prop) : ℝ :=
  @ite ℝ p (Classical.propDecidable p) 1 0

/-- Definitional unfolding of `boolIndicator`. -/
theorem boolIndicator_def (p : Prop) :
    boolIndicator p = @ite ℝ p (Classical.propDecidable p) 1 0 := by
  rfl

/-- `boolIndicator p` evaluates to `1` when `p` holds. -/
theorem boolIndicator_true {p : Prop} (hp : p) : boolIndicator p = 1 := by
  classical
  dsimp [boolIndicator]
  split_ifs
  rfl

/-- `boolIndicator p` evaluates to `0` when `¬ p` holds. -/
theorem boolIndicator_false {p : Prop} (hp : ¬ p) : boolIndicator p = 0 := by
  classical
  dsimp [boolIndicator]
  split_ifs
  rfl

/-- `boolIndicator p` is nonnegative for every proposition `p`. -/
theorem boolIndicator_nonneg (p : Prop) : 0 ≤ boolIndicator p := by
  classical
  dsimp [boolIndicator]
  split_ifs <;> norm_num

/-- `boolIndicator p` is at most `1` for every proposition `p`. -/
theorem boolIndicator_le_one (p : Prop) : boolIndicator p ≤ 1 := by
  classical
  dsimp [boolIndicator]
  split_ifs <;> norm_num

/-- Natural-number boolean indicator $\mathbb{I}_{\mathbb{N}}(p) \in \{0, 1\}$. -/
noncomputable def boolIndicatorNat (p : Prop) : ℕ :=
  @ite ℕ p (Classical.propDecidable p) 1 0

/-- Definitional unfolding of `boolIndicatorNat`. -/
theorem boolIndicatorNat_def (p : Prop) :
    boolIndicatorNat p = @ite ℕ p (Classical.propDecidable p) 1 0 := by
  rfl

/-- `boolIndicatorNat p` evaluates to `1` when `p` holds. -/
theorem boolIndicatorNat_true {p : Prop} (hp : p) : boolIndicatorNat p = 1 := by
  classical
  dsimp [boolIndicatorNat]
  split_ifs
  rfl

/-- `boolIndicatorNat p` evaluates to `0` when `¬ p` holds. -/
theorem boolIndicatorNat_false {p : Prop} (hp : ¬ p) : boolIndicatorNat p = 0 := by
  classical
  dsimp [boolIndicatorNat]
  split_ifs
  rfl

/-- `boolIndicatorNat p` is at most `1` for every proposition `p`. -/
theorem boolIndicatorNat_le_one (p : Prop) : boolIndicatorNat p ≤ 1 := by
  classical
  dsimp [boolIndicatorNat]
  split_ifs <;> omega

/-- Casting `boolIndicatorNat p` to `ℝ` recovers `boolIndicator p`. -/
@[simp]
theorem cast_boolIndicatorNat (p : Prop) :
    ((boolIndicatorNat p : ℕ) : ℝ) = boolIndicator p := by
  classical
  dsimp [boolIndicatorNat, boolIndicator]
  split_ifs <;> norm_num

private lemma min_boolIndicatorNat (p q : Prop) :
    min (boolIndicatorNat p) (boolIndicatorNat q) = boolIndicatorNat (p ∧ q) := by
  classical
  dsimp [boolIndicatorNat]
  split_ifs <;> simp_all

private lemma min_boolIndicator (p q : Prop) :
    min (boolIndicator p) (boolIndicator q) = boolIndicator (p ∧ q) := by
  classical
  dsimp [boolIndicator]
  split_ifs <;> simp_all

private lemma max_boolIndicator (p q : Prop) :
    max (boolIndicator p) (boolIndicator q) = boolIndicator (p ∨ q) := by
  classical
  dsimp [boolIndicator]
  split_ifs <;> simp_all

/-- **Repaired discrete cardinality identity over `ℕ`**: for every finite grid `G` (including
`G = ∅`), `(discreteRoaHat G V f).card` equals `G.card` minus the sum over `x_i ∈ G` of the maximum
(`G.sup`) of `min (boolIndicatorNat (V x_j ≤ V x_i)) (boolIndicatorNat (0 ≤ lieDeriv V f x_j))`. -/
theorem card_discreteRoaHat_eq_sub_sum_sup {n : ℕ}
    (G : Finset (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    (discreteRoaHat G V f).card =
      G.card - ∑ x_i ∈ G, G.sup (fun x_j ↦
        min (boolIndicatorNat (V x_j ≤ V x_i)) (boolIndicatorNat (0 ≤ lieDeriv V f x_j))) := by
  classical
  let bad : EuclideanSpace ℝ (Fin n) → Prop :=
    fun x_i ↦ ∃ x_j ∈ G, V x_j ≤ V x_i ∧ 0 ≤ lieDeriv V f x_j
  have hsup_eq : ∀ x_i ∈ G,
      G.sup (fun x_j ↦
        min (boolIndicatorNat (V x_j ≤ V x_i)) (boolIndicatorNat (0 ≤ lieDeriv V f x_j))) =
      if bad x_i then 1 else 0 := by
    intro x_i _
    simp_rw [min_boolIndicatorNat]
    split_ifs with hbad
    · refine le_antisymm (Finset.sup_le fun x_j _ ↦ boolIndicatorNat_le_one _) ?_
      obtain ⟨x_j, hxjG, hcond⟩ := hbad
      exact (boolIndicatorNat_true hcond).symm.trans_le
        (Finset.le_sup (f := fun y ↦ boolIndicatorNat (V y ≤ V x_i ∧ 0 ≤ lieDeriv V f y)) hxjG)
    · refine le_antisymm (Finset.sup_le fun x_j hxjG ↦ ?_) (Nat.zero_le _)
      have hnot : ¬ (V x_j ≤ V x_i ∧ 0 ≤ lieDeriv V f x_j) :=
        fun hc ↦ hbad ⟨x_j, hxjG, hc⟩
      rw [boolIndicatorNat_false hnot]
  have hsum : ∑ x_i ∈ G, G.sup (fun x_j ↦
        min (boolIndicatorNat (V x_j ≤ V x_i)) (boolIndicatorNat (0 ≤ lieDeriv V f x_j))) =
      (G.filter bad).card := by
    rw [Finset.sum_congr rfl hsup_eq, Finset.card_filter]
  have hfilter : discreteRoaHat G V f = G.filter (fun x_i ↦ ¬ bad x_i) := by
    ext x_i
    simp only [mem_discreteRoaHat_iff, Finset.mem_filter, bad]
    exact ⟨fun ⟨hxG, hall⟩ ↦ ⟨hxG, fun ⟨x_j, hxjG, hle, hge⟩ ↦
        not_lt_of_ge hge (hall x_j hxjG hle)⟩,
      fun ⟨hxG, hnbad⟩ ↦ ⟨hxG, fun x_j hxjG hle ↦
        lt_of_not_ge fun hge ↦ hnbad ⟨x_j, hxjG, hle, hge⟩⟩⟩
  have hpart : (G.filter bad).card + (G.filter (fun x_i ↦ ¬ bad x_i)).card = G.card := by
    have h1 : ∀ x ∈ G, (if bad x then 1 else 0) + (if ¬ bad x then 1 else 0) = (1 : ℕ) :=
      fun x _ ↦ by split_ifs <;> omega
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum, hfilter]
  omega

/-- **Repaired discrete cardinality identity over `ℝ`**: for every nonempty grid `G`, replacing the
printed outer $\min_j$ by $\max_j$ (`G.sup' hG`) yields `((discreteRoaHat G V f).card : ℝ)`. -/
theorem card_discreteRoaHat_real_eq_sub_sum_sup' {n : ℕ}
    {G : Finset (EuclideanSpace ℝ (Fin n))} (hG : G.Nonempty)
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ((discreteRoaHat G V f).card : ℝ) =
      (G.card : ℝ) - ∑ x_i ∈ G, G.sup' hG (fun x_j ↦
        min (boolIndicator (V x_j ≤ V x_i)) (boolIndicator (0 ≤ lieDeriv V f x_j))) := by
  classical
  let bad : EuclideanSpace ℝ (Fin n) → Prop :=
    fun x_i ↦ ∃ x_j ∈ G, V x_j ≤ V x_i ∧ 0 ≤ lieDeriv V f x_j
  have hsup_cast : ∀ x_i ∈ G,
      G.sup' hG (fun x_j ↦
        min (boolIndicator (V x_j ≤ V x_i)) (boolIndicator (0 ≤ lieDeriv V f x_j))) =
      ((G.sup (fun x_j ↦
        min (boolIndicatorNat (V x_j ≤ V x_i))
          (boolIndicatorNat (0 ≤ lieDeriv V f x_j))) : ℕ) : ℝ) := by
    intro x_i _
    simp_rw [min_boolIndicator, min_boolIndicatorNat]
    by_cases hbad : bad x_i
    · obtain ⟨x_j, hxjG, hcond⟩ := hbad
      have hreal : G.sup' hG (fun y ↦ boolIndicator (V y ≤ V x_i ∧ 0 ≤ lieDeriv V f y)) = 1 :=
        le_antisymm (Finset.sup'_le hG _ fun _ _ ↦ boolIndicator_le_one _)
          ((boolIndicator_true hcond).symm.trans_le
            (Finset.le_sup' (f := fun y ↦ boolIndicator (V y ≤ V x_i ∧ 0 ≤ lieDeriv V f y)) hxjG))
      have hnat : G.sup (fun y ↦ boolIndicatorNat (V y ≤ V x_i ∧ 0 ≤ lieDeriv V f y)) = 1 :=
        le_antisymm (Finset.sup_le fun _ _ ↦ boolIndicatorNat_le_one _)
          ((boolIndicatorNat_true hcond).symm.trans_le
            (Finset.le_sup (f := fun y ↦ boolIndicatorNat (V y ≤ V x_i ∧ 0 ≤ lieDeriv V f y))
              hxjG))
      rw [hreal, hnat, Nat.cast_one]
    · have ⟨x₀, hx₀G⟩ := hG
      have hfalse₀ : ¬ (V x₀ ≤ V x_i ∧ 0 ≤ lieDeriv V f x₀) := fun hc ↦ hbad ⟨x₀, hx₀G, hc⟩
      have hreal : G.sup' hG (fun y ↦ boolIndicator (V y ≤ V x_i ∧ 0 ≤ lieDeriv V f y)) = 0 := by
        refine le_antisymm (Finset.sup'_le hG _ fun y hyG ↦ ?_) ?_
        · rw [boolIndicator_false (fun hc ↦ hbad ⟨y, hyG, hc⟩)]
        · exact (boolIndicator_false hfalse₀).symm.trans_le
            (Finset.le_sup' (f := fun y ↦ boolIndicator (V y ≤ V x_i ∧ 0 ≤ lieDeriv V f y)) hx₀G)
      have hnat : G.sup (fun y ↦ boolIndicatorNat (V y ≤ V x_i ∧ 0 ≤ lieDeriv V f y)) = 0 :=
        le_antisymm (Finset.sup_le fun y hyG ↦
          (boolIndicatorNat_false (fun hc ↦ hbad ⟨y, hyG, hc⟩)).le) (Nat.zero_le _)
      rw [hreal, hnat, Nat.cast_zero]
  have hle : ∑ x_i ∈ G, G.sup (fun x_j ↦
      min (boolIndicatorNat (V x_j ≤ V x_i)) (boolIndicatorNat (0 ≤ lieDeriv V f x_j))) ≤
      G.card := by
    calc ∑ x_i ∈ G, G.sup (fun x_j ↦
            min (boolIndicatorNat (V x_j ≤ V x_i)) (boolIndicatorNat (0 ≤ lieDeriv V f x_j)))
        ≤ ∑ _x_i ∈ G, 1 := Finset.sum_le_sum fun _ _ ↦
          Finset.sup_le fun _ _ ↦ (min_le_left _ _).trans (boolIndicatorNat_le_one _)
      _ = G.card := by simp
  rw [card_discreteRoaHat_eq_sub_sum_sup, Nat.cast_sub hle, Nat.cast_sum,
    Finset.sum_congr rfl (fun x_i hx_i ↦ (hsup_cast x_i hx_i).symm)]

/-- **Dual De Morgan `Finset.inf'`-of-`max` cardinality identity**: for every nonempty grid `G`,
`((discreteRoaHat G V f).card : ℝ)` equals the sum over `x_i ∈ G` of `G.inf' hG` applied to
`max (boolIndicator (V x_i < V x_j)) (boolIndicator (lieDeriv V f x_j < 0))`. -/
theorem card_discreteRoaHat_real_eq_sum_inf'_max {n : ℕ}
    {G : Finset (EuclideanSpace ℝ (Fin n))} (hG : G.Nonempty)
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ((discreteRoaHat G V f).card : ℝ) =
      ∑ x_i ∈ G, G.inf' hG (fun x_j ↦
        max (boolIndicator (V x_i < V x_j)) (boolIndicator (lieDeriv V f x_j < 0))) := by
  classical
  have hterm : ∀ x_i ∈ G,
      G.inf' hG (fun x_j ↦
        max (boolIndicator (V x_i < V x_j)) (boolIndicator (lieDeriv V f x_j < 0))) =
      if x_i ∈ discreteRoaHat G V f then (1 : ℝ) else 0 := by
    intro x_i hx_i
    simp_rw [max_boolIndicator]
    split_ifs with hmem
    · have hall := (mem_discreteRoaHat_iff.mp hmem).2
      refine le_antisymm ?_ (Finset.le_inf' hG _ fun x_j hxjG ↦ ?_)
      · obtain ⟨x₀, hx₀G⟩ := hG
        exact (Finset.inf'_le _ hx₀G).trans (boolIndicator_le_one _)
      · have hor : V x_i < V x_j ∨ lieDeriv V f x_j < 0 := by
          rcases lt_or_ge (V x_i) (V x_j) with hlt | hle
          · exact Or.inl hlt
          · exact Or.inr (hall x_j hxjG hle)
        rw [boolIndicator_true hor]
    · have hnot : ∃ x_j ∈ G, ¬ (V x_i < V x_j ∨ lieDeriv V f x_j < 0) := by
        rw [mem_discreteRoaHat_iff, not_and] at hmem
        have hall := hmem hx_i
        push Not at hall
        obtain ⟨x_j, hxjG, hle, hge⟩ := hall
        exact ⟨x_j, hxjG, by push Not; exact ⟨hle, hge⟩⟩
      obtain ⟨x_j, hxjG, hfalse⟩ := hnot
      refine le_antisymm ?_ (Finset.le_inf' hG _ fun _ _ ↦ boolIndicator_nonneg _)
      exact (Finset.inf'_le _ hxjG).trans (boolIndicator_false hfalse).le
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  have hinter : G.filter (fun x_i ↦ x_i ∈ discreteRoaHat G V f) = discreteRoaHat G V f := by
    ext x
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hx ↦ discreteRoaHat_subset G V f hx
  rw [hinter]

/-- Two-point grid witness on `n = 1` (`f(x) = -x₀ + x₀³`, `V = neuralLyapunov 0 1`, and
`G = {1/2, 2}` excluding `0`) showing that `(discreteRoaHat G V f).card = 1` whereas the printed
outer-`min_j` formula evaluates to `2`. -/
theorem counterexample_card_discreteRoaHat_paper_inf' :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 ![-x 0 + (x 0) ^ 3]
    let V := neuralLyapunov (0 : NeuralLyapunovParams 1 1) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    ∃ (G : Finset (EuclideanSpace ℝ (Fin 1))) (hG : G.Nonempty),
      (G : Set (EuclideanSpace ℝ (Fin 1))) =
        {EuclideanSpace.single 0 (1 / 2 : ℝ), EuclideanSpace.single 0 (2 : ℝ)} ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∉ G ∧
      (discreteRoaHat G V f).card = 1 ∧
      (G.card : ℝ) - ∑ x_i ∈ G, G.inf' hG (fun x_j ↦
        min (boolIndicator (V x_j ≤ V x_i)) (boolIndicator (0 ≤ lieDeriv V f x_j))) = 2 ∧
      ((discreteRoaHat G V f).card : ℝ) ≠
        (G.card : ℝ) - ∑ x_i ∈ G, G.inf' hG (fun x_j ↦
          min (boolIndicator (V x_j ≤ V x_i)) (boolIndicator (0 ≤ lieDeriv V f x_j))) := by
  classical
  intro f V
  let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  let x₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (2 : ℝ)
  have hx₁_0 : x₁ 0 = 1 / 2 := by simp [x₁, EuclideanSpace.single]
  have hx₂_0 : x₂ 0 = 2 := by simp [x₂, EuclideanSpace.single]
  let G : Finset (EuclideanSpace ℝ (Fin 1)) := {x₁, x₂}
  have hG : G.Nonempty := ⟨x₁, by simp [G]⟩
  have hx₁₂ : x₁ ≠ x₂ := by
    intro h
    have h0 := congr_arg (· 0) h
    linarith [hx₁_0, hx₂_0]
  have h0G : (0 : EuclideanSpace ℝ (Fin 1)) ∉ G := by
    simp only [G, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 : (0 : ℝ) = x₁ 0 := congr_arg (· 0) h
      linarith [hx₁_0]
    · have h0 : (0 : ℝ) = x₂ 0 := congr_arg (· 0) h
      linarith [hx₂_0]
  have hV_eq : ∀ x : EuclideanSpace ℝ (Fin 1), V x = (x 0) ^ 2 := fun x ↦ by
    simp [V, neuralLyapunov_def, neuralNet_def, dotProduct, sq]
  have hlie_eq : ∀ x : EuclideanSpace ℝ (Fin 1),
      lieDeriv V f x = 2 * (x 0 * (-x 0 + (x 0) ^ 3)) := fun x ↦ by
    rw [lieDeriv_apply, fderiv_neuralLyapunov_apply 0 Matrix.isSymm_one x (f x)]
    have hnet : neuralNet (0 : NeuralLyapunovParams 1 1) x -
        neuralNet (0 : NeuralLyapunovParams 1 1) 0 = 0 := by
      simp [neuralNet_def]
    rw [hnet, zero_mul, zero_add]
    simp [f, dotProduct]
  have hVx₁ : V x₁ = 1 / 4 := by rw [hV_eq, hx₁_0]; ring
  have hVx₂ : V x₂ = 4 := by rw [hV_eq, hx₂_0]; ring
  have hliex₁ : lieDeriv V f x₁ = -3 / 8 := by rw [hlie_eq, hx₁_0]; ring
  have hliex₂ : lieDeriv V f x₂ = 24 := by rw [hlie_eq, hx₂_0]; ring
  have hdisc_eq : discreteRoaHat G V f = {x₁} := by
    ext x
    simp only [mem_discreteRoaHat_iff, Finset.mem_singleton, G, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | rfl, hall⟩
      · rfl
      · exfalso
        have hlt := hall x₂ (Or.inr rfl) le_rfl
        linarith [hliex₂]
    · rintro rfl
      refine ⟨Or.inl rfl, ?_⟩
      rintro y (rfl | rfl) hle
      · linarith [hliex₁]
      · linarith [hVx₁, hVx₂]
  have hcard_disc : (discreteRoaHat G V f).card = 1 := by
    rw [hdisc_eq, Finset.card_singleton]
  have hcard_G : G.card = 2 := Finset.card_pair hx₁₂
  have hinf_zero : ∀ x_i ∈ G,
      G.inf' hG (fun x_j ↦
        min (boolIndicator (V x_j ≤ V x_i)) (boolIndicator (0 ≤ lieDeriv V f x_j))) = 0 := by
    intro x_i _
    refine le_antisymm ?_
      (Finset.le_inf' hG _ fun _ _ ↦ le_min (boolIndicator_nonneg _) (boolIndicator_nonneg _))
    have hx₁_mem : x₁ ∈ G := by simp [G]
    have hfalse : ¬ (0 ≤ lieDeriv V f x₁) := by linarith [hliex₁]
    calc G.inf' hG (fun x_j ↦
            min (boolIndicator (V x_j ≤ V x_i)) (boolIndicator (0 ≤ lieDeriv V f x_j)))
        ≤ min (boolIndicator (V x₁ ≤ V x_i)) (boolIndicator (0 ≤ lieDeriv V f x₁)) :=
          Finset.inf'_le _ hx₁_mem
      _ ≤ boolIndicator (0 ≤ lieDeriv V f x₁) := min_le_right _ _
      _ = 0 := boolIndicator_false hfalse
  have hpaper_val : (G.card : ℝ) - ∑ x_i ∈ G, G.inf' hG (fun x_j ↦
      min (boolIndicator (V x_j ≤ V x_i)) (boolIndicator (0 ≤ lieDeriv V f x_j))) = 2 := by
    rw [Finset.sum_eq_zero hinf_zero, sub_zero, hcard_G]
    norm_num
  refine ⟨G, hG, by simp [G, x₁, x₂], h0G, hcard_disc, hpaper_val, ?_⟩
  rw [hcard_disc, hpaper_val]
  norm_num

/-- Discrete region-of-attraction training loss
$\mathcal{L}(\theta) = -\mathrm{card}(\hat{\mathcal{R}}_{\mathcal{G}})$ associated with
`neuralLyapunov θ P` on a finite grid `G`. -/
noncomputable def roaLoss {n N : ℕ} (G : Finset (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) (θ : NeuralLyapunovParams n N) : ℝ :=
  -((discreteRoaHat G (neuralLyapunov θ P) f).card : ℝ)

/-- Definitional equality for `roaLoss`. -/
theorem roaLoss_def {n N : ℕ} (G : Finset (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) (θ : NeuralLyapunovParams n N) :
    roaLoss G f P θ = -((discreteRoaHat G (neuralLyapunov θ P) f).card : ℝ) := by
  rfl

/-- `roaLoss G f P θ` is bounded below by `-(G.card : ℝ)`. -/
theorem neg_card_le_roaLoss {n N : ℕ} (G : Finset (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) (θ : NeuralLyapunovParams n N) :
    -(G.card : ℝ) ≤ roaLoss G f P θ :=
  neg_le_neg (Nat.cast_le.mpr (Finset.card_le_card (discreteRoaHat_subset G _ f)))

/-- `roaLoss G f P θ` is nonpositive. -/
theorem roaLoss_le_zero {n N : ℕ} (G : Finset (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) (θ : NeuralLyapunovParams n N) :
    roaLoss G f P θ ≤ 0 :=
  neg_nonpos.mpr (Nat.cast_nonneg _)

/-- Minimizing `roaLoss` is equivalent to maximizing the cardinality of `discreteRoaHat`. -/
theorem roaLoss_le_iff_card_le {n N : ℕ} (G : Finset (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {P₁ P₂ : Matrix (Fin n) (Fin n) ℝ} {θ₁ θ₂ : NeuralLyapunovParams n N} :
    roaLoss G f P₁ θ₁ ≤ roaLoss G f P₂ θ₂ ↔
      (discreteRoaHat G (neuralLyapunov θ₂ P₂) f).card ≤
        (discreteRoaHat G (neuralLyapunov θ₁ P₁) f).card := by
  simp only [roaLoss, neg_le_neg_iff, Nat.cast_le]

/-- Margin-reinforced discrete region-of-attraction set
$\hat{\mathcal{R}}_{\mathcal{G},\,\varepsilon_{\dot{V}}} = \{x_i \in \mathcal{G} \mid
\forall x_j \in \mathcal{G},\, V(x_j) \le V(x_i) \Rightarrow
\dot{V}(x_j) \le -\varepsilon_{\dot{V}}\}$. -/
noncomputable def discreteRoaHatMargin {n : ℕ} (G : Finset (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ε_dot : ℝ) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  @Finset.filter _ (fun x_i ↦ ∀ x_j ∈ G, V x_j ≤ V x_i → lieDeriv V f x_j ≤ -ε_dot)
    (Classical.decPred _) G

/-- Definitional unfolding of `discreteRoaHatMargin`. -/
theorem discreteRoaHatMargin_def {n : ℕ} (G : Finset (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ε_dot : ℝ) :
    discreteRoaHatMargin G V f ε_dot =
      @Finset.filter _ (fun x_i ↦ ∀ x_j ∈ G, V x_j ≤ V x_i → lieDeriv V f x_j ≤ -ε_dot)
        (Classical.decPred _) G := by
  rfl

/-- Membership characterization for `discreteRoaHatMargin`. -/
@[simp, grind =]
theorem mem_discreteRoaHatMargin_iff {n : ℕ} {G : Finset (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ε_dot : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ discreteRoaHatMargin G V f ε_dot ↔
      x ∈ G ∧ ∀ x_j ∈ G, V x_j ≤ V x → lieDeriv V f x_j ≤ -ε_dot := by
  simp only [discreteRoaHatMargin, Finset.mem_filter]

/-- `discreteRoaHatMargin G V f ε_dot` is antitonic in the derivative margin `ε_dot`. -/
theorem discreteRoaHatMargin_anti {n : ℕ} (G : Finset (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Antitone (discreteRoaHatMargin G V f) := by
  intro ε₁ ε₂ hε x hx
  obtain ⟨hxG, hall⟩ := mem_discreteRoaHatMargin_iff.mp hx
  exact mem_discreteRoaHatMargin_iff.mpr
    ⟨hxG, fun x_j hxjG hle ↦ (hall x_j hxjG hle).trans (neg_le_neg hε)⟩

/-- Whenever `0 < ε_dot`, the margin-reinforced set `discreteRoaHatMargin G V f ε_dot` is a subset
of `discreteRoaHat G V f`. -/
theorem discreteRoaHatMargin_subset_discreteRoaHat {n : ℕ}
    {G : Finset (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ε_dot : ℝ} (hε : 0 < ε_dot) :
    discreteRoaHatMargin G V f ε_dot ⊆ discreteRoaHat G V f := by
  intro x hx
  obtain ⟨hxG, hall⟩ := mem_discreteRoaHatMargin_iff.mp hx
  exact mem_discreteRoaHat_iff.mpr
    ⟨hxG, fun x_j hxjG hle ↦ (hall x_j hxjG hle).trans_lt (neg_lt_zero.mpr hε)⟩

end Papers.arxiv_2511_11026
