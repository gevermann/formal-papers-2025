module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Hanmin Li, Aadi Rane,
   Peter Richtárik, "The Ball-Proximal (="Broximal") Point Method: a New Algorithm, Convergence
   Theory, and Applications", arXiv:2502.02002 (arXiv:2502.02002v2),
   https://arxiv.org/abs/2502.02002. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_02002/README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Core Definitions and Basic Convex-Analytic Facts for the Ball-Proximal Point Method

This module formalizes the foundational definitions of `arXiv:2502.02002v2` (`arXiv:2502.02002`)
on the canonical Euclidean carrier `EuclideanSpace ℝ (Fin d)` under standard Lean axioms, together
with the basic convex-analytic identities and subdifferential calculus facts of Appendix C:

## Main declarations

- `Papers.arxiv_2502_02002.erealOfReal`, `Papers.arxiv_2502_02002.effDom`,
  `Papers.arxiv_2502_02002.minimizers`, `Papers.arxiv_2502_02002.realMinimizers`,
  `Papers.arxiv_2502_02002.optVal`, `Papers.arxiv_2502_02002.realOptVal`: effective domain,
  global minimizer sets, and optimal values for extended-real and real-valued objectives.
- `Papers.arxiv_2502_02002.brox`, `Papers.arxiv_2502_02002.realBrox`: the ball-proximal
  ("broximal") operator minimizing `f` over `Metric.closedBall x t`.
- `Papers.arxiv_2502_02002.IsBPMSeq`, `Papers.arxiv_2502_02002.IsRealBPMSeq`,
  `Papers.arxiv_2502_02002.mem_brox_of_mem_minimizers_of_norm_sub_le`: Ball-Proximal Point Method
  (`BPM`) iterate trajectories and one-step global optimality for large initial radius.
- `Papers.arxiv_2502_02002.ballEnvelope`, `Papers.arxiv_2502_02002.realBallEnvelope`: the ball
  envelope `x ↦ inf_{z ∈ B_t(x)} f(z)`.
- `Papers.arxiv_2502_02002.inner_sub_sub_eq_half_norm_sq`: three-point Euclidean identity.
- `Papers.arxiv_2502_02002.subdifferential_add_eq_of_intrinsicInterior_inter`,
  `Papers.arxiv_2502_02002.subdifferential_sum_eq_of_iInter_intrinsicInterior`: finite-dimensional
  Moreau–Rockafellar subdifferential sum rule under intersecting relative interiors.
- `Papers.arxiv_2502_02002.inner_gradient_sub_eq_bregmanDivergence`: four-point Bregman identity.
- `Papers.arxiv_2502_02002.subdifferential_charIndicator_eq_convexNormalCone`,
  `Papers.arxiv_2502_02002.convexNormalCone_closedBall`: indicator subdifferential and three-case
  normal cone of a closed Euclidean ball.

## Source correspondence

- `main.tex` (`arXiv:2502.02002v2`):
  - `\label{eq:main-prob}`: `effDom`, `minimizers`, `realMinimizers`, `optVal`, `realOptVal`.
  - `\label{def:ballprox}`: `brox`, `realBrox`.
  - `\label{eq:bppm}`: `IsBPMSeq`, `IsRealBPMSeq`,
    `mem_brox_of_mem_minimizers_of_norm_sub_le`.
  - `\label{def:ball-envelope}`: `ballEnvelope`, `realBallEnvelope`.
  - `\label{fact:1:3pointidentity}`:
    `inner_sub_sub_eq_half_norm_sq`.
  - `\label{fact:2:sum-rule-subdiff}`: `subdifferential_add_eq_of_intrinsicInterior_inter`,
    `subdifferential_sum_eq_of_iInter_intrinsicInterior`.
  - `\label{lemma:four-point-identity}`: `inner_gradient_sub_eq_bregmanDivergence`.
  - `\label{lemma:subfiff_id}`: `subdifferential_charIndicator_eq_convexNormalCone`.
  - `\label{lemma:subdiff_id_ball}`: `convexNormalCone_closedBall`,
    `convexNormalCone_closedBall_of_norm_eq`, `convexNormalCone_closedBall_of_norm_lt`,
    `convexNormalCone_closedBall_of_norm_gt`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2502_02002

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

/-! ### Extended-real coercion, effective domain, global minimizers, and optimal values -/

section ProblemSetup

variable {d : ℕ}

/-- Coercion of a real-valued objective `f : EuclideanSpace ℝ (Fin d) → ℝ` to an `EReal`-valued
objective `x ↦ (f x : EReal)`. -/
def erealOfReal (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  (f x : EReal)

/-- Definitional unfolding of `erealOfReal`. -/
theorem erealOfReal_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    erealOfReal f x = (f x : EReal) := rfl

@[simp, grind =]
theorem erealOfReal_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    erealOfReal f x = (f x : EReal) := rfl

/-- Every coerced real-valued objective is a proper potential on `EuclideanSpace ℝ (Fin d)`. -/
theorem isProperPotential_erealOfReal (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    VariationalAnalysis.IsProperPotential (erealOfReal f) :=
  ⟨fun x ↦ EReal.coe_ne_bot (f x), 0, EReal.coe_ne_top (f 0)⟩

/-- Epigraphical convexity of `erealOfReal f` is equivalent to `ConvexOn ℝ Set.univ f`. -/
theorem convex_epigraph_erealOfReal_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | erealOfReal f p.1 ≤ (p.2 : EReal)} ↔
      ConvexOn ℝ Set.univ f := by
  simpa [erealOfReal_def] using
    (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ) (u := f)).symm

/-- Lower semicontinuity of `erealOfReal f` follows from lower semicontinuity of `f`. -/
theorem lowerSemicontinuous_erealOfReal {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LowerSemicontinuous f) : LowerSemicontinuous (erealOfReal f) :=
  continuous_coe_real_ereal.comp_lowerSemicontinuous hf fun _ _ hxy ↦ EReal.coe_le_coe_iff.2 hxy

/-- Effective domain `dom f = {x | f x ≠ ⊤}` of an extended-real objective `f`. -/
def effDom (f : EuclideanSpace ℝ (Fin d) → EReal) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | f x ≠ ⊤}

/-- Definitional unfolding of `effDom`. -/
theorem effDom_def (f : EuclideanSpace ℝ (Fin d) → EReal) :
    effDom f = {x | f x ≠ ⊤} := rfl

@[simp, grind =]
theorem mem_effDom_iff {f : EuclideanSpace ℝ (Fin d) → EReal} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ effDom f ↔ f x ≠ ⊤ := Iff.rfl

@[simp, grind =]
theorem effDom_erealOfReal (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    effDom (erealOfReal f) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ EReal.coe_ne_top (f x)

/-- Set of global minimizers `𝒳_f = {x | IsMinOn f Set.univ x}` of an extended-real objective. -/
def minimizers (f : EuclideanSpace ℝ (Fin d) → EReal) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | IsMinOn f Set.univ x}

/-- Definitional unfolding of `minimizers`. -/
theorem minimizers_def (f : EuclideanSpace ℝ (Fin d) → EReal) :
    minimizers f = {x | IsMinOn f Set.univ x} := rfl

@[simp, grind =]
theorem mem_minimizers_iff {f : EuclideanSpace ℝ (Fin d) → EReal}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ minimizers f ↔ ∀ y, f x ≤ f y :=
  isMinOn_univ_iff

/-- Set of global minimizers `𝒳_f = {x | IsMinOn f Set.univ x}` of a real-valued objective. -/
def realMinimizers (f : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | IsMinOn f Set.univ x}

/-- Definitional unfolding of `realMinimizers`. -/
theorem realMinimizers_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    realMinimizers f = {x | IsMinOn f Set.univ x} := rfl

@[simp, grind =]
theorem mem_realMinimizers_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ realMinimizers f ↔ ∀ y, f x ≤ f y :=
  isMinOn_univ_iff

@[simp, grind =]
theorem minimizers_erealOfReal (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    minimizers (erealOfReal f) = realMinimizers f := by
  ext x
  simp [mem_minimizers_iff, mem_realMinimizers_iff]

/-- Every global minimizer of a proper potential lies in its effective domain. -/
theorem mem_effDom_of_mem_minimizers {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hf : VariationalAnalysis.IsProperPotential f) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ minimizers f) : x ∈ effDom f := by
  obtain ⟨z₀, hz₀⟩ := hf.exists_ne_top
  exact ne_top_of_le_ne_top hz₀ (mem_minimizers_iff.1 hx z₀)

/-- Extended-real global infimum `f_⋆ = ⨅ x, f x`. -/
def optVal (f : EuclideanSpace ℝ (Fin d) → EReal) : EReal :=
  ⨅ x, f x

/-- Definitional unfolding of `optVal`. -/
theorem optVal_def (f : EuclideanSpace ℝ (Fin d) → EReal) :
    optVal f = ⨅ x, f x := rfl

/-- At any global minimizer `x_star ∈ minimizers f`, `f x_star = optVal f`. -/
theorem apply_eq_optVal_of_mem_minimizers {f : EuclideanSpace ℝ (Fin d) → EReal}
    {x_star : EuclideanSpace ℝ (Fin d)} (hx : x_star ∈ minimizers f) :
    f x_star = optVal f :=
  le_antisymm (le_iInf (mem_minimizers_iff.1 hx)) (iInf_le f x_star)

/-- Real-valued global infimum `f_⋆ = ⨅ x, f x`. -/
def realOptVal (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ⨅ x, f x

/-- Definitional unfolding of `realOptVal`. -/
theorem realOptVal_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    realOptVal f = ⨅ x, f x := rfl

/-- At any global minimizer `x_star ∈ realMinimizers f`, `f x_star = realOptVal f`. -/
theorem apply_eq_realOptVal_of_mem_realMinimizers {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_star : EuclideanSpace ℝ (Fin d)} (hx : x_star ∈ realMinimizers f) :
    f x_star = realOptVal f := by
  have hbdd : BddBelow (Set.range f) := ⟨f x_star, by rintro _ ⟨y, rfl⟩; exact hx (mem_univ y)⟩
  exact le_antisymm (le_ciInf (mem_realMinimizers_iff.1 hx)) (ciInf_le hbdd x_star)

/-- For a lower semicontinuous potential `f`, `minimizers f` is closed in `ℝ^d`. -/
theorem isClosed_minimizers {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hlsc : LowerSemicontinuous f) : IsClosed (minimizers f) := by
  have hset : minimizers f = {x | f x ≤ optVal f} := by
    ext x
    simp only [mem_minimizers_iff, mem_ofPred, optVal_def, le_iInf_iff]
  rw [hset]
  exact hlsc.isClosed_preimage (optVal f)

/-- For a lower semicontinuous real function `f`, `realMinimizers f` is closed in `ℝ^d`. -/
theorem isClosed_realMinimizers {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlsc : LowerSemicontinuous f) : IsClosed (realMinimizers f) := by
  rw [← minimizers_erealOfReal]
  exact isClosed_minimizers (lowerSemicontinuous_erealOfReal hlsc)

end ProblemSetup

/-! ### Ball-proximal ("broximal") operator, BPM iterates, and ball envelope -/

section BroxAndEnvelope

variable {d : ℕ}

/-- The ball-proximal ("broximal") operator `brox_f^t(x) = argmin_{z ∈ B_t(x)} f(z)` of an
extended-real objective `f` over the closed Euclidean ball `Metric.closedBall x t`. -/
def brox (f : EuclideanSpace ℝ (Fin d) → EReal) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {z ∈ Metric.closedBall x t | IsMinOn f (Metric.closedBall x t) z}

/-- Definitional unfolding of `brox`. -/
theorem brox_def (f : EuclideanSpace ℝ (Fin d) → EReal) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    brox f t x = {z ∈ Metric.closedBall x t | IsMinOn f (Metric.closedBall x t) z} := rfl

@[simp, grind =]
theorem mem_brox_iff {f : EuclideanSpace ℝ (Fin d) → EReal} {t : ℝ}
    {x u : EuclideanSpace ℝ (Fin d)} :
    u ∈ brox f t x ↔ u ∈ Metric.closedBall x t ∧ ∀ z ∈ Metric.closedBall x t, f u ≤ f z :=
  and_congr_right fun _ ↦ isMinOn_iff

/-- The ball-proximal ("broximal") operator `brox_f^t(x) = argmin_{z ∈ B_t(x)} f(z)` of a
real-valued objective `f` over `Metric.closedBall x t`. -/
def realBrox (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {z ∈ Metric.closedBall x t | IsMinOn f (Metric.closedBall x t) z}

/-- Definitional unfolding of `realBrox`. -/
theorem realBrox_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    realBrox f t x = {z ∈ Metric.closedBall x t | IsMinOn f (Metric.closedBall x t) z} := rfl

@[simp, grind =]
theorem mem_realBrox_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}
    {x u : EuclideanSpace ℝ (Fin d)} :
    u ∈ realBrox f t x ↔ u ∈ Metric.closedBall x t ∧ ∀ z ∈ Metric.closedBall x t, f u ≤ f z :=
  and_congr_right fun _ ↦ isMinOn_iff

@[simp, grind =]
theorem brox_erealOfReal (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    brox (erealOfReal f) t x = realBrox f t x := by
  ext u
  simp [mem_brox_iff, mem_realBrox_iff]

/-- Every element `u ∈ brox f t x` satisfies `‖u - x‖ ≤ t`. -/
theorem norm_sub_le_of_mem_brox {f : EuclideanSpace ℝ (Fin d) → EReal} {t : ℝ}
    {x u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ brox f t x) : ‖u - x‖ ≤ t := by
  simpa [Metric.mem_closedBall, dist_eq_norm] using hu.1

/-- For `t ≥ 0` and `u ∈ brox f t x`, `f u ≤ f x`. -/
theorem apply_le_self_of_mem_brox {f : EuclideanSpace ℝ (Fin d) → EReal} {t : ℝ} (ht : 0 ≤ t)
    {x u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ brox f t x) : f u ≤ f x :=
  (mem_brox_iff.1 hu).2 x (Metric.mem_closedBall_self ht)

/-- When `x ∈ effDom f` and `t ≥ 0`, every `u ∈ brox f t x` lies in `effDom f`. -/
theorem mem_effDom_of_mem_brox {f : EuclideanSpace ℝ (Fin d) → EReal} {t : ℝ} (ht : 0 ≤ t)
    {x u : EuclideanSpace ℝ (Fin d)} (hx : x ∈ effDom f) (hu : u ∈ brox f t x) :
    u ∈ effDom f :=
  ne_top_of_le_ne_top hx (apply_le_self_of_mem_brox ht hu)

/-- One-step global optimality when the ball radius covers the distance to a global minimizer:
if `x_star ∈ minimizers f` and `‖x - x_star‖ ≤ t`, then `x_star ∈ brox f t x`. -/
theorem mem_brox_of_mem_minimizers_of_norm_sub_le {f : EuclideanSpace ℝ (Fin d) → EReal} {t : ℝ}
    {x x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ minimizers f)
    (hdist : ‖x - x_star‖ ≤ t) : x_star ∈ brox f t x := by
  rw [mem_brox_iff]
  refine ⟨by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hdist, fun z _ ↦ ?_⟩
  exact mem_minimizers_iff.1 hx_star z

/-- Predicate characterizing an iterate sequence `x : ℕ → ℝ^d` of the Ball-Proximal Point Method
(`BPM`) with radii sequence `t : ℕ → ℝ` for an extended-real objective `f`. -/
def IsBPMSeq (f : EuclideanSpace ℝ (Fin d) → EReal) (t : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ k : ℕ, x (k + 1) ∈ brox f (t k) (x k)

/-- Definitional unfolding of `IsBPMSeq`. -/
theorem isBPMSeq_def (f : EuclideanSpace ℝ (Fin d) → EReal) (t : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsBPMSeq f t x = ∀ k : ℕ, x (k + 1) ∈ brox f (t k) (x k) := rfl

@[simp, grind =]
theorem isBPMSeq_iff {f : EuclideanSpace ℝ (Fin d) → EReal} {t : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} :
    IsBPMSeq f t x ↔ ∀ k : ℕ, x (k + 1) ∈ brox f (t k) (x k) := Iff.rfl

/-- Predicate characterizing an iterate sequence `x : ℕ → ℝ^d` of `BPM` for a real-valued
objective `f`. -/
def IsRealBPMSeq (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ k : ℕ, x (k + 1) ∈ realBrox f (t k) (x k)

/-- Definitional unfolding of `IsRealBPMSeq`. -/
theorem isRealBPMSeq_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsRealBPMSeq f t x = ∀ k : ℕ, x (k + 1) ∈ realBrox f (t k) (x k) := rfl

@[simp, grind =]
theorem isRealBPMSeq_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} :
    IsRealBPMSeq f t x ↔ ∀ k : ℕ, x (k + 1) ∈ realBrox f (t k) (x k) := Iff.rfl

@[grind =]
theorem isBPMSeq_erealOfReal_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} :
    IsBPMSeq (erealOfReal f) t x ↔ IsRealBPMSeq f t x := by
  simp [isBPMSeq_iff, isRealBPMSeq_iff]

/-- Along any `BPM` trajectory with nonnegative radii starting at `x 0 ∈ effDom f`, all iterates
remain in `effDom f` and have non-increasing objective values. -/
theorem mem_effDom_and_antitone_of_isBPMSeq {f : EuclideanSpace ℝ (Fin d) → EReal} {t : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} (hseq : IsBPMSeq f t x) (ht : ∀ k, 0 ≤ t k)
    (hx₀ : x 0 ∈ effDom f) :
    (∀ k, x k ∈ effDom f) ∧ Antitone (fun k ↦ f (x k)) := by
  have hstep : ∀ k, f (x (k + 1)) ≤ f (x k) := fun k ↦
    apply_le_self_of_mem_brox (ht k) (hseq k)
  have hanti : Antitone (fun k ↦ f (x k)) := antitone_nat_of_succ_le hstep
  refine ⟨fun k ↦ ne_top_of_le_ne_top hx₀ (hanti (Nat.zero_le k)), hanti⟩

/-- The extended-real ball envelope `N_f^t(x) = ⨅ z ∈ B_t(x), f(z)` of radius `t`. -/
def ballEnvelope (f : EuclideanSpace ℝ (Fin d) → EReal) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  ⨅ z ∈ Metric.closedBall x t, f z

/-- Definitional unfolding of `ballEnvelope`. -/
theorem ballEnvelope_def (f : EuclideanSpace ℝ (Fin d) → EReal) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ballEnvelope f t x = ⨅ z ∈ Metric.closedBall x t, f z := rfl

/-- At any `u ∈ brox f t x`, `ballEnvelope f t x = f u`. -/
theorem ballEnvelope_eq_of_mem_brox {f : EuclideanSpace ℝ (Fin d) → EReal} {t : ℝ}
    {x u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ brox f t x) :
    ballEnvelope f t x = f u := by
  rw [mem_brox_iff] at hu
  exact le_antisymm (biInf_le f hu.1) (le_iInf₂ hu.2)

/-- The real-valued ball envelope `N_f^t(x) = sInf (f '' B_t(x))` of radius `t`. -/
def realBallEnvelope (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf (f '' Metric.closedBall x t)

/-- Definitional unfolding of `realBallEnvelope`. -/
theorem realBallEnvelope_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    realBallEnvelope f t x = sInf (f '' Metric.closedBall x t) := rfl

/-- At any `u ∈ realBrox f t x`, `realBallEnvelope f t x = f u`. -/
theorem realBallEnvelope_eq_of_mem_realBrox {f : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}
    {x u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ realBrox f t x) :
    realBallEnvelope f t x = f u := by
  rw [mem_realBrox_iff] at hu
  have hbdd : BddBelow (f '' Metric.closedBall x t) := by
    refine ⟨f u, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hu.2 z hz
  exact le_antisymm (csInf_le hbdd ⟨u, hu.1, rfl⟩)
    (le_csInf ⟨f u, u, hu.1, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hu.2 z hz))

end BroxAndEnvelope

/-! ### Appendix C: Basic convex-analytic identities and subdifferential calculus -/

section BasicFacts

variable {d : ℕ}

/-- Three-point Euclidean identity:
`⟪x - z, y - z⟫ = (1 / 2) * ‖x - z‖ ^ 2 - (1 / 2) * ‖x - y‖ ^ 2 + (1 / 2) * ‖z - y‖ ^ 2`. -/
theorem inner_sub_sub_eq_half_norm_sq (x y z : EuclideanSpace ℝ (Fin d)) :
    ⟪x - z, y - z⟫ =
      (1 / 2 : ℝ) * ‖x - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x - y‖ ^ 2 + (1 / 2 : ℝ) * ‖z - y‖ ^ 2 := by
  have hsub : x - y = (x - z) - (y - z) := by abel
  have hsq : ‖x - y‖ ^ 2 = ‖x - z‖ ^ 2 - 2 * ⟪x - z, y - z⟫ + ‖z - y‖ ^ 2 := by
    rw [hsub, norm_sub_sq_real, norm_sub_rev z y]
  linarith

/-- Four-point Bregman identity for a potential `φ : ℝ^d → ℝ` differentiable at `a` and `b`:
`⟪∇φ(a) - ∇φ(b), c - w⟫ = D_φ(c, b) + D_φ(w, a) - D_φ(c, a) - D_φ(w, b)`. -/
theorem inner_gradient_sub_eq_bregmanDivergence {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b : EuclideanSpace ℝ (Fin d)} (ha : DifferentiableAt ℝ φ a)
    (hb : DifferentiableAt ℝ φ b) (c w : EuclideanSpace ℝ (Fin d)) :
    ⟪gradient φ a - gradient φ b, c - w⟫ =
      bregmanDivergence φ c b + bregmanDivergence φ w a -
        bregmanDivergence φ c a - bregmanDivergence φ w b := by
  have hfa : ∀ v, fderiv ℝ φ a v = ⟪gradient φ a, v⟫ := fun v ↦ by
    rw [ha.hasGradientAt.hasFDerivAt.fderiv]
    simp
  have hfb : ∀ v, fderiv ℝ φ b v = ⟪gradient φ b, v⟫ := fun v ↦ by
    rw [hb.hasGradientAt.hasFDerivAt.fderiv]
    simp
  simp only [bregmanDivergence_def, hfa, hfb]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right,
    inner_sub_right, inner_sub_right]
  ring

/-- The subdifferential of the characteristic indicator `δ_X` of `X ⊆ ℝ^d` coincides with the
convex normal cone `N_X(y)` at every `y ∈ ℝ^d`. -/
theorem subdifferential_charIndicator_eq_convexNormalCone
    (X : Set (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (VariationalAnalysis.charIndicator X) y =
      VariationalAnalysis.convexNormalCone X y := by
  ext g
  by_cases hy : y ∈ X
  · rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff,
      VariationalAnalysis.mem_convexNormalCone_iff]
    refine ⟨fun ⟨_, hg⟩ ↦ ⟨hy, fun z hz ↦ ?_⟩, fun ⟨_, hg⟩ ↦ ⟨hy, fun z hz ↦ ?_⟩⟩
    · have h := hg z hz
      rwa [innerₗ_apply_apply, real_inner_comm] at h
    · rw [innerₗ_apply_apply, real_inner_comm]
      exact hg z hz
  · rw [VariationalAnalysis.subdifferential_charIndicator_of_notMem
      (innerₗ (EuclideanSpace ℝ (Fin d))) hy,
      VariationalAnalysis.convexNormalCone_of_notMem hy]

/-- Normal cone of a closed Euclidean ball `B_t(x)` (`t > 0`) on its boundary `‖x - y‖ = t`:
`N_{B_t(x)}(y) = {v | ∃ c : ℝ, 0 ≤ c ∧ v = c • (y - x)}`. -/
theorem convexNormalCone_closedBall_of_norm_eq {x y : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (ht : 0 < t) (hbdry : ‖x - y‖ = t) :
    VariationalAnalysis.convexNormalCone (Metric.closedBall x t) y =
      {g | ∃ c : ℝ, 0 ≤ c ∧ g = c • (y - x)} := by
  have hy_mem : y ∈ Metric.closedBall x t := by
    simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, hbdry]
  have hyx_norm : ‖y - x‖ = t := by rwa [norm_sub_rev]
  ext g
  rw [VariationalAnalysis.mem_convexNormalCone_iff, mem_ofPred]
  refine ⟨fun ⟨_, hg⟩ ↦ ?_, fun ⟨c, hc, hgc⟩ ↦ ⟨hy_mem, fun z hz ↦ ?_⟩⟩
  · by_cases hg0 : g = 0
    · exact ⟨0, le_rfl, by simp [hg0]⟩
    · have hgn : 0 < ‖g‖ := norm_pos_iff.2 hg0
      let z : EuclideanSpace ℝ (Fin d) := x + (t / ‖g‖) • g
      have hz_mem : z ∈ Metric.closedBall x t := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_pos ht hgn).le, div_mul_cancel₀ t hgn.ne']
      have hle := hg z hz_mem
      have hsub : z - y = (t / ‖g‖) • g - (y - x) := by dsimp [z]; abel
      rw [hsub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
      have hprod : t * ‖g‖ ≤ ⟪g, y - x⟫ := by
        have h1 : t / ‖g‖ * ‖g‖ ^ 2 = t * ‖g‖ := by field_simp [hgn.ne']
        linarith
      let c : ℝ := ‖g‖ / t
      have hc : 0 ≤ c := div_nonneg hgn.le ht.le
      refine ⟨c, hc, ?_⟩
      apply sub_eq_zero.1
      apply norm_eq_zero.1
      have hsq_nonpos : ‖g - c • (y - x)‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hc, mul_pow, hyx_norm,
          real_inner_smul_right]
        have hc1 : c ^ 2 * t ^ 2 = ‖g‖ ^ 2 := by dsimp [c]; field_simp [ht.ne']
        have hc2 : 2 * (c * ⟪g, y - x⟫) ≥ 2 * ‖g‖ ^ 2 := by
          dsimp [c]
          have hdiv : ‖g‖ / t * (t * ‖g‖) = ‖g‖ ^ 2 := by field_simp [ht.ne']
          nlinarith [mul_le_mul_of_nonneg_left hprod (div_nonneg hgn.le ht.le)]
        linarith
      exact sq_eq_zero_iff.1 (le_antisymm hsq_nonpos (sq_nonneg _))
  · subst hgc
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hzy : z - y = (z - x) - (y - x) := by abel
    rw [hzy, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, hyx_norm]
    have hcs : ⟪y - x, z - x⟫ ≤ t * t := by
      calc ⟪y - x, z - x⟫ ≤ ‖y - x‖ * ‖z - x‖ := real_inner_le_norm _ _
        _ = t * ‖z - x‖ := by rw [hyx_norm]
        _ ≤ t * t := mul_le_mul_of_nonneg_left hz ht.le
    exact mul_nonpos_of_nonneg_of_nonpos hc (by nlinarith)

/-- Normal cone of a closed Euclidean ball `B_t(x)` on its open interior `‖x - y‖ < t`:
`N_{B_t(x)}(y) = {0}`. -/
theorem convexNormalCone_closedBall_of_norm_lt {x y : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hlt : ‖x - y‖ < t) :
    VariationalAnalysis.convexNormalCone (Metric.closedBall x t) y = {0} := by
  have hy_mem : y ∈ Metric.closedBall x t := by
    simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, hlt.le]
  ext g
  rw [VariationalAnalysis.mem_convexNormalCone_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, hg⟩ ↦ ?_, fun hg0 ↦ ⟨hy_mem, fun _ _ ↦ by rw [hg0, inner_zero_left]⟩⟩
  by_contra hg0
  have hgn : 0 < ‖g‖ := norm_pos_iff.2 hg0
  let r : ℝ := (t - ‖x - y‖) / (2 * ‖g‖)
  have hr : 0 < r := div_pos (sub_pos.2 hlt) (by positivity)
  have hz_mem : y + r • g ∈ Metric.closedBall x t := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have htri : ‖y + r • g - x‖ ≤ ‖y - x‖ + ‖r • g‖ := by
      simpa [sub_add_eq_add_sub, add_comm] using norm_add_le (y - x) (r • g)
    rw [norm_sub_rev y x, norm_smul, Real.norm_of_nonneg hr.le] at htri
    have hrg : r * ‖g‖ = (t - ‖x - y‖) / 2 := by dsimp [r]; field_simp [hgn.ne']
    linarith
  have hle := hg (y + r • g) hz_mem
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
  nlinarith [sq_pos_of_pos hgn]

/-- Normal cone of a closed Euclidean ball `B_t(x)` outside the ball `‖x - y‖ > t`:
`N_{B_t(x)}(y) = ∅`. -/
theorem convexNormalCone_closedBall_of_norm_gt {x y : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hgt : t < ‖x - y‖) :
    VariationalAnalysis.convexNormalCone (Metric.closedBall x t) y = ∅ := by
  apply VariationalAnalysis.convexNormalCone_of_notMem
  simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le.2 hgt]

/-- Complete three-case characterization of the normal cone `N_{B_t(x)}(y)` of a closed Euclidean
ball of positive radius `t > 0`. -/
theorem convexNormalCone_closedBall (x y : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    VariationalAnalysis.convexNormalCone (Metric.closedBall x t) y =
      if ‖x - y‖ = t then {g | ∃ c : ℝ, 0 ≤ c ∧ g = c • (y - x)}
      else if ‖x - y‖ < t then {0}
      else ∅ := by
  split_ifs with heq hlt
  · exact convexNormalCone_closedBall_of_norm_eq ht heq
  · exact convexNormalCone_closedBall_of_norm_lt hlt
  · exact convexNormalCone_closedBall_of_norm_gt
      (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq))

/-! ### Finite-dimensional relative-interior Moreau–Rockafellar sum rule -/

private lemma exists_local_upper_bound_on_span
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hbot : ∀ z, f z ≠ ⊥) (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {x₀ : E} (hx₀ : x₀ ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}) :
    ∃ (r : ℝ) (M : ℝ), 0 < r ∧
      ∀ v ∈ Submodule.span ℝ {u | x₀ + u ∈ {x | f x ≠ ⊤}}, ‖v‖ < r →
        x₀ + v ∈ {x | f x ≠ ⊤} ∧ (f (x₀ + v)).toReal ≤ M := by
  let dom : Set E := {x | f x ≠ ⊤}
  have hx₀_dom : x₀ ∈ dom := intrinsicInterior_subset hx₀
  have haff : ∀ v ∈ Submodule.span ℝ {u | x₀ + u ∈ dom}, x₀ + v ∈ affineSpan ℝ dom := by
    intro v hv
    have hv_dir : v ∈ (affineSpan ℝ dom).direction := by
      rw [direction_affineSpan]
      have hsub : {u : E | x₀ + u ∈ dom} ⊆ (vectorSpan ℝ dom : Set E) := by
        intro u hu
        have hmem : (x₀ + u) -ᵥ x₀ ∈ vectorSpan ℝ dom := vsub_mem_vectorSpan ℝ hu hx₀_dom
        rwa [vsub_eq_sub, add_sub_cancel_left] at hmem
      exact (Submodule.span_eq (vectorSpan ℝ dom)) ▸ Submodule.span_mono hsub hv
    have hmem_aff : v +ᵥ x₀ ∈ affineSpan ℝ dom :=
      AffineSubspace.vadd_mem_of_mem_direction hv_dir (subset_affineSpan ℝ dom hx₀_dom)
    rwa [vadd_eq_add, add_comm] at hmem_aff
  have hev_dom := (TauCeti.mem_intrinsicInterior_iff_eventually.1 hx₀).2
  have hcont_ri : ContinuousOn (fun z ↦ (f z).toReal) (intrinsicInterior ℝ dom) :=
    (TauCeti.convexOn_toReal hconv hbot).continuousOn_intrinsicInterior
  obtain ⟨U, hU_nhds, hU_bound⟩ := Metric.mem_nhdsWithin_iff.1 <|
    (hcont_ri x₀ hx₀).preimage_mem_nhdsWithin
      (isOpen_Iio.mem_nhds (lt_add_one (f x₀).toReal))
  have hopen_ri : ∃ δ₁ > 0, ∀ y ∈ Metric.ball x₀ δ₁,
      y ∈ affineSpan ℝ dom → y ∈ intrinsicInterior ℝ dom := by
    obtain ⟨y₀, hy₀_int, rfl⟩ := mem_intrinsicInterior.1 hx₀
    obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hy₀_int)
    refine ⟨δ₁, hδ₁, fun y hy hya ↦ mem_intrinsicInterior.2 ⟨⟨y, hya⟩, hsub ?_, rfl⟩⟩
    simpa [Subtype.dist_eq] using hy
  obtain ⟨δ₁, hδ₁, hri_ball⟩ := hopen_ri
  obtain ⟨δ₂, hδ₂, hdom_ball⟩ := Metric.eventually_nhds_iff.1 hev_dom
  refine ⟨min U (min δ₁ δ₂), (f x₀).toReal + 1, lt_min hU_nhds (lt_min hδ₁ hδ₂),
    fun v hv hvn ↦ ?_⟩
  have hdist : dist (x₀ + v) x₀ < min U (min δ₁ δ₂) := by
    rwa [dist_eq_norm, add_sub_cancel_left]
  have hya : x₀ + v ∈ affineSpan ℝ dom := haff v hv
  have hmem_dom : x₀ + v ∈ dom :=
    hdom_ball (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))) hya
  have hmem_ri : x₀ + v ∈ intrinsicInterior ℝ dom :=
    hri_ball (x₀ + v) (Metric.mem_ball.2
      (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _)))) hya
  have hlt : (f (x₀ + v)).toReal < (f x₀).toReal + 1 := by
    have hmem_inter : x₀ + v ∈ Metric.ball x₀ U ∩ intrinsicInterior ℝ dom :=
      ⟨Metric.mem_ball.2 (lt_of_lt_of_le hdist (min_le_left _ _)), hmem_ri⟩
    exact mem_Iio.1 (hU_bound hmem_inter)
  exact ⟨hmem_dom, hlt.le⟩

private lemma subdifferential_add_eq_aux
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f g : E → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hri : (intrinsicInterior ℝ {z | f z ≠ ⊤} ∩ intrinsicInterior ℝ {z | g z ≠ ⊤}).Nonempty)
    (x : E) :
    TauCeti.subdifferential (innerₗ E) (fun z ↦ f z + g z) x =
      TauCeti.subdifferential (innerₗ E) f x +
        TauCeti.subdifferential (innerₗ E) g x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine Subset.antisymm (fun w hw ↦ ?_) fun w hw ↦ by
    rcases Set.mem_add.1 hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rw [TauCeti.mem_subdifferential_iff] at hw₁ hw₂ ⊢
    refine ⟨EReal.add_ne_bot_iff.2 ⟨hw₁.1, hw₂.1⟩, EReal.add_ne_top hw₁.2.1 hw₂.2.1, fun z ↦ ?_⟩
    have hlin : ((innerₗ E (z - x) (w₁ + w₂) : ℝ) : EReal) =
        (innerₗ E (z - x) w₁ : EReal) + (innerₗ E (z - x) w₂ : EReal) := by
      rw [map_add, EReal.coe_add]
    rw [hlin, ← EReal.coe_toReal hw₁.2.1 hw₁.1, ← EReal.coe_toReal hw₂.2.1 hw₂.1]
    have hcomm :
        ((f x).toReal : EReal) + ((g x).toReal : EReal) +
          ((innerₗ E (z - x) w₁ : EReal) + (innerₗ E (z - x) w₂ : EReal)) =
        (((f x).toReal : EReal) + (innerₗ E (z - x) w₁ : EReal)) +
          (((g x).toReal : EReal) + (innerₗ E (z - x) w₂ : EReal)) := by
      simp only [← EReal.coe_add]
      congr 1
      ring
    rw [hcomm, EReal.coe_toReal hw₁.2.1 hw₁.1, EReal.coe_toReal hw₂.2.1 hw₂.1]
    exact add_le_add (hw₁.2.2 z) (hw₂.2.2 z)
  have hsum_top : f x + g x ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hw
  have hfx_top : f x ≠ ⊤ := fun ht ↦
    hsum_top (ht ▸ EReal.top_add_of_ne_bot (hg_prop.ne_bot x))
  have hgx_top : g x ≠ ⊤ := fun ht ↦
    hsum_top (ht ▸ EReal.add_top_of_ne_bot (hf_prop.ne_bot x))
  let ft : E → EReal := fun z ↦ f z + ((innerₗ E z (-w) : ℝ) : EReal)
  have hft_bot : ∀ z, ft z ≠ ⊥ := fun z ↦
    EReal.add_ne_bot_iff.2 ⟨hf_prop.ne_bot z, EReal.coe_ne_bot _⟩
  have hft_dom : {z : E | ft z ≠ ⊤} = {z : E | f z ≠ ⊤} := by
    ext z
    simp only [mem_ofPred, ft, ne_eq, EReal.add_eq_top_iff, EReal.coe_ne_bot,
      EReal.coe_ne_top, and_false, or_false, not_false_eq_true, and_true]
  have hft_conv : Convex ℝ {p : E × ℝ | ft p.1 ≤ p.2} := by
    have h := (TauCeti.convex_epigraph_add_affine_iff (B := innerₗ E) (f := f) (-w) 0).2 hf_conv
    simpa [ft] using h
  have hmin_ft : ∀ z₁ ∈ {z : E | ft z ≠ ⊤}, ∀ z₂ ∈ {z : E | g z ≠ ⊤}, z₁ = z₂ →
      (ft x).toReal + (g x).toReal ≤ (ft z₁).toReal + (g z₂).toReal := by
    intro z₁ hz₁ _ hz₂ hzz
    subst hzz
    have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ E) hw z₁
    have hz₁_f : f z₁ ≠ ⊤ := by
      have : z₁ ∈ {z : E | f z ≠ ⊤} := hft_dom ▸ hz₁
      exact this
    have hfx_eq := EReal.coe_toReal hfx_top (hf_prop.ne_bot x)
    have hgx_eq := EReal.coe_toReal hgx_top (hg_prop.ne_bot x)
    have hfz_eq := EReal.coe_toReal hz₁_f (hf_prop.ne_bot z₁)
    have hgz_eq := EReal.coe_toReal hz₂ (hg_prop.ne_bot z₁)
    have hftx : (ft x).toReal = (f x).toReal - innerₗ E x w := by
      change (f x + ((innerₗ E x (-w) : ℝ) : EReal)).toReal = _
      conv_lhs => rw [← hfx_eq, ← EReal.coe_add, EReal.toReal_coe, map_neg]
      ring
    have hftz : (ft z₁).toReal = (f z₁).toReal - innerₗ E z₁ w := by
      change (f z₁ + ((innerₗ E z₁ (-w) : ℝ) : EReal)).toReal = _
      conv_lhs => rw [← hfz_eq, ← EReal.coe_add, EReal.toReal_coe, map_neg]
      ring
    rw [← hfx_eq, ← hgx_eq, ← hfz_eq, ← hgz_eq, ← EReal.coe_add, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff, map_sub, LinearMap.sub_apply] at hsub
    linarith
  obtain ⟨x₀, hx₀_f, hx₀_g⟩ := hri
  have hx₀_ft : x₀ ∈ intrinsicInterior ℝ {z : E | ft z ≠ ⊤} := by rwa [hft_dom]
  let Vf : Submodule ℝ E := Submodule.span ℝ {u | x₀ + u ∈ {z : E | ft z ≠ ⊤}}
  let Vg : Submodule ℝ E := Submodule.span ℝ {u | x₀ + u ∈ {z : E | g z ≠ ⊤}}
  let U : Submodule ℝ E := Vf ⊔ Vg
  have : CompleteSpace Vf := FiniteDimensional.completeSpace ℝ Vf
  have : CompleteSpace Vg := FiniteDimensional.completeSpace ℝ Vg
  have : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  have hmem_Vf : ∀ z ∈ {z : E | ft z ≠ ⊤}, z - x₀ ∈ Vf := fun z hz ↦
    Submodule.subset_span (by simpa using hz)
  have hmem_Vg : ∀ z ∈ {z : E | g z ≠ ⊤}, z - x₀ ∈ Vg := fun z hz ↦
    Submodule.subset_span (by simpa using hz)
  have hdiff_U : ∀ z₁ ∈ {z : E | ft z ≠ ⊤}, ∀ z₂ ∈ {z : E | g z ≠ ⊤}, z₁ - z₂ ∈ U :=
    fun z₁ hz₁ z₂ hz₂ ↦ by
      have heq : z₁ - z₂ = (z₁ - x₀) - (z₂ - x₀) := by abel
      rw [heq]
      exact U.sub_mem (Submodule.mem_sup_left (hmem_Vf z₁ hz₁))
        (Submodule.mem_sup_right (hmem_Vg z₂ hz₂))
  obtain ⟨rf, Mf, hrf, hbf⟩ := exists_local_upper_bound_on_span hft_bot hft_conv hx₀_ft
  obtain ⟨rg, Mg, hrg, hbg⟩ := exists_local_upper_bound_on_span hg_prop.ne_bot hg_conv hx₀_g
  let subLin : (Vf × Vg) →ₗ[ℝ] U :=
    { toFun := fun p ↦ ⟨(p.1 : E) - (p.2 : E),
        U.sub_mem (Submodule.mem_sup_left p.1.2) (Submodule.mem_sup_right p.2.2)⟩
      map_add' := fun p q ↦ by ext; simp; abel
      map_smul' := fun c p ↦ by ext; simp [smul_sub] }
  let subCLM : (Vf × Vg) →L[ℝ] U := subLin.toContinuousLinearMap
  have hsurj : Function.Surjective subCLM := by
    rintro ⟨u, hu⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hu
    exact ⟨(⟨u₁, hu₁⟩, ⟨-u₂, Vg.neg_mem hu₂⟩), by ext; simp [subCLM, subLin]⟩
  have hopen_map : IsOpenMap subCLM := subCLM.isOpenMap hsurj
  let Bprod : Set (Vf × Vg) := Metric.ball 0 rf ×ˢ Metric.ball 0 rg
  have hBprod_open : IsOpen Bprod := isOpen_ball.prod isOpen_ball
  have hzero_mem : (0 : U) ∈ subCLM '' Bprod :=
    ⟨0, ⟨Metric.mem_ball_self hrf, Metric.mem_ball_self hrg⟩, map_zero subCLM⟩
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1
    ((hopen_map Bprod hBprod_open).mem_nhds hzero_mem)
  let c₀ : ℝ := (ft x).toReal + (g x).toReal
  let D : Set (U × ℝ) := {q | ∃ z₁ ∈ {z : E | ft z ≠ ⊤}, ∃ z₂ ∈ {z : E | g z ≠ ⊤},
    (q.1 : E) = z₁ - z₂ ∧ (ft z₁).toReal + (g z₂).toReal < q.2}
  have hD_conv : Convex ℝ D := by
    rintro ⟨u₁, t₁⟩ ⟨z₁, hz₁, z₂, hz₂, hu₁, ht₁⟩ ⟨v₁, s₁⟩ ⟨w₁, hw₁, w₂, hw₂, hv₁, hs₁⟩
      a b ha hb hab
    dsimp at hu₁ ht₁ hv₁ hs₁
    have hft_cv := (TauCeti.convexOn_toReal hft_conv hft_bot).2 hz₁ hw₁ ha hb hab
    have hg_cv := (TauCeti.convexOn_toReal hg_conv hg_prop.ne_bot).2 hz₂ hw₂ ha hb hab
    have hz₁_comb : a • z₁ + b • w₁ ∈ {z : E | ft z ≠ ⊤} :=
      (TauCeti.convex_setOf_ne_top hft_conv) hz₁ hw₁ ha hb hab
    have hz₂_comb : a • z₂ + b • w₂ ∈ {z : E | g z ≠ ⊤} :=
      (TauCeti.convex_setOf_ne_top hg_conv) hz₂ hw₂ ha hb hab
    refine ⟨a • z₁ + b • w₁, hz₁_comb, a • z₂ + b • w₂, hz₂_comb, ?_, ?_⟩
    · change a • (u₁ : E) + b • (v₁ : E) = _
      rw [hu₁, hv₁]; module
    · change (ft (a • z₁ + b • w₁)).toReal + (g (a • z₂ + b • w₂)).toReal < a * t₁ + b * s₁
      simp only [smul_eq_mul] at hft_cv hg_cv
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simp at hft_cv hg_cv ⊢; linarith
      · have h1 := mul_lt_mul_of_pos_left ht₁ ha_pos
        have h2 := mul_le_mul_of_nonneg_left hs₁.le hb
        linarith
  let Box : Set (U × ℝ) := Metric.ball 0 δ ×ˢ Set.Ioi (Mf + Mg)
  have hBox_open : IsOpen Box := isOpen_ball.prod isOpen_Ioi
  have hBox_sub : Box ⊆ D := by
    rintro ⟨u, t⟩ ⟨hu_ball, ht_gt⟩
    obtain ⟨⟨vf, vg⟩, ⟨hvf, hvg⟩, hsub_eq⟩ := hδ_sub hu_ball
    rw [Metric.mem_ball, dist_zero_right] at hvf hvg
    obtain ⟨hz₁_dom, hz₁_le⟩ := hbf (vf : E) vf.2 hvf
    obtain ⟨hz₂_dom, hz₂_le⟩ := hbg (vg : E) vg.2 hvg
    refine ⟨x₀ + (vf : E), hz₁_dom, x₀ + (vg : E), hz₂_dom, ?_, ?_⟩
    · have hval : ((subCLM (vf, vg) : U) : E) = (u : E) := congrArg Subtype.val hsub_eq
      dsimp [subCLM, subLin] at hval
      calc (u : E) = (vf : E) - (vg : E) := hval.symm
        _ = (x₀ + (vf : E)) - (x₀ + (vg : E)) := by abel
    · exact (add_le_add hz₁_le hz₂_le).trans_lt (mem_Ioi.1 ht_gt)
  have hBox_int : Box ⊆ interior D := interior_maximal hBox_sub hBox_open
  have hnot_mem : ((0 : U), c₀) ∉ interior D := by
    intro hmem
    rcases interior_subset hmem with ⟨z₁, hz₁, z₂, hz₂, hdiff0, hlt⟩
    have hzz : z₁ = z₂ := sub_eq_zero.1 hdiff0.symm
    linarith [hmin_ft z₁ hz₁ z₂ hz₂ hzz]
  obtain ⟨Λ, hΛ⟩ := geometric_hahn_banach_open_point
    hD_conv.interior isOpen_interior hnot_mem
  let ℓ : U →L[ℝ] ℝ := Λ.comp (ContinuousLinearMap.inl ℝ U ℝ)
  let α : ℝ := Λ (0, 1)
  have hΛ_apply : ∀ (u : U) (t : ℝ), Λ (u, t) = ℓ u + α * t := fun u t ↦ by
    have hdecomp : (u, t) = (u, 0) + t • ((0 : U), (1 : ℝ)) := by ext <;> simp
    rw [hdecomp, map_add, map_smul, smul_eq_mul]
    dsimp [ℓ, α]
    ring
  have hα_neg : α < 0 := by
    have h1 : ∀ R > Mf + Mg, Λ (0, R) < Λ (0, c₀) := fun R hR ↦
      hΛ (0, R) (hBox_int ⟨Metric.mem_ball_self hδ, hR⟩)
    by_contra hα_nonneg
    push Not at hα_nonneg
    rcases eq_or_lt_of_le hα_nonneg with hα0 | hα_pos
    · have h0 := h1 (Mf + Mg + 1) (by linarith)
      rw [hΛ_apply, hΛ_apply, map_zero, ← hα0] at h0
      linarith
    · let R := max (Mf + Mg + 1) (c₀ + 1)
      have hR := h1 R (lt_of_lt_of_le (lt_add_one _) (le_max_left _ _))
      have hcR : c₀ < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      rw [hΛ_apply, hΛ_apply, map_zero, zero_add] at hR
      nlinarith
  have hsep : ∀ z₁ (hz₁ : z₁ ∈ {z : E | ft z ≠ ⊤}) z₂ (hz₂ : z₂ ∈ {z : E | g z ≠ ⊤}),
      c₀ ≤ (α⁻¹ • ℓ) ⟨z₁ - z₂, hdiff_U z₁ hz₁ z₂ hz₂⟩ +
        ((ft z₁).toReal + (g z₂).toReal) := by
    intro z₁ hz₁ z₂ hz₂
    set u : U := ⟨z₁ - z₂, hdiff_U z₁ hz₁ z₂ hz₂⟩
    set T : ℝ := (ft z₁).toReal + (g z₂).toReal
    have hpos : 0 < -α := neg_pos.2 hα_neg
    have hineq0 : ℓ u + α * T ≤ α * c₀ := by
      by_contra hcontra
      have hgt : α * c₀ < ℓ u + α * T := not_le.1 hcontra
      let δ₀ : ℝ := ℓ u + α * T - α * c₀
      have hδ₀ : 0 < δ₀ := sub_pos.2 hgt
      let ε : ℝ := δ₀ / (2 * (-α))
      have hε : 0 < ε := div_pos hδ₀ (by positivity)
      have hqD : (u, T + ε) ∈ D := ⟨z₁, hz₁, z₂, hz₂, rfl, by linarith⟩
      let p₀ : U × ℝ := (0, Mf + Mg + 1)
      have hp₀ : p₀ ∈ interior D :=
        hBox_int ⟨Metric.mem_ball_self hδ, mem_Ioi.2 (lt_add_one _)⟩
      let A : ℝ := ℓ u + α * (T + ε)
      let P : ℝ := α * (Mf + Mg + 1)
      have hA_sub : A - α * c₀ = δ₀ / 2 := by
        dsimp [A, ε, δ₀]
        field_simp [hα_neg.ne]
        ring
      let θ : ℝ := min (1 / 2) ((δ₀ / 4) / (|A - P| + 1))
      have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hp₀_shift : (u, T + ε) + (p₀ - (u, T + ε)) ∈ interior D := by
        rwa [add_sub_cancel]
      have hmem_int : (u, T + ε) + θ • (p₀ - (u, T + ε)) ∈ interior D :=
        hD_conv.add_smul_mem_interior hqD hp₀_shift ⟨hθ0, hθ1.le⟩
      have hlt := hΛ _ hmem_int
      rw [map_add, map_smul, map_sub, smul_eq_mul,
        hΛ_apply, hΛ_apply, hΛ_apply, map_zero, zero_add, zero_add] at hlt
      have hlt' : A + θ * (P - A) < α * c₀ := hlt
      have hθ_le : θ * (|A - P| + 1) ≤ δ₀ / 4 := by
        have hm : θ ≤ (δ₀ / 4) / (|A - P| + 1) := min_le_right _ _
        exact (le_div_iff₀ (by positivity)).1 hm
      have hAP_le : θ * (A - P) ≤ δ₀ / 4 := by
        have habs : A - P ≤ |A - P| + 1 := by linarith [le_abs_self (A - P)]
        exact (mul_le_mul_of_nonneg_left habs hθ0.le).trans hθ_le
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hineq0 (inv_pos.2 hpos).le
    simp only [smul_apply, smul_eq_mul]
    have h1 : (-α)⁻¹ * (α * c₀) = -c₀ := by field_simp [hα_neg.ne]
    have h2 : (-α)⁻¹ * (ℓ u + α * T) = -(α⁻¹ * ℓ u) - T := by
      field_simp [hα_neg.ne]
      ring
    linarith
  let vU : U := (InnerProductSpace.toDual ℝ U).symm (α⁻¹ • ℓ)
  let v₀ : E := (vU : E)
  have hv_apply : ∀ u : U, (α⁻¹ • ℓ) u = ⟪(u : E), v₀⟫ := fun u ↦ by
    have heq : InnerProductSpace.toDual ℝ U vU = α⁻¹ • ℓ :=
      LinearIsometryEquiv.apply_symm_apply (InnerProductSpace.toDual ℝ U) (α⁻¹ • ℓ)
    rw [← heq, InnerProductSpace.toDual_apply_apply, Submodule.coe_inner, real_inner_comm]
  have hx_ft : ft x ≠ ⊤ := by
    have : x ∈ {z : E | ft z ≠ ⊤} := hft_dom.symm ▸ hfx_top
    exact this
  have hv_ft : -v₀ ∈ TauCeti.subdifferential (innerₗ E) ft x := by
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hft_bot hx_ft]
    intro z₁ hz₁
    have h := hsep z₁ hz₁ x hgx_top
    rw [hv_apply] at h
    change (ft x).toReal + ⟪z₁ - x, -v₀⟫ ≤ (ft z₁).toReal
    rw [inner_neg_right]
    dsimp [c₀] at h
    linarith
  have hv_g : v₀ ∈ TauCeti.subdifferential (innerₗ E) g x := by
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hg_prop.ne_bot hgx_top]
    intro z₂ hz₂
    have h := hsep x hx_ft z₂ hz₂
    rw [hv_apply] at h
    change (g x).toReal + ⟪z₂ - x, v₀⟫ ≤ (g z₂).toReal
    have hneg : ⟪x - z₂, v₀⟫ = -⟪z₂ - x, v₀⟫ := by
      rw [← inner_neg_left, neg_sub]
    dsimp [c₀] at h
    change c₀ ≤ ⟪x - z₂, v₀⟫ + ((ft x).toReal + (g z₂).toReal) at h
    linarith
  have hv_w : -v₀ + w ∈ TauCeti.subdifferential (innerₗ E) f x := by
    have haff := (TauCeti.mem_subdifferential_add_affine_iff
      (B := innerₗ E) (f := f) (x := x) (y := -v₀) (-w) 0).1
    have hft_eq : (fun z ↦ f z + ((innerₗ E z (-w) + 0 : ℝ) : EReal)) = ft := by
      ext z; simp [ft]
    simpa [sub_neg_eq_add] using haff (hft_eq ▸ hv_ft)
  exact Set.mem_add.2 ⟨-v₀ + w, hv_w, v₀, hv_g, by abel⟩

/-- Binary finite-dimensional Moreau–Rockafellar subdifferential sum rule: for proper convex
potentials `f, g : ℝ^d → EReal` whose effective-domain relative interiors intersect,
`∂(f + g)(x) = ∂f(x) + ∂g(x)` for every `x ∈ ℝ^d`. -/
theorem subdifferential_add_eq_of_intrinsicInterior_inter
    {f g : EuclideanSpace ℝ (Fin d) → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    (hg_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | g p.1 ≤ p.2})
    (hri : (intrinsicInterior ℝ (effDom f) ∩ intrinsicInterior ℝ (effDom g)).Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (fun z ↦ f z + g z) x =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) f x +
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) g x :=
  subdifferential_add_eq_aux hf_prop hg_prop hf_conv hg_conv hri x

private lemma sum_ne_bot_of_isProper {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → EuclideanSpace ℝ (Fin d) → EReal}
    (hprop : ∀ i ∈ s, VariationalAnalysis.IsProperPotential (f i))
    (z : EuclideanSpace ℝ (Fin d)) : (∑ i ∈ s, f i z) ≠ ⊥ :=
  Finset.sum_induction_nonempty (fun i ↦ f i z) (· ≠ ⊥)
    (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) hs
    fun i hi ↦ (hprop i hi).ne_bot z

private lemma effDom_sum_of_isProper {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → EuclideanSpace ℝ (Fin d) → EReal}
    (hprop : ∀ i ∈ s, VariationalAnalysis.IsProperPotential (f i)) :
    effDom (fun z ↦ ∑ i ∈ s, f i z) = ⋂ i ∈ s, effDom (f i) := by
  classical
  ext z
  simp only [mem_effDom_iff, Set.mem_iInter]
  induction hs using Finset.Nonempty.cons_induction with
  | singleton b => simp
  | cons b u hbu hu ihu =>
      rw [Finset.sum_cons, ne_eq, EReal.add_eq_top_iff]
      have hb_bot : f b z ≠ ⊥ := (hprop b (Finset.mem_cons_self b u)).ne_bot z
      have hu_bot : (∑ i ∈ u, f i z) ≠ ⊥ :=
        sum_ne_bot_of_isProper hu (fun i hi ↦ hprop i (Finset.mem_cons_of_mem hi)) z
      have hnot_or : ¬ (f b z = ⊤ ∧ (∑ i ∈ u, f i z) ≠ ⊥ ∨
          f b z ≠ ⊥ ∧ (∑ i ∈ u, f i z) = ⊤) ↔
          f b z ≠ ⊤ ∧ (∑ i ∈ u, f i z) ≠ ⊤ := by
        tauto
      rw [hnot_or, ihu (fun i hi ↦ hprop i (Finset.mem_cons_of_mem hi))]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases Finset.mem_cons.1 hi with rfl | hiu
        · exact h1
        · exact h2 i hiu
      · intro hall
        exact ⟨hall b (Finset.mem_cons_self b u),
          fun i hi ↦ hall i (Finset.mem_cons_of_mem hi)⟩

private lemma mem_intrinsicInterior_iInter_effDom {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → EuclideanSpace ℝ (Fin d) → EReal}
    (hconv : ∀ i ∈ s, Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f i p.1 ≤ p.2})
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hmem : ∀ i ∈ s, x₀ ∈ intrinsicInterior ℝ (effDom (f i))) :
    x₀ ∈ intrinsicInterior ℝ (⋂ i ∈ s, effDom (f i)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton b => simpa using hmem b (Finset.mem_singleton_self b)
  | cons b u hbu hu ihu =>
      have hconv_b : Convex ℝ (effDom (f b)) :=
        TauCeti.convex_setOf_ne_top (hconv b (Finset.mem_cons_self b u))
      have hconv_u : Convex ℝ (⋂ i ∈ u, effDom (f i)) :=
        convex_iInter₂ fun i hi ↦
          TauCeti.convex_setOf_ne_top (hconv i (Finset.mem_cons_of_mem hi))
      have hri_u : x₀ ∈ intrinsicInterior ℝ (⋂ i ∈ u, effDom (f i)) :=
        ihu (fun i hi ↦ hconv i (Finset.mem_cons_of_mem hi))
          (fun i hi ↦ hmem i (Finset.mem_cons_of_mem hi))
      have hb_ri : x₀ ∈ intrinsicInterior ℝ (effDom (f b)) := hmem b (Finset.mem_cons_self b u)
      have hinter_eq : (⋂ i ∈ Finset.cons b u hbu, effDom (f i)) =
          effDom (f b) ∩ (⋂ i ∈ u, effDom (f i)) := by
        ext y
        simp
      rw [hinter_eq, TauCeti.intrinsicInterior_inter hconv_b hconv_u ⟨x₀, hb_ri, hri_u⟩]
      exact ⟨hb_ri, hri_u⟩

private lemma convex_epigraph_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → EuclideanSpace ℝ (Fin d) → EReal}
    (hprop : ∀ i ∈ s, VariationalAnalysis.IsProperPotential (f i))
    (hconv : ∀ i ∈ s, Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f i p.1 ≤ p.2}) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | (∑ i ∈ s, f i p.1) ≤ p.2} := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton b => simpa using hconv b (Finset.mem_singleton_self b)
  | cons b u hbu hu ihu =>
      simp only [Finset.sum_cons]
      have hcb := hconv b (Finset.mem_cons_self b u)
      have hcu := ihu (fun i hi ↦ hprop i (Finset.mem_cons_of_mem hi))
        (fun i hi ↦ hconv i (Finset.mem_cons_of_mem hi))
      have hb_bot := (hprop b (Finset.mem_cons_self b u)).ne_bot
      have hu_bot : ∀ z, (∑ i ∈ u, f i z) ≠ ⊥ :=
        sum_ne_bot_of_isProper hu fun i hi ↦ hprop i (Finset.mem_cons_of_mem hi)
      rintro ⟨z₁, r₁⟩ hr₁ ⟨z₂, r₂⟩ hr₂ α β hα hβ hαβ
      simp only [mem_ofPred] at hr₁ hr₂ ⊢
      by_cases htop₁ : f b z₁ + ∑ i ∈ u, f i z₁ = ⊤
      · rw [htop₁] at hr₁; exact absurd hr₁ (not_le_of_gt (EReal.coe_lt_top r₁))
      by_cases htop₂ : f b z₂ + ∑ i ∈ u, f i z₂ = ⊤
      · rw [htop₂] at hr₂; exact absurd hr₂ (not_le_of_gt (EReal.coe_lt_top r₂))
      have hbz₁ : f b z₁ ≠ ⊤ := fun ht ↦ htop₁ (ht ▸ EReal.top_add_of_ne_bot (hu_bot z₁))
      have huz₁ : (∑ i ∈ u, f i z₁) ≠ ⊤ :=
        fun ht ↦ htop₁ (ht ▸ EReal.add_top_of_ne_bot (hb_bot z₁))
      have hbz₂ : f b z₂ ≠ ⊤ := fun ht ↦ htop₂ (ht ▸ EReal.top_add_of_ne_bot (hu_bot z₂))
      have huz₂ : (∑ i ∈ u, f i z₂) ≠ ⊤ :=
        fun ht ↦ htop₂ (ht ▸ EReal.add_top_of_ne_bot (hb_bot z₂))
      have h1 := TauCeti.le_coe_of_convex_epigraph (f := f b) hcb hbz₁ hbz₂ hα hβ hαβ
      have h2 := TauCeti.le_coe_of_convex_epigraph
        (f := fun z ↦ ∑ i ∈ u, f i z) hcu huz₁ huz₂ hα hβ hαβ
      have hr₁' : (f b z₁).toReal + (∑ i ∈ u, f i z₁).toReal ≤ r₁ := by
        rw [← EReal.coe_toReal hbz₁ (hb_bot z₁), ← EReal.coe_toReal huz₁ (hu_bot z₁),
          ← EReal.coe_add, EReal.coe_le_coe_iff] at hr₁; exact hr₁
      have hr₂' : (f b z₂).toReal + (∑ i ∈ u, f i z₂).toReal ≤ r₂ := by
        rw [← EReal.coe_toReal hbz₂ (hb_bot z₂), ← EReal.coe_toReal huz₂ (hu_bot z₂),
          ← EReal.coe_add, EReal.coe_le_coe_iff] at hr₂; exact hr₂
      calc f b (α • z₁ + β • z₂) + ∑ i ∈ u, f i (α • z₁ + β • z₂)
          ≤ ((α * (f b z₁).toReal + β * (f b z₂).toReal : ℝ) : EReal) +
              ((α * (∑ i ∈ u, f i z₁).toReal +
                β * (∑ i ∈ u, f i z₂).toReal : ℝ) : EReal) :=
            add_le_add h1 h2
        _ ≤ ((α * r₁ + β * r₂ : ℝ) : EReal) := by
            rw [← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith

/-- Finite-sum Moreau–Rockafellar subdifferential rule on `ℝ^d`: if `f i` (`i ∈ s`, `s.Nonempty`)
are proper convex potentials with `(⋂ i ∈ s, intrinsicInterior ℝ (effDom (f i))).Nonempty`, then
`∂(∑ i ∈ s, f i)(x) = ∑ i ∈ s, ∂(f i)(x)` for all `x ∈ ℝ^d`. -/
theorem subdifferential_sum_eq_of_iInter_intrinsicInterior {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {f : ι → EuclideanSpace ℝ (Fin d) → EReal}
    (hprop : ∀ i ∈ s, VariationalAnalysis.IsProperPotential (f i))
    (hconv : ∀ i ∈ s, Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f i p.1 ≤ p.2})
    (hri : (⋂ i ∈ s, intrinsicInterior ℝ (effDom (f i))).Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (fun z ↦ ∑ i ∈ s, f i z) x =
      ∑ i ∈ s, TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (f i) x := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
      simp
  | cons a t hat ht ih =>
      obtain ⟨x₀, hx₀⟩ := hri
      rw [Set.mem_iInter₂] at hx₀
      have hx₀_a : x₀ ∈ intrinsicInterior ℝ (effDom (f a)) := hx₀ a (Finset.mem_cons_self a t)
      have hprop_t : ∀ i ∈ t, VariationalAnalysis.IsProperPotential (f i) :=
        fun i hi ↦ hprop i (Finset.mem_cons_of_mem hi)
      have hconv_t : ∀ i ∈ t, Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f i p.1 ≤ p.2} :=
        fun i hi ↦ hconv i (Finset.mem_cons_of_mem hi)
      have hmem_t : ∀ i ∈ t, x₀ ∈ intrinsicInterior ℝ (effDom (f i)) :=
        fun i hi ↦ hx₀ i (Finset.mem_cons_of_mem hi)
      have hri_t : (⋂ i ∈ t, intrinsicInterior ℝ (effDom (f i))).Nonempty :=
        ⟨x₀, Set.mem_iInter₂.2 hmem_t⟩
      have hx₀_sum_ri : x₀ ∈ intrinsicInterior ℝ (effDom (fun z ↦ ∑ i ∈ t, f i z)) := by
        rw [effDom_sum_of_isProper ht hprop_t]
        exact mem_intrinsicInterior_iInter_effDom ht hconv_t hmem_t
      have hsum_prop : VariationalAnalysis.IsProperPotential (fun z ↦ ∑ i ∈ t, f i z) :=
        ⟨sum_ne_bot_of_isProper ht hprop_t, x₀, intrinsicInterior_subset hx₀_sum_ri⟩
      have hsum_conv : Convex ℝ
          {p : EuclideanSpace ℝ (Fin d) × ℝ | (∑ i ∈ t, f i p.1) ≤ p.2} :=
        convex_epigraph_sum ht hprop_t hconv_t
      simp only [Finset.sum_cons]
      rw [subdifferential_add_eq_of_intrinsicInterior_inter
        (hprop a (Finset.mem_cons_self a t)) hsum_prop
        (hconv a (Finset.mem_cons_self a t)) hsum_conv ⟨x₀, hx₀_a, hx₀_sum_ri⟩ x,
        ih hprop_t hconv_t hri_t]

end BasicFacts

end Papers.arxiv_2502_02002
